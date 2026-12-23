import Canon.AlgebraicTopology.Spectrum.Symmetric.Ring
import Canon.AlgebraicTopology.ComplexOriented.Cobordism
import Mathlib.Topology.Compactification.OnePoint.Sphere
import Mathlib.Topology.Metrizable.ContinuousMap

open OnePoint Topology
open scoped Matrix

universe u

/-- A monoid in symmetric sequences of pointed spaces: based `Rₙ` with continuous based
`Σₙ`-actions, `Σₙ × Σₘ`-equivariant based `μₙ,ₘ : Rₙ ∧ Rₘ → Rₙ₊ₘ` (indexed by `k = n + m`) and a
unit `ι ∈ R₀` (`S⁰ → R₀`), associative and unital; no unit `S¹ → R₁` is required.
See more: Schwede, Symmetric spectra, Example 1.18.
Catalogue: ht-con-phi-construction-looping-a-commutative-monoid-of-symmetric-s. -/
structure SymmetricMonoid where
  X : ℕ → Type u
  [top : ∀ n, TopologicalSpace (X n)]
  base : ∀ n, X n
  act : ∀ n, Equiv.Perm (Fin n) → X n → X n
  act_one : ∀ n x, act n 1 x = x
  act_mul : ∀ n γ δ x, act n (γ * δ) x = act n γ (act n δ x)
  continuous_act : ∀ n γ, Continuous (act n γ)
  act_base : ∀ n γ, act n γ (base n) = base n
  μ : ∀ n m k, n + m = k → X n → X m → X k
  continuous_μ : ∀ n m k (h : n + m = k), Continuous fun p : X n × X m => μ n m k h p.1 p.2
  μ_base_left : ∀ n m k h y, μ n m k h (base n) y = base k
  μ_base_right : ∀ n m k h x, μ n m k h x (base m) = base k
  μ_equivariant : ∀ n m k (h : n + m = k) γ τ x y, μ n m k h (act n γ x) (act m τ y) =
    act k ((finCongr h).permCongr (Equiv.Perm.blockSum n m (γ, τ))) (μ n m k h x y)
  ι : X 0
  μ_assoc : ∀ n m p x y z, μ (n + m) p (n + m + p) rfl (μ n m (n + m) rfl x y) z =
    μ n (m + p) (n + m + p) (Nat.add_assoc n m p).symm x (μ m p (m + p) rfl y z)
  μ_unit_left : ∀ n x, μ 0 n n (Nat.zero_add n) ι x = x
  μ_unit_right : ∀ n x, μ n 0 n rfl x ι = x

attribute [instance] SymmetricMonoid.top

namespace SymmetricMonoid

variable (R : SymmetricMonoid.{u})

/-- The `n`-th space `Φ(R)ₙ = map_*(Sⁿ, Rₙ)` of the `Φ`-construction: the continuous maps
`f : Sⁿ → Rₙ` with `f ∞ = *`, topologized as a subspace of the compact-open topology.
See more: Schwede, Symmetric spectra, Example 1.18.
Catalogue: ht-con-phi-construction-looping-a-commutative-monoid-of-symmetric-s. -/
abbrev phiLevel (n : ℕ) : Type u := {f : C(sphere n, R.X n) // f ∞ = R.base n}

/-- The action of `Σₙ` on `Φ(R)ₙ` by conjugation, `(γ · f)(v) = γ · f(γ⁻¹ · v)`.
See more: Schwede, Symmetric spectra, Example 1.18.
Catalogue: ht-con-phi-construction-looping-a-commutative-monoid-of-symmetric-s. -/
def phiAct (n : ℕ) (γ : Equiv.Perm (Fin n)) (f : R.phiLevel n) : R.phiLevel n :=
  ⟨⟨fun v => R.act n γ (f.1 (sphereAct n γ⁻¹ v)),
    (R.continuous_act n γ).comp (f.1.continuous.comp (sphereAct n γ⁻¹).continuous)⟩,
    (congrArg (R.act n γ) f.2).trans (R.act_base n γ)⟩

/-- The product `Φ(R)ₙ ∧ Φ(R)ₘ → Φ(R)ₖ` (`n + m = k`), `f · g = μₙ,ₘ ∘ (f ∧ g)` through
`Sⁿ ∧ Sᵐ ≅ Sⁿ⁺ᵐ`: `(f · g)(a, b) = μ(f a, g b)` for `(a, b) ∈ ℝⁿ × ℝᵐ = ℝᵏ` and `(f · g)(∞) = *`.
It is continuous because `Sⁿ × Sᵐ → Sⁿ⁺ᵐ` is a quotient map (compact to Hausdorff).
See more: Schwede, Symmetric spectra, Example 1.18.
Catalogue: ht-con-phi-construction-looping-a-commutative-monoid-of-symmetric-s. -/
def phiMul (n m k : ℕ) (h : n + m = k) (f : R.phiLevel n) (g : R.phiLevel m) : R.phiLevel k :=
  let e := Fin.appendHomeomorph (X := ℝ) n m
  let F : sphere k → R.X k := fun v => v.elim (R.base k) fun w =>
    R.μ n m k h (f.1 ((e.symm (w ∘ Fin.cast h)).1 : sphere n))
      (g.1 ((e.symm (w ∘ Fin.cast h)).2 : sphere m))
  have hc : Continuous F := by
    subst h
    have hF : F ∘ sphereSmash n m = fun p => R.μ n m (n + m) rfl (f.1 p.1) (g.1 p.2) := by
      funext ⟨p, q⟩
      induction p using OnePoint.rec with
      | infty => exact ((congrArg (R.μ n m (n + m) rfl · (g.1 q)) f.2).trans
          (R.μ_base_left _ _ _ _ _)).symm
      | coe a => induction q using OnePoint.rec with
        | infty => exact ((congrArg (R.μ n m (n + m) rfl (f.1 a)) g.2).trans
            (R.μ_base_right _ _ _ _ _)).symm
        | coe b => exact congrArg (fun ab : (Fin n → ℝ) × (Fin m → ℝ) => R.μ n m (n + m) rfl
            (f.1 (ab.1 : sphere n)) (g.1 (ab.2 : sphere m))) (e.symm_apply_apply (a, b))
    have hs : Function.Surjective (sphereSmash n m) := fun v => by
      induction v using OnePoint.rec with
      | infty => exact ⟨(∞, ∞), rfl⟩
      | coe w => exact ⟨(((e.symm w).1 : sphere n), ((e.symm w).2 : sphere m)),
          congrArg OnePoint.some (e.apply_symm_apply w)⟩
    refine (IsQuotientMap.of_surjective_continuous hs
      (sphereSmash n m).continuous).continuous_iff.2 ?_
    rw [hF]
    exact (R.continuous_μ n m (n + m) rfl).comp
      ((f.1.continuous.comp continuous_fst).prodMk (g.1.continuous.comp continuous_snd))
  ⟨⟨F, hc⟩, rfl⟩

/-- The unit `S⁰ → Φ(R)₀` of the `Φ`-construction: the based map `0 ↦ ι`, `∞ ↦ *`.
See more: Schwede, Symmetric spectra, Example 1.18.
Catalogue: ht-con-phi-construction-looping-a-commutative-monoid-of-symmetric-s. -/
def phiUnit : R.phiLevel 0 :=
  ⟨⟨fun v => v.elim (R.base 0) fun _ => R.ι, by
    rw [OnePoint.continuous_iff_from_discrete]
    simp only [elim_some, Filter.cofinite_eq_bot, elim_infty, Filter.tendsto_bot]⟩, rfl⟩

/-- The `Φ`-construction `Φ(R)` as a monoid in symmetric sequences: levels `map_*(Sⁿ, Rₙ)`,
`Σₙ` acting by conjugation (`phiAct`), product `phiMul` and unit `phiUnit`.
See more: Schwede, Symmetric spectra, Example 1.18.
Catalogue: ht-con-phi-construction-looping-a-commutative-monoid-of-symmetric-s. -/
def phi : SymmetricMonoid.{u} where
  X := R.phiLevel
  base n := ⟨ContinuousMap.const _ (R.base n), rfl⟩
  act := R.phiAct
  act_one n f := Subtype.ext (ContinuousMap.ext fun v => by
    show R.act n 1 (f.1 (sphereAct n 1⁻¹ v)) = f.1 v
    rw [R.act_one, inv_one, map_one]
    rfl)
  act_mul n γ δ f := Subtype.ext (ContinuousMap.ext fun v => by
    show R.act n (γ * δ) (f.1 (sphereAct n (γ * δ)⁻¹ v)) =
      R.act n γ (R.act n δ (f.1 (sphereAct n δ⁻¹ (sphereAct n γ⁻¹ v))))
    rw [R.act_mul, mul_inv_rev, map_mul]
    rfl)
  continuous_act n γ := ((ContinuousMap.continuous_postcomp ⟨_, R.continuous_act n γ⟩).comp
    ((ContinuousMap.continuous_precomp (sphereAct n γ⁻¹ : C(sphere n, sphere n))).comp
      continuous_subtype_val)).subtype_mk _
  act_base n γ := Subtype.ext (ContinuousMap.ext fun _ => R.act_base n γ)
  μ := R.phiMul
  continuous_μ := by
    rintro n m k rfl
    let P := R.phiLevel n × R.phiLevel m
    let e := Fin.appendHomeomorph (X := ℝ) n m
    have hs : Function.Surjective (sphereSmash n m) := fun v => by
      induction v using OnePoint.rec with
      | infty => exact ⟨(∞, ∞), rfl⟩
      | coe w => exact ⟨(((e.symm w).1 : sphere n), ((e.symm w).2 : sphere m)),
          congrArg OnePoint.some (e.apply_symm_apply w)⟩
    have hsm : ∀ (f : R.phiLevel n) (g : R.phiLevel m) (p : sphere n) (q : sphere m),
        (R.phiMul n m (n + m) rfl f g).1 (sphereSmash n m (p, q)) =
          R.μ n m (n + m) rfl (f.1 p) (g.1 q) := fun f g p q => by
      induction p using OnePoint.rec with
      | infty => exact ((congrArg (R.μ n m (n + m) rfl · (g.1 q)) f.2).trans
          (R.μ_base_left _ _ _ _ _)).symm
      | coe a => induction q using OnePoint.rec with
        | infty => exact ((congrArg (R.μ n m (n + m) rfl (f.1 a)) g.2).trans
            (R.μ_base_right _ _ _ _ _)).symm
        | coe b => exact congrArg (fun ab : (Fin n → ℝ) × (Fin m → ℝ) => R.μ n m (n + m) rfl
            (f.1 (ab.1 : sphere n)) (g.1 (ab.2 : sphere m))) (e.symm_apply_apply (a, b))
    have hq : IsQuotientMap (Prod.map id (sphereSmash n m) :
        P × (sphere n × sphere m) → P × sphere (n + m)) :=
      IsClosedMap.isQuotientMap
        (isProperMap_id.prodMap (sphereSmash n m).continuous.isProperMap).isClosedMap
        (continuous_id.prodMap (sphereSmash n m).continuous)
        (Function.surjective_id.prodMap hs)
    have hG : Continuous fun x : P × sphere (n + m) =>
        (R.phiMul n m (n + m) rfl x.1.1 x.1.2).1 x.2 := by
      refine hq.continuous_iff.2 ?_
      have : (fun x : P × sphere (n + m) => (R.phiMul n m (n + m) rfl x.1.1 x.1.2).1 x.2) ∘
          Prod.map id (sphereSmash n m) =
          fun x => R.μ n m (n + m) rfl (x.1.1.1 x.2.1) (x.1.2.1 x.2.2) := by
        funext ⟨⟨f, g⟩, p, q⟩
        exact hsm f g p q
      rw [this]
      exact (R.continuous_μ n m (n + m) rfl).comp
        ((continuous_eval.comp ((continuous_subtype_val.comp
          (continuous_fst.comp continuous_fst)).prodMk (continuous_fst.comp continuous_snd))).prodMk
        (continuous_eval.comp ((continuous_subtype_val.comp
          (continuous_snd.comp continuous_fst)).prodMk (continuous_snd.comp continuous_snd))))
    exact (ContinuousMap.curry ⟨_, hG⟩).continuous.subtype_mk _
  μ_base_left n m k h g := Subtype.ext (ContinuousMap.ext fun v => by
    induction v using OnePoint.rec with
    | infty => rfl
    | coe w => exact R.μ_base_left _ _ _ _ _)
  μ_base_right n m k h f := Subtype.ext (ContinuousMap.ext fun v => by
    induction v using OnePoint.rec with
    | infty => rfl
    | coe w => exact R.μ_base_right _ _ _ _ _)
  μ_equivariant := by
    rintro n m k rfl γ τ f g
    refine Subtype.ext (ContinuousMap.ext fun v => ?_)
    induction v using OnePoint.rec with
    | infty => exact (R.act_base _ _).symm
    | coe w =>
      obtain ⟨⟨a, b⟩, rfl⟩ := (Fin.appendHomeomorph (X := ℝ) n m).surjective w
      show R.μ n m (n + m) rfl _ _ = R.act (n + m) _ (R.μ n m (n + m) rfl _ _)
      rw [← R.μ_equivariant]
      simp only [phiAct, sphereAct, Equiv.Perm.coordAct, MonoidHom.coe_mk, OneHom.coe_mk,
        Homeomorph.onePointCongr_apply, Homeomorph.piCongrLeft_symm_apply, Fin.cast_refl,
        CompTriple.comp_eq, Homeomorph.symm_apply_apply, ContinuousMap.coe_mk, map_some,
        finCongr_refl, Equiv.Perm.blockSum, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp,
        MonoidHom.coe_coe, Equiv.permCongrHom_coe, Function.comp_apply,
        Equiv.Perm.sumCongrHom_apply, Equiv.permCongr_eq_mul, mul_inv_rev, inv_inv,
        Fin.appendHomeomorph_apply, Fin.appendHomeomorph_symm_apply]
      have hP : ∀ x, (Equiv.refl (Fin (n + m)) * ((finSumFinEquiv.permCongr (γ.sumCongr τ))⁻¹ *
          (Equiv.refl (Fin (n + m)))⁻¹)).symm x = finSumFinEquiv.permCongr (γ.sumCongr τ) x :=
        fun _ => rfl
      simp only [hP]
      simp only [Equiv.Perm.inv_def, Equiv.symm_symm, Equiv.permCongr_apply,
        finSumFinEquiv_symm_apply_castAdd, Equiv.sumCongr_apply, Sum.map_inl,
        finSumFinEquiv_apply_left, Fin.append_left, finSumFinEquiv_symm_apply_natAdd, Sum.map_inr,
        finSumFinEquiv_apply_right, Fin.append_right]
  ι := R.phiUnit
  μ_assoc n m p f g r := Subtype.ext (ContinuousMap.ext fun v => by
    induction v using OnePoint.rec with
    | infty => rfl
    | coe w =>
      obtain ⟨⟨x, c⟩, rfl⟩ := (Fin.appendHomeomorph (X := ℝ) (n + m) p).surjective w
      obtain ⟨⟨a, b⟩, rfl⟩ := (Fin.appendHomeomorph (X := ℝ) n m).surjective x
      simp only [phiMul, Fin.cast_refl, CompTriple.comp_eq, Fin.appendHomeomorph_symm_apply,
        ContinuousMap.coe_mk, elim_some, Fin.appendHomeomorph_apply, Fin.append_left,
        Fin.append_right, Function.comp_apply]
      have hw : ∀ i, Fin.append (Fin.appendHomeomorph (X := ℝ) n m (a, b)) c
          (Fin.cast (Nat.add_assoc n m p).symm i) = Fin.append a (Fin.append b c) i := fun i => by
        show Fin.append (Fin.append a b) c _ = _
        rw [Fin.append_assoc, Function.comp_apply]
        exact congrArg _ (Fin.ext rfl)
      simp only [hw, Fin.append_left, Fin.append_right]
      exact R.μ_assoc n m p _ _ _)
  μ_unit_left n f := Subtype.ext (ContinuousMap.ext fun v => by
    induction v using OnePoint.rec with
    | infty => exact f.2.symm
    | coe w =>
      have hw : (fun i => w (Fin.cast (Nat.zero_add n) (Fin.natAdd 0 i))) = w :=
        funext fun i => congrArg w (Fin.ext (Nat.zero_add _))
      show R.μ 0 n n _ R.ι (f.1 ((fun i => w (Fin.cast _ (Fin.natAdd 0 i)) : Fin n → ℝ) :
        sphere n)) = f.1 w
      rw [hw]
      exact R.μ_unit_left n _)
  μ_unit_right n f := Subtype.ext (ContinuousMap.ext fun v => by
    induction v using OnePoint.rec with
    | infty => exact f.2.symm
    | coe w => exact R.μ_unit_right n _)

/-- Commutativity of a monoid in symmetric sequences: `μₘ,ₙ(y, x) = χ_{n,m} · μₙ,ₘ(x, y)`, with
`χ_{n,m} ∈ Σₙ₊ₘ` the block shuffle (`Equiv.Perm.blockShuffle`).
See more: Schwede, Symmetric spectra, Example 1.18.
Catalogue: ht-con-phi-construction-looping-a-commutative-monoid-of-symmetric-s. -/
def IsComm : Prop :=
  ∀ n m (x : R.X n) (y : R.X m), R.μ m n (n + m) (Nat.add_comm m n) y x =
    R.act (n + m) (Equiv.Perm.blockShuffle n m) (R.μ n m (n + m) rfl x y)

end SymmetricMonoid

namespace ComplexCobordism

/-- The even ring spectrum `(MU)` as a unitary ring spectrum: `(MU)(ℂⁿ) = Th(BU(ℂⁿ))`, the Thom
space of the tautological `n`-dimensional bundle over the Grassmannian `Grₙ(ℂⁿ ⊕ ℂⁿ)` (the
degree-`0` summand of `MUP`), with `U(n)` acting through `A ⊕ A` and
`μ((U, x), (U', x')) = (κ(U ⊕ U'), κ(x, x'))`. Its structure maps are indexed by `S^{ℂᵐ} = S²ᵐ`.
See more: Schwede, Global homotopy theory, Example 6.1.53.
Catalogue: ht-con-complex-cobordism-spectrum-mu. -/
noncomputable def evenRingSpectrum : UnitaryRingSpectrum.{0} :=
  let E := PeriodicComplexCobordism.summandSpectrum 0
  let R := PeriodicComplexCobordism.ringSpectrum
  have rank_eq_trace : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℂ),
      IsIdempotentElem P → (P.rank : ℂ) = P.trace := by
    intro ι _ _ P hP
    have he : IsIdempotentElem P.mulVecLin := by
      show P.mulVecLin ∘ₗ P.mulVecLin = P.mulVecLin
      rw [← Matrix.mulVecLin_mul, hP.eq]
    rw [Matrix.rank, ← ((LinearMap.isProj_range_iff_isIdempotentElem _).mpr he).trace,
      LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ _), LinearMap.toMatrix_eq_toMatrix',
      ← Matrix.toLin'_apply', LinearMap.toMatrix'_toLin']
  have mem_mul : ∀ n m k (h : n + m = k) (x : E.X n) (y : E.X m),
      R.μ n m k h x.1 y.1 ∈ PeriodicThomSpectrum.summand (𝕜 := ℂ) k 0 := by
    rintro n m k h ⟨x, hx⟩ ⟨y, hy⟩ q hq
    change PeriodicThomSpectrum.mul n m k h x y = _ at hq
    induction x using OnePoint.rec with
    | infty => exact absurd hq (OnePoint.infty_ne_coe q)
    | coe r => induction y using OnePoint.rec with
      | infty => exact absurd hq (OnePoint.infty_ne_coe q)
      | coe r' =>
        obtain rfl := OnePoint.coe_injective hq
        have hM : IsIdempotentElem (Matrix.fromBlocks r.1.1 0 0 r'.1.1) := by
          simp only [IsIdempotentElem, Matrix.fromBlocks_multiply, r.2.1.isIdempotentElem.eq,
            r'.2.1.isIdempotentElem.eq, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
        have h2 : (Matrix.fromBlocks r.1.1 0 0 r'.1.1).rank = r.1.1.rank + r'.1.1.rank :=
          Nat.cast_injective (R := ℂ) (by
            rw [rank_eq_trace _ hM, Nat.cast_add, rank_eq_trace _ r.2.1.isIdempotentElem,
              rank_eq_trace _ r'.2.1.isIdempotentElem]
            simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_sum_type,
              Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂])
        have h3 := hx r rfl
        have h4 := hy r' rfl
        show (((Matrix.fromBlocks r.1.1 0 0 r'.1.1).submatrix _ _).rank : ℤ) = k + 0
        rw [Matrix.rank_submatrix, h2]
        push_cast
        omega
  { E with
    μ := fun n m k h x y => ⟨R.μ n m k h x.1 y.1, mem_mul n m k h x y⟩
    ι := ⟨R.ι, fun q _ => by
      rw [Subsingleton.elim q.1.1 0, Matrix.rank_zero]
      simp only [CharP.cast_eq_zero, add_zero]⟩
    continuous_μ := fun n m k h => continuous_induced_rng.2 ((R.continuous_μ n m k h).comp
      ((continuous_induced_dom.comp continuous_fst :
          Continuous fun p : E.X n × E.X m => p.1.1).prodMk
        (continuous_induced_dom.comp continuous_snd :
          Continuous fun p : E.X n × E.X m => p.2.1)))
    μ_base := fun n m k h x y =>
      ⟨Subtype.ext (R.μ_base n m k h x.1 y.1).1, Subtype.ext (R.μ_base n m k h x.1 y.1).2⟩
    μ_equivariant := fun n m k h A B C hC x y =>
      Subtype.ext (R.μ_equivariant n m k h A B C hC x.1 y.1)
    μ_assoc := fun n m p k l h₁ h₂ x y z => Subtype.ext (R.μ_assoc n m p k l h₁ h₂ x.1 y.1 z.1)
    μ_unit := fun n x => ⟨Subtype.ext (R.μ_unit n x.1).1, Subtype.ext (R.μ_unit n x.1).2⟩
    σ_eq_μ := fun n m k h x v => Subtype.ext (R.σ_eq_μ n m k h x.1 v)
    central := fun n C hC x t => Subtype.ext (R.central n C hC x.1 t) }

/-- `Σₙ ⊆ U(n)`, `γ ↦ P_γ` with `(P_γ v)ᵢ = v_{γ⁻¹(i)}` (Mathlib's `permMatrixHom`).
See more: Schwede, Global homotopy theory, Example 6.1.53.
Catalogue: ht-con-complex-cobordism-spectrum-mu. -/
def permUnitary (n : ℕ) : Equiv.Perm (Fin n) →* Matrix.unitaryGroup (Fin n) ℂ :=
  (Matrix.permMatrixHom : Equiv.Perm (Fin n) →* Matrix (Fin n) (Fin n) ℂ).codRestrict _ fun γ => by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.permMatrixHom_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_permMatrix, inv_inv, ← Matrix.permMatrix_mul, mul_inv_cancel,
      Matrix.permMatrix_one]

/-- A unitary ring spectrum restricted along `Σₙ ⊆ U(n)` (permutation matrices) to a
monoid in symmetric sequences; `Σₙ` permutes the complex coordinates.
See more: Schwede, Global homotopy theory, Example 6.1.53.
Catalogue: ht-con-complex-cobordism-spectrum-mu. -/
def restrictSymmetric (R : UnitaryRingSpectrum.{u}) : SymmetricMonoid.{u} :=
  have hC : ∀ n m k (h : n + m = k) (γ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m)),
      (permUnitary k ((finCongr h).permCongr (Equiv.Perm.blockSum n m (γ, τ))) :
        Matrix (Fin k) (Fin k) ℂ) = Matrix.reindex (finSumFinEquiv.trans (finCongr h))
        (finSumFinEquiv.trans (finCongr h)) (Matrix.fromBlocks (permUnitary n γ).1 0 0
          (permUnitary m τ).1) := by
    rintro n m k rfl γ τ
    ext i j
    obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨b, rfl⟩ := finSumFinEquiv.surjective j
    have key : ∀ x, ((finCongr rfl).permCongr (Equiv.Perm.blockSum n m (γ, τ)))⁻¹
        (finSumFinEquiv x) = finSumFinEquiv (Equiv.Perm.sumCongr γ⁻¹ τ⁻¹ x) := fun x => by
      rw [Equiv.Perm.inv_eq_iff_eq]
      rcases x with x | x <;>
        simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, finCongr_refl,
          Equiv.Perm.blockSum, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp, MonoidHom.coe_coe,
          Equiv.permCongrHom_coe, Function.comp_apply, Equiv.Perm.sumCongrHom_apply,
          Equiv.permCongr_eq_mul, Equiv.sumCongr_apply, Equiv.Perm.coe_inv, Sum.map_inl,
          Sum.map_inr, Equiv.Perm.coe_mul, Equiv.coe_refl, CompTriple.comp_eq, Equiv.refl_symm,
          id_eq, Equiv.permCongr_apply, finSumFinEquiv_symm_apply_castAdd,
          finSumFinEquiv_symm_apply_natAdd, Equiv.apply_symm_apply]
    simp only [permUnitary, MonoidHom.codRestrict_apply, Matrix.permMatrixHom_apply,
      Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, key]
    have hne : ∀ (x : Fin n) (y : Fin m), Fin.castAdd m x ≠ Fin.natAdd n y := fun x y h => by
      have := congrArg Fin.val h
      simp only [Fin.val_castAdd, Fin.val_natAdd] at this
      omega
    rcases a with a | a <;> rcases b with b | b <;>
      simp only [Equiv.sumCongr_apply, Equiv.Perm.coe_inv, Sum.map_inl, Sum.map_inr,
        finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Option.mem_def, Option.some.injEq,
        Fin.castAdd_inj, Fin.natAdd_inj, finCongr_refl, Equiv.trans_refl, Matrix.reindex_apply,
        Matrix.submatrix_apply, finSumFinEquiv_symm_apply_castAdd,
        finSumFinEquiv_symm_apply_natAdd, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
        PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, ite_eq_right_iff, one_ne_zero, imp_false, hne,
        (hne _ _).symm, not_false_eq_true]
  { X := R.X, top := R.top, base := R.base
    act := fun n γ => R.act n (permUnitary n γ)
    act_one := fun n x => by rw [map_one]; exact R.act_one n x
    act_mul := fun n γ δ x => by rw [map_mul]; exact R.act_mul n _ _ x
    continuous_act := fun n γ => (R.continuous_act n).comp (continuous_const.prodMk continuous_id)
    act_base := fun n γ => R.act_base n _
    μ := R.μ
    continuous_μ := R.continuous_μ
    μ_base_left := fun n m k h y => (R.μ_base n m k h (R.base n) y).1
    μ_base_right := fun n m k h x => (R.μ_base n m k h x (R.base m)).2
    μ_equivariant := fun n m k h γ τ x y => R.μ_equivariant n m k h _ _ _ (hC n m k h γ τ) x y
    ι := R.ι
    μ_assoc := fun n m p x y z => R.μ_assoc n m p (n + m) (n + m + p) rfl rfl x y z
    μ_unit_left := fun n x => (R.μ_unit n x).1
    μ_unit_right := fun n x => (R.μ_unit n x).2 }

/-- The even ring spectrum `(MU)` as a monoid in symmetric sequences: `evenRingSpectrum`
restricted to `Σₙ ⊆ U(n)`. Its `n`-th space is the Thom space over the finite Grassmannian
`Grₙ(ℂⁿ ⊕ ℂⁿ)`, which replaces Schwede's `EU(n)₊ ∧_{U(n)} S^{ℂⁿ}` (same stable homotopy type).
See more: Schwede, Global homotopy theory, Example 6.1.53.
Catalogue: ht-con-complex-cobordism-spectrum-mu. -/
noncomputable abbrev evenMonoid : SymmetricMonoid.{0} := restrictSymmetric evenRingSpectrum

/-- The `n`-th space of complex cobordism `MU` as a symmetric spectrum: `MUₙ = Φ((MU))ₙ =
map_*(Sⁿ, (MU)ₙ)`, i.e. `MU(ℝⁿ) = map_*(S^{iℝⁿ}, Th(BU(ℝⁿ)))`; `Σₙ` acts by `phiAct` and the
product is `phiMul`.
See more: Schwede, Global homotopy theory, Example 6.1.53.
Catalogue: ht-con-complex-cobordism-spectrum-mu. -/
abbrev level (n : ℕ) : Type := SymmetricMonoid.phiLevel evenMonoid n

/-- `MU = Φ((MU))` as a monoid in symmetric sequences: levels `level n`, `Σₙ` acting by
conjugation, product `phiMul` and unit `phiUnit`; its unit maps `Sⁿ → MUₙ` are `unit n`.
See more: Schwede, Global homotopy theory, Example 6.1.53.
See more: Schwede, Symmetric spectra, Example 1.18.
Catalogue: ht-con-complex-cobordism-spectrum-mu. -/
noncomputable abbrev monoid : SymmetricMonoid.{0} := evenMonoid.phi

/-- `S²ⁿ ≅ S^{ℂⁿ}`, compactifying `ℝⁿ ⊕ ℝⁿ ≅ ℂⁿ`, `(v, v') ↦ v + i v'`.
See more: Schwede, Global homotopy theory, Example 6.1.53.
Catalogue: ht-con-complex-cobordism-spectrum-mu. -/
noncomputable def complexify (n : ℕ) : sphere (n + n) ≃ₜ OnePoint (Fin n → ℂ) :=
  Homeomorph.onePointCongr
    { toFun := fun w i => (w (Fin.castAdd n i) : ℂ) + w (Fin.natAdd n i) * Complex.I
      invFun := fun z => Fin.appendHomeomorph n n (fun i => (z i).re, fun i => (z i).im)
      left_inv := fun w => by
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
          Complex.mul_im, zero_add]
        exact Fin.append_castAdd_natAdd
      right_inv := fun z => funext fun i => by
        simp only [Fin.appendHomeomorph_apply, Fin.append_left, Fin.append_right]
        exact Complex.re_add_im (z i)
      continuous_toFun := continuous_pi fun i =>
        (Complex.continuous_ofReal.comp (continuous_apply _)).add
          ((Complex.continuous_ofReal.comp (continuous_apply _)).mul continuous_const)
      continuous_invFun := (Fin.appendHomeomorph n n).continuous.comp
        ((continuous_pi fun i => Complex.continuous_re.comp (continuous_apply i)).prodMk
          (continuous_pi fun i => Complex.continuous_im.comp (continuous_apply i))) }

/-- The unit maps of `MU`: `Sⁿ → MUₙ`, `v ↦ (v' ↦ σ(ι, v + i v'))`, `σ` the structure map
`(MU)₀ ∧ S^{ℂⁿ} → (MU)ₙ`; `n = 1` is Schwede's `S¹ → MU₁`, adjoint to `S² = S^ℂ → (MU)₁`.
Convention: `σ(ι, -)` is `MUP`'s diagonal unit `z ↦ (Δ(ℂⁿ), (z, z))`, not Schwede's
`z ↦ (ℂⁿ ⊕ 0, (z, 0))` of Global homotopy theory, Example 6.1.53. The two ring spectra are
isomorphic through `(U, x) ↦ ((1 ⊗ A) U, √2 (1 ⊗ A) x)` for `A ∈ U(2)` taking `ℂ ⊕ 0` to `Δ(ℂ)`,
which commutes with the `U(n)`-actions, the products and the units.
See more: Schwede, Symmetric spectra, Example 1.18.
See more: Schwede, Global homotopy theory, Example 6.1.53.
Catalogue: ht-con-complex-cobordism-spectrum-mu. -/
noncomputable def unit (n : ℕ) : C(sphere n, level n) :=
  let G : C(sphere n × sphere n, evenMonoid.X n) :=
    ⟨fun p => evenRingSpectrum.σ 0 n n (Nat.zero_add n) evenRingSpectrum.ι
        (complexify n (sphereSmash n n p)),
      (evenRingSpectrum.continuous_σ 0 n n _).comp (continuous_const.prodMk
        ((complexify n).continuous.comp (sphereSmash n n).continuous))⟩
  ⟨fun v => ⟨G.curry v, (congrArg (evenRingSpectrum.σ 0 n n (Nat.zero_add n) evenRingSpectrum.ι)
      (by induction v using OnePoint.rec <;> rfl :
        complexify n (sphereSmash n n (v, ∞)) = ∞)).trans (evenRingSpectrum.σ_infty _ _ _ _ _)⟩,
    G.curry.continuous.subtype_mk _⟩

/-- Complex cobordism `MU` as a symmetric ring spectrum: `MUₙ = level n = map_*(Sⁿ, (MU)ₙ)`,
`Σₙ` acting by conjugation, `μ = phiMul`, `ι₀ : S⁰ → MU₀` picking out `phiUnit` and
`ι₁ = unit 1 : S¹ → MU₁`. The levels are metrizable (`(MU)ₙ` embeds in a sphere and `Sⁿ` is
compact), hence compactly generated and Hausdorff. `ι₁` is central because `(MU)` is: the
twist `χ_{n,1}` is the rotation `finRotate`, and `(MU)`'s centrality holds on the image of its
unit.
See more: Schwede, Global homotopy theory, Example 6.1.53.
See more: Schwede, Symmetric spectra, Example 1.18.
Catalogue: ht-con-complex-cobordism-spectrum-mu. -/
noncomputable def ringSpectrum : SymmetricRingSpectrum.{0} :=
  let R := evenRingSpectrum
  let M := monoid
  have metrizable : ∀ n, TopologicalSpace.MetrizableSpace (level n) := fun n => by
    let V := Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ × (Fin n × Fin 2 → ℂ)
    have hV : TopologicalSpace.MetrizableSpace (OnePoint V) :=
      (onePointEquivSphereOfFinrankEq (ι := Fin (Module.finrank ℝ V + 1))
        (by simp only [Fintype.card_fin])).isEmbedding.metrizableSpace
    have hcl : IsClosed {q : V | IsStarProjection q.1 ∧ q.1 *ᵥ q.2 = q.2} := by
      simp only [isStarProjection_iff, IsIdempotentElem, IsSelfAdjoint]
      refine ((isClosed_eq ?_ ?_).inter (isClosed_eq ?_ ?_)).inter (isClosed_eq ?_ ?_) <;>
        fun_prop
    have hc : Continuous (OnePoint.map (Subtype.val :
        {q : V // IsStarProjection q.1 ∧ q.1 *ᵥ q.2 = q.2} → V)) :=
      OnePoint.continuous_map continuous_subtype_val
        (Filter.hasBasis_coclosedCompact.tendsto_right_iff.2 fun K hK =>
          IsCompact.compl_mem_coclosedCompact_of_isClosed
            (hcl.isClosedEmbedding_subtypeVal.isCompact_preimage hK.2)
            (hK.1.preimage continuous_subtype_val))
    have : TopologicalSpace.MetrizableSpace (PeriodicThomSpectrum.level ℂ n) :=
      (hc.isClosedEmbedding
        (Option.map_injective Subtype.val_injective)).isEmbedding.metrizableSpace
    have : TopologicalSpace.MetrizableSpace (evenMonoid.X n) :=
      IsEmbedding.subtypeVal.metrizableSpace
    exact IsEmbedding.subtypeVal.metrizableSpace
  have unit_infty : ∀ n, unit n ∞ = M.base n := fun n =>
    Subtype.ext (ContinuousMap.ext fun _ => R.σ_infty 0 n n _ _)
  have hχ : ∀ n, Equiv.Perm.blockShuffle n 1 = finRotate (n + 1) := fun n => Equiv.ext fun i => by
    have hv : ∀ i : Fin (n + 1), (Equiv.Perm.blockShuffle n 1 i : ℕ) =
        (if (i : ℕ) < n then (i : ℕ) + 1 else (i : ℕ) - n : ℕ) := fun ⟨i, hi⟩ => by
      simp only [Equiv.Perm.blockShuffle, Equiv.trans_apply, finCongr_apply, Fin.val_cast]
      split_ifs with h
      · rw [finAddFlip_apply_mk_left h]; exact Nat.add_comm 1 i
      · rw [finAddFlip_apply_mk_right (not_lt.1 h) hi]
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [finRotate_last]
      exact Fin.ext (by
        rw [hv]
        simp only [Fin.val_last, lt_self_iff_false, ↓reduceIte, tsub_self, Fin.coe_ofNat_eq_mod,
          Nat.zero_mod])
    · rw [Fin.ext_iff, hv, coe_finRotate_of_ne_last (Fin.castSucc_lt_last j).ne]
      simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceIte, Nat.succ_eq_add_one]
  { R := level
    cg := fun n => by have := metrizable n; infer_instance
    wh := fun n _ f => by have := metrizable n; exact (isCompact_range f.continuous).isClosed
    base := M.base
    act := fun n =>
      { toFun := fun γ =>
          { toFun := M.act n γ
            invFun := M.act n γ⁻¹
            left_inv := fun x => (M.act_mul n γ⁻¹ γ x).symm.trans
              ((congrArg (M.act n · x) (inv_mul_cancel γ)).trans (M.act_one n x))
            right_inv := fun x => (M.act_mul n γ γ⁻¹ x).symm.trans
              ((congrArg (M.act n · x) (mul_inv_cancel γ)).trans (M.act_one n x))
            continuous_toFun := M.continuous_act n γ
            continuous_invFun := M.continuous_act n γ⁻¹ }
        map_one' := Homeomorph.ext (M.act_one n)
        map_mul' := fun γ δ => Homeomorph.ext (M.act_mul n γ δ) }
    act_base := M.act_base
    μ := M.μ
    kcont_μ := fun n m k h => (M.continuous_μ n m k h).continuousGeneratedBy
    μ_base_left := M.μ_base_left
    μ_base_right := M.μ_base_right
    μ_equivariant := M.μ_equivariant
    ι₀ := ⟨fun v => v.elim (M.base 0) fun _ => M.ι, by
      rw [OnePoint.continuous_iff_from_discrete]
      simp only [Filter.cofinite_eq_bot, Filter.tendsto_bot]⟩
    ι₁ := unit 1
    ι₀_infty := rfl
    ι₁_infty := unit_infty 1
    μ_assoc := M.μ_assoc
    μ_unit_left := M.μ_unit_left
    μ_unit_right := M.μ_unit_right
    μ_central := fun n f t => by
      let ρ := finRotate (n + 1)
      have hC : ((permUnitary (n + 1) ρ⁻¹ : Matrix.unitaryGroup (Fin (n + 1)) ℂ) :
          Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) = ρ.permMatrix ℂ := by
        show Matrix.permMatrixHom ρ⁻¹ = _
        rw [Matrix.permMatrixHom_apply, inv_inv]
      have key : ∀ (x : evenMonoid.X n) (s : OnePoint (Fin 1 → ℂ)),
          R.act (n + 1) (permUnitary (n + 1) ρ) (R.μ n 1 (n + 1) rfl x (R.σ 0 1 1 rfl R.ι s)) =
            R.μ 1 n (n + 1) (Nat.add_comm 1 n) (R.σ 0 1 1 rfl R.ι s) x := fun x s => by
        rw [R.central n _ hC x s, ← R.act_mul, ← map_mul, mul_inv_cancel, map_one, R.act_one]
      refine Subtype.ext (ContinuousMap.ext fun w => ?_)
      induction w using OnePoint.rec with
      | infty => exact R.act_base _ _
      | coe w =>
        rw [hχ]
        refine (key _ _).trans (congrArg₂ (fun (b : Fin 1 → ℝ) (a : Fin n → ℝ) =>
          R.μ 1 n (n + 1) (Nat.add_comm 1 n) ((unit 1 t).1 b) (f.1 a)) ?_ ?_)
        · funext i
          obtain rfl : i = 0 := Subsingleton.elim _ _
          simp only [Equiv.Perm.coordAct, MonoidHom.coe_mk, OneHom.coe_mk,
            Homeomorph.piCongrLeft_symm_apply, Fin.cast_refl, CompTriple.comp_eq,
            Fin.appendHomeomorph_symm_apply, Function.comp_apply, Equiv.Perm.inv_def,
            Equiv.symm_symm]
          rw [show Fin.natAdd n (0 : Fin 1) = Fin.last n from Fin.ext rfl, finRotate_last]
          rfl
        · funext i
          simp only [Equiv.Perm.coordAct, MonoidHom.coe_mk, OneHom.coe_mk,
            Homeomorph.piCongrLeft_symm_apply, Fin.cast_refl, CompTriple.comp_eq,
            Fin.appendHomeomorph_symm_apply, Function.comp_apply, Equiv.Perm.inv_def,
            Equiv.symm_symm]
          exact congrArg w (Fin.ext ((coe_finRotate_of_ne_last (Fin.castSucc_lt_last i).ne).trans
            (by simp only [Fin.val_cast, Fin.val_natAdd, Fin.val_castSucc]; omega))) }

/-- Complex cobordism `MU` as a symmetric spectrum: the levels, basepoints and `Σₙ`-actions of
`ringSpectrum`, and `σ(f, t) = f · unit 1 t`. The iterated structure map is
`σᵐ(f, v) = f · unit m v`, which is `Σₙ × Σₘ`-equivariant because `unit m` is
`Σₘ`-equivariant (`Σₘ ⊆ U(m)` acts on `S^{ℂᵐ}` by permutation matrices).
See more: Schwede, Global homotopy theory, Example 6.1.53.
See more: Schwede, Symmetric spectra, Example 1.18.
Catalogue: ht-con-complex-cobordism-spectrum-mu. -/
noncomputable def spectrum : SymmetricSpectrum.{0} :=
  let R := evenRingSpectrum
  let M := monoid
  let σ : ∀ n, level n → sphere 1 → level (n + 1) := fun n f t =>
    M.μ n 1 (n + 1) rfl f (unit 1 t)
  have unit_infty : ∀ n, unit n ∞ = M.base n := fun n =>
    Subtype.ext (ContinuousMap.ext fun _ => R.σ_infty 0 n n _ _)
  have unit_zero : ∀ a : Fin 0 → ℝ, unit 0 a = M.ι := fun a =>
    Subtype.ext (ContinuousMap.ext fun w => by
      induction w using OnePoint.rec with
      | infty => exact R.σ_infty 0 0 0 _ _
      | coe b => exact (congrArg (fun z : Fin 0 → ℂ => R.σ 0 0 0 rfl R.ι z)
          (Subsingleton.elim _ _)).trans (R.σ_zero 0 R.ι))
  have unit_mul : ∀ m (v : Fin (m + 1) → ℝ), M.μ m 1 (m + 1) rfl
      (unit m ((Fin.init v : Fin m → ℝ) : sphere m))
      (unit 1 ((fun _ => v (Fin.last m) : Fin 1 → ℝ) : sphere 1)) = unit (m + 1) v := by
    intro m v
    refine Subtype.ext (ContinuousMap.ext fun w => ?_)
    induction w using OnePoint.rec with
    | infty => exact (R.σ_infty 0 (m + 1) (m + 1) _ _).symm
    | coe w =>
      refine ((R.σ_eq_μ m 1 (m + 1) rfl _ _).symm.trans
        (R.σ_assoc 0 m 1 m (m + 1) (Nat.zero_add m) rfl R.ι _ _)).trans
        (congrArg (fun z : Fin (m + 1) → ℂ => R.σ 0 (m + 1) (m + 1) _ R.ι z) (funext fun i => ?_))
      simp only [Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk, Fin.appendHomeomorph_apply,
        Fin.appendHomeomorph_symm_apply, Fin.append_left, Fin.append_right]
      induction i using Fin.addCases with
      | left j =>
        simp only [Fin.append_left, Fin.init]
        rfl
      | right j =>
        obtain rfl : j = 0 := Subsingleton.elim _ _
        simp only [Fin.append_right]
        rfl
  have hC : ∀ m (τ : Equiv.Perm (Fin m)), (permUnitary m τ : Matrix (Fin m) (Fin m) ℂ) =
      Matrix.reindex (finSumFinEquiv.trans (finCongr (Nat.zero_add m)))
        (finSumFinEquiv.trans (finCongr (Nat.zero_add m)))
        (Matrix.fromBlocks (1 : Matrix.unitaryGroup (Fin 0) ℂ).1 0 0 (permUnitary m τ).1) := by
    intro m τ
    have hs : ∀ i : Fin m, (finSumFinEquiv.trans (finCongr (Nat.zero_add m))).symm i =
        Sum.inr i := fun i => (Equiv.symm_apply_eq _).2 (Fin.ext (by
          simp only [Equiv.trans_apply, finSumFinEquiv_apply_right, Fin.natAdd_zero,
            finCongr_apply, Fin.cast_cast, Fin.cast_eq_self]))
    ext i j
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, hs, hs, Matrix.fromBlocks_apply₂₂]
  have unit_equivariant : ∀ m (τ : Equiv.Perm (Fin m)) p,
      unit m (sphereAct m τ p) = M.act m τ (unit m p) := by
    intro m τ p
    refine Subtype.ext (ContinuousMap.ext fun w => ?_)
    have key := R.σ_equivariant 0 m m (Nat.zero_add m) 1 (permUnitary m τ) (permUnitary m τ)
      (hC m τ) R.ι
    refine (congrArg (R.σ 0 m m (Nat.zero_add m) · _) (R.act_one 0 R.ι).symm).trans
      ((congrArg (R.σ 0 m m (Nat.zero_add m) (R.act 0 1 R.ι)) ?_).trans (key _))
    induction p using OnePoint.rec with
    | infty => rfl
    | coe a =>
      induction w using OnePoint.rec with
      | infty => rfl
      | coe b =>
        refine congrArg OnePoint.some (funext fun i => ?_)
        simp only [Equiv.Perm.coordAct, MonoidHom.coe_mk, OneHom.coe_mk,
          Homeomorph.piCongrLeft_symm_apply, Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk,
          Fin.appendHomeomorph_apply, Fin.append_left, Fin.append_right, permUnitary,
          MonoidHom.codRestrict_apply, Matrix.permMatrixHom_apply, Matrix.permMatrix_mulVec,
          Function.comp_apply, Equiv.apply_symm_apply, Equiv.Perm.inv_def, Equiv.symm_symm]
  have iter : ∀ n m f p, SymmetricSpectrum.iterStructureMap M.base σ n m f p =
      M.μ n m (n + m) rfl f (unit m p) := by
    intro n m
    induction m with
    | zero =>
      intro f p
      induction p using OnePoint.rec with
      | infty => exact (congrArg (M.μ n 0 n rfl f) (unit_infty 0)).trans (M.μ_base_right _ _ _ _ _)
          |>.symm
      | coe a => exact ((congrArg (M.μ n 0 n rfl f) (unit_zero a)).trans (M.μ_unit_right n f)).symm
    | succ m ih =>
      intro f p
      induction p using OnePoint.rec with
      | infty => exact ((congrArg (M.μ n (m + 1) (n + m + 1) rfl f) (unit_infty (m + 1))).trans
          (M.μ_base_right _ _ _ _ _)).symm
      | coe v =>
        show σ (n + m) (SymmetricSpectrum.iterStructureMap M.base σ n m f _) _ = _
        rw [ih]
        exact (M.μ_assoc n m 1 f _ _).trans
          (congrArg (M.μ n (m + 1) (n + m + 1) _ f) (unit_mul m v))
  { X := level
    cg := ringSpectrum.cg
    wh := ringSpectrum.wh
    base := M.base
    act := ringSpectrum.act
    act_base := ringSpectrum.act_base
    σ := σ
    kcont_σ := fun n => ((M.continuous_μ n 1 (n + 1) rfl).comp
      (continuous_fst.prodMk ((unit 1).continuous.comp continuous_snd))).continuousGeneratedBy
    σ_base := fun n t => M.μ_base_left n 1 (n + 1) rfl _
    σ_infty := fun n f => (congrArg (M.μ n 1 (n + 1) rfl f) (unit_infty 1)).trans
      (M.μ_base_right n 1 (n + 1) rfl f)
    equivariant := fun n m γ τ f p =>
      (iter n m _ _).trans (((congrArg (M.μ n m (n + m) rfl _) (unit_equivariant m τ p)).trans
        (M.μ_equivariant n m (n + m) rfl γ τ f (unit m p))).trans
        (congrArg (M.act (n + m) _) (iter n m f p).symm)) }

end ComplexCobordism

namespace PeriodizedOrientedThomSpectrum

/-- The total space of the tautological bundle over the oriented Grassmannian `G̃r(2n)` of
`ℝ²ⁿ = ℝⁿ ⊕ ℝⁿ` (all dimensions): the `(P, x, ω)` with `P = BBᵀ`, `Bᵀ B = 1` (`B` an orthonormal
basis of `U`, `k = dim U`), `x ∈ U`, and `ω_j(f) = det(B_{f(i), l})` for `j = k`, `0` otherwise.
See more: Schwede, Symmetric spectra, p. 130, prose.
Catalogue: ht-def-the-periodized-oriented-thom-spectrum-m-sop-n. -/
def Fib (n : ℕ) : Set (Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ × (Fin n × Fin 2 → ℝ) ×
    (∀ j, (Fin j → Fin n × Fin 2) → ℝ)) :=
  {q | ∃ (k : ℕ) (B : Matrix (Fin n × Fin 2) (Fin k) ℝ), Bᵀ * B = 1 ∧ q.1 = B * Bᵀ ∧
    q.1 *ᵥ q.2.1 = q.2.1 ∧
    ∀ j f, q.2.2 j f = if h : j = k then (B.submatrix f (Fin.cast h)).det else 0}

/-- `MSOPₙ`: the Thom space (one-point compactification, based at `∞`) of the tautological
oriented bundle over `G̃r(2n)`.
See more: Schwede, Symmetric spectra, p. 130, prose.
Catalogue: ht-def-the-periodized-oriented-thom-spectrum-m-sop-n. -/
abbrev level (n : ℕ) : Type := OnePoint (Fib n)

end PeriodizedOrientedThomSpectrum
