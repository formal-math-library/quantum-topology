import Canon.AlgebraicGeometry.Analytic.Analytification
import Canon.AlgebraicGeometry.Shimura.CanonicalModel
import Canon.AlgebraicGeometry.Shimura.Holomorphic
import Mathlib.FieldTheory.AlgebraicClosure

noncomputable section

open CategoryTheory AlgebraicGeometry TensorProduct LinearMap.GeneralLinearGroup NumberField
open LinearMap (GeneralLinearGroup)
local notation "𝔸f" => IsDedekindDomain.FiniteAdeleRing ℤ ℚ
local notation "𝔸" => NumberField.AdeleRing ℤ ℚ

namespace ShimuraDatum

variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  {G : AlgebraicSubgroup ℚ V} {h : HodgeStructure ℚ V}

variable (G) in
/-- A cocharacter of `G` defined over `k ⊆ ℂ`: a weight grading `k ⊗ V = ⊕_n V_n` such that
`μ(c)`, acting by `c^n` on `V_n`, lies in `G(k)` for every `c ∈ kˣ`.
See more: Clay Math. Proc. 4 (Milne), p. 343, unnumbered ('The reflex field').
See more: Milne, *Introduction to Shimura Varieties*, p. 111, prose.
See more: Clay Math. Proc. 4 (Milne), §12, unnumbered (The reflex field), p. 343.
Catalogue: nt-def-set-c-k-of-conjugacy-classes-of-cocharacters. -/
structure Cocharacter (k : Subfield ℂ) where
  /-- The weight spaces `V_n`. -/
  weight : ℤ → Submodule k (k ⊗[ℚ] V)
  /-- `k ⊗ V = ⊕_n V_n`. -/
  isInternal : DirectSum.IsInternal weight
  /-- `μ(c) ∈ G(k)` for every `c ∈ kˣ`. -/
  mem_points : ∀ c : kˣ, ∃ g ∈ G.points k, ∀ n, ∀ v ∈ weight n,
    (g : Module.End k (k ⊗[ℚ] V)) v = (c : k) ^ n • v

/-- `ν = g μ g⁻¹` for some `g ∈ G(k)`: `ν` has weight spaces `g V_n`.
See more: Clay Math. Proc. 4 (Milne), p. 343, unnumbered ('The reflex field').
See more: Milne, *Introduction to Shimura Varieties*, p. 111, prose.
See more: Clay Math. Proc. 4 (Milne), §12, unnumbered (The reflex field), p. 343.
Catalogue: nt-def-set-c-k-of-conjugacy-classes-of-cocharacters. -/
def Cocharacter.IsConj {k : Subfield ℂ} (μ ν : Cocharacter G k) : Prop :=
  ∃ g ∈ G.points k, ∀ n, ν.weight n = (μ.weight n).map (g : Module.End k (k ⊗[ℚ] V))

variable (G) in
/-- `C(k) = G(k)\Hom(𝔾_m, G_k)`: cocharacters over `k` modulo `G(k)`-conjugation.
See more: Clay Math. Proc. 4 (Milne), p. 343, unnumbered ('The reflex field').
See more: Milne, *Introduction to Shimura Varieties*, p. 111, prose.
See more: Clay Math. Proc. 4 (Milne), §12, unnumbered (The reflex field), p. 343.
Catalogue: nt-def-set-c-k-of-conjugacy-classes-of-cocharacters. -/
def cocharacterClasses (k : Subfield ℂ) : Type :=
  Quot (Cocharacter.IsConj (G := G) (k := k))

/-- The cocharacter `f_* μ` of `G` over `k'` induced by a field map `f : k → k'`: its weight spaces
are the `k'`-spans of `(f ⊗ 1)(V_n) ⊆ k' ⊗ V`. For `c ∈ k'ˣ` the element acting by `c^n` on them is
`Σ_n c^n (π_n)_{k'}` (`π_n` the projections onto `V_n`); its entries are Laurent polynomials in `c`
over `k`, the equations of `G` vanish on them at every `c ∈ kˣ`, hence identically (`k` is
infinite), so it lies in `G(k')`.
See more: Clay Math. Proc. 4 (Milne), p. 343, unnumbered ('The reflex field').
See more: Milne, *Introduction to Shimura Varieties*, p. 111, prose.
Catalogue: nt-def-set-c-k-of-conjugacy-classes-of-cocharacters. -/
def Cocharacter.map {k k' : Subfield ℂ} (f : k →+* k') (μ : Cocharacter G k) : Cocharacter G k' :=
  haveI key : ∀ c : k'ˣ, ∃ g ∈ G.points k', ∀ n, ∀ v ∈ μ.weight n,
      (g : Module.End k' (k' ⊗[ℚ] V)) (f.toRatAlgHom.toLinearMap.rTensor V v) =
        (c : k') ^ n • f.toRatAlgHom.toLinearMap.rTensor V v := by
    classical
    intro c
    set φ := f.toRatAlgHom.toLinearMap.rTensor V with hφ
    set b := Algebra.TensorProduct.basis k (Module.Free.chooseBasis ℚ V) with hb
    set b' := Algebra.TensorProduct.basis k' (Module.Free.chooseBasis ℚ V) with hb'
    have φ_smul : ∀ (r : k) (x : k ⊗[ℚ] V), φ (r • x) = f r • φ x := fun r x => by
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul a v => simp [hφ, TensorProduct.smul_tmul']
      | add x y hx hy => simp only [smul_add, map_add, hx, hy]
    have φ_b : ∀ j, φ (b j) = b' j := fun j => by simp [hφ, hb, hb']
    have repr_φ : ∀ x i, b'.repr (φ x) i = f (b.repr x i) := fun x i => by
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul a v => simp [hφ, hb, hb', Algebra.TensorProduct.basis_repr_tmul]
      | add x y hx hy => simp only [map_add, Finsupp.coe_add, Pi.add_apply, hx, hy]
    obtain ⟨ext, hext⟩ : ∃ ext : Module.End k (k ⊗[ℚ] V) → Module.End k' (k' ⊗[ℚ] V),
        ∀ π j, ext π (b' j) = φ (π (b j)) :=
      ⟨fun π => b'.constr k' fun j => φ (π (b j)), fun π j => b'.constr_basis _ _ _⟩
    have ext_φ : ∀ π x, ext π (φ x) = φ (π x) := fun π x => by
      conv_lhs => rw [← b.sum_repr x]
      conv_rhs => rw [← b.sum_repr x]
      simp only [map_sum, φ_smul, φ_b, map_smul, hext]
    obtain ⟨proj, hproj⟩ : ∃ proj : ℤ → Module.End k (k ⊗[ℚ] V), ∀ m x, proj m x =
        ((LinearEquiv.ofBijective (DirectSum.coeLinearMap μ.weight) μ.isInternal).symm x m :
          k ⊗[ℚ] V) :=
      ⟨fun m => (μ.weight m).subtype ∘ₗ DirectSum.component k ℤ (fun i => μ.weight i) m ∘ₗ
        (LinearEquiv.ofBijective (DirectSum.coeLinearMap μ.weight) μ.isInternal).symm.toLinearMap,
        fun _ _ => rfl⟩
    have proj_mem : ∀ m x, proj m x ∈ μ.weight m := fun m x => by rw [hproj]; exact Subtype.prop _
    have proj_same : ∀ n, ∀ v ∈ μ.weight n, proj n v = v := fun n v hv => by
      rw [hproj, μ.isInternal.ofBijective_coeLinearMap_of_mem hv]
    have proj_ne : ∀ n m, n ≠ m → ∀ v ∈ μ.weight n, proj m v = 0 := fun n m h v hv => by
      rw [hproj, μ.isInternal.ofBijective_coeLinearMap_of_mem_ne h hv]; rfl
    obtain ⟨s, hs⟩ : ∃ s : Finset ℤ, ∀ n, n ∉ s → μ.weight n = ⊥ :=
      ⟨(Submodule.finite_ne_bot_of_iSupIndep μ.isInternal.submodule_iSupIndep).toFinset,
        fun n hn => by simpa using hn⟩
    have sum_proj : ∀ x, ∑ m ∈ s, proj m x = x := fun x => by
      have hx : x ∈ ⨆ n, μ.weight n := μ.isInternal.submodule_iSup_eq_top ▸ Submodule.mem_top
      refine Submodule.iSup_induction (motive := fun x => ∑ m ∈ s, proj m x = x) _ hx
        (fun n v hv => ?_) (by simp)
        (fun x y hx hy => by simp only [map_add, Finset.sum_add_distrib, hx, hy])
      by_cases hn : n ∈ s
      · rw [Finset.sum_eq_single n (fun m _ hm => proj_ne n m (Ne.symm hm) v hv)
          (fun h => absurd hn h), proj_same n v hv]
      · simp [(Submodule.mem_bot k).1 (hs n hn ▸ hv)]
    obtain ⟨act, hact⟩ : ∃ act : k'ˣ → Module.End k' (k' ⊗[ℚ] V),
        ∀ c, act c = ∑ m ∈ s, (c : k') ^ m • ext (proj m) := ⟨_, fun _ => rfl⟩
    have act_φ : ∀ c n, ∀ v ∈ μ.weight n, act c (φ v) = (c : k') ^ n • φ v := fun c n v hv => by
      simp only [hact, LinearMap.sum_apply, LinearMap.smul_apply, ext_φ]
      by_cases hn : n ∈ s
      · rw [Finset.sum_eq_single n (fun m _ hm => by rw [proj_ne n m (Ne.symm hm) v hv, map_zero,
          smul_zero]) (fun h => absurd hn h), proj_same n v hv]
      · simp [(Submodule.mem_bot k).1 (hs n hn ▸ hv)]
    have act_act : ∀ c d : k'ˣ, c * d = 1 → ∀ x, act c (act d x) = x := fun c d hcd x => by
      suffices h : (act c).comp (act d) = LinearMap.id from LinearMap.congr_fun h x
      refine b'.ext fun j => ?_
      rw [← φ_b, ← sum_proj (b j)]
      simp only [map_sum, LinearMap.comp_apply, act_φ _ _ _ (proj_mem _ _), map_smul, smul_smul,
        LinearMap.id_apply]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← mul_zpow, ← Units.val_mul, show d * c = 1 from (mul_comm d c).trans hcd,
        Units.val_one, one_zpow, one_smul]
    let g : GeneralLinearGroup k' (k' ⊗[ℚ] V) := ⟨act c, act c⁻¹,
      LinearMap.ext fun x => act_act _ _ (mul_inv_cancel c) x,
      LinearMap.ext fun x => act_act _ _ (inv_mul_cancel c) x⟩
    refine ⟨g, ?_, fun n v hv => act_φ c n v hv⟩
    obtain ⟨ell, hell⟩ : ∃ ell : Module.Free.ChooseBasisIndex ℚ V ×
        Module.Free.ChooseBasisIndex ℚ V → LaurentPolynomial k, ∀ ij, ell ij =
          ∑ m ∈ s, LaurentPolynomial.C (b.repr (proj m (b ij.2)) ij.1) * LaurentPolynomial.T m :=
      ⟨_, fun _ => rfl⟩
    have hcoord : coord k' g = fun ij => LaurentPolynomial.eval₂ f c (ell ij) := funext fun ij => by
      change b'.repr (act c (b' ij.2)) ij.1 = _
      rw [← φ_b]
      simp only [hact, hell, LinearMap.sum_apply, LinearMap.smul_apply, ext_φ, map_sum, map_smul,
        Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, repr_φ, smul_eq_mul,
        LaurentPolynomial.eval₂_C_mul_T]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Units.val_zpow_eq_zpow_val, mul_comm]
    have hvan : ∀ Q : LaurentPolynomial k,
        (∀ c₀ : kˣ, LaurentPolynomial.eval₂ (RingHom.id k) c₀ Q = 0) → Q = 0 := fun Q hQ => by
      obtain ⟨N, p, hp⟩ := Q.exists_T_pow
      have hp0 : p = 0 := by
        apply Polynomial.eq_zero_of_infinite_isRoot
        refine Set.Infinite.mono (fun x (hx : x ≠ 0) => ?_)
          (Set.finite_singleton (0 : k)).infinite_compl
        have := congrArg (LaurentPolynomial.eval₂ (RingHom.id k) (Units.mk0 x hx)) hp
        rw [LaurentPolynomial.eval₂_toLaurent, map_mul, hQ, zero_mul] at this
        exact this
      rw [hp0, map_zero] at hp
      have := congrArg (· * LaurentPolynomial.T (-(N : ℤ))) hp
      rw [zero_mul, mul_assoc, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero,
        mul_one] at this
      exact this.symm
    intro P hP
    show MvPolynomial.aeval (coord k' g) P = 0
    have hQ : MvPolynomial.aeval ell P = 0 := by
      refine hvan _ fun c₀ => ?_
      obtain ⟨g₀, hg₀, hg₀v⟩ := μ.mem_points c₀
      have hc₀ : coord k g₀ = fun ij => LaurentPolynomial.eval₂ (RingHom.id k) c₀ (ell ij) :=
        funext fun ij => by
          change b.repr ((g₀ : Module.End k (k ⊗[ℚ] V)) (b ij.2)) ij.1 = _
          rw [← sum_proj (b ij.2)]
          simp only [hell, map_sum, LaurentPolynomial.eval₂_C_mul_T, RingHom.id_apply,
            hg₀v _ _ (proj_mem _ _), map_smul, Finsupp.coe_finsetSum, Finsupp.coe_smul,
            Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Units.val_zpow_eq_zpow_val, mul_comm]
      have := hg₀ P hP
      rw [hc₀] at this
      exact (congrArg (fun ψ => ψ P) (MvPolynomial.comp_aeval (R := ℚ) ell
        (LaurentPolynomial.eval₂ (RingHom.id k) c₀).toRatAlgHom)).trans this
    rw [hcoord]
    have e := congrArg (fun ψ => ψ P) (MvPolynomial.comp_aeval (R := ℚ) ell
      (LaurentPolynomial.eval₂ f c).toRatAlgHom)
    simp only [AlgHom.comp_apply, hQ, map_zero] at e
    exact e.symm
  { weight := fun n => Submodule.span k' (f.toRatAlgHom.toLinearMap.rTensor V '' μ.weight n)
    isInternal := by
      obtain ⟨g, -, hg⟩ := key (Units.mk0 2 two_ne_zero)
      refine (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2 ⟨?_, ?_⟩
      · have hinj : Function.Injective fun n : ℤ => (2 : k') ^ n := fun n m h => by
          have h' : ((2 : ℚ) ^ n : ℚ) = (2 : ℚ) ^ m :=
            Rat.cast_injective (α := k') (by push_cast; exact h)
          exact zpow_right_injective₀ (by norm_num) (by norm_num) h'
        refine ((Module.End.eigenspaces_iSupIndep (g : Module.End k' (k' ⊗[ℚ] V))).comp
          hinj).mono fun n => Submodule.span_le.2 ?_
        rintro _ ⟨v, hv, rfl⟩
        exact Module.End.mem_eigenspace_iff.2 (hg n v hv)
      · refine eq_top_iff.2 fun y _ => ?_
        have hφ : ∀ x : k ⊗[ℚ] V, f.toRatAlgHom.toLinearMap.rTensor V x ∈
            ⨆ n, Submodule.span k' (f.toRatAlgHom.toLinearMap.rTensor V '' μ.weight n) :=
          fun x => Submodule.iSup_induction _
            (motive := fun x => f.toRatAlgHom.toLinearMap.rTensor V x ∈
              ⨆ n, Submodule.span k' (f.toRatAlgHom.toLinearMap.rTensor V '' μ.weight n))
            (μ.isInternal.submodule_iSup_eq_top ▸ Submodule.mem_top)
            (fun n x hx => Submodule.mem_iSup_of_mem n (Submodule.subset_span ⟨x, hx, rfl⟩))
            (by simp) (fun x y hx hy => by simpa using add_mem hx hy)
        rw [← (Algebra.TensorProduct.basis k' (Module.Free.chooseBasis ℚ V)).sum_repr y]
        exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
          (by simpa using hφ (1 ⊗ₜ Module.Free.chooseBasis ℚ V j))
    mem_points := fun c => by
      obtain ⟨g, hgG, hg⟩ := key c
      refine ⟨g, hgG, fun n w hw => ?_⟩
      induction hw using Submodule.span_induction with
      | mem w hw => obtain ⟨v, hv, rfl⟩ := hw; exact hg n v hv
      | zero => simp
      | add x y _ _ hx hy => rw [map_add, hx, hy, smul_add]
      | smul r x _ hx => rw [map_smul, hx, smul_comm] }

/-- `C(k) → C(k')` induced by a field map `f : k → k'`: `[μ] ↦ [f_* μ]`, well defined because
`f_*(g μ g⁻¹) = f(g) (f_* μ) f(g)⁻¹` with `f(g) ∈ G(k')` (the equations of `G` are rational).
See more: Clay Math. Proc. 4 (Milne), p. 343, unnumbered ('The reflex field').
See more: Milne, *Introduction to Shimura Varieties*, p. 111, prose.
Catalogue: nt-def-set-c-k-of-conjugacy-classes-of-cocharacters. -/
def cocharacterClasses.map {k k' : Subfield ℂ} (f : k →+* k') :
    cocharacterClasses G k → cocharacterClasses G k' :=
  Quot.lift (fun μ => Quot.mk _ (μ.map f)) fun μ ν ⟨g, hg, hgν⟩ => Quot.sound <| by
    classical
    set φ := f.toRatAlgHom.toLinearMap.rTensor V with hφ
    set b := Algebra.TensorProduct.basis k (Module.Free.chooseBasis ℚ V) with hb
    set b' := Algebra.TensorProduct.basis k' (Module.Free.chooseBasis ℚ V) with hb'
    have φ_smul : ∀ (r : k) (x : k ⊗[ℚ] V), φ (r • x) = f r • φ x := fun r x => by
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul a v => simp [hφ, TensorProduct.smul_tmul']
      | add x y hx hy => simp only [smul_add, map_add, hx, hy]
    have φ_b : ∀ j, φ (b j) = b' j := fun j => by simp [hφ, hb, hb']
    have repr_φ : ∀ x i, b'.repr (φ x) i = f (b.repr x i) := fun x i => by
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul a v => simp [hφ, hb, hb', Algebra.TensorProduct.basis_repr_tmul]
      | add x y hx hy => simp only [map_add, Finsupp.coe_add, Pi.add_apply, hx, hy]
    have hcg : coord k' (glMap f.toRatAlgHom g) = f.toRatAlgHom ∘ coord k g := by
      have hc : ∀ (A : Type) [CommRing A] [Algebra ℚ A] (g : GeneralLinearGroup A (A ⊗[ℚ] V))
          ij, coord A g ij = (toMatrixGL A g : Matrix _ _ A) ij.1 ij.2 := by
        intro A _ _ g ij
        simp [coord, toMatrixGL, Matrix.GeneralLinearGroup.toLin, congrLinearEquiv]
      funext ij
      simp [hc, glMap]
    have hgφ : ∀ x, (glMap f.toRatAlgHom g : Module.End k' (k' ⊗[ℚ] V)) (φ x) =
        φ ((g : Module.End k (k ⊗[ℚ] V)) x) := fun x => by
      have hgb : ∀ j, (glMap f.toRatAlgHom g : Module.End k' (k' ⊗[ℚ] V)) (b' j) =
          φ ((g : Module.End k (k ⊗[ℚ] V)) (b j)) := fun j =>
        b'.repr.injective <| Finsupp.ext fun i => by
          rw [repr_φ]
          exact congrFun hcg (i, j)
      conv_lhs => rw [← b.sum_repr x]
      conv_rhs => rw [← b.sum_repr x]
      simp only [map_sum, φ_smul, φ_b, map_smul, hgb]
    refine ⟨glMap f.toRatAlgHom g, fun P hP => ?_, fun n => ?_⟩
    · show MvPolynomial.aeval (coord k' (glMap f.toRatAlgHom g)) P = 0
      rw [hcg]
      show MvPolynomial.aeval (fun i => f.toRatAlgHom (coord k g i)) P = 0
      rw [← MvPolynomial.comp_aeval, AlgHom.comp_apply, hg P hP, map_zero]
    · show Submodule.span k' (φ '' ν.weight n) =
        (Submodule.span k' (φ '' μ.weight n)).map (glMap f.toRatAlgHom g : Module.End k' _)
      rw [Submodule.map_span, hgν n, Submodule.map_coe, Set.image_image, Set.image_image]
      exact congrArg (Submodule.span k') (Set.image_congr fun x _ => (hgφ x).symm)

/-- The base change `Cocharacter G k → Cocharacter G k'` for `k ≤ k'`.
See more: Clay Math. Proc. 4 (Milne), p. 343, unnumbered ('The reflex field').
See more: Milne, *Introduction to Shimura Varieties*, p. 111, prose.
Catalogue: nt-def-set-c-k-of-conjugacy-classes-of-cocharacters. -/
abbrev Cocharacter.baseChange {k k' : Subfield ℂ} (h : k ≤ k') (μ : Cocharacter G k) :
    Cocharacter G k' :=
  μ.map (Subfield.inclusion h)

/-- The map `C(k) → C(k')` for `k ≤ k'`.
See more: Clay Math. Proc. 4 (Milne), p. 343, unnumbered ('The reflex field').
See more: Milne, *Introduction to Shimura Varieties*, p. 111, prose.
Catalogue: nt-def-set-c-k-of-conjugacy-classes-of-cocharacters. -/
abbrev cocharacterClasses.baseChange {k k' : Subfield ℂ} (h : k ≤ k') :
    cocharacterClasses G k → cocharacterClasses G k' :=
  cocharacterClasses.map (Subfield.inclusion h)

/-- The action of `σ ∈ Aut(k'/k)` on `C(k')`: `[μ] ↦ [σ_* μ]`. Only `σ` as a field automorphism
of `k'` enters; for `k ≤ k'` the `k`-algebra structure is `(Subfield.inclusion h).toAlgebra`.
See more: Clay Math. Proc. 4 (Milne), p. 343, unnumbered ('The reflex field').
See more: Milne, *Introduction to Shimura Varieties*, p. 111, prose.
Catalogue: nt-def-set-c-k-of-conjugacy-classes-of-cocharacters. -/
def cocharacterClasses.galoisAction {k k' : Subfield ℂ} [Algebra k k'] (σ : k' ≃ₐ[k] k') :
    cocharacterClasses G k' → cocharacterClasses G k' :=
  cocharacterClasses.map (σ : k' →+* k')

/-- `r(T, μ) : Res_{E/ℚ} 𝔾_m → T` for `T = H ⊆ GL(V)` and `μ` defined over `E`: natural maps
`(E ⊗ A)ˣ → H(A)` with `r(y) = ∏_σ τ_σ(μ(τ_σ⁻¹ y_σ))` on `ℂ`-points, `y_σ` the image of `y` under
`e ⊗ z ↦ σ(e) z`, for every choice of `τ_σ ∈ Aut(ℂ)` extending `σ : E → ℂ`. The same `r(T, μ)`
and `ℂ`-point formula as `ShimuraDatum.ReciprocityHom` (`Canon.AlgebraicGeometry.Shimura.Datum`),
stated there over a group functor; this one is stated over an `AlgebraicSubgroup ℚ V`.
See more: Clay Math. Proc. 4 (Milne), equation (52), p. 345.
See more: Clay Math. Proc. 4 (Milne), equation (52), p. 345.
See more: Milne, *Introduction to Shimura Varieties*, p. 114, formula (60).
Catalogue: nt-con-the-homomorphism-r-t-attached-to-a-torus-and-a-cocharacter. -/
structure TorusReciprocity (H : AlgebraicSubgroup ℚ V) (E : Subfield ℂ) [FiniteDimensional ℚ E]
    (μ : ℂˣ →* GeneralLinearGroup ℂ (ℂ ⊗[ℚ] V)) where
  /-- The map on `A`-points. -/
  app : ∀ (A : Type) [CommRing A] [Algebra ℚ A], (E ⊗[ℚ] A)ˣ →* GeneralLinearGroup A (A ⊗[ℚ] V)
  /-- `r` lands in `H`. -/
  app_mem : ∀ (A : Type) [CommRing A] [Algebra ℚ A] (y : (E ⊗[ℚ] A)ˣ), app A y ∈ H.points A
  /-- `r` is natural in `A`. -/
  natural : ∀ (A B : Type) [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B]
    (f : A →ₐ[ℚ] B) (y : (E ⊗[ℚ] A)ˣ), glMap f (app A y) =
      app B (Units.map (Algebra.TensorProduct.map (AlgHom.id ℚ E) f : E ⊗[ℚ] A →* E ⊗[ℚ] B) y)
  /-- The value on `ℂ`-points. -/
  app_complex : ∀ τ : (E →ₐ[ℚ] ℂ) → ℂ ≃ₐ[ℚ] ℂ, (∀ σ (x : E), τ σ x = σ x) →
    ∀ y : (E ⊗[ℚ] ℂ)ˣ, app ℂ y = ((Finset.univ : Finset (E →ₐ[ℚ] ℂ)).toList.map fun σ =>
      glMap ((τ σ : ℂ ≃ₐ[ℚ] ℂ) : ℂ →ₐ[ℚ] ℂ) (μ (Units.map ((τ σ).symm : ℂ →* ℂ)
        (Units.map (Algebra.TensorProduct.productMap σ (AlgHom.id ℚ ℂ) : E ⊗[ℚ] ℂ →* ℂ) y)))).prod

/-- `r_x : 𝔸_E^× → T(𝔸_ℚ) → T(𝔸_f)`, the composite of `r(T, μ_x)` with the projection to the finite
adèles, `𝔸_E^× = (E ⊗ 𝔸_ℚ)ˣ`.
See more: Clay Math. Proc. 4 (Milne), equation (53), p. 345-346.
See more: Clay Math. Proc. 4 (Milne), equation (53), p. 345.
See more: Milne, *Introduction to Shimura Varieties*, p. 114, formula (61).
Catalogue: nt-con-the-homomorphism-r-x-attached-to-a-special-pair. -/
def TorusReciprocity.finiteAdelic {H : AlgebraicSubgroup ℚ V} {E : Subfield ℂ}
    [FiniteDimensional ℚ E] {μ : ℂˣ →* GeneralLinearGroup ℂ (ℂ ⊗[ℚ] V)}
    (r : TorusReciprocity H E μ) : (E ⊗[ℚ] 𝔸)ˣ →* GeneralLinearGroup 𝔸f (𝔸f ⊗[ℚ] V) :=
  (glMap (AlgHom.snd ℚ (InfiniteAdeleRing ℚ) 𝔸f)).comp (r.app 𝔸)

variable (G h)

attribute [local instance] ComplementaryLemmas.ShimuraDatum.ShimuraPoints.topology in
/-- The connected component of `[h, 1]` in `Sh_K(ℂ)`.
See more: Clay Math. Proc. 4 (Milne), §14, unnumbered, 'Shimura varieties of abelian type', citing
Deligne 1979, 2.7.10.
See more: Milne, *Introduction to Shimura Varieties*, p. 127, unnumbered (citing Deligne 1979,
2.7.10) (§ Shimura varieties of abelian type).
Catalogue: nt-def-canonical-model-of-a-connected-shimura-variety. -/
def connectedComponentPoints (K : Subgroup (GeneralLinearGroup 𝔸f (𝔸f ⊗[ℚ] V))) :
    Set (ShimuraPoints G h K) :=
  connectedComponent (ShimuraPoints.mkConj 1 1)

end ShimuraDatum
