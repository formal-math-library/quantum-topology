import Canon.AlgebraicTopology.KTheory.Global.Connective
import Canon.AlgebraicTopology.KTheory.Global.Connective.Subspectrum
import Canon.AlgebraicTopology.Spectrum.Orthogonal.Examples
import Canon.Lemmas.FoundationalLemmas.GlobalKTheory.KuLevels
import Canon.Lemmas.GlobalKTheory.Conjugation
import Canon.Lemmas.GlobalKTheory.Examples
import Canon.Lemmas.GlobalKTheory.Permanent
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Tests for `ku`

The levels, the two points of `ku(0)`, the unit, products and images of explicit lines, the
inner product of the polynomial model, the conjugation automorphism and its fixed part.
-/

noncomputable section

namespace GlobalKTheoryConnectiveSanity

open CategoryTheory MvPolynomial
open scoped InnerProductSpace OnePoint Matrix TensorProduct
open GlobalKTheory

/-- The level at `ℝⁿ` is the labelled configuration space `C(Sym(ℂⁿ), Sⁿ)` with its topology. -/
theorem level_eq (n : ℕ) :
    ku.obj.X n = LabelledConfiguration (Fock n) (OnePoint (Fin n → ℝ)) ∞ ∧
      (ku.obj.top n : TopologicalSpace (Level n)) = LabelledConfiguration.instTopologicalSpace _ :=
  ⟨rfl, rfl⟩

/-- The levels are Hausdorff. -/
theorem t2Space_level (n : ℕ) : @T2Space (ku.obj.X n) (ku.obj.top n) :=
  GlobalKTheory.t2Space_level n

/-- The unit of `ku` is not the basepoint. -/
theorem ι_ne_base : ku.obj.ι ≠ ku.obj.base 0 := fun h => by
  have h' := congrArg (fun E : Level 0 => E.space ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ))) h
  change (unitPoint 0 ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ))).space _ = ⊥ at h'
  rw [space_unitPoint, if_pos rfl, Submodule.span_singleton_eq_bot] at h'
  exact one_ne_zero (α := MvPolynomial (Fin 0) ℂ) h'

/-- `ku(0)` has exactly two points, the basepoint and the unit. -/
theorem eq_base_or_ι (E : ku.obj.X 0) : E = ku.obj.base 0 ∨ E = ku.obj.ι := by
  change Level 0 at E
  show E = levelBase 0 ∨ E = unitPoint 0 ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ))
  have hfock : ∀ f : Fock 0, ∃ c : ℂ, f = c • 1 := fun f =>
    ⟨coeff 0 (Fock.poly f), by
      show Fock.poly f = coeff 0 (Fock.poly f) • (1 : MvPolynomial (Fin 0) ℂ)
      rw [smul_eq_C_mul, mul_one]
      exact eq_C_of_isEmpty _⟩
  by_cases h : E.space ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ)) = ⊥
  · refine Or.inl (level_ext fun w => ?_)
    rw [Subsingleton.elim w 0, h]
    rfl
  · refine Or.inr (level_ext fun w => ?_)
    rw [Subsingleton.elim w 0, space_unitPoint, if_pos rfl]
    refine le_antisymm (fun x _ => ?_) ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)
    · obtain ⟨c, rfl⟩ := hfock x
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    · obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
      obtain ⟨c, rfl⟩ := hfock x
      have hc : c ≠ 0 := fun hc => hx0 (by rw [hc, zero_smul])
      simpa [hc] using Submodule.smul_mem _ c⁻¹ hx

/-- The unit map sends `v` to the line of `1` labelled `v`. -/
theorem unit_space (n : ℕ) (v w : Fin n → ℝ) :
    (show Level n from ku.obj.σ 0 n n (Nat.zero_add n) ku.obj.ι (v : OnePoint (Fin n → ℝ))).space
      (w : OnePoint (Fin n → ℝ)) = if w = v then ℂ ∙ (1 : Fock n) else ⊥ := by
  show (levelMul (Nat.zero_add n) (unitPoint 0 ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ)))
    (unitPoint n v)).space _ = _
  rw [levelMul_unit_left, space_unitPoint]

/-- The unit map sends the point at infinity to the basepoint. -/
theorem unit_infty (n : ℕ) :
    ku.obj.σ 0 n n (Nat.zero_add n) ku.obj.ι ∞ = ku.obj.base n :=
  ku.obj.σ_infty 0 n n _ _

/-- An inclusion of variables sends a power of a variable to the power of its image. -/
theorem incl_varPow {n k : ℕ} (e : Fin n → Fin k) (i : Fin n) (j : ℕ) :
    Fock.incl e (varPow i j) = varPow (e i) j := by
  have h : rename e ((X i : MvPolynomial (Fin n) ℂ) ^ j) = X (e i) ^ j := by
    rw [map_pow, rename_X]
  exact h

/-- Exchanging the coordinates sends the variable `X₀` to `X₁`. -/
theorem act_swap (A : Matrix.orthogonalGroup (Fin 2) ℝ) (hA : A.1 = !![0, 1; 1, 0]) :
    Fock.act A.1 (varPow (0 : Fin 2) 1) = varPow (1 : Fin 2) 1 := by
  have h : Fock.subst A.1 ((X 0 : MvPolynomial (Fin 2) ℂ) ^ 1) = X 1 ^ 1 := by
    simp [Fock.subst, hA]
  exact h

/-- The line of `X` at the label `a` times the line of `X` at the label `b` is the line of
`X₀ X₁` at the label `(a, b)`. -/
theorem mul_lines (a b : Fin 1 → ℝ) :
    (show Level 2 from ku.obj.μ 1 1 2 rfl
      (labelledLines (r := 1) (fun _ => varPow 0 1) (fun x y h => absurd (Subsingleton.elim x y) h)
        fun _ => a)
      (labelledLines (r := 1) (fun _ => varPow 0 1) (fun x y h => absurd (Subsingleton.elim x y) h)
        fun _ => b)).space ((![a 0, b 0] : Fin 2 → ℝ) : OnePoint (Fin 2 → ℝ)) =
      ℂ ∙ (varPow (0 : Fin 2) 1 * varPow (1 : Fin 2) 1) := by
  show (levelMul (rfl : 1 + 1 = 2) _ _).space _ = _
  rw [space_levelMul, space_labelledLines, space_labelledLines]
  have hl : (![a 0, b 0] : Fin 2 → ℝ) ∘ Fock.inlIdx (rfl : 1 + 1 = 2) = a :=
    funext fun i => by rw [Subsingleton.elim i 0]; rfl
  have hr : (![a 0, b 0] : Fin 2 → ℝ) ∘ Fock.inrIdx (rfl : 1 + 1 = 2) = b :=
    funext fun i => by rw [Subsingleton.elim i 0]; rfl
  simp only [hl, hr, iSup_unique]
  rw [subspaceProduct, Submodule.map_span, Submodule.map_span, Submodule.span_mul_span,
    Set.image_singleton, Set.image_singleton, Set.singleton_mul_singleton]
  simp only [AlgHom.toLinearMap_apply, incl_varPow]
  rfl

/-- Exchanging the coordinates of `ℝ²` moves the line of `X₀` at `(1, 0)` to the line of `X₁` at
`(0, 1)`. -/
theorem act_line (A : Matrix.orthogonalGroup (Fin 2) ℝ) (hA : A.1 = !![0, 1; 1, 0]) :
    (show Level 2 from ku.obj.act 2 A
      (labelledLines (r := 1) (fun _ => varPow (0 : Fin 2) 1)
        (fun x y h => absurd (Subsingleton.elim x y) h) fun _ => ![1, 0])).space
      ((![0, 1] : Fin 2 → ℝ) : OnePoint (Fin 2 → ℝ)) = ℂ ∙ varPow (1 : Fin 2) 1 := by
  show (levelAct A _).space _ = _
  rw [space_levelAct, space_labelledLines]
  have hl : A.1ᵀ *ᵥ ![0, 1] = ![1, 0] := by
    rw [hA]
    funext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct]
  simp only [hl, iSup_unique]
  rw [Submodule.map_span, Set.image_singleton]
  simp only [AlgHom.toLinearMap_apply, act_swap A hA]

/-- The identification of the symmetric algebra of `ℂⁿ` with polynomials. -/
def toPoly (n : ℕ) : SymmetricAlgebra ℂ (EuclideanSpace ℂ (Fin n)) →ₐ[ℂ] MvPolynomial (Fin n) ℂ :=
  SymmetricAlgebra.lift
    { toFun := fun v => Fock.linearForm fun i => v i
      map_add' := fun v w => by simp [Fock.linearForm, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        simp [Fock.linearForm, smul_eq_C_mul, Finset.mul_sum, mul_assoc] }

/-- The identification on a vector. -/
theorem toPoly_ι {n : ℕ} (v : EuclideanSpace ℂ (Fin n)) :
    toPoly n (SymmetricAlgebra.ι ℂ _ v) = Fock.linearForm fun i => v i :=
  SymmetricAlgebra.lift_ι_apply _ _

/-- The identification is an isomorphism. -/
theorem toPoly_bijective (n : ℕ) : Function.Bijective (toPoly n) := by
  set e : MvPolynomial (Fin n) ℂ →ₐ[ℂ] SymmetricAlgebra ℂ (EuclideanSpace ℂ (Fin n)) :=
    aeval fun i => SymmetricAlgebra.ι ℂ _ (EuclideanSpace.single i (1 : ℂ))
  have h1 : (toPoly n).comp e = AlgHom.id ℂ _ := MvPolynomial.algHom_ext fun i => by
    simp [e, toPoly_ι, Fock.linearForm, apply_ite C]
  have h2 : e.comp (toPoly n) = AlgHom.id ℂ _ := SymmetricAlgebra.algHom_ext <| by
    refine (EuclideanSpace.basisFun (Fin n) ℂ).toBasis.ext
      fun i => ?_
    simp [e, toPoly_ι, Fock.linearForm, apply_ite C]
  exact Function.bijective_iff_has_inverse.2
    ⟨e, fun x => AlgHom.congr_fun h2 x, fun x => AlgHom.congr_fun h1 x⟩

/-- The polynomial model gives the invariant inner product of the symmetric algebra of `ℂⁿ`:
permanents on products of vectors. -/
def hermitianForm (n : ℕ) : SymmetricAlgebra.HermitianForm (EuclideanSpace ℂ (Fin n)) where
  form :=
    LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ)
      (fun p q => ⟪Fock.poly.symm (toPoly n p), Fock.poly.symm (toPoly n q)⟫_ℂ)
      (fun _ _ _ => by simp only [map_add, inner_add_left])
      (fun c _ _ => by simp only [map_smul, inner_smul_left]; rfl)
      (fun _ _ _ => by simp only [map_add, inner_add_right])
      fun c _ _ => by simp only [map_smul, inner_smul_right]; rfl
  form_prod_ι m m' v w := by
    show Fock.pairing (toPoly n _) (toPoly n _) = _
    rw [map_prod, map_prod]
    simp only [toPoly_ι]
    rw [Fock.pairing_prod_linearForm]
    simp only [PiLp.inner_apply, RCLike.inner_apply']

/-- `X²` has squared norm two and is orthogonal to `X`. -/
theorem inner_values :
    ⟪varPow (0 : Fin 1) 2, varPow (0 : Fin 1) 2⟫_ℂ = 2 ∧
      ⟪varPow (0 : Fin 1) 2, varPow (0 : Fin 1) 1⟫_ℂ = 0 := by
  refine ⟨?_, ?_⟩ <;> rw [inner_varPow] <;> simp

/-- The lines of `1` and of `1 + X` are not orthogonal, so no configuration contains both with
different labels. -/
theorem not_configuration (E : Level 1) (a b : OnePoint (Fin 1 → ℝ)) (hab : a ≠ b)
    (ha : (1 : Fock 1) ∈ E.space a) (hb : (1 : Fock 1) + varPow 0 1 ∈ E.space b) : False := by
  have h := (E.pairwise_isOrtho hab).inner_eq ha hb
  have e : (1 : Fock 1) = varPow 0 0 := by
    show (1 : MvPolynomial (Fin 1) ℂ) = X 0 ^ 0
    rw [pow_zero]
  rw [inner_add_right, e, inner_varPow, inner_varPow] at h
  simp at h

/-- The identification of the symmetric algebra of `ℂⁿ` with the polynomial model, linearly. -/
def symEquiv (n : ℕ) : SymmetricAlgebra ℂ (EuclideanSpace ℂ (Fin n)) ≃ₗ[ℂ] Fock n :=
  ((AlgEquiv.ofBijective (toPoly n) (toPoly_bijective n)).trans Fock.poly.symm).toLinearEquiv

/-- Juxtaposition of vectors is the product in disjoint variables. -/
theorem symEquiv_symAppend {n m : ℕ} (a : SymmetricAlgebra ℂ (EuclideanSpace ℂ (Fin n)))
    (b : SymmetricAlgebra ℂ (EuclideanSpace ℂ (Fin m))) :
    symEquiv (n + m) (ConnectiveKTheory.symAppend n m (a ⊗ₜ[ℂ] b)) =
      Fock.mulMap rfl (symEquiv n a) (symEquiv m b) := by
  rw [ConnectiveKTheory.symAppend, Algebra.TensorProduct.productMap_apply_tmul]
  show toPoly (n + m) (_ * _) =
    rename (Fock.inlIdx rfl) (toPoly n a) * rename (Fock.inrIdx rfl) (toPoly m b)
  rw [map_mul]
  congr 1
  · refine AlgHom.congr_fun (φ₁ := (toPoly (n + m)).comp (SymmetricAlgebra.lift _))
      (φ₂ := (rename (Fock.inlIdx rfl)).comp (toPoly n)) ?_ a
    refine SymmetricAlgebra.algHom_ext <| (EuclideanSpace.basisFun (Fin n) ℂ).toBasis.ext
      fun i => ?_
    simp [toPoly_ι, Fock.linearForm, Fock.inlIdx, apply_ite C]
  · refine AlgHom.congr_fun (φ₁ := (toPoly (n + m)).comp (SymmetricAlgebra.lift _))
      (φ₂ := (rename (Fock.inrIdx rfl)).comp (toPoly m)) ?_ b
    refine SymmetricAlgebra.algHom_ext <| (EuclideanSpace.basisFun (Fin m) ℂ).toBasis.ext
      fun i => ?_
    simp [toPoly_ι, Fock.linearForm, Fock.inrIdx, apply_ite C]

/-- The action through the symmetric algebra is the substitution. -/
theorem symEquiv_symMap {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (a : SymmetricAlgebra ℂ (EuclideanSpace ℂ (Fin n))) :
    symEquiv n (ConnectiveKTheory.symMap A a) = Fock.act A (symEquiv n a) := by
  show toPoly n (ConnectiveKTheory.symMap A a) = Fock.subst A (toPoly n a)
  refine AlgHom.congr_fun (φ₁ := (toPoly n).comp (ConnectiveKTheory.symMap A))
    (φ₂ := (Fock.subst A).comp (toPoly n)) ?_ a
  refine SymmetricAlgebra.algHom_ext <| (EuclideanSpace.basisFun (Fin n) ℂ).toBasis.ext
    fun i => ?_
  simp [ConnectiveKTheory.symMap, toPoly_ι, Fock.linearForm, Fock.subst,
    apply_ite C, Matrix.toLpLin_apply]

/-- `ku` satisfies the description of connective K-theory by labelled configurations. -/
def kuConnectiveKTheory : ConnectiveKTheory :=
  { ku.obj with
    Sym := Fock
    symEquiv := symEquiv
    form := hermitianForm
    inner_symEquiv := fun _ _ _ => rfl
    level := fun _ => Homeomorph.refl _
    level_base := fun _ => rfl
    level_unit := fun n v => by
      show levelMul (Nat.zero_add n) (unitPoint 0 ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ)))
        (unitPoint n (v : OnePoint (Fin n → ℝ))) = _
      rw [levelMul_unit_left]
      refine level_ext fun w => ?_
      classical
      rw [space_unitPoint]
      show _ = if _ then _ else _
      simp only [OnePoint.coe_eq_coe, show symEquiv n 1 = 1 from map_one (toPoly n)]
    level_μ := fun n m x y k => by
      change Level n at x
      change Level m at y
      show (levelMul rfl x y).space k = (OrthogonalConfiguration.space
        (LabelledConfiguration.mul ∞ (fun a b => OnePoint.sphereSmash n m (a, b)) x y) k).map _
      induction k using OnePoint.rec with
      | infty =>
        rw [(levelMul rfl x y).space_basepoint,
          (LabelledConfiguration.mul ∞ _ x y).space_basepoint, Submodule.map_bot]
      | coe w =>
        classical
        rw [space_levelMul]
        show _ = Submodule.map _ (if _ then _ else _)
        rw [if_neg (OnePoint.coe_ne_infty w)]
        refine le_antisymm ?_ ?_
        · refine fun z hz => subspaceProduct_induction rfl
            (C := fun z => z ∈ Submodule.map _ _) (fun a ha b hb => ?_)
            (fun _ _ => Submodule.add_mem _) hz
          refine ⟨a ⊗ₜ[ℂ] b, Submodule.mem_iSup_of_mem
            ⟨((w ∘ Fock.inlIdx rfl : Fin n → ℝ), (w ∘ Fock.inrIdx rfl : Fin m → ℝ)),
              congrArg OnePoint.some (Fin.append_castAdd_natAdd)⟩
            (Submodule.apply_mem_map₂ _ ha hb), ?_⟩
          show symEquiv (n + m) (ConnectiveKTheory.symAppend n m _) = _
          rw [TensorProduct.map_tmul, symEquiv_symAppend]
          simp
        · rw [Submodule.map_le_iff_le_comap]
          refine iSup_le fun p => Submodule.map₂_le.2 fun a ha b hb => ?_
          obtain ⟨⟨p, q⟩, hp⟩ := p
          induction p using OnePoint.rec with
          | infty => exact absurd hp.symm (OnePoint.coe_ne_infty w)
          | coe p =>
            induction q using OnePoint.rec with
            | infty => exact absurd hp.symm (OnePoint.coe_ne_infty w)
            | coe q =>
              have hw : Fin.append p q = w := OnePoint.coe_injective hp
              subst hw
              have hl : Fin.append p q ∘ Fock.inlIdx rfl = p :=
                funext fun i => Fin.append_left p q i
              have hr : Fin.append p q ∘ Fock.inrIdx rfl = q :=
                funext fun i => Fin.append_right p q i
              rw [Submodule.mem_comap, hl, hr]
              show symEquiv (n + m) (ConnectiveKTheory.symAppend n m _) ∈ _
              rw [TensorProduct.mk_apply, TensorProduct.map_tmul, symEquiv_symAppend]
              simpa using mulMap_mem_subspaceProduct rfl ha hb
    level_act := fun n A x k => by
      change Level n at x
      show (levelAct A x).space _ = (x.space k).map _
      have hA : A.1ᵀ * A.1 = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).1 A.2
      induction k using OnePoint.rec with
      | infty =>
        rw [OnePoint.map_infty, (levelAct A x).space_basepoint, x.space_basepoint,
          Submodule.map_bot]
      | coe w =>
        rw [OnePoint.map_some, space_levelAct, Matrix.mulVec_mulVec, hA, Matrix.one_mulVec]
        exact congrArg (Submodule.map · _) (LinearMap.ext fun a =>
          ((symEquiv_symMap A.1 _).trans (by simp)).symm) }

/-- The configuration model and the specification have the same underlying ring spectrum. -/
theorem kuConnectiveKTheory_eq : kuConnectiveKTheory.toMatrixGroupRingSpectrum = ku.obj :=
  rfl

/-- A unit point is fixed by the conjugation. -/
theorem levelConj_unitPoint (n : ℕ) (v : OnePoint (Fin n → ℝ)) :
    levelConj (unitPoint n v) = unitPoint n v := by
  classical
  refine (levelConj_eq_self_iff _).2 fun a x hx => ?_
  change x ∈ (if a = v ∧ a ≠ ∞ then ℂ ∙ (1 : Fock n) else ⊥) at hx
  show _ ∈ (if a = v ∧ a ≠ ∞ then ℂ ∙ (1 : Fock n) else ⊥)
  split_ifs at hx ⊢
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
    rw [LinearMap.map_smulₛₗ, Fock.conj_one]
    exact Submodule.mem_span_singleton.2 ⟨_, rfl⟩
  · rw [Submodule.mem_bot] at hx
    rw [hx, map_zero]
    exact Submodule.zero_mem _

/-- The conjugation `ψ` as an endomorphism of the ultra-commutative ring spectrum `ku`. -/
def psi : ku ⟶ ku :=
  ObjectProperty.homMk
    { f := fun _ => levelConj
      continuous_f := continuous_levelConj
      f_base := fun n => (levelConj_eq_self_iff (levelBase n)).2 fun a x hx => by
        change x ∈ (⊥ : Submodule ℂ (Fock n)) at hx
        rw [Submodule.mem_bot] at hx
        rw [hx, map_zero]
        exact Submodule.zero_mem _
      f_act := fun _ A E => levelConj_levelAct A E
      f_σ := fun n m k h E v => by
        exact (levelConj_levelMul h E (unitPoint m v)).trans
          (congrArg (levelMul h (levelConj E)) (levelConj_unitPoint m v))
      f_μ := fun _ _ _ h E F => levelConj_levelMul h E F
      f_ι := levelConj_unitPoint 0 _ }

/-- The line of `1 + c X` at the label `1`. -/
def skewLine (c : ℂ) : ku.obj.X 1 :=
  labelledLines (r := 1) (fun _ => (1 : Fock 1) + c • varPow 0 1)
    (fun x y h => absurd (Subsingleton.elim x y) h) fun _ => ![1]

/-- The subspace of `skewLine` at its label. -/
theorem space_skewLine (c : ℂ) :
    (show Level 1 from skewLine c).space ((![1] : Fin 1 → ℝ) : OnePoint (Fin 1 → ℝ)) =
      ℂ ∙ ((1 : Fock 1) + c • varPow 0 1) := by
  show (labelledLines _ _ _).space _ = _
  rw [space_labelledLines]
  simp only [iSup_unique]

/-- The conjugate of the line of `1 + iX` is another line, so `ψ` moves it. -/
theorem psi_skewLine_ne : psi.hom.f 1 (skewLine Complex.I) ≠ skewLine Complex.I := fun h => by
  have hmem := (levelConj_eq_self_iff _).1 h ((![1] : Fin 1 → ℝ) : OnePoint (Fin 1 → ℝ))
    ((1 : Fock 1) + Complex.I • varPow 0 1)
    ((space_skewLine _).ge (Submodule.mem_span_singleton_self _))
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 ((space_skewLine _).le hmem)
  have h1 := congrArg (fun x => coeff 0 (Fock.poly x)) ha
  have h2 := congrArg (fun x => coeff (Finsupp.single (0 : Fin 1) 1) (Fock.poly x)) ha
  change coeff 0 (a • (1 + Complex.I • (X 0 : MvPolynomial (Fin 1) ℂ) ^ 1)) =
    coeff 0 (MvPolynomial.map (starRingEnd ℂ)
      (1 + Complex.I • (X 0 : MvPolynomial (Fin 1) ℂ) ^ 1)) at h1
  change coeff (Finsupp.single (0 : Fin 1) 1)
      (a • (1 + Complex.I • (X 0 : MvPolynomial (Fin 1) ℂ) ^ 1)) =
    coeff (Finsupp.single (0 : Fin 1) 1) (MvPolynomial.map (starRingEnd ℂ)
      (1 + Complex.I • (X 0 : MvPolynomial (Fin 1) ℂ) ^ 1)) at h2
  simp [coeff_map, coeff_one] at h1 h2
  rw [h1] at h2
  simp [Complex.ext_iff] at h2
  norm_num at h2

/-- The conjugation fixes the complexified line of `1 + X`. -/
theorem levelConj_skewLine_one : levelConj (skewLine 1) = skewLine 1 := level_ext fun w => by
  show Submodule.map (Fock.conj 1) ((labelledLines (r := 1) _ _ _).space _) =
    (labelledLines (r := 1) _ _ _).space _
  rw [space_labelledLines]
  simp only [Submodule.map_iSup, Submodule.map_span, Set.image_singleton]
  have e : Fock.conj 1 ((1 : Fock 1) + (1 : ℂ) • varPow 0 1) = 1 + (1 : ℂ) • varPow 0 1 := by
    rw [map_add, Fock.conj_one, LinearMap.map_smulₛₗ, map_one]
    refine congrArg (fun x => (1 : Fock 1) + (1 : ℂ) • x) ?_
    show MvPolynomial.map (starRingEnd ℂ) ((X 0 : MvPolynomial (Fin 1) ℂ) ^ 1) = X 0 ^ 1
    rw [map_pow, map_X]
  rw [e]

/-- Morphisms with the same maps are equal. -/
theorem hom_ext' {R S : OrthogonalRingSpectrum.{0}} {φ χ : R ⟶ S} (h : φ.f = χ.f) : φ = χ := by
  rcases φ with ⟨⟨a, _, _, _, _⟩, _, _⟩
  rcases χ with ⟨⟨a', _, _, _, _⟩, _, _⟩
  cases h
  rfl

/-- `ψ` is an automorphism of order two. -/
theorem psi_order_two : psi ≫ psi = 𝟙 ku ∧ psi ≠ 𝟙 ku := by
  refine ⟨ObjectProperty.hom_ext _ (hom_ext' (funext fun n => funext
    fun E => levelConj_levelConj E)), fun h => psi_skewLine_ne ?_⟩
  rw [h]
  rfl

/-- The configurations fixed by `ψ`, which are the complexified configurations of real
subspaces. -/
def psiFixed : UltraCommutativeRingSpectrum.{0} :=
  ku.sub (fun n => {E : Level n | levelConj E = E}) (fun n => psi.hom.f_base n)
    (fun m v => (psi.hom.f_σ 0 m m (Nat.zero_add m) ku.obj.ι v).trans
      (congrArg (ku.obj.σ 0 m m (Nat.zero_add m) · v) psi.hom.f_ι))
    psi.hom.f_ι
    (fun n A E hE => (psi.hom.f_act n A E).trans (congrArg (ku.obj.act n A) hE))
    fun n m k h E F hE hF => (psi.hom.f_μ n m k h E F).trans
      (congrArg₂ (ku.obj.μ n m k h) hE hF)

/-- The inclusion of the fixed part is the complexification `ko → ku`, a map of ultra-commutative
ring spectra. -/
def complexification : psiFixed ⟶ ku :=
  ObjectProperty.homMk
    { f := fun _ => Subtype.val
      continuous_f := fun _ => continuous_subtype_val
      f_base := fun _ => rfl
      f_act := fun _ _ _ => rfl
      f_σ := fun _ _ _ _ _ _ => rfl
      f_μ := fun _ _ _ _ _ _ => rfl
      f_ι := rfl }

/-- The line of `1 + X`, the complexification of a real line, is in the image of the
complexification; the line of `1 + iX` is not. -/
theorem complexification_spec :
    complexification ≫ psi = complexification ∧
      skewLine 1 ∈ Set.range (complexification.hom.f 1) ∧
      skewLine Complex.I ∉ Set.range (complexification.hom.f 1) := by
  refine ⟨ObjectProperty.hom_ext _ (hom_ext' (funext fun n => funext
    fun E => E.2)), ⟨⟨skewLine 1, levelConj_skewLine_one⟩, rfl⟩, ?_⟩
  rintro ⟨E, hE⟩
  exact psi_skewLine_ne (hE ▸ E.2)

/-- At level one the unit map misses a point: the line of `X` is no multiple of `1`. -/
theorem unit_not_surjective : ¬ Function.Surjective fun v : OnePoint (Fin 1 → ℝ) =>
    ku.obj.σ 0 1 1 (Nat.zero_add 1) ku.obj.ι v := fun h => by
  obtain ⟨v, hv⟩ := h (labelledLines (r := 1) (fun _ => varPow (0 : Fin 1) 1)
    (fun x y h => absurd (Subsingleton.elim x y) h) fun _ => ![1])
  have hv' := congrArg (fun E : Level 1 =>
    E.space ((![1] : Fin 1 → ℝ) : OnePoint (Fin 1 → ℝ))) hv
  change (levelMul (Nat.zero_add 1) (unitPoint 0 ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ)))
    (unitPoint 1 v)).space _ = (labelledLines _ _ _).space _ at hv'
  rw [levelMul_unit_left, space_labelledLines] at hv'
  simp only [iSup_unique] at hv'
  have hX : varPow (0 : Fin 1) 1 ∈ (unitPoint 1 v).space
      ((![1] : Fin 1 → ℝ) : OnePoint (Fin 1 → ℝ)) := hv'.ge (Submodule.mem_span_singleton_self _)
  classical
  change _ ∈ (if _ then ℂ ∙ (1 : Fock 1) else ⊥) at hX
  split_ifs at hX
  · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hX
    have := congrArg (fun x => coeff (Finsupp.single (0 : Fin 1) 1) (Fock.poly x)) hc
    change coeff (Finsupp.single (0 : Fin 1) 1) (c • (1 : MvPolynomial (Fin 1) ℂ)) =
      coeff (Finsupp.single (0 : Fin 1) 1) ((X 0 : MvPolynomial (Fin 1) ℂ) ^ 1) at this
    simp [coeff_one, (Finsupp.single_ne_zero.2 one_ne_zero).symm] at this
  · exact varPow_ne_zero 0 1 ((Submodule.mem_bot ℂ).1 hX)

/-- The unit `S⁰ → ku(0)` is a homeomorphism. -/
theorem isHomeomorph_unit_zero :
    @IsHomeomorph (OnePoint (Fin 0 → ℝ)) (ku.obj.X 0) _ (ku.obj.top 0)
      fun v => ku.obj.σ 0 0 0 (Nat.zero_add 0) ku.obj.ι v := by
  have h : (fun v : OnePoint (Fin 0 → ℝ) => ku.obj.σ 0 0 0 (Nat.zero_add 0) ku.obj.ι v) =
      unitPoint 0 := funext fun v => by
    show levelMul (Nat.zero_add 0) (unitPoint 0 _) (unitPoint 0 v) = _
    rw [levelMul_unit_left]
  rw [h]
  exact FoundationalLemmas.KuLevels.isHomeomorph_unitPoint_zero

/-- Every positive level is connected, each label being able to run to infinity. -/
theorem connectedSpace_level (n : ℕ) : @ConnectedSpace (ku.obj.X (n + 1)) (ku.obj.top (n + 1)) :=
  FoundationalLemmas.KuLevels.connectedSpace_level n

/-- The lines of `1` and `X` move continuously with their labels, collisions included. -/
theorem continuous_two_lines :
    @Continuous _ (ku.obj.X 1) _ (ku.obj.top 1) fun m : Fin 2 → Fin 1 → ℝ =>
      labelledLines (fun a => varPow (0 : Fin 1) a.1)
        (fun a b h => by rw [inner_varPow, if_neg fun e => h (Fin.ext e)]) m :=
  FoundationalLemmas.KuLevels.continuous_labelledLines _ _

/-- The line of `X` tends to the basepoint as its label runs to infinity. -/
theorem tendsto_line_base :
    Filter.Tendsto (fun a : Fin 1 → ℝ => (show ku.obj.X 1 from
        labelledLines (r := 1) (fun _ => varPow (0 : Fin 1) 1)
          (fun x y h => absurd (Subsingleton.elim x y) h) fun _ => a))
      (Filter.coclosedCompact _) (@nhds (ku.obj.X 1) (ku.obj.top 1) (ku.obj.base 1)) :=
  FoundationalLemmas.KuLevels.tendsto_labelledLines_base _ _

/-- Some point of `ku` has a plane, not only a line, at a single label. -/
theorem exists_plane_at_label :
    ∃ x : ku.obj.X 1, Module.finrank ℂ ↥((show Level 1 from x).space
      ((0 : Fin 1 → ℝ) : OnePoint (Fin 1 → ℝ))) = 2 :=
  ⟨labelledLines (r := 2) (fun a => varPow (0 : Fin 1) a.1)
      (fun a b h => by rw [inner_varPow, if_neg fun e => h (Fin.ext e)]) fun _ => 0,
    FoundationalLemmas.KuLevels.finrank_space_labelledLines_const _ _
      (fun a => varPow_ne_zero 0 a.1) 0⟩

/-- A quarter turn of `ℝ²` moves the line of `X₀ + X₁` at `(1, 0)` to that of `X₁ - X₀` at
`(0, 1)`: variables and labels turn the same way. -/
theorem act_quarterTurn (A : Matrix.orthogonalGroup (Fin 2) ℝ)
    (hA : A.1 = !![0, -1; 1, 0]) :
    (show Level 2 from ku.obj.act 2 A
      (labelledLines (r := 1) (fun _ => varPow (0 : Fin 2) 1 + varPow 1 1)
        (fun x y h => absurd (Subsingleton.elim x y) h) fun _ => ![1, 0])).space
      ((![0, 1] : Fin 2 → ℝ) : OnePoint (Fin 2 → ℝ)) =
      ℂ ∙ (varPow (1 : Fin 2) 1 - varPow 0 1) :=
  FoundationalLemmas.KuLevels.space_act_quarterTurn A hA

/-- The product of `Sym(ℂⁿ)` and `Sym(ℂᵐ)` in disjoint variables is an isometric isomorphism
from their tensor product onto `Sym(ℂⁿ⁺ᵐ)`. -/
theorem exists_isometry_mul (n m : ℕ) :
    ∃ e : Fock n ⊗[ℂ] Fock m ≃ₗᵢ[ℂ] Fock (n + m), ∀ a b, e (a ⊗ₜ b) = Fock.mulMap rfl a b :=
  FoundationalLemmas.KuLevels.exists_isometryEquiv_mulMap rfl

/-- `X₀ X₁` is a unit vector, whereas `X₀²` has squared norm two. -/
theorem inner_mixed_monomial :
    ⟪Fock.mulMap (rfl : 1 + 1 = 2) (varPow (0 : Fin 1) 1) (varPow (0 : Fin 1) 1),
      Fock.mulMap (rfl : 1 + 1 = 2) (varPow (0 : Fin 1) 1) (varPow (0 : Fin 1) 1)⟫_ℂ = 1 ∧
      ⟪varPow (0 : Fin 2) 2, varPow (0 : Fin 2) 2⟫_ℂ = 2 := by
  rw [Fock.inner_mulMap, inner_varPow, inner_varPow]
  simp

/-- `1` and `1 + X` are not orthogonal, so no point of `ku` carries them at different labels. -/
theorem no_point_nonorthogonal (x : ku.obj.X 1) (a b : OnePoint (Fin 1 → ℝ)) (hab : a ≠ b) :
    ¬ ((1 : Fock 1) ∈ (show Level 1 from x).space a ∧
      (1 : Fock 1) + varPow 0 1 ∈ (show Level 1 from x).space b) :=
  fun h => not_configuration x a b hab h.1 h.2

/-- With `X₀²` of squared norm two and `X₀X₁` of norm one, `X₀² + X₀X₁` and `X₀² - 2X₀X₁` are
orthogonal, so a point of `ku` carries their lines at two different labels. -/
theorem exists_weighted_point :
    ∃ x : ku.obj.X 2,
      Fock.mulMap (rfl : 1 + 1 = 2) (varPow (0 : Fin 1) 2) (varPow (0 : Fin 1) 0) +
          Fock.mulMap rfl (varPow (0 : Fin 1) 1) (varPow (0 : Fin 1) 1) ∈
        (show Level 2 from x).space ((![0, 0] : Fin 2 → ℝ) : OnePoint (Fin 2 → ℝ)) ∧
      Fock.mulMap (rfl : 1 + 1 = 2) (varPow (0 : Fin 1) 2) (varPow (0 : Fin 1) 0) -
          (2 : ℂ) • Fock.mulMap rfl (varPow (0 : Fin 1) 1) (varPow (0 : Fin 1) 1) ∈
        (show Level 2 from x).space ((![1, 0] : Fin 2 → ℝ) : OnePoint (Fin 2 → ℝ)) := by
  set u : Fock 2 := Fock.mulMap (rfl : 1 + 1 = 2) (varPow (0 : Fin 1) 2) (varPow (0 : Fin 1) 0)
  set p : Fock 2 := Fock.mulMap rfl (varPow (0 : Fin 1) 1) (varPow (0 : Fin 1) 1)
  have huu : ⟪u, u⟫_ℂ = 2 := by rw [Fock.inner_mulMap, inner_varPow, inner_varPow]; simp
  have hpp : ⟪p, p⟫_ℂ = 1 := by rw [Fock.inner_mulMap, inner_varPow]; simp
  have hup : ⟪u, p⟫_ℂ = 0 := by rw [Fock.inner_mulMap, inner_varPow]; simp
  have hpu : ⟪p, u⟫_ℂ = 0 := by rw [← inner_conj_symm, hup, map_zero]
  have hfg : ⟪u + p, u - (2 : ℂ) • p⟫_ℂ = 0 := by
    simp only [inner_add_left, inner_sub_right, inner_smul_right, huu, hpp, hup, hpu]
    ring
  let v : Fin 2 → Fock 2 := ![u + p, u - (2 : ℂ) • p]
  have hv : ∀ a b, a ≠ b → ⟪v a, v b⟫_ℂ = 0 := fun a b hab => by
    fin_cases a <;> fin_cases b
    · exact absurd rfl hab
    · exact hfg
    · show ⟪u - (2 : ℂ) • p, u + p⟫_ℂ = 0
      rw [← inner_conj_symm, hfg, map_zero]
    · exact absurd rfl hab
  let l : Fin 2 → Fin 2 → ℝ := ![![0, 0], ![1, 0]]
  refine ⟨labelledLines v hv l, ?_, ?_⟩
  · show _ ∈ (labelledLines v hv l).space _
    rw [space_labelledLines]
    exact le_iSup₂ (f := fun a (_ : l a = ![0, 0]) => ℂ ∙ v a) 0 rfl
      (Submodule.mem_span_singleton_self _)
  · show _ ∈ (labelledLines v hv l).space _
    rw [space_labelledLines]
    exact le_iSup₂ (f := fun a (_ : l a = ![1, 0]) => ℂ ∙ v a) 1 rfl
      (Submodule.mem_span_singleton_self _)

/-- `ku` multiplies a line `ℂf` at `v` and a line `ℂg` at `w` to the line of the image of `f ⊗ g`
under an isometric isomorphism `Sym(ℂⁿ) ⊗ Sym(ℂᵐ) ≅ Sym(ℂⁿ⁺ᵐ)`, at the label `(v, w)`. -/
theorem exists_isometry_μ (n m : ℕ) :
    ∃ e : Fock n ⊗[ℂ] Fock m ≃ₗᵢ[ℂ] Fock (n + m), ∀ f g (v : Fin n → ℝ) (w : Fin m → ℝ),
      (show Level (n + m) from ku.obj.μ n m (n + m) rfl
        (labelledLines (r := 1) (fun _ => f) (fun x y h => absurd (Subsingleton.elim x y) h)
          fun _ => v)
        (labelledLines (r := 1) (fun _ => g) (fun x y h => absurd (Subsingleton.elim x y) h)
          fun _ => w)).space ((Fin.append v w : Fin (n + m) → ℝ) : OnePoint (Fin (n + m) → ℝ)) =
      ℂ ∙ e (f ⊗ₜ g) := by
  obtain ⟨e, he⟩ := FoundationalLemmas.KuLevels.exists_isometryEquiv_mulMap (n := n) (p := m) rfl
  refine ⟨e, fun f g v w => ?_⟩
  show (levelMul (rfl : n + m = n + m) _ _).space _ = _
  rw [space_levelMul, space_labelledLines, space_labelledLines, he]
  have hl : Fin.append v w ∘ Fock.inlIdx (p := m) rfl = v :=
    funext fun i => Fin.append_left v w i
  have hr : Fin.append v w ∘ Fock.inrIdx (n := n) rfl = w :=
    funext fun i => Fin.append_right v w i
  simp only [hl, hr, iSup_unique]
  rw [subspaceProduct, Submodule.map_span, Submodule.map_span, Submodule.span_mul_span,
    Set.image_singleton, Set.image_singleton, Set.singleton_mul_singleton]
  rfl

end GlobalKTheoryConnectiveSanity

end
