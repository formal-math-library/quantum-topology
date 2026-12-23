/-
Algebraically slice knots through an arbitrary Seifert surface.
-/
import Canon.Knot.AlgebraicallySlice
import Canon.Knot.Trotter.Proofs
import Canon.Lemmas.AlgebraicConcordance.Forms
import Canon.Lemmas.AlgebraicConcordance.Integral
import Canon.Lemmas.Knot.Blanchfield.SeifertMatrix

/-!
# The Seifert surface of an algebraically slice knot

A knot is algebraically slice when the class of its Seifert form in the algebraic concordance group
vanishes. The form may be taken on any Seifert surface. The definition asks for one Seifert surface
whose form is metabolic; then the forms of all Seifert surfaces are.

## Main result

* `Checks.AlgebraicallySlice.isAlgebraicallySlice_iff_forall`
-/

open scoped Manifold Matrix
open Matrix Metric Module AlgConc LinearMap.BilinForm

namespace Checks.AlgebraicallySlice

variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- The rational bilinear form of an integer matrix. -/
def form (A : Matrix ι ι ℤ) : LinearMap.BilinForm ℚ (ι → ℚ) :=
  LinearMap.mk₂ ℚ (fun x y => x ⬝ᵥ A.map (Int.cast : ℤ → ℚ) *ᵥ y)
    (fun _ _ _ => add_dotProduct _ _ _) (fun _ _ _ => smul_dotProduct _ _ _)
    (fun _ _ _ => by rw [mulVec_add, dotProduct_add])
    fun _ _ _ => by rw [mulVec_smul, dotProduct_smul]

/-- The form as a product of matrices. -/
theorem form_apply (A : Matrix ι ι ℤ) (x y : ι → ℚ) :
    form A x y = x ⬝ᵥ A.map (Int.cast : ℤ → ℚ) *ᵥ y := rfl

/-- The matrices `A` and `B` have Witt equivalent forms, if one of them has a nondegenerate skew
part. -/
def Related ⦃ι κ : Type⦄ [Fintype ι] [Fintype κ] (A : Matrix ι ι ℤ) (B : Matrix κ κ ℤ) : Prop :=
  (IsSkewUnimodular (form A) ↔ IsSkewUnimodular (form B)) ∧
    (IsSkewUnimodular (form A) → Witt (form A) (form B))

/-- The form of a matrix enlarged by a column, on vectors with two further coordinates. -/
theorem form_enlargeCol (A : Matrix ι ι ℤ) (ξ : ι → ℤ) (x y : ι → ℚ) (p q : Fin 2 → ℚ) :
    form (enlargeCol A ξ) (Sum.elim x p) (Sum.elim y q) =
      form A x y + (x ⬝ᵥ fun i => (ξ i : ℚ)) * q 0 + p 0 * q 1 := by
  simp only [form_apply, enlargeCol, dotProduct, mulVec, Fintype.sum_sum_type, Fin.sum_univ_two,
    Sum.elim_inl, Sum.elim_inr, map_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
    fromBlocks_apply₂₁, fromBlocks_apply₂₂, of_apply, Matrix.zero_apply]
  simp [mul_add, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]

/-- The form of the transposed matrix has its arguments exchanged. -/
theorem form_transpose (A : Matrix ι ι ℤ) (x y : ι → ℚ) : form Aᵀ x y = form A y x := by
  rw [form_apply, form_apply, transpose_map, mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec]

/-- Isometric forms are related. -/
theorem related_of_isometry {A : Matrix ι ι ℤ} {B : Matrix κ κ ℤ} (e : (ι → ℚ) ≃ₗ[ℚ] (κ → ℚ))
    (he : ∀ x y, form B (e x) (e y) = form A x y) : Related A B := by
  refine ⟨⟨fun h x hx => ?_, fun h x hx => ?_⟩, fun _ => Witt.of_equiv e he⟩
  · refine e.symm.map_eq_zero_iff.1 (h _ fun y => ?_)
    rw [← he, ← he, e.apply_symm_apply]
    exact hx _
  · refine e.map_eq_zero_iff.1 (h _ fun y => ?_)
    rw [← e.apply_symm_apply y, he, he]
    exact hx _

/-- Enlargements give related matrices. -/
theorem related_of_enlarge {A : Matrix ι ι ℤ} {B : Matrix (ι ⊕ Fin 2) (ι ⊕ Fin 2) ℤ} (v : ι → ℚ)
    (h : (∀ x y p q, form B (Sum.elim x p) (Sum.elim y q) =
        form A x y + (x ⬝ᵥ v) * q 0 + p 0 * q 1) ∨
      ∀ x y p q, form B (Sum.elim x p) (Sum.elim y q) =
        form A x y + (y ⬝ᵥ v) * p 0 + q 0 * p 1) : Related A B := by
  have hskew (x p) : (∀ y q, form B (Sum.elim x p) (Sum.elim y q) =
      form B (Sum.elim y q) (Sum.elim x p)) ↔
        (∀ y, form A x y = form A y x) ∧ p = ![0, x ⬝ᵥ v] := by
    refine ⟨fun hx => ?_, fun ⟨hx, hp⟩ y q => ?_⟩
    · have h₁ : p 0 = 0 := by
        have := hx 0 ![0, 1]
        rcases h with h | h <;> simpa [h, eq_comm] using this
      have h₂ : p 1 = x ⬝ᵥ v := by
        have := hx 0 ![1, 0]
        rcases h with h | h <;> simpa [h, eq_comm] using this
      refine ⟨fun y => ?_, ?_⟩
      · have := hx y 0
        rcases h with h | h <;> simpa [h, h₁] using this
      · ext i
        fin_cases i
        exacts [h₁, h₂]
    · rcases h with h | h <;> simp [h, hx, hp, mul_comm]
  refine ⟨⟨fun hA z hz => ?_, fun hB x hx => ?_⟩, fun _ => ?_⟩
  · have := (hskew (z ∘ Sum.inl) (z ∘ Sum.inr)).1 fun y q => by
      rw [Sum.elim_comp_inl_inr]
      exact hz _
    rw [← Sum.elim_comp_inl_inr z, this.2, hA _ this.1]
    ext (i | i) <;> try fin_cases i
    all_goals simp
  · have := hB (Sum.elim x ![0, x ⬝ᵥ v]) fun w => by
      rw [← Sum.elim_comp_inl_inr w]
      exact (hskew x _).2 ⟨hx, rfl⟩ _ _
    exact funext fun i => congrFun this (Sum.inl i)
  · let f : ((ι → ℚ) × ℚ) →ₗ[ℚ] (ι → ℚ) × (ι ⊕ Fin 2 → ℚ) :=
      { toFun := fun x => (x.1, Sum.elim x.1 ![0, x.2])
        map_add' := fun x y => Prod.ext rfl (funext fun i => by
          rcases i with i | i <;> try fin_cases i
          all_goals simp)
        map_smul' := fun c x => Prod.ext rfl (funext fun i => by
          rcases i with i | i <;> try fin_cases i
          all_goals simp) }
    refine ⟨LinearMap.range f, ?_, ?_⟩
    · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
      rcases h with h | h <;> simp [f, h]
    · have hf : Function.Injective f := fun x y hxy => by
        have h₁ := congrArg Prod.fst hxy
        have h₂ := congrFun (congrArg Prod.snd hxy) (Sum.inr 1)
        exact Prod.ext h₁ h₂
      rw [LinearMap.finrank_range_of_inj hf]
      simp
      ring

/-- The relation is closed under congruences and enlargements. -/
theorem isSEquivClosed_related : IsSEquivClosed Related where
  symm h := ⟨h.1.symm, fun hB => (h.2 (h.1.2 hB)).symm⟩
  trans h h' := ⟨h.1.trans h'.1, fun hA => (h.2 hA).trans hA (h.1.1 hA) (h'.1.1 (h.1.1 hA))
    (h'.2 (h.1.1 hA))⟩
  congr A P Q hPQ hQP := by
    have h₁ : P.map (Int.castRingHom ℚ) * Q.map (Int.castRingHom ℚ) = 1 := by
      rw [← Matrix.map_mul, hPQ, Matrix.map_one _ (map_zero _) (map_one _)]
    have h₂ : Q.map (Int.castRingHom ℚ) * P.map (Int.castRingHom ℚ) = 1 := by
      rw [← Matrix.map_mul, hQP, Matrix.map_one _ (map_zero _) (map_one _)]
    refine related_of_isometry (toLin'OfInv h₁ h₂) fun x y => ?_
    have h₃ : (Pᵀ * A * P).map (Int.cast : ℤ → ℚ) = (P.map (Int.castRingHom ℚ))ᵀ *
        A.map (Int.castRingHom ℚ) * P.map (Int.castRingHom ℚ) := by
      rw [← transpose_map, ← Matrix.map_mul, ← Matrix.map_mul]
      rfl
    have h₄ (z) : toLin'OfInv h₁ h₂ z = Q.map (Int.castRingHom ℚ) *ᵥ z := rfl
    have h₅ (z) : P.map (Int.castRingHom ℚ) *ᵥ Q.map (Int.castRingHom ℚ) *ᵥ z = z := by
      rw [mulVec_mulVec, h₁, one_mulVec]
    rw [form_apply, h₃, h₄, h₄, ← mulVec_mulVec, ← mulVec_mulVec, h₅, dotProduct_mulVec,
      vecMul_transpose, h₅]
    rfl
  col A ξ := related_of_enlarge (fun i => (ξ i : ℚ)) (Or.inl (form_enlargeCol A ξ))
  row A ξ := related_of_enlarge (fun i => (ξ i : ℚ)) (Or.inr fun x y p q => by
    rw [enlargeRow, form_transpose, form_enlargeCol, form_transpose])

variable {r : ℕ} {S : Matrix (Fin r) (Fin r) ℤ}

/-- An integral form is metabolic exactly if its rational form is. -/
theorem isMetabolic_iff : (toBilin' S).IsMetabolic ↔ HasMetaboliser (form S) :=
  isMetabolic_iff_hasMetaboliser _ (ratIncl (Fin r)) ratIncl_injective exists_ratIncl_eq _
    fun x y => by simp [form_apply, toBilin'_apply', ratIncl, dotProduct, mulVec]

/-- The skew part of the form of a Seifert matrix is nondegenerate. -/
theorem isSkewUnimodular_form (h : IsUnit (S - Sᵀ).det) : IsSkewUnimodular (form S) := by
  intro x hx
  have hdet : ((S - Sᵀ).map (Int.castRingHom ℚ)).det ≠ 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (h.map (Int.castRingHom ℚ)).ne_zero
  refine eq_zero_of_mulVec_eq_zero hdet (dotProduct_eq_zero _ fun y => ?_)
  have h₁ : (S - Sᵀ).map (Int.castRingHom ℚ) =
      S.map (Int.cast : ℤ → ℚ) - Sᵀ.map (Int.cast : ℤ → ℚ) := by
    ext
    simp
  rw [dotProduct_comm, h₁, sub_mulVec, dotProduct_sub]
  exact sub_eq_zero.2 ((hx y).symm.trans (form_transpose S y x).symm)

/-- **A knot is algebraically slice exactly if the forms of all its Seifert surfaces are
metabolic.** -/
theorem isAlgebraicallySlice_iff_forall
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    Knot.IsAlgebraicallySlice K ↔ ∀ (r : ℕ) (S : Matrix (Fin r) (Fin r) ℤ),
      Knot.IsSphereSeifertMatrix K S → (toBilin' S).IsMetabolic := by
  constructor
  · rintro ⟨g, S₀, hS₀, M, N, hc, hM, h0⟩ r S hS
    have hmet : (toBilin' S₀).IsMetabolic := by
      refine ⟨M, N, hc, ⟨LinearEquiv.ofFinrankEq M N ?_⟩, fun x hx y hy => ?_⟩
      · have := (Submodule.prodEquivOfIsCompl M N hc).finrank_eq
        rw [finrank_prod, finrank_fin_fun] at this
        omega
      · rw [toBilin'_apply']
        exact h0 x hx y hy
    have hrel := IsSEquivalent.rel isSEquivClosed_related
      (Knot.sEquivalent_of_isSphereSeifertMatrix_proved K K (.refl K) S S₀ hS hS₀)
    have hskew := isSkewUnimodular_form hS.isUnit_det_sub_transpose
    exact isMetabolic_iff.2 (HasMetaboliser.of_witt hskew (hrel.1.1 hskew) (hrel.2 hskew)
      (isMetabolic_iff.1 hmet))
  · intro h
    obtain ⟨n, S, hS⟩ := Knot.exists_isSphereSeifertMatrix_of_knot K
    obtain ⟨M, N, hc, ⟨f⟩, h0⟩ := h n S hS
    obtain ⟨g, hg⟩ : ∃ g, finrank ℤ M = g := ⟨_, rfl⟩
    have := (Submodule.prodEquivOfIsCompl M N hc).finrank_eq
    rw [finrank_prod, finrank_fin_fun, ← f.finrank_eq, hg] at this
    obtain rfl : n = 2 * g := by omega
    exact ⟨g, S, hS, M, N, hc, hg, fun x hx y hy => (toBilin'_apply' S x y).symm.trans
      (h0 x hx y hy)⟩

end Checks.AlgebraicallySlice
