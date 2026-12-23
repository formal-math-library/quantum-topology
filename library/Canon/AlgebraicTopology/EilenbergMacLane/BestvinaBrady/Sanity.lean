import Canon.AlgebraicTopology.EilenbergMacLane.BestvinaBrady
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Topology.Homeomorph.Defs

open Set

noncomputable section

namespace BestvinaBrady.Sanity

/-- The point of `T² = UnitAddTorus (Fin 1 × Fin 2)` with angles `a` and `b`. -/
def torusPoint (a b : UnitAddCircle) : UnitAddTorus (Fin 1 × Fin 2) := fun k => ![a, b] k.2

/-- The point of `T⁴ = UnitAddTorus (Fin 2 × Fin 2)` with angles `(a, b), (c, d)`. -/
def torusPoint₂ (a b c d : UnitAddCircle) : UnitAddTorus (Fin 2 × Fin 2) :=
  fun k => ![![a, b], ![c, d]] k.1 k.2

/-- The helix `t ↦ ((t, 0), t)` of `X̃` for `n = 1`, over the first circle of `S¹ ∨ S¹`. -/
def helix₀ (t : ℝ) : UnitAddTorus (Fin 1 × Fin 2) × ℝ := (torusPoint (t : UnitAddCircle) 0, t)

/-- The helix `t ↦ ((0, t), t)` of `X̃` for `n = 1`, over the second circle of `S¹ ∨ S¹`. -/
def helix₁ (t : ℝ) : UnitAddTorus (Fin 1 × Fin 2) × ℝ := (torusPoint 0 (t : UnitAddCircle), t)

theorem eq_torusPoint (θ : UnitAddTorus (Fin 1 × Fin 2)) :
    θ = torusPoint (θ (0, 0)) (θ (0, 1)) := by
  funext ⟨i, j⟩
  fin_cases i; fin_cases j <;> rfl

theorem quarter_ne_zero : ((1 / 4 : ℝ) : UnitAddCircle) ≠ 0 := by
  rw [Ne, AddCircle.coe_eq_zero_iff]
  rintro ⟨k, hk⟩
  rw [zsmul_eq_mul, mul_one] at hk
  have h1 : (0 : ℝ) < k := by rw [hk]; norm_num
  have h2 : (k : ℝ) < 1 := by rw [hk]; norm_num
  have h1' : 0 < k := by exact_mod_cast h1
  have h2' : k < 1 := by exact_mod_cast h2
  omega

/-- For `n = 1`, `Z = (S¹ ∨ S¹) ∩ {θ₁ + θ₂ = 0}` is the single vertex (`Z` is a point
lifted to the vertices of the two helices). Catalogue: ht-con-the-finite-cw-complex-z-x-f-0. -/
theorem levelComplex_one : levelComplex 1 = {0} := by
  ext θ
  simp only [levelComplex, mem_inter_iff, mem_preimage, mem_singleton_iff, mem_wedgeProduct,
    angleSum_apply, Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two, Fin.forall_fin_one]
  constructor
  · rintro ⟨h, hs⟩
    have h0 : θ (0, 0) = 0 ∧ θ (0, 1) = 0 := by
      rcases h with h | h
      · rw [h, zero_add] at hs; exact ⟨h, hs⟩
      · rw [h, add_zero] at hs; exact ⟨hs, h⟩
    rw [eq_torusPoint θ, h0.1, h0.2]
    funext ⟨i, j⟩
    fin_cases i; fin_cases j <;> rfl
  · rintro rfl
    simp

/-- For `n = 1`, the cover `X̃` is the union of the two helices `t ↦ ((t, 0), t)` and
`t ↦ ((0, t), t)` on the cylinder `T² × ℝ`. Catalogue:
ht-con-the-finite-cw-complex-z-x-f-0. -/
theorem cover_one_eq_helices : cover 1 = range helix₀ ∪ range helix₁ := by
  ext ⟨θ, t⟩
  simp only [cover, mem_ofPred_eq, mem_wedgeProduct, angleSum_apply, Fintype.sum_prod_type,
    Fin.sum_univ_one, Fin.sum_univ_two, Fin.forall_fin_one, mem_union, mem_range, helix₀, helix₁,
    Prod.mk.injEq]
  constructor
  · rintro ⟨h, hs⟩
    rcases h with h | h
    · rw [h, zero_add] at hs
      right
      exact ⟨t, by rw [eq_torusPoint θ, h, hs], rfl⟩
    · rw [h, add_zero] at hs
      left
      exact ⟨t, by rw [eq_torusPoint θ, h, hs], rfl⟩
  · rintro (⟨s, rfl, rfl⟩ | ⟨s, rfl, rfl⟩)
    · exact ⟨Or.inr rfl, by
        simp only [torusPoint, Matrix.cons_val_zero, Matrix.cons_val_one, add_zero]⟩
    · exact ⟨Or.inl rfl, by
        simp only [torusPoint, Matrix.cons_val_zero, Matrix.cons_val_one, zero_add]⟩

/-- For `n = 2`: `((¼, 0), (0, ¾)) ∈ Z`, while `f` vanishes on `((¼, ¼), (½, 0))` but that point is
not in `Z`, being off the product of wedges `X`. Catalogue: ht-con-the-finite-cw-complex-z-x-f-0. -/
theorem levelComplex_two_mem_not_mem :
    torusPoint₂ ((1 / 4 : ℝ) : UnitAddCircle) 0 0 ((3 / 4 : ℝ) : UnitAddCircle) ∈ levelComplex 2 ∧
      angleSum 2 (torusPoint₂ ((1 / 4 : ℝ) : UnitAddCircle) ((1 / 4 : ℝ) : UnitAddCircle)
        ((1 / 2 : ℝ) : UnitAddCircle) 0) = 0 ∧
      torusPoint₂ ((1 / 4 : ℝ) : UnitAddCircle) ((1 / 4 : ℝ) : UnitAddCircle)
        ((1 / 2 : ℝ) : UnitAddCircle) 0 ∉ levelComplex 2 := by
  have sum1 : ((1 / 4 : ℝ) : UnitAddCircle) + ((3 / 4 : ℝ) : UnitAddCircle) = 0 := by
    rw [← AddCircle.coe_add, AddCircle.coe_eq_zero_iff]
    exact ⟨1, by norm_num⟩
  have sum2 : ((1 / 4 : ℝ) : UnitAddCircle) + ((1 / 4 : ℝ) : UnitAddCircle) +
      ((1 / 2 : ℝ) : UnitAddCircle) = 0 := by
    rw [← AddCircle.coe_add, ← AddCircle.coe_add, AddCircle.coe_eq_zero_iff]
    exact ⟨1, by norm_num⟩
  have hq : angleSum 2 (torusPoint₂ ((1 / 4 : ℝ) : UnitAddCircle) ((1 / 4 : ℝ) : UnitAddCircle)
      ((1 / 2 : ℝ) : UnitAddCircle) 0) = 0 := by
    simp only [angleSum_apply, Fintype.sum_prod_type, Fin.sum_univ_two, torusPoint₂,
      Matrix.cons_val_zero, Matrix.cons_val_one, add_zero]
    exact sum2
  refine ⟨⟨?_, ?_⟩, hq, ?_⟩
  · rw [mem_wedgeProduct, Fin.forall_fin_two]
    exact ⟨Or.inr rfl, Or.inl rfl⟩
  · rw [mem_preimage, mem_singleton_iff]
    simp only [angleSum_apply, Fintype.sum_prod_type, Fin.sum_univ_two, torusPoint₂,
      Matrix.cons_val_zero, Matrix.cons_val_one, add_zero, zero_add]
    exact sum1
  · rintro ⟨hX, -⟩
    rcases (mem_wedgeProduct _ _).1 hX 0 with h | h
    · exact quarter_ne_zero h
    · exact quarter_ne_zero h

/-- For every `n`, `f̃` lifts `f` along `ℝ → S¹`, and `Z` lifts homeomorphically onto
`f̃⁻¹(0) ⊆ X̃` by a section of the covering projection. Catalogue:
ht-con-the-finite-cw-complex-z-x-f-0. -/
theorem liftedAngleSum_lifts (n : ℕ) :
    (∀ p : cover n, ((liftedAngleSum n p : ℝ) : UnitAddCircle) = angleSum n (coverProj n p)) ∧
      ∃ e : levelComplex n ≃ₜ (liftedAngleSum n ⁻¹' {0} : Set (cover n)),
        ∀ z, (coverProj n (e z).1 : UnitAddTorus (Fin n × Fin 2)) = z := by
  refine ⟨fun p => p.2.2, ?_⟩
  refine ⟨{
    toFun := fun z => ⟨⟨(z.1, 0), z.2.1,
      (by simp : ((0 : ℝ) : UnitAddCircle) = 0).trans (z.2.2 : angleSum n z.1 = 0).symm⟩,
      mem_singleton_iff.2 rfl⟩
    invFun := fun p => ⟨p.1.1.1, p.1.2.1, by
      have h1 : p.1.1.2 = 0 := p.2
      have h2 := p.1.2.2
      show angleSum n p.1.1.1 = 0
      rw [← h2]
      simp [h1]⟩
    left_inv := fun z => rfl
    right_inv := fun p => Subtype.ext (Subtype.ext (Prod.ext rfl (show p.1.1.2 = 0 from p.2).symm))
    continuous_toFun :=
      ((continuous_subtype_val.prodMk continuous_const).subtype_mk _).subtype_mk _
    continuous_invFun :=
      (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _ },
    fun z => rfl⟩

end BestvinaBrady.Sanity
