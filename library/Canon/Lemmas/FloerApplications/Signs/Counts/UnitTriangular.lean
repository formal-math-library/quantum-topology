/-
Triangular maps with units on the diagonal.
-/
import Canon.Lemmas.FloerAnalysis.HS.Triangular
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Maps with units on the diagonal

Over the integers the map of a small translate has a sign, not `1`, at each translate.  A map of
based free modules with units there and no cycle among the other entries is still bijective:
dividing each column by its unit puts `1` on the diagonal and creates no entry.  Signed counts of
single points are such units.

## Main results

* `FarFloer.Signs.bijective_of_isUnit_acyclic`: the map is bijective.
* `FarFloer.Signs.isUnit_finsum_of_ncard_eq_one`: a sum of signs over one point is a unit.
-/

namespace FarFloer.Signs

variable {R : Type*} [CommRing R] {G G' : Type*} [Finite G]

/-- A map with units on the diagonal along a bijection of bases and an acyclic remainder is
bijective. -/
theorem bijective_of_isUnit_acyclic (e : G ≃ G') (F : (G →₀ R) →ₗ[R] (G' →₀ R))
    (diagonal : ∀ x, IsUnit (F (Finsupp.single x 1) (e x)))
    (acyclic : ∀ x,
      ¬ Relation.TransGen (fun x y => x ≠ y ∧ F (Finsupp.single x 1) (e y) ≠ 0) x x) :
    Function.Bijective F := by
  choose u hu using diagonal
  let scale : (G →₀ R) →ₗ[R] (G →₀ R) :=
    Finsupp.linearCombination R fun x => Finsupp.single x ((u x)⁻¹ : Rˣ).val
  have hscale : ∀ x, scale (Finsupp.single x 1) = Finsupp.single x ((u x)⁻¹ : Rˣ).val :=
    fun x => by simp [scale]
  let back : (G →₀ R) →ₗ[R] (G →₀ R) :=
    Finsupp.linearCombination R fun x => Finsupp.single x (u x).val
  have hinv : Function.Bijective scale := by
    refine ⟨fun a b h => ?_, fun a => ?_⟩
    · have hback : back.comp scale = LinearMap.id :=
        Finsupp.lhom_ext' fun x => LinearMap.ext_ring (by simp [back, scale])
      have := congrArg back h
      rwa [← LinearMap.comp_apply, ← LinearMap.comp_apply, hback] at this
    · have hback : scale.comp back = LinearMap.id :=
        Finsupp.lhom_ext' fun x => LinearMap.ext_ring (by simp [back, scale])
      exact ⟨back a, by rw [← LinearMap.comp_apply, hback, LinearMap.id_apply]⟩
  have key : ∀ x, F (scale (Finsupp.single x 1)) =
      ((u x)⁻¹ : Rˣ).val • F (Finsupp.single x 1) := fun x => by
    rw [hscale, ← map_smul]
    simp
  have hG : Function.Bijective (F.comp scale) := by
    refine FloerAnalysis.HS.bijective_of_acyclic e _ (fun x => ?_) fun x hx => acyclic x
      (Relation.TransGen.mono (fun a b hab => ⟨hab.1, fun h0 => hab.2 ?_⟩) _ _ hx)
    · rw [LinearMap.comp_apply, key, Finsupp.smul_apply, ← hu x, smul_eq_mul, Units.inv_mul]
    · rw [LinearMap.comp_apply, key, Finsupp.smul_apply, h0, smul_zero]
  rwa [LinearMap.coe_comp, Function.Bijective.of_comp_iff _ hinv] at hG

/-- Signs summed over classes whose points together are a single one give a unit. -/
theorem isUnit_finsum_of_ncard_eq_one {ι α : Type*} {P : ι → Prop} [DecidablePred P]
    {M : ι → Set α} {σ : ι → α → ℤ} (hdisj : ∀ i j a, a ∈ M i → a ∈ M j → i = j)
    (h : (⋃ i ∈ {i | P i}, M i).ncard = 1)
    (hsign : ∀ i, P i → ∀ a ∈ M i, σ i a = 1 ∨ σ i a = -1) :
    IsUnit (∑ᶠ i, if P i then ∑ᶠ a ∈ M i, σ i a else 0) := by
  obtain ⟨a, ha⟩ := Set.ncard_eq_one.1 h
  obtain ⟨i, hi : P i, hai⟩ := Set.mem_iUnion₂.1 (ha.ge (Set.mem_singleton a))
  have hone : ∀ j, P j → ∀ b ∈ M j, b = a :=
    fun j hj b hb => ha.le (Set.mem_iUnion₂.2 ⟨j, hj, hb⟩)
  rw [finsum_eq_single _ i fun j hj => ?_, if_pos hi,
    Set.eq_singleton_iff_unique_mem.2 ⟨hai, hone i hi⟩, finsum_mem_singleton, Int.isUnit_iff]
  · exact hsign i hi a hai
  · split_ifs with hPj
    · exact finsum_mem_of_eqOn_zero fun b hb =>
        absurd (hdisj j i b hb (hone j hPj b hb ▸ hai)) hj
    · rfl

end FarFloer.Signs
