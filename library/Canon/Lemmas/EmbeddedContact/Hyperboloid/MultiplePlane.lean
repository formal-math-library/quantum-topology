/-
The plane over the circle of the hyperboloid form, taken several times.
-/
import Canon.Lemmas.EmbeddedContact.Hyperboloid.Classification

/-!
# The multiple planes of the hyperboloid form

With the adapted structure the plane taken `d` times is a current from the circle taken `d` times to
the empty orbit set, and its index is `d`.

## Main results

* `EmbeddedContact.Hyperboloid.hasECHIndex_multiplePlane_iff`
* `EmbeddedContact.Hyperboloid.isCurrent_multiplePlane`
-/

open scoped Manifold ContDiff
open Set Manifold3 Manifold3.RadialForm

noncomputable section

namespace EmbeddedContact.Hyperboloid

variable {d : ℕ}

/-- **The plane taken `d` times has index `d` and no other.** -/
theorem hasECHIndex_multiplePlane_iff (hd : d ≠ 0) (I : ℤ) :
    HasECHIndex form adaptedStructure (Finsupp.single (range circle) d) 0
      (Finsupp.single (range planeFun) d) I ↔ I = d := by
  refine Iff.trans ?_ (hasECHIndex_plane_iff hd I)
  have hcur : ∀ S ∈ (Finsupp.single (range planeFun) d).support, ∀ q ∈ S,
      adaptedStructure q.2 = structureMap q.2 := fun S hS q hq => by
    obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hS)
    obtain ⟨w, rfl⟩ := hq
    exact adaptedStructure_eq (discMap_two w)
  have horb : ∀ C ∈ (Finsupp.single (range circle) d).support ∪ (0 : Set Space3 →₀ ℕ).support,
      ∀ y ∈ C, adaptedStructure y = structureMap y := fun C hC y hy => by
    obtain ⟨rfl, -⟩ : range circle = C ∧ d ≠ 0 := by simpa [Finsupp.single_apply] using hC
    obtain ⟨t, rfl⟩ := hy
    exact adaptedStructure_eq (by simp [circle])
  have hflow : ∀ C ∈ (Finsupp.single (range circle) d).support ∪ (0 : Set Space3 →₀ ℕ).support,
      ∀ φ, IsReebFlow form φ → ∀ y ∈ C, ∀ t, φ t y ∈ C := fun C hC φ hφ y hy t => by
    obtain ⟨rfl, -⟩ : range circle = C ∧ d ≠ 0 := by simpa [Finsupp.single_apply] using hC
    obtain ⟨a, rfl⟩ := hy
    exact ⟨t + a, by rw [eq_flow hφ, flow_circle]⟩
  exact ⟨fun h => h.congr_structure isCompatibleStructure_structureMap hcur horb hflow,
    fun h => h.congr_structure isCompatibleStructure_adaptedStructure
      (fun S hS q hq => (hcur S hS q hq).symm) (fun C hC y hy => (horb C hC y hy).symm) hflow⟩

/-- The plane taken `d` times is a current from the circle taken `d` times to the empty orbit
set. -/
theorem isCurrent_multiplePlane (hd : d ≠ 0) :
    IsCurrent form adaptedStructure (Finsupp.single (range circle) d) 0
      (Finsupp.single (range planeFun) d) := by
  obtain ⟨-, -, -, -, v, hv, -⟩ := (hasECHIndex_multiplePlane_iff hd d).2 rfl
  exact ⟨v, hv⟩

end EmbeddedContact.Hyperboloid

end
