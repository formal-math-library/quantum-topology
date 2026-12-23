import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.LinearAlgebra.Pi

/-!
# Additive functors on a direct sum

An additive functor is surjective on the maps out of a finite direct sum if it is so on the maps out
of each summand that it does not kill, and its kernel is seen on these summands.  The image of the
sum is the direct sum of the images of these summands.

## Main results

* `CategoryTheory.Limits.Bicone.exists_linearEquiv_hom`: maps as families of scalars.
* `CategoryTheory.Limits.Bicone.map_eq_zero_iff`: the kernel of an additive functor.
* `CategoryTheory.Limits.Bicone.surjective_map`: surjectivity.
* `CategoryTheory.Limits.Bicone.nonempty_iso_biproduct`: the image of the sum.
-/

namespace CategoryTheory.Limits.Bicone

variable {C D ι : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D] [Fintype ι]
  {X : ι → C} {b : Bicone X} (hb : b.IsBilimit) {J : C}

include hb

/-- **Maps out of a direct sum** as families of scalars, if the maps out of each summand are. -/
theorem exists_linearEquiv_hom {k : Type*} [CommRing k] [Linear k C]
    (e : ∀ i, (X i ⟶ J) ≃ₗ[k] k) :
    ∃ E : (b.pt ⟶ J) ≃ₗ[k] (ι → k), ∀ f i, E f i = 0 ↔ b.ι i ≫ f = 0 := by
  classical
  refine ⟨.ofBijective (LinearMap.pi fun i => (e i).toLinearMap ∘ₗ Linear.leftComp k J (b.ι i))
    ⟨(injective_iff_map_eq_zero _).2 fun f hf => ?_, fun w => ⟨∑ i, b.π i ≫ (e i).symm (w i), ?_⟩⟩,
      fun f i => (e i).map_eq_zero_iff⟩
  · rw [← Category.id_comp f, ← IsBilimit.total hb, Preadditive.sum_comp]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h : b.ι i ≫ f = 0 := (e i).map_eq_zero_iff.1 (congrFun hf i)
    rw [Category.assoc, h, comp_zero]
  · funext i
    refine (congrArg (e i) (Preadditive.comp_sum ..)).trans ?_
    rw [Finset.sum_eq_single i (fun j _ hj => ?_) (by simp)]
    · rw [← Category.assoc, b.ι_π, dif_pos rfl]
      simp
    · rw [← Category.assoc, b.ι_π, dif_neg hj.symm, zero_comp]

variable (F : C ⥤ D) [F.Additive] {T : Set ι} (hT' : ∀ i ∉ T, IsZero (F.obj (X i)))

include hT'

/-- **An additive functor on the maps out of a direct sum**: it kills those that are zero on the
summands where it is injective on maps, if it kills all other summands. -/
theorem map_eq_zero_iff (hT : ∀ i ∈ T, Function.Injective (F.map : (X i ⟶ J) → _))
    (f : b.pt ⟶ J) : F.map f = 0 ↔ ∀ i ∈ T, b.ι i ≫ f = 0 := by
  classical
  refine ⟨fun h i hi => hT i hi ?_, fun h => ?_⟩
  · rw [F.map_comp, h, comp_zero, F.map_zero]
  · rw [← Category.id_comp f, ← IsBilimit.total hb, Preadditive.sum_comp, F.map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : i ∈ T
    · rw [Category.assoc, h i hi, comp_zero, F.map_zero]
    · rw [Category.assoc, F.map_comp, (hT' i hi).eq_zero_of_tgt (F.map (b.π i)), zero_comp]

/-- **An additive functor on the maps out of a direct sum** is surjective if it is so on each
summand that it does not kill. -/
theorem surjective_map (hT : ∀ i ∈ T, Function.Surjective (F.map : (X i ⟶ J) → _)) :
    Function.Surjective (F.map : (b.pt ⟶ J) → _) := by
  classical
  intro g
  have h (i : ι) : ∃ f : X i ⟶ J, F.map f = F.map (b.ι i) ≫ g := by
    by_cases hi : i ∈ T
    · exact hT i hi _
    · exact ⟨0, (hT' i hi).eq_of_src _ _⟩
  choose f hf using h
  refine ⟨∑ i, b.π i ≫ f i, ?_⟩
  rw [F.map_sum, ← Category.id_comp g, ← F.map_id, ← IsBilimit.total hb, F.map_sum,
    Preadditive.sum_comp]
  simp only [F.map_comp, hf, Category.assoc]

/-- **An additive functor on a direct sum** that kills some of the summands and makes the others
isomorphic: the image is a direct sum of copies of one object. -/
theorem nonempty_iso_biproduct {κ : Type*} [Finite κ] [HasFiniteBiproducts D] (e : κ ≃ T) {U : D}
    (hT : ∀ i ∈ T, Nonempty (F.obj (X i) ≅ U)) : Nonempty (F.obj b.pt ≅ ⨁ fun _ : κ => U) := by
  classical
  have := Fintype.ofFinite κ
  let v (j : κ) : F.obj (X (e j)) ≅ U := (hT _ (e j).2).some
  let c : Bicone fun _ : κ => U :=
    { pt := F.obj b.pt
      π j := F.map (b.π (e j)) ≫ (v j).hom
      ι j := (v j).inv ≫ F.map (b.ι (e j))
      ι_π j j' := by
        rw [Category.assoc, ← F.map_comp_assoc, b.ι_π]
        by_cases h : j = j'
        · subst h
          simp
        · rw [dif_neg h, dif_neg fun h' => h (e.injective (Subtype.ext h')), F.map_zero, zero_comp,
            comp_zero] }
  refine ⟨biproduct.uniqueUpToIso _ (b := c) (isBilimitOfTotal c ?_)⟩
  calc ∑ j, c.π j ≫ c.ι j = ∑ i, F.map (b.π i ≫ b.ι i) :=
        Fintype.sum_of_injective (fun j => (e j : ι)) (Subtype.val_injective.comp e.injective) _ _
          (fun i hi => by
            rw [F.map_comp, (hT' i fun h => hi ⟨e.symm ⟨i, h⟩, by simp⟩).eq_zero_of_tgt
              (F.map (b.π i)), zero_comp]) fun j => by simp [c]
    _ = 𝟙 (F.obj b.pt) := by rw [← F.map_sum, IsBilimit.total hb, F.map_id]

end CategoryTheory.Limits.Bicone
