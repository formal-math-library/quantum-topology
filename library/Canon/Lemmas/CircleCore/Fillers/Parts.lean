/-
Cells over a finite pointed set with given parts.
-/
import Canon.HigherCat.LoopGamma
import Canon.Lemmas.CircleCore.Fillers.Faces
import Canon.Lemmas.HigherCat.ClosedCellsUnit

/-!
# Cells with given parts

In an injectively fibrant diagram over Segal's category whose value at `⟨0⟩` is a point, cells over
`⟨m⟩` can be chosen with given parts, if the Segal map of these parts is a weak equivalence.

## Main results

* `AdditionalLemmas.CircleCore.rlp_toFaces_parts`
-/

universe u

open CategoryTheory Simplicial Opposite Limits HigherCat
open Published3 (IsInjectivelyFibrant)
open MorphismProperty (monomorphisms)

noncomputable section

namespace AdditionalLemmas.CircleCore

/-- A morphism of Segal's category that sends everything to the base point passes through `⟨0⟩`. -/
theorem eq_zeroHom_comp_unitHom {m k : SegalGamma} {f : m ⟶ k} (h : ∀ x, f.hom.toFun x = 0) :
    f = SegalGamma.zeroHom m ≫ SegalGamma.unitHom k :=
  InducedCategory.hom_ext (Pointed.Hom.ext (funext h))

variable {E : Type*} [Category E] {Z : SegalGamma ⥤ E ⥤ SSet.{u}} {m : SegalGamma} {ι : Type}
  {k : ι → SegalGamma} {φ : ∀ i, m ⟶ k i}

/-- Cells at disjoint parts are always compatible. -/
theorem map_eq_of_parts (h₀ : ∀ e L, Subsingleton (((Z.obj (0 : ℕ)).obj e).obj L))
    (hφ : ∀ i, Function.Surjective (φ i).hom.toFun)
    (hφ' : ∀ i j x, i ≠ j → (φ i).hom.toFun x = 0 ∨ (φ j).hom.toFun x = 0) {e : E} {L}
    (v : ∀ i, ((Z.obj (k i)).obj e).obj L) {i j : ι} {d : SegalGamma} (t : k i ⟶ d) (t' : k j ⟶ d)
    (h : φ i ≫ t = φ j ≫ t') :
    ((Z.map t).app e).app L (v i) = ((Z.map t').app e).app L (v j) := by
  have h' (x) : t.hom.toFun ((φ i).hom.toFun x) = t'.hom.toFun ((φ j).hom.toFun x) :=
    congrArg (fun f => f.hom.toFun x) h
  by_cases hij : i = j
  · subst hij
    have : t = t' := InducedCategory.hom_ext (Pointed.Hom.ext (funext fun y => by
      obtain ⟨x, rfl⟩ := hφ i y
      exact h' x))
    rw [this]
  · have ht (x) : t.hom.toFun ((φ i).hom.toFun x) = 0 :=
      (hφ' i j x hij).elim (fun e => (congrArg _ e).trans t.hom.map_point) fun e =>
        (h' x).trans ((congrArg _ e).trans t'.hom.map_point)
    have h₁ : t = SegalGamma.zeroHom _ ≫ SegalGamma.unitHom d := eq_zeroHom_comp_unitHom fun y => by
      obtain ⟨x, rfl⟩ := hφ i y
      exact ht x
    have h₂ : t' = SegalGamma.zeroHom _ ≫ SegalGamma.unitHom d :=
      eq_zeroHom_comp_unitHom fun y => by
        obtain ⟨x, rfl⟩ := hφ j y
        exact (h' x).symm.trans (ht x)
    rw [h₁, h₂, Z.map_comp, Z.map_comp]
    exact congrArg (((Z.map (SegalGamma.unitHom d)).app e).app L) ((h₀ e L).elim _ _)

/-- The compatible families of cells at disjoint parts are all families. -/
def partsIso (h₀ : ∀ e L, Subsingleton (((Z.obj (0 : ℕ)).obj e).obj L))
    (hφ : ∀ i, Function.Surjective (φ i).hom.toFun)
    (hφ' : ∀ i j x, i ≠ j → (φ i).hom.toFun x = 0 ∨ (φ j).hom.toFun x = 0) (e : E) :
    (faces Z φ).obj e ≅ ∏ᶜ fun i => (Z.obj (k i)).obj e where
  hom := Pi.lift fun i => (faces.proj Z φ i).app e
  inv :=
    { app L := ↾fun v => ⟨fun i => (Pi.π (fun i => (Z.obj (k i)).obj e) i).app L v,
        fun i j d t t' h => map_eq_of_parts h₀ hφ hφ'
          (fun i => (Pi.π (fun i => (Z.obj (k i)).obj e) i).app L v) t t' h⟩
      naturality L L' θ := by
        ext v
        refine Subtype.ext (funext fun i => ?_)
        exact NatTrans.naturality_apply (Pi.π (fun i => (Z.obj (k i)).obj e) i) θ v }
  hom_inv_id := by
    ext L v
    refine Subtype.ext (funext fun i => ?_)
    exact congrArg (fun t => t.app L v) (Pi.lift_π (fun i => (faces.proj Z φ i).app e) i)
  inv_hom_id := by
    refine Pi.hom_ext _ _ fun i => ?_
    rw [Category.assoc, Pi.lift_π, Category.id_comp]
    rfl

/-- **Cells with given parts.** -/
theorem rlp_toFaces_parts {E : Type} [SmallCategory E] {Z : SegalGamma ⥤ E ⥤ SSet.{u}}
    (hZ : IsInjectivelyFibrant (Functor.uncurry.obj Z))
    (h₀ : ∀ e L, Subsingleton (((Z.obj (0 : ℕ)).obj e).obj L))
    (hφ : ∀ i, Function.Surjective (φ i).hom.toFun)
    (hφ' : ∀ i j x, i ≠ j → (φ i).hom.toFun x = 0 ∨ (φ j).hom.toFun x = 0)
    (h : ∀ e, IsWeakEquivalence (Pi.lift fun i => (Z.map (φ i)).app e)) :
    (monomorphisms (E ⥤ SSet.{u})).rlp (toFaces Z φ) :=
  rlp_toFaces hZ fun e => by
    have h' : (toFaces Z φ).app e ≫ (partsIso h₀ hφ hφ' e).hom =
        Pi.lift fun i => (Z.map (φ i)).app e := by
      refine Pi.hom_ext _ _ fun i => ?_
      rw [Category.assoc, partsIso, Pi.lift_π, Pi.lift_π]
      rfl
    exact (isWeakEquivalence_of_isIso (partsIso h₀ hφ hφ' e).hom).of_comp_right (h' ▸ h e)

end AdditionalLemmas.CircleCore

end
