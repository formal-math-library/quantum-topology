import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import Mathlib.CategoryTheory.Subobject.Lattice
import Mathlib.CategoryTheory.Subobject.NoetherianObject

/-!
# Localisations keep noetherian objects

## Main results

* `CategoryTheory.Adjunction.isNoetherianObject_obj`: a left adjoint that preserves pullbacks and
  whose right adjoint is fully faithful keeps noetherian objects.
-/

open CategoryTheory Limits

namespace CategoryTheory.Adjunction

variable {A B : Type*} [Category* A] [Category* B] [HasPullbacks A] {L : A ⥤ B} {G : B ⥤ A}
  (adj : L ⊣ G) [PreservesLimitsOfShape WalkingCospan L] [IsIso adj.counit]

include adj

/-- A localisation keeps noetherian objects. -/
theorem isNoetherianObject_obj (X : A) [IsNoetherianObject X] : IsNoetherianObject (L.obj X) := by
  have : G.PreservesMonomorphisms := G.preservesMonomorphisms_of_adjunction adj
  have hη : IsIso (L.map (adj.unit.app X)) := by
    have : IsIso (L.map (adj.unit.app X) ≫ adj.counit.app (L.obj X)) :=
      (congrArg IsIso (adj.left_triangle_components X)).mpr inferInstance
    exact IsIso.of_isIso_comp_right _ (adj.counit.app (L.obj X))
  let f (S : Subobject (L.obj X)) : Subobject X :=
    (Subobject.pullback (adj.unit.app X)).obj (.mk (G.map S.arrow))
  have hf : Monotone f := fun S T h ↦ (Subobject.pullback (adj.unit.app X)).monotone <|
    Subobject.mk_le_mk_of_comm (G.map (S.ofLE T h)) (by rw [← G.map_comp, Subobject.ofLE_arrow])
  have hf' : Function.LeftInverse (fun S : Subobject X ↦ .mk (L.map S.arrow)) f := fun S ↦ by
    let T := Subobject.mk (G.map S.arrow)
    let π := Subobject.pullbackπ (adj.unit.app X) T
    have := ((Subobject.isPullback (adj.unit.app X) T).map L).isIso_fst_of_isIso
    let e := asIso (L.map π) ≪≫ L.mapIso (Subobject.underlyingIso (G.map S.arrow)) ≪≫
      asIso (adj.counit.app S)
    refine (Subobject.mk_eq_mk_of_comm _ _ e ?_).trans (Subobject.mk_arrow S)
    have h₁ : π ≫ (Subobject.underlyingIso (G.map S.arrow)).hom ≫ G.map S.arrow =
        (f S).arrow ≫ adj.unit.app X := by
      rw [Subobject.underlyingIso_hom_comp_eq_mk]
      exact (Subobject.isPullback (adj.unit.app X) T).w
    have h₂ := congrArg (fun g ↦ L.map g ≫ adj.counit.app (L.obj X)) h₁
    simp only [Functor.map_comp, Category.assoc, left_triangle_components, Category.comp_id] at h₂
    rw [← h₂, Iso.trans_hom, Iso.trans_hom, Category.assoc, Category.assoc]
    exact congrArg (_ ≫ _ ≫ ·) (adj.counit.naturality S.arrow).symm
  exact ⟨(hf.strictMono_of_injective hf'.injective).wellFoundedGT⟩

end CategoryTheory.Adjunction
