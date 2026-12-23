import Canon.HigherCat.WeakEquivalence
import Canon.Lemmas.HigherCat.HomotopyClass
import Canon.Lemmas.InfinityCat.KanPairExtension
import Canon.Other.Proofs.HigherCategory.SimplicialSpace.WeakEquivalence

/-!
# Weak equivalences in the two parts of the library

`HigherCat.IsWeakEquivalence` asks that precomposition be a bijection of homotopy classes of
maps into every Kan complex, `Canon.IsWeakEquivalence` that it be a bijection of the path
components of the simplicial sets of maps. The homotopy classes of maps are these path
components, naturally, so the two notions agree.

## Main results

* `HigherCat.Bridge.isWeakEquivalence_iff`: the two notions of weak equivalence agree.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory

namespace HigherCat.Bridge

variable {X Y W : SSet.{u}}

/-- The path component of the simplicial set of maps given by a homotopy class of maps. -/
noncomputable def toMappingComponent : HomotopyClass X W → SSet.π₀ ((ihom X).obj W) :=
  Quot.lift (fun F => SSet.π₀.mk (InfinityCat.mapVertex F)) fun F G ⟨H⟩ => by
    have h₁ : ((ihom X).obj W).δ 1 (InfinityCat.mapSimplex H.h) = InfinityCat.mapVertex F := by
      rw [InfinityCat.δ_one_mapSimplex, H.h₀]
    have h₀ : ((ihom X).obj W).δ 0 (InfinityCat.mapSimplex H.h) = InfinityCat.mapVertex G := by
      rw [InfinityCat.δ_zero_mapSimplex, H.h₁]
    rw [← h₁, ← h₀]
    exact SSet.π₀.sound (SSet.Edge.mk' _)

/-- The component of the class of a map is the component of its vertex. -/
theorem toMappingComponent_mk (F : X ⟶ W) :
    toMappingComponent (HomotopyClass.mk F) = SSet.π₀.mk (InfinityCat.mapVertex F) :=
  rfl

/-- Homotopy classes of maps are the path components of the simplicial set of maps. -/
theorem toMappingComponent_bijective :
    Function.Bijective (toMappingComponent (X := X) (W := W)) := by
  let e := (Equiv.ofBijective _ (InfinityCat.mapVertex_bijective (X := X) (W := W))).symm
  have he : ∀ F : X ⟶ W, e (InfinityCat.mapVertex F) = F := fun F =>
    Equiv.ofBijective_symm_apply_apply _ _ _
  have hf : ∀ ⦃v w : ((ihom X).obj W) _⦋0⦌⦄, SSet.Edge v w →
      HomotopyClass.mk (e v) = HomotopyClass.mk (e w) := by
    intro v w d
    obtain ⟨m, hm⟩ := InfinityCat.mapSimplex_surjective d.edge
    have hv : ((ihom X).obj W).δ 1 d.edge = v := d.src_eq
    have hw : ((ihom X).obj W).δ 0 d.edge = w := d.tgt_eq
    rw [← hm, InfinityCat.δ_one_mapSimplex] at hv
    rw [← hm, InfinityCat.δ_zero_mapSimplex] at hw
    rw [← hv, ← hw, he, he]
    refine HomotopyClass.mk_eq_of_homotopy { h := m, rel := ?_ }
    ext _ ⟨⟨_, hx⟩, _⟩
    simp at hx
  refine Function.bijective_iff_has_inverse.2
    ⟨SSet.π₀.lift (fun v => HomotopyClass.mk (e v)) hf, fun c => ?_, fun c => ?_⟩
  · obtain ⟨F, rfl⟩ := HomotopyClass.mk_surjective c
    rw [toMappingComponent_mk, SSet.π₀.lift_mk, he]
  · obtain ⟨v, rfl⟩ := SSet.π₀.mk_surjective c
    obtain ⟨F, rfl⟩ := InfinityCat.mapVertex_bijective.2 v
    rw [SSet.π₀.lift_mk, he, toMappingComponent_mk]

/-- The two notions of weak equivalence of simplicial sets agree. -/
theorem isWeakEquivalence_iff (f : X ⟶ Y) :
    Canon.IsWeakEquivalence f ↔ IsWeakEquivalence f := by
  have key : ∀ Z : SSet.{u}, SSet.mapπ₀ ((MonoidalClosed.pre f).app Z) ∘ toMappingComponent =
      toMappingComponent ∘ HomotopyClass.precomp f Z := by
    intro Z
    funext c
    obtain ⟨F, rfl⟩ := HomotopyClass.mk_surjective c
    rw [Function.comp_apply, Function.comp_apply, HomotopyClass.precomp_mk, toMappingComponent_mk,
      toMappingComponent_mk, SSet.mapπ₀_mk, InfinityCat.pre_app_mapVertex]
  have hiff : ∀ Z : SSet.{u}, Function.Bijective (SSet.mapπ₀ ((MonoidalClosed.pre f).app Z)) ↔
      Function.Bijective (HomotopyClass.precomp f Z) := fun Z => by
    rw [← Function.Bijective.of_comp_iff _ (toMappingComponent_bijective (X := Y) (W := Z)),
      key Z, Function.Bijective.of_comp_iff' (toMappingComponent_bijective (X := X) (W := Z))]
  exact ⟨fun h W hW => (hiff W).1 (h W hW), fun h W hW => (hiff W).2 (h W)⟩

end HigherCat.Bridge
