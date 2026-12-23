import Canon.Other.Proofs.Lemmas.HigherCategory.Homotopic
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.FullyFaithfulEquivalence
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.InnerAnodyne

/-!
# Cotensors of Segal spaces by spaces

The cotensor of a discretely fibrant Segal space by a simplicial set, taken levelwise, is again
one. In a complete Segal space a family of edges parametrised by a simplicial set is invertible as
soon as its members are.

## Main results

* `HigherFusion.IsDiscretelyFibrant.cotensor`,
  `HigherFusion.IsSegalSpace.cotensor`
-/

open Canon Canon.SimplicialSpace
open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen

universe u

namespace HigherFusion

/-- Composition sends the vertex of a map to that of the composite. -/
theorem ihom_map_ihomVertex {P S S' : SSet.{u}} (F : S ⟶ S') (w : P ⟶ S) :
    ((ihom P).map F).app (op ⦋0⦌) (ihomVertex w) = ihomVertex (w ≫ F) := by
  rw [ihomVertex, ← SSet.yonedaEquiv_comp, ← curry_natural_right, Category.assoc]
  rfl

namespace mapSpace

open Canon.mapSpace

variable {J : Type} [SmallCategory J] {X X' Z : J ⥤ SSet.{u}} {A B : SSet.{u}}

/-- Maps into the mapping space into a cotensor are maps out of the product. -/
noncomputable def ihomTargetEquiv (X Z : J ⥤ SSet.{u}) (K A : SSet.{u}) :
    (A ⟶ mapSpace X (Z ⋙ ihom K)) ≃ (K ⊗ A ⟶ mapSpace X Z) :=
  homEquiv.trans ((cotensorEquiv K).symm.trans ((tensorEquiv X Z A K).trans
    ((β_ A K).homCongr (Iso.refl _))))

theorem ihomTargetEquiv_apply (K : SSet.{u}) (ψ : A ⟶ mapSpace X (Z ⋙ ihom K)) :
    ihomTargetEquiv X Z K A ψ =
      (β_ K A).hom ≫ tensorEquiv X Z A K ((cotensorEquiv K).symm (homEquiv ψ)) := by
  simp [ihomTargetEquiv, SymmetricCategory.braiding_swap_eq_inv_braiding]

/-- The correspondence is natural in the diagram. -/
theorem ihomTargetEquiv_precomp (f : X ⟶ X') (K : SSet.{u})
    (ψ : A ⟶ mapSpace X' (Z ⋙ ihom K)) :
    ihomTargetEquiv X Z K A (ψ ≫ precomp f (Z ⋙ ihom K)) =
      ihomTargetEquiv X' Z K A ψ ≫ precomp f Z := by
  rw [ihomTargetEquiv_apply, ihomTargetEquiv_apply, Category.assoc, ← tensorEquiv_precomp]
  congr 2

/-- The correspondence is natural in the simplicial set. -/
theorem ihomTargetEquiv_comp (i : A ⟶ B) (K : SSet.{u})
    (ψ : B ⟶ mapSpace X (Z ⋙ ihom K)) :
    ihomTargetEquiv X Z K A (i ≫ ψ) = K ◁ i ≫ ihomTargetEquiv X Z K B ψ := by
  rw [ihomTargetEquiv_apply, ihomTargetEquiv_apply,
    BraidedCategory.braiding_naturality_right_assoc, ← tensorHom_id, ← tensorEquiv_comp,
    Category.id_comp]
  congr 2

/-- Restriction into a cotensor lifts against a map when restriction lifts against its product. -/
theorem hasLiftingProperty_precomp_ihom {i : A ⟶ B} {f : X ⟶ X'} (K : SSet.{u})
    (h : HasLiftingProperty (K ◁ i) (precomp f Z)) :
    HasLiftingProperty i (precomp f (Z ⋙ ihom K)) := by
  refine ⟨fun {u v} w ↦ ?_⟩
  have sq : CommSq (ihomTargetEquiv X' Z K A u) (K ◁ i) (precomp f Z)
      (ihomTargetEquiv X Z K B v) :=
    ⟨by rw [← ihomTargetEquiv_precomp, ← ihomTargetEquiv_comp, w.w]⟩
  refine CommSq.HasLift.mk' ⟨(ihomTargetEquiv X' Z K B).symm sq.lift, ?_, ?_⟩
  · exact (ihomTargetEquiv X' Z K A).injective (by
      rw [ihomTargetEquiv_comp, Equiv.apply_symm_apply, sq.fac_left])
  · exact (ihomTargetEquiv X Z K B).injective (by
      rw [ihomTargetEquiv_precomp, Equiv.apply_symm_apply, sq.fac_right])

end mapSpace

variable {X : SimplicialSpace.{u}}

private theorem mono_whiskerLeft (K : SSet.{u}) {A B : SSet.{u}} (i : A ⟶ B) [Mono i] :
    Mono (K ◁ i) :=
  ⟨fun g h w ↦ CartesianMonoidalCategory.hom_ext _ _
    (by simpa using w =≫ CartesianMonoidalCategory.fst _ _)
    ((cancel_mono i).1 (by simpa using w =≫ CartesianMonoidalCategory.snd _ _))⟩

/-- A cotensor of a discretely fibrant simplicial space is discretely fibrant. -/
theorem IsDiscretelyFibrant.cotensor (hF : X.IsDiscretelyFibrant) (K : SSet.{u}) :
    IsDiscretelyFibrant (X ⋙ ihom K) := fun _ _ c hc ↦ by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro A B i hi
  have := hF c hc
  have hi' : SSet.anodyneExtensions i := MorphismProperty.le_llp_rlp _ _ hi
  exact mapSpace.hasLiftingProperty_precomp_ihom K
    (hi'.whiskerLeft K _
      ((HomotopicalAlgebra.fibration_iff _).1 this))

/-- Restriction into a cotensor is a trivial fibration where restriction is one. -/
theorem restrictionEquivalences_cotensor {P Q : SSet.{u}} {c : P ⟶ Q}
    (h : X.restrictionEquivalences c) (K : SSet.{u}) :
    restrictionEquivalences (X ⋙ ihom K) c := fun _ _ i hi ↦ by
  have : Mono i := hi
  exact mapSpace.hasLiftingProperty_precomp_ihom K (h _ (mono_whiskerLeft K i))

/-- A cotensor of a discretely fibrant Segal space is a Segal space. -/
theorem IsSegalSpace.cotensor (hX : X.IsSegalSpace) (hF : X.IsDiscretelyFibrant) (K : SSet.{u}) :
    IsSegalSpace (X ⋙ ihom K) := by
  have hG := IsDiscretelyFibrant.cotensor hF K
  have hK : ∀ a, SSet.KanComplex ((X ⋙ ihom K).obj a) := fun a ↦ by
    have := hG.kanComplex_mapSpace (SSet.stdSimplex.obj a.unop)
    exact isFibrant_of_fibration (evalStd a.unop (X ⋙ ihom K)).inv
  refine ⟨hK, fun m l ↦ (hG.isHomotopyPullback_iff hK m l).2 ?_⟩
  obtain ⟨e⟩ := nonempty_arrowIso_spineMap (X ⋙ ihom K) m l
  exact (MorphismProperty.rlp _).arrow_mk_iso_iff e |>.1
    (restrictionEquivalences_cotensor (hF.restrictionEquivalences_spine hX m l) K)

/-- In a complete Segal space a family of edges whose members are invertible is invertible. -/
theorem isInvertibleEdge_ihomVertex (hX : X.IsCompleteSegalSpace) {K : SSet.{u}}
    (f : K ⟶ X _⦋1⦌) (hf : ∀ k, X.IsInvertibleEdge (f.app _ k)) :
    IsInvertibleEdge (X ⋙ ihom K) (ihomVertex f) := by
  let u : K ⟶ (X.invertibleEdges : SSet) :=
    componentsLift X.invertibleClasses f fun k ↦ ⟨_, rfl, hf k⟩
  have hu : u ≫ X.invertibleEdges.ι = f := componentsLift_ι _ _ _
  have h := (hX.isHomotopic_invertibleEdges 0).precomp u
  rw [hu, reassoc_of% hu] at h
  refine IsInvertibleEdge.of_π₀_eq
    (isInvertibleEdge_σ (X := X ⋙ ihom K) (ihomVertex (f ≫ X.vertex ⦋1⦌ 0))) ?_
  refine Eq.trans ?_ h.symm
  refine congrArg SSet.π₀.mk ((ihom_map_ihomVertex _ _).trans (congrArg ihomVertex ?_))
  rw [Category.assoc]
  exact congrArg (fun θ : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ ↦
    f ≫ X.vertex ⦋1⦌ 0 ≫ X.map θ.op) (Subsingleton.elim _ _)

namespace IsWeakEquivalence

open Canon.IsWeakEquivalence

/-- A map of Kan complexes inducing bijections on the components of all mapping spaces into them is
a weak equivalence. -/
theorem of_bijective_ihom_map {X Y : SSet.{u}} [SSet.KanComplex X] [SSet.KanComplex Y] {f : X ⟶ Y}
    (h : ∀ K : SSet.{u}, Function.Bijective (SSet.mapπ₀ ((ihom K).map f))) :
    IsWeakEquivalence f := by
  obtain ⟨c, hc⟩ := (h Y).2 (SSet.π₀.mk (ihomVertex (𝟙 Y)))
  obtain ⟨v, rfl⟩ := c.mk_surjective
  obtain ⟨g, rfl⟩ := ihomVertex_surjective v
  rw [SSet.mapπ₀_mk, ihom_map_ihomVertex] at hc
  refine of_isHomotopic (g := g) ((h X).1 ?_) hc
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, ihom_map_ihomVertex, ihom_map_ihomVertex,
    Category.assoc, Category.id_comp]
  exact (IsHomotopic.precomp hc f).trans (IsHomotopic.of_eq (Category.comp_id f))

end IsWeakEquivalence

end HigherFusion
