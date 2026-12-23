/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.ExtendedHQFT
import Canon.Lemmas.HQFT.StateSum.Cylinder.Orientation
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Proofs.Spanning.LoopHandlebody
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Proofs.Spanning.TrackColouring

/-!
# Fillings of connected X-surfaces by handlebodies with loops

The map of a connected X-surface of positive genus, read on the model surface, extends over the
complement of the loops in the handlebody along the retraction of the collar.  With any tracks,
colours of their degrees and a morphism at the coupon this fills the X-surface.

## Main definitions

* `FieldTheoryResults.SurgeryHQFT.loopRetraction`: the retraction of the complement onto the surface.
* `FieldTheoryResults.SurgeryHQFT.loopsMap`, `FieldTheoryResults.SurgeryHQFT.loopsFilling`: the map and the filling.

## Main results

* `FieldTheoryResults.SurgeryHQFT.exists_genus`: a connected X-surface is an X-surface over a model one.
* `FieldTheoryResults.SurgeryHQFT.nonempty_loopTracks`: tracks exist.
* `FieldTheoryResults.SurgeryHQFT.nonempty_loopsFilling_surface_xHomeomorph`: the fillings fill.
-/

open Set Function CategoryTheory TensorCat DefectTQFT SkeinStructure.GraphBasis
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT

section

variable {g : ℕ} (hg : 0 < g) (p₀ : (Model.surface g).carrier)

/-- The retraction of the complement of the loops onto the surface. -/
def loopRetraction : C(↥(modelLoops hg p₀).supportᶜ, (Model.surface g).carrier) :=
  ⟨fun w => ((exists_modelLoops_retraction hg p₀).choose w).1,
    continuous_fst.comp (exists_modelLoops_retraction hg p₀).choose.continuous⟩

/-- The retraction fixes the surface. -/
theorem loopRetraction_incl (m : (Model.surface g).carrier)
    (hm : (modelBare g p₀).incl₁ m ∈ (modelLoops hg p₀).supportᶜ) :
    loopRetraction hg p₀ ⟨(modelBare g p₀).incl₁ m, hm⟩ = m :=
  congrArg Prod.fst ((exists_modelLoops_retraction hg p₀).choose_spec m hm)

variable {X : Type v'} [TopologicalSpace X] {x : X} (f : C((Model.surface g).carrier, X))
  (hf : f p₀ = x)

/-- The map on the complement of the loops. -/
def loopsMap : C(↥(modelLoops hg p₀).supportᶜ, X) :=
  f.comp (loopRetraction hg p₀)

include hf in
/-- Tracks of the loops exist: images of paths on the surface from the base point. -/
theorem nonempty_loopTracks :
    Nonempty ((∀ a, Path x (loopsMap hg p₀ f ((modelLoops hg p₀).arcBase a))) ×
      (∀ c, Path x (loopsMap hg p₀ f ((modelLoops hg p₀).couponBase c)))) := by
  have : LocallyPathConnectedSpace (Model.surface g).carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
  have : PathConnectedSpace (Model.surface g).carrier :=
    pathConnectedSpace_iff_connectedSpace.2 inferInstance
  exact ⟨(fun a => ((PathConnectedSpace.somePath p₀ (loopRetraction hg p₀
      ((modelLoops hg p₀).arcBase a))).map f.continuous).cast hf.symm rfl,
    fun c => ((PathConnectedSpace.somePath p₀ (loopRetraction hg p₀
      ((modelLoops hg p₀).couponBase c))).map f.continuous).cast hf.symm rfl)⟩

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] {S : BraidedGCrossed k G C}
  {φ : FundamentalGroup.Concat X x ≃* G}

/-- **The filling by the handlebody with coloured loops.** -/
def loopsFilling (u : Colouring S φ (modelLoops hg p₀) (loopsMap hg p₀ f)) : Filling S φ where
  bare := modelBare g p₀
  isEmpty₀ := inferInstanceAs (IsEmpty SphereCobordism.emptySurface.M)
  graph := modelLoops hg p₀
  map := loopsMap hg p₀ f
  map_basepoint p hp h :=
    (congrArg f ((loopRetraction_incl hg p₀ p h).trans hp)).trans hf
  colouring := u

end

variable {X : Type v'} [TopologicalSpace X] {x : X}

/-- **A connected X-surface is an X-surface over a model surface.** -/
theorem exists_genus (M : HQFT.XManifold.{0} X x 2) [ConnectedSpace M.M] :
    ∃ (g : ℕ) (e : M.M ≃ₘ⟮𝓡 2, 𝓡 2⟯ (Model.surface g).carrier),
      M.orientation.IsPreserving (SphereCobordism.ofOrientation (Model.surface g).orientation) e ∧
      ∃ p ∈ M.basepoints, M.basepoints = {p} := by
  let T : BordismB.ClosedOrientedManifold 2 := toClosedSurface M
  have : ConnectedSpace T.carrier := inferInstanceAs (ConnectedSpace M.M)
  obtain ⟨g, e, he⟩ := Model.exists_diffeomorph T
  refine ⟨g, e, fun m => (M.orientation.preservesAt_toOrientation_iff _ m).1 ?_, ?_⟩
  · rw [SphereCobordism.toOrientation_ofOrientation]
    exact he m
  · obtain ⟨m⟩ := ‹ConnectedSpace M.M›.toNonempty
    obtain ⟨p, ⟨hp, -⟩, -⟩ := M.existsUnique_basepoint m
    refine ⟨p, hp, eq_singleton_iff_unique_mem.2 ⟨hp, fun q hq => ?_⟩⟩
    refine (M.existsUnique_basepoint p).unique ⟨hq, ?_⟩ ⟨hp, mem_connectedComponent⟩
    rw [PreconnectedSpace.connectedComponent_eq_univ]
    trivial

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] {S : BraidedGCrossed k G C}
  {φ : FundamentalGroup.Concat X x ≃* G}

/-- The map of an X-surface read on the model surface. -/
def modelCharMap (M : HQFT.XManifold.{0} X x 2) {g : ℕ}
    (e : M.M ≃ₘ⟮𝓡 2, 𝓡 2⟯ (Model.surface g).carrier) : C((Model.surface g).carrier, X) :=
  M.charMap.comp ⟨e.symm, e.symm.continuous⟩

/-- At the image of the base point the map read on the model surface is the base point. -/
theorem modelCharMap_basepoint (M : HQFT.XManifold.{0} X x 2) {g : ℕ}
    (e : M.M ≃ₘ⟮𝓡 2, 𝓡 2⟯ (Model.surface g).carrier) {p : M.M} (hp : p ∈ M.basepoints) :
    modelCharMap M e (e p) = x :=
  (congrArg M.charMap (e.symm_apply_apply p)).trans (M.charMap_basepoint p hp)

/-- **The handlebody with coloured loops fills the X-surface.** -/
theorem nonempty_loopsFilling_surface_xHomeomorph (M : HQFT.XManifold.{0} X x 2) {g : ℕ}
    (hg : 0 < g) (e : M.M ≃ₘ⟮𝓡 2, 𝓡 2⟯ (Model.surface g).carrier)
    (he : M.orientation.IsPreserving
      (SphereCobordism.ofOrientation (Model.surface g).orientation) e)
    {p : M.M} (hp : p ∈ M.basepoints) (hB : M.basepoints = {p})
    (u : Colouring S φ (modelLoops hg (e p)) (loopsMap hg (e p) (modelCharMap M e))) :
    Nonempty ((loopsFilling hg (e p) (modelCharMap M e) (modelCharMap_basepoint M e hp)
      u).surface.XHomeomorph M) := by
  let Q := loopsFilling hg (e p) (modelCharMap M e) (modelCharMap_basepoint M e hp) u
  let f : HQFT.XManifold.XHomeomorph M Q.surface :=
    { toDiffeomorph := e
      isPreserving := he
      image_basepoints := by
        rw [hB, image_singleton]
        rfl
      charMap_comp := fun m => by
        show modelCharMap M e (loopRetraction hg (e p) ⟨(modelBare g (e p)).incl₁ (e m), _⟩) = _
        exact (congrArg (modelCharMap M e) (loopRetraction_incl hg (e p) (e m) _)).trans
          (congrArg M.charMap (e.symm_apply_apply m)) }
  exact ⟨f.symm⟩

end FieldTheoryResults.SurgeryHQFT

end
