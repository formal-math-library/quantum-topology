/-
The isomorphism between the dual surface and the one with halved vectors.
-/
import Canon.Lemmas.DGGPR.LawsHold.CylinderUnit
import Canon.Lemmas.DefectTQFT.RT.MiddleRays
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.BordismSystem
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.StateGluing

/-!
# Change of the lengths of framing vectors

Cylinders of the identity between surfaces whose marked points have the same rays give
isomorphisms of the spaces of a theory, and graphs with one figure in one bordism have maps that
correspond under them.  For a triangulated surface this identifies the space of the dual surface
with that of the surface with halved vectors.

## Main results

* `FieldTheoryResults.Orbifold.exists_rayEquiv`: the isomorphisms of same rays.
* `FieldTheoryResults.Orbifold.exists_halfSurfaceIso`: the isomorphisms of the halved vectors.
* `FieldTheoryResults.Orbifold.exists_readsSystem`: dual graphs read their systems through them.
-/

open Set CategoryTheory MonoidalCategory
open scoped Manifold ContDiff
open DGGPR DefectTQFT DefectTQFT.MappingCylinder

noncomputable section

universe v u

namespace FieldTheoryResults.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

section Rays

variable {k : Type v} [Field k] {obj : DecoratedSurface C → ModuleCat.{v} k}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {ε : 𝟙_ (ModuleCat.{v} k) ≅ obj DecoratedSurface.empty}

/-- Surfaces that differ in the lengths of the vectors of their marked points: `S'` has the
marked points `m`, with the rays of those of `S`. -/
theorem exists_identity_cylinder {S : DecoratedSurface C} {m : Set (MarkedPoint C S.surface)}
    (hfin : m.Finite) (hinj : InjOn MarkedPoint.pt m) (h : SameRays S.marks m) :
    ∃ A : DecoratedCobordism S (withMarks S m hfin hinj),
      DecoratedCobordism.IsMappingCylinder (S := S) (S' := withMarks S m hfin hinj)
        (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) A := by
  refine exists_cylinder_of_sameRays (T := withMarks S m hfin hinj) (SurfaceIso.refl S).preserves
    (SurfaceIso.refl S).comap_lagrangian ?_
  exact (congrArg (fun X => SameRays X m) (SurfaceIso.refl S).image_marks).mpr h

variable (hZ : IsGraphFunctor obj map μ ε)
include hZ

/-- An identity cylinder before a cobordism only changes the vectors of its bottom. -/
theorem map_comp_of_cylinder_in {S T : DecoratedSurface C} {m : Set (MarkedPoint C S.surface)}
    {hfin : m.Finite} {hinj : InjOn MarkedPoint.pt m} (h : SameRays S.marks m)
    {A : DecoratedCobordism (withMarks S m hfin hinj) S}
    (hA : DecoratedCobordism.IsMappingCylinder (S := withMarks S m hfin hinj) (S' := S)
      (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) A)
    (M : DecoratedCobordism S T) :
    map A ≫ map M = map (reframeIn M hfin hinj h) := by
  obtain ⟨X, hX⟩ := DecoratedCobordism.exists_isGluing A M
  rw [← hZ.map_comp A M X hX]
  exact hZ.map_congr _ _ (DecoratedCobordism.refl_gluing
    (isMappingCylinder_reframeOut hfin hinj h hA) (isGluing_reframe_middle hfin hinj h hX))

/-- An identity cylinder after a cobordism only changes the vectors of its top. -/
theorem map_comp_of_cylinder_out {S T : DecoratedSurface C} {m : Set (MarkedPoint C T.surface)}
    {hfin : m.Finite} {hinj : InjOn MarkedPoint.pt m} (h : SameRays T.marks m)
    {A : DecoratedCobordism T (withMarks T m hfin hinj)}
    (hA : DecoratedCobordism.IsMappingCylinder (S := T) (S' := withMarks T m hfin hinj)
      (Diffeomorph.refl (𝓡 2) T.surface.carrier ∞) A)
    (M : DecoratedCobordism S T) :
    map M ≫ map A = map (reframeOut M hfin hinj h) := by
  obtain ⟨X, hX⟩ := DecoratedCobordism.exists_isGluing M A
  rw [← hZ.map_comp M A X hX]
  have e := DecoratedCobordism.gluing_refl
    (isMappingCylinder_reframeOut (T := withMarks T m hfin hinj) T.finite_marks T.injOn_pt
      h.symm hA)
    (isGluing_reframeOut (T := withMarks T m hfin hinj) T.finite_marks T.injOn_pt h.symm hX)
  exact hZ.map_congr _ _ ((isDiffeomorphic_reframeOut_reframeOut (T := withMarks T m hfin hinj)
    T.finite_marks T.injOn_pt h.symm X).symm.trans (isDiffeomorphic_reframeOut hfin hinj h e))

/-- **The isomorphism of surfaces with the same rays**, the map of any identity cylinder. -/
theorem exists_rayEquiv {S : DecoratedSurface C} {m : Set (MarkedPoint C S.surface)}
    (hfin : m.Finite) (hinj : InjOn MarkedPoint.pt m) (h : SameRays S.marks m) :
    ∃ e : obj S ≅ obj (withMarks S m hfin hinj),
      ∀ A : DecoratedCobordism S (withMarks S m hfin hinj),
        DecoratedCobordism.IsMappingCylinder (S := S) (S' := withMarks S m hfin hinj)
          (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) A → map A = e.hom := by
  obtain ⟨A, hA⟩ := exists_identity_cylinder hfin hinj h
  obtain ⟨B, hB⟩ : ∃ B : DecoratedCobordism (withMarks S m hfin hinj) S,
      DecoratedCobordism.IsMappingCylinder (S := withMarks S m hfin hinj) (S' := S)
        (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) B :=
    exists_identity_cylinder (S := withMarks S m hfin hinj) S.finite_marks S.injOn_pt h.symm
  have hi : ∀ A : DecoratedCobordism S (withMarks S m hfin hinj),
      DecoratedCobordism.IsMappingCylinder (S := S) (S' := withMarks S m hfin hinj)
        (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) A →
        map B ≫ map A = 𝟙 _ ∧ map A ≫ map B = 𝟙 (obj S) := fun A hA => by
    refine ⟨?_, ?_⟩
    · rw [map_comp_of_cylinder_in hZ h hB A]
      obtain ⟨ψ, hψ, hfig, hw⟩ := hA
      exact hZ.map_id _ _ ⟨ψ, hψ, (figure_reframeIn A hfin hinj h).trans hfig, hw⟩
    · refine (map_comp_of_cylinder_in hZ (S := withMarks S m hfin hinj) (hfin := S.finite_marks)
        (hinj := S.injOn_pt) h.symm hA B).trans ?_
      obtain ⟨ψ, hψ, hfig, hw⟩ := hB
      exact hZ.map_id S _ ⟨ψ, hψ, (figure_reframeIn B S.finite_marks S.injOn_pt h.symm).trans hfig,
        hw⟩
  refine ⟨⟨map A, map B, (hi A hA).2, (hi A hA).1⟩, fun A' hA' => ?_⟩
  calc map A' = map A' ≫ map B ≫ map A := by rw [(hi A hA).1, Category.comp_id]
    _ = map A := by rw [← Category.assoc, (hi A' hA').2, Category.id_comp]

/-- **Graphs with one figure in one bordism have maps that correspond** under the identity
cylinders between surfaces with the same rays. -/
theorem map_comp_eq_of_figure_eq {S T : DecoratedSurface C} {m : Set (MarkedPoint C S.surface)}
    {hfin : m.Finite} {hinj : InjOn MarkedPoint.pt m} (h : SameRays S.marks m)
    {l : Set (MarkedPoint C T.surface)} {hfin' : l.Finite} {hinj' : InjOn MarkedPoint.pt l}
    (h' : SameRays T.marks l) {A : DecoratedCobordism S (withMarks S m hfin hinj)}
    (hA : DecoratedCobordism.IsMappingCylinder (S := S) (S' := withMarks S m hfin hinj)
      (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) A)
    {B : DecoratedCobordism T (withMarks T l hfin' hinj')}
    (hB : DecoratedCobordism.IsMappingCylinder (S := T) (S' := withMarks T l hfin' hinj')
      (Diffeomorph.refl (𝓡 2) T.surface.carrier ∞) B)
    (V : BordismB S.surface T.surface) (G : CobordismGraph (S := S) (S' := T) V)
    (G₀ : CobordismGraph (S := withMarks S m hfin hinj) (S' := withMarks T l hfin' hinj') V)
    (n : ℤ) (hfig : G.figure = G₀.figure) :
    map (⟨V, G, n⟩ : DecoratedCobordism S T) ≫ map B = map A ≫
      map (⟨V, G₀, n⟩ : DecoratedCobordism (withMarks S m hfin hinj)
        (withMarks T l hfin' hinj')) := by
  refine (map_comp_of_cylinder_out hZ h' hB ⟨V, G, n⟩).trans (Eq.trans ?_
    (map_comp_of_cylinder_in hZ (S := withMarks S m hfin hinj) (hfin := S.finite_marks)
      (hinj := S.injOn_pt) h.symm hA (⟨V, G₀, n⟩ : DecoratedCobordism (withMarks S m hfin hinj)
        (withMarks T l hfin' hinj'))).symm)
  obtain ⟨ψ, hψ, hψfig, -⟩ := DecoratedCobordism.isDiffeomorphic_refl
    (reframeOut (⟨V, G, n⟩ : DecoratedCobordism S T) hfin' hinj' h')
  refine hZ.map_congr _ _ ⟨ψ, hψ, hψfig.trans ?_, rfl⟩
  exact (figure_reframeOut _ _ _ _).trans (hfig.trans (figure_reframeIn (⟨V, G₀, n⟩ :
    DecoratedCobordism (withMarks S m hfin hinj) (withMarks T l hfin' hinj'))
      (S := withMarks S m hfin hinj) (hfin := S.finite_marks) (hinj := S.injOn_pt) h.symm).symm)

end Rays

section Half

variable [BraidedCategory C] {k : Type v} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}
  (D : SpecialOrbifoldDatum k θ) {r : k} (Z : RTTheory k θ r)

/-- The marked points with halved vectors have the rays of the dual marked points. -/
theorem sameRays_halfDualSurface (S : BordismB.ExtendedSurface)
    (τ : OrderedTriangulation S.surface) :
    SameRays (halfDualSurface D S τ).marks (D.dualSurface S τ).marks := by
  refine ⟨?_, ?_⟩ <;> rintro _ ⟨s, rfl⟩
  · exact ⟨_, ⟨s, rfl⟩, rfl, rfl, rfl, 2, two_pos, (smul_inv_smul₀ two_ne_zero _).symm⟩
  · exact ⟨_, ⟨s, rfl⟩, rfl, rfl, rfl, 2⁻¹, by norm_num, rfl⟩

/-- **The spaces of the dual surfaces and of those with halved vectors are isomorphic**, so that
graphs with one figure have corresponding maps. -/
theorem exists_halfSurfaceIso :
    ∃ Θ : ∀ (S : BordismB.ExtendedSurface) (τ : OrderedTriangulation S.surface),
        Z.obj (halfDualSurface D S τ) ≅ Z.obj (D.dualSurface S τ),
      ∀ {S S' : BordismB.ExtendedSurface} (V : BordismB S.surface S'.surface)
        (τ : OrderedTriangulation S.surface) (τ' : OrderedTriangulation S'.surface)
        (G : CobordismGraph (S := D.dualSurface S τ) (S' := D.dualSurface S' τ') V)
        (G₀ : CobordismGraph (S := halfDualSurface D S τ) (S' := halfDualSurface D S' τ') V)
        (n : ℤ), G.figure = G₀.figure →
        Z.map (⟨V, G, n⟩ : DecoratedCobordism (D.dualSurface S τ) (D.dualSurface S' τ')) =
          (Θ S τ).inv ≫ Z.map (⟨V, G₀, n⟩ : DecoratedCobordism (halfDualSurface D S τ)
            (halfDualSurface D S' τ')) ≫ (Θ S' τ').hom := by
  classical
  have h := fun (S : BordismB.ExtendedSurface) (τ : OrderedTriangulation S.surface) =>
    exists_rayEquiv Z.isGraphTQFT.1 (S := halfDualSurface D S τ)
      (D.dualSurface S τ).finite_marks (D.dualSurface S τ).injOn_pt
      (sameRays_halfDualSurface D S τ)
  choose Θ hΘ using h
  refine ⟨Θ, fun {S S'} V τ τ' G G₀ n hfig => ?_⟩
  obtain ⟨A, hA⟩ := exists_identity_cylinder (S := halfDualSurface D S τ)
    (D.dualSurface S τ).finite_marks (D.dualSurface S τ).injOn_pt
    (sameRays_halfDualSurface D S τ)
  obtain ⟨B, hB⟩ := exists_identity_cylinder (S := halfDualSurface D S' τ')
    (D.dualSurface S' τ').finite_marks (D.dualSurface S' τ').injOn_pt
    (sameRays_halfDualSurface D S' τ')
  have key := map_comp_eq_of_figure_eq Z.isGraphTQFT.1 (S := halfDualSurface D S τ)
    (T := halfDualSurface D S' τ') (sameRays_halfDualSurface D S τ)
    (sameRays_halfDualSurface D S' τ') hA hB V G₀ G n hfig.symm
  exact ((Θ S τ).eq_inv_comp).2 ((congrArg (· ≫ Z.map (⟨V, G, n⟩ :
    DecoratedCobordism (D.dualSurface S τ) (D.dualSurface S' τ'))) (hΘ S τ A hA).symm).trans
      (key.symm.trans (congrArg (Z.map (⟨V, G₀, n⟩ : DecoratedCobordism (halfDualSurface D S τ)
        (halfDualSurface D S' τ')) ≫ ·) (hΘ S' τ' B hB))))

/-- **The maps of dual graphs are read from the systems**, through the isomorphisms of the halved
vectors, when the figure of every dual graph is that of a graph between the surfaces with halved
vectors whose map is that of the system. -/
theorem exists_readsSystem
    (hfig : ∀ {S S' : BordismB.ExtendedSurface} (W : BordismB.ExtendedBordismB S S')
      (τ : OrderedTriangulation S.surface) (τ' : OrderedTriangulation S'.surface)
      (t : BordismTriangulation W.toBordismB τ τ')
      (G : CobordismGraph (S := D.dualSurface S τ) (S' := D.dualSurface S' τ') W.toBordismB),
      D.IsDualGraph t G → ∃ (n : t.toTriangulation.Simplex 3 → Fin 4 → Fin 4 → ℕ)
        (G₀ : CobordismGraph (S := halfDualSurface D S τ) (S' := halfDualSurface D S' τ')
          W.toBordismB), HasDualWeights t n ∧ G.figure = G₀.figure ∧
        (orbifoldData D t n).IsGraphMap (S := halfDualSurface D S τ)
          (S' := halfDualSurface D S' τ') Z.map W.weight
          (Z.map (⟨W.toBordismB, G₀, W.weight⟩ : DecoratedCobordism (halfDualSurface D S τ)
            (halfDualSurface D S' τ')))) :
    ∃ Θ : ∀ (S : BordismB.ExtendedSurface) (τ : OrderedTriangulation S.surface),
        Z.obj (halfDualSurface D S τ) ≅ Z.obj (D.dualSurface S τ), ReadsSystem Θ := by
  obtain ⟨Θ, hΘ⟩ := exists_halfSurfaceIso D Z
  refine ⟨Θ, fun {S S'} W τ τ' t G hG => ?_⟩
  obtain ⟨n, G₀, hn, he, hg⟩ := hfig W τ τ' t G hG
  exact ⟨n, _, hn, hg, hΘ W.toBordismB τ τ' G G₀ W.weight he⟩

end Half

end FieldTheoryResults.Orbifold

end
