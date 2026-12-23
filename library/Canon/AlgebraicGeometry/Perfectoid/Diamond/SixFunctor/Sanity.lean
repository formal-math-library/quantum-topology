import Canon.AlgebraicGeometry.Perfectoid.Diamond.SixFunctor
import Canon.Lemmas.ComplementaryLemmas.GroupSite.SmoothChart
import Canon.Lemmas.ComplementaryLemmas.SpatialIso
import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import Mathlib.CategoryTheory.Limits.Lattice
import Mathlib.CategoryTheory.Monoidal.Discrete

universe w u v u₂ v₂

open CategoryTheory Opposite Limits MonoidalCategory

namespace AlgebraicGeometry.Perfectoid.PerfdData

variable {C : Type u} [Category.{v} C] (P : PerfdData.{u, v, w} C) (sm : CohomologicalSmoothness C)

/-- A chart of an Artin v-stack is a surjective smooth chart. -/
theorem isChart_iff {V : Cᵒᵖ ⥤ Type v} {Y : Cᵒᵖ ⥤ Cat.{v, v}} (g : V ⋙ typeToCat ⟶ Y) :
    P.IsChart sm (Functor.whiskerRight g Cat.objects) ↔ P.IsSmoothChart sm g ∧
      ∀ (T : C) (t : Y.obj (op T)), Presheaf.IsLocallySurjective P.vTopology
        (Y.fiberProj (Functor.whiskerRight g Cat.objects) t) := by
  let e : (V ⋙ typeToCat) ⋙ Cat.objects ≅ V :=
    NatIso.ofComponents (fun S => (discreteEquiv (α := V.obj S)).toIso) fun _ => rfl
  exact ⟨fun h => ⟨⟨h.1.of_iso e, h.2.1⟩, h.2.2⟩, fun h => ⟨h.1.1.of_iso e.symm, h.1.2, h.2⟩⟩

open ComplementaryLemmas.GroupSite in
/-- A smooth chart starts from a diamond. On the v-site with one space `X` and a finite group `G` of
automorphisms, the one-point sheaf is a locally spatial v-sheaf, but a smooth chart of itself only
if `G` is trivial. -/
theorem isSmoothChart_id_iff {G : Type} [Group G] [Finite G]
    (sm : CohomologicalSmoothness (SingleObj G)) :
    (data G).IsSmoothChart sm (𝟙 ((Functor.const _).obj PUnit.{1} ⋙ typeToCat)) ↔
      Subsingleton G := by
  refine ⟨fun h => ?_, fun _ => isSmoothChart_of_unique sm (fun _ => unique_iso_discrete)
    (fun _ => ⟨inferInstanceAs (Unique PUnit)⟩) _⟩
  obtain ⟨e⟩ := (isDiamond_iff _).1 h.1.1
  exact (e.app (op (SingleObj.star G))).toEquiv.subsingleton_congr.2
    (inferInstanceAs (Subsingleton PUnit))

end AlgebraicGeometry.Perfectoid.PerfdData

namespace AlgebraicGeometry.Perfectoid.PerfdData

namespace PointSite

/-- The point site: one perfectoid space, a point, affinoid. -/
def pointData : PerfdData.{0, 0, 0} (Discrete PUnit.{1}) where
  space := (Functor.const _).obj (TopCat.of PUnit)
  ring := (Functor.const _).obj (CommRingCat.of PUnit)
  IsAffinoid _ := True
  openImmersion := ⊤
  isOpenEmbedding _ _ := by
    simpa using Topology.IsOpenEmbedding.id
  compactSpace _ := inferInstanceAs (CompactSpace PUnit)
  exists_point _ _ x _ _ := ⟨⟨⟨⟩⟩, x, 𝟙 _, 𝟙 _, Subsingleton.elim _ _, rfl, rfl⟩

/-- Cohomological smoothness on the point site: exactly the isomorphisms are smooth. -/
def isoSmooth : CohomologicalSmoothness (Discrete PUnit.{1}) where
  IsSmooth f := IsIso f
  isSmooth_of_isIso _ := inferInstance
  isSmooth_comp _ _ hf hg := by
    have := hf
    have := hg
    infer_instance
  isSmooth_pullback_snd _ _ hf := by
    have := hf
    infer_instance

/-- The point stack on the point site (the discrete stack on the one-point presheaf). -/
def pointStack : (Discrete PUnit.{1})ᵒᵖ ⥤ Cat.{0, 0} :=
  (Functor.const _).obj PUnit.{1} ⋙ typeToCat

/-- The map from the empty presheaf to the point stack. -/
def emptyToPoint :
    ((Functor.const (Discrete PUnit.{1})ᵒᵖ).obj PEmpty.{1}) ⋙ typeToCat ⟶ pointStack :=
  Functor.whiskerRight ((Functor.const _).map (TypeCat.ofHom fun x : PEmpty.{1} => x.elim))
    typeToCat

/-- On the point site with the isomorphisms as smooth maps, the map from the empty presheaf to the
point stack is not a smooth chart: its base change to the point is empty, not an isomorphism. -/
theorem not_isSmoothChart_emptyToPoint : ¬ pointData.IsSmoothChart isoSmooth emptyToPoint := by
  rintro ⟨-, h⟩
  obtain ⟨-, -, hs⟩ := h ⟨⟨⟩⟩ ⟨⟨⟩⟩
  have hs : IsIso (pointStack.fiberProj (Functor.whiskerRight emptyToPoint Cat.objects)
    (T := (⟨⟨⟩⟩ : Discrete PUnit.{1})) ⟨⟨⟩⟩) := hs
  obtain ⟨z, -⟩ := ((isIso_iff_bijective ((pointStack.fiberProj
    (Functor.whiskerRight emptyToPoint Cat.objects) (T := (⟨⟨⟩⟩ : Discrete PUnit.{1})) ⟨⟨⟩⟩).app
      (op ⟨⟨⟩⟩))).1 inferInstance).2 (𝟙 (⟨⟨⟩⟩ : Discrete PUnit.{1}))
  exact (ConcreteCategory.hom ((pullback.snd _ _ ≫ prod.fst :
    pointStack.fiber (Functor.whiskerRight emptyToPoint Cat.objects)
      (T := (⟨⟨⟩⟩ : Discrete PUnit.{1})) ⟨⟨⟩⟩ ⟶ _).app (op ⟨⟨⟩⟩)) z).as.elim

end PointSite

end AlgebraicGeometry.Perfectoid.PerfdData

