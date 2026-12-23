import Canon.Lemmas.InfinityCat.CoherentNerveClasses
import Canon.Lemmas.InfinityCat.LeftFibrationHomotopies
import Canon.Lemmas.SSet.NerveRightKanExtension
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.StrictDiagrams

/-!
# Morphisms between strict diagrams of spaces

Two diagrams of Kan complexes on a small category are functors to the infinity-category of spaces.
The morphisms between these functors are the maps between the left fibrations of sections, up to
homotopy over the nerve.

See more: Lurie, *Higher topos theory*, Section 3.2.

## Main definitions and results

* `ComplementaryLemmas.StrictDiagrams.vertex F`: the functor to spaces of a strict diagram `F`.
* `ComplementaryLemmas.StrictDiagrams.subsingleton_hom_iff`: there is at most one morphism exactly when
  any two maps of sections are homotopic.
* `ComplementaryLemmas.StrictDiagrams.pre_indexMap_app`: restriction to a small category.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial
  SimplicialCategory Opposite SSet InfinityFoundations InfinityCat InfinityCat.LeftStraighten
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace ComplementaryLemmas.StrictDiagrams

section LeftFibrations

variable {B : SSet.{u}} {X Y : SSet.LFib B}

/-- Two maps of left fibrations are homotopic over the base. -/
def AreHomotopic (f g : X ⟶ Y) : Prop :=
  ∃ H : X.obj.left ⊗ Δ[1] ⟶ Y.obj.left, H ≫ Y.obj.hom = fst _ _ ≫ X.obj.hom ∧
    ι₀ ≫ H = f.hom.left ∧ ι₁ ≫ H = g.hom.left

/-- There is at most one morphism of left fibrations in the homotopy category exactly when any two
maps are homotopic over the base. -/
theorem subsingleton_hom_objVertex_iff :
    Subsingleton (hoObj (CoherentNerve.objVertex X) ⟶ hoObj (CoherentNerve.objVertex Y)) ↔
      ∀ f g : X ⟶ Y, AreHomotopic f g := by
  have : SSet.Quasicategory (SimplicialNerve (SSet.LFib B)) := SSet.LFib.quasicategory_nerve B
  constructor
  · intro h f g
    obtain ⟨e, h₁, h₀⟩ := (CoherentNerve.homMk_nerveEdge_eq_iff f g).1 (h.elim _ _)
    exact exists_homotopy_of_sHomEdge e h₁ h₀
  · refine fun h => ⟨fun m m' => ?_⟩
    obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq m
    obtain ⟨e', rfl⟩ := TwoCells.exists_homMk_eq m'
    obtain ⟨f, hf⟩ := CoherentNerve.exists_nerveEdge_eq e
    obtain ⟨f', hf'⟩ := CoherentNerve.exists_nerveEdge_eq e'
    obtain ⟨H, hH, H₀, H₁⟩ := h f' f
    obtain rfl : CoherentNerve.nerveEdge f = e := SSet.Edge.ext hf
    obtain rfl : CoherentNerve.nerveEdge f' = e' := SSet.Edge.ext hf'
    exact (CoherentNerve.homMk_nerveEdge_eq_iff f' f).2
      (exists_sHomEdge_of_mapOverHomotopy H hH H₀ H₁)

end LeftFibrations

variable {I : Type u} [SmallCategory I]

/-- The nerve of a small category, one universe up. -/
abbrev index (I : Type u) [SmallCategory I] : SSet.{u + 1} :=
  SSet.uliftFunctor.{u + 1, u}.obj (nerve I)

/-- The functor to spaces of a diagram of Kan complexes. -/
def vertex (F : I ⥤ InfinityCat.Kan.{u}) :
    ((ihom (index I)).obj SSet.infinityCategoryOfSpaces.{u}) _⦋0⦌ :=
  (curry (evalChains (𝟙 (nerve I)) ≫ CoherentNerve.ofNerve InfinityCat.Kan.{u})).app _
    (nerveEquiv.symm F)

/-- The left fibration of sections of a diagram of Kan complexes. -/
abbrev sections (F : I ⥤ InfinityCat.Kan.{u}) : SSet.LFib (nerve I : SSet.{u}) :=
  (diagramsToLFib (𝟙 (nerve I))).obj F

/-- **Morphisms between strict diagrams.** There is at most one morphism between the functors to
spaces exactly when any two maps of sections are homotopic over the nerve. -/
theorem subsingleton_hom_iff (F G : I ⥤ InfinityCat.Kan.{u}) :
    Subsingleton (hoObj (vertex F) ⟶ hoObj (vertex G)) ↔
      ∀ f g : sections F ⟶ sections G, AreHomotopic f g := by
  obtain ⟨Φ, hΦ, hnat⟩ := exists_straightening_of_diagrams (𝟙 (nerve I : SSet.{u}))
  have : (leftFibrationCategory (nerve I : SSet.{u})).Quasicategory := hΦ.2.1
  have : SSet.Quasicategory (SSet.LFib.nerve (nerve I : SSet.{u})) := hΦ.2.1
  have key (F : I ⥤ InfinityCat.Kan.{u}) : Nonempty (hoObj (Φ.app _ (vertex F)) ≅
      hoObj (CoherentNerve.objVertex (sections F))) := by
    obtain ⟨e, he⟩ := (CobordismGeneral.Localisation.areNaturallyEquivalent_of_natEquiv
      hnat).exists_edge (nerveEquiv.symm F)
    exact SatakeTheory.AnimatedEquivalence.nonempty_iso_of_isInvertibleEdge he
  have := isEquivalence_hoFunctor_map hΦ
  obtain ⟨i⟩ := key F
  obtain ⟨j⟩ := key G
  let E : (hoObj (vertex F) ⟶ hoObj (vertex G)) ≃
      (hoObj (CoherentNerve.objVertex (sections F)) ⟶
        hoObj (CoherentNerve.objVertex (sections G))) :=
    (Functor.FullyFaithful.ofFullyFaithful (SSet.hoFunctor.map Φ).toFunctor).homEquiv.trans
      (i.homCongr j)
  exact E.subsingleton_congr.trans subsingleton_hom_objVertex_iff

section Restriction

variable {J : Type (u + 1)} [Category.{u} J]

/-- A functor from a small category, on the nerves. -/
def indexMap (T : I ⥤ J) : index I ⟶ (nerve J : SSet.{u + 1}) where
  app d := ↾fun x => (x.down : ComposableArrows I d.unop.len) ⋙ T
  naturality _ _ _ := rfl

/-- The functor to spaces of a diagram is its nerve, seen in spaces. -/
theorem vertex_eq (F : I ⥤ InfinityCat.Kan.{u}) :
    vertex F = diagramVertex (indexMap F ≫ CoherentNerve.ofNerve InfinityCat.Kan.{u}) := by
  refine (diagramVertex_homOfVertex_eq (vertex F)).symm.trans
    ((congrArg diagramVertex (SSet.homOfVertex_curry_app _ _)).trans ?_)
  rw [← Category.assoc]
  refine congrArg (fun f => diagramVertex (f ≫ CoherentNerve.ofNerve InfinityCat.Kan.{u})) ?_
  ext d x
  refine CategoryTheory.Functor.hext (fun i => rfl) fun i j f => heq_of_eq ?_
  exact Category.comp_id _

/-- Restriction of a strict diagram along a functor from a small category. -/
theorem pre_indexMap_app (T : I ⥤ J) (F : J ⥤ InfinityCat.Kan.{u}) :
    ((pre (indexMap T)).app infinityCategoryOfSpaces.{u}).app _
        (diagramVertex (nerveMap F ≫ CoherentNerve.ofNerve InfinityCat.Kan.{u})) =
      vertex (T ⋙ F) := by
  rw [pre_app_diagramVertex, vertex_eq]
  rfl

end Restriction

end ComplementaryLemmas.StrictDiagrams

end
