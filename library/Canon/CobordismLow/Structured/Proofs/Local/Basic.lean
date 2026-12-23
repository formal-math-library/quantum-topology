import Canon.Bridge.Proofs.HigherCat.CoherentMapping.Properties
import Canon.CobordismLow.Structured.Proofs.Local.Setting
import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty

/-!
# Local maps of diagrams

Coherent transformations into a target `C` are maps into its
cobar construction, an injectively fibrant diagram. So a monomorphism is local exactly when
restriction along it is a trivial fibration, that is, when it lifts against the restrictions of
cotensors of these replacements along monomorphisms. Hence local monomorphisms are closed under
cobase change.

## Main results

* `CobordismLow.Local.isLocal_iff`: locality in terms of mapping spaces.
* `CobordismLow.Local.isLocal_of_llp`, `IsLocal.llp`: locality as a lifting property.
* `CobordismLow.Local.IsLocal.of_isPushout`: cobase change of local monomorphisms.
* `CobordismLow.Local.IsLocal.pushout_map`: invariance of pushouts along monomorphisms.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat HomotopicalAlgebra
open SSet.modelCategoryQuillen

namespace CobordismLow.Local

variable {N : ℕ}

/-- The cobar construction on the diagram of a symmetric monoidal `n`-fold Segal space. -/
noncomputable abbrev model (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} N) : (Diagram N) :=
  Canon.InjectiveReplacement.obj (Functor.uncurry.obj C)

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} N} {X Y W X' Y' : (Diagram N)}

/-- The cobar construction on a target is injectively fibrant. -/
theorem isInjectivelyFibrant_model (hC : IsTarget C) :
    Canon.IsInjectivelyFibrant (model C) :=
  Canon.InjectiveReplacement.isInjectivelyFibrant hC.kan

/-- Mapping spaces into the cobar construction are Kan complexes. -/
theorem kanComplex_mapSpace_model (hC : IsTarget C) (X : (Diagram N)) :
    SSet.KanComplex (Canon.mapSpace X (model C)) :=
  Canon.mapSpace.kanComplex (isInjectivelyFibrant_model hC)

/-- A map is local when restriction along it of mapping spaces into each replacement is a weak
equivalence. -/
theorem isLocal_iff {α : X ⟶ Y} :
    IsLocal α ↔ ∀ C, IsTarget C →
      Canon.IsWeakEquivalence (Canon.mapSpace.precomp α (model C)) := by
  refine forall₂_congr fun C _ ↦ ?_
  rw [← HigherCat.Bridge.isWeakEquivalence_iff, HigherCat.Bridge.precomp_eq,
    Canon.IsWeakEquivalence.comp_iff_right (Canon.IsWeakEquivalence.of_isIso _),
    Canon.IsWeakEquivalence.comp_iff_left (Canon.IsWeakEquivalence.of_isIso _)]

/-- Local maps restrict to weak equivalences of mapping spaces. -/
theorem IsLocal.isWeakEquivalence {α : X ⟶ Y} (h : IsLocal α)
    (hC : IsTarget C) :
    Canon.IsWeakEquivalence (Canon.mapSpace.precomp α (model C)) :=
  isLocal_iff.1 h C hC

/-- Restriction along a monomorphism is a fibration of mapping spaces into a replacement. -/
theorem fibration_precomp_model (α : X ⟶ Y) [Mono α] (hC : IsTarget C) :
    Fibration (Canon.mapSpace.precomp α (model C)) :=
  Canon.mapSpace.fibration_precomp α (isInjectivelyFibrant_model hC)

/-- Isomorphisms are local. -/
theorem isLocal_of_isIso (α : X ⟶ Y) [IsIso α] : IsLocal α := isLocal_iff.2 fun C _ ↦ by
  have : IsIso (Canon.mapSpace.precomp α (model C)) := by
    refine ⟨Canon.mapSpace.precomp (inv α) (model C), ?_, ?_⟩ <;>
      rw [← Canon.mapSpace.precomp_comp] <;> simp [Canon.mapSpace.precomp_id]
  exact Canon.IsWeakEquivalence.of_isIso _

/-- Levelwise weak equivalences are local. -/
theorem isLocal_of_levelwise {α : X ⟶ Y} (h : ∀ d, IsWeakEquivalence (α.app d)) : IsLocal α :=
  fun _ hC ↦ HigherCat.Bridge.isWeakEquivalence_precomp h hC.kan

/-- Composites of local maps are local. -/
theorem IsLocal.comp {α : X ⟶ Y} {β : Y ⟶ W} (hα : IsLocal α) (hβ : IsLocal β) :
    IsLocal (α ≫ β) := isLocal_iff.2 fun C hC ↦ by
  rw [Canon.mapSpace.precomp_comp]
  exact (hβ.isWeakEquivalence hC).comp (hα.isWeakEquivalence hC)

/-- Local maps cancel on the left of a composite. -/
theorem IsLocal.of_comp_left {α : X ⟶ Y} {β : Y ⟶ W} (hα : IsLocal α)
    (h : IsLocal (α ≫ β)) : IsLocal β := isLocal_iff.2 fun C hC ↦ by
  have := h.isWeakEquivalence hC
  rwa [Canon.mapSpace.precomp_comp,
    Canon.IsWeakEquivalence.comp_iff_left (hα.isWeakEquivalence hC)] at this

/-- Local maps cancel on the right of a composite. -/
theorem IsLocal.of_comp_right {α : X ⟶ Y} {β : Y ⟶ W} (hβ : IsLocal β)
    (h : IsLocal (α ≫ β)) : IsLocal α := isLocal_iff.2 fun C hC ↦ by
  have := h.isWeakEquivalence hC
  rwa [Canon.mapSpace.precomp_comp,
    Canon.IsWeakEquivalence.comp_iff_right (hβ.isWeakEquivalence hC)] at this

/-- In a commutative square with local sides, the fourth map is local when the opposite one
is. -/
theorem IsLocal.of_square {a : X ⟶ Y} {b : X' ⟶ Y'} {u : X ⟶ X'} {v : Y ⟶ Y'}
    (w : a ≫ v = u ≫ b) (hu : IsLocal u) (hv : IsLocal v) (ha : IsLocal a) : IsLocal b :=
  hu.of_comp_left (w ▸ ha.comp hv)

/-- Maps isomorphic as arrows to local maps are local. -/
theorem IsLocal.of_arrowIso {a : X ⟶ Y} {b : X' ⟶ Y'} (h : IsLocal a)
    (e : Arrow.mk a ≅ Arrow.mk b) : IsLocal b :=
  IsLocal.of_square (e.hom.w.symm : a ≫ e.hom.right = e.hom.left ≫ b)
    (have : IsIso e.hom.left := inferInstanceAs (IsIso (Arrow.leftFunc.map e.hom));
      isLocal_of_isIso _)
    (have : IsIso e.hom.right := inferInstanceAs (IsIso (Arrow.rightFunc.map e.hom));
      isLocal_of_isIso _) h

/-- The restrictions along monomorphisms of cotensors of replacements, against which local
monomorphisms lift. -/
inductive IsLocalisationTest : ∀ ⦃U V : (Diagram N)⦄, (U ⟶ V) → Prop where
  | intro (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} N) (hC : IsTarget C)
      (B L : SSet.{0}) (i : B ⟶ L) [Mono i] :
      IsLocalisationTest (Functor.whiskerLeft (model C) (MonoidalClosed.pre i))

/-- The tests as a property of maps of diagrams. -/
def localisationTests : MorphismProperty (Diagram N) := IsLocalisationTest

/-- A map with the lifting property against the tests restricts to trivial fibrations. -/
theorem rlp_precomp_of_llp {α : X ⟶ Y} (h : localisationTests.llp α)
    (hC : IsTarget C) :
    (MorphismProperty.monomorphisms SSet.{0}).rlp (Canon.mapSpace.precomp α (model C)) :=
  fun _ _ i hi ↦ (Canon.mapSpace.hasLiftingProperty_precomp_iff i α).2
    (h _ (have : Mono i := hi; .intro C hC _ _ i))

/-- A map with the lifting property against the tests is local. -/
theorem isLocal_of_llp {α : X ⟶ Y} (h : localisationTests.llp α) : IsLocal α :=
  isLocal_iff.2 fun _ hC ↦ .of_rlp (rlp_precomp_of_llp h hC)

/-- Restriction along a local monomorphism is a trivial fibration. -/
theorem IsLocal.rlp_precomp {α : X ⟶ Y} [Mono α] (h : IsLocal α)
    (hC : IsTarget C) :
    (MorphismProperty.monomorphisms SSet.{0}).rlp (Canon.mapSpace.precomp α (model C)) :=
  have := fibration_precomp_model α hC
  have := kanComplex_mapSpace_model hC X
  (h.isWeakEquivalence hC).rlp_of_fibration

/-- A local monomorphism has the lifting property against the tests. -/
theorem IsLocal.llp {α : X ⟶ Y} [Mono α] (h : IsLocal α) : localisationTests.llp α := by
  rintro _ _ _ ⟨C, hC, _, _, i⟩
  exact (Canon.mapSpace.hasLiftingProperty_precomp_iff i α).1 (h.rlp_precomp hC i ‹_›)

/-- The cobase change of a local monomorphism is local. -/
theorem IsLocal.of_isPushout {P Q R S : (Diagram N)} {a : P ⟶ Q} {b : P ⟶ R} {c : Q ⟶ S}
    {d : R ⟶ S} (sq : IsPushout a b c d) [Mono b] (hb : IsLocal b) : IsLocal c :=
  isLocal_of_llp (MorphismProperty.of_isPushout sq hb.llp)

/-- A map of pushout squares along monomorphisms which is local at three corners is local at
the fourth. -/
theorem IsLocal.pushout_map {P Q R S P' Q' R' S' : (Diagram N)} {a : P ⟶ Q} {b : P ⟶ R}
    {c : Q ⟶ S} {d : R ⟶ S} {a' : P' ⟶ Q'} {b' : P' ⟶ R'} {c' : Q' ⟶ S'} {d' : R' ⟶ S'}
    (sq : IsPushout a b c d) (sq' : IsPushout a' b' c' d') [Mono b] [Mono b']
    {p : P ⟶ P'} {q : Q ⟶ Q'} {r : R ⟶ R'} {s : S ⟶ S'} (wa : a ≫ q = p ≫ a')
    (wb : b ≫ r = p ≫ b') (wc : c ≫ s = q ≫ c') (wd : d ≫ s = r ≫ d') (hp : IsLocal p)
    (hq : IsLocal q) (hr : IsLocal r) : IsLocal s := isLocal_iff.2 fun C hC ↦ by
  let Z := model C
  let pre {U V : (Diagram N)} (f : U ⟶ V) := Canon.mapSpace.precomp f Z
  have := fibration_precomp_model b hC
  have := fibration_precomp_model b' hC
  have := kanComplex_mapSpace_model hC P
  have := kanComplex_mapSpace_model hC P'
  have := kanComplex_mapSpace_model hC Q
  have := kanComplex_mapSpace_model hC Q'
  have h₁ := (Canon.mapSpace.isPullback_precomp sq Z).flip
  have h₂ := (Canon.mapSpace.isPullback_precomp sq' Z).flip
  have w₁ : pre b' ≫ pre p = pre r ≫ pre b := by
    simp only [pre, ← Canon.mapSpace.precomp_comp, wb]
  have w₂ : pre a' ≫ pre p = pre q ≫ pre a := by
    simp only [pre, ← Canon.mapSpace.precomp_comp, wa]
  have hm := Canon.IsWeakEquivalence.pullback_map w₁ w₂ (hr.isWeakEquivalence hC)
    (hq.isWeakEquivalence hC) (hp.isWeakEquivalence hC)
  have e : pre s ≫ h₁.isoPullback.hom = h₂.isoPullback.hom ≫
      pullback.map _ _ _ _ (pre r) (pre q) (pre p) w₁ w₂ := by
    apply pullback.hom_ext <;>
      simp only [pre, pullback.map, Category.assoc, IsPullback.isoPullback_hom_fst,
        IsPullback.isoPullback_hom_snd, pullback.lift_fst, pullback.lift_snd,
        IsPullback.isoPullback_hom_fst_assoc, IsPullback.isoPullback_hom_snd_assoc,
        ← Canon.mapSpace.precomp_comp, wc, wd]
  have h := (Canon.IsWeakEquivalence.of_isIso h₂.isoPullback.hom).comp hm
  rw [← e] at h
  exact (Canon.IsWeakEquivalence.comp_iff_left (Canon.IsWeakEquivalence.of_isIso _)).1 h

end CobordismLow.Local
