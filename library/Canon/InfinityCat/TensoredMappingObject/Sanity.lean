import Canon.AlgebraicTopology.Quasicategory.Stable.Spectrum.SuspensionOfSpaces
import Canon.InfinityCat.PresentableCategory.Sanity
import Canon.InfinityCat.TStructure
import Canon.InfinityCat.TensoredMappingObject
import Canon.InfinityCat.UnitTransformation.Sanity
import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.NonzeroSpectrum
import Canon.Lemmas.InfinityCat.ExactOfPreservesColimits
import Canon.Lemmas.InfinityCat.MappingObjectSpaces
import Canon.Lemmas.InfinityCat.NerveUniversalArrow
import Canon.Lemmas.InfinityCat.OrderBifunctors
import Canon.Lemmas.InfinityCat.PresentableMappingObjects
import Canon.Lemmas.InfinityCat.RestrictionOfScalars.Opposite
import Canon.Lemmas.InfinityCat.UnitorLaws
import Canon.Lemmas.InfinityCat.UnitorTensorProduct
import Canon.Lemmas.InfinityCat.UniversalArrowIsomorphism
import Canon.Lemmas.FurtherNotions.StableExample.Accessible
import Canon.Lemmas.FurtherNotions.StableExample.Nonzero
import Canon.Lemmas.SSet.JoyalHorn.Dual
import Canon.Lemmas.SSet.NerveOppositeCategory
import Canon.Models.ChaoticNerve.Cocones

/-!
# Tests for unitors and mapping objects

By the universal property of spectra they act on every presentable stable infinity-category, for
example on the derived infinity-category of a ring.  The action is unique, associative and linear,
and it exhibits `C` as the tensor product of spectra and `C`; the sphere spectrum is the unit of
spectra on both sides.  The universal property is a hypothesis of these tests;
`Canon.Lemmas.InfinityCat.Proofs.SpectraAction` proves it and has the same laws without hypotheses.
The zero spectrum acts as zero and suspended spectra act by suspended objects.  Forgetting the
spectrum is no action, nor is a constant functor; the zero spectrum is no unit, and a transformation
that starts at another functor is no unit constraint.

The mapping objects of the action are the mapping spectra: they exist, and the space `Ω^∞ M` is that
of the maps from `x` to `y`.  Mapping objects are defined for every functor `U × C ⟶ C`.  The truth
values act on the subsets of `ℕ` by `p • X = X` if `p` holds and `∅` otherwise; the mapping object
from `X` to `Y` is then the truth value of `X ⊆ Y`.  Between nerves of categories a mapping object
is one for which composition with the evaluation is bijective on morphisms, so it is unique up to
isomorphism.  For products of types it is the type of functions; the point is not one, though every
type has a map to it.  In infinity-categories a mapping object represents a space of maps and is
unique up to equivalence; bijections on components are not enough.
-/

namespace InfinityCat.TensoredMappingObjectSanity

universe w v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

/-! ### The action of spectra -/

section Action

open InfinityFoundations
open FurtherTheory.DerivedInfinityCategory (isStableCategory_derivedInfinityCategory)

variable {C D : SSet.{w + 1}} {S S' : spectra.{w} _⦋0⦌} {a b : spectra.{w} ⊗ C ⟶ C}
  {η θ : C ⊗ Δ[1] ⟶ C}

/-- The isomorphisms from the object `i` of an indiscrete category, as a transformation from the
constant functor to the identity. -/
def fromObject {I : Type u} (i : I) : ChaoticNerve.chaotic I ⊗ Δ[1] ⟶ ChaoticNerve.chaotic I :=
  ChaoticNerve.ofVertices fun p => if stdSimplex.obj₀Equiv p.2 = 0 then i else (p.1.obj 0).as

/-- Example: in an indiscrete category all objects are zero objects.  Spectra act on it by the
constant functor at `i`, and the isomorphisms from `i` are the unit constraint. -/
theorem isUnitor_indiscrete (hS : IsSphereSpectrum S) {I : Type (w + 1)} (i : I) :
    IsUnitor.{w} S (SSet.const (ChaoticNerve.pt i)) (fromObject i) := by
  have hI := ChaoticNerve.isChaotic_chaotic I
  have h₀ : ∀ x, IsZeroVertex (ChaoticNerve.chaotic I) x := ChaoticNerve.h_zero _ hI
  have hc : ∀ {A : SSet.{w + 1}}, PreservesSmallColimits.{w}
      (SSet.const (ChaoticNerve.pt i) : A ⟶ ChaoticNerve.chaotic I) :=
    preservesSmallColimits_const_of_isHomInitial (h₀ _).1
  refine ⟨⟨fun y => ?_, fun x => ?_⟩, ⟨hI.hom_ext fun a => ?_, hI.hom_ext fun a => ?_,
    fun k => ?_⟩, hS, ⟨inferInstance, ?_⟩, ChaoticNerve.isStableCategory_chaotic' i⟩
  · rw [SSet.comp_const]; exact hc
  · rw [SSet.comp_const]; exact hc
  · rw [SSet.comp_const, SSet.const_app_vertex, NatTrans.comp_app_apply, fromObject,
      ChaoticNerve.ofVertices_app_zero]
    rfl
  · rw [NatTrans.comp_app_apply, fromObject, ChaoticNerve.ofVertices_app_zero]
    exact ChaoticNerve.pt_obj a
  · exact (isStronglyInitial_of_isHomInitial (h₀ _).1).isInvertibleEdge
      (isStronglyInitial_of_isHomInitial (h₀ _).1) (Edge.mk' _)
  · exact PresentableCategorySanity.isPresentable_of_contractible
      (ChaoticNerve.trivialFibration_of_isChaotic hI ⟨ChaoticNerve.pt i⟩)

/-- The universal property of spectra: colimit-preserving functors from spectra to `C` are the
objects of `C`, by their value at `S`.  It holds for every sphere spectrum and every presentable
stable `C`, see `InfinityCat.isEquivalence_evalAt_sphere`. -/
abbrev IsFreeOn (S : spectra.{w} _⦋0⦌) (C : SSet.{w + 1}) : Prop :=
  IsEquivalence ((cocontinuousFunctors.{w} spectra.{w} C).ι ≫ evalAt C S)

/-- **Existence**: by the universal property spectra act on every presentable stable
infinity-category. -/
theorem exists_isUnitor [C.Quasicategory] (hC : IsPresentable.{w} C) (hCs : IsStableCategory C)
    (hS : IsSphereSpectrum S) (h : IsFreeOn S C) : ∃ a η, IsUnitor.{w} (C := C) S a η :=
  have := quasicategory_spectra.{w}
  let ⟨a, η, ha, hη⟩ := exists_isUnitConstraint hC h
  ⟨a, η, ha, hη, hS, ⟨inferInstance, hC⟩, hCs⟩

/-- Example: they act on the derived infinity-category of a ring. -/
theorem exists_isUnitor_derived (R : Type w) [Ring R] (hS : IsSphereSpectrum S)
    (h : IsFreeOn S (derivedInfinityCategory (ModuleCat.{w} R))) :
    ∃ a η, IsUnitor.{w} (C := derivedInfinityCategory (ModuleCat.{w} R)) S a η := by
  have hR := isStableCategory_derivedInfinityCategory (ModuleCat.{w} R)
  have := hR.quasicategory
  exact exists_isUnitor (FurtherNotions.StableExample.isPresentable_derived R) hR hS h

/-- A sphere spectrum acts as the identity. -/
theorem areNaturallyEquivalent_sphere (ha : IsUnitor.{w} S a η) :
    AreNaturallyEquivalent (lift (SSet.const S) (𝟙 C) ≫ a) (𝟙 C) :=
  ha.areNaturallyEquivalent_sphere

/-- **The action is canonical**: any two are naturally equivalent, also for different sphere
spectra. -/
theorem areNaturallyEquivalent_of_isUnitor (h : IsFreeOn S C) (ha : IsUnitor.{w} S a η)
    (hb : IsUnitor.{w} S' b θ) : AreNaturallyEquivalent a b :=
  ha.areNaturallyEquivalent_of_evalAt h hb

/-- **Associativity.**  Let `m` be the action of spectra on themselves, the smash product.  Then
acting by `m (s, t)` is acting by `t` and then by `s`. -/
theorem areNaturallyEquivalent_assoc (h : IsFreeOn S C)
    {m : spectra.{w} ⊗ spectra.{w} ⟶ spectra.{w}} {μ : spectra.{w} ⊗ Δ[1] ⟶ spectra.{w}}
    (hm : IsUnitor.{w} S m μ) (ha : IsUnitor.{w} S a η) :
    AreNaturallyEquivalent ((m ▷ C) ≫ a) ((α_ _ _ _).hom ≫ (spectra.{w} ◁ a) ≫ a) :=
  IsUnitor.areNaturallyEquivalent_assoc_of_evalAt h hm ha

/-- **The sphere spectrum is the unit of spectra.**  Smashing with it on the left is the identity by
definition; smashing with it on the right is the identity as well. -/
theorem areNaturallyEquivalent_sphere_right (h : IsFreeOn S spectra.{w})
    {m : spectra.{w} ⊗ spectra.{w} ⟶ spectra.{w}} {μ : spectra.{w} ⊗ Δ[1] ⟶ spectra.{w}}
    (hm : IsUnitor.{w} S m μ) :
    AreNaturallyEquivalent (lift (𝟙 spectra.{w}) (SSet.const S) ≫ m) (𝟙 spectra.{w}) :=
  IsUnitor.areNaturallyEquivalent_right_of_evalAt h hm

/-- **Linearity.**  Functors that preserve small colimits commute with the actions. -/
theorem areNaturallyEquivalent_linear {F : C ⟶ D} (hF : SSet.PreservesSmallColimits.{w} F)
    (h : IsFreeOn S D) {d : spectra.{w} ⊗ D ⟶ D} {δ : D ⊗ Δ[1] ⟶ D} (ha : IsUnitor.{w} S a η)
    (hd : IsUnitor.{w} S d δ) : AreNaturallyEquivalent (a ≫ F) ((spectra.{w} ◁ F) ≫ d) :=
  IsUnitor.areNaturallyEquivalent_linear_of_evalAt hF h ha hd

/-- **The unitor** `Sp ⊗ C ≃ C`: the action exhibits `C` as the tensor product of spectra and
`C`. -/
theorem isStableTensorProduct (ha : IsUnitor.{w} S a η) (h : ∀ (E : SSet.{w + 1})
      (_ : E.Quasicategory), IsPresentable.{w} E → IsStableCategory E → IsFreeOn S E) :
    IsStableTensorProduct.{w} a := by
  obtain ⟨_, hC⟩ := ha.2.2.2.1
  exact isStableTensorProduct_of_unit ha.1 (areNaturallyEquivalent_sphere ha) hC ha.2.2.2.2 h

/-- The zero spectrum acts as zero. -/
theorem isZeroVertex_app (ha : IsUnitor.{w} S a η) {z : spectra.{w} _⦋0⦌}
    (hz : IsZeroVertex spectra.{w} z) (c : C _⦋0⦌) : IsZeroVertex C (a.app (op ⦋0⦌) (z, c)) := by
  obtain ⟨_, -⟩ := ha.2.2.2.1
  have := quasicategory_spectra.{w}
  exact tensorWith_app a c z ▸
    isZeroVertex_app_of_preservesSmallColimits (ha.1.1 c) ha.2.2.2.2.exists_zero hz

/-- Acting commutes with suspension of the spectrum. -/
theorem isSuspension_app (ha : IsUnitor.{w} S a η) {s t : spectra.{w} _⦋0⦌}
    (h : IsSuspension spectra.{w} s t) (c : C _⦋0⦌) :
    IsSuspension C (a.app (op ⦋0⦌) (s, c)) (a.app (op ⦋0⦌) (t, c)) := by
  obtain ⟨_, -⟩ := ha.2.2.2.1
  have := quasicategory_spectra.{w}
  obtain ⟨F, hF, rfl, rfl⟩ := h
  rw [← tensorWith_app, ← tensorWith_app]
  refine ⟨_, mem_suspensionDiagrams_map (F := tensorWith a c)
    ((preservesSmallColimits_iff _).1 (ha.1.1 c) _ fun _ => inferInstance) (fun _ =>
      isZeroVertex_app_of_preservesSmallColimits (ha.1.1 c) ha.2.2.2.2.exists_zero) hF, ?_, ?_⟩
  all_goals
    rw [squareCorner, homOfVertex_map]
    rfl

/-- Forgetting the spectrum is no action unless `C` is zero, though the sphere acts as the
identity: the zero spectrum has to act as zero. -/
theorem not_isUnitor_snd {c : C _⦋0⦌} (hc : ¬ IsZeroVertex C c) :
    ¬ IsUnitor.{w} S (snd spectra.{w} C) (fst C Δ[1]) := fun h =>
  let ⟨_, hz, _⟩ := exists_isZeroVertex_spectra.{w}
  hc (isZeroVertex_app h hz c)

/-- So it is none on the derived infinity-category of a nonzero ring. -/
theorem not_isUnitor_snd_derived (R : Type w) [Ring R] [Nontrivial R] :
    ¬ IsUnitor.{w} S (snd _ (derivedInfinityCategory (ModuleCat.{w} R))) (fst _ Δ[1]) :=
  let ⟨_, hc⟩ := FurtherNotions.StableExample.exists_not_isHomInitial_derived R
  not_isUnitor_snd fun h => hc h.1

/-- A constant functor is no action unless `C` is zero, whatever the transformation to the
identity. -/
theorem not_isUnitor_const {z c : C _⦋0⦌} (hz : IsZeroVertex C z) (hc : ¬ IsZeroVertex C c) :
    ¬ IsUnitor.{w} S (SSet.const z) η := fun h => by
  obtain ⟨_, -⟩ := h.2.2.2.1
  have i := vertexIso_app_of_areNaturallyEquivalent (areNaturallyEquivalent_sphere h) c
  rw [SSet.comp_const, SSet.const_app_vertex] at i
  exact hc (isZeroVertex_of_iso i.some hz)

/-- The unit constraint is part of the action: on an indiscrete category the identity transformation
of the identity functor is none, as the sphere acts by a constant functor. -/
theorem not_isUnitor_indiscrete {I : Type (w + 1)} {i j : I} (hij : i ≠ j) :
    ¬ IsUnitor.{w} S (SSet.const (ChaoticNerve.pt i)) (fst (ChaoticNerve.chaotic I) Δ[1]) :=
  fun h => hij <| congrArg (fun x => (x.obj 0).as) <|
    (ConcreteCategory.congr_hom (NatTrans.congr_app h.2.1.1 (op ⦋0⦌)) (ChaoticNerve.pt j)).symm

/-- The zero spectrum is no unit, not even for the action on the zero category. -/
theorem not_isUnitor_of_isZeroVertex {z : spectra.{w} _⦋0⦌} (hz : IsZeroVertex spectra.{w} z) :
    ¬ IsUnitor.{w} z a η := fun h => by
  have := quasicategory_spectra.{w}
  obtain ⟨e, he⟩ := h.2.2.1
  exact FoundationalLemmas.SigmaInfinity.not_isUniversalArrow_of_isStronglyInitial
    (isStronglyInitial_of_isHomInitial hz.1) e he

/-- The mapping spectra of the source exist, as spectra are presentable. -/
theorem exists_isMappingObject [spectra.{w}.Quasicategory] (hSp : IsPresentable.{w} spectra.{w})
    (ha : IsUnitor.{w} S a η) (x y : C _⦋0⦌) :
    ∃ (M : spectra.{w} _⦋0⦌) (ev : Edge (a.app (op ⦋0⦌) (M, x)) y), IsMappingObject a x ev :=
  let ⟨_, hC⟩ := ha.2.2.2.1
  hSp.exists_isMappingObject hC ha.1 x y

end Action

/-! ### Mapping objects of actions on orders -/

section Orders

variable {P Q : Type u} [PartialOrder P] [PartialOrder Q]

/-- Tensoring with `x` has a mapping object to `y` at `M` exactly when `M` is the greatest
solution of `f (p, x) ≤ y`. -/
theorem isMappingObject_pairNerve_iff {g : P → Q → Q} (hg : Monotone fun z : P × Q => g z.1 z.2)
    {M : (nerve P) _⦋0⦌} {x y : (nerve Q) _⦋0⦌}
    (ev : Edge ((pairNerve hg).app (op ⦋0⦌) (M, x)) y) :
    IsMappingObject (pairNerve hg) x ev ↔
      ∀ p : P, g p (nerveEquiv x) ≤ nerveEquiv y → p ≤ nerveEquiv M := by
  have : (nerve Q).op.Quasicategory := SSet.JoyalHorn.quasicategory_op
  refine (isUniversalArrow_iff_of_hom_ext nerve_op_cylinder_ext nerve_op_cylinder_ext
    (opFunctor.map (tensorWith (pairNerve hg) x)) _).trans ?_
  constructor
  · intro h p hp
    refine (nonempty_edge_nerve_op_iff _ _).1 (h (opObjEquiv.symm (nerveEquiv.symm p)) ?_)
    exact (nonempty_edge_nerve_op_iff _ _).2 hp
  · intro h p hp
    exact (nonempty_edge_nerve_op_iff _ _).2 (h _ ((nonempty_edge_nerve_op_iff _ _).1 hp))

end Orders

/-- The action of a truth value on a subset of `ℕ`. -/
def act (p : Prop) (X : Set ℕ) : Set ℕ := {n | p ∧ n ∈ X}

theorem monotone_act : Monotone fun z : Prop × Set ℕ => act z.1 z.2 :=
  fun _ _ h _ hn => ⟨h.1 hn.1, h.2 hn.2⟩

/-- The mapping object from `X` to `Y` is the truth value of `X ⊆ Y`. -/
theorem isMappingObject_act_iff (M : Prop) (X Y : Set ℕ)
    (ev : Edge ((pairNerve monotone_act).app (op ⦋0⦌) (nerveEquiv.symm M, nerveEquiv.symm X))
      (nerveEquiv.symm Y)) :
    IsMappingObject (pairNerve monotone_act) (nerveEquiv.symm X) ev ↔ (M ↔ X ⊆ Y) := by
  refine (isMappingObject_pairNerve_iff monotone_act ev).trans ?_
  have hev : act M X ≤ Y := leOfHom (nerve.homEquiv ev)
  exact ⟨fun h => ⟨fun hM n hn => hev ⟨hM, hn⟩, fun hXY => h True (fun n hn => hXY hn.2) trivial⟩,
    fun h p hp hpp => h.2 fun n hn => hp ⟨hpp, hn⟩⟩

/-- The true value is the mapping object from `∅` to anything, the false one is not. -/
theorem not_isMappingObject_false
    (ev : Edge ((pairNerve monotone_act).app (op ⦋0⦌) (nerveEquiv.symm False, nerveEquiv.symm ∅))
      (nerveEquiv.symm (Set.univ : Set ℕ))) :
    ¬ IsMappingObject (pairNerve monotone_act) (nerveEquiv.symm (∅ : Set ℕ)) ev :=
  fun h => ((isMappingObject_act_iff _ _ _ ev).1 h).2 (Set.empty_subset _)

/-- An evaluation from the false value exists. -/
theorem nonempty_evaluation_false :
    Nonempty (Edge ((pairNerve monotone_act).app (op ⦋0⦌)
      (nerveEquiv.symm False, nerveEquiv.symm ∅)) (nerveEquiv.symm (Set.univ : Set ℕ))) := by
  let e := nerve.edgeMk (homOfLE (Set.subset_univ (nerveEquiv ((pairNerve monotone_act).app (op ⦋0⦌)
    (nerveEquiv.symm False, nerveEquiv.symm ∅)) : Set ℕ)))
  exact ⟨Edge.mk e.edge (e.src_eq.trans (Equiv.symm_apply_apply _ _)) e.tgt_eq⟩

/-! ### Mapping objects in categories -/

section Categories

variable {A B : Type u} [Category.{v} A] [Category.{v} B]

/-- The functor of two variables between nerves of a functor of two variables. -/
def bifunctorNerve (T : A × B ⥤ B) : nerve A ⊗ nerve B ⟶ nerve B where
  app _ := ↾fun σ => Functor.prod' σ.1 σ.2 ⋙ T
  naturality _ _ _ := rfl

variable (T : A × B ⥤ B) {M : A} {X Y : B}

/-- Tensoring with an object is the nerve of the functor of one variable. -/
theorem tensorWith_bifunctorNerve (X : B) :
    tensorWith (bifunctorNerve T) (nerveEquiv.symm X) = nerveMap (Prod.sectL A X ⋙ T) := by
  rfl

/-- A morphism `T (M, X) ⟶ Y` as an edge. -/
def evaluationEdge (η : T.obj (M, X) ⟶ Y) :
    Edge ((bifunctorNerve T).app (op ⦋0⦌) (nerveEquiv.symm M, nerveEquiv.symm X))
      (nerveEquiv.symm Y) :=
  Edge.mk (ComposableArrows.mk₁ η) (ComposableArrows.ext₀ rfl) (ComposableArrows.ext₀ rfl)

/-- In categories a mapping object is one for which composing with the evaluation is a bijection
from the morphisms `N ⟶ M` to the morphisms `T (N, X) ⟶ Y`, for every `N`. -/
theorem isMappingObject_bifunctorNerve_iff (η : T.obj (M, X) ⟶ Y) :
    IsMappingObject (bifunctorNerve T) (nerveEquiv.symm X) (evaluationEdge T η) ↔
      ∀ N : A, Function.Bijective fun g : N ⟶ M => T.map (Prod.mkHom g (𝟙 X)) ≫ η := by
  have := SSet.JoyalHorn.quasicategory_op (S := nerve A)
  have := SSet.JoyalHorn.quasicategory_op (S := nerve B)
  let F := Prod.sectL A X ⋙ T
  have hF : (nerveOppositeIso A).symm.hom ≫ nerveMap F.op =
      opFunctor.map (tensorWith (bifunctorNerve T) (nerveEquiv.symm X)) ≫
        (nerveOppositeIso B).symm.hom := by
    rw [tensorWith_bifunctorNerve]
    rfl
  have hF' : (nerveOppositeIso A).hom ≫
      opFunctor.map (tensorWith (bifunctorNerve T) (nerveEquiv.symm X)) =
        nerveMap F.op ≫ (nerveOppositeIso B).hom := by
    rw [tensorWith_bifunctorNerve]
    rfl
  have key : IsMappingObject (bifunctorNerve T) (nerveEquiv.symm X) (evaluationEdge T η) ↔
      IsUniversalArrow (nerveMap F.op)
        (nerveArrow (x := op Y) (z := op M) F.op η.op) := by
    constructor
    · intro h
      refine (h.of_isos (nerveOppositeIso A).symm (nerveOppositeIso B).symm hF
        (Edge.mk (ComposableArrows.mk₁ η.op) ?_ ?_) ?_).of_endpoints_eq ?_ ?_ _ ?_
      all_goals first
        | exact ComposableArrows.ext₀ rfl
        | exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
    · intro h
      refine (h.of_isos (nerveOppositeIso A) (nerveOppositeIso B) hF'
        (Edge.mk (opObjEquiv.symm (ComposableArrows.mk₁ η)) ?_ ?_) ?_).of_endpoints_eq ?_ ?_ _ ?_
      all_goals first
        | exact ComposableArrows.ext₀ rfl
        | exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  rw [key]
  constructor
  · intro h N
    have := h.bijective_nerve (op N)
    exact (opEquiv (op Y) (op (F.obj N))).bijective.comp
      (this.comp (opEquiv (op M) (op N)).symm.bijective)
  · intro h
    exact isUniversalArrow_nerveArrow _ _ fun w => (opEquiv _ _).symm.bijective.comp
      ((h w.unop).comp (opEquiv (op M) w).bijective)

/-- Two mapping objects for the same objects are isomorphic. -/
theorem nonempty_iso_of_isMappingObject {M' : A} {η : T.obj (M, X) ⟶ Y}
    {η' : T.obj (M', X) ⟶ Y}
    (h : IsMappingObject (bifunctorNerve T) (nerveEquiv.symm X) (evaluationEdge T η))
    (h' : IsMappingObject (bifunctorNerve T) (nerveEquiv.symm X) (evaluationEdge T η')) :
    Nonempty (M ≅ M') := by
  rw [isMappingObject_bifunctorNerve_iff] at h h'
  obtain ⟨f, hf⟩ := (h' M).2 η
  obtain ⟨g, hg⟩ := (h M').2 η'
  have e : ∀ {P Q R : A} (a : P ⟶ Q) (b : Q ⟶ R), T.map (Prod.mkHom (a ≫ b) (𝟙 X)) =
      T.map (Prod.mkHom a (𝟙 X)) ≫ T.map (Prod.mkHom b (𝟙 X)) := fun a b => by
    rw [← T.map_comp]; simp
  refine ⟨⟨f, g, (h M).1 ?_, (h' M').1 ?_⟩⟩ <;>
    simp only [e, Category.assoc] <;> simp_all [← prod_id]

end Categories

/-- Types act on types by products. -/
def product : Type × Type ⥤ Type where
  obj p := p.1 × p.2
  map f := ↾fun q => (f.1 q.1, f.2 q.2)

/-- The functions from `X` to `Y` are the mapping object for products of types. -/
theorem isMappingObject_function (X Y : Type) :
    IsMappingObject (bifunctorNerve product) (nerveEquiv.symm X)
      (evaluationEdge product (M := X → Y) (↾fun q => q.1 q.2)) := by
  refine (isMappingObject_bifunctorNerve_iff _ _).2 fun N => ⟨fun g g' h => ?_, fun k => ?_⟩
  · ext n x
    exact (ConcreteCategory.congr_hom h ((n, x) : N × X) :)
  · exact ⟨↾fun n x => k (n, x), rfl⟩

/-- The point, with the projection, is no mapping object from `Bool` to `Bool`: both sets of
morphisms are nonempty for every type, but four functions are not one. -/
theorem not_isMappingObject_point :
    ¬ IsMappingObject (bifunctorNerve product) (nerveEquiv.symm Bool)
      (evaluationEdge product (M := PUnit) (X := Bool) (Y := Bool) (↾fun q => q.2)) := fun h => by
  obtain ⟨g, hg⟩ := ((isMappingObject_bifunctorNerve_iff _ _).1 h PUnit).2
    (↾fun _ => true : (PUnit × Bool : Type) ⟶ Bool)
  exact Bool.false_ne_true
    ((ConcreteCategory.congr_hom hg ((PUnit.unit, false) : PUnit × Bool) :) : false = true)

/-! ### Infinity-categories -/

section InfinityCategories

variable {U C : SSet.{u}} [U.Quasicategory] [C.Quasicategory] {a : U ⊗ C ⟶ C} {x y : C _⦋0⦌}
  {M M' : U _⦋0⦌} {ev : Edge (a.app (op ⦋0⦌) (M, x)) y} {ev' : Edge (a.app (op ⦋0⦌) (M', x)) y}

/-- The maps from `N` to the mapping object form the space of maps from `a (N, x)` to `y`. -/
theorem exists_isHomotopyEquivalence_mapSpace (h : IsMappingObject a x ev) (N : U _⦋0⦌) :
    ∃ φ : U.mapSpace N M ⟶ C.mapSpace (a.app (op ⦋0⦌) (N, x)) y,
      InfinityFoundations.IsHomotopyEquivalence φ :=
  h.exists_isHomotopyEquivalence_mapSpace N

/-- Two mapping objects for the same objects are equivalent. -/
theorem exists_isInvertibleEdge_of_isMappingObject (h : IsMappingObject a x ev)
    (h' : IsMappingObject a x ev') : ∃ g : Edge M' M, IsInvertibleEdge g := by
  have := SSet.JoyalHorn.quasicategory_op (S := U)
  have := SSet.JoyalHorn.quasicategory_op (S := C)
  obtain ⟨g, hg⟩ := IsUniversalArrow.exists_isInvertibleEdge h h'
  obtain ⟨g, rfl⟩ := exists_opEdge_eq g
  exact ⟨g, (isInvertibleEdge_opEdge_iff g).1 hg⟩

end InfinityCategories

open InfinityFoundations in
/-- The mapping spectrum of the source: let `U` be spectra and `S` the sphere, the image of the
point under the left adjoint of `Ω^∞`.  Then `Ω^∞ M` is the space of maps from `x` to `y`. -/
theorem exists_isHomotopyEquivalence_omegaInfinity {C : SSet.{w + 1}} [C.Quasicategory]
    {L : infinityCategoryOfSpaces.{w} ⟶ spectra.{w}} (hL : IsLeftAdjoint L omegaInfinity.{w})
    {a : spectra.{w} ⊗ C ⟶ C} {η : C ⊗ Δ[1] ⟶ C}
    (ha : IsUnitor.{w} (L.app _ kanComplexNerve.point) a η) {x y : C _⦋0⦌}
    {M : spectra.{w} _⦋0⦌} {ev : Edge (a.app (op ⦋0⦌) (M, x)) y} (h : IsMappingObject a x ev) :
    ∃ φ : infinityCategoryOfSpaces.{w}.mapSpace kanComplexNerve.point (omegaInfinity.app _ M) ⟶
      C.mapSpace x y, IsHomotopyEquivalence φ :=
  h.exists_isHomotopyEquivalence_omegaInfinity hL ha.2.1

/-- Let the opposite of the simplicial set of two-cocycles, a model of `K(ℤ/2, 2)`, act on the
point.  Its mapping spaces have one component, as have those of the point, but they are not
contractible: so its vertex is no mapping object. -/
theorem not_isMappingObject_twoCocycles {M : (HigherCat.twoCocycles : SSet.{0}).op _⦋0⦌}
    {x y : (Δ[0] : SSet.{0}) _⦋0⦌}
    (ev : Edge ((stdSimplex.isTerminalObj₀.from
      ((HigherCat.twoCocycles : SSet.{0}).op ⊗ Δ[0])).app (op ⦋0⦌) (M, x)) y) :
    ¬ IsMappingObject (stdSimplex.isTerminalObj₀.from _) x ev := by
  intro h
  let T : Limits.IsTerminal (Δ[0] : SSet.{0}) := stdSimplex.isTerminalObj₀
  have := HigherCat.quasicategory_twoCocycles
  have := HigherCat.kanComplex_stdSimplex_zero.{0}
  have := SSet.JoyalHorn.quasicategory_op (S := (HigherCat.twoCocycles : SSet.{0}))
  have := SSet.JoyalHorn.quasicategory_op (S := (HigherCat.twoCocycles : SSet.{0}).op)
  have := SSet.JoyalHorn.quasicategory_op (S := (Δ[0] : SSet.{0}))
  have hn : ∀ {n : ℕ} (a b : (Δ[0] : SSet.{0}) _⦋n⦌), a = b := fun _ _ =>
    SSet.yonedaEquiv.symm.injective (T.hom_ext _ _)
  let i : (HigherCat.twoCocycles : SSet.{0}).op.op ≅ HigherCat.twoCocycles :=
    opFunctorCompOpFunctorIso.app _
  have hu := h.of_isos (G' := T.from _) i (stdSimplex.opIso ⦋0⦌) (T.hom_ext _ _)
    (Edge.mk (SSet.yonedaEquiv (T.from _)) (hn _ _) (hn _ _)) (hn _ _)
  exact UnitTransformationSanity.not_isLeftAdjoint_twoCocycles _ ⟨fst _ _, T.hom_ext _ _,
    T.hom_ext _ _, fun z => ⟨Edge.mk (SSet.yonedaEquiv _) (hn _ _) (hn _ _), rfl,
      hu.of_endpoints_eq (hn _ _) rfl _ (hn _ _)⟩⟩

end InfinityCat.TensoredMappingObjectSanity
