import Canon.Bridge.Proofs.InfinityCat.ClassifyingFibrant.OneIndex
import Canon.HigherFusion.Condensation.Envelope
import Canon.InfinityCat.FullyFaithful
import Canon.Lemmas.FurtherTheory.ClassifyingArrows.Ends
import Canon.Lemmas.HigherCat.HoPullbackFibrationFst
import Canon.Lemmas.InfinityCat.FullyFaithfulMapSpaces
import Canon.Lemmas.InfinityCat.KanEdges
import Canon.Lemmas.InfinityCat.UniversalArrowInitial
import Canon.Lemmas.SSet.ComponentSubcomplex

/-!
# Fully faithful functors of quasicategories and of Segal spaces

A functor of quasicategories is fully faithful exactly when the map of classifying diagrams is a
fully faithful map of Segal spaces. The mapping space of two objects is the fibre of the ends of
the arrows of the classifying diagram; the ends are a Kan fibration, so this fibre is weakly
equivalent to the homotopy fibre, the space of arrows of the Segal space.

## Main results

* `Checks.FullyFaithfulSegal.isWeakEquivalence_compare`: the mapping spaces of a quasicategory are
  the spaces of arrows of its classifying diagram.
* `Checks.FullyFaithfulSegal.isFullyFaithful_classifyingSegalSpace_map_iff`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open HigherCat HigherCat.NUpleSimplicialSpace InfinityCat SSet.modelCategoryQuillen

noncomputable section

namespace Checks.FullyFaithfulSegal

/-- A square is a pullback if it becomes one after composition with monomorphisms. -/
theorem isPullback_of_mono {𝒞 : Type*} [Category 𝒞] {M S T P E W : 𝒞} {g : M ⟶ S} {s : M ⟶ P}
    {e : S ⟶ T} {p : P ⟶ T} {ι : S ⟶ E} {v : T ⟶ W} {e' : E ⟶ W} [Mono ι] [Mono v]
    (h : e ≫ v = ι ≫ e') (sq : IsPullback (g ≫ ι) s e' (p ≫ v)) : IsPullback g s e p := by
  have w : g ≫ e = s ≫ p := by
    rw [← cancel_mono v, Category.assoc, h, ← Category.assoc, sq.w, Category.assoc]
  refine ⟨⟨w⟩, ⟨PullbackCone.IsLimit.mk _ (fun c => sq.lift (c.fst ≫ ι) c.snd ?_) (fun c => ?_)
    (fun c => sq.lift_snd _ _ _) fun c m h₁ h₂ => sq.hom_ext ?_ ?_⟩⟩
  · rw [Category.assoc, ← h, ← Category.assoc, c.condition, Category.assoc]
  · rw [← cancel_mono ι, Category.assoc, sq.lift_fst]
  · rw [sq.lift_fst, ← Category.assoc, h₁]
  · rw [sq.lift_snd, h₂]

variable {C D : SSet.{u}}

/-- The space of objects of the classifying diagram consists of maps out of the point; this is
their value at the point. -/
abbrev value (C : SSet.{u}) : (classifyingSegalSpace.obj C).zeroSlice _⦋0⦌ ⟶ C :=
  (core ((ihom (Δ[0] : SSet.{u})).obj C)).ι ≫
    SSet.evalAt C (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))

/-- The source and the target of the arrows of the classifying diagram. -/
abbrev ends (C : SSet.{u}) : (classifyingSegalSpace.obj C).zeroSlice _⦋1⦌ ⟶
    (classifyingSegalSpace.obj C).zeroSlice _⦋0⦌ ⊗ (classifyingSegalSpace.obj C).zeroSlice _⦋0⦌ :=
  lift ((classifyingSegalSpace.obj C).zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
    ((classifyingSegalSpace.obj C).zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)

/-- Maps out of the point are determined by their value at the point. -/
theorem mono_value : Mono (value C) := by
  rw [NatTrans.mono_iff_mono_app]
  intro d
  rw [CategoryTheory.mono_iff_injective]
  exact fun _ _ h => Subtype.ext (classifyingSegalSpace.evalAt_app_injective h)

/-- The object of the infinity-category that an object of its classifying diagram is. -/
def objectOf (x : (classifyingSegalSpace.obj C).Obj) : C _⦋0⦌ :=
  (value C).app _ ((classifyingSegalSpace.obj C).objZero x)

/-- A map of infinity-categories acts on the objects of the classifying diagram by its action on
objects. -/
theorem objectOf_objMap (F : C ⟶ D) (x : (classifyingSegalSpace.obj C).Obj) :
    objectOf (objMap (classifyingSegalSpace.map F) x) = F.app _ (objectOf x) :=
  congrArg ((value D).app (op ⦋0⦌)) (zeroSliceHom_objZero (classifyingSegalSpace.map F) x).symm

/-- Every object of the infinity-category is an object of the classifying diagram. -/
theorem objectOf_surjective : Function.Surjective (objectOf (C := C)) := fun a => by
  let x : (classifyingSegalSpace.obj C).Obj :=
    ⟨homVertexEquiv _ C (SSet.yonedaEquiv.symm a), vertex_mem_core _ _⟩
  refine ⟨x, (classifyingSegalSpace.evalAt_objZero (𝟙 (classifyingSegalSpace.obj C)) x).trans ?_⟩
  exact (congrArg SSet.yonedaEquiv (Equiv.symm_apply_apply _ _)).trans
    (Equiv.apply_symm_apply _ _)

variable [SSet.Quasicategory C]

/-- The source and the target of the arrows of the classifying diagram form a Kan fibration. -/
theorem fibration_ends : HomotopicalAlgebra.Fibration (ends C) := by
  have e : ∀ i j : Fin 2, SimplexCategory.const ⦋0⦌ ⦋1⦌ j = SimplexCategory.δ i →
      (classifyingSegalSpace.obj C).zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op =
        SimplicialObject.δ (classifyingDiagram C) i := fun i j h => by rw [h]; rfl
  have h := Canon.SimplicialSpace.fibration_ends (isInjectivelyFibrant_classifyingDiagram (S := C))
  rwa [ends, e 1 0 (by ext l; fin_cases l; rfl), e 0 1 (by ext l; fin_cases l; rfl)]

/-- The mapping space of two objects in the space of arrows of the classifying diagram: it is a
Kan complex, so its edges are invertible. -/
def arrows (a b : C _⦋0⦌) : C.mapSpace a b ⟶ (classifyingSegalSpace.obj C).zeroSlice _⦋1⦌ :=
  have := underObjects.kanComplex_mapSpace a b
  SSet.Subcomplex.lift (X := C.mapSpace a b) (pullback.fst _ _) (range_le_core_of_kanComplex _)

/-- The mapping space of two objects is the fibre of the ends of the arrows. -/
theorem isPullback_arrows {a b : C _⦋0⦌}
    {x y : ((classifyingSegalSpace.obj C).zeroSlice _⦋0⦌) _⦋0⦌}
    (hx : (value C).app _ x = a) (hy : (value C).app _ y = b) :
    IsPullback (arrows a b) (pullback.snd _ _) (ends C) (lift (SSet.const x) (SSet.const y)) := by
  let ι : (classifyingSegalSpace.obj C).zeroSlice _⦋1⦌ ⟶ (ihom (Δ[1] : SSet.{u})).obj C :=
    (core ((ihom (Δ[1] : SSet.{u})).obj C)).ι
  have hι : Mono ι := inferInstanceAs (Mono (core ((ihom (Δ[1] : SSet.{u})).obj C)).ι)
  have hv : ∀ j : Fin 2, (classifyingSegalSpace.obj C).zeroSlice.map
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op ≫ value C = ι ≫ arrowEnd C j :=
    classifyingSegalSpace.endsEval_eq
  have := mono_value (C := C)
  have : Mono (value C ⊗ₘ value C) := ⟨fun g h e => CartesianMonoidalCategory.hom_ext _ _
    ((cancel_mono (value C)).1 (by simpa using congrArg (· ≫ fst _ _) e))
    ((cancel_mono (value C)).1 (by simpa using congrArg (· ≫ snd _ _) e))⟩
  refine isPullback_of_mono (ι := ι) (v := value C ⊗ₘ value C)
    (e' := lift (arrowEnd C 0) (arrowEnd C 1)) ?_ ?_
  · rw [lift_map, hv, hv, comp_lift]
  · rw [lift_map, SSet.const_comp, SSet.const_comp, hx, hy]
    exact IsPullback.of_hasPullback _ _

/-- The map from the mapping space of two objects to the space of arrows of the Segal space
between them, by constant paths. -/
def compare {a b : C _⦋0⦌} {x y : (classifyingSegalSpace.obj C).Obj}
    (hx : objectOf x = a) (hy : objectOf y = b) :
    C.mapSpace a b ⟶ ((classifyingSegalSpace.obj C).homSpace x y).obj (op (zeroIndex 0)) :=
  hoPullback.lift (isPullback_arrows hx hy).w

/-- **The mapping spaces of a quasicategory are the spaces of arrows of its classifying
diagram.** -/
theorem isWeakEquivalence_compare {a b : C _⦋0⦌} {x y : (classifyingSegalSpace.obj C).Obj}
    (hx : objectOf x = a) (hy : objectOf y = b) : HigherCat.IsWeakEquivalence (compare hx hy) :=
  have := fibration_ends (C := C)
  isWeakEquivalence_hoPullback_lift_of_fibration_fst (isPullback_arrows hx hy)

variable [SSet.Quasicategory D]

/-- The comparison of the two spaces of arrows is natural. -/
theorem compare_map (F : C ⟶ D) {a b : C _⦋0⦌} {x y : (classifyingSegalSpace.obj C).Obj}
    (hx : objectOf x = a) (hy : objectOf y = b) :
    compare hx hy ≫ (homSpaceMap (classifyingSegalSpace.map F) x y).app (op (zeroIndex 0)) =
      mapSpaceMap F a b ≫ compare ((objectOf_objMap F x).trans (congrArg (F.app _) hx))
        ((objectOf_objMap F y).trans (congrArg (F.app _) hy)) := by
  dsimp only [compare, homSpaceMap, hoPullbackFunctor.map]
  erw [hoPullback.lift_map, hoPullback.comp_lift]
  refine hoPullback.lift_congr _ ?_ (pullback.lift_snd _ _ _).symm
  refine (cancel_mono (core ((ihom (Δ[1] : SSet.{u})).obj D)).ι).1 ?_
  exact (pullback.lift_fst _ _ _).symm

/-- **The two notions of a fully faithful functor agree**: a functor of quasicategories is fully
faithful exactly when the map of classifying diagrams is a fully faithful map of Segal spaces. -/
theorem isFullyFaithful_classifyingSegalSpace_map_iff (F : C ⟶ D) :
    @HigherFusion.IsFullyFaithful 0 _ _ (classifyingSegalSpace.map F) ↔
      InfinityCat.IsFullyFaithful F := by
  refine Iff.trans ?_ InfinityCat.isFullyFaithful_iff.symm
  have key : ∀ {a b : C _⦋0⦌} {x y : (classifyingSegalSpace.obj C).Obj} (_ : objectOf x = a)
      (_ : objectOf y = b), IsDwyerKanEquivalence (homSpaceMap (classifyingSegalSpace.map F) x y) ↔
        InfinityCat.IsHomotopyEquivalence (mapSpaceMap F a b) := fun {a b x y} hx hy => by
    have hc := isWeakEquivalence_compare hx hy
    have hd := isWeakEquivalence_compare ((objectOf_objMap F x).trans (congrArg (F.app _) hx))
      ((objectOf_objMap F y).trans (congrArg (F.app _) hy))
    have := underObjects.kanComplex_mapSpace a b
    have := underObjects.kanComplex_mapSpace (F.app _ a) (F.app _ b)
    have e := compare_map F hx hy
    refine ⟨fun h => isHomotopyEquivalence_of_isWeakEquivalence ?_, fun h => ?_⟩
    · exact hd.of_comp_right (e ▸ hc.comp h)
    · exact hc.of_comp_left (e ▸ h.isWeakEquivalence.comp hd)
  refine ⟨fun h a b => ?_, fun h x y => (key rfl rfl).2 (h _ _)⟩
  obtain ⟨x, hx⟩ := objectOf_surjective a
  obtain ⟨y, hy⟩ := objectOf_surjective b
  exact (key hx hy).1 (h x y)

end Checks.FullyFaithfulSegal

end
