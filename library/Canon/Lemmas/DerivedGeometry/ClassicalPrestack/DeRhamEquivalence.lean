import Canon.DerivedGeometry.ClassicalDeRham
import Canon.Lemmas.DerivedGeometry.PullbackEquivalence
import Canon.Lemmas.DerivedGeometry.ReducedPoints.Algebra
import Canon.Lemmas.HigherCat.IsoNerve
import Canon.Lemmas.InfinityCat.Filtered.ColimitComparison
import Mathlib.CategoryTheory.FiberedCategory.Fiber

/-!
# De Rham prestacks of equivalent prestacks in groupoids

The points of a prestack in groupoids over one algebra form the fibre of its category of points,
and the fibre of the nerve is the nerve of the fibre. So a morphism that is an equivalence of
groupoids over every reduced algebra gives a weak equivalence on the points of the de Rham
prestacks over every animated algebra, and an equivalence of D-modules. This lets D-modules on
a Picard stack be computed on a product of the Picard scheme and a classifying stack.

## Main results

* `DerivedGeometry.ClassicalPrestack.isWeakEquivalence_fibre_pointsMap`: one algebra.
* `DerivedGeometry.ClassicalPrestack.isEquivalence_pullback_deRhamMap`: quasi-coherent sheaves on
  the de Rham prestacks.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits SSet

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] {X Y : ClassicalPrestack k}

/-- The points over one algebra are the nerve of the fibre. -/
theorem isPullback_fibre (X : ClassicalPrestack k) (R : CommAlgCat.{u} k) :
    IsPullback (nerveMap (Functor.Fiber.fiberInclusion (p := X.p) (S := R)))
      (stdSimplex.isTerminalObj₀.from _) X.pointsProjection
      (SSet.const (nerveEquiv.symm R) : Δ[0] ⟶ nerve (CommAlgCat.{u} k)) := by
  have w : nerveMap (Functor.Fiber.fiberInclusion (p := X.p) (S := R)) ≫ X.pointsProjection =
      stdSimplex.isTerminalObj₀.from _ ≫ SSet.const (nerveEquiv.symm R) := by
    refine ((congrArg nerveMap Functor.Fiber.fiberInclusion_comp_eq_const).trans ?_).trans
      (SSet.comp_const _ _).symm
    rfl
  refine IsPullback.mk' w (fun T φ φ' h _ => ?_) fun T a b h => ?_
  · refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun t => ?_
    have h' := ConcreteCategory.congr_hom (NatTrans.congr_app h n) t
    let F₁ : ComposableArrows (X.p.Fiber R) n.unop.len := φ.app n t
    let F₂ : ComposableArrows (X.p.Fiber R) n.unop.len := φ'.app n t
    have h₁ : F₁ ⋙ Functor.Fiber.fiberInclusion = F₂ ⋙ Functor.Fiber.fiberInclusion := h'
    show F₁ = F₂
    refine CategoryTheory.Functor.ext
      (fun i => Functor.Fiber.fiberInclusion_obj_inj (CategoryTheory.Functor.congr_obj h₁ i))
      fun i j f => Functor.Fiber.fiberInclusion.map_injective ?_
    simpa [eqToHom_map] using CategoryTheory.Functor.congr_hom h₁ f
  · have hF : ∀ (n : SimplexCategoryᵒᵖ) (t : T.obj n),
        (a.app n t : ComposableArrows X.obj n.unop.len) ⋙ X.p = (Functor.const _).obj R :=
      fun n t => ConcreteCategory.congr_hom (NatTrans.congr_app h n) t
    refine ⟨{ app := fun n => ↾fun t => Functor.Fiber.inducedFunctor (hF n t)
              naturality := fun n m g => ?_ }, ?_, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
    · refine ConcreteCategory.hom_ext _ _ fun t => ?_
      let G₁ : ComposableArrows (X.p.Fiber R) m.unop.len :=
        Functor.Fiber.inducedFunctor (hF m (T.map g t))
      let G₂ : ComposableArrows (X.p.Fiber R) m.unop.len :=
        (nerve (X.p.Fiber R)).map g (Functor.Fiber.inducedFunctor (hF n t))
      have h₁ : G₁ ⋙ Functor.Fiber.fiberInclusion = G₂ ⋙ Functor.Fiber.fiberInclusion :=
        NatTrans.naturality_apply a g t
      show G₁ = G₂
      refine CategoryTheory.Functor.ext
        (fun i => Functor.Fiber.fiberInclusion_obj_inj (CategoryTheory.Functor.congr_obj h₁ i))
        fun i j f => Functor.Fiber.fiberInclusion.map_injective ?_
      simpa [eqToHom_map] using CategoryTheory.Functor.congr_hom h₁ f
    · rfl

variable (F : X.toBasedCategory ⥤ᵇ Y.toBasedCategory)

/-- A morphism restricted to the points over `R` lies over `R`. -/
theorem fiberInclusion_comp_eq (R : CommAlgCat.{u} k) :
    (Functor.Fiber.fiberInclusion (p := X.p) (S := R) ⋙ F.toFunctor) ⋙ Y.p =
      (Functor.const _).obj R := by
  rw [Functor.assoc, F.w, Functor.Fiber.fiberInclusion_comp_eq_const]

/-- A morphism that is an equivalence of the groupoids of points over an algebra is a weak
equivalence on the points over it. -/
theorem isWeakEquivalence_fibre_pointsMap (R : CommAlgCat.{u} k)
    [(Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq F R)).IsEquivalence]
    {c : Δ[0] ⟶ nerve (CommAlgCat.{u} k)} (hc : c = SSet.const (nerveEquiv.symm R)) :
    HigherCat.IsWeakEquivalence (SSet.pullbackFibreMap (pointsMap F) (pointsMap_pointsProjection F)
      c) := by
  subst hc
  have hX := isPullback_fibre X R
  have hY := isPullback_fibre Y R
  have e : SSet.pullbackFibreMap (pointsMap F) (pointsMap_pointsProjection F)
      (SSet.const (nerveEquiv.symm R)) = hX.isoPullback.inv ≫
        nerveMap (Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq F R)) ≫
          hY.isoPullback.hom := by
    refine (Iso.eq_inv_comp _).2 ?_
    apply pullback.hom_ext
    · refine (Category.assoc _ _ _).trans (((congrArg (hX.isoPullback.hom ≫ ·)
        (SSet.pullbackFibreMap_fst _ _ _)).trans ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ pointsMap F) hX.isoPullback_hom_fst))).trans ?_)
      refine Eq.trans ?_ ((Category.assoc _ _ _).trans
        (congrArg (nerveMap _ ≫ ·) hY.isoPullback_hom_fst)).symm
      rfl
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [e]
  exact (@HigherCat.isWeakEquivalence_of_isIso _ _ _ (Iso.isIso_inv hX.isoPullback)).comp
    ((HigherCat.isWeakEquivalence_nerveMap_of_isEquivalence _).comp
      (@HigherCat.isWeakEquivalence_of_isIso _ _ _ (Iso.isIso_hom hY.isoPullback)))

/-- A morphism that is an equivalence over every reduced algebra induces weak equivalences on the
points of de Rham prestacks. -/
theorem isWeakEquivalence_fibre_deRhamMap
    (hF : ∀ R : CommAlgCat.{u} k, IsReduced R →
      (Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq F R)).IsEquivalence)
    (A : (animatedAlgebras k) _⦋0⦌) :
    HigherCat.IsWeakEquivalence (SSet.pullbackFibreMap (Prestack.Hom.points (deRhamMap F))
      (Prestack.Hom.points_proj (deRhamMap F)) (SSet.const (X := Δ[0]) A)) := by
  let c : (Δ[0] : SSet.{u + 1}) ⟶ animatedAlgebras k := SSet.const A
  let R : CommAlgCat.{u} k :=
    (CommAlgCat.nilradicalReduction k).obj (nerveEquiv ((animatedAlgebras.piZero k).app _ A))
  have hc : c ≫ animatedAlgebras.reducedPiZero k = SSet.const (nerveEquiv.symm R) := by
    rw [SSet.const_comp]
    exact congrArg SSet.const (ComposableArrows.ext₀ rfl)
  have sq := (IsPullback.of_hasPullback (deRham X).proj c).paste_horiz
    (isPullback_fibreProduct X.pointsProjection (animatedAlgebras.reducedPiZero k))
  have sq' := (IsPullback.of_hasPullback (deRham Y).proj c).paste_horiz
    (isPullback_fibreProduct Y.pointsProjection (animatedAlgebras.reducedPiZero k))
  have e : SSet.pullbackFibreMap (Prestack.Hom.points (deRhamMap F))
      (Prestack.Hom.points_proj (deRhamMap F)) c = sq.isoPullback.hom ≫
        SSet.pullbackFibreMap (pointsMap F) (pointsMap_pointsProjection F)
          (c ≫ animatedAlgebras.reducedPiZero k) ≫ sq'.isoPullback.inv := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, SSet.pullbackFibreMap_fst, sq'.isoPullback_hom_fst,
        sq.isoPullback_hom_fst_assoc]
      have hd : Prestack.Hom.points (deRhamMap F) ≫
          (fibreProduct Y.pointsProjection (animatedAlgebras.reducedPiZero k)).ι ≫ fst _ _ =
          ((fibreProduct X.pointsProjection (animatedAlgebras.reducedPiZero k)).ι ≫ fst _ _) ≫
            pointsMap F := by
        change Subfunctor.lift _ (range_deRhamMap_le F) ≫ Subfunctor.ι _ ≫ fst _ _ = _
        rw [Subfunctor.lift_ι_assoc, Category.assoc, Category.assoc, whiskerRight_fst]
      exact (SSet.pullbackFibreMap_fst_assoc _ _ c _).trans
        ((congrArg (pullback.fst _ c ≫ ·) hd).trans (Category.assoc _ _ _).symm)
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [e]
  refine (HigherCat.isWeakEquivalence_of_isIso _).comp
    (HigherCat.IsWeakEquivalence.comp ?_ (HigherCat.isWeakEquivalence_of_isIso _))
  have := hF R ReducedPoints.isReduced_quotient_nilradical
  exact isWeakEquivalence_fibre_pointsMap F R hc

/-- **Quasi-coherent sheaves on equivalent de Rham prestacks**: a morphism that is an equivalence
over every reduced algebra induces an equivalence of D-modules. -/
theorem isEquivalence_pullback_deRhamMap [Algebra ℚ k] [InnerFibration (moduleFamilyProj k)]
    [SSet.Quasicategory (moduleFamily k)]
    (hF : ∀ R : CommAlgCat.{u} k, IsReduced R →
      (Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq F R)).IsEquivalence) :
    InfinityCat.IsEquivalence
      (InfinityCat.underlyingMap (Prestack.pullback (deRhamMap F))
        (Prestack.pullback_proj (deRhamMap F)) :
        (Prestack.QCoh (deRham Y) : SSet.{u + 1}) ⟶ Prestack.QCoh (deRham X)) :=
  Prestack.isEquivalence_underlying_pullback_of_fibrewise (deRhamMap F)
    (isWeakEquivalence_fibre_deRhamMap F hF)

end DerivedGeometry.ClassicalPrestack
