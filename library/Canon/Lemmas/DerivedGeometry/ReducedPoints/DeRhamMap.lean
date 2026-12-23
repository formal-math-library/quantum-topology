/-
Maps of prestacks that give equivalences of de Rham prestacks.
-/
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.DeRhamEquivalence
import Canon.Lemmas.DerivedGeometry.FunctorPrestack
import Canon.Lemmas.DerivedGeometry.UnderlyingScheme.Unique

/-!
# Equivalences of de Rham prestacks

The points of `X_dR` over an animated algebra `A` are those of `X` over the reduced algebra
`(π₀ A)_red`.  So a map of prestacks that is an equivalence on the points over reduced algebras
gives an equivalence of de Rham prestacks, whatever it does elsewhere.

## Main results

* `DerivedGeometry.Prestack.isPointwiseEquivalence_deRhamMap`: the criterion.
* `DerivedGeometry.Prestack.isWeakEquivalence_fibre_of_rlp`: trivial fibrations of points over
  ordinary algebras.
* `DerivedGeometry.Prestack.isPointwiseEquivalence_deRhamMap_functorPrestackMap`: functors of points
  that agree on reduced algebras.
-/

universe u

open CategoryTheory CategoryTheory.Limits Opposite Simplicial SSet InfinityCat
  CartesianMonoidalCategory

noncomputable section

namespace DerivedGeometry

namespace ClassicalPrestack

variable {k : Type u} [CommRing k] {F G : CommAlgCat.{u} k ⥤ Type u} (α : F ⟶ G)

/-- A natural transformation that is bijective at `R` is an equivalence of points over `R`. -/
theorem isEquivalence_inducedFunctor_ofFunctorMap {R : CommAlgCat.{u} k}
    (h : Function.Bijective (α.app R)) :
    (Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq (ofFunctorMap α) R)).IsEquivalence where
  faithful := ⟨fun {x y} φ ψ e => Subtype.ext (CategoryOfElements.ext _ _ _
    (congrArg (fun m => m.1.val) e))⟩
  full := ⟨fun {x y} ψ => by
    obtain ⟨⟨Y, y⟩, rfl⟩ := y
    let φ : x.1 ⟶ ⟨Y, y⟩ := CategoryOfElements.homMk _ _ ψ.1.val (h.1
      ((NatTrans.naturality_apply α ψ.1.val x.1.2).trans ψ.1.property))
    have hφ : (ofFunctorMap α).map φ = ψ.1 := CategoryOfElements.ext _ _ _ rfl
    exact ⟨⟨φ, ((ofFunctorMap α).isHomLift_iff _ φ).1 (hφ ▸ ψ.2)⟩, Subtype.ext hφ⟩⟩
  essSurj := ⟨fun ⟨⟨Y, y⟩, hy⟩ => by
    obtain rfl : Y = R := hy
    obtain ⟨x, rfl⟩ := h.2 y
    exact ⟨⟨⟨Y, x⟩, rfl⟩, ⟨Iso.refl _⟩⟩⟩

end ClassicalPrestack

namespace Prestack

variable {k : Type u} [CommRing k]

section

variable {X Y : Prestack k} (f : X ⟶ Y)

/-- **De Rham prestacks see only the points over reduced algebras**: a map of prestacks that is a
weak equivalence on the points over every reduced algebra is one on the points of the de Rham
prestacks over every animated algebra. -/
theorem isPointwiseEquivalence_deRhamMap
    (h : ∀ R : CommAlgCat.{u} k, IsReduced R → HigherCat.IsWeakEquivalence
      (SSet.pullbackFibreMap (Hom.points f) (Hom.points_proj f) (SSet.const (X := Δ[0])
        ((animatedAlgebras.ofAlgebraFunctor k).app _ (ComposableArrows.mk₀ R))))) :
    IsPointwiseEquivalence (deRhamMap f) := fun A => by
  let c : (Δ[0] : SSet.{u + 1}) ⟶ animatedAlgebras k := SSet.const A
  let R : CommAlgCat.{u} k :=
    (CommAlgCat.nilradicalReduction k).obj (nerveEquiv ((animatedAlgebras.piZero k).app _ A))
  have hc : c ≫ animatedAlgebras.reducedPoints k = SSet.const
      ((animatedAlgebras.ofAlgebraFunctor k).app _ (ComposableArrows.mk₀ R)) :=
    (SSet.const_comp _ _).trans (congrArg (fun z => SSet.const
      ((animatedAlgebras.ofAlgebraFunctor k).app _ z)) (ComposableArrows.ext₀ rfl))
  have sq := (IsPullback.of_hasPullback (deRham X).proj c).paste_horiz
    (isPullback_fibreProduct X.proj (animatedAlgebras.reducedPoints k))
  have sq' := (IsPullback.of_hasPullback (deRham Y).proj c).paste_horiz
    (isPullback_fibreProduct Y.proj (animatedAlgebras.reducedPoints k))
  have e : SSet.pullbackFibreMap (Hom.points (deRhamMap f)) (Hom.points_proj (deRhamMap f)) c =
      sq.isoPullback.hom ≫ SSet.pullbackFibreMap (Hom.points f) (Hom.points_proj f)
        (c ≫ animatedAlgebras.reducedPoints k) ≫ sq'.isoPullback.inv := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, SSet.pullbackFibreMap_fst, sq'.isoPullback_hom_fst,
        sq.isoPullback_hom_fst_assoc]
      have hd : Hom.points (deRhamMap f) ≫
          (DerivedGeometry.fibreProduct Y.proj (animatedAlgebras.reducedPoints k)).ι ≫ fst _ _ =
          ((DerivedGeometry.fibreProduct X.proj (animatedAlgebras.reducedPoints k)).ι ≫ fst _ _) ≫
            Hom.points f := rfl
      exact (SSet.pullbackFibreMap_fst_assoc _ _ c _).trans
        ((congrArg (pullback.fst _ c ≫ ·) hd).trans (Category.assoc _ _ _).symm)
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have key : ∀ d, d = c ≫ animatedAlgebras.reducedPoints k → HigherCat.IsWeakEquivalence
      (SSet.pullbackFibreMap (Hom.points f) (Hom.points_proj f) d) → HigherCat.IsWeakEquivalence
        (SSet.pullbackFibreMap (Hom.points f) (Hom.points_proj f)
          (c ≫ animatedAlgebras.reducedPoints k)) := by
    rintro d rfl hd
    exact hd
  change HigherCat.IsWeakEquivalence (SSet.pullbackFibreMap _ _ c)
  rw [e]
  exact (HigherCat.isWeakEquivalence_of_isIso _).comp
    ((key _ hc.symm (h R ReducedPoints.isReduced_quotient_nilradical)).comp
      (HigherCat.isWeakEquivalence_of_isIso _))

/-- The points over ordinary algebras are those of the target with a lift. -/
theorem isPullback_classicalPointsMap :
    IsPullback (classicalPointsInclusion X.obj).left (classicalPointsMap f.hom) (Hom.points f)
      (classicalPointsInclusion Y.obj).left := by
  refine IsPullback.of_bot (v₂₁ := classicalPointsAlgebra Y.obj) (v₂₂ := Y.proj)
    (h₃₁ := animatedAlgebras.ofAlgebraFunctor k) ?_ rfl (isPullback_fibreProduct Y.proj _)
  rw [classicalPointsMap_algebra, Hom.points_proj]
  exact isPullback_fibreProduct X.proj _

/-- A map that is a trivial fibration on points over ordinary algebras is a weak equivalence on the
points over each of them. -/
theorem isWeakEquivalence_fibre_of_rlp
    (h : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp (classicalPointsMap f.hom))
    (R : CommAlgCat.{u} k) : HigherCat.IsWeakEquivalence
      (SSet.pullbackFibreMap (Hom.points f) (Hom.points_proj f) (SSet.const (X := Δ[0])
        ((animatedAlgebras.ofAlgebraFunctor k).app _ (ComposableArrows.mk₀ R)))) := by
  let s : (Δ[0] : SSet.{u + 1}) ⟶ nerve (CommAlgCat.{u} k) := SSet.const (ComposableArrows.mk₀ R)
  have key : ∀ c, c = s ≫ animatedAlgebras.ofAlgebraFunctor k → HigherCat.IsWeakEquivalence
      (SSet.pullbackFibreMap (Hom.points f) (Hom.points_proj f) c) := by
    rintro _ rfl
    let c := s ≫ animatedAlgebras.ofAlgebraFunctor k
    let b (Z : Prestack k) : Limits.pullback Z.proj c ⟶ (classicalPoints Z.obj).left :=
      (isPullback_fibreProduct Z.proj _).lift (pullback.fst _ _) (pullback.snd _ _ ≫ s)
        (pullback.condition.trans (Category.assoc _ _ _).symm)
    have hb (Z : Prestack k) : b Z ≫ (classicalPointsInclusion Z.obj).left = pullback.fst _ _ :=
      IsPullback.lift_fst _ _ _ _
    have hb' (Z : Prestack k) : b Z ≫ classicalPointsAlgebra Z.obj = pullback.snd _ _ ≫ s :=
      IsPullback.lift_snd _ _ _ _
    refine HigherCat.isWeakEquivalence_of_rlp_monomorphisms
      (MorphismProperty.of_isPullback (f' := b X) (f := b Y) ?_ h)
    refine IsPullback.of_right (h₁₂ := (classicalPointsInclusion X.obj).left)
      (h₂₂ := (classicalPointsInclusion Y.obj).left) ?_ ?_ (isPullback_classicalPointsMap f)
    · rw [hb, hb]
      refine IsPullback.of_bot ?_ (SSet.pullbackFibreMap_fst _ _ _).symm
        (IsPullback.of_hasPullback Y.proj c)
      rw [SSet.pullbackFibreMap_snd, Hom.points_proj]
      exact IsPullback.of_hasPullback X.proj c
    · refine (isPullback_fibreProduct Y.proj (animatedAlgebras.ofAlgebraFunctor k)).hom_ext ?_ ?_
      · refine Eq.trans ?_ ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hb Y)).trans
          (SSet.pullbackFibreMap_fst _ _ _))).symm
        exact congrArg (· ≫ Hom.points f) (hb X)
      · refine Eq.trans ?_ ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hb' Y)).trans
          (SSet.pullbackFibreMap_snd_assoc _ _ _ _))).symm
        exact (Category.assoc _ _ _).trans
          ((congrArg (b X ≫ ·) (classicalPointsMap_algebra f.hom)).trans (hb' X))
  exact key _ (SSet.const_comp _ _).symm

end

/-- A natural transformation that is bijective at reduced algebras gives an equivalence of de Rham
prestacks. -/
theorem isPointwiseEquivalence_deRhamMap_functorPrestackMap {F G : CommAlgCat.{u} k ⥤ Type u}
    (α : F ⟶ G) (h : ∀ R : CommAlgCat.{u} k, IsReduced R → Function.Bijective (α.app R)) :
    IsPointwiseEquivalence (deRhamMap (functorPrestackMap α)) := by
  have hα : IsPointwiseEquivalence ((functorDeRham k).map α) :=
    ClassicalPrestack.isWeakEquivalence_fibre_deRhamMap _ fun R hR =>
      ClassicalPrestack.isEquivalence_inducedFunctor_ofFunctorMap α (h R hR)
  refine (isPointwiseEquivalence_functorDeRhamToDeRham F).of_comp_left ?_
  rw [← functorDeRhamToDeRham_naturality]
  exact hα.comp (isPointwiseEquivalence_functorDeRhamToDeRham G)

end Prestack

end DerivedGeometry

end
