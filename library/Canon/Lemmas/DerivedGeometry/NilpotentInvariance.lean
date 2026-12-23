import Canon.Lemmas.DerivedGeometry.FunctorPrestack
import Canon.Lemmas.DerivedGeometry.SpecDiscretePoints
import Canon.Lemmas.InfinityCat.MapEdges
import Canon.Lemmas.InfinityCat.TrivialFibrationSpan

/-!
# De Rham prestacks do not see nilpotents

The de Rham prestack of a functor of points depends on its points over reduced algebras alone: a
natural transformation that is bijective there gives an isomorphism, and two that agree there give
the same map.  So if an algebra has one map to every reduced algebra, then the de Rham prestack of
its affine prestack has contractible spaces of points.

## Main results

* `DerivedGeometry.isIso_deRhamMap_functorPrestackMap`,
  `DerivedGeometry.deRhamMap_functorPrestackMap_eq`: natural transformations and reduced algebras.
* `DerivedGeometry.trivialFibrations_deRham_spec`: the contractible case.
* `DerivedGeometry.exists_comp_eq_of_trivialFibrations_spec`: an affine prestack with contractible
  spaces of points has at most one point over an algebra, up to automorphisms of the algebra.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet Limits
open ReducedPoints

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {F G : CommAlgCat.{u} k ⥤ Type u}

/-- A map of prestacks that is an isomorphism on points is one. -/
theorem Prestack.isIso_of_isIso_points {X Y : Prestack k} (f : X ⟶ Y)
    [IsIso (Prestack.Hom.points f)] : IsIso f :=
  have : IsIso ((ObjectProperty.ι _ ⋙ Over.forget _).map f) :=
    inferInstanceAs (IsIso (Prestack.Hom.points f))
  isIso_of_reflects_iso f (ObjectProperty.ι _ ⋙ Over.forget (animatedAlgebras k))

/-- If a natural transformation is bijective on reduced algebras, then its map of de Rham prestacks
is an isomorphism. -/
theorem isIso_functorDeRham_map (α : F ⟶ G)
    (h : ∀ R : CommAlgCat.{u} k, IsReduced R → Function.Bijective (α.app R)) :
    IsIso ((functorDeRham k).map α) := by
  let β := Functor.whiskerLeft (reducedAlgebras k).ι α
  have (R : RedAlg k) : IsIso (β.app R) := (isIso_iff_bijective _).2 (h R.obj R.property)
  have : IsIso β := NatIso.isIso_of_isIso_app β
  let e : (nerve ((reducedAlgebras k).ι ⋙ F).Elements : SSet.{u + 1}) ≅
      nerve ((reducedAlgebras k).ι ⋙ G).Elements :=
    { hom := nerveMap (CategoryOfElements.map β)
      inv := nerveMap (CategoryOfElements.map (inv β))
      hom_inv_id := (show _ = nerveMap (CategoryOfElements.map (β ≫ inv β)) from rfl).trans
        ((IsIso.hom_inv_id β).symm ▸ rfl)
      inv_hom_id := (show _ = nerveMap (CategoryOfElements.map (inv β ≫ β)) from rfl).trans
        ((IsIso.inv_hom_id β).symm ▸ rfl) }
  have sq := isPullback_functorDeRhamToReduced F
  have sq' := isPullback_functorDeRhamToReduced G
  have sq'' : IsPullback (functorDeRhamToReduced F ≫ e.hom) ((functorDeRham k).obj F).proj
      (nerveMap (CategoryOfElements.π ((reducedAlgebras k).ι ⋙ G))) (toReduced k) :=
    IsPullback.of_iso sq (Iso.refl _) e (Iso.refl _) (Iso.refl _) (by simp) (by simp)
      ((Category.comp_id _).trans rfl) (by simp)
  have e' : Prestack.Hom.points ((functorDeRham k).map α) = (sq''.isoIsPullback _ _ sq').hom :=
    sq'.hom_ext ((points_functorDeRham α).trans (IsPullback.isoIsPullback_hom_fst _ _ _ _).symm)
      ((Over.w ((functorDeRham k).map α).hom).trans (IsPullback.isoIsPullback_hom_snd _ _ _ _).symm)
  have : IsIso (Prestack.Hom.points ((functorDeRham k).map α)) := e' ▸ Iso.isIso_hom _
  exact Prestack.isIso_of_isIso_points _

/-- Natural transformations that agree on reduced algebras have the same map of de Rham
prestacks. -/
theorem functorDeRham_map_eq {α β : F ⟶ G}
    (h : ∀ R : CommAlgCat.{u} k, IsReduced R → α.app R = β.app R) :
    (functorDeRham k).map α = (functorDeRham k).map β := by
  have e : Functor.whiskerLeft (reducedAlgebras k).ι α =
      Functor.whiskerLeft (reducedAlgebras k).ι β :=
    NatTrans.ext (funext fun R => h R.obj R.property)
  refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext
    ((isPullback_functorDeRhamToReduced G).hom_ext ?_ ?_))
  · exact (points_functorDeRham α).trans ((congrArg (fun γ => functorDeRhamToReduced F ≫
      nerveMap (CategoryOfElements.map γ)) e).trans (points_functorDeRham β).symm)
  · exact (Over.w ((functorDeRham k).map α).hom).trans (Over.w ((functorDeRham k).map β).hom).symm

/-- If a natural transformation is bijective on reduced algebras, then the de Rham prestacks of the
two prestacks are isomorphic along its map. -/
theorem isIso_deRhamMap_functorPrestackMap (α : F ⟶ G)
    (h : ∀ R : CommAlgCat.{u} k, IsReduced R → Function.Bijective (α.app R)) :
    IsIso (Prestack.deRhamMap (functorPrestackMap α)) := by
  have (H : CommAlgCat.{u} k ⥤ Type u) : IsIso (functorDeRhamToDeRham H) :=
    have := isIso_points_functorDeRhamToDeRham H
    Prestack.isIso_of_isIso_points _
  have := isIso_functorDeRham_map α h
  have e := functorDeRhamToDeRham_naturality α
  exact IsIso.of_isIso_fac_left e.symm

/-- Natural transformations that agree on reduced algebras have the same map of de Rham
prestacks, when they are taken as maps of prestacks. -/
theorem deRhamMap_functorPrestackMap_eq {α β : F ⟶ G}
    (h : ∀ R : CommAlgCat.{u} k, IsReduced R → α.app R = β.app R) :
    Prestack.deRhamMap (functorPrestackMap α) = Prestack.deRhamMap (functorPrestackMap β) := by
  have : IsIso (functorDeRhamToDeRham F) :=
    have := isIso_points_functorDeRhamToDeRham F
    Prestack.isIso_of_isIso_points _
  rw [← cancel_epi (functorDeRhamToDeRham F), ← functorDeRhamToDeRham_naturality,
    ← functorDeRhamToDeRham_naturality, functorDeRham_map_eq h]

/-- If a functor has one point over every reduced algebra, then its de Rham prestack has one point
over every animated algebra. -/
theorem isIso_functorDeRham_proj
    (h : ∀ R : CommAlgCat.{u} k, IsReduced R → Nonempty (Unique (F.obj R))) :
    IsIso ((functorDeRham k).obj F).proj := by
  let H := (reducedAlgebras k).ι ⋙ F
  have hu (R : RedAlg k) : Unique (H.obj R) := (h R.obj R.property).some
  let σ : RedAlg k ⥤ H.Elements :=
    { obj R := H.elementsMk R default
      map {R S} f := CategoryOfElements.homMk _ _ f ((hu S).eq_default _)
      map_id _ := CategoryOfElements.ext _ _ _ rfl
      map_comp _ _ := CategoryOfElements.ext _ _ _ rfl }
  have e₁ : CategoryOfElements.π H ⋙ σ = 𝟭 _ := by
    have h₀ (x : H.Elements) : (CategoryOfElements.π H ⋙ σ).obj x = x :=
      Sigma.ext rfl (heq_of_eq ((hu x.1).eq_default x.2).symm)
    refine CategoryTheory.Functor.ext h₀ fun x y f => ?_
    obtain ⟨R, x⟩ := x
    obtain ⟨S, y⟩ := y
    obtain rfl : x = (hu R).default := (hu R).eq_default x
    obtain rfl : y = (hu S).default := (hu S).eq_default y
    exact CategoryOfElements.ext _ _ _ (by simp; rfl)
  have : IsIso (nerveMap (CategoryOfElements.π H) : (nerve H.Elements : SSet.{u + 1}) ⟶ _) :=
    ⟨nerveMap σ, congrArg nerveMap e₁, rfl⟩
  exact (isPullback_functorDeRhamToReduced F).isIso_snd_of_isIso

/-- The points of a de Rham prestack are pulled back from the points over ordinary algebras. -/
theorem exists_isPullback_deRham (Y : Prestack k) :
    ∃ t : (Prestack.deRham Y).points ⟶ pullback Y.obj.hom (animatedAlgebras.ofAlgebraFunctor k),
      IsPullback t (Prestack.deRham Y).proj (pullback.snd _ _)
        (animatedAlgebras.reducedPiZero k) := by
  have sqY := isPullback_fibreProduct Y.proj (animatedAlgebras.reducedPoints k)
  have sqP := IsPullback.of_hasPullback Y.obj.hom (animatedAlgebras.ofAlgebraFunctor k)
  exact ⟨sqP.lift ((fibreProduct Y.proj (animatedAlgebras.reducedPoints k)).ι ≫ fst _ _)
    ((Prestack.deRham Y).proj ≫ animatedAlgebras.reducedPiZero k)
    (sqY.w.trans (Category.assoc _ _ _).symm),
    IsPullback.of_right ((sqP.lift_fst _ _ _).symm ▸ sqY) (sqP.lift_snd _ _ _) sqP⟩

/-- If an algebra has one map to every reduced algebra, then the de Rham prestack of its affine
prestack has contractible spaces of points. -/
theorem trivialFibrations_deRham_spec (R : CommAlgCat.{u} k)
    (h : ∀ S : CommAlgCat.{u} k, IsReduced S → Nonempty (Unique (R ⟶ S))) :
    trivialFibrations (Prestack.deRham (Prestack.Spec
      ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (ComposableArrows.mk₀ R)))).proj := by
  let j := animatedAlgebras.ofAlgebraFunctor k
  let Y := Prestack.Spec (j.app (op ⦋0⦌) (ComposableArrows.mk₀ R))
  let G : CommAlgCat.{u} k ⥤ Type u := coyoneda.obj (op R)
  obtain ⟨e, he, hed⟩ := exists_trivialFibration_specPoints_elements R
  obtain ⟨t, sqt⟩ := exists_isPullback_deRham Y
  have sqD := isPullback_fibreProduct (ClassicalPrestack.ofFunctor G).pointsProjection
    (animatedAlgebras.reducedPiZero k)
  let φ : (Prestack.deRham Y).points ⟶ ((functorDeRham k).obj G).points :=
    sqD.lift (t ≫ e) (Prestack.deRham Y).proj
      ((Category.assoc _ _ _).trans ((congrArg (t ≫ ·) hed).trans sqt.w))
  have hφ : φ ≫ ((functorDeRham k).obj G).proj = (Prestack.deRham Y).proj := sqD.lift_snd _ _ _
  have sqφ : IsPullback t φ e
      ((fibreProduct (ClassicalPrestack.ofFunctor G).pointsProjection
        (animatedAlgebras.reducedPiZero k)).ι ≫ fst _ _) :=
    IsPullback.of_bot (hφ.symm ▸ hed.symm ▸ sqt) (sqD.lift_fst _ _ _).symm sqD
  have := isIso_functorDeRham_proj (F := G) h
  rw [← hφ]
  exact (MorphismProperty.monomorphisms SSet.{u + 1}).rlp.comp_mem _ _
    (MorphismProperty.of_isPullback sqφ he) (MorphismProperty.rlp_of_isIso _ _)

/-- If the affine prestack of an algebra has contractible spaces of points, then any two maps out of
the algebra with one target differ by an invertible map of the target. -/
theorem exists_comp_eq_of_trivialFibrations_spec (R : CommAlgCat.{u} k)
    (h : trivialFibrations (Prestack.Spec
      ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (ComposableArrows.mk₀ R))).proj)
    {S : CommAlgCat.{u} k} (φ ψ : R ⟶ S) : ∃ σ τ : S ⟶ S, φ ≫ σ = ψ ∧ σ ≫ τ = 𝟙 S := by
  let j := animatedAlgebras.ofAlgebraFunctor k
  let Y := Prestack.Spec (j.app (op ⦋0⦌) (ComposableArrows.mk₀ R))
  let G : CommAlgCat.{u} k ⥤ Type u := coyoneda.obj (op R)
  obtain ⟨e, he, hed⟩ := exists_trivialFibration_specPoints_elements R
  have hP : trivialFibrations (pullback.snd Y.obj.hom j) :=
    MorphismProperty.of_isPullback (P := (MorphismProperty.monomorphisms SSet.{u + 1}).rlp)
      (IsPullback.of_hasPullback Y.obj.hom j) h
  obtain ⟨s, hs⟩ := exists_section_of_trivialFibrations he
  let pt (χ : R ⟶ S) : (nerve G.Elements : SSet.{u + 1}) _⦋0⦌ :=
    ComposableArrows.mk₀ (G.elementsMk S χ)
  have hpt (χ : R ⟶ S) : e.app _ (s.app _ (pt χ)) = pt χ :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hs (op ⦋0⦌)) (pt χ)
  let f (χ : R ⟶ S) : Δ[0] ⟶ pullback Y.obj.hom j := SSet.const (s.app _ (pt χ))
  have hf (χ : R ⟶ S) : f χ ≫ pullback.snd _ _ = SSet.const (ComposableArrows.mk₀ S) := by
    refine (SSet.const_comp _ _).trans (congrArg SSet.const ?_)
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hed (op ⦋0⦌)) _).symm.trans ?_
    exact (congrArg ((ClassicalPrestack.ofFunctor G).pointsProjection.app (op ⦋0⦌)) (hpt χ)).trans
      (ComposableArrows.ext₀ rfl)
  obtain ⟨H, h₀, h₁, -, hi⟩ := InfinityCat.exists_invertibleTransformation_of_comp_eq hP
    ((hf φ).trans (hf ψ).symm)
  let v : (Δ[0] : SSet.{u + 1}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  have hv (χ : R ⟶ S) : e.app _ ((f χ).app _ v) = pt χ :=
    (congrArg (e.app _) (InfinityCat.const_app_zero _ v)).trans (hpt χ)
  have hE := (InfinityCat.isInvertibleEdge_of_edge_eq
    (show (SSet.Edge.mk' _).edge = (InfinityCat.MapEdge.component H h₀ h₁ v).edge from rfl)
      (hi v)).map e
  obtain ⟨E, g, -, ⟨hg⟩, -⟩ : ∃ E : SSet.Edge (pt φ) (pt ψ), InfinityCat.IsInvertibleEdge E :=
    hv φ ▸ hv ψ ▸ ⟨_, hE⟩
  have hEg : nerve.homEquiv E ≫ nerve.homEquiv g = 𝟙 _ :=
    (nerve.homEquiv_comp hg).trans (nerve.homEquiv_id _)
  exact ⟨(nerve.homEquiv E).val, (nerve.homEquiv g).val, (nerve.homEquiv E).2,
    congrArg (CategoryOfElements.π G).map hEg⟩

end DerivedGeometry

end
