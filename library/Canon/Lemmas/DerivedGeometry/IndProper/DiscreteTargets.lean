import Canon.Lemmas.DerivedGeometry.IndProper.AdjointablePoints
import Canon.Lemmas.DerivedGeometry.IndProper.ProductRestrictedPoints
import Canon.Lemmas.DerivedGeometry.ReducedPoints.DeRhamElements
import Canon.Lemmas.InfinityCat.UniqueLiftsHomotopy

/-!
# De Rham prestacks of functors of points as targets

The de Rham prestack of a functor of points to sets is discrete over animated algebras.  So a
map to it from an affine prestack is an element over the reduced ring of `π₀`, paths in it are
constant, and it carries cartesian squares of functors to fibre products by paths.  In particular
universal arrows at a point of the target of `f` come from those of a base change of `f`.

## Main results

* `DerivedGeometry.Prestack.isDiscreteLeftFibration_functorDeRham`: discreteness.
* `DerivedGeometry.Prestack.exists_element_functorDeRham`: maps from affine prestacks.
* `DerivedGeometry.Prestack.isPullback_functorDeRham`,
  `DerivedGeometry.Prestack.isPointwiseEquivalence_functorDeRham_lift`: pullbacks.
* `DerivedGeometry.Prestack.hasKeptUniversalArrows_functorDeRham_of_isPullback`: base changes.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet

noncomputable section

namespace InfinityCat

variable {C : Type (u + 1)} [Category.{u} C] {P G H K : C ⥤ Type u} {a : P ⟶ G} {b : P ⟶ H}
  {f : G ⟶ K} {g : H ⟶ K}

/-- A pullback of functors to sets gives a pullback of nerves of elements. -/
theorem isPullback_nerveMap_elements_of_isPullback (sq : IsPullback a b f g) :
    IsPullback (nerveMap (CategoryOfElements.map a) :
        (nerve P.Elements : SSet.{u + 1}) ⟶ nerve G.Elements)
      (nerveMap (CategoryOfElements.map b)) (nerveMap (CategoryOfElements.map f))
      (nerveMap (CategoryOfElements.map g)) := by
  have hpt : ∀ c, IsPullback (a.app c) (b.app c) (f.app c) (g.app c) := fun c =>
    sq.map ((CategoryTheory.evaluation C (Type u)).obj c)
  refine IsPullback.of_forall_isPullback_app fun Δ => ?_
  rw [Types.isPullback_iff]
  refine ⟨?_, ?_, ?_⟩
  · exact congrArg (fun w => (nerveMap (CategoryOfElements.map w)).app Δ) sq.w
  · rintro s t ⟨h₁, h₂⟩
    change ComposableArrows P.Elements Δ.unop.len at s t
    change s ⋙ CategoryOfElements.map a = t ⋙ CategoryOfElements.map a at h₁
    change s ⋙ CategoryOfElements.map b = t ⋙ CategoryOfElements.map b at h₂
    refine elementsChain_ext s t (congrArg (· ⋙ CategoryOfElements.π G) h₁) ?_
    have e₁ : (CategoryOfElements.map a).obj (s.obj 0) = (CategoryOfElements.map a).obj (t.obj 0) :=
      congrArg (fun c : ComposableArrows G.Elements Δ.unop.len => c.obj 0) h₁
    have e₂ : (CategoryOfElements.map b).obj (s.obj 0) = (CategoryOfElements.map b).obj (t.obj 0) :=
      congrArg (fun c : ComposableArrows H.Elements Δ.unop.len => c.obj 0) h₂
    revert e₁ e₂
    generalize s.obj 0 = x, t.obj 0 = y
    obtain ⟨c, x⟩ := x
    obtain ⟨d, y⟩ := y
    intro e₁ e₂
    obtain rfl : c = d := congrArg Sigma.fst e₁
    refine congrArg (Sigma.mk c) ((((Types.isPullback_iff _ _ _ _).1 (hpt c))).2.1 _ _ ⟨?_, ?_⟩)
    · exact eq_of_heq (Sigma.mk.inj e₁).2
    · exact eq_of_heq (Sigma.mk.inj e₂).2
  · intro s t hst
    change ComposableArrows G.Elements Δ.unop.len at s
    change ComposableArrows H.Elements Δ.unop.len at t
    change s ⋙ CategoryOfElements.map f = t ⋙ CategoryOfElements.map g at hst
    have hπ : s ⋙ CategoryOfElements.π G = t ⋙ CategoryOfElements.π H :=
      congrArg (· ⋙ CategoryOfElements.π K) hst
    have hst₀ : (t.obj 0).1 = (s.obj 0).1 :=
      (congrArg (fun c : ComposableArrows C Δ.unop.len => c.obj 0) hπ).symm
    obtain ⟨y, hy⟩ : ∃ y, t.obj 0 = ⟨(s.obj 0).1, y⟩ :=
      ⟨hst₀ ▸ (t.obj 0).2, Sigma.ext hst₀ (eqRec_heq hst₀ (t.obj 0).2).symm⟩
    have e : (CategoryOfElements.map f).obj (s.obj 0) =
        (CategoryOfElements.map g).obj ⟨(s.obj 0).1, y⟩ :=
      (congrArg (fun c : ComposableArrows K.Elements Δ.unop.len => c.obj 0) hst).trans
        (congrArg (CategoryOfElements.map g).obj hy)
    obtain ⟨x, hx, hx'⟩ := ((Types.isPullback_iff _ _ _ _).1 (hpt (s.obj 0).1)).2.2 (s.obj 0).2 y
      (eq_of_heq (Sigma.mk.inj e).2)
    obtain ⟨z, hz, hz₀⟩ := exists_elementsChain (G := P) (s ⋙ CategoryOfElements.π G) x
    refine ⟨z, elementsChain_ext _ _ hz ?_, elementsChain_ext _ _ (hz.trans hπ) ?_⟩
    · exact (congrArg (CategoryOfElements.map a).obj hz₀).trans (congrArg (Sigma.mk _) hx)
    · exact (congrArg (CategoryOfElements.map b).obj hz₀).trans
        ((congrArg (Sigma.mk _) hx').trans hy.symm)

end InfinityCat

namespace DerivedGeometry.Prestack

open InfinityCat ReducedPoints

variable {k : Type u} [CommRing k]

/-- The de Rham prestack of a functor of points to sets is discrete. -/
theorem isDiscreteLeftFibration_functorDeRham (G : CommAlgCat.{u} k ⥤ Type u) :
    IsDiscreteLeftFibration ((functorDeRham k).obj G).proj :=
  (isDiscreteLeftFibration_elements_small _).of_isPullback (isPullback_functorDeRhamToReduced G)

/-- A map from an affine prestack to the de Rham prestack of a functor is given by an element
over a reduced algebra, and lifts along maps of functors as this element does. -/
theorem exists_element_functorDeRham {A : (animatedAlgebras k) _⦋0⦌}
    {G : CommAlgCat.{u} k ⥤ Type u} (t : Spec A ⟶ (functorDeRham k).obj G) :
    ∃ (R : RedAlg k) (ξ : G.obj R.obj), ∀ {H : CommAlgCat.{u} k ⥤ Type u} (g : H ⟶ G)
      (y : H.obj R.obj), g.app _ y = ξ →
        ∃ t₀ : Spec A ⟶ (functorDeRham k).obj H, t₀ ≫ (functorDeRham k).map g = t := by
  have := animatedAlgebras.quasicategory k
  have sq : ∀ (G : CommAlgCat.{u} k ⥤ Type u), IsPullback
      ((functorDeRhamToReduced G).app (op ⦋0⦌)) (((functorDeRham k).obj G).proj.app (op ⦋0⦌))
      ((nerveMap (CategoryOfElements.π ((reducedAlgebras k).ι ⋙ G))).app (op ⦋0⦌))
      ((toReduced k).app (op ⦋0⦌)) := fun G =>
    (isPullback_functorDeRhamToReduced G).map ((CategoryTheory.evaluation _ _).obj (op ⦋0⦌))
  simp only [Types.isPullback_iff] at sq
  obtain ⟨p, hpt⟩ : ∃ p, (Hom.points t).app (op ⦋0⦌) (Spec.identityPoint A) = p := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, nerveEquiv ((functorDeRhamToReduced G).app (op ⦋0⦌) p) = z := ⟨_, rfl⟩
  refine ⟨z.1, z.2, fun {H} g y hy => ?_⟩
  have hp : ((functorDeRham k).obj G).proj.app (op ⦋0⦌) p = A := by
    rw [← hpt, ← NatTrans.comp_app_apply, Hom.points_proj]
    exact Spec.proj_identityPoint A
  have hπ : (toReduced k).app (op ⦋0⦌) A = nerveEquiv.symm z.1 := by
    rw [← hp, ← ConcreteCategory.comp_apply, ← (sq G).1]
    exact nerveEquiv.injective (congrArg Sigma.fst hz)
  obtain ⟨q, hq₁, hq₂⟩ := (sq H).2.2
    (nerveEquiv.symm (⟨z.1, y⟩ : ((reducedAlgebras k).ι ⋙ H).Elements)) A
    (Eq.trans (nerveEquiv.injective rfl) hπ.symm)
  obtain ⟨φ, hφ, hφq⟩ := SSet.leftFibrations.exists_map_of_isStronglyInitial
    ((functorDeRham k).obj H).property (Spec A).proj (HomInitial.isStronglyInitial_identity A) q
    (hq₂.trans (Spec.proj_identityPoint A).symm)
  refine ⟨ObjectProperty.homMk (Over.homMk φ hφ), ObjectProperty.hom_ext _ (Over.OverMorphism.ext
    ((isDiscreteLeftFibration_functorDeRham G).hom_ext_of_isStronglyInitial
      (HomInitial.isStronglyInitial_identity A) ((Over.w _).trans (Over.w _).symm) ?_))⟩
  change (Hom.points ((functorDeRham k).map g)).app _ (φ.app _ (Spec.identityPoint A)) =
    (Hom.points t).app _ (Spec.identityPoint A)
  rw [show φ.app _ (Spec.identityPoint A) = q from hφq, hpt]
  have hg := Hom.points_proj ((functorDeRham k).map g)
  refine (sq G).2.1 _ _ ⟨?_, ?_⟩
  · rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, points_functorDeRham,
      NatTrans.comp_app_apply, hq₁]
    refine nerveEquiv.injective (Eq.trans ?_ hz.symm)
    exact congrArg (Sigma.mk z.1) hy
  · rw [← NatTrans.comp_app_apply, hg, hq₂, hp]

/-- The de Rham prestacks of a pullback of functors form a pullback on points. -/
theorem isPullback_functorDeRham {P G H K : CommAlgCat.{u} k ⥤ Type u} {a : P ⟶ G} {b : P ⟶ H}
    {f : G ⟶ K} {g : H ⟶ K} (sq : IsPullback a b f g) :
    IsPullback (Hom.points ((functorDeRham k).map a)) (Hom.points ((functorDeRham k).map b))
      (Hom.points ((functorDeRham k).map f)) (Hom.points ((functorDeRham k).map g)) := by
  have hel : ∀ {G K : CommAlgCat.{u} k ⥤ Type u} (f : G ⟶ K),
      IsPullback (functorDeRhamToReduced G) (Hom.points ((functorDeRham k).map f))
        (nerveMap (CategoryOfElements.map (Functor.whiskerLeft (reducedAlgebras k).ι f)))
        (functorDeRhamToReduced K) := fun {G K} f => by
    refine IsPullback.of_bot ?_ (points_functorDeRham f).symm (isPullback_functorDeRhamToReduced K)
    rw [Hom.points_proj]
    exact isPullback_functorDeRhamToReduced G
  refine IsPullback.of_right ?_ ?_ (hel f)
  · rw [points_functorDeRham a, points_functorDeRham g]
    exact (hel b).paste_horiz (isPullback_nerveMap_elements_of_isPullback
      (sq.map ((Functor.whiskeringLeft _ _ _).obj (reducedAlgebras k).ι)))
  · exact congrArg Hom.points
      (((functorDeRham k).map_comp _ _).symm.trans
        ((congrArg (functorDeRham k).map sq.w).trans ((functorDeRham k).map_comp _ _)))

variable {X U V : Prestack k}

/-- Over a discrete prestack the fibre product by paths is the strict one. -/
theorem fibreProduct.isPullback_of_discrete (hV : IsDiscreteLeftFibration V.proj) (f : X ⟶ V)
    (g : U ⟶ V) :
    IsPullback (Hom.points (fst f g)) (Hom.points (snd f g)) (Hom.points f) (Hom.points g) := by
  have hs : IsIso (SSet.VerticalPath.source V.proj) := hV.isIso_source
  have ht : SSet.VerticalPath.target V.proj = SSet.VerticalPath.source V.proj := by
    rw [← cancel_epi (inv (SSet.VerticalPath.source V.proj)), IsIso.inv_hom_id,
      IsIso.inv_eq_of_inv_hom_id (SSet.VerticalPath.refl_source V.proj)]
    exact SSet.VerticalPath.refl_target _
  refine IsPullback.mk' ?_ (fun T φ φ' h₁ h₂ => hom_ext_left h₁ h₂ ?_) fun T x y hxy => ?_
  · exact (path_source f g).symm.trans
      ((congrArg (path f g ≫ ·) ht.symm).trans (path_target f g))
  · rw [← cancel_mono (SSet.VerticalPath.source V.obj.hom), Category.assoc, Category.assoc,
      path_source]
    exact congrArg (· ≫ f.hom.left) h₁
  · obtain ⟨φ, h₁, h₂, -⟩ := exists_liftLeft f g x y
      (x ≫ Hom.points f ≫ SSet.VerticalPath.refl V.proj)
      (by rw [← Over.w f.hom, ← Over.w g.hom, reassoc_of% hxy])
      (by
        rw [Category.assoc, Category.assoc, SSet.VerticalPath.refl_source, Category.comp_id])
      (by
        rw [Category.assoc, Category.assoc, SSet.VerticalPath.refl_target, Category.comp_id]
        exact hxy)
    exact ⟨φ, h₁, h₂⟩

variable [Algebra ℚ k] [InnerFibration (moduleFamilyProj k)]
  [SSet.Quasicategory (moduleFamily k)]

/-- The de Rham prestack of a pullback of functors maps to the fibre product by paths of the de
Rham prestacks by a pointwise equivalence. -/
theorem isPointwiseEquivalence_functorDeRham_lift {P G H K : CommAlgCat.{u} k ⥤ Type u}
    {a : P ⟶ G} {b : P ⟶ H} {f : G ⟶ K} {g : H ⟶ K} (sq : IsPullback a b f g) :
    IsPointwiseEquivalence (fibreProduct.lift ((functorDeRham k).map a) ((functorDeRham k).map b)
      (by rw [← Functor.map_comp, ← Functor.map_comp, sq.w]) :
        (functorDeRham k).obj P ⟶
          fibreProduct ((functorDeRham k).map f) ((functorDeRham k).map g)) := by
  let F := functorDeRham k
  let κ : F.obj P ⟶ fibreProduct (F.map f) (F.map g) :=
    fibreProduct.lift (F.map a) (F.map b) (by rw [← F.map_comp, ← F.map_comp, sq.w])
  have hd := fibreProduct.isPullback_of_discrete (isDiscreteLeftFibration_functorDeRham K)
    (F.map f) (F.map g)
  have hκ : Hom.points κ = ((isPullback_functorDeRham sq).isoIsPullback _ _ hd).hom :=
    hd.hom_ext (by
      rw [IsPullback.isoIsPullback_hom_fst]
      exact congrArg Hom.points (fibreProduct.lift_fst (F.map a) (F.map b) _)) (by
      rw [IsPullback.isoIsPullback_hom_snd]
      exact congrArg Hom.points (fibreProduct.lift_snd (F.map a) (F.map b) _))
  have : IsIso (Hom.points κ) := hκ ▸ inferInstance
  exact isPointwiseEquivalence_of_rlp (MorphismProperty.of_isIso _ (Hom.points κ))

/-- **Universal arrows at a point from a cartesian square**: if the base change `b` of `f` along
`g` is universally left adjointable, `f` has kept universal arrows at the images of the affine
points along `g`. -/
theorem hasKeptUniversalArrows_functorDeRham_of_isPullback {P G H K : CommAlgCat.{u} k ⥤ Type u}
    {a : P ⟶ G} {b : P ⟶ H} {f : G ⟶ K} {g : H ⟶ K} (sq : IsPullback a b f g)
    (hb : IsUniversallyLeftAdjointable ((functorDeRham k).map b))
    {A : (animatedAlgebras k) _⦋0⦌} (t : Spec A ⟶ (functorDeRham k).obj H) :
    HasKeptUniversalArrows ((functorDeRham k).map f) (t ≫ (functorDeRham k).map g) := by
  refine HasKeptUniversalArrows.of_snd ((hasKeptUniversalArrows_comp_iff
    (isPointwiseEquivalence_functorDeRham_lift sq) _ t).1 ?_)
  rw [fibreProduct.lift_snd]
  exact isUniversallyLeftAdjointable_iff_forall.1 hb A t

end DerivedGeometry.Prestack

end
