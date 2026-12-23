import Canon.DerivedGeometry.PointPrestack
import Canon.DerivedGeometry.PrestackFibreProduct
import Canon.Lemmas.DerivedGeometry.SpecRestrictedPoints
import Canon.Lemmas.InfinityCat.CoCartesian

/-!
# Points of a product of affine prestacks

Over the point the fibre product of prestacks is the product: a vertical path in the point is
constant.  Over a full subcategory of algebras the points of a product of two affine prestacks
are therefore the pairs of algebra maps.

## Main results

* `DerivedGeometry.isPullback_fibreProduct_point`: fibre products over the point are products.
* `DerivedGeometry.isPullback_restrictedPoints_fibreProduct_point`: the same after restriction.
* `InfinityCat.isPullback_nerveMap_elements_of_bijective`: elements of a product of functors.
* `DerivedGeometry.exists_isEquivalence_productPoints`: the points of a product with an affine
  prestack.
* `DerivedGeometry.exists_productSchemePoints`: those of a product of two affine prestacks.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet Limits
  AlgebraicGeometry

namespace SSet.VerticalPath

/-- Vertical paths of an identity are constant, so they are determined by their ends. -/
instance isIso_ends_id (B : SSet.{u}) : IsIso (ends (𝟙 B)) := by
  have h : IsIso (source (𝟙 B)) := by
    refine ⟨refl (𝟙 B), VerticalPath.hom_ext _ ?_, refl_source _⟩
    rw [comp_whiskerRight_assoc, refl, whiskerRight_curry_ev, id_whiskerRight, Category.id_comp,
      whiskerRight_fst]
    have h' := ev_comp (𝟙 B)
    rw [Category.comp_id, ← source_comp, Category.comp_id] at h'
    exact h'.symm
  exact IsIso.of_isIso_fac_right (ends_fst (𝟙 B))

end SSet.VerticalPath

namespace InfinityCat

variable {C : Type (u + 1)} [Category.{u} C]

/-- Chains of elements are equal if their images and their first elements are. -/
theorem elementsChain_ext {G : C ⥤ Type u} {n : ℕ} (s t : ComposableArrows G.Elements n)
    (h : s ⋙ CategoryOfElements.π G = t ⋙ CategoryOfElements.π G) (h₀ : s.obj 0 = t.obj 0) :
    s = t := by
  let G' := G ⋙ uliftFunctor.{u + 1}
  let a : G.Elements ⥤ G'.Elements :=
    { obj x := ⟨x.1, ⟨x.2⟩⟩
      map f := CategoryOfElements.homMk _ _ f.val (ULift.ext _ _ f.2) }
  let b : G'.Elements ⥤ G.Elements :=
    { obj x := ⟨x.1, x.2.down⟩
      map f := CategoryOfElements.homMk _ _ f.val (congrArg ULift.down f.2) }
  exact congrArg (· ⋙ b) (elements_simplex_ext G' (s ⋙ a) (t ⋙ a) h (congrArg a.obj h₀))

/-- Above a chain and an element at its start lies a chain of elements. -/
theorem exists_elementsChain {G : C ⥤ Type u} {n : ℕ} (τ : ComposableArrows C n)
    (x : G.obj (τ.obj 0)) :
    ∃ s : ComposableArrows G.Elements n, s ⋙ CategoryOfElements.π G = τ ∧
      s.obj 0 = ⟨τ.obj 0, x⟩ := by
  let G' := G ⋙ uliftFunctor.{u + 1}
  let b : G'.Elements ⥤ G.Elements :=
    { obj x := ⟨x.1, x.2.down⟩
      map f := CategoryOfElements.homMk _ _ f.val (congrArg ULift.down f.2) }
  refine ⟨liftElements G' τ ⟨x⟩ ⋙ b, rfl, ?_⟩
  exact congrArg b.obj (liftElements_obj_zero G' τ ⟨x⟩)

/-- If two transformations identify a functor with a product, its elements are the pairs of
elements with the same object. -/
theorem isPullback_nerveMap_elements_of_bijective {F G H : C ⥤ Type u} (α : F ⟶ G) (β : F ⟶ H)
    (h : ∀ c, Function.Bijective fun x : F.obj c => (α.app c x, β.app c x)) :
    IsPullback (nerveMap (CategoryOfElements.map α) :
        (nerve F.Elements : SSet.{u + 1}) ⟶ nerve G.Elements)
      (nerveMap (CategoryOfElements.map β)) (nerveMap (CategoryOfElements.π G))
      (nerveMap (CategoryOfElements.π H)) := by
  refine IsPullback.of_forall_isPullback_app fun Δ => ?_
  rw [Types.isPullback_iff]
  refine ⟨rfl, ?_, ?_⟩
  · rintro s t ⟨h₁, h₂⟩
    change ComposableArrows F.Elements Δ.unop.len at s t
    change s ⋙ CategoryOfElements.map α = t ⋙ CategoryOfElements.map α at h₁
    change s ⋙ CategoryOfElements.map β = t ⋙ CategoryOfElements.map β at h₂
    refine elementsChain_ext s t (congrArg (· ⋙ CategoryOfElements.π G) h₁) ?_
    have e₁ := congrArg (fun c : ComposableArrows G.Elements Δ.unop.len => c.obj 0) h₁
    have e₂ := congrArg (fun c : ComposableArrows H.Elements Δ.unop.len => c.obj 0) h₂
    generalize hs : s.obj 0 = x at *
    generalize ht : t.obj 0 = y at *
    replace e₁ : (CategoryOfElements.map α).obj x = (CategoryOfElements.map α).obj y := by
      simpa [hs, ht] using e₁
    replace e₂ : (CategoryOfElements.map β).obj x = (CategoryOfElements.map β).obj y := by
      simpa [hs, ht] using e₂
    obtain ⟨c, x⟩ := x
    obtain ⟨d, y⟩ := y
    obtain rfl : c = d := congrArg Sigma.fst e₁
    exact congrArg (Sigma.mk c) ((h c).1 (Prod.ext (eq_of_heq (Sigma.mk.inj e₁).2)
      (eq_of_heq (Sigma.mk.inj e₂).2)))
  · intro s t hst
    change ComposableArrows G.Elements Δ.unop.len at s
    change ComposableArrows H.Elements Δ.unop.len at t
    change s ⋙ CategoryOfElements.π G = t ⋙ CategoryOfElements.π H at hst
    have hst₀ : (t.obj 0).1 = (s.obj 0).1 :=
      (congrArg (fun c : ComposableArrows C Δ.unop.len => c.obj 0) hst).symm
    obtain ⟨y, hy⟩ : ∃ y, t.obj 0 = ⟨(s.obj 0).1, y⟩ :=
      ⟨hst₀ ▸ (t.obj 0).2, Sigma.ext hst₀ (eqRec_heq hst₀ (t.obj 0).2).symm⟩
    obtain ⟨x, hx⟩ := (h (s.obj 0).1).2 ((s.obj 0).2, y)
    obtain ⟨z, hz, hz₀⟩ := exists_elementsChain (G := F) (s ⋙ CategoryOfElements.π G) x
    refine ⟨z, elementsChain_ext _ _ hz ?_, elementsChain_ext _ _ (hz.trans hst) ?_⟩
    · exact (congrArg (CategoryOfElements.map α).obj hz₀).trans
        (congrArg (Sigma.mk _) (congrArg Prod.fst hx))
    · exact (congrArg (CategoryOfElements.map β).obj hz₀).trans
        ((congrArg (Sigma.mk _) (congrArg Prod.snd hx)).trans hy.symm)

end InfinityCat

namespace DerivedGeometry

open Prestack

variable {k : Type u} [CommRing k]

/-- Over the point the fibre product of prestacks is the product. -/
theorem isPullback_fibreProduct_point {X U : Prestack k} (f : X ⟶ Prestack.point k)
    (g : U ⟶ Prestack.point k) :
    IsPullback (Hom.points (Prestack.fibreProduct.fst f g))
      (Hom.points (Prestack.fibreProduct.snd f g)) X.proj U.proj := by
  have he : IsIso (VerticalPath.ends (Prestack.point k).obj.hom) :=
    SSet.VerticalPath.isIso_ends_id (animatedAlgebras k)
  have : IsIso (pullback.fst (InfinityCat.imagesOfPair f.hom g.hom)
      (VerticalPath.ends (Prestack.point k).obj.hom)) :=
    MorphismProperty.pullback_fst (P := MorphismProperty.isomorphisms SSet.{u + 1}) _ _ he
  obtain ⟨e, he'⟩ : ∃ e : _ ≅ pullback X.proj U.proj, e.hom = pullback.fst
      (InfinityCat.imagesOfPair f.hom g.hom) (VerticalPath.ends (Prestack.point k).obj.hom) :=
    ⟨@asIso _ _ _ _ _ this, rfl⟩
  refine IsPullback.of_iso (IsPullback.of_hasPullback X.proj U.proj) e.symm (Iso.refl _)
    (Iso.refl _) (Iso.refl _) ?_ ?_ (by simp) (by simp)
  · rw [Iso.refl_hom, Category.comp_id]
    exact (e.inv_hom_id_assoc _).symm.trans (congrArg (fun p => e.inv ≫ p ≫ _) he')
  · rw [Iso.refl_hom, Category.comp_id]
    exact (e.inv_hom_id_assoc _).symm.trans (congrArg (fun p => e.inv ≫ p ≫ _) he')

/-- Restricted to a diagram of algebras, fibre products over the point are products. -/
theorem isPullback_restrictedPoints_fibreProduct_point {X U : Prestack k}
    (f : X ⟶ Prestack.point k) (g : U ⟶ Prestack.point k) {N : SSet.{u + 1}}
    (j : N ⟶ animatedAlgebras k)
    {a : (restrictedPoints (Prestack.fibreProduct f g) j : SSet.{u + 1}) ⟶ restrictedPoints X j}
    (ha : a ≫ (restrictedPoints X j).ι = (restrictedPoints _ j).ι ≫
      Hom.points (Prestack.fibreProduct.fst f g) ▷ N)
    {b : (restrictedPoints (Prestack.fibreProduct f g) j : SSet.{u + 1}) ⟶ restrictedPoints U j}
    (hb : b ≫ (restrictedPoints U j).ι = (restrictedPoints _ j).ι ≫
      Hom.points (Prestack.fibreProduct.snd f g) ▷ N) :
    IsPullback a b (restrictedPoints.base X j) (restrictedPoints.base U j) := by
  have ha₁ : a ≫ restrictedPoints.point X j =
      restrictedPoints.point _ j ≫ Hom.points (Prestack.fibreProduct.fst f g) := by
    rw [restrictedPoints.point, reassoc_of% ha, whiskerRight_fst, Category.assoc]
  have ha₂ : a ≫ restrictedPoints.base X j = restrictedPoints.base _ j := by
    rw [restrictedPoints.base, reassoc_of% ha, whiskerRight_snd]
  have hb₁ : b ≫ restrictedPoints.point U j =
      restrictedPoints.point _ j ≫ Hom.points (Prestack.fibreProduct.snd f g) := by
    rw [restrictedPoints.point, reassoc_of% hb, whiskerRight_fst, Category.assoc]
  have hb₂ : b ≫ restrictedPoints.base U j = restrictedPoints.base _ j := by
    rw [restrictedPoints.base, reassoc_of% hb, whiskerRight_snd]
  have hX : IsPullback (restrictedPoints.point X j) (restrictedPoints.base X j) X.proj j :=
    isPullback_fibreProduct X.proj j
  have hU : IsPullback (restrictedPoints.point U j) (restrictedPoints.base U j) U.proj j :=
    isPullback_fibreProduct U.proj j
  have s₁ : IsPullback (restrictedPoints.point (Prestack.fibreProduct f g) j) b
      (Hom.points (Prestack.fibreProduct.snd f g)) (restrictedPoints.point U j) :=
    IsPullback.of_bot (by
      rw [hb₂, Hom.points_proj]
      exact isPullback_fibreProduct _ j) hb₁.symm hU
  have s₂ := s₁.paste_horiz (isPullback_fibreProduct_point f g)
  refine IsPullback.of_right ?_ (ha₂.trans hb₂.symm) hX
  rw [ha₁, ← restrictedPoints.point_proj U j]
  exact s₂

/-- Over a full subcategory `P` of algebras let the points of a prestack `X` be the elements of a
functor `G`.  The points of the product of `X` and the affine prestack of an object of `P` are then
the elements of any product of `G` and the functor of points of that object; the second projection
is carried to the given identification of the points of the second factor. -/
theorem exists_isEquivalence_productPoints {P : ObjectProperty (CommAlgCat.{u} k)}
    {R : P.FullSubcategory} {X : Prestack k} {G : P.FullSubcategory ⥤ Type u}
    {eX : (restrictedPoints X (nerveMap P.ι ≫ animatedAlgebras.ofAlgebraFunctor k) :
      SSet.{u + 1}) ⟶ nerve G.Elements}
    (heX : InfinityCat.IsEquivalence eX)
    (heX' : eX ≫ nerveMap (CategoryOfElements.π G) = restrictedPoints.base _ _)
    (f : X ⟶ Prestack.point k)
    (g : Prestack.Spec ((nerveMap P.ι ≫ animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (ComposableArrows.mk₀ R)) ⟶ Prestack.point k)
    {b : (restrictedPoints (Prestack.fibreProduct f g)
        (nerveMap P.ι ≫ animatedAlgebras.ofAlgebraFunctor k) : SSet.{u + 1}) ⟶
      restrictedPoints _ (nerveMap P.ι ≫ animatedAlgebras.ofAlgebraFunctor k)}
    (hb : b ≫ (restrictedPoints _ _).ι = (restrictedPoints _ _).ι ≫
      Hom.points (Prestack.fibreProduct.snd f g) ▷ _)
    {e₀ : (restrictedPoints (Prestack.Spec ((nerveMap P.ι ≫
          animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (ComposableArrows.mk₀ R)))
        (nerveMap P.ι ≫ animatedAlgebras.ofAlgebraFunctor k) : SSet.{u + 1}) ⟶
      nerve (specPointsFunctor R).Elements}
    (he₀ : InfinityCat.IsEquivalence e₀)
    (he₀' : e₀ ≫ nerveMap (CategoryOfElements.π (specPointsFunctor R)) =
      restrictedPoints.base _ _)
    {F : P.FullSubcategory ⥤ Type u} (α : F ⟶ G) (β : F ⟶ specPointsFunctor R)
    (hF : ∀ B, Function.Bijective fun x : F.obj B => (α.app B x, β.app B x)) :
    ∃ e : (restrictedPoints (Prestack.fibreProduct f g)
        (nerveMap P.ι ≫ animatedAlgebras.ofAlgebraFunctor k) : SSet.{u + 1}) ⟶ nerve F.Elements,
      InfinityCat.IsEquivalence e ∧
      e ≫ nerveMap (CategoryOfElements.π F) = restrictedPoints.base _ _ ∧
      e ≫ nerveMap (CategoryOfElements.map β) = b ≫ e₀ := by
  let j := nerveMap P.ι ≫ animatedAlgebras.ofAlgebraFunctor k
  let a : (restrictedPoints (Prestack.fibreProduct f g) j : SSet.{u + 1}) ⟶
      restrictedPoints _ j :=
    Subcomplex.lift ((restrictedPoints _ j).ι ≫ Hom.points (Prestack.fibreProduct.fst f g) ▷ _)
      (by
        rintro d _ ⟨⟨⟨y, n⟩, hy⟩, rfl⟩
        change X.proj.app d ((Hom.points (fibreProduct.fst f g)).app d y) = _
        rw [← NatTrans.comp_app_apply, Hom.points_proj]
        exact hy)
  have sq₁ := isPullback_restrictedPoints_fibreProduct_point f g j
    (Subcomplex.lift_ι _ _ : a ≫ _ = _) hb
  have hπG := leftFibrations_nerveMap_π_small G
  have hU : SSet.leftFibrations (restrictedPoints.base
      (Prestack.Spec (j.app (op ⦋0⦌) (ComposableArrows.mk₀ R))) j) :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
      (isPullback_fibreProduct _ _) (Prestack.Spec _).property
  -- the first factor
  have sqM := IsPullback.of_hasPullback (nerveMap (CategoryOfElements.π G))
    (restrictedPoints.base (Prestack.Spec (j.app (op ⦋0⦌) (ComposableArrows.mk₀ R))) j)
  let l₁ := sqM.lift (a ≫ eX) b (by rw [Category.assoc, heX']; exact sq₁.w)
  have sq₁' : IsPullback a l₁ eX (pullback.fst _ _) := IsPullback.of_bot (by
    rw [heX', sqM.lift_snd]
    exact sq₁) (sqM.lift_fst _ _ _).symm sqM
  obtain ⟨_, _, gX, -, hgX⟩ := id heX
  have h₁ : InfinityCat.IsEquivalence l₁ :=
    ((leftFibrations.isCoCartesianFibration (MorphismProperty.pullback_fst
      (P := leftHornInclusions.rlp) _ _ hU)).exists_isEquivalence_lift_of_isPullback sq₁'.flip
        heX hgX.symm).1
  -- the second factor
  have sqQ := InfinityCat.isPullback_nerveMap_elements_of_bijective α β hF
  let l₂ := sqQ.lift (pullback.fst _ _) (pullback.snd _ _ ≫ e₀)
    (by rw [Category.assoc, he₀']; exact sqM.w)
  have sq₂ : IsPullback l₂ (pullback.snd _ _) (nerveMap (CategoryOfElements.map β)) e₀ :=
    IsPullback.of_right (by rw [sqQ.lift_fst, he₀']; exact sqM) (sqQ.lift_snd _ _ _) sqQ
  obtain ⟨_, _, g₀, -, hg₀⟩ := id he₀
  have h₂ : InfinityCat.IsEquivalence l₂ :=
    ((leftFibrations.isCoCartesianFibration (MorphismProperty.of_isPullback
      (P := leftHornInclusions.rlp) sqQ hπG)).exists_isEquivalence_lift_of_isPullback sq₂
        he₀ hg₀.symm).1
  refine ⟨l₁ ≫ l₂, h₁.comp h₂, ?_, ?_⟩
  · change (l₁ ≫ l₂) ≫ nerveMap (CategoryOfElements.map α) ≫
      nerveMap (CategoryOfElements.π G) = _
    rw [Category.assoc, sqQ.lift_fst_assoc, sqM.lift_fst_assoc, Category.assoc, heX']
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ snd _ _) (Subcomplex.lift_ι _ _)).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (whiskerRight_snd _ _))))
  · rw [Category.assoc, sqQ.lift_snd, sqM.lift_snd_assoc]

/-- The points of a scheme are those of the colimit of a diagram with it as the one object. -/
noncomputable def schemePointsColimitIso
    (T : Over (AlgebraicGeometry.Spec (CommRingCat.of k))) :
    (Scheme.schemePoints (CommRingCat.of k)).obj T ≅
      colimit ((Functor.const (Discrete PUnit.{u + 1})).obj T ⋙
        Scheme.schemePoints (CommRingCat.of k)) :=
  let h := Scheme.schemePoints (CommRingCat.of k)
  let D := (Functor.const (Discrete PUnit.{u + 1})).obj T
  { hom := colimit.ι (D ⋙ h) ⟨⟨⟩⟩
    inv := colimit.desc (D ⋙ h)
      { pt := h.obj T
        ι := { app := fun _ => 𝟙 _, naturality := fun _ _ _ => congrArg (· ≫ 𝟙 _) (h.map_id T) } }
    hom_inv_id := colimit.ι_desc _ _
    inv_hom_id := colimit.hom_ext fun ⟨⟨⟩⟩ => by
      rw [colimit.ι_desc_assoc, Category.comp_id]
      exact Category.id_comp _ }

/-- Over a full subcategory of algebras containing `A` and `R` the base change of `Spec A` to
`Spec R` has as points those of the scheme `Spec R ×_k Spec A`, seen as the colimit of a diagram
with one object, compatibly with the points of `Spec R`. -/
theorem exists_productSchemePoints {P : ObjectProperty (CommAlgCat.{u} k)}
    (A R : P.FullSubcategory)
    (f : Prestack.Spec ((nerveMap P.ι ≫ animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (ComposableArrows.mk₀ A)) ⟶ Prestack.point k)
    (g : Prestack.Spec ((nerveMap P.ι ≫ animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (ComposableArrows.mk₀ R)) ⟶ Prestack.point k)
    {b : (restrictedPoints (Prestack.fibreProduct f g)
        (nerveMap P.ι ≫ animatedAlgebras.ofAlgebraFunctor k) : SSet.{u + 1}) ⟶
      restrictedPoints _ (nerveMap P.ι ≫ animatedAlgebras.ofAlgebraFunctor k)}
    (hb : b ≫ (restrictedPoints _ _).ι = (restrictedPoints _ _).ι ≫
      Hom.points (Prestack.fibreProduct.snd f g) ▷ _)
    (x : (restrictedPoints (Prestack.Spec ((nerveMap P.ι ≫
        animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (ComposableArrows.mk₀ R)))
      (nerveMap P.ι ≫ animatedAlgebras.ofAlgebraFunctor k) : SSet.{u + 1}) _⦋0⦌)
    (hx : (restrictedPoints.point _ _).app _ x = Prestack.Spec.identityPoint
      ((nerveMap P.ι ≫ animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (ComposableArrows.mk₀ R)))
    (hv : (restrictedPoints.base _ _).app _ x = ComposableArrows.mk₀ R) :
    let S := (algSpec (CommRingCat.of k)).obj (op R.obj)
    let Y := (algSpec (CommRingCat.of k)).obj (op A.obj)
    let h := Scheme.schemePoints (CommRingCat.of k)
    let D : Discrete PUnit.{u + 1} ⥤ Over (AlgebraicGeometry.Spec (CommRingCat.of k)) :=
      (Functor.const _).obj (Over.mk (pullback.fst S.hom Y.hom ≫ S.hom))
    let q : D ⟶ (Functor.const _).obj S :=
      (Functor.const _).map (Over.homMk (pullback.fst S.hom Y.hom) rfl)
    ∃ (e₀ : (restrictedPoints (Prestack.Spec ((nerveMap P.ι ≫
          animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (ComposableArrows.mk₀ R)))
        (nerveMap P.ι ≫ animatedAlgebras.ofAlgebraFunctor k) : SSet.{u + 1}) ⟶
        nerve (P.ι ⋙ h.obj S).Elements)
      (e : (restrictedPoints (Prestack.fibreProduct f g)
          (nerveMap P.ι ≫ animatedAlgebras.ofAlgebraFunctor k) : SSet.{u + 1}) ⟶
        nerve (P.ι ⋙ colimit (D ⋙ h)).Elements),
      InfinityCat.IsEquivalenceOver (restrictedPoints.base _ _)
        (nerveMap (CategoryOfElements.π (P.ι ⋙ h.obj S))) e₀ ∧
      e₀.app _ x = specIdentityVertex R ∧
      InfinityCat.IsEquivalenceOver (restrictedPoints.base _ _)
        (nerveMap (CategoryOfElements.π (P.ι ⋙ colimit (D ⋙ h)))) e ∧
      e ≫ nerveMap (CategoryOfElements.map (Functor.whiskerLeft P.ι
        (colimit.desc (D ⋙ h) (h.mapCocone (Cocone.mk S q))))) = b ≫ e₀ := by
  intro S Y h D q
  obtain ⟨e₀, he₀, he₀', hev⟩ := exists_isEquivalenceOver_specPoints R x hx hv
  let T : Over (AlgebraicGeometry.Spec (CommRingCat.of k)) :=
    Over.mk (pullback.fst S.hom Y.hom ≫ S.hom)
  let q₀ : T ⟶ S := Over.homMk (pullback.fst S.hom Y.hom) rfl
  let p₀ : T ⟶ Y := Over.homMk (pullback.snd S.hom Y.hom) pullback.condition.symm
  let α : P.ι ⋙ h.obj T ⟶ specPointsFunctor A := Functor.whiskerLeft P.ι (h.map p₀)
  let β : P.ι ⋙ h.obj T ⟶ specPointsFunctor R := Functor.whiskerLeft P.ι (h.map q₀)
  let x₁ : (restrictedPoints (Prestack.Spec ((nerveMap P.ι ≫
        animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (ComposableArrows.mk₀ A)))
      (nerveMap P.ι ≫ animatedAlgebras.ofAlgebraFunctor k) : SSet.{u + 1}) _⦋0⦌ :=
    ⟨(Prestack.Spec.identityPoint _, ComposableArrows.mk₀ A),
      Prestack.Spec.proj_identityPoint _⟩
  obtain ⟨eA, heA, ⟨heA', -⟩, -⟩ := exists_isEquivalenceOver_specPoints A x₁ rfl rfl
  obtain ⟨e, he, he', heb⟩ := exists_isEquivalence_productPoints heA heA' f g hb he₀ he₀'.1 α β
    (fun B => ⟨fun u v huv => Over.OverMorphism.ext (pullback.hom_ext
      (congrArg (fun w => w.2.left) huv) (congrArg (fun w => w.1.left) huv)),
      fun w => ⟨Over.homMk (pullback.lift w.2.left w.1.left
        ((Over.w w.2).trans (Over.w w.1).symm)) ((pullback.lift_fst_assoc _ _ _ _).trans
          (Over.w w.2)), Prod.ext (Over.OverMorphism.ext (pullback.lift_snd _ _ _))
            (Over.OverMorphism.ext (pullback.lift_fst _ _ _))⟩⟩)
  let i : h.obj T ≅ colimit (D ⋙ h) := schemePointsColimitIso T
  let i' : (nerve (P.ι ⋙ h.obj T).Elements : SSet.{u + 1}) ≅
      nerve (P.ι ⋙ colimit (D ⋙ h)).Elements :=
    { hom := nerveMap (CategoryOfElements.map (Functor.whiskerLeft P.ι i.hom))
      inv := nerveMap (CategoryOfElements.map (Functor.whiskerLeft P.ι i.inv))
      hom_inv_id := by
        change nerveMap (CategoryOfElements.map (Functor.whiskerLeft P.ι (i.hom ≫ i.inv))) = _
        rw [i.hom_inv_id]
        rfl
      inv_hom_id := by
        change nerveMap (CategoryOfElements.map (Functor.whiskerLeft P.ι (i.inv ≫ i.hom))) = _
        rw [i.inv_hom_id]
        rfl }
  have hp : SSet.leftFibrations (restrictedPoints.base (Prestack.fibreProduct f g)
      (nerveMap P.ι ≫ animatedAlgebras.ofAlgebraFunctor k)) :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
      (isPullback_fibreProduct _ _) (Prestack.fibreProduct f g).property
  have : IsIso i'.hom := ⟨i'.inv, i'.hom_inv_id, i'.inv_hom_id⟩
  refine ⟨e₀, e ≫ i'.hom, he₀', hev, ?_, ?_⟩
  · exact (he.comp (InfinityCat.isEquivalence_of_isIso i'.hom)).isEquivalenceOver
      (leftFibrations.isCoCartesianFibration hp)
      (leftFibrations.isCoCartesianFibration (leftFibrations_nerveMap_π_small _))
      ((Category.assoc _ _ _).trans he')
  · rw [Category.assoc]
    change e ≫ nerveMap (CategoryOfElements.map (Functor.whiskerLeft P.ι
      (colimit.ι (D ⋙ h) ⟨⟨⟩⟩ ≫ colimit.desc (D ⋙ h) (h.mapCocone (Cocone.mk S q))))) = _
    rw [colimit.ι_desc]
    exact heb

end DerivedGeometry
