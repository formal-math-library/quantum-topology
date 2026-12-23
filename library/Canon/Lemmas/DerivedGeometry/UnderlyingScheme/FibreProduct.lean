import Canon.DerivedGeometry.PrestackFibreProduct
import Canon.Lemmas.DerivedGeometry.UnderlyingScheme.DiscreteEdges
import Canon.Lemmas.DerivedGeometry.UnderlyingScheme.Unique
import Canon.Lemmas.InfinityCat.PathFibreProduct.DiscreteFibres
import Canon.Lemmas.InfinityCat.TrivialFibrationEquivalence

/-!
# The scheme underlying a fibre product of prestacks

The points of a scheme fibre product are the pairs of points with one image, and on ordinary
algebras the points of the three prestacks are discrete.  So the scheme fibre product of the
underlying schemes underlies the fibre product of prestacks, and the projections of a fibre
product of proper maps are proper.

## Main results

* `InfinityCat.isPullback_nerveMap_elements`: nerves of elements preserve pullbacks of functors.
* `DerivedGeometry.Prestack.exists_isUnderlyingScheme_fibreProduct`: the underlying scheme.
* `DerivedGeometry.Prestack.isProperMap_fibreProduct`: the projections are proper.
* `DerivedGeometry.Prestack.exists_isSeparated_fibreProduct`: separatedness.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet Limits
  AlgebraicGeometry

noncomputable section

namespace InfinityCat

variable {C : Type (u + 1)} [Category.{u} C]

/-- If a square of functors is a pullback on each object, the nerves of their categories of
elements form a pullback. -/
theorem isPullback_nerveMap_elements {F G H K : C ⥤ Type u} {α : F ⟶ G} {β : F ⟶ H} {γ : G ⟶ K}
    {δ : H ⟶ K} (h : ∀ c, IsPullback (α.app c) (β.app c) (γ.app c) (δ.app c)) :
    IsPullback (nerveMap (CategoryOfElements.map α) :
        (nerve F.Elements : SSet.{u + 1}) ⟶ nerve G.Elements)
      (nerveMap (CategoryOfElements.map β)) (nerveMap (CategoryOfElements.map γ))
      (nerveMap (CategoryOfElements.map δ)) := by
  refine IsPullback.of_forall_isPullback_app fun Δ => ?_
  rw [Types.isPullback_iff]
  refine ⟨?_, ?_, ?_⟩
  · refine ConcreteCategory.hom_ext _ _ fun s => ?_
    change ComposableArrows F.Elements Δ.unop.len at s
    refine elementsChain_ext _ _ rfl ?_
    change K.elementsMk (s.obj 0).1 (γ.app _ (α.app _ (s.obj 0).2)) =
      K.elementsMk (s.obj 0).1 (δ.app _ (β.app _ (s.obj 0).2))
    exact congrArg (Sigma.mk _) (ConcreteCategory.congr_hom (h (s.obj 0).1).w (s.obj 0).2)
  · rintro s t ⟨h₁, h₂⟩
    change ComposableArrows F.Elements Δ.unop.len at s t
    change s ⋙ CategoryOfElements.map α = t ⋙ CategoryOfElements.map α at h₁
    change s ⋙ CategoryOfElements.map β = t ⋙ CategoryOfElements.map β at h₂
    refine elementsChain_ext s t (congrArg (· ⋙ CategoryOfElements.π G) h₁) ?_
    have e₁ : (CategoryOfElements.map α).obj (s.obj 0) = (CategoryOfElements.map α).obj (t.obj 0) :=
      congrArg (fun c : ComposableArrows G.Elements Δ.unop.len => c.obj 0) h₁
    have e₂ : (CategoryOfElements.map β).obj (s.obj 0) = (CategoryOfElements.map β).obj (t.obj 0) :=
      congrArg (fun c : ComposableArrows H.Elements Δ.unop.len => c.obj 0) h₂
    generalize s.obj 0 = x at *
    generalize t.obj 0 = y at *
    obtain ⟨c, x⟩ := x
    obtain ⟨d, y⟩ := y
    obtain rfl : c = d := congrArg Sigma.fst e₁
    exact congrArg (Sigma.mk c) (((Types.isPullback_iff _ _ _ _).1 (h c)).2.1 x y
      ⟨eq_of_heq (Sigma.mk.inj e₁).2, eq_of_heq (Sigma.mk.inj e₂).2⟩)
  · intro s t hst
    change ComposableArrows G.Elements Δ.unop.len at s
    change ComposableArrows H.Elements Δ.unop.len at t
    change s ⋙ CategoryOfElements.map γ = t ⋙ CategoryOfElements.map δ at hst
    have hst₀ : (CategoryOfElements.map γ).obj (s.obj 0) = (CategoryOfElements.map δ).obj (t.obj 0) :=
      congrArg (fun c : ComposableArrows K.Elements Δ.unop.len => c.obj 0) hst
    obtain ⟨y, hy⟩ : ∃ y, t.obj 0 = H.elementsMk (s.obj 0).1 y :=
      ⟨(congrArg Sigma.fst hst₀).symm ▸ (t.obj 0).2, Sigma.ext (congrArg Sigma.fst hst₀).symm
        (eqRec_heq (congrArg Sigma.fst hst₀).symm (t.obj 0).2).symm⟩
    rw [hy] at hst₀
    obtain ⟨x, hxs, hxt⟩ := ((Types.isPullback_iff _ _ _ _).1 (h (s.obj 0).1)).2.2
      (s.obj 0).2 y (eq_of_heq (Sigma.mk.inj hst₀).2)
    obtain ⟨z, hz, hz₀⟩ := exists_elementsChain (G := F) (s ⋙ CategoryOfElements.π G) x
    refine ⟨z, elementsChain_ext _ _ hz ?_,
      elementsChain_ext _ _ (hz.trans (congrArg (· ⋙ CategoryOfElements.π K) hst)) ?_⟩
    · exact (congrArg (CategoryOfElements.map α).obj hz₀).trans (congrArg (Sigma.mk _) hxs)
    · exact (congrArg (CategoryOfElements.map β).obj hz₀).trans
        ((congrArg (Sigma.mk _) hxt).trans hy.symm)

end InfinityCat

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] {X U V : Prestack k} {f : X ⟶ V} {g : U ⟶ V}
  {X₀ U₀ V₀ P₀ : Over (AlgebraicGeometry.Spec (CommRingCat.of k))}
  {eX : (classicalPoints X.obj).left ⟶ schemePointsNerve X₀}
  {eU : (classicalPoints U.obj).left ⟶ schemePointsNerve U₀}
  {eV : (classicalPoints V.obj).left ⟶ schemePointsNerve V₀}
  {f₀ : X₀ ⟶ V₀} {g₀ : U₀ ⟶ V₀} {p₀ : P₀ ⟶ X₀} {q₀ : P₀ ⟶ U₀}

/-- The map on points on ordinary algebras commutes with the inclusions. -/
theorem classicalPointsMap_inclusion_left {Y Y' : Prestack k} (φ : Y ⟶ Y') :
    classicalPointsMap φ.hom ≫ (classicalPointsInclusion Y'.obj).left =
      (classicalPointsInclusion Y.obj).left ≫ φ.hom.left :=
  (Subcomplex.lift_ι_assoc _ (range_classicalPointsMap_le φ.hom) _).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (whiskerRight_fst _ _)).trans
      (Category.assoc _ _ _).symm))

/-- A fibre product of schemes is one of functors of points. -/
theorem isPullback_schemePoints_app (h : IsPullback p₀ q₀ f₀ g₀) (R : CommAlgCat.{u} k) :
    IsPullback (((Scheme.schemePoints (CommRingCat.of k)).map p₀).app R)
      (((Scheme.schemePoints (CommRingCat.of k)).map q₀).app R)
      (((Scheme.schemePoints (CommRingCat.of k)).map f₀).app R)
      (((Scheme.schemePoints (CommRingCat.of k)).map g₀).app R) := by
  rw [Types.isPullback_iff]
  refine ⟨?_,
    fun s t hst => h.hom_ext hst.1 hst.2,
    fun a b hab => ⟨h.lift a b hab, h.lift_fst _ _ _, h.lift_snd _ _ _⟩⟩
  rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← CategoryTheory.Functor.map_comp,
    ← CategoryTheory.Functor.map_comp, h.w]

/-- **The scheme fibre product underlies the fibre product of prestacks.** -/
theorem exists_isUnderlyingScheme_fibreProduct (hX : IsUnderlyingScheme X.obj X₀ eX)
    (hU : IsUnderlyingScheme U.obj U₀ eU) (hV : IsUnderlyingScheme V.obj V₀ eV)
    (hf : IsUnderlyingMap f.hom eX eV f₀) (hg : IsUnderlyingMap g.hom eU eV g₀)
    (h : IsPullback p₀ q₀ f₀ g₀) :
    ∃ e, IsUnderlyingScheme (fibreProduct f g).obj P₀ e ∧
      IsUnderlyingMap (fibreProduct.fst f g).hom e eX p₀ ∧
      IsUnderlyingMap (fibreProduct.snd f g).hom e eU q₀ := by
  let S := Scheme.schemePoints (CommRingCat.of k)
  have sq : ∀ Y : Prestack k, IsPullback (classicalPointsInclusion Y.obj).left
      (classicalPointsAlgebra Y.obj) Y.obj.hom (animatedAlgebras.ofAlgebraFunctor k) := fun Y =>
    isPullback_fibreProduct Y.proj (animatedAlgebras.ofAlgebraFunctor k)
  have hd := ReducedPoints.isDiscreteLeftFibration_elements_small (S.obj V₀)
  have hD := InfinityCat.isPullback_nerveMap_elements (α := S.map p₀) (β := S.map q₀)
    (γ := S.map f₀) (δ := S.map g₀) fun R => isPullback_schemePoints_app h R
  have hw := InfinityCat.pathFibreProduct.comp_eq_of_discrete (f := f.hom) (g := g.hom) (sq V)
    (classicalPointsMap_inclusion_left f) (classicalPointsMap_algebra f.hom)
    (classicalPointsMap_inclusion_left g) (classicalPointsMap_algebra g.hom)
    (sq (fibreProduct f g)) (classicalPointsMap_inclusion_left (fibreProduct.fst f g))
    (classicalPointsMap_algebra _) (classicalPointsMap_inclusion_left (fibreProduct.snd f g))
    (classicalPointsMap_algebra _) hd hf.symm hg.symm hV.1
  have ha := hD.lift_fst _ _ ((Category.assoc _ _ _).trans (hw.trans (Category.assoc _ _ _).symm))
  have hb := hD.lift_snd _ _ ((Category.assoc _ _ _).trans (hw.trans (Category.assoc _ _ _).symm))
  refine ⟨hD.lift (classicalPointsMap (fibreProduct.fst f g).hom ≫ eX)
    (classicalPointsMap (fibreProduct.snd f g).hom ≫ eU)
    ((Category.assoc _ _ _).trans (hw.trans (Category.assoc _ _ _).symm)), ⟨?_, ?_⟩, ha.symm,
    hb.symm⟩
  · change _ ≫ nerveMap (CategoryOfElements.map (S.map p₀)) ≫ schemePointsProjection X₀ = _
    rw [reassoc_of% ha, hX.1]
    exact classicalPointsMap_algebra _
  · have := quasicategory_classicalPoints (fibreProduct f g)
    refine InfinityCat.isEquivalence_of_trivialFibration _ fun n => ?_
    exact InfinityCat.pathFibreProduct.rlp_monomorphisms_of_discrete (f := f.hom) (g := g.hom)
      (sq V) (classicalPointsMap_inclusion_left f) (classicalPointsMap_algebra f.hom)
      (classicalPointsMap_inclusion_left g) (classicalPointsMap_algebra g.hom)
      (sq (fibreProduct f g)) (classicalPointsMap_inclusion_left (fibreProduct.fst f g))
      (classicalPointsMap_algebra _) (classicalPointsMap_inclusion_left (fibreProduct.snd f g))
      (classicalPointsMap_algebra _) hd hf.symm hg.symm hV.1 hX.rlp_monomorphisms
      hU.rlp_monomorphisms hV.rlp_monomorphisms (sq X) (sq U) hD ha hb _
      (MorphismProperty.monomorphisms.infer_property _)

/-- Maps of underlying schemes follow a change of the underlying scheme of the target. -/
theorem isUnderlyingMap_change (hf : IsUnderlyingMap f.hom eX eV f₀)
    {V₁ : Over (AlgebraicGeometry.Spec (CommRingCat.of k))} (i : V₀ ⟶ V₁)
    {eV' : (classicalPoints V.obj).left ⟶ schemePointsNerve V₁}
    (hi : eV ≫ nerveMap (CategoryOfElements.map
      ((Scheme.schemePoints (CommRingCat.of k)).map i)) = eV') :
    IsUnderlyingMap f.hom eX eV' (f₀ ≫ i) := by
  unfold IsUnderlyingMap at hf ⊢
  rw [← hi, reassoc_of% hf, CategoryTheory.Functor.map_comp]
  rfl

/-- **The projections of a fibre product of proper maps are proper.** -/
theorem isProperMap_fibreProduct {Y : Prestack k} {f : X ⟶ Y} {g : U ⟶ Y}
    (hf : IsProperMap f.hom) (hg : IsProperMap g.hom) :
    IsProperMap (fibreProduct.fst f g).hom ∧ IsProperMap (fibreProduct.snd f g).hom := by
  obtain ⟨X₀, Y₀, eX, eY, f₀, hX, hY, hf₀, hfp⟩ := hf
  obtain ⟨U₀, Y₁, eU, eY', g₀, hU, hY', hg₀, hgp⟩ := hg
  obtain ⟨i, hi⟩ := hY'.exists_iso hY
  let g₁ : U₀ ⟶ Y₀ := g₀ ≫ i.hom
  have : IsIso i.hom.left := inferInstanceAs (IsIso ((Over.forget _).map i.hom))
  have hgp' : IsProper g₁.left :=
    (MorphismProperty.cancel_right_of_respectsIso @IsProper g₀.left i.hom.left).2 hgp
  obtain ⟨e, he, hp, hq⟩ := exists_isUnderlyingScheme_fibreProduct hX hU hY hf₀
    (isUnderlyingMap_change hg₀ i.hom hi) (IsPullback.of_hasPullback f₀ g₁)
  have h : IsPullback (pullback.fst f₀ g₁).left (pullback.snd f₀ g₁).left f₀.left g₁.left :=
    (IsPullback.of_hasPullback f₀ g₁).map (Over.forget _)
  exact ⟨⟨_, _, e, eX, _, he, hX, hp, MorphismProperty.of_isPullback h.flip hgp'⟩,
    ⟨_, _, e, eU, _, he, hU, hq, MorphismProperty.of_isPullback h hfp⟩⟩

/-- The scheme underlying a fibre product along a proper map is separated if that of the other
source is. -/
theorem exists_isSeparated_fibreProduct {Y : Prestack k} {f : X ⟶ Y} {g : U ⟶ Y}
    (hf : IsProperMap f.hom) (hg : IsProperMap g.hom) (hX : IsUnderlyingScheme X.obj X₀ eX)
    (hs : IsSeparated X₀.hom) :
    ∃ (P₁ : Over (AlgebraicGeometry.Spec (CommRingCat.of k)))
      (e : (classicalPoints (fibreProduct f g).obj).left ⟶ schemePointsNerve P₁),
      IsUnderlyingScheme (fibreProduct f g).obj P₁ e ∧ IsSeparated P₁.hom := by
  obtain ⟨P₁, X₁, e, eX', p₀, he, hX', -, hp⟩ := (isProperMap_fibreProduct hf hg).1
  obtain ⟨i, -⟩ := hX'.exists_iso hX
  refine ⟨P₁, e, he, ?_⟩
  have := hp
  rw [← Over.w p₀, ← Over.w i.hom]
  infer_instance

end DerivedGeometry.Prestack

end
