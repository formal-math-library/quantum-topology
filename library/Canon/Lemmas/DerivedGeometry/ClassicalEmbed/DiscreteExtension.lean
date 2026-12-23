import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.DiscretePartEquivalence
import Canon.Lemmas.InfinityCat.ElementsOver
import Canon.Lemmas.InfinityCat.ElementsPullback
import Canon.Lemmas.InfinityCat.EquivalencePrecomp
import Canon.Lemmas.InfinityCat.Filtered.LeftKan
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback

/-!
# Set-valued functors on algebras as left fibrations over the discrete animated algebras

The nerve of the category of elements of a functor `F` on commutative algebras maps, over the
discrete embedding, to the base change of itself along the inverse of that embedding.  This map
is an equivalence, so it is universal among maps to left fibrations over the animated algebras
with constant values.

## Main definitions and results

* `DerivedGeometry.animatedAlgebras.discreteExtension F`: the left fibration over the discrete
  part, with the map `toDiscreteExtension F`.
* `DerivedGeometry.animatedAlgebras.isEquivalence_toDiscreteExtension`.
-/

universe u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
  InfinityCat

noncomputable section

namespace DerivedGeometry.animatedAlgebras

variable (k : Type u) [CommRing k]

/-- An algebra goes to the algebra of its discrete animated algebra. -/
def roundTrip : CommAlgCat.{u} k ⥤ CommAlgCat.{u} k :=
  have := AlgebraPresheaf.toPresheaves_isEquivalence k
  (AlgebraPresheaf.IsProductPreserving k).lift (componentsPoints k)
    (isProductPreserving_componentsPoints k) ⋙ (AlgebraPresheaf.toPresheaves k).inv

/-- The algebra of a discrete animated algebra is the algebra. -/
def roundTripIso : roundTrip k ≅ 𝟭 (CommAlgCat.{u} k) :=
  have := AlgebraPresheaf.toPresheaves_isEquivalence k
  have e : (AlgebraPresheaf.IsProductPreserving k).lift (componentsPoints k)
      (isProductPreserving_componentsPoints k) ≅ AlgebraPresheaf.toPresheaves k :=
    NatIso.ofComponents
      (fun A => (AlgebraPresheaf.IsProductPreserving k).isoMk ((componentsPointsIso k).app A))
      fun g => ObjectProperty.hom_ext _ ((componentsPointsIso k).hom.naturality g)
  Functor.isoWhiskerRight e _ ≪≫ (AlgebraPresheaf.toPresheaves k).asEquivalence.unitIso.symm

/-- The discrete embedding followed by its inverse is the nerve of `roundTrip`. -/
theorem ofAlgebraToDiscrete_comp_discreteToAlgebras :
    ofAlgebraToDiscrete k ≫ discreteToAlgebras k = nerveMap (roundTrip k) := by
  rw [discreteToAlgebras, ← Category.assoc, ofAlgebraToDiscrete_discreteToPresheaves]
  rfl

variable {k} (F : CommAlgCat.{u} k ⥤ Type (u + 1))

/-- The left fibration over the discrete part of a functor on algebras. -/
abbrev discreteExtension : Over (discretePart k : SSet.{u + 1}) :=
  Over.mk (pullback.snd (nerveMap (CategoryOfElements.π F)) (discreteToAlgebras k))

/-- The functor on elements over `roundTrip`. -/
def elementsRoundTrip : F.Elements ⥤ F.Elements :=
  NatTrans.mapElements (Functor.isoWhiskerRight (roundTripIso k).symm F).hom ⋙
    Functor.Elements.precomp (roundTrip k) F

/-- The elements of `F` are those of its composite with `roundTrip`. -/
theorem isPullback_elementsRoundTrip :
    IsPullback (nerveMap (elementsRoundTrip F)) (nerveMap (CategoryOfElements.π F))
      (nerveMap (CategoryOfElements.π F)) (nerveMap (roundTrip k)) :=
  isPullback_nerveMap_elements_of_iso (roundTrip k) F
    (Functor.isoWhiskerRight (roundTripIso k).symm F)

/-- The functor on elements over `roundTrip` is isomorphic to the identity. -/
def elementsRoundTripIso : elementsRoundTrip F ≅ 𝟭 F.Elements :=
  NatIso.ofComponents
    (fun x => CategoryOfElements.isoMk ((elementsRoundTrip F).obj x) x
      ((roundTripIso k).app x.1)
      ((Functor.map_comp_apply F _ _ x.2).symm.trans
        ((congrArg (fun t => F.map t x.2) ((roundTripIso k).inv_hom_id_app x.1)).trans
          (Functor.map_id_apply F _ x.2))))
    fun f => CategoryOfElements.ext F _ _ ((roundTripIso k).hom.naturality f.val)

/-- The elements of `F` map to its left fibration over the discrete part. -/
def toDiscreteExtension :
    Over.mk (nerveMap (CategoryOfElements.π F) ≫ ofAlgebraToDiscrete k) ⟶ discreteExtension F :=
  Over.homMk (pullback.lift (nerveMap (elementsRoundTrip F))
      (nerveMap (CategoryOfElements.π F) ≫ ofAlgebraToDiscrete k)
      (by
        rw [Category.assoc, ofAlgebraToDiscrete_comp_discreteToAlgebras]
        exact (isPullback_elementsRoundTrip F).w))
    (pullback.lift_snd _ _ _)

/-- The left fibration of a functor is one. -/
theorem leftFibrations_discreteExtension : leftFibrations (discreteExtension F).hom :=
  MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
    (IsPullback.of_hasPullback (nerveMap (CategoryOfElements.π F)) (discreteToAlgebras k))
    (leftFibrations_nerveMap_π F)

/-- **The elements of a functor are equivalent to its left fibration over the discrete part.** -/
theorem isEquivalence_toDiscreteExtension : IsEquivalence (toDiscreteExtension F).left := by
  have := quasicategory_discretePart k
  let G := (discreteExtension F).left
  let g : G ⟶ (discretePart k : SSet.{u + 1}) := (discreteExtension F).hom
  have hg : leftFibrations g := leftFibrations_discreteExtension F
  have := hg.innerFibration
  have hG : Quasicategory G := quasicategory_of_innerFibration g
  obtain ⟨b, b₀, b₁, hb⟩ := discreteToAlgebras_ofAlgebraToDiscrete k
  let H : Δ[1] ⊗ G ⟶ (discretePart k : SSet.{u + 1}) := (β_ _ _).hom ≫ (g ▷ Δ[1]) ≫ b
  obtain ⟨l, -, hl, hlH⟩ := hg.exists_homotopy_lift_one (⊥ : G.Subcomplex) H
    { app := fun _ => ↾fun z => z.2.2.elim
      naturality := fun _ _ _ => by ext ⟨_, ⟨_, hz⟩⟩; exact hz.elim } (𝟙 G)
    (by ext _ ⟨_, ⟨_, hz⟩⟩; exact hz.elim) (by ext _ ⟨_, hz⟩; exact hz.elim)
    (by
      change 𝟙 G ≫ g = ι₁ ≫ (g ▷ Δ[1]) ≫ b
      rw [Category.id_comp, ι₁_comp_assoc, b₁, Category.comp_id])
    fun x => by
      have := (hb (g.app _ x)).nonempty_invStruct
      obtain ⟨I⟩ := this
      refine ⟨I.ofEq (congrArg SSet.yonedaEquiv ?_)⟩
      ext d s
      exact congrArg (fun z => b.app d (z, s))
        (NatTrans.naturality_apply g (SimplexCategory.const d.unop ⦋0⦌ 0).op x).symm
  let w : G ⟶ G := lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 G) ≫ l
  have hwg : w ≫ g = g ≫ discreteToAlgebras k ≫ ofAlgebraToDiscrete k := by
    rw [Category.assoc, hlH]
    change ι₀ ≫ (g ▷ Δ[1]) ≫ b = _
    rw [ι₀_comp_assoc, b₀]
  have hw : AreNaturallyEquivalent w (𝟙 G) := by
    refine ⟨(β_ _ _).hom ≫ l, rfl, hl, fun x => ?_⟩
    have h := hg.isInvertibleEdge_of_map
      (e := SSet.yonedaEquiv (lift (const x) (𝟙 Δ[1]) ≫ (β_ _ _).hom ≫ l)) (by
        rw [← SSet.yonedaEquiv_comp, Category.assoc, Category.assoc, hlH]
        obtain ⟨I⟩ := (hb (g.app _ x)).nonempty_invStruct
        refine ⟨I.ofEq (congrArg SSet.yonedaEquiv ?_)⟩
        ext d s
        exact congrArg (fun z => b.app d (z, s))
          (NatTrans.naturality_apply g (SimplexCategory.const d.unop ⦋0⦌ 0).op x).symm)
    obtain ⟨I⟩ := h
    exact ⟨_, _, ⟨(I.ofEq rfl : (Edge.mk' _).InvStruct).homInvId⟩,
      ⟨(I.ofEq rfl : (Edge.mk' _).InvStruct).invHomId⟩⟩
  let t : G ⟶ nerve F.Elements := pullback.fst _ _
  have hp := isPullback_elementsRoundTrip F
  let w' : G ⟶ nerve F.Elements := hp.lift (w ≫ t) (g ≫ discreteToAlgebras k) (by
    change (w ≫ pullback.fst _ _) ≫ _ = _
    rw [Category.assoc, pullback.condition]
    change w ≫ g ≫ discreteToAlgebras k = _
    rw [reassoc_of% hwg, Category.assoc, ofAlgebraToDiscrete_comp_discreteToAlgebras])
  have hw' : w' ≫ (toDiscreteExtension F).left = w := by
    apply pullback.hom_ext
    · rw [Category.assoc]
      change w' ≫ pullback.lift _ _ _ ≫ pullback.fst _ _ = _
      rw [pullback.lift_fst, hp.lift_fst]
    · rw [Category.assoc]
      change w' ≫ pullback.lift _ _ _ ≫ pullback.snd _ _ = _
      rw [pullback.lift_snd, hp.lift_snd_assoc]
      exact ((Category.assoc _ _ _).trans hwg.symm)
  have h₂ : IsEquivalence (w' ≫ (toDiscreteExtension F).left) := by
    rw [hw']
    exact (isEquivalence_of_isIso (𝟙 G)).of_areNaturallyEquivalent hw.symm
  have h₁ : IsEquivalence ((toDiscreteExtension F).left ≫ t) := by
    change IsEquivalence (pullback.lift _ _ _ ≫ pullback.fst _ _)
    rw [pullback.lift_fst]
    exact (isEquivalence_of_isIso (𝟙 (nerve F.Elements))).of_areNaturallyEquivalent
      (CoherentNerve.areNaturallyEquivalent_nerveMap (elementsRoundTripIso F).symm)
  exact IsEquivalence.of_two_out_of_six h₂ h₁

end DerivedGeometry.animatedAlgebras
