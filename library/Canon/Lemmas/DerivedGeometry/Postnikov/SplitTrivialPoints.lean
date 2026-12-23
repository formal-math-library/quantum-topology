import Canon.Lemmas.DerivedGeometry.Postnikov.AtlasMembers
import Canon.Lemmas.DerivedGeometry.Postnikov.SplitSquareZero
import Canon.Lemmas.DerivedGeometry.Postnikov.SquareLoops
import Canon.Lemmas.InfinityCat.LocalPreimage

/-!
# Diagrams of points in the image of an atlas on the square of `T ⊕ N`

Let `p : E ⟶ V` be an atlas with backward lifts and `V` local along the square of the split
extension `T ⊕ N`.  A diagram of points of `V` on the square with values in the image over the
cospan has all its values in the image.  So a left fibration over `V` whose base change to the
atlas is local is local at the components of a section with values over the image, and so is
a homotopy retract of it over the base.

## Main results

* `DerivedGeometry.bijective_homologyZeroMap_splitBottom`: the bottom of the square on `H₀`.
* `DerivedGeometry.mem_range_of_splitSquare`: the diagrams.
* `DerivedGeometry.restricts_splitComponents_of_atlas`: locality at the components.
-/

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
open InfinityCat InfinityCat.LeftLocalization CommDGAlgCat
open SSet (leftFibrations Edge)

noncomputable section

namespace DerivedGeometry

open DGQuotient SquareZeroIdeals

variable {k : Type u} [CommRing k] [Algebra ℚ k] (T : Type u) [CommRing T] [Algebra k T]
  (N : Type u) [AddCommGroup N] [Module k N] [Module T N] [Module Tᵐᵒᵖ N] [IsCentralScalar T N]
  [IsScalarTower k T N]

omit [Algebra ℚ k] in
/-- The bottom of the square of a split extension is bijective on `H₀`. -/
theorem bijective_homologyZeroMap_splitBottom (m : ℕ) :
    Function.Bijective (homologyZeroMap (splitSquareZero k T N (m : ℤ)).bottom) := by
  let S := splitSquareZero k T N (m : ℤ)
  have hA := squareZeroShift_connective k T N (Int.natCast_nonneg m)
  refine ⟨Function.LeftInverse.injective (g := homologyZeroMap S.baseRetraction) fun x => ?_,
    fun y => ?_⟩
  · obtain ⟨c, rfl⟩ := zeroCycleClass_surjective x
    rw [homologyZeroMap_zeroCycleClass, homologyZeroMap_zeroCycleClass]
    refine congrArg (zeroCycleClass (commQuotient S.isDGIdeal_ann)) (Subtype.ext ?_)
    exact congrArg (fun F : commQuotient S.isDGIdeal_ann ⟶ _ => F.hom.toAlgHom c.1)
      S.bottom_baseRetraction
  · obtain ⟨c, rfl⟩ := zeroCycleClass_surjective y
    refine ⟨zeroCycleClass (commQuotient S.isDGIdeal_ann)
      (zeroCyclesMap S.baseRetraction c), ?_⟩
    rw [homologyZeroMap_zeroCycleClass]
    refine congrArg (zeroCycleClass S.base) (Subtype.ext ?_)
    show S.bottom.hom.toAlgHom (S.baseRetraction.hom.toAlgHom c.1) = c.1
    obtain ⟨a, ha, hac⟩ := exists_commQuotientMap_eq c.2.1
    rw [← hac]
    have hb : (S.coverVal a).snd = 0 :=
      (Submodule.eq_bot_iff _).1 (hA ((0 : ℤ) - 1) (by omega)) _ ha.2
    show S.toBase.hom.toAlgHom (S.incl.hom.toAlgHom (S.coverVal a).fst) = S.toBase.hom.toAlgHom a
    exact congrArg _ (S.cover_ext rfl hb.symm)

variable {E V : Over (animatedAlgebras k : SSet.{u + 1})} {p : E ⟶ V}

/-- **Diagrams on a split square with values in the image over the cospan.** -/
theorem mem_range_of_splitSquare (hback : HasBackLifts p) (hV : leftFibrations V.hom)
    (hp : leftFibrations p.left) (hE : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp E.hom)
    (m : ℕ)
    (hloc : SSet.IsLocalAlong (coneInclusion (splitSquareZero k T N (m : ℤ)).squareCone) V)
    (b : Over.mk (resolvedDiagram (coneFunctor (splitSquareZero k T N (m : ℤ)).squareCone)) ⟶ V)
    (hb : ∀ j, b.left.app _ ((nerveMap (shapeIncl.{u} WalkingCospan)).app _ j) ∈
      Set.range (p.left.app (op ⦋0⦌)))
    (c : (nerve (AsSmall.{u + 1} (WithInitial WalkingCospan))) _⦋0⦌) :
    b.left.app _ c ∈ Set.range (p.left.app (op ⦋0⦌)) := by
  let S := splitSquareZero k T N (m : ℤ)
  let i := coneInclusion S.squareCone
  have hA := squareZeroShift_connective k T N (Int.natCast_nonneg m)
  have := mono_coneInclusion S.squareCone
  let y : Over.mk (resolvedDiagram (cospan S.toBase S.bottom)) ⟶ V :=
    Over.homMk (i.left ≫ b.left) ((Category.assoc _ _ _).trans
      ((congrArg (i.left ≫ ·) (Over.w b)).trans rfl))
  have hconn : ∀ j, ∀ q < 0, ((cospan S.toBase S.bottom).obj j).obj.deg q = ⊥ := fun j =>
    match j with
    | WalkingCospan.left => S.cover_connective hA
    | WalkingCospan.right => commQuotient_connective _ hA
    | WalkingCospan.one => commQuotient_connective _ (S.cover_connective hA)
  obtain ⟨e, he⟩ := exists_lift_cospanDiagram hback hV hp hE (cospan S.toBase S.bottom) hconn
    (bijective_homologyZeroMap_splitBottom T N m) y hb
  exact mem_range_of_restricts ((SSet.restricts_iff_isLocalAlong hV _).2 hloc) p hp hE b
    (Over.homMk e.left (Over.w e)) (Over.OverMorphism.ext (congrArg CommaMorphism.left he :)) c

/-- **Locality at the components over the image of an atlas.** -/
theorem restricts_splitComponents_of_atlas (hback : HasBackLifts p) (hV : leftFibrations V.hom)
    (hp : leftFibrations p.left) (hE : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp E.hom)
    (m : ℕ)
    (hloc : SSet.IsLocalAlong (coneInclusion (splitSquareZero k T N (m : ℤ)).squareCone) V)
    {W Q : Over (animatedAlgebras k : SSet.{u + 1})} (φ : W ⟶ V) (hφ : leftFibrations φ.left)
    (hQ : leftFibrations Q.hom)
    (hgP : Restricts (coneInclusion (splitSquareZero k T N (m : ℤ)).squareCone)
      (Over.mk (pullback.snd φ.left p.left ≫ E.hom)))
    (e : Q ⟶ W) (r : W ⟶ Q) (K : Q.left ⊗ Δ[1] ⟶ Q.left)
    (hK : K ≫ Q.hom = fst _ _ ≫ Q.hom) (hK₀ : SSet.ι₀ ≫ K = 𝟙 _)
    (hK₁ : SSet.ι₁ ≫ K = e.left ≫ r.left)
    (hr : ∀ v, Nonempty (Edge v (e.left.app _ (r.left.app _ v))))
    (π : E ⟶ Q)
    (hπ : ∀ x, φ.left.app _ (e.left.app _ (π.left.app _ x)) ∈ Set.range (p.left.app (op ⦋0⦌)))
    (σ : Over.mk (resolvedDiagram (coneFunctor (splitSquareZero k T N (m : ℤ)).squareCone)) ⟶ E) :
    Restricts (SSet.cospanToIndex (C := squareShape.{u}) (nerveMap (shapeIncl.{u} WalkingCospan)))
      (SSet.componentFibration (nerveMap (shapeIncl.{u} WalkingCospan))
        (SSet.alongDiagramSection (resolvedDiagram (coneFunctor
          (splitSquareZero k T N (m : ℤ)).squareCone)) (σ ≫ π))) := by
  let S := splitSquareZero k T N (m : ℤ)
  let d := resolvedDiagram (coneFunctor S.squareCone)
  let D := nerveMap (shapeIncl.{u} WalkingCospan)
  let g := coneInclusion S.squareCone
  have : Mono g.left := mono_coneInclusion S.squareCone
  have : Mono D := mono_coneInclusion S.squareCone
  let Tr : Set (V.left _⦋0⦌) := Set.range (p.left.app (op ⦋0⦌))
  have hTr : ∀ {x y}, Edge x y → x ∈ Tr → y ∈ Tr := fun a hx => hp.range_edge a hx
  have htriv := mem_range_of_splitSquare T N hback hV hp hE m hloc
  have hgV : Restricts g (Over.mk ((InfinityCat.fullSubcomplex V.left Tr).ι ≫ V.hom)) :=
    SSet.restricts_fullSubcomplex g Tr ((SSet.restricts_iff_isLocalAlong hV g).2 hloc)
      (fun b hb => htriv b hb)
  let star : (nerve squareShape.{u}) _⦋0⦌ :=
    ComposableArrows.mk₀ (AsSmall.up.obj WithInitial.star)
  have hstar :
      SSet.leftAnodyne (SSet.const star : (Δ[0] : SSet.{u + 1}) ⟶ nerve squareShape.{u}) :=
    leftAnodyne_const_asSmall WithInitial.starInitial
  have hgW : Restricts g (Over.mk ((InfinityCat.fullSubcomplex W.left
      (φ.left.app (op ⦋0⦌) ⁻¹' Tr)).ι ≫ W.hom)) := by
    refine SSet.restricts_fullSubcomplex_preimage φ hφ Tr hgV fun b hb => ?_
    obtain ⟨x, hx⟩ := hb star
    have := hstar _ hp
    have sq : CommSq (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ E.left) (SSet.const star)
        p.left b.left :=
      ⟨(SSet.const_comp _ _).trans
        ((congrArg SSet.const hx).trans (SSet.const_comp _ _).symm)⟩
    let b' : Over.mk d ⟶ E := Over.homMk sq.lift
      ((congrArg (sq.lift ≫ ·) (Over.w p).symm).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ V.hom) sq.fac_right).trans (Over.w b))))
    have hb' : b = b' ≫ p := Over.OverMorphism.ext sq.fac_right.symm
    have key := SSet.restricts_lift_of_baseChange
      (fun _ _ _ h => hE _ (by
        rcases h with ⟨⟩
        exact MorphismProperty.monomorphisms.infer_property _))
      φ hφ p hgP (restricts_of_rlp g hE) b'
    rwa [← hb'] at key
  have hgQ := SSet.restricts_fullSubcomplex_preimage_of_homotopyRetract hQ e r K hK hK₀ hK₁
    (φ.left.app (op ⦋0⦌) ⁻¹' Tr) (fun x y a hx => hTr (a.map φ.left) hx)
    (fun v hv => hTr ((hr v).some.map φ.left) hv) hgW
  refine SSet.restricts_componentFibration_of_subset hQ _ hgQ fun w hw => ?_
  let s := SSet.alongDiagramSection d (σ ≫ π)
  have hQd := SSet.leftFibrations_alongDiagram (d := d) hQ
  let F : (SSet.alongDiagram d Q).left ⟶ V.left := pullback.fst Q.hom d ≫ e.left ≫ φ.left
  have hF : F ≫ V.hom = pullback.snd Q.hom d ≫ d := by
    simp only [F, Category.assoc, Over.w φ, Over.w e, pullback.condition]
  have hsec : ∀ c, F.app _ (s.left.app _ c) ∈ Tr := fun c =>
    Set.mem_of_eq_of_mem (congrArg (fun f => (f ≫ e.left ≫ φ.left).app (op ⦋0⦌) c)
      (pullback.lift_fst (f := Q.hom) (g := d) (σ ≫ π).left (𝟙 _) _)) (hπ (σ.left.app _ c))
  -- the component points over the cospan
  have hfeet : ∀ w ∈ SSet.componentPoints D s, ∀ j,
      (SSet.alongDiagram d Q).hom.app _ w = D.app _ j → F.app _ w ∈ Tr := fun w hw j hj => by
    obtain ⟨a⟩ := (SSet.mem_componentPoints_iff hQd hj).1 hw
    obtain ⟨a'⟩ := SSet.nonempty_edge_reverse hQd a ((SSet.hom_app_section _).trans hj.symm)
    exact hTr (a'.map F) (hsec _)
  obtain ⟨⟨c⟩, hc⟩ := ComposableArrows.mk₀_surjective ((SSet.alongDiagram d Q).hom.app _ w)
  match c with
  | WithInitial.of j => exact hfeet w hw (ComposableArrows.mk₀ (AsSmall.up.obj j)) (hc.trans
      (nerveMap_app_mk₀ (shapeIncl.{u} WalkingCospan) (AsSmall.up.obj j)).symm)
  | WithInitial.star =>
    have := hstar _ hQd
    have sq : CommSq (SSet.const w : (Δ[0] : SSet.{u + 1}) ⟶ (SSet.alongDiagram d Q).left)
        (SSet.const star) (SSet.alongDiagram d Q).hom
        (𝟙 (nerve squareShape.{u})) :=
      ⟨(SSet.const_comp _ _).trans ((congrArg SSet.const hc).trans
        (Category.comp_id _).symm)⟩
    let b : Over.mk d ⟶ V := Over.homMk (sq.lift ≫ F) (by
      rw [Category.assoc, hF]
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ d) sq.fac_right).trans (Category.id_comp d)))
    have hbt : sq.lift.app _ star = w := by
      have h := congrArg SSet.yonedaEquiv sq.fac_left
      rwa [SSet.const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h
    have hb : ∀ j, b.left.app _ (D.app _ j) ∈ Tr := fun j => by
      obtain ⟨⟨o⟩, rfl⟩ := ComposableArrows.mk₀_surjective j
      let a : Edge star (D.app _ (ComposableArrows.mk₀ (AsSmall.up.obj o))) :=
        (nerve.edgeMk (AsSmall.up.map (WithInitial.starInitial.to (WithInitial.of o)) :
          (AsSmall.up.obj WithInitial.star : squareShape.{u}) ⟶
            AsSmall.up.obj (WithInitial.of o))).ofEq rfl
          (nerveMap_app_mk₀ (shapeIncl.{u} WalkingCospan) (AsSmall.up.obj o)).symm
      exact hfeet _ (SSet.componentPoints_forward hQd ((a.map sq.lift).ofEq hbt rfl) hw) _
        (ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_right (op ⦋0⦌)) _)
    exact hbt ▸ htriv b hb star

end DerivedGeometry

end
