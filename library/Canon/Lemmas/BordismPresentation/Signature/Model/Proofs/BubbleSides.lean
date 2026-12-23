/-
The maps to the circle on the middle of a bubble which extend to its two sides.
-/
import Canon.Lemmas.BordismPresentation.Model.LegTwists
import Canon.Lemmas.BordismPresentation.Signature.Forget.StructureCells
import Canon.Lemmas.BordismPresentation.Signature.Model.BubbleMiddle
import Canon.Lemmas.BordismPresentation.Signature.Model.CofoldValues
import Canon.Lemmas.BordismPresentation.Signature.Model.OffPiece
import Canon.Lemmas.BordismPresentation.Signature.Model.Proofs.BubbleCells

/-!
# The two sides of a bubble

In good data forwarded to an input of the circle, let the cells on the legs of a bubble be
forwarded to mapping cylinders which turn the legs `i` and `j` times.  The winding map of the
pair of pants gives a map `q` on the closed-up surface of the middle `Δ ≫ m` which extends
outside the piece of the middle in every representative of `ε†`, and a map `q'` which does in
every representative of the rest of the bubble.  The class of `q'` exceeds that of `q` by `i + j`
times that of a map `a` over the bounding 3-manifold, and `a` cup `q` takes the value `1`.

## Main results

* `BordismPresentation.Signature.exists_bubble_sides`.
-/

open CategoryTheory Bicategory Bordism BordismB BordismB.CSig
open Set Function AlgebraicTopology
open Manifold (halfLineMk IsFundamentalCycle)
open scoped Manifold ContDiff Topology CategoryTheory.Prod
open BordismPresentation.Model BordismPresentation.SignatureLayer
open BordismB.PlanarBalance
open Oriented Oriented.CobBicat

noncomputable section

namespace BordismB.MonoidalCells

open BordismB.TwoBordism (Class)

variable {m : ℕ} {M : SymMonBicat.{1, 1, 1}} {obj : M.carrier → ClosedOrientedManifold m}
  {hom : ∀ {a b : M.carrier}, (a ⟶ b) → BordismB (obj a) (obj b)}
  {hom₂ : ∀ {a b : M.carrier} {f g : a ⟶ b}, (f ⟶ g) → TwoBordism.Class (hom f) (hom g)}
  {K : MonoidalCells m M obj hom hom₂} {a b : M.carrier} {X Y : (BordismBicat m).carrier}
  {hx : obj a = X} {hy : obj b = Y} {f g : a ⟶ b} {f' g' : X ⟶ Y}

/-- A map on a shape of the forward image of a cell gives one on every bordism of the class of
the cell, with the values on the source and target read through the comparisons. -/
theorem exists_map_of_forwards {i : K.bord hx hy f ≅ f'} {j : K.bord hx hy g ≅ g'}
    {φ : CollarDiffeo (K.bord hx hy f) f'} {χ : CollarDiffeo (K.bord hx hy g) g'}
    (hi : i.hom = Class.ofDiffeo φ) (hj : j.hom = Class.ofDiffeo χ) {η : f ⟶ g} {η' : f' ⟶ g'}
    (h : K.Forwards hx hy i j η η') {Q : CellShape (M := X.as) (N := Y.as) f' g'}
    (hQ : HasShape η' Q) {T : Type}
    [TopologicalSpace T] (w : @ContinuousMap Q.carrier T Q.topologicalSpace _) {c : T}
    (hwi : ∀ x, w (Q.inSide x) = c)
    (hwo : ∀ x, w (Q.outSide x) = c) {W : TwoBordism (hom f) (hom g)}
    (hW : Class.mk W = hom₂ η) :
    ∃ u : C(W.carrier, T),
      (∀ p, u (W.sourceCollar (halfLineMk 0, p)) =
        w (Q.src (φ.toDiffeomorph (K.bordEquiv hx hy f p)))) ∧
      (∀ p, u (W.targetCollar (halfLineMk 0, p)) =
        w (Q.tgt (χ.toDiffeomorph (K.bordEquiv hx hy g p)))) ∧
      (∀ x, u (W.inCollar (halfLineMk 0, (cylinderDiffeomorph (obj a)).symm x)) = c) ∧
      ∀ x, u (W.outCollar (halfLineMk 0, (cylinderDiffeomorph (obj b)).symm x)) = c := by
  have e : K.forget hx hy η = i.hom ≫ η' ≫ j.inv := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact h
  rw [hi, inv_eq_ofDiffeo j χ hj] at e
  subst hx hy
  obtain ⟨u, u₁, u₂, u₃, u₄⟩ :=
    exists_map_of_hasShape ((hQ.vcomp_ofDiffeo χ.symm).ofDiffeo_vcomp φ) (hW.trans e) w
  exact ⟨u, u₁, u₂, fun x => (u₃ x).trans (hwi x), fun x => (u₄ x).trans (hwo x)⟩

/-- The map of the points under a comparison: an orientation preserving diffeomorphism which
respects the ends. -/
theorem exists_bord_diffeo {X Y : ClosedOrientedManifold m} {hx : obj a = X} {hy : obj b = Y}
    {f' : BordismB X Y} (φ : CollarDiffeo (K.bord hx hy f) f') :
    ∃ e : (hom f).carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ f'.carrier,
      (hom f).orientation.Preserves f'.orientation e ∧
      (∀ p, e p = φ.toDiffeomorph (K.bordEquiv hx hy f p)) ∧
      (∀ y, e ((hom f).inEnd y) =
        BordismB.inEnd f' (cast (congrArg ClosedOrientedManifold.carrier hx) y)) ∧
      ∀ y, e ((hom f).outEnd y) =
        BordismB.outEnd f' (cast (congrArg ClosedOrientedManifold.carrier hy) y) := by
  subst hx hy
  obtain ⟨s, hs, hin⟩ := φ.inCollar
  obtain ⟨s', hs', hout⟩ := φ.outCollar
  exact ⟨φ.toDiffeomorph, φ.preserves, fun p => rfl,
    fun y => hin (halfLineMk 0, y) (Unoriented.BordismB.TwoBordism.halfLineMk_zero_lt hs y),
    fun y => hout (halfLineMk 0, y) (Unoriented.BordismB.TwoBordism.halfLineMk_zero_lt hs' y)⟩

end BordismB.MonoidalCells

namespace BordismPresentation.Signature

open BordismB.TwoBordism (Class)

/-- The indicator of the second summand, halved, on the bounding surface of a disjoint union. -/
theorem exists_side_function {A B C : Obj} {s₁ : A.bounding.carrier → C.bounding.carrier}
    {s₂ : B.bounding.carrier → C.bounding.carrier} (h : A.IsDisjointUnion B C s₁ s₂)
    (hA : A.manifold = circle) (hB : B.manifold = circle)
    (hC : C.manifold = circle.sum circle) :
    ∃ χ : C(C.bounding.carrier, ℝ), (∀ p, χ p = 0 ∨ χ p = 1 / 2) ∧
      ∀ y, χ (C.bounding.outEnd y) = Sum.elim (fun _ => 0) (fun _ => 1 / 2)
        (cast (congrArg ClosedOrientedManifold.carrier hC) y : Circle ⊕ Circle) := by
  classical
  obtain ⟨⟨-, hc, ⟨l₁, -⟩, l₂, -⟩, ι₁, ι₂, e₁, e₂, o₁, o₂⟩ := h
  have hcl : IsClopen (range s₂) := ⟨isOpen_compl_iff.1 (by
    rw [show (range s₂)ᶜ = range s₁ from hc.symm.compl_eq]
    exact l₁.isLocalHomeomorph.isOpenMap.isOpen_range), l₂.isLocalHomeomorph.isOpenMap.isOpen_range⟩
  refine ⟨⟨(range s₂).piecewise (fun _ => (1 / 2 : ℝ)) fun _ => 0, continuous_const.piecewise
    (by simp [hcl.frontier_eq]) continuous_const⟩, fun p => ?_, fun y => ?_⟩
  · rw [ContinuousMap.coe_mk, piecewise]
    split_ifs
    exacts [Or.inr rfl, Or.inl rfl]
  have key : ∀ {MA MB MC : ClosedOrientedManifold 1} (hA : MA = circle) (hB : MB = circle)
      (hC : MC = circle.sum circle) {i₁ : MA.carrier → MC.carrier} {i₂ : MB.carrier → MC.carrier},
      HEq i₁ (Sum.inl : MA.carrier → MA.carrier ⊕ MB.carrier) →
      HEq i₂ (Sum.inr : MB.carrier → MA.carrier ⊕ MB.carrier) → ∀ z : MC.carrier,
      (∃ v, z = i₁ v ∧ ∃ w, (cast (congrArg ClosedOrientedManifold.carrier hC) z :
        Circle ⊕ Circle) = Sum.inl w) ∨
      ∃ v, z = i₂ v ∧ ∃ w, (cast (congrArg ClosedOrientedManifold.carrier hC) z :
        Circle ⊕ Circle) = Sum.inr w := by
    intro MA MB MC hA hB hC i₁ i₂ h₁ h₂ z
    subst hA hB hC
    obtain rfl := eq_of_heq h₁
    obtain rfl := eq_of_heq h₂
    rcases z with v | v
    exacts [Or.inl ⟨v, rfl, v, rfl⟩, Or.inr ⟨v, rfl, v, rfl⟩]
  rcases key hA hB hC e₁ e₂ y with ⟨v, rfl, w, hw⟩ | ⟨v, rfl, w, hw⟩
  · rw [hw, ContinuousMap.coe_mk, Sum.elim_inl,
      show C.bounding.outEnd (ι₁ v) = s₁ _ from o₁ _ v]
    exact piecewise_eq_of_notMem _ _ _ (hc.disjoint.notMem_of_mem_left ⟨_, rfl⟩)
  · rw [hw, ContinuousMap.coe_mk, Sum.elim_inr,
      show C.bounding.outEnd (ι₂ v) = s₂ _ from o₂ _ v]
    exact piecewise_eq_of_mem _ _ _ ⟨_, rfl⟩

variable {B : ComponentwiseSignatureBordismBicategory} {D : ModularObjectData B.toSymMonBicat}
  {I : BuildInput} {hx : (B.obj D.obj).manifold = circleObj}
  {em : B.cells.bord (B.cells.obj_tensor_eq hx hx) hx D.mul ≅ I.data.mul}
  {ec : B.cells.bord hx (B.cells.obj_tensor_eq hx hx) D.comul ≅ I.data.comul}
  {eu : B.cells.bord B.cells.obj_unit_eq hx D.unit ≅ I.data.unit}
  {ee : B.cells.bord hx B.cells.obj_unit_eq D.counit ≅ I.data.counit}

/-- The part of a bubble after `ε†` is forwarded to that of the input. -/
theorem forwards_bubbleTail (F : ForwardsData B.cells D I hx em ec eu ee)
    {x y : 𝟙 D.obj ⟶ 𝟙 D.obj} {x' y' : 𝟙 I.data.obj ⟶ 𝟙 I.data.obj}
    (hxf : B.cells.Forwards hx hx (B.cells.idIso hx) (B.cells.idIso hx) x x')
    (hyf : B.cells.Forwards hx hx (B.cells.idIso hx) (B.cells.idIso hx) y y') :
    B.cells.Forwards hx hx (B.cells.compCmp ec em) (B.cells.idIso hx) (bubbleTail D x y)
      (bubbleTail I.data x' y') := by
  have hT := B.cells.forwards_tensorIdIso hx hx
  have hl := MonoidalCells.Forwards.leftUnitor (K := B.cells) em
  exact ((hl.inv.comp (((hT.inv.comp ((hxf.tensor hyf).comp hT)).whiskerRight em).comp
    hl)).whiskerLeft ec).comp F.epsilon

/-- The part of a bubble of the input after `ε†`, for mapping cylinders on the legs. -/
theorem bubbleTail_ofDiffeo (I : BuildInput)
    (px py : CollarDiffeo (BordismB.cylinder circle) (BordismB.cylinder circle)) :
    bubbleTail I.data (Class.ofDiffeo px) (Class.ofDiffeo py) =
      Class.ofDiffeo (glueDiffeo (CollarDiffeo.refl (BordismB.reverse I.mul))
        (legsDiffeo (M := circle) (M' := circle) (N := circle) I.mul px py)) ≫ I.epsilon := by
  have h := legs_eq_ofDiffeo (X := circleObj) (X' := circleObj) (Y := circleObj) I.mul px py
  refine congrArg (· ≫ I.epsilon) (Eq.trans (congrArg (I.data.comul ◁ ·) (Eq.trans ?_ h))
    (CobBicat.mapCyl_whiskerLeft (X := circleObj) (Y := CobBicat.sum circleObj circleObj)
      (Z := circleObj) I.data.comul
      (legsDiffeo (M := circle) (M' := circle) (N := circle) I.mul px py)))
  simp only [comp_whiskerRight, Category.assoc]
  rfl

/-- **The two sides of a bubble.** -/
theorem exists_bubble_sides (F : ForwardsData B.cells D I hx em ec eu ee) (hI : I.IsCircleInput)
    {φm : CollarDiffeo (B.cells.bord (B.cells.obj_tensor_eq hx hx) hx D.mul) I.data.mul}
    (hm : em.hom = Class.ofDiffeo φm)
    {φc : CollarDiffeo (B.cells.bord hx (B.cells.obj_tensor_eq hx hx) D.comul) I.data.comul}
    (hc : ec.hom = Class.ofDiffeo φc)
    {G : ℝ → ℝ} (hG : Continuous G) {ρ : ℝ} (hρ : 1 / 12 ≤ ρ) (hG₀ : ∀ r ≤ ρ, G r = 0)
    (hG₁ : ∀ r, legRadius 1 ≤ r → G r = 1) {i j : ℤ}
    {px py : CollarDiffeo (BordismB.cylinder circle) (BordismB.cylinder circle)}
    (hpx : ∀ (u : Icc (0 : ℝ) 1) (w : Circle), px ((cylinderDiffeomorph circle).symm (u, w)) =
      (cylinderDiffeomorph circle).symm
        (u, Circle.exp (2 * Real.pi * i * G (legRadius u)) * w))
    (hpy : ∀ (u : Icc (0 : ℝ) 1) (w : Circle), py ((cylinderDiffeomorph circle).symm (u, w)) =
      (cylinderDiffeomorph circle).symm
        (u, Circle.exp (2 * Real.pi * j * G (legRadius u)) * w))
    {x y : 𝟙 D.obj ⟶ 𝟙 D.obj}
    (hxf : B.cells.Forwards hx hx (B.cells.idIso hx) (B.cells.idIso hx) x (Class.ofDiffeo px))
    (hyf : B.cells.Forwards hx hx (B.cells.idIso hx) (B.cells.idIso hx) y (Class.ofDiffeo py)) :
    ∃ q q' a : C((B.hom (D.comul ≫ D.mul)).closed.carrier, UnitAddCircle),
      circleClass q' = circleClass ((1 : ℤ) • q + (i + j) • a) ∧
      circleClass a ∈ LinearMap.range
        (singularCohomologyB.map ℝ ℝ 1 (boundaryMap (B.hom (D.comul ≫ D.mul)))) ∧
      (∀ {σ : singularChain (B.hom (D.comul ≫ D.mul)).closed.carrier 2},
        IsFundamentalCycle (B.hom (D.comul ≫ D.mul)).closed.orientation σ →
        singularChainBoundary (B.hom (D.comul ≫ D.mul)).closed.carrier 2 σ = 0 →
        ∀ {C : LinearMap.BilinForm ℝ
          (singularCohomologyB ℝ (B.hom (D.comul ≫ D.mul)).closed.carrier ℝ 1)},
          (∀ φ ψ : singularCocyclesB ℝ (B.hom (D.comul ≫ D.mul)).closed.carrier ℝ 1,
            C (Submodule.Quotient.mk φ) (Submodule.Quotient.mk ψ) =
              Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 1 1 φ.1 ψ.1) σ) →
          C (circleClass a) (circleClass q) = 1) ∧
      (∀ X : TwoHom (B.hom (𝟙 D.obj)) (B.hom (D.comul ≫ D.mul)),
        TwoClass.mk X = B.hom₂ D.epsilonDagger →
        ∃ H : C(↥(closure (range X.inclTarget)ᶜ), UnitAddCircle), ∀ p hp,
          H ⟨X.inclTarget ((B.hom (D.comul ≫ D.mul)).boundaryIncl p), hp⟩ = q p) ∧
      ∀ X : TwoHom (B.hom (D.comul ≫ D.mul)) (B.hom (𝟙 D.obj)),
        TwoClass.mk X = B.hom₂ (bubbleTail D x y) →
        ∃ H : C(↥(closure (range X.inclSource)ᶜ), UnitAddCircle), ∀ p hp,
          H ⟨X.inclSource ((B.hom (D.comul ≫ D.mul)).boundaryIncl p), hp⟩ = q' p := by
  obtain ⟨ι, κ, ⟨-, -, W, ι₀, hW, hWW, hιι⟩, -⟩ := hI.circleCells
  obtain rfl := eq_of_heq hWW
  obtain rfl := eq_of_heq hιι
  obtain ⟨Q, qW, hQ, hqW⟩ := hI.epsilon
  let W' : BordismB (circle.sum circle) circle := I.mul
  obtain ⟨e, hep, he, hei, heo⟩ := MonoidalCells.exists_bord_diffeo (f' := W') φm
  obtain ⟨r, -, hr, hri, hro⟩ := MonoidalCells.exists_bord_diffeo (f' := W'.reverse) φc
  have hxx : (B.obj (B.toSymMonBicat.monoidal.tensorObj D.obj D.obj)).manifold =
      circle.sum circle := B.cells.obj_tensor_eq hx hx
  obtain ⟨χ, hχ, hχπ⟩ := exists_side_function (B.obj_tensor D.obj D.obj) hx hx hxx
  let Lg := legsDiffeo W' px py
  obtain ⟨u, hu, q, q', a, ⟨qI, qO, qR, qP⟩, ⟨q'I, q'O, q'R, q'P⟩, hqq, ha, hval⟩ :=
    exists_middle_classes (W := W') (B.bicategoryCells.isGluing D.comul D.mul) hW hG
      (hG₀ _ hρ) (fun s hs => hG₁ s (le_trans legRadius_one_mem.2.le hs)) (-i) (-j) e hep
      (⟨r, r.continuous⟩ : C((B.hom D.comul).bordism.carrier, W'.carrier))
      (fun z => (cast (congrArg ClosedOrientedManifold.carrier hxx) z :
        Circle ⊕ Circle))
      hei (fun z => ⟨_, heo z⟩) (fun z => ⟨_, hri z⟩) hro χ hχ hχπ
      (⟨Lg.toDiffeomorph, Lg.toDiffeomorph.continuous⟩ : C(W'.carrier, W'.carrier))
      (fun p => by
        refine (legsDiffeo_eq_radialTurn hW hG₁ hpx hpy p).trans ?_
        push_cast
        ring_nf)
  refine ⟨q, q', a, by simpa using hqq, ha, hval, fun X hX => ?_, fun X hX => ?_⟩
  all_goals
    obtain ⟨w, wL, wR, wT, wI, wO⟩ := exists_map_of_cofold hqW u (c := (0 : UnitAddCircle)) hu
    obtain ⟨Φ, hΦ, Φl, Φr⟩ := B.cells.exists_compCmp_ofDiffeo hc hm
    obtain ⟨Φ₁, hΦ₁, -, -⟩ := B.cells.exists_idIso_ofDiffeo hx
  · have hS : HasShape (classTimeReverse (Class.mk Q)) (shapeOf Q).reverse :=
      HasShape.timeReverse ⟨Q, rfl, isShapeOf_shapeOf Q⟩
    have hF : B.cells.Forwards hx hx (B.cells.idIso hx) (B.cells.compCmp ec em) D.epsilonDagger
        (classTimeReverse (Class.mk Q)) := hQ ▸ F.epsilonDagger
    obtain ⟨v, vS, vT, vI, vO⟩ := MonoidalCells.exists_map_of_forwards hΦ₁ hΦ hF hS w
      (c := (0 : UnitAddCircle)) (fun z => wI _) (fun z => wO _) (W := X.bordism)
      (congrArg TwoClass.bordismClass hX)
    refine X.exists_map_off_target v 0 (fun p => (vS p).trans (wT _)) vI vO q qI qO fun p => ?_
    rcases (B.cells.isGluing D.comul D.mul).exists_eq p with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · refine (qR p).trans (Eq.symm ((vT _).trans ?_))
      exact (congrArg (fun t => w ((shapeOf Q).src t)) (Φl p)).trans
        ((wL _).trans (congrArg u (hr p).symm))
    · refine (qP p).trans (Eq.symm ((vT _).trans ?_))
      exact (congrArg (fun t => w ((shapeOf Q).src t)) (Φr p)).trans
        ((wR _).trans (congrArg u (he p).symm))
  · have hS : HasShape (Class.vcomp (Class.ofDiffeo
        (glueDiffeo (CollarDiffeo.refl (BordismB.reverse I.mul)) Lg)) (Class.mk Q))
        ((shapeOf Q).relabelSrc (glueDiffeo (CollarDiffeo.refl (BordismB.reverse I.mul)) Lg)) :=
      HasShape.ofDiffeo_vcomp ⟨Q, rfl, isShapeOf_shapeOf Q⟩ _
    have hF : B.cells.Forwards hx hx (B.cells.compCmp ec em) (B.cells.idIso hx)
        (bubbleTail D x y) (Class.vcomp (Class.ofDiffeo
          (glueDiffeo (CollarDiffeo.refl (BordismB.reverse I.mul)) Lg)) (Class.mk Q)) :=
      ((forwards_bubbleTail F hxf hyf).trans
        (congrArg (fun t => CategoryStruct.comp _ t)
        ((bubbleTail_ofDiffeo I px py).trans
          (congrArg (fun t => CategoryStruct.comp _ t) hQ.symm))) :)
    obtain ⟨v, vS, vT, vI, vO⟩ := MonoidalCells.exists_map_of_forwards hΦ hΦ₁ hF hS w
      (c := (0 : UnitAddCircle)) wI wO (W := X.bordism) (congrArg TwoClass.bordismClass hX)
    refine X.exists_map_off_source v 0 (fun p => (vT p).trans (wT _)) vI vO q' q'I q'O fun p => ?_
    rcases (B.cells.isGluing D.comul D.mul).exists_eq p with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · refine (q'R p).trans (Eq.symm ((vS _).trans ?_))
      exact (congrArg (fun t => w ((shapeOf Q).src t))
        ((congrArg (glueDiffeo (CollarDiffeo.refl W'.reverse) Lg) (Φl p)).trans
          (glueDiffeo_glueL _ _ _))).trans ((wL _).trans (congrArg u (hr p).symm))
    · refine (q'P p).trans (Eq.symm ((vS _).trans ?_))
      exact (congrArg (fun t => w ((shapeOf Q).src t))
        ((congrArg (glueDiffeo (CollarDiffeo.refl W'.reverse) Lg) (Φr p)).trans
          (glueDiffeo_glueR _ _ _))).trans
        ((wR _).trans (congrArg (fun t => u (Lg t)) (he p).symm))

end BordismPresentation.Signature
