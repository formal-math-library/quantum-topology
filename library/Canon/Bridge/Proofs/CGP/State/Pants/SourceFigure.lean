/-
The figure of the pants on the turned and recoloured net.
-/
import Canon.Bridge.Proofs.CGP.State.Reading
import Canon.Bridge.Proofs.CGP.State.Pants.Image
import Canon.Bridge.Proofs.CGP.State.Pants.RowRelabelling
import Canon.Bridge.Proofs.CGP.State.Recolour.SigmaCoupon
import Canon.Bridge.Proofs.CGP.State.Reflect.Cobordism
import Canon.Lemmas.Skein.BallSign
import Canon.Other.Proofs.Lemmas.Manifold.GraphSplitting.Blend
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsNetGraph

/-!
# The figure of the pants after the move and the mirror

A point of the figure of the pants goes to a point of the turned recoloured
net of the image, with the same colour and direction, and at every such point a band on the side
of the drawn normal and the band of the net lie on one side of the velocity, so that segments join
them.

## Main definitions

* `CGP.PantsMoves.turnedNet`: the turned recoloured net.

## Main results

* `CGP.PantsMoves.linearIndependent_segment_left`: bands on the side of a normal seen from the
  left are joined to the left by segments that avoid the velocity.
* `CGP.PantsMoves.exists_curve_turnedNet`, `CGP.PantsMoves.velocity_turnedNet`,
  `CGP.PantsMoves.linearIndependent_segment_turnedNet`: the comparison over the figure.
-/

noncomputable section

open Set Function Complex
open scoped Manifold ContDiff
open Canon (collarModel differential slicePoint EmbeddedRibbonGraph)
open Canon.RoundPants (slots slot slotPort netBand netGraph endpoint label colour domain bordism
  source target)
open QuantumGroup.UnrolledSl2 (WeightModuleB sigmaModule typicalModule)
open Knot (coords3 coords3_apply)
open Skein (ofCoords3 ofCoords3_apply)

namespace CGP.PantsMoves

/-- Three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)


/-! ### Linear algebra -/

/-- The left of a vector of the plane `y = 0`, seen from negative second coordinate. -/
def leftTurn (T : E3) : E3 := !₂[-T 2, 0, T 0]

theorem inCone_leftTurn {T ν : E3} (h : SeenFromLeft T ν) (hT : T ≠ 0) :
    InCone (coords3 T) (coords3 (leftTurn T)) (coords3 ν) := by
  obtain ⟨h1, h⟩ := h
  have hn : 0 < T 0 ^ 2 + T 2 ^ 2 := by
    by_contra hc
    push Not at hc
    have e0 : T 0 = 0 := by nlinarith [sq_nonneg (T 2)]
    have e2 : T 2 = 0 := by nlinarith [sq_nonneg (T 0)]
    exact hT (by ext i; fin_cases i <;> simp [e0, e2, h1])
  rcases h with h | ⟨h, h'⟩
  · refine Or.inl ?_
    simp only [RibbonGraphB.det3, coords3_apply, leftTurn, h1]
    simp
    nlinarith [mul_pos hn (neg_pos.2 h)]
  · refine Or.inr ⟨(T 0 ^ 2 + T 2 ^ 2) / (T 0 * ν 2 - T 2 * ν 0), div_pos hn h',
      -(T 2 * ν 2 + T 0 * ν 0) / (T 0 * ν 2 - T 2 * ν 0), ?_⟩
    simp only [coords3_apply, leftTurn, h1, h, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk,
      Prod.mk.injEq]
    refine ⟨?_, by simp, ?_⟩ <;> simp <;> field_simp <;> ring

/-- A band on the side of a normal that is seen from the left is joined to the left by segments
that avoid the velocity. -/
theorem linearIndependent_segment_left {T ν v : E3} (h : SeenFromLeft T ν)
    (hi : LinearIndependent ℝ ![T, ν]) (hv : InCone (coords3 T) (coords3 v) (coords3 ν)) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) :
    LinearIndependent ℝ ![T, (1 - u) • secondMirror v + u • leftTurn T] := by
  have hT : T ≠ 0 := hi.ne_zero 0
  have hT1 : T 1 = 0 := h.1
  have hinj : Injective (coords3 : E3 → ℝ × ℝ × ℝ) := fun a b e ↦ by
    simp only [coords3_apply, Prod.mk.injEq] at e
    ext i
    fin_cases i <;> simp [e]
  have hi' : LinearIndependent ℝ ![coords3 T, coords3 ν] := by
    refine LinearIndependent.pair_iff.2 fun a b e ↦ LinearIndependent.pair_iff.1 hi a b (hinj ?_)
    rw [map_add, map_smul, map_smul, map_zero]
    exact e
  have hs := hv.linearIndependent_segment (inCone_leftTurn h hT) hi' hu
  refine LinearIndependent.pair_iff.2 fun a b e ↦ LinearIndependent.pair_iff.1 hs a b ?_
  have e' : a • T + b • ((1 - u) • v + u • leftTurn T) = 0 := by
    have e1 : secondMirror (a • T + b • ((1 - u) • v + u • leftTurn T)) = secondMirror 0 := by
      refine Eq.trans ?_ (e.trans (by ext i; fin_cases i <;> simp [secondMirror]))
      ext i
      fin_cases i <;> simp [secondMirror, leftTurn, hT1]
    simpa [secondMirror_secondMirror] using congrArg secondMirror e1
  simpa using congrArg coords3 e'

theorem secondMirror_of_apply_one {p : E3} (h : p 1 = 0) : secondMirror p = p := by
  ext i
  fin_cases i <;> simp [secondMirror, h]

/-! ### The ribbons of the figure -/

variable {r : ℕ} [NeZero r] [r.AtLeastTwo] {k l : ℤ}

/-- The colour of an arc of the round pants in the first construction. -/
private def figureColour (r : ℕ) [NeZero r] (k l : ℤ) : Fin 6 → WeightModuleB r :=
  ![typicalModule r 0, typicalModule r 0, typicalModule r 0, sigmaModule r (k + l),
    sigmaModule r k, sigmaModule r l]

private theorem toOtherObj_figureColour {i : Fin 6} (hi : i ∈ slots k l) :
    Bridge.toOtherObj (figureColour r k l i) =
      (sigmaRecolouring r).colour (colour k l r i) := by
  fin_cases i <;> simp [figureColour, colour, Bridge.toOtherObj_typicalModule,
    sigmaRecolouring_colour_highestWeightModule, sigmaRecolouring_colour_periodicity]

/-- The parameters at which an arc has a point in the figure, read backwards. -/
private def figureRange : Fin 6 → Set ℝ :=
  ![Ioo 0 1, Ioo 0 1, Ioo 0 1, Ico 0 1, Ioc 0 1, Ioc 0 1]

private theorem figureRange_subset (i : Fin 6) : figureRange i ⊆ Icc 0 1 := by
  fin_cases i <;>
    first | exact Ioo_subset_Icc_self | exact Ico_subset_Icc_self | exact Ioc_subset_Icc_self

/-- The curves of the figure of the pants, in the order of the round pants. -/
private def figureCurve : Fin 6 → ℝ → ℝ × ℝ × ℝ :=
  ![fun s ↦ (-3 - s, 0, 0), fun s ↦ (1 - 2 * s, 0, 0), fun s ↦ (4 - s, 0, 0),
    fun s ↦ (0, 0, 3 + s),
    fun s ↦ (-2 + 3 / 2 * RibbonGraphB.smoothStep (1 / 3) (2 / 3) s, 0, 1 + s),
    fun s ↦ (2 - 3 / 2 * RibbonGraphB.smoothStep (1 / 3) (2 / 3) s, 0, 1 + s)]

omit [r.AtLeastTwo] in
private theorem mem_pantsFigure {P : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × WeightModuleB r} :
    P ∈ (pantsFigure k l (k + l) rfl).1 ↔ ∃ i ∈ slots k l,
      P ∈ planarRibbon (figureRange i) (figureCurve i) (figureColour r k l i) := by
  constructor
  · rintro (((((h | h) | h) | ⟨hk, h⟩) | ⟨hl, h⟩) | ⟨hj, h⟩)
    exacts [⟨0, (Canon.RoundPants.mem_slots k l).2 (by simp [Canon.RoundPants.legDegree]), h⟩,
      ⟨1, (Canon.RoundPants.mem_slots k l).2 (by simp [Canon.RoundPants.legDegree]), h⟩,
      ⟨2, (Canon.RoundPants.mem_slots k l).2 (by simp [Canon.RoundPants.legDegree]), h⟩,
      ⟨4, (Canon.RoundPants.mem_slots k l).2 (by simpa [Canon.RoundPants.legDegree] using hk), h⟩,
      ⟨5, (Canon.RoundPants.mem_slots k l).2 (by simpa [Canon.RoundPants.legDegree] using hl), h⟩,
      ⟨3, (Canon.RoundPants.mem_slots k l).2 (by simpa [Canon.RoundPants.legDegree] using hj), h⟩]
  · rintro ⟨i, hi, h⟩
    rw [Canon.RoundPants.mem_slots] at hi
    fin_cases i
    exacts [.inl (.inl (.inl (.inl (.inl h)))), .inl (.inl (.inl (.inl (.inr h)))),
      .inl (.inl (.inl (.inr h))), .inr ⟨hi, h⟩, .inl (.inl (.inr ⟨hi, h⟩)), .inl (.inr ⟨hi, h⟩)]

omit [NeZero r] [r.AtLeastTwo] in
private theorem ofCoords3_figureCurve (i : Fin 6) (s : ℝ) :
    ofCoords3 (figureCurve i s) = sourceArc i (1 - s) := by
  rw [ofCoords3_apply]
  fin_cases i <;> ext m <;> fin_cases m <;> simp [figureCurve, sourceArc] <;> ring

omit [NeZero r] [r.AtLeastTwo] in
private theorem ofCoords3_deriv_figureCurve (i : Fin 6) (s : ℝ) :
    ofCoords3 (deriv (figureCurve i) s) = -deriv (sourceArc i) (1 - s) := by
  have hd : ContDiff ℝ ∞ (figureCurve i) := by
    have := RibbonGraphB.contDiff_smoothStep 3⁻¹ (2 / 3)
    fin_cases i <;> simp [figureCurve] <;> fun_prop
  have h1 := ofCoords3.hasFDerivAt.comp_hasDerivAt s (hd.differentiable (by simp) s).hasDerivAt
  have h2 := (hasDerivAt_sourceArc i (1 - s)).scomp s ((hasDerivAt_id' s).const_sub 1)
  rw [show ofCoords3 ∘ figureCurve i = sourceArc i ∘ fun u ↦ 1 - u from
    funext fun u ↦ ofCoords3_figureCurve i u] at h1
  simpa using h1.unique h2

omit [NeZero r] [r.AtLeastTwo] in
private theorem mem_figureRange {j : Fin (slots k l).length} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h : t ∈ Ioo (0 : ℝ) 1 ∨ ∃ b : Fin 2, t = 1 - ((b : ℕ) : ℝ) ∧
      slotPort (slot k l j) = some b) : t ∈ figureRange (slot k l j) := by
  rcases h with h | ⟨b, rfl, hb⟩
  · generalize slot k l j = i
    fin_cases i <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩
  · revert hb
    generalize slot k l j = i
    intro hb
    fin_cases i <;> fin_cases b <;> simp [slotPort] at hb <;> simp [figureRange]

/-! ### The maps in space -/

/-- The differential of the move, in coordinates, has positive determinant. -/
private theorem det3_move {F : E3 ≃ₘ[ℝ] E3} (hF : IsPantsMove F) (x : E3) :
    0 < RibbonGraphB.det3 (coords3 (fderiv ℝ F x (ofCoords3 (1, 0, 0))))
      (coords3 (fderiv ℝ F x (ofCoords3 (0, 1, 0))))
      (coords3 (fderiv ℝ F x (ofCoords3 (0, 0, 1)))) := by
  have h := Canon.GraphSplitting.preservesOrientationAt_iff_det_pos.1 (hF.positive x)
  rw [← Skein.det3_coords3_eq_det] at h
  refine lt_of_lt_of_eq h ?_
  simp only [GaussLinking.det3, RibbonGraphB.det3]

variable {M : DecoratedCobordism ((sphere r k).sum (sphere r l)) (sphere r (k + l))}
  {W : Canon.DecoratedCobordism ((sphere r k).sum (sphere r l)).toOther
    (sphere r (k + l)).toOther}
  {J : M.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), collarModel 2⟯ W.Carrier}
  {ι : M.toBordismB.carrier → ℝ × ℝ × ℝ}

omit [r.AtLeastTwo] in
/-- The velocity, a band and the drawn normal at a point, in space. -/
private theorem inCone_image (hι : IsSpaceModel M.toBordismB ι pantsRegion)
    {x : M.toBordismB.carrier} {T v ν : EuclideanSpace ℝ (Fin (2 + 1))}
    (h : BandAt M.toBordismB.orientation x T v ν) :
    InCone (mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ι x T)
      (mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ι x v)
      (mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ι x ν) := by
  obtain ⟨φ, q, T₀, v₀, ν₀, rfl, hφ, hφo, rfl, rfl, rfl, hc⟩ := h
  have hd : MDifferentiableAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ι (φ q) :=
    (hι.1 (φ q)).mdifferentiableAt (by simp)
  obtain ⟨A, hA, hAd⟩ := exists_positive_change
    ((hι.2.2.2 (φ q)).comp hφo hd hφ)
    ((Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ)
      RibbonGraphB.spaceOrientation).preservesAt_id (ι (φ q))) rfl
  have e : ∀ w, A w = mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ι (φ q)
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ q w) := fun w ↦ by
    have := hAd w
    rw [mfderiv_id, mfderiv_comp q hd hφ] at this
    exact this
  have := hc.map A hA
  rwa [e, e, e] at this

variable {F : E3 ≃ₘ[ℝ] E3}
  {φ : W.Carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ domain.Space}

/-- The differential of the map into the round pants. -/
private theorem differential_val_map (hι : IsSpaceModel M.toBordismB ι pantsRegion)
    (hφ : ∀ x, domain.val (φ (J x)) = secondMirror (F (ofCoords3 (ι x))))
    (x : M.toBordismB.carrier) (v : EuclideanSpace ℝ (Fin (2 + 1))) :
    differential (collarModel 2) (𝓡 3) domain.val (φ (J x))
        (mfderiv (collarModel 2) (collarModel 2) φ (J x)
          (mfderiv (𝓡∂ (2 + 1)) (collarModel 2) J x v)) =
      secondMirror (fderiv ℝ F (ofCoords3 (ι x))
        (ofCoords3 (mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ι x v))) := by
  let L : E3 →L[ℝ] E3 := secondMirrorIsometry.toContinuousLinearEquiv
  have hL : ∀ p, L p = secondMirror p := fun p ↦ congrFun coe_secondMirrorIsometry p
  have hG : ∀ q, HasFDerivAt (fun z ↦ secondMirror (F (ofCoords3 z)))
      (L.comp ((fderiv ℝ F (ofCoords3 q)).comp ofCoords3)) q := fun q ↦ by
    have h := L.hasFDerivAt.comp q (((F.contMDiff.contDiff.differentiable (by simp))
      (ofCoords3 q)).hasFDerivAt.comp q ofCoords3.hasFDerivAt)
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ (hL _).symm)
  have h1 := mfderiv_comp x ((domain.contMDiff_val _).mdifferentiableAt (by simp))
    ((φ.contMDiff.comp J.contMDiff x).mdifferentiableAt (by simp))
  have h2 := mfderiv_comp x (hG (ι x)).differentiableAt.mdifferentiableAt
    ((hι.1 x).mdifferentiableAt (by simp))
  rw [show domain.val ∘ φ ∘ J = (fun z ↦ secondMirror (F (ofCoords3 z))) ∘ ι from funext hφ,
    h2, mfderiv_comp x (φ.mdifferentiable (by simp) _) (J.mdifferentiable (by simp) x)] at h1
  have h3 := (DFunLike.congr_fun h1 v).symm
  refine h3.trans ?_
  rw [mfderiv_eq_fderiv, (hG (ι x)).fderiv]
  exact hL _

/-- The turned net, recoloured. -/
abbrev turnedNet (hF : IsPantsMove F)
    (hpos : ∀ i b p, endpoint k l r (i, b) = Sum.inl ⟨0, p⟩ →
      imagePlace k l (slot k l i) = (label k l r).portPoint p) :
    EmbeddedRibbonGraph (Canon.UnrolledWeightModule r)
      (Canon.CouponColour (Canon.UnrolledWeightModule r)) (collarModel 2) domain.Space :=
  (netGraph (r := r) (hF.isPlaneNet k l) (imageSquare_mem_slice k l)
    hpos).turnAround.recolourAlong (sigmaRecolouring r)

variable (hF : IsPantsMove F)
  {hpos : ∀ i b p, endpoint k l r (i, b) = Sum.inl ⟨0, p⟩ →
    imagePlace k l (slot k l i) = (label k l r).portPoint p}

omit [NeZero r] in
/-- A strand of a turned recoloured graph, seen through a map. -/
private theorem strand_turned (θ : Canon.UnrolledWeightModule.Recolouring r)
    {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) Y]
    [IsManifold (collarModel 2) ∞ Y]
    (T : EmbeddedRibbonGraph (Canon.UnrolledWeightModule r)
      (Canon.CouponColour (Canon.UnrolledWeightModule r)) (collarModel 2) Y)
    (j : Fin T.numEdges) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (T.turnAround.recolourAlong θ).curve (.inr j) t = T.curve (.inr j) (1 - t) ∧
      (∀ g : Y → E3, differential (collarModel 2) (𝓡 3) g
          ((T.turnAround.recolourAlong θ).curve (.inr j) t)
          ((T.turnAround.recolourAlong θ).velocity (.inr j) t) =
        -differential (collarModel 2) (𝓡 3) g (T.curve (.inr j) (1 - t))
          (T.velocity (.inr j) (1 - t))) ∧
      ∀ g : Y → E3, differential (collarModel 2) (𝓡 3) g
          ((T.turnAround.recolourAlong θ).curve (.inr j) t)
          ((T.turnAround.recolourAlong θ).band (.inr j) t).2 =
        -differential (collarModel 2) (𝓡 3) g (T.curve (.inr j) (1 - t))
          (T.band (.inr j) (1 - t)).2 := by
  refine ⟨rfl, fun g ↦ ?_, fun g ↦ map_neg _ _⟩
  show differential (collarModel 2) (𝓡 3) g (T.edge j (1 - t)).proj
    (mfderivWithin 𝓘(ℝ) (collarModel 2) (fun u ↦ (T.edge j (1 - u)).proj) (Icc 0 1) t (1 : ℝ)) = _
  rw [T.mfderivWithin_edge_one_sub j ht]
  exact map_neg _ _

omit [NeZero r] in
/-- A point of a ribbon of the figure, on the turned net. -/
private theorem turnedNet_spec (j : Fin (slots k l).length) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    domain.val ((turnedNet hF hpos).curve (.inr j) t) = F (sourceArc (slot k l j) (1 - t)) ∧
      differential (collarModel 2) (𝓡 3) domain.val ((turnedNet hF hpos).curve (.inr j) t)
          ((turnedNet hF hpos).velocity (.inr j) t) =
        -fderiv ℝ F (sourceArc (slot k l j) (1 - t))
          (deriv (sourceArc (slot k l j)) (1 - t)) ∧
      differential (collarModel 2) (𝓡 3) domain.val ((turnedNet hF hpos).curve (.inr j) t)
          ((turnedNet hF hpos).band (.inr j) t).2 =
        leftTurn (-fderiv ℝ F (sourceArc (slot k l j) (1 - t))
          (deriv (sourceArc (slot k l j)) (1 - t))) := by
  have hN := hF.isPlaneNet k l
  have ht' : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hd := hF.slicePoint_deriv_imageArc (slot k l j) ht'
  obtain ⟨hc, hv, hb⟩ := strand_turned (sigmaRecolouring r)
    (netGraph (r := r) hN (imageSquare_mem_slice k l) hpos) j ht
  refine ⟨?_, ?_, ?_⟩
  · rw [hc]
    exact (Canon.RoundPants.val_netBand hN j ht').trans (hF.slicePoint_imageArc _ ht')
  · refine (hv domain.val).trans (congrArg Neg.neg ?_)
    exact (Canon.RoundPants.differential_val_velocity_netBand hN j ht').trans hd
  · refine (hb domain.val).trans ?_
    rw [← hd]
    refine (congrArg Neg.neg (Canon.RoundPants.differential_val_netBand hN j ht')).trans ?_
    ext m
    fin_cases m <;> simp [leftTurn, Canon.slicePoint]

/-- A point of the figure of the pants is a point of an arc, read backwards. -/
private theorem exists_slot_of_mem_figure (hfig : M.graph.figure.image ι = pantsFigure k l (k + l) rfl)
    {z} (hz : z ∈ M.graph.figure.1) :
    ∃ (j : Fin (slots k l).length), ∃ s ∈ Icc (0 : ℝ) 1,
      ofCoords3 (ι z.1) = sourceArc (slot k l j) (1 - s) ∧
      ∃ a : ℝ, 0 < a ∧ ∃ b : ℝ, 0 < b ∧ ∃ c : ℝ,
        ofCoords3 (mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ι z.1 z.2.1) =
            a • -deriv (sourceArc (slot k l j)) (1 - s) ∧
          ofCoords3 (mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ι z.1 z.2.2.1) =
            b • -EuclideanSpace.single 1 1 + c • -deriv (sourceArc (slot k l j)) (1 - s) ∧
          (sigmaRecolouring r).colour (colour k l r (slot k l j)) =
            Bridge.toOtherObj z.2.2.2 := by
  have h : _ ∈ (pantsFigure k l (k + l) rfl).1 :=
    (congrArg Prod.fst hfig).subset (mem_image_of_mem _ hz)
  obtain ⟨i, hi, s, hs, a, ha, b, hb, c, e⟩ := mem_pantsFigure.1 h
  obtain ⟨j, hj⟩ := List.mem_iff_get.1 hi
  obtain rfl : slot k l j = i := hj
  have e1 : ι z.1 = figureCurve (slot k l j) s := congrArg Prod.fst e
  have e2 : (show ℝ × ℝ × ℝ from mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ι z.1 z.2.1) =
      a • deriv (figureCurve (slot k l j)) s := congrArg (fun P ↦ P.2.1) e
  have e3 : (show ℝ × ℝ × ℝ from mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ι z.1 z.2.2.1) =
      b • ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) + c • deriv (figureCurve (slot k l j)) s :=
    congrArg (fun P ↦ P.2.2.1) e
  have e4 : z.2.2.2 = figureColour r k l (slot k l j) := congrArg (fun P ↦ P.2.2.2) e
  refine ⟨j, s, figureRange_subset _ hs, by rw [e1, ofCoords3_figureCurve], a, ha, b, hb, c,
    (congrArg ofCoords3 e2).trans (by rw [map_smul, ofCoords3_deriv_figureCurve]), ?_,
    by rw [e4, toOtherObj_figureColour hi]⟩
  refine (congrArg ofCoords3 e3).trans ?_
  rw [map_add, map_smul, map_smul, ofCoords3_deriv_figureCurve, ofCoords3_apply]
  congr 2
  ext m
  fin_cases m <;> simp

omit [r.AtLeastTwo] in
/-- A point of an arc that is not a free end is a point of the figure. -/
theorem exists_mem_figure (hfig : M.graph.figure.image ι = pantsFigure k l (k + l) rfl)
    (j : Fin (slots k l).length) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h : t ∈ Ioo (0 : ℝ) 1 ∨ ∃ b : Fin 2, t = 1 - ((b : ℕ) : ℝ) ∧
      slotPort (slot k l j) = some b) :
    ∃ z ∈ M.graph.figure.1, ofCoords3 (ι z.1) = sourceArc (slot k l j) (1 - t) := by
  have hP : (figureCurve (slot k l j) t, (1 : ℝ) • deriv (figureCurve (slot k l j)) t,
      (1 : ℝ) • ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) + (0 : ℝ) • deriv (figureCurve (slot k l j)) t,
      figureColour r k l (slot k l j)) ∈ (pantsFigure k l (k + l) rfl).1 :=
    mem_pantsFigure.2 ⟨_, Canon.RoundPants.slot_mem k l j, t, mem_figureRange ht h, 1, one_pos,
      1, one_pos, 0, rfl⟩
  obtain ⟨z, hz, e⟩ := (congrArg Prod.fst hfig).symm.subset hP
  refine ⟨z, hz, ?_⟩
  rw [show ι z.1 = _ from congrArg Prod.fst e, ofCoords3_figureCurve]

omit [r.AtLeastTwo] in
/-- The square of a coupon of the figure. -/
theorem square_of_mem_figure (hfig : M.graph.figure.image ι = pantsFigure k l (k + l) rfl)
    {w} (hw : w ∈ M.graph.figure.2) :
    (∀ q, ofCoords3 (ι (w.1 q)) = slicePoint (squarePoint q.1)) ∧
      w.2 = pantsCoupon k l (k + l) rfl := by
  have h : _ ∈ (pantsFigure k l (k + l) rfl).2 :=
    (congrArg Prod.snd hfig).subset (mem_image_of_mem _ hw)
  have e := mem_singleton_iff.1 h
  simp only [Prod.mk.injEq] at e
  refine ⟨fun q ↦ ?_, e.2⟩
  rw [show ι (w.1 q) = _ from congrFun e.1 q, ofCoords3_apply]
  ext m
  fin_cases m <;> simp [squarePoint]

omit [NeZero r] in
/-- The label of the turned recoloured coupon of the round pants. -/
theorem label_turned :
    (Canon.turnedLabel (label k l r)).mapLabel
        (Coupon' := Canon.CouponColour (Canon.UnrolledWeightModule r))
        (sigmaRecolouring r).colour
        ((sigmaRecolouring r).coupon (Canon.turnedLabel (label k l r)).box) =
      imageLabel r ([k, l].filter (· ≠ 0)) ([k + l].filter (· ≠ 0))
        (sum_lineIndices_pants k l (k + l) rfl) := by
  rw [Canon.turnedLabel_lineFusionLabel, ← mapLabel_lineFusionLabel]
  have key : ∀ (s t s' t' : List ℤ) (h : s.sum = t.sum) (h' : s'.sum = t'.sum), s = s' → t = t' →
      Canon.UnrolledWeightModule.lineFusionLabel r s t h =
        Canon.UnrolledWeightModule.lineFusionLabel r s' t' h' := by
    rintro s t _ _ h h' rfl rfl
    rfl
  have hs : (([l, k].filter (· ≠ 0)).map fun j ↦ if Even r then j else 2 * j).reverse =
      lineIndices r ([k, l].filter (· ≠ 0)) := by
    by_cases hk : k = 0 <;> by_cases hl : l = 0 <;>
      simp [hk, hl, lineIndices, Bridge.sigmaIndex]
  have ht : (([k + l].filter (· ≠ 0)).map fun j ↦ if Even r then j else 2 * j).reverse =
      lineIndices r ([k + l].filter (· ≠ 0)) := by
    by_cases hj : k + l = 0 <;> simp [hj, lineIndices, Bridge.sigmaIndex]
  rw [key _ _ _ _ _ _ hs ht]

include hF in
/-- Over the figure the map into the round pants reaches the turned net. -/
theorem exists_curve_turnedNet (hfig : M.graph.figure.image ι = pantsFigure k l (k + l) rfl)
    (hφ : ∀ x, domain.val (φ (J x)) = secondMirror (F (ofCoords3 (ι x)))) {z}
    (hz : z ∈ M.graph.figure.1) :
    ∃ (j : Fin (slots k l).length), ∃ s ∈ Icc (0 : ℝ) 1,
      (turnedNet hF hpos).curve (.inr j) s = φ (J z.1) ∧
        ofCoords3 (ι z.1) = sourceArc (slot k l j) (1 - s) := by
  obtain ⟨j, s, hs, e, -⟩ := exists_slot_of_mem_figure hfig hz
  have h1 := (hF.track (slot k l j) (t := 1 - s)
    ⟨by linarith [hs.2], by linarith [hs.1]⟩).1
  refine ⟨j, s, hs, domain.val_injective ?_, e⟩
  rw [hφ, e, (turnedNet_spec hF j hs).1, secondMirror_of_apply_one h1]

include hF in
omit [NeZero r] in
/-- The turned net passes through each of its points once. -/
theorem eq_of_curve_turnedNet {j j' : Fin (slots k l).length} {s s' : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1)
    (e : (turnedNet hF hpos).curve (.inr j) s = (turnedNet hF hpos).curve (.inr j') s') :
    j = j' ∧ s = s' := by
  have e' := (turnedNet_spec hF (hpos := hpos) j hs).1.symm.trans ((congrArg domain.val e).trans
    (turnedNet_spec hF (hpos := hpos) j' hs').1)
  have h := injOn_sourceArc (x₁ := (slot k l j, 1 - s)) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    (x₂ := (slot k l j', 1 - s')) ⟨by linarith [hs'.2], by linarith [hs'.1]⟩ (F.injective e')
  simp only [Prod.mk.injEq, sub_right_inj] at h
  exact ⟨(Canon.RoundPants.nodup_slots k l).injective_get h.1, h.2⟩

include hF in
/-- A point of the figure that lies on an arc of the turned net is that point of the arc. -/
private theorem slot_of_curve_eq (hfig : M.graph.figure.image ι = pantsFigure k l (k + l) rfl)
    (hφ : ∀ x, domain.val (φ (J x)) = secondMirror (F (ofCoords3 (ι x)))) {z}
    (hz : z ∈ M.graph.figure.1) {j : Fin (slots k l).length} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hc : (turnedNet hF hpos).curve (.inr j) s = φ (J z.1)) :
    ofCoords3 (ι z.1) = sourceArc (slot k l j) (1 - s) ∧
      ∃ a : ℝ, 0 < a ∧ ∃ b : ℝ, 0 < b ∧ ∃ c : ℝ,
        ofCoords3 (mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ι z.1 z.2.1) =
            a • -deriv (sourceArc (slot k l j)) (1 - s) ∧
          ofCoords3 (mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ι z.1 z.2.2.1) =
            b • -EuclideanSpace.single 1 1 + c • -deriv (sourceArc (slot k l j)) (1 - s) ∧
          (sigmaRecolouring r).colour (colour k l r (slot k l j)) =
            Bridge.toOtherObj z.2.2.2 := by
  obtain ⟨j', s', hs', e, h⟩ := exists_slot_of_mem_figure hfig hz
  obtain ⟨j'', s'', hs'', hc'', e''⟩ := exists_curve_turnedNet hF hfig hφ (hpos := hpos) hz
  have h1 := injOn_sourceArc (x₁ := (slot k l j', 1 - s')) ⟨by linarith [hs'.2], by linarith [hs'.1]⟩
    (x₂ := (slot k l j'', 1 - s'')) ⟨by linarith [hs''.2], by linarith [hs''.1]⟩
    (e.symm.trans e'')
  simp only [Prod.mk.injEq, sub_right_inj] at h1
  obtain rfl := (Canon.RoundPants.nodup_slots k l).injective_get h1.1
  obtain rfl := h1.2
  obtain ⟨rfl, rfl⟩ := eq_of_curve_turnedNet hF hs'' hs (hc''.trans hc.symm)
  exact ⟨e, h⟩

include hF in
/-- Over the figure the velocities agree up to positive factors, and so do the colours. -/
theorem velocity_turnedNet (hι : IsSpaceModel M.toBordismB ι pantsRegion)
    (hfig : M.graph.figure.image ι = pantsFigure k l (k + l) rfl)
    (hφ : ∀ x, domain.val (φ (J x)) = secondMirror (F (ofCoords3 (ι x)))) {z}
    (hz : z ∈ M.graph.figure.1) {j : Fin (slots k l).length} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hc : (turnedNet hF hpos).curve (.inr j) s = φ (J z.1)) :
    (turnedNet hF hpos).strandColour (.inr j) = Bridge.toOtherObj z.2.2.2 ∧ ∃ a : ℝ, 0 < a ∧
      (mfderiv (collarModel 2) (collarModel 2) φ (J z.1)
          (mfderiv (𝓡∂ (2 + 1)) (collarModel 2) J z.1 z.2.1) :
        EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) =
      a • ((turnedNet hF hpos).velocity (.inr j) s :
        EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) := by
  obtain ⟨e, a, ha, b, hb, c, e2, -, e4⟩ := slot_of_curve_eq hF hfig hφ hz hs hc
  obtain ⟨-, hv, -⟩ := turnedNet_spec hF (hpos := hpos) j hs
  have h1 := (hF.track (slot k l j) (t := 1 - s)
    ⟨by linarith [hs.2], by linarith [hs.1]⟩).2.2.1
  refine ⟨e4, a, ha, (domain.bijective_differential_val (φ (J z.1))).1 ?_⟩
  rw [hc] at hv
  refine (differential_val_map hι hφ z.1 z.2.1).trans (Eq.trans ?_
    ((map_smul (differential (collarModel 2) (𝓡 3) domain.val (φ (J z.1))) a _).trans
      (congrArg (a • ·) hv)).symm)
  rw [e, e2, map_smul, map_neg]
  refine secondMirror_of_apply_one ?_
  rw [PiLp.smul_apply, h1, smul_zero]

omit [NeZero r] [r.AtLeastTwo] in
/-- The velocity of a ribbon and the axis to the viewer stay independent under the move. -/
private theorem linearIndependent_track (hF : IsPantsMove F) (j : Fin (slots k l).length) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    LinearIndependent ℝ ![-fderiv ℝ F (sourceArc (slot k l j) t) (deriv (sourceArc (slot k l j)) t),
      -fderiv ℝ F (sourceArc (slot k l j) t) (EuclideanSpace.single 1 1)] := by
  refine LinearIndependent.pair_iff.2 fun x y exy ↦ ?_
  have hne := (hF.isPlaneNet k l).deriv_ne_zero j t ht
  have e0 : fderiv ℝ F (sourceArc (slot k l j) t)
      (x • deriv (sourceArc (slot k l j)) t + y • EuclideanSpace.single 1 1) = 0 := by
    rw [map_add, map_smul, map_smul, ← neg_eq_zero, neg_add, ← smul_neg, ← smul_neg]
    exact exy
  have e0' := injective_fderiv_move F _ (e0.trans (map_zero _).symm)
  have hz : deriv (sourceArc (slot k l j)) t 1 = 0 :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt _
      (hasDerivAt_sourceArc (slot k l j) t)).unique
      ((hasDerivAt_const _ (0 : ℝ)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun v ↦ sourceArc_one (slot k l j) v))
  have hy : y = 0 := by
    have h := congrArg (fun v : E3 ↦ v 1) e0'
    simp only [PiLp.add_apply, PiLp.smul_apply, hz] at h
    simpa using h
  subst hy
  refine ⟨?_, rfl⟩
  rw [zero_smul, add_zero, smul_eq_zero] at e0'
  refine e0'.resolve_right fun h0 ↦ hne (Canon.slicePoint_injective ?_)
  rw [hF.slicePoint_deriv_imageArc _ ht, h0, map_zero, map_zero]

include hF in
/-- Over the figure a band on the side of the drawn normal is joined to that of the turned net by
segments that avoid the velocity. -/
theorem linearIndependent_segment_turnedNet (hι : IsSpaceModel M.toBordismB ι pantsRegion)
    (hfig : M.graph.figure.image ι = pantsFigure k l (k + l) rfl)
    (hφ : ∀ x, domain.val (φ (J x)) = secondMirror (F (ofCoords3 (ι x)))) {z}
    (hz : z ∈ M.graph.figure.1) {j : Fin (slots k l).length} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hc : (turnedNet hF hpos).curve (.inr j) s = φ (J z.1)) {w : EuclideanSpace ℝ (Fin (2 + 1))}
    (hw : BandAt M.toBordismB.orientation z.1
      (show EuclideanSpace ℝ (Fin (2 + 1)) from z.2.1) w
      (show EuclideanSpace ℝ (Fin (2 + 1)) from z.2.2.1)) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    LinearIndependent ℝ ![((turnedNet hF hpos).velocity (.inr j) s :
        EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)),
      (1 - u) • (show EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) from
          mfderiv (collarModel 2) (collarModel 2) φ (J z.1)
            (mfderiv (𝓡∂ (2 + 1)) (collarModel 2) J z.1 w)) +
        u • (show EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) from
          ((turnedNet hF hpos).band (.inr j) s).2)] := by
  obtain ⟨e, a, ha, b, hb, c, e2, e3, -⟩ := slot_of_curve_eq hF hfig hφ hz hs hc
  obtain ⟨-, hv, hbd⟩ := turnedNet_spec hF (hpos := hpos) j hs
  rw [hc] at hv hbd
  have ht : 1 - s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  let G := fderiv ℝ F (sourceArc (slot k l j) (1 - s))
  have key : ∀ p q m : ℝ × ℝ × ℝ, InCone p q m →
      ofCoords3 p = a • -deriv (sourceArc (slot k l j)) (1 - s) →
      ofCoords3 m = b • -EuclideanSpace.single 1 1 + c • -deriv (sourceArc (slot k l j)) (1 - s) →
      InCone (coords3 (-G (deriv (sourceArc (slot k l j)) (1 - s)))) (coords3 (G (ofCoords3 q)))
        (coords3 (-G (EuclideanSpace.single 1 1))) := fun p q m h hp hm ↦ by
    have hc1 := h.map (coords3.comp (G.comp ofCoords3))
      (det3_move hF (sourceArc (slot k l j) (1 - s)))
    have hc2 := hc1.change (inv_pos.2 ha) (inv_pos.2 hb) (-(c / (a * b)))
    simp only [ContinuousLinearMap.comp_apply, hp, hm, map_add, map_smul, map_neg] at hc2 ⊢
    convert hc2 using 1
    · match_scalars
      field_simp
    · match_scalars <;> field_simp
      ring
  have hcone := key _ _ _ (inCone_image hι hw) e2 e3
  have hseg := linearIndependent_segment_left (hF.track (slot k l j) ht).2.2
    (linearIndependent_track hF j ht) hcone hu
  let D : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) →L[ℝ] E3 :=
    differential (collarModel 2) (𝓡 3) domain.val (φ (J z.1))
  refine LinearIndependent.pair_iff.2 fun x y h ↦ LinearIndependent.pair_iff.1 hseg x y ?_
  have h' := congrArg D h
  rw [map_zero, map_add, map_smul, map_smul, map_add, map_smul, map_smul] at h'
  refine Eq.trans ?_ h'
  show _ = x • differential (collarModel 2) (𝓡 3) domain.val (φ (J z.1)) _ +
    y • ((1 - u) • differential (collarModel 2) (𝓡 3) domain.val (φ (J z.1)) _ +
      u • differential (collarModel 2) (𝓡 3) domain.val (φ (J z.1)) _)
  rw [hv, hbd, differential_val_map hι hφ, e]

end CGP.PantsMoves

end
