/-
A graph with two coupons in the box, and the picture of the modified graph.
-/
import Canon.Bridge.Proofs.CGP.State.ValueModification.BigonLegs
import Canon.Bridge.Proofs.CGP.State.ValueModification.Straighten
import Canon.Bridge.Proofs.Skein.Ribbon.PictureOf
import Canon.Bridge.Proofs.Skein.Ribbon.Surjective
import Canon.Lemmas.RibbonGraph.InManifoldMap
import Canon.Other.Proofs.Manifold.PlacedStrand
import Canon.Skein.Module.RibbonCoefficients

/-!
# The picture of a modification

A graph that covers in the box what the two coupons draw, and off the box what a graph of the
straightened ribbon graph covers, has the modified ribbon graph as its picture.

## Main results

* `CGP.ModelBox.exists_leg`: a point of the graph over a leg of the box.
* `CGP.ModelBox.isPictureOf_insert`: the modified graph is the picture.
-/

open CategoryTheory MonoidalCategory Set Filter
open scoped Manifold ContDiff Topology
open RibbonSkein.OtherBridge (SpaceChart IsPictureOf frame3 labelArrow)
open RibbonGraphB (det3 unitSquare IsSameCoupon)
open Canon (ClosedEmbeddedRibbonGraph CouponColour CouponLabel IsPositiveFrame differential)

universe v u

noncomputable section

namespace CGP.ModelBox

/-- The space of the box. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Equal open rays have generators that are positive multiples of each other. -/
theorem exists_of_ray_eq {v w : E3}
    (h : (fun a : ℝ => a • v) '' Ioi 0 = (fun a : ℝ => a • w) '' Ioi 0) :
    ∃ r > (0 : ℝ), v = r • w := by
  obtain ⟨r, hr, he⟩ := h.subset ⟨1, mem_Ioi.2 one_pos, one_smul ℝ v⟩
  exact ⟨r, hr, he.symm⟩

/-- Where a leg runs into the box. -/
private theorem leg_height {i : Fin 6} {t : ℝ}
    (ht : t ∈ Icc (legBase i / 2) (legBase i / 2 + 1 / 6)) :
    2 * t ∈ Icc (legBase i) (legBase i + 1 / 3) :=
  ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- The side of a leg is `0`, `-1` or `1`. -/
theorem legSide_eq (i : Fin 6) : legSide i = 0 ∨ legSide i = -1 ∨ legSide i = 1 := by
  fin_cases i <;> simp [legSide]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- A point over the box of a drawn direction: its velocity and its band vector in the cube. -/
theorem mfderiv_leg (ψ : SpaceChart o) {ε : ℝ} (hε : 0 < ε) (hmem : ∀ p, map ε p ∈ ψ.nhd) {s z : ℝ}
    (hs : s = 0 ∨ s = -1 ∨ s = 1) (hz : z ∈ Icc (0 : ℝ) 2) :
    ∃ ρ > (0 : ℝ), ∃ β : ℝ × ℝ × ℝ,
      (mfderiv (𝓡 3) (𝓡 3) (spaceMap (boxChart ψ hε hmem)) (legPoint s z)
        (Canon.directionOf (legVelocity s z)) : E3) =
          ρ • ψ.push (1 / 2, 1 / 2 + s * bigonWidth (z / 2), z / 2)
            ((0 : ℝ), s * bigonSlope (z / 2), (1 : ℝ)) ∧
      (mfderiv (𝓡 3) (𝓡 3) (spaceMap (boxChart ψ hε hmem)) (legPoint s z)
        (Canon.planeFraming (Canon.directionOf (legVelocity s z))) : E3) =
          ψ.push (1 / 2, 1 / 2 + s * bigonWidth (z / 2), z / 2) β ∧
      0 < det3 ((0 : ℝ), s * bigonSlope (z / 2), (1 : ℝ)) β ((1 : ℝ), (0 : ℝ), (0 : ℝ)) := by
  set c : ℝ := ‖legVelocity s z‖⁻¹ with hc_def
  have hne : legVelocity s z ≠ 0 := fun h => by
    simpa [legVelocity] using congrArg (fun x : E3 => x 2) h
  have hc : 0 < c := inv_pos.2 (norm_pos_iff.2 hne)
  set v := deriv (legX s) z with hv
  obtain ⟨A, B, D, S, -, hB, -, hd⟩ := exists_fderiv_map hε (legPoint s z)
  have hvel := (hd (legVelocity s z)).symm.trans (fderiv_map_leg hε hs hz)
  simp only [legVelocity, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero,
    neg_zero, mul_one, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq] at hvel
  obtain ⟨-, hS, hD⟩ := hvel
  refine ⟨c / 2, by positivity, c • ((0 : ℝ), -B + S * v, D * v), ?_, ?_, ?_⟩
  · rw [mfderiv_spaceMap_boxChart, Canon.directionOf, ← hc_def, map_smul,
      fderiv_map_leg hε hs hz, map_smul, map_smul, map_leg hε hs hz, smul_smul]
    ring_nf
    rfl
  · rw [mfderiv_spaceMap_boxChart, map_leg hε hs hz]
    refine congrArg (ψ.push _) ?_
    rw [hd, Canon.directionOf, ← hc_def]
    simp only [Canon.planeFraming, legVelocity, ← hv, PiLp.smul_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, smul_eq_mul, Prod.smul_mk, Prod.mk.injEq]
    exact ⟨by ring, by ring, by ring⟩
  · have key : det3 ((0 : ℝ), s * bigonSlope (z / 2), (1 : ℝ))
        (c • ((0 : ℝ), -B + S * v, D * v)) ((1 : ℝ), (0 : ℝ), (0 : ℝ)) =
          c * (B * (1 + v ^ 2)) := by
      simp only [det3, Prod.smul_mk, smul_eq_mul]
      linear_combination c * v * (s * bigonSlope (z / 2)) * hD - c * v * hS
    rw [key]
    positivity

variable [T2Space M] {H : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} {hH : o.Preserves o H} {K : Set M}

omit [T2Space M] in
/-- Off a closed set on whose complement the diffeomorphism is the identity, a ribbon graph and
its image have the same coloured points. -/
theorem mem_strands_mapDiffeomorph_iff (T : RibbonGraphB.InManifold C o) (hK : IsClosed K)
    (hid : ∀ x, x ∉ K → H x = x) {x : M} (hx : x ∉ K) (d : E3 × E3 × C) :
    (⟨x, d⟩ : Σ x : M, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C) ∈
        (T.mapDiffeomorph H hH).strands ↔
      (⟨x, d⟩ : Σ x : M, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C) ∈ T.strands := by
  have hd : ∀ v : E3, (mfderiv (𝓡 3) (𝓡 3) H x v : E3) = v := fun v => by
    have he : (H : M → M) =ᶠ[𝓝 x] id := by
      filter_upwards [hK.isOpen_compl.mem_nhds hx] with y hy using hid y hy
    rw [he.mfderiv_eq, mfderiv_id]
    rfl
  constructor
  · rintro ⟨z, hz, he⟩
    have hzx : z.1 = x := H.injective ((congrArg Sigma.fst he).trans (hid x hx).symm)
    obtain ⟨y, τ, n, X⟩ := z
    obtain rfl : y = x := hzx
    obtain ⟨d₁, d₂, d₃⟩ := d
    obtain rfl : τ = d₁ := (hd τ).symm.trans
      (congrArg (fun z : Σ x : M, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C =>
        (z.2.1 : E3)) he :)
    obtain rfl : n = d₂ := (hd n).symm.trans
      (congrArg (fun z : Σ x : M, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C =>
        (z.2.2.1 : E3)) he :)
    obtain rfl : X = d₃ :=
      (congrArg (fun z : Σ x : M, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C => z.2.2.2) he :)
    exact hz
  · intro hz
    exact ⟨_, hz, RibbonGraphB.sigma_tangent_ext (hid x hx)
      (Prod.ext (hd _) (Prod.ext (hd _) rfl))⟩

variable (ψ : SpaceChart o) {ε : ℝ} (hε : 0 < ε) (hmem : ∀ p, map ε p ∈ ψ.nhd) {P V W : C}
  (f : P ⟶ V ⊗ W) (g : V ⊗ W ⟶ P) {T T' : RibbonGraphB.InManifold C o}
  {S₁ S : ClosedEmbeddedRibbonGraph C (CouponColour C) (𝓡 3) M}

omit [T2Space M] in
/-- The square of a coupon in the box is that of the bigon, reparametrised. -/
theorem isSameCoupon_couponBox {k : ℕ} (hk : k ≤ 1) :
    IsSameCoupon
      (ψ.chart ∘ RibbonGraphB.squeeze (k == 1) ∘ unitSquare.domRestrict RibbonDiagramB.square)
      (fun q : unitSquare =>
        spaceMap (boxChart ψ hε hmem) (Canon.SlicedTangle.couponBox k 0 q)) := by
  set g : ℝ × ℝ → ℝ := fun q => 2 * stretch (q.1 / 2 - 1 / 4) + 1 / 2 with hg
  have hgs : ContDiff ℝ ∞ g :=
    (contDiff_const.mul (contDiff_stretch.comp ((contDiff_fst.div_const 2).sub
      contDiff_const))).add contDiff_const
  have h01 : ∀ v : ℝ, g (0, v) = 0 ∧ g (1, v) = 1 := fun v => by
    constructor
    · show 2 * stretch (0 / 2 - 1 / 4) + 1 / 2 = 0
      rw [show (0 : ℝ) / 2 - 1 / 4 = -(1 / 4) by norm_num, stretch_neg, stretch_quarter]
      norm_num
    · show 2 * stretch (1 / 2 - 1 / 4) + 1 / 2 = 1
      rw [show (1 : ℝ) / 2 - 1 / 4 = 1 / 4 by norm_num, stretch_quarter]
      norm_num
  have hpos : ∀ p ∈ unitSquare, 0 < fderiv ℝ g p (1, 0) := fun p _ => by
    have hl : HasDerivAt (fun u : ℝ => p + u • ((1 : ℝ), (0 : ℝ))) ((1 : ℝ), (0 : ℝ)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((1 : ℝ), (0 : ℝ))).const_add p
    have h1 : HasDerivAt (g ∘ fun u : ℝ => p + u • ((1 : ℝ), (0 : ℝ))) (fderiv ℝ g p (1, 0)) 0 :=
      HasFDerivAt.comp_hasDerivAt (0 : ℝ)
        (by simpa using (hgs.differentiable (by simp) p).hasFDerivAt) hl
    have h2 : HasDerivAt (fun u : ℝ => 2 * stretch ((p.1 + u) / 2 - 1 / 4) + 1 / 2)
        (2 * (deriv stretch (p.1 / 2 - 1 / 4) * (1 / 2))) 0 := by
      have hi : HasDerivAt (fun u : ℝ => (p.1 + u) / 2 - 1 / 4) (1 / 2) 0 :=
        (((hasDerivAt_id (0 : ℝ)).const_add p.1).div_const 2).sub_const _
      have ho := (contDiff_stretch.differentiable (by simp) (p.1 / 2 - 1 / 4)).hasDerivAt
      exact (((HasDerivAt.comp (h₂ := stretch) (0 : ℝ) (by simpa using ho) hi)).const_mul
        2).add_const _
    rw [h1.unique (h2.congr_of_eventuallyEq (.of_forall fun u => by simp [g]))]
    nlinarith [deriv_stretch_pos (p.1 / 2 - 1 / 4)]
  have h := RibbonGraphB.Diagram.isSameCoupon_shear hgs h01 hpos
    (fun q => ψ.chart (RibbonGraphB.squeeze (k == 1) (RibbonDiagramB.square q)))
  refine Eq.mp (congrArg₂ IsSameCoupon rfl (funext fun q => ?_)) h
  have hq : (q : ℝ × ℝ) ∈ Icc (0 : ℝ × ℝ) 1 := (Icc_prod_eq (0 : ℝ × ℝ) 1).superset q.2
  rw [spaceMap_boxChart, map_couponBox hε hk hq]
  refine congrArg ψ.chart ?_
  interval_cases k <;>
    simp [g, RibbonGraphB.shear, RibbonGraphB.squeeze, RibbonDiagramB.square,
      RibbonGraphB.level] <;> ring

omit [T2Space M] in
/-- **A point of a graph over a leg of the box**: it lies on the leg of the bigon in the cube, runs
along it, and the first vector of the cube is on the side of its band. -/
theorem exists_leg {i : Fin 6} {z : ℝ} {e : S.1.Strand} {t : ℝ} (hz : z ∈ Icc (0 : ℝ) 2)
    (hq : Canon.placeStrand (spaceMap (boxChart ψ hε hmem))
        (![P, V, W, V, W, P] i, legPoint (legSide i) z,
          Canon.directionOf (legVelocity (legSide i) z)) =
      (S.1.strandColour e, ⟨id (S.1.curve e t),
          differential (𝓡 3) (𝓡 3) id (S.1.curve e t) (S.1.band e t).2⟩,
        (fun c : ℝ ↦ c • differential (𝓡 3) (𝓡 3) id (S.1.curve e t) (S.1.velocity e t)) ''
          Ioi 0)) :
    S.1.curve e t = ψ.chart (1 / 2, 1 / 2 + legSide i * bigonWidth (z / 2), z / 2) ∧
      S.1.strandColour e = ![P, V, W, V, W, P] i ∧
      ∃ ρ > (0 : ℝ), (S.1.velocity e t : E3) =
          ρ • ψ.push (1 / 2, 1 / 2 + legSide i * bigonWidth (z / 2), z / 2)
            ((0 : ℝ), legSide i * bigonSlope (z / 2), (1 : ℝ)) ∧
        ∀ (σ κ c : ℝ), 0 < σ → 0 < κ → IsPositiveFrame (o.toFun (S.1.curve e t))
          (frame3 (x := S.1.curve e t)
            (ψ.push (1 / 2, 1 / 2 + legSide i * bigonWidth (z / 2), z / 2)
              (σ • ((0 : ℝ), legSide i * bigonSlope (z / 2), (1 : ℝ))))
            (S.1.band e t).2
            (ψ.push (1 / 2, 1 / 2 + legSide i * bigonWidth (z / 2), z / 2)
              (κ • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) +
                c • ((0 : ℝ), legSide i * bigonSlope (z / 2), (1 : ℝ))))) := by
  set φ := spaceMap (boxChart ψ hε hmem)
  have hid' : ∀ (x : M) (v : E3), (differential (𝓡 3) (𝓡 3) id x v : E3) = v := fun x v => by
    rw [differential, mfderiv_id]
    rfl
  obtain ⟨ρ₀, hρ₀, β, hv, hβ, hdet⟩ := mfderiv_leg ψ hε hmem (legSide_eq i) hz
  set y : ℝ × ℝ × ℝ := (1 / 2, 1 / 2 + legSide i * bigonWidth (z / 2), z / 2)
  have hy : map ε (legPoint (legSide i) z) = y := map_leg hε (legSide_eq i) hz
  have hcurve : S.1.curve e t = ψ.chart y := by
    have h : φ (legPoint (legSide i) z) = S.1.curve e t :=
      (congrArg (fun q => q.2.1.proj) hq :)
    rw [← h, ← hy]
    exact spaceMap_boxChart ψ hε hmem _
  have hband : ((S.1.band e t).2 : E3) = ψ.push y β := by
    have h := (congrArg (fun q : C × TangentBundle (𝓡 3) M × Set E3 => (q.2.1.2 : E3)) hq :)
    exact ((hid' _ _).symm.trans h.symm).trans hβ
  obtain ⟨r, hr, hvel⟩ := exists_of_ray_eq (congrArg (fun q => q.2.2) hq).symm
  refine ⟨hcurve, (congrArg Prod.fst hq).symm, r * ρ₀, mul_pos hr hρ₀, ?_, ?_⟩
  · refine ((hid' _ _).symm.trans hvel).trans ?_
    exact (congrArg (r • ·) hv).trans (smul_smul r ρ₀ _)
  · intro σ κ c hσ hκ
    have hf : IsPositiveFrame (o.toFun (ψ.chart y)) (frame3 (x := ψ.chart y)
        (ψ.push y (σ • ((0 : ℝ), legSide i * bigonSlope (z / 2), (1 : ℝ)))) (S.1.band e t).2
        (ψ.push y (κ • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) +
          c • ((0 : ℝ), legSide i * bigonSlope (z / 2), (1 : ℝ))))) := by
      rw [hband]
      refine (ψ.isPositiveFrame_push_iff (hy ▸ hmem _) _ _ _).2 ?_
      have e : det3 (σ • ((0 : ℝ), legSide i * bigonSlope (z / 2), (1 : ℝ))) β
          (κ • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) +
            c • ((0 : ℝ), legSide i * bigonSlope (z / 2), (1 : ℝ))) =
          σ * κ * det3 ((0 : ℝ), legSide i * bigonSlope (z / 2), (1 : ℝ)) β
            ((1 : ℝ), (0 : ℝ), (0 : ℝ)) := by
        simp only [det3, Prod.fst_add, Prod.snd_add, Prod.smul_mk, smul_eq_mul]
        ring
      rw [e]
      positivity
    rw [← hcurve] at hf
    exact hf

/-- **The modified graph is the picture of the graph with two coupons in the box.** -/
theorem isPictureOf_insert (hcube : cube ⊆ ψ.nhd)
    (hid : ∀ x, x ∉ ψ.chart '' cube → H x = x)
    (hT : RibbonGraphB.ManifoldFigure.part T.figure (ψ.chart '' cube) =
      RibbonGraphB.Figure.image (𝓡 3) ψ.chart
        (RibbonDiagramB.id (FreeMonoidalCategory.of (P, true))).figure)
    (hT' : RibbonGraphB.ManifoldFigure.part T'.figure (ψ.chart '' cube) =
      RibbonGraphB.Figure.image (𝓡 3) ψ.chart (RibbonDiagramB.bigon f g).figure)
    (hoff : RibbonGraphB.ManifoldFigure.part T.figure (ψ.chart '' cube)ᶜ =
      RibbonGraphB.ManifoldFigure.part T'.figure (ψ.chart '' cube)ᶜ)
    (hS₁ : IsPictureOf S₁ (T.mapDiffeomorph H hH)) {a b : CouponLabel C (CouponColour C)}
    (ha : labelArrow a = Arrow.mk ((RibbonDiagramB.rowIso (FreeMonoidalCategory.of (P, true))).hom ≫
      f ≫ (RibbonDiagramB.rowIso ((FreeMonoidalCategory.of (V, true)).tensor
        (FreeMonoidalCategory.of (W, true)))).inv))
    (hb : labelArrow b = Arrow.mk ((RibbonDiagramB.rowIso
      ((FreeMonoidalCategory.of (V, true)).tensor (FreeMonoidalCategory.of (W, true)))).hom ≫
        g ≫ (RibbonDiagramB.rowIso (FreeMonoidalCategory.of (P, true))).inv))
    (hin : S.1.strandsAlong (𝓡 3) id
        (spaceMap (boxChart ψ hε hmem) '' Canon.ColouredTriple.modificationBox) =
      Canon.placeStrand (spaceMap (boxChart ψ hε hmem)) ''
        {q | ∃ i : Fin 6, ∃ z ∈ Icc (legBase i) (legBase i + 1 / 3),
          q = (![P, V, W, V, W, P] i, legPoint (legSide i) z,
            Canon.directionOf (legVelocity (legSide i) z))})
    (hout : S.1.strandsAlong (𝓡 3) id
        (spaceMap (boxChart ψ hε hmem) '' Canon.ColouredTriple.modificationBox)ᶜ =
      S₁.1.strandsAlong (𝓡 3) id
        (spaceMap (boxChart ψ hε hmem) '' Canon.ColouredTriple.modificationBox)ᶜ)
    (hcoup : S.1.couponsAlong id = S₁.1.couponsAlong id ∪
      {(a, fun p : (Icc (0 : ℝ × ℝ) 1 : Set (ℝ × ℝ)) =>
          spaceMap (boxChart ψ hε hmem) (Canon.SlicedTangle.couponBox (0 : ℕ) 0 (p : ℝ × ℝ))),
       (b, fun p : (Icc (0 : ℝ × ℝ) 1 : Set (ℝ × ℝ)) =>
          spaceMap (boxChart ψ hε hmem) (Canon.SlicedTangle.couponBox (1 : ℕ) 0 (p : ℝ × ℝ)))}) :
    IsPictureOf S T' := by
  set φ := spaceMap (boxChart ψ hε hmem)
  have hB : φ '' Canon.ColouredTriple.modificationBox = ψ.chart '' cube := image_boxMap ψ hε hmem
  rw [hB] at hin hout
  set B := ψ.chart '' cube with hBdef
  have hBc : IsClosed B := by
    rw [hBdef, cube_eq] at *
    exact ((isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image_of_continuousOn
      (ψ.contMDiffOn.continuousOn.mono hcube)).isClosed
  have hid' : ∀ (x : M) (v : E3), (differential (𝓡 3) (𝓡 3) id x v : E3) = v := fun x v => by
    rw [differential, mfderiv_id]
    rfl
  -- a strand point in the box and the leg under it
  have hleg := fun i z e t hz hq => exists_leg ψ hε hmem (S := S) (P := P) (V := V) (W := W)
    (i := i) (z := z) (e := e) (t := t) hz hq
  have hfig : (RibbonGraphB.ManifoldFigure.part T'.figure B).1 =
      (RibbonGraphB.Figure.image (𝓡 3) ψ.chart
        ((⋃ i : Fin 6, legRibbons (![P, V, W, V, W, P] i) (legSide i)
          (Icc (legBase i / 2) (legBase i / 2 + 1 / 6))), ∅)).1 := by
    rw [hT', ← figure_bigon_fst_eq f g]
    rfl
  -- points off the box
  have hmemT : ∀ {x : M}, x ∉ B → ∀ d : E3 × E3 × C,
      ((⟨x, d⟩ : Σ x : M, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C) ∈ T'.strands ↔
        (⟨x, d⟩ : Σ x : M, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C) ∈
          (T.mapDiffeomorph H hH).strands) := fun hx d => by
    rw [mem_strands_mapDiffeomorph_iff T hBc hid hx]
    exact ⟨fun h => ((congrArg Prod.fst hoff).superset ⟨h, hx⟩).1,
      fun h => ((congrArg Prod.fst hoff).subset ⟨h, hx⟩).1⟩
  -- the three laws
  have hex : ∀ z ∈ T'.strands, ∃ e, ∃ t ∈ S.1.domain e, ∃ r : ℝ, 0 < r ∧
      z.1 = S.1.curve e t ∧ (z.2.1 : E3) = r • S.1.velocity e t ∧
        z.2.2.2 = S.1.strandColour e ∧
        IsPositiveFrame (o.toFun z.1) (frame3 (x := z.1) z.2.1 (S.1.band e t).2 z.2.2.1) := by
    intro z hz
    by_cases hx : z.1 ∈ B
    · obtain ⟨z₀, hz₀, rfl⟩ := hfig.subset ⟨hz, hx⟩
      obtain ⟨i, t, ht, σ, hσ, κ, hκ, c, rfl⟩ := mem_iUnion.1 hz₀ |>.imp fun _ => id
      obtain ⟨e, t', ht', hB', hq⟩ :=
        hin.superset ⟨_, ⟨i, 2 * t, leg_height ht, rfl⟩, rfl⟩
      obtain ⟨hcurve, hcol, ρ, hρ, hvel, hframe⟩ :=
        hleg i (2 * t) e t' (leg_height_mem (leg_height ht)) hq
      rw [show 2 * t / 2 = t by ring] at hcurve hvel hframe
      refine ⟨e, t', ht', σ / ρ, div_pos hσ hρ, hcurve.symm, ?_, hcol.symm, ?_⟩
      · refine (map_smul (ψ.push _) σ _).trans ?_
        rw [hvel, smul_smul, div_mul_cancel₀ _ hρ.ne']
      · have h := hframe σ κ c hσ hκ
        rw [hcurve] at h
        exact h
    · obtain ⟨x, τ, n, X⟩ := z
      obtain ⟨e₁, t₁, ht₁, r, hr, hx1, hτ, hX, hpos⟩ :=
        hS₁.exists_strand _ ((hmemT hx (τ, n, X)).1 hz)
      obtain rfl : x = S₁.1.curve e₁ t₁ := hx1
      obtain ⟨e, t, ht, -, hq⟩ := hout.superset ⟨e₁, t₁, ht₁, hx, rfl⟩
      have hc : S₁.1.curve e₁ t₁ = S.1.curve e t := (congrArg (fun q => q.2.1.proj) hq :)
      have hband : ((S₁.1.band e₁ t₁).2 : E3) = (S.1.band e t).2 :=
        ((hid' _ _).symm.trans
          (congrArg (fun q : C × TangentBundle (𝓡 3) M × Set E3 => (q.2.1.2 : E3)) hq :)).trans
            (hid' _ _)
      obtain ⟨ρ, hρ, hvel⟩ := exists_of_ray_eq (congrArg (fun q => q.2.2) hq)
      rw [hid', hid'] at hvel
      refine ⟨e, t, ht, r * ρ, mul_pos hr hρ, hc, ?_, hX.trans (congrArg Prod.fst hq :), ?_⟩
      · exact hτ.trans ((congrArg (r • ·) hvel).trans (smul_smul r ρ _))
      · exact Eq.mp (congrArg (fun v : E3 => IsPositiveFrame (o.toFun (S₁.1.curve e₁ t₁))
          (frame3 (x := S₁.1.curve e₁ t₁) τ v n)) hband) hpos
  have hall : ∀ e, ∀ t ∈ S.1.domain e, ∀ r : ℝ, 0 < r → ∃ n : E3,
      (⟨S.1.curve e t, r • S.1.velocity e t, n, S.1.strandColour e⟩ :
        Σ x : M, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C) ∈ T'.strands := by
    intro e t ht r hr
    by_cases hx : S.1.curve e t ∈ B
    · obtain ⟨_, ⟨i, z, hz, rfl⟩, hq⟩ := hin.subset ⟨e, t, ht, hx, rfl⟩
      obtain ⟨hcurve, hcol, ρ, hρ, hvel, -⟩ := hleg i z e t (leg_height_mem hz) hq
      set y : ℝ × ℝ × ℝ := (1 / 2, 1 / 2 + legSide i * bigonWidth (z / 2), z / 2)
      refine ⟨ψ.push y ((1 : ℝ) • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) +
        (0 : ℝ) • ((0 : ℝ), legSide i * bigonSlope (z / 2), (1 : ℝ))),
        (hfig.superset ⟨_, mem_iUnion.2 ⟨i, z / 2, ⟨by linarith [hz.1], by linarith [hz.2]⟩,
          r * ρ, mul_pos hr hρ, 1, one_pos, 0, rfl⟩, ?_⟩).1⟩
      refine RibbonGraphB.sigma_tangent_ext hcurve.symm (Prod.ext ?_ (Prod.ext rfl hcol.symm))
      refine (map_smul (ψ.push y) (r * ρ) _).trans ?_
      exact (smul_smul r ρ _).symm.trans (congrArg (r • ·) hvel).symm
    · obtain ⟨e₁, t₁, ht₁, -, hq⟩ := hout.subset ⟨e, t, ht, hx, rfl⟩
      have hc : S.1.curve e t = S₁.1.curve e₁ t₁ := (congrArg (fun q => q.2.1.proj) hq :)
      obtain ⟨ρ, hρ, hvel⟩ := exists_of_ray_eq (congrArg (fun q => q.2.2) hq)
      rw [hid', hid'] at hvel
      obtain ⟨n, hn⟩ := hS₁.strand_mem e₁ t₁ ht₁ (r * ρ) (mul_pos hr hρ)
      refine ⟨n, ?_⟩
      have h := (hmemT (hc ▸ hx) _).2 hn
      have he : (⟨S₁.1.curve e₁ t₁, (r * ρ) • S₁.1.velocity e₁ t₁, n, S₁.1.strandColour e₁⟩ :
          Σ x : M, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C) =
          ⟨S.1.curve e t, r • S.1.velocity e t, n, S.1.strandColour e⟩ :=
        RibbonGraphB.sigma_tangent_ext hc.symm (Prod.ext
          ((smul_smul r ρ _).symm.trans (congrArg (r • ·) hvel).symm)
          (Prod.ext rfl (congrArg Prod.fst hq :).symm))
      exact he ▸ h
  -- coupons
  have hne : ∀ w ∈ T.coupons, Disjoint (range w.1) B := fun w hw => by
    refine disjoint_left.2 fun x hx hxB => ?_
    rw [figure_id_of_true] at hT
    obtain ⟨w₀, hw₀, -⟩ := (congrArg Prod.snd hT).subset ⟨hw, ⟨x, hx, hxB⟩⟩
    exact hw₀
  have hTc : (T.mapDiffeomorph H hH).coupons = T.coupons := by
    have h : ∀ w ∈ T.coupons, ((H : M → M) ∘ w.1, w.2) = w := fun w hw =>
      Prod.ext (funext fun q => hid _ fun hB' =>
        disjoint_left.1 (hne w hw) ⟨q, rfl⟩ hB') rfl
    ext w
    refine ⟨?_, fun hw => ⟨w, hw, h w hw⟩⟩
    rintro ⟨w', hw', rfl⟩
    show ((H : M → M) ∘ w'.1, w'.2) ∈ T.coupons
    rw [h w' hw']
    exact hw'
  have hT'c : ∀ w, w ∈ T'.coupons ↔ w ∈ T.coupons ∨
      w ∈ (RibbonGraphB.Figure.image (𝓡 3) ψ.chart (RibbonDiagramB.bigon f g).figure).2 := by
    intro w
    constructor
    · intro hw
      by_cases hw' : (range w.1 ∩ B).Nonempty
      · exact Or.inr ((congrArg Prod.snd hT').subset ⟨hw, hw'⟩)
      · have hq : ((0 : ℝ), (0 : ℝ)) ∈ unitSquare := ⟨by simp, by simp⟩
        exact Or.inl ((congrArg Prod.snd hoff).superset
          ⟨hw, ⟨_, ⟨⟨_, hq⟩, rfl⟩, fun h => hw' ⟨_, ⟨⟨_, hq⟩, rfl⟩, h⟩⟩⟩).1
    · rintro (hw | hw)
      · have hq : ((0 : ℝ), (0 : ℝ)) ∈ unitSquare := ⟨by simp, by simp⟩
        exact ((congrArg Prod.snd hoff).subset ⟨hw, ⟨_, ⟨⟨_, hq⟩, rfl⟩,
          fun h => disjoint_left.1 (hne w hw) ⟨⟨_, hq⟩, rfl⟩ h⟩⟩).1
      · exact ((congrArg Prod.snd hT').superset hw).1
  have hcp : T'.coupons = {w | ∃ c, w.2 = labelArrow (S.1.label c) ∧
      IsSameCoupon (fun q : unitSquare => S.1.coupon c q) w.1} := by
    have hIcc : ∀ q : unitSquare, (q : ℝ × ℝ) ∈ Icc (0 : ℝ × ℝ) 1 := fun q =>
      (Icc_prod_eq (0 : ℝ × ℝ) 1).superset q.2
    ext w
    rw [hT'c]
    constructor
    · rintro (hw | hw)
      · obtain ⟨c₁, hc₁, hsame⟩ := hS₁.coupons_eq.subset (hTc.superset hw)
        obtain ⟨c, hc⟩ := hcoup.superset (Or.inl ⟨c₁, rfl⟩)
        refine ⟨c, hc₁.trans (congrArg labelArrow (congrArg Prod.fst hc :)).symm, ?_⟩
        refine Eq.mp (congrArg₂ IsSameCoupon (funext fun q => ?_) rfl) hsame
        exact (congrFun (congrArg Prod.snd hc :) ⟨q.1, hIcc q⟩).symm
      · obtain ⟨w₀, hw₀, hw2, hsame⟩ := hw
        rw [figure_bigon_snd] at hw₀
        rcases hw₀ with rfl | rfl
        · obtain ⟨c, hc⟩ := hcoup.superset (Or.inr (Or.inl rfl))
          refine ⟨c, hw2.trans ((congrArg labelArrow (congrArg Prod.fst hc :)).trans ha).symm,
            IsSameCoupon.trans ?_ hsame⟩
          refine Eq.mp (congrArg₂ IsSameCoupon (funext fun q => ?_) rfl)
            (isSameCoupon_couponBox ψ hε hmem (k := 0) zero_le_one).symm
          exact (congrFun (congrArg Prod.snd hc :) ⟨q.1, hIcc q⟩).symm
        · obtain ⟨c, hc⟩ := hcoup.superset (Or.inr (Or.inr rfl))
          refine ⟨c, hw2.trans ((congrArg labelArrow (congrArg Prod.fst hc :)).trans hb).symm,
            IsSameCoupon.trans ?_ hsame⟩
          refine Eq.mp (congrArg₂ IsSameCoupon (funext fun q => ?_) rfl)
            (isSameCoupon_couponBox ψ hε hmem (k := 1) le_rfl).symm
          exact (congrFun (congrArg Prod.snd hc :) ⟨q.1, hIcc q⟩).symm
    · rintro ⟨c, hc₂, hsame⟩
      rcases hcoup.subset ⟨c, rfl⟩ with ⟨c₁, hc₁⟩ | hc₁ | hc₁
      · refine Or.inl (hTc.subset (hS₁.coupons_eq.superset
          ⟨c₁, hc₂.trans (congrArg labelArrow (congrArg Prod.fst hc₁ :)).symm, ?_⟩))
        refine Eq.mp (congrArg₂ IsSameCoupon (funext fun q => ?_) rfl) hsame
        exact (congrFun (congrArg Prod.snd hc₁ :) ⟨q.1, hIcc q⟩).symm
      · refine Or.inr ⟨_, (figure_bigon_snd f g).superset (Or.inl rfl),
          hc₂.trans ((congrArg labelArrow (congrArg Prod.fst hc₁ :)).trans ha), ?_⟩
        refine IsSameCoupon.trans (isSameCoupon_couponBox ψ hε hmem (k := 0) zero_le_one) ?_
        refine Eq.mp (congrArg₂ IsSameCoupon (funext fun q => ?_) rfl) hsame
        exact congrFun (congrArg Prod.snd hc₁ :) ⟨q.1, hIcc q⟩
      · refine Or.inr ⟨_, (figure_bigon_snd f g).superset (Or.inr rfl),
          hc₂.trans ((congrArg labelArrow (congrArg Prod.fst hc₁ :)).trans hb), ?_⟩
        refine IsSameCoupon.trans (isSameCoupon_couponBox ψ hε hmem (k := 1) le_rfl) ?_
        refine Eq.mp (congrArg₂ IsSameCoupon (funext fun q => ?_) rfl) hsame
        exact congrFun (congrArg Prod.snd hc₁ :) ⟨q.1, hIcc q⟩
  refine ⟨?_, hcp, hex, hall⟩
  rw [← T'.support_eq_carrier, T'.support_eq_figure]
  ext x
  constructor
  · rintro (⟨z, hz, rfl⟩ | hx)
    · obtain ⟨e, t, ht, r, -, hze, -⟩ := hex z hz
      exact Or.inl (mem_iUnion.2 ⟨e, t, ht, hze.symm⟩)
    · obtain ⟨w, hw, hxw⟩ := mem_iUnion₂.1 hx
      obtain ⟨c, -, hsame⟩ := hcp.subset hw
      obtain ⟨q, hq⟩ := hsame.range_eq.subset hxw
      exact Or.inr (mem_iUnion.2 ⟨c, q.1, (Icc_prod_eq (0 : ℝ × ℝ) 1).superset q.2, hq⟩)
  · rintro (hx | hx)
    · obtain ⟨e, t, ht, rfl⟩ := mem_iUnion.1 hx |>.imp fun _ => id
      obtain ⟨n, hn⟩ := hall e t ht 1 one_pos
      exact Or.inl ⟨_, hn, rfl⟩
    · obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hx |>.imp fun _ => id
      refine Or.inr (mem_iUnion₂.2 ⟨(fun q : unitSquare => S.1.coupon c q,
        labelArrow (S.1.label c)), hcp.superset ⟨c, rfl, IsSameCoupon.refl _⟩, ?_⟩)
      exact ⟨⟨q, (Icc_prod_eq (0 : ℝ × ℝ) 1).subset hq⟩, rfl⟩

end CGP.ModelBox

end
