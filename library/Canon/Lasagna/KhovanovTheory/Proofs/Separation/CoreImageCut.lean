/-
The image of a core filling in the trace of the unknot, cut along a smaller ball.
-/
import Canon.Lasagna.Transport
import Canon.Lemmas.Lasagna.DiagramReindex
import Canon.Lemmas.Kirby.ExoticTrace.Concordance.TraceEmbedding
import Canon.Lemmas.Lasagna.Cutting.Insertion
import Canon.Lemmas.Lasagna.Renumber
import Canon.Lemmas.Manifold.CapStraighten
import Canon.Lasagna.KhovanovTheory.Proofs.Separation.CoreAnnulus

/-!
# Cutting the image of a core filling

An embedding of traces given by a straightening carries a filling by a flat core to a filling
that outside the ball of half depth is the filling by the flat core of the target, with its
orientation and normal.  So it is cut there into that filling and a ribbon annulus.

## Main results

* `Lasagna.CoreImage.frames_normal_subset`: outside, the image is the flat core.
* `Lasagna.CoreImage.exists_ribbonAnnulus`: the cut.
-/

open Set Metric Function Filter Kirby.ExoticTrace
open scoped Topology ContDiff Manifold

noncomputable section

namespace Lasagna

namespace CoreImage

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
  {n : ℤ} {P : Straightening T n}
  {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {o : Manifold.Orientation (𝓡∂ 4) X}
  {g : EuclideanSpace ℝ (Fin 4) → X} {η : Fin 1 → ℂ × ℂ → X} {H : HandleChart o g η T}
  {W : Type} [TopologicalSpace W] [T2Space W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {o' : Manifold.Orientation (𝓡∂ 4) W}
  {g' : EuclideanSpace ℝ (Fin 4) → W} {η' : Fin 1 → ℂ × ℂ → W}
  {H' : HandleChart o' g' η' ((Knot.SphereTube.tube n).scale P.width P.width_pos.ne')} {f : X → W}
  {k : (Fin 1 → ℕ) × (Fin 1 → ℕ)}

/-- The radius of the ball of half depth along the copy of the strand `a`. -/
def cutRadius (P : Straightening T n) (a : Strand k) : ℝ :=
  (√(1 + ‖P.width • a.point‖ ^ 2))⁻¹ / 2

/-- The coordinates of a strand are real. -/
theorem point_im (a : Strand k) : a.point.im = 0 := by
  obtain ⟨i, x | x⟩ := a <;> simp [Strand.point]

/-- The ball of half depth is more than two fifths as large as the unit ball, and at most half. -/
theorem cutRadius_mem (P : Straightening T n) (a : Strand k) :
    cutRadius P a ∈ Ioc (2 / 5 : ℝ) (1 / 2) := by
  have h := P.four_fifths_lt_inv_sqrt a.norm_point_lt
  have h' := (inv_sqrt_mem (P.width • a.point)).2
  simp only [cutRadius]
  constructor <;> linarith

omit [T2Space X] [T2Space W] in
/-- The image of a point of the copy of the core: in the handle at depth at least `1/2`, in the
ball of half depth otherwise. -/
theorem image_core (hfA : ∀ q ∈ handleDomain, depth P.scale ‖q.1‖ < 1 → f (H 0 q) = g' (P.toBall q))
    (hfB : ∀ q ∈ handleDomain, 1 / 4 < depth P.scale ‖q.1‖ →
      f (H 0 q) = H' 0 ((core P.scale P.width q).1, q.2))
    (a : Strand k) {c : ℝ} (hc : c < 2) (hcd : depth P.scale c = 1 / 2) {y : ℂ} (hy : ‖y‖ < 2) :
    (‖y‖ ≤ c → f (H 0 (y, a.point)) = H' 0 ((core P.scale P.width (y, a.point)).1, a.point) ∧
      ‖(core P.scale P.width (y, a.point)).1‖ ≤ 2 - cutRadius P a) ∧
    (c ≤ ‖y‖ → f (H 0 (y, a.point)) = g' (P.toBall (y, a.point)) ∧
      ‖P.toBall (y, a.point)‖ ≤ cutRadius P a ∧
      (c < ‖y‖ → ‖P.toBall (y, a.point)‖ < cutRadius P a)) := by
  have hs := P.scale_pos
  have hs1 := P.scale_lt_one
  have hq : (y, a.point) ∈ handleDomain := HandleChart.mem_handleDomain hy a.norm_point_lt
  obtain ⟨hρ, -⟩ := cutRadius_mem P a
  have hμ0 := (inv_sqrt_mem (P.width • a.point)).1
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hd : 1 / 2 ≤ depth P.scale ‖y‖ :=
      hcd ▸ (strictAntiOn_depth hs hs1).antitoneOn hy hc h
    refine ⟨hfB (y, a.point) hq (show 1 / 4 < depth P.scale ‖y‖ by linarith), ?_⟩
    rw [norm_core_fst hs hs1 _ (q := (y, a.point)) hy]
    have := (strictMonoOn_rounding (P.width • a.point)).monotoneOn
      (show (1 / 2 : ℝ) ∈ Ici 0 by simp) (show depth P.scale ‖y‖ ∈ Ici 0 by simp; linarith) hd
    rw [rounding_of_le _ (by norm_num)] at this
    simp only [cutRadius]
    linarith
  · have hd : depth P.scale ‖y‖ ≤ 1 / 2 :=
      hcd ▸ (strictAntiOn_depth hs hs1).antitoneOn hc hy h
    refine ⟨hfA (y, a.point) hq (show depth P.scale ‖y‖ < 1 by linarith), ?_⟩
    rcases le_or_gt (depth P.scale ‖y‖) (1 / 4) with h4 | h4
    · have := P.norm_toBall_lt_third (q := (y, a.point)) hy a.norm_point_lt h4
      exact ⟨by linarith, fun _ => by linarith⟩
    · rw [P.toBall_eq_rounded (q := (y, a.point)) (show depth P.scale ‖y‖ < 1 by linarith) h4 hy
        a.norm_point_lt, norm_smul, norm_eq_of_mem_sphere, mul_one,
        Real.norm_of_nonneg (mul_nonneg (by linarith) hμ0.le)]
      refine ⟨?_, fun hlt => ?_⟩
      · simp only [cutRadius]
        rw [div_eq_mul_one_div, mul_comm _ (1 / 2 : ℝ)]
        exact mul_le_mul_of_nonneg_right hd hμ0.le
      · simp only [cutRadius]
        rw [div_eq_mul_one_div, mul_comm _ (1 / 2 : ℝ)]
        exact mul_lt_mul_of_pos_right (hcd ▸ strictAntiOn_depth hs hs1 hc hy hlt) hμ0

omit [T2Space X] [T2Space W] in
/-- The differential of the embedding along the copy of the core, at depth more than `1/4`. -/
theorem tangentMap_push (hf : ∀ q ∈ handleDomain, MDifferentiableAt (𝓡∂ 4) (𝓡∂ 4) f (H 0 q))
    (hfB : ∀ q ∈ handleDomain, 1 / 4 < depth P.scale ‖q.1‖ →
      f (H 0 q) = H' 0 ((core P.scale P.width q).1, q.2))
    {q : ℂ × ℂ} (hq : q ∈ handleDomain) (hd : 1 / 4 < depth P.scale ‖q.1‖)
    (hq' : ((core P.scale P.width q).1, q.2) ∈ handleDomain) (x : ℂ × ℂ) :
    tangentMap (𝓡∂ 4) (𝓡∂ 4) f (H.push 0 q x) =
      H'.push 0 ((core P.scale P.width q).1, q.2)
        (fderiv ℝ (fun p => (core P.scale P.width p).1) q x, x.2) := by
  set G : ℂ × ℂ → ℂ × ℂ := fun p => ((core P.scale P.width p).1, p.2)
  have hG : HasFDerivAt G ((fderiv ℝ (fun p => (core P.scale P.width p).1) q).prod
      (ContinuousLinearMap.snd ℝ ℂ ℂ)) q :=
    ((contDiff_fst_core _ _).differentiable (by simp) q).hasFDerivAt.prodMk hasFDerivAt_snd
  have he : f ∘ H 0 =ᶠ[𝓝 q] H' 0 ∘ G := by
    filter_upwards [HandleChart.isOpen_handleDomain.mem_nhds hq,
      ((contDiff_depth P.scale).continuous.comp continuous_fst.norm).continuousAt.preimage_mem_nhds
        (Ioi_mem_nhds hd)] with p hp hpd using hfB p hp hpd
  simp only [HandleChart.push]
  rw [← tangentMap_comp_at (⟨q, x⟩ : TangentBundle 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ)) (hf q hq)
    (H.mdifferentiableAt 0 hq)]
  simp only [tangentMap]
  rw [he.mfderiv_eq, he.self_of_nhds]
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  show mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) (H' 0 ∘ G) q x = _
  rw [mfderiv_comp q (H'.mdifferentiableAt 0 hq') hG.differentiableAt.mdifferentiableAt,
    hG.hasMFDerivAt.mfderiv]
  rfl

variable {ρ : ℝ} {F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) X) fun _ : Fin 1 => cable T k}
  {G : Filling o' (OrientedFramedLink.empty (𝓡∂ 4) W) fun _ : Fin 1 => cable T k}
  {C : Filling o' (OrientedFramedLink.empty (𝓡∂ 4) W) fun _ : Fin 1 =>
    cable ((Knot.SphereTube.tube n).scale P.width P.width_pos.ne') k}
  {a : Strand k} {c : ℝ}

/-- **Outside the ball of half depth the image is the flat core**, with its frames and normal. -/
theorem frames_normal_subset (hk : ∀ a', a' = a)
    (hf : ∀ q ∈ handleDomain, MDifferentiableAt (𝓡∂ 4) (𝓡∂ 4) f (H 0 q))
    (hfB : ∀ q ∈ handleDomain, 1 / 4 < depth P.scale ‖q.1‖ →
      f (H 0 q) = H' 0 ((core P.scale P.width q).1, q.2))
    (hc : c ∈ Icc (0 : ℝ) (3 / 2)) (hcd : depth P.scale c = 1 / 2) (hF : H.IsCores (1 / 2) F)
    (hG : IsImageUnder f F.ball F.surface G.ball G.surface)
    (hC : H'.IsCores (cutRadius P a) C) :
    C.surface.carrier ⊆ G.surface.carrier ∧ C.surface.frames ⊆ G.surface.frames ∧
      C.surface.normal ⊆ G.surface.normal := by
  have hs := P.scale_pos
  have hs1 := P.scale_lt_one
  have ha : a.1 = 0 := Subsingleton.elim _ _
  obtain ⟨hρ, -⟩ := cutRadius_mem P a
  -- the preimage of a point
  have hpre : ∀ w : ℂ, ‖w‖ ≤ 2 - cutRadius P a → ∃ y : ℂ, ‖y‖ ≤ 2 - 1 / 2 ∧ ‖y‖ < 2 ∧
      (y, a.point) ∈ handleDomain ∧ 1 / 4 < depth P.scale ‖y‖ ∧
      (core P.scale P.width (y, a.point)).1 = w ∧ (w, a.point) ∈ handleDomain := fun w hw => by
    obtain ⟨y, hy, he⟩ := exists_fst_core_eq P.scale P.width a.point hc.1 hcd hw
    have hy2 : ‖y‖ < 2 := by linarith [hc.2]
    refine ⟨y, by linarith [hc.2], hy2, HandleChart.mem_handleDomain hy2 a.norm_point_lt, ?_, he,
      HandleChart.mem_handleDomain (by linarith) a.norm_point_lt⟩
    have := (strictAntiOn_depth hs hs1).antitoneOn hy2 (show c ∈ Iio 2 by simp; linarith [hc.2]) hy
    linarith
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rw [hC.2.2.1] at hx
    obtain ⟨a', w, hw, rfl⟩ := hx
    obtain rfl := hk a'
    obtain ⟨y, hy, -, hyD, hyd, he, -⟩ := hpre w hw
    refine hG.2.1 ▸ ⟨H 0 (y, a'.point), ?_, ?_⟩
    · rw [hF.2.2.1]
      exact ⟨a', y, hy, by rw [ha]⟩
    · rw [hfB _ hyD hyd, he, ha]
  · rw [hC.2.2.2.1] at hx
    obtain ⟨a', w, u, v, hw, hdet, rfl⟩ := hx
    obtain rfl := hk a'
    obtain ⟨y, hy, hy2, hyD, hyd, he, hwD⟩ := hpre w hw
    set L := fderiv ℝ (fun y => (core P.scale P.width (y, a'.point)).1) y with hL
    have hLd : 0 < L.det := det_fderiv_fst_core_pos hs hs1 P.width_pos _ hy2
    have hLb : Bijective L := Manifold.bijective_of_det_ne_zero_complex hLd.ne'
    have hLe : ∀ z : ℂ, fderiv ℝ (fun p => (core P.scale P.width p).1) (y, a'.point) (z, 0) =
        L z := fun z => by
      have h := HasFDerivAt.comp (g := fun p => (core P.scale P.width p).1) y
        ((contDiff_fst_core _ _).differentiable (by simp) (y, a'.point)).hasFDerivAt
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) y a'.point)
      rw [hL]
      exact (DFunLike.congr_fun h.fderiv z).symm
    obtain ⟨u', rfl⟩ := hLb.2 u
    obtain ⟨v', rfl⟩ := hLb.2 v
    refine hG.2.2.1 ▸ ⟨(H.push 0 (y, a'.point) (u', 0), H.push 0 (y, a'.point) (v', 0)), ?_, ?_⟩
    · rw [hF.2.2.2.1]
      refine ⟨a', y, u', v', hy, ?_, by rw [ha]⟩
      have h := Manifold.complexCross_map L u' v'
      simp only [Manifold.complexCross] at h
      rw [h, mul_left_comm] at hdet
      exact neg_of_mul_neg_right hdet hLd.le
    · have hwD' : ((core P.scale P.width (y, a'.point)).1, a'.point) ∈ handleDomain := he ▸ hwD
      simp only [Prod.map_apply]
      rw [tangentMap_push hf hfB hyD hyd hwD', tangentMap_push hf hfB hyD hyd hwD', hLe, hLe,
        he, ha]
  · rw [hC.2.2.2.2] at hx
    obtain ⟨a', w, hw, rfl⟩ := hx
    obtain rfl := hk a'
    obtain ⟨y, hy, hy2, hyD, hyd, he, hwD⟩ := hpre w hw
    refine hG.2.2.2 ▸ ⟨H.push 0 (y, a'.point) (0, Complex.I), ?_, ?_⟩
    · rw [hF.2.2.2.2]
      exact ⟨a', y, hy, by rw [ha]⟩
    · have hwD' : ((core P.scale P.width (y, a'.point)).1, a'.point) ∈ handleDomain := he ▸ hwD
      rw [tangentMap_push hf hfB hyD hyd hwD',
        fderiv_fst_core_vertical P.scale P.width y (point_im a'), he, ha]

/-- **The cut of the image of a core filling**: a ribbon annulus in the ball of half depth and a
filling with the points of the flat core outside it. -/
theorem exists_ribbonAnnulus (hT : T.PreservesOrientation (Manifold.sphereOrientation 3))
    (hk : ∀ a', a' = a)
    (hrib : ∀ z, z ≠ 0 → ‖z‖ < 1 → IsRibbonAt (fun y => P.disc (tilt P.width n a.point y)) z)
    (hW : IsHandleMaps o' ((Knot.SphereTube.tube n).scale P.width P.width_pos.ne') g' η')
    (hf : ∀ q ∈ handleDomain, MDifferentiableAt (𝓡∂ 4) (𝓡∂ 4) f (H 0 q))
    (hball : ∀ p, ‖p‖ < 1 → f (g p) = g' (P.scale • p))
    (hfA : ∀ q ∈ handleDomain, depth P.scale ‖q.1‖ < 1 → f (H 0 q) = g' (P.toBall q))
    (hfB : ∀ q ∈ handleDomain, 1 / 4 < depth P.scale ‖q.1‖ →
      f (H 0 q) = H' 0 ((core P.scale P.width q).1, q.2))
    (hF : H.IsCores (1 / 2) F) (hG : IsImageUnder f F.ball F.surface G.ball G.surface)
    (hC : H'.IsCores (cutRadius P a) C) :
    ∃ (D : Diagram (fun _ : Fin 1 => cable T k)
        (cable ((Knot.SphereTube.tube n).scale P.width P.width_pos.ne') k))
      (G₁ : Filling o' (OrientedFramedLink.empty (𝓡∂ 4) W)
        (Sum.elim (fun _ : Fin 1 => cable T k) (Fin.elim0 : Fin 0 → SphereLink)))
      (F₂ : Filling o' (OrientedFramedLink.empty (𝓡∂ 4) W) fun i : Option (Fin 0) =>
        i.elim (cable ((Knot.SphereTube.tube n).scale P.width P.width_pos.ne') k) Fin.elim0),
      IsInsertion D F₂.ball F₂.surface G₁.ball G₁.surface ∧
        G₁.ball (.inl 0) = G.ball 0 ∧ G₁.surface = G.surface ∧ F₂.ball none = C.ball 0 ∧
        F₂.surface.carrier = H'.coreCarrier k (cutRadius P a) ∧
        (D.reindex (Equiv.ofUnique Unit (Fin 1))).IsRibbonAnnulus := by
  have hs := P.scale_pos
  have hs1 := P.scale_lt_one
  obtain ⟨hρ, hρ2⟩ := cutRadius_mem P a
  have hρ0 : 0 < cutRadius P a := by linarith
  have ha : a.1 = 0 := Subsingleton.elim _ _
  obtain ⟨c, hc, hcd⟩ := intermediate_value_Icc' (show (1 / 2 : ℝ) ≤ 1 by norm_num)
    (contDiff_depth P.scale).continuous.continuousOn
    (show (1 / 2 : ℝ) ∈ Icc (depth P.scale 1) (depth P.scale (1 / 2)) by
      rw [depth_of_ge _ le_rfl, depth_of_le _ le_rfl]
      constructor <;> linarith [P.mul_scale, P.width_le])
  have hc1 : c < 1 := hc.2.lt_of_ne fun h => by
    rw [h, depth_of_ge _ le_rfl] at hcd
    linarith [P.mul_scale, P.width_le]
  have hcI : c ∈ Icc (0 : ℝ) (3 / 2) := ⟨by linarith [hc.1], by linarith⟩
  obtain ⟨hsub, hfr, hn⟩ := frames_normal_subset hk hf hfB hcI hcd hF hG hC
  set b := C.ball 0
  have hb : ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, b.toFun p = g' (cutRadius P a • p) :=
    hC.2.1
  have hinj := hW.injOn_ball
  have hmem : ∀ u : EuclideanSpace ℝ (Fin 4), ‖u‖ ≤ cutRadius P a →
      (cutRadius P a)⁻¹ • u ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 ∧
        b.toFun ((cutRadius P a)⁻¹ • u) = g' u ∧
        (‖u‖ < cutRadius P a → g' u ∈ b.toFun '' Metric.ball 0 1) := fun u hu => by
    have h1 : ‖(cutRadius P a)⁻¹ • u‖ = ‖u‖ / cutRadius P a := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hρ0.le, inv_mul_eq_div]
    have h2 : (cutRadius P a)⁻¹ • u ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
      mem_closedBall_zero_iff.2 (h1 ▸ (div_le_one hρ0).2 hu)
    have h3 : b.toFun ((cutRadius P a)⁻¹ • u) = g' u := by
      rw [hb _ h2, smul_inv_smul₀ hρ0.ne']
    exact ⟨h2, h3, fun hlt =>
      ⟨_, mem_ball_zero_iff.2 (h1 ▸ (div_lt_one hρ0).2 hlt), h3⟩⟩
  -- the points of the image
  have hcar : ∀ x, x ∈ G.surface.carrier ↔
      ∃ y : ℂ, ‖y‖ ≤ 3 / 2 ∧ f (H 0 (y, a.point)) = x := fun x => by
    rw [← hG.2.1, hF.2.2.1]
    constructor
    · rintro ⟨_, ⟨a', y, hy, rfl⟩, rfl⟩
      obtain rfl := hk a'
      exact ⟨y, by linarith, by rw [ha]⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨_, ⟨a, y, by linarith, by rw [ha]⟩, rfl⟩
  have hCdis : ∀ x ∈ C.surface.carrier, x ∉ b.toFun '' Metric.ball 0 1 := fun x hx hxb => by
    obtain ⟨p, -, rfl⟩ := (C.inter_image' 0).subset ⟨hx, image_mono ball_subset_closedBall hxb⟩
    exact b.sphereMap_notMem_image_ball p hxb
  have hdiff : G.surface.carrier \ b.toFun '' Metric.ball 0 1 = C.surface.carrier := by
    refine subset_antisymm (fun x ⟨hx, hxb⟩ => ?_) fun x hx => ⟨hsub hx, hCdis x hx⟩
    obtain ⟨y, hy, rfl⟩ := (hcar x).1 hx
    rcases le_or_gt ‖y‖ c with h | h
    · obtain ⟨he, hle⟩ := (image_core hfA hfB a (by linarith) hcd (by linarith)).1 h
      rw [hC.2.2.1, he]
      exact ⟨a, _, hle, by rw [ha]⟩
    · obtain ⟨he, hle, hlt⟩ := (image_core hfA hfB a (by linarith) hcd (by linarith)).2 h.le
      exact absurd (he ▸ (hmem _ hle).2.2 (hlt h)) hxb
  have hcross : G.surface.Crosses b
      (cable ((Knot.SphereTube.tube n).scale P.width P.width_pos.ne') k) := by
    obtain ⟨h1, h2, h3⟩ := C.crosses' 0
    refine ⟨?_, fun v hv => ?_, h3.trans hn⟩
    · rw [← h1, ← hdiff]
      refine subset_antisymm (fun x hx => ⟨⟨hx.1, ?_⟩, hx.2⟩) fun x hx => ⟨hx.1.1, hx.2⟩
      obtain ⟨p, rfl⟩ := hx.2
      exact b.sphereMap_notMem_image_ball p
    · obtain ⟨u, hu, huf⟩ := h2 v hv
      exact ⟨u, hu, hfr huf⟩
  -- cutting
  obtain ⟨G₁, hG₁b, hG₁S⟩ := G.exists_reindex
    (L' := Sum.elim (fun _ : Fin 1 => cable T k) (Fin.elim0 : Fin 0 → SphereLink))
    (Equiv.sumEmpty (Fin 1) (Fin 0)) fun i => by
      rcases i with i | i
      · rfl
      · exact i.elim0
  have hG0 : G₁.ball (.inl 0) = G.ball 0 := hG₁b _
  have hgball : ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (G.ball 0).toFun p = g' ((P.scale / 2) • p) := fun p hp => by
    have hp1 := mem_closedBall_zero_iff.1 hp
    rw [hG.1 0 p hp, hF.2.1 p hp, hball _ (by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith), smul_smul, mul_one_div]
  have hsmall : ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      ‖(P.scale / 2) • p‖ < cutRadius P a := fun p hp => by
    rw [norm_smul, Real.norm_of_nonneg (by linarith)]
    have hp1 := mem_closedBall_zero_iff.1 hp
    nlinarith [P.mul_scale, P.width_le, norm_nonneg p]
  obtain ⟨D, F₂, hins, hnone, -, hF₂c, -, -, hDc⟩ := G₁.exists_insertion_of_crosses b
    (cable ((Knot.SphereTube.tube n).scale P.width P.width_pos.ne') k)
    (fun x hx => absurd hx (by simp [OrientedFramedLink.empty, OrientedFramedLink.carrier]))
    (fun j => by
      rw [Subsingleton.elim j 0, hG0]
      rintro _ ⟨p, hp, rfl⟩
      rw [hgball p hp]
      exact (hmem _ (hsmall p hp).le).2.2 (hsmall p hp))
    (fun i => i.elim0) (hG₁S ▸ hcross)
  refine ⟨D, G₁, F₂, hins, hG0, hG₁S, hnone, by rw [hF₂c, hG₁S, hdiff, hC.2.2.1], ?_⟩
  refine P.isRibbonAnnulus_of_carrier hT a hk hrib (ρ₀ := cutRadius P a) rfl
    (show 0 < c by linarith [hc.1]) hc1 hcd (fun p hp => ?_) ?_
  · have hDp := ball_subset_closedBall (D.image_subset' 0 (mem_image_of_mem _ hp))
    have e := hins.1 0 p hp
    rw [hG0, hgball p hp, hnone, hb _ hDp] at e
    have hle : ∀ q ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
        cutRadius P a • q ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun q hq => by
      rw [mem_closedBall_zero_iff] at hq ⊢
      rw [norm_smul, Real.norm_of_nonneg hρ0.le]
      nlinarith [norm_nonneg q]
    have e' := hinj (mem_closedBall_zero_iff.2 (by linarith [hsmall p hp])) (hle _ hDp) e
    show (D.ball 0).toFun p = _
    rw [← smul_right_injective _ hρ0.ne' |>.eq_iff, ← e', smul_smul]
    congr 1
    field_simp
  · show D.surface.carrier = _
    have himg : b.toFun '' D.surface.carrier = b.toFun ''
        ((fun w => (cutRadius P a)⁻¹ • P.toBall (w, a.point)) '' {w | ‖w‖ ∈ Icc c (3 / 2)}) := by
      rw [hDc, hG₁S]
      refine subset_antisymm ?_ ?_
      · rintro x ⟨hx, hxb⟩
        obtain ⟨y, hy, rfl⟩ := (hcar x).1 hx
        rcases lt_or_ge ‖y‖ c with h | h
        · -- inside the handle the image misses the ball
          exfalso
          obtain ⟨he, hle⟩ := (image_core hfA hfB a (by linarith) hcd (by linarith)).1 h.le
          obtain ⟨p, hp, hpe⟩ := hxb
          have hp' : ‖cutRadius P a • p‖ ≤ cutRadius P a := by
            rw [norm_smul, Real.norm_of_nonneg hρ0.le]
            exact mul_le_of_le_one_right hρ0.le (mem_closedBall_zero_iff.1 hp)
          rw [hb p hp, he] at hpe
          rcases le_or_gt ‖(core P.scale P.width (y, a.point)).1‖ 1 with h1 | h1
          · exact H'.notMem_ball' 0 _ _ h1 a.norm_point_lt
              ⟨_, mem_ball_zero_iff.2 (by linarith), hpe⟩
          · obtain ⟨u, hu, he', -⟩ := chart_eq_ball H' h1.le
              (q := ((core P.scale P.width (y, a.point)).1, a.point))
              (HandleChart.mem_handleDomain (by linarith) a.norm_point_lt)
            rw [he'] at hpe
            have e := hinj (mem_closedBall_zero_iff.2 (by linarith))
              (mem_closedBall_zero_iff.2 (by rw [hu]; linarith)) hpe
            have hn : ‖u‖ = ‖cutRadius P a • p‖ := by rw [e]
            rw [hu, norm_core_fst hs hs1 _ (q := (y, a.point)) (by linarith), sub_sub_cancel] at hn
            have hd : 1 / 2 < depth P.scale ‖y‖ :=
              hcd ▸ strictAntiOn_depth hs hs1 (show ‖y‖ ∈ Iio 2 by simp; linarith)
                (show c ∈ Iio 2 by simp; linarith) h
            have := strictMonoOn_rounding (P.width • a.point) (show (1 / 2 : ℝ) ∈ Ici 0 by simp)
              (show depth P.scale ‖y‖ ∈ Ici 0 by simp; linarith) hd
            simp only [rounding_of_le _ (show (1 / 2 : ℝ) ≤ 1 by norm_num)] at this
            simp only [cutRadius] at hp' hn
            linarith
        · obtain ⟨he, hle, -⟩ := (image_core hfA hfB a (by linarith) hcd (by linarith)).2 h
          exact ⟨_, ⟨y, ⟨h, hy⟩, rfl⟩, (hmem _ hle).2.1.trans he.symm⟩
      · rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        obtain ⟨he, hle, -⟩ :=
          (image_core hfA hfB a (by linarith) hcd (by linarith [hy.2])).2 hy.1
        exact ⟨(hcar _).2 ⟨y, hy.2, he.trans (hmem _ hle).2.1.symm⟩,
          mem_image_of_mem _ (hmem _ hle).1⟩
    refine (b.injOn_closedBall.image_eq_image_iff D.carrier_subset' ?_).1 himg
    rintro _ ⟨y, hy, rfl⟩
    exact (hmem _ ((image_core hfA hfB a (by linarith) hcd (by linarith [hy.2])).2 hy.1).2.1).1

end CoreImage

end Lasagna

end
