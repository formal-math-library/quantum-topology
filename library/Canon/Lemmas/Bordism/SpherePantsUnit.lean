/-
The unit law for the sphere times surfaces.
-/
import Canon.Bordism.EulerTheory
import Canon.Lemmas.Bordism.EulerCharGluing
import Canon.Lemmas.Bordism.GluckCriterion.DomainSum
import Canon.Lemmas.Bordism.SpherePants
import Canon.Lemmas.Bordism.SumEulerCharacteristic
import Canon.Lemmas.Manifold.CircleProdPair
import Canon.Lemmas.Manifold.DiscTheoremLarge

/-!
# The unit law for the sphere times surfaces

Fill one hole of the sphere times the pair of pants with `S² × D²`.  What is left is the sphere
times an annulus, which is the cylinder over `S² × S¹`.  So in every four-dimensional field theory
the vector of `S² × D²` is a unit for the product of the sphere times the pair of pants.  In the
Euler characteristic theories the weights of the two pieces are `exp (2 κ)` and `exp (-2 κ)`.

## Main results

* `BordismB.exists_isDomain_annulus`: the sphere times an annulus is a domain of the cylinder.
* `BordismB.mk_comp_mk_eq_id_of_pants`: filling one hole gives the cylinder.
* `BordismB.TQFT.map_pants_unit`: the unit law in every theory.
* `BordismB.eulerWeight_sphereDisc`, `BordismB.eulerWeight_spherePants`: the weights.
-/

open Set Function Filter Topology Metric CategoryTheory MonoidalCategory Functor.LaxMonoidal
open scoped Manifold ContDiff TensorProduct

noncomputable section

universe u

namespace BordismB

variable {Y : ClosedOrientedManifold 3} {e : Y.carrier ≃ₘ^∞⟮𝓡 3, (𝓡 2).prod (𝓡 1)⟯
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle}

/-- The image of the open unit disc bundle under a scaling of the fibres. -/
theorem image_fibreScale_ball (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) :
    fibreScale c r '' {q | ‖q.2‖ < 1} = univ ×ˢ ball c r := by
  ext q
  simp only [mem_prod, mem_univ, true_and, mem_ball, dist_eq_norm]
  constructor
  · rintro ⟨p, (hp : ‖p.2‖ < 1), rfl⟩
    show ‖c + r • p.2 - c‖ < r
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
    exact mul_lt_of_lt_one_right hr hp
  · intro hq
    refine ⟨(q.1, r⁻¹ • (q.2 - c)), ?_, Prod.ext rfl (by
      show c + r • r⁻¹ • (q.2 - c) = q.2
      rw [smul_inv_smul₀ hr.ne', add_sub_cancel])⟩
    show ‖r⁻¹ • (q.2 - c)‖ < 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le)]
    exact (inv_mul_lt_one₀ hr).2 hq

/-- The image of the closed unit disc bundle under a scaling of the fibres. -/
theorem image_fibreScale_closedBall (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) :
    fibreScale c r '' univ ×ˢ closedBall 0 1 = univ ×ˢ closedBall c r := by
  ext q
  simp only [mem_image, mem_prod, mem_univ, true_and, mem_closedBall, dist_eq_norm, sub_zero]
  constructor
  · rintro ⟨p, hp, rfl⟩
    show ‖c + r • p.2 - c‖ ≤ r
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_right hr.le hp
  · intro hq
    refine ⟨(q.1, r⁻¹ • (q.2 - c)), ?_, Prod.ext rfl (by
      show c + r • r⁻¹ • (q.2 - c) = q.2
      rw [smul_inv_smul₀ hr.ne', add_sub_cancel])⟩
    show ‖r⁻¹ • (q.2 - c)‖ ≤ 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le)]
    exact (inv_mul_le_one₀ hr).2 hq

/-- The sphere times an annulus is a domain of the cylinder. -/
theorem exists_isDomain_annulus
    (he : Y.orientation.Preserves ((Manifold.sphereOrientation 2).prod Surface.circleOrientation) e)
    (c : EuclideanSpace ℝ (Fin 2)) {r s : ℝ} (hr : 0 < r) (hs : r < s) :
    ∃ ι : (cylinder Y).carrier →
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2),
      IsDomain ((Manifold.sphereOrientation 2).prod (Manifold.Orientation.euclidean 2))
          (cylinder Y) ι ∧
        range ι = univ ×ˢ (closedBall c s \ ball c r) ∧
        (∀ y, ι ((cylinder Y).inEnd y) =
          ((e y).1, c + r • Complex.orthonormalBasisOneI.repr ((e y).2 : ℂ))) ∧
        ∀ y, ι ((cylinder Y).outEnd y) =
          ((e y).1, c + s • Complex.orthonormalBasisOneI.repr ((e y).2 : ℂ)) := by
  have ha : 0 < s - r := sub_pos.2 hs
  have hpos : ∀ p : ℝ × Y.carrier, p.1 ∈ Ioo (-(r / (s - r))) 2 → 0 < r + (s - r) * p.1 :=
    fun p hp => by
      have := (lt_div_iff₀ ha).1 (show -p.1 < r / (s - r) by linarith [hp.1])
      linarith
  have hF := fun q => fibreScale_spec (c := c) one_pos q
  obtain ⟨ι, hι, hιr, hιi, hιo⟩ := exists_isDomain_cylinder (L := Y)
    (β := fibreScale c 1 ∘ sphereBand e ∘ Prod.map (fun t : ℝ => r + (s - r) * t) id)
    (a := -(r / (s - r))) (b := 2) (neg_neg_of_pos (div_pos hr ha)) (by norm_num)
    (fun p hp => IsLocalDiffeomorphAt.comp _ _ (sphereBand_affine_spec he ha (hpos p hp)).1
      (hF _).1)
    (fun p hp q hq h => by
      have h1 := injOn_sphereBand (hpos p hp) (hpos q hq) (injective_fibreScale one_pos h)
      exact Prod.ext (mul_left_cancel₀ ha.ne' (add_left_cancel (congrArg Prod.fst h1)))
        (congrArg Prod.snd h1 :))
    (fun p hp => Manifold.Orientation.PreservesAt.comp (hF _).2
      (sphereBand_affine_spec he ha (hpos p hp)).2 ((hF _).1.contMDiffAt.mdifferentiableAt (by simp))
      ((sphereBand_affine_spec he ha (hpos p hp)).1.contMDiffAt.mdifferentiableAt (by simp)))
  refine ⟨ι, hι, ?_, fun y => (hιi y).trans (by simp [fibreScale, sphereBand]),
    fun y => (hιo y).trans (by simp [fibreScale, sphereBand])⟩
  rw [hιr]
  ext q
  simp only [mem_prod, mem_univ, true_and, Set.mem_sdiff, mem_closedBall, mem_ball, dist_eq_norm,
    not_lt]
  constructor
  · rintro ⟨⟨t, y⟩, ⟨⟨ht0, ht1⟩, -⟩, rfl⟩
    have h1 : 0 ≤ (s - r) * t := mul_nonneg ha.le ht0
    have h2 : (s - r) * t ≤ s - r := mul_le_of_le_one_right ha.le ht1
    have h3 : ‖(fibreScale c 1 (sphereBand e (r + (s - r) * t, y))).2 - c‖ = r + (s - r) * t := by
      show ‖c + (1 : ℝ) • (sphereBand e (r + (s - r) * t, y)).2 - c‖ = _
      rw [one_smul, add_sub_cancel_left]
      exact norm_sphereBand_snd (by show 0 ≤ r + (s - r) * t; linarith)
    show ‖(fibreScale c 1 (sphereBand e (r + (s - r) * t, y))).2 - c‖ ≤ s ∧
      r ≤ ‖(fibreScale c 1 (sphereBand e (r + (s - r) * t, y))).2 - c‖
    rw [h3]
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    have h0 : q.2 - c ≠ 0 := norm_pos_iff.1 (hr.trans_le h2)
    obtain ⟨y, hy⟩ := exists_sphereBand_eq (e := e) (q := (q.1, q.2 - c)) h0
    refine ⟨((‖q.2 - c‖ - r) / (s - r), y), ⟨⟨div_nonneg (by linarith) ha.le,
      (div_le_one ha).2 (by linarith)⟩, trivial⟩, ?_⟩
    show fibreScale c 1 (sphereBand e (r + (s - r) * ((‖q.2 - c‖ - r) / (s - r)), y)) = q
    rw [mul_div_cancel₀ _ ha.ne', add_sub_cancel, hy]
    exact Prod.ext rfl (by show c + (1 : ℝ) • (q.2 - c) = q.2; rw [one_smul, add_sub_cancel])

variable {W : BordismB (ClosedOrientedManifold.empty 3) Y}
  {ι : W.carrier → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2)}
  {P : BordismB (Y.sum Y) Y}
  {ι' : P.carrier → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2)}
  (he : Y.orientation.Preserves ((Manifold.sphereOrientation 2).prod Surface.circleOrientation) e)
  (hW : IsDomain ((Manifold.sphereOrientation 2).prod (Manifold.Orientation.euclidean 2)) W ι ∧
    range ι = univ ×ˢ closedBall 0 1 ∧
    ∀ y, ι (W.outEnd y) = ((e y).1, Complex.orthonormalBasisOneI.repr ((e y).2 : ℂ)))
  (hP : IsDomain ((Manifold.sphereOrientation 2).prod (Manifold.Orientation.euclidean 2)) P ι' ∧
    range ι' = univ ×ˢ (closedBall 0 1 \ (ball (EuclideanSpace.single 0 (-(1 / 2))) (1 / 4) ∪
      ball (EuclideanSpace.single 0 (1 / 2)) (1 / 4))) ∧
    (∀ y, ι' (P.inEnd (Sum.inl y)) = ((e y).1, EuclideanSpace.single 0 (-(1 / 2)) +
      (1 / 4 : ℝ) • Complex.orthonormalBasisOneI.repr ((e y).2 : ℂ))) ∧
    (∀ y, ι' (P.inEnd (Sum.inr y)) = ((e y).1, EuclideanSpace.single 0 (1 / 2) +
      (1 / 4 : ℝ) • Complex.orthonormalBasisOneI.repr ((e y).2 : ℂ))) ∧
    ∀ y, ι' (P.outEnd y) = ((e y).1, Complex.orthonormalBasisOneI.repr ((e y).2 : ℂ)))

include he hW hP in
/-- **Filling one hole gives the cylinder.**  `S² × D²` beside the cylinder, followed by the sphere
times the pair of pants, is the sphere times an annulus. -/
theorem mk_comp_mk_eq_id_of_pants
    (hf : Y.orientation.Preserves ((ClosedOrientedManifold.empty 3).sum Y).orientation
      (ClosedOrientedManifold.emptySum Y).symm) :
    (Hom.mk ((W.sum (cylinder Y)).relabelIn (ClosedOrientedManifold.emptySum Y).symm hf)).comp
      (Hom.mk P) = Hom.id Y := by
  let c : ℝ → EuclideanSpace ℝ (Fin 2) := fun a => EuclideanSpace.single 0 a
  have hc : ∀ a, ‖c a‖ = |a| := fun a => by
    rw [PiLp.norm_single 2 (fun _ : Fin 2 => ℝ), Real.norm_eq_abs]
  have hc12 : ‖c (1 / 2)‖ = 1 / 2 := (hc _).trans (abs_of_pos (by norm_num))
  have hdist : ‖c (-(1 / 2)) - c (1 / 2)‖ = 1 := by
    have : c (-(1 / 2)) - c (1 / 2) = c (-1) := by
      ext i
      fin_cases i <;> norm_num [c]
    rw [this, hc]
    norm_num
  have hunit : ∀ θ : Circle, ‖Complex.orthonormalBasisOneI.repr (θ : ℂ)‖ = 1 := fun θ => by
    rw [LinearIsometryEquiv.norm_map, Circle.norm_coe]
  have : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2)) :=
    ⟨(⟨EuclideanSpace.single 0 1, by simp⟩, 0)⟩
  -- `S² × D²` less a small tube about the centre of the second hole
  obtain ⟨-, Q, -, κ, -, -, hQ, -, hQr, -, hQi, -, hQo⟩ := hW.1.exists_cut_tube
    (F := fibreScale (c (1 / 2)) (1 / 16)) (isRadialCollar_sphereBand he)
    (fun q => (fibreScale_spec (by norm_num) q).1) (injective_fibreScale (by norm_num))
    (Manifold.Orientation.preserves_iff_forall_preservesAt.2 fun q =>
      (fibreScale_spec (by norm_num) q).2)
    (fun q _ hq => by
      rw [hW.2.1]
      refine mem_of_superset ((isOpen_univ.prod isOpen_ball).mem_nhds ⟨mem_univ _, ?_⟩)
        (prod_mono subset_rfl ball_subset_closedBall)
      have h := norm_add_le (c (1 / 2)) ((1 / 16 : ℝ) • q.2)
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), hc12] at h
      rw [mem_ball_zero_iff]
      show ‖c (1 / 2) + (1 / 16 : ℝ) • q.2‖ < 1
      linarith)
    (fun x => isEmptyElim x)
    (fun y q hq h => by
      have h1 := congrArg (fun x => ‖x.2‖) (h.trans (hW.2.2 y))
      have h2 := norm_add_le (c (1 / 2)) ((1 / 16 : ℝ) • q.2)
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), hc12] at h2
      have h3 : ‖c (1 / 2) + (1 / 16 : ℝ) • q.2‖ = 1 := h1.trans (hunit _)
      linarith)
  rw [image_fibreScale_ball _ (by norm_num), hW.2.1] at hQr
  have hQi' : ∀ y, κ (Q.inEnd y) = ((e y).1,
      c (1 / 2) + (1 / 16 : ℝ) • Complex.orthonormalBasisOneI.repr ((e y).2 : ℂ)) := fun y =>
    (hQi y).trans (by simp [fibreScale, sphereBand])
  have hQo' : ∀ y, κ (Q.outEnd y) =
      ((e y).1, Complex.orthonormalBasisOneI.repr ((e y).2 : ℂ)) := fun y =>
    (hQo y).trans (hW.2.2 y)
  -- it is the cylinder: move the tube to the middle
  have hQid : Hom.mk Q = Hom.id Y := by
    obtain ⟨g, hgo, ⟨K, -, hKs, hgK⟩, hgf⟩ :=
      Manifold.exists_diffeomorph_eqOn_closedBall_of_isPreconnected (I := 𝓡 2)
        (M := EuclideanSpace ℝ (Fin 2)) (n := 2) (Manifold.Orientation.euclidean 2)
        (W := ball 0 1) isOpen_ball (convex_ball 0 1).isPreconnected
        (fun x _ => BoundarylessManifold.isInteriorPoint) (r := 1) (b := 2) one_pos one_lt_two
        (f := fun v => c (1 / 2) + (1 / 16 : ℝ) • v) (f' := fun v => 0 + (1 / 16 : ℝ) • v)
        (fun v => (planeScale_spec (by norm_num) v).1)
        ((add_right_injective _).comp (smul_right_injective _ (by norm_num))).injOn
        (fun v => (planeScale_spec (by norm_num) v).2)
        (fun v hv => by
          have h := norm_add_le (c (1 / 2)) ((1 / 16 : ℝ) • v)
          rw [norm_smul, Real.norm_of_nonneg (by norm_num), hc12] at h
          rw [mem_ball_zero_iff] at hv ⊢
          linarith)
        (fun v => (planeScale_spec (by norm_num) v).1)
        ((add_right_injective _).comp (smul_right_injective _ (by norm_num))).injOn
        (fun v => (planeScale_spec (by norm_num) v).2)
        (fun v hv => by
          rw [mem_ball_zero_iff] at hv ⊢
          show ‖0 + (1 / 16 : ℝ) • v‖ < 1
          rw [zero_add, norm_smul, Real.norm_of_nonneg (by norm_num)]
          linarith)
    let G : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2) →
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2) := Prod.map id g
    have hGi : Injective G := injective_id.prodMap g.injective
    have hGK : ∀ q, q.2 ∉ K → G q = q := fun q hq => Prod.ext rfl (hgK q.2 hq)
    have hGf : ∀ q, ‖q.2‖ ≤ 1 → G (fibreScale (c (1 / 2)) (1 / 16) q) = fibreScale 0 (1 / 16) q :=
      fun q hq => Prod.ext rfl (hgf q.2 (mem_closedBall_zero_iff.2 hq))
    have hGc : G '' univ ×ˢ closedBall 0 1 = univ ×ˢ closedBall 0 1 := by
      have h1 := image_compl_eq (s := univ ×ˢ closedBall 0 1)
        (bijective_id.prodMap g.bijective : Bijective G)
      have h2 : G '' (univ ×ˢ closedBall 0 1)ᶜ = (univ ×ˢ closedBall 0 1)ᶜ :=
        (image_congr fun q (hq : q ∉ univ ×ˢ closedBall 0 1) => hGK q fun h =>
          hq ⟨trivial, ball_subset_closedBall (hKs h)⟩).trans (image_id' _)
      exact compl_inj_iff.1 (h1.symm.trans h2)
    have hGb : G '' univ ×ˢ ball (c (1 / 2)) (1 / 16) = univ ×ˢ ball 0 (1 / 16) := by
      rw [← image_fibreScale_ball _ (by norm_num), ← image_fibreScale_ball _ (by norm_num),
        image_image]
      exact image_congr fun q hq => hGf q (le_of_lt hq)
    obtain ⟨ιc, hιc, hcr, hci, hco⟩ := exists_isDomain_annulus he 0 (r := 1 / 16) (s := 1)
      (by norm_num) (by norm_num)
    refine Hom.mk_eq_mk ((hQ.comp_left_on (F := G) isOpen_univ (subset_univ _) hGi.injOn
      fun q _ => ⟨IsLocalDiffeomorphAt.prodMap
        ((Diffeomorph.refl (𝓡 2) _ ∞).isLocalDiffeomorph q.1) (g.isLocalDiffeomorph q.2),
        Manifold.Orientation.PreservesAt.prodMap (Manifold.Orientation.preservesAt_id _ _)
          (hgo _ q.2) mdifferentiableAt_id (g.contMDiff.mdifferentiableAt (by simp))⟩).equiv hιc
      ?_ (fun y => ?_) fun y => ?_)
    · rw [range_comp, hQr, image_sdiff hGi, hGc, hGb, hcr, prod_sdiff_prod]
      simp
    · rw [hci, Function.comp_apply, hQi']
      have h := hGf ((e y).1, Complex.orthonormalBasisOneI.repr ((e y).2 : ℂ)) (hunit _).le
      exact h
    · rw [hco, Function.comp_apply, hQo', hGK, zero_add, one_smul]
      exact fun h => absurd (mem_ball_zero_iff.1 (hKs h)) (by rw [hunit]; exact lt_irrefl 1)
  -- it is cut along the legs of the pair of pants
  obtain ⟨V, P₁, κV, η, hVP, hV, hP₁, hVr, hPr, hVo, hPl, hPl', hVi, hPo⟩ := hQ.exists_cut_pants he
    (fun a q ha h1 h2 => by
      rw [hQr]
      have hq : ‖q.2‖ < 1 := by
        have h := norm_add_le (q.2 - c a) (c a)
        rw [sub_add_cancel, hc, ha] at h
        linarith
      have hq' : q.2 ∉ closedBall (c (1 / 2)) (1 / 16) := fun h => by
        rw [mem_closedBall, dist_eq_norm] at h
        rcases (abs_eq (by norm_num)).1 ha with rfl | rfl
        · linarith
        · have h3 := norm_sub_le (q.2 - c (1 / 2)) (q.2 - c (-(1 / 2)))
          rw [sub_sub_sub_cancel_left, hdist] at h3
          linarith
      refine mem_of_superset ((isOpen_univ.prod (isOpen_ball.sdiff isClosed_closedBall)).mem_nhds
        ⟨mem_univ _, mem_ball_zero_iff.2 hq, hq'⟩) ?_
      rintro x ⟨-, hx, hx'⟩
      exact ⟨⟨trivial, ball_subset_closedBall hx⟩, fun h => hx' (ball_subset_closedBall h.2)⟩)
    (fun y => Or.inr (by
      rw [hQi', add_sub_cancel_left, norm_smul, hunit]
      norm_num))
    (fun y => by rw [hQo', hunit])
  have h12 : closedBall (c (1 / 2)) (1 / 16) ⊆ ball (c (1 / 2)) (1 / 4) :=
    closedBall_subset_ball (by norm_num)
  have hP₁P : Hom.mk P₁ = Hom.mk P := by
    refine Hom.mk_eq_mk (hP₁.equiv hP.1 ?_
      (Sum.rec (fun y => (hPl y).trans (hP.2.2.1 y).symm) fun y =>
        (hPl' y).trans (hP.2.2.2.1 y).symm)
      fun y => (hPo y).trans ((hQo' y).trans (hP.2.2.2.2 y).symm))
    rw [hPr, hQr, hP.2.1]
    ext x
    simp only [Set.mem_sdiff, mem_prod, mem_univ, true_and, mem_union, not_or]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h =>
      ⟨⟨h.1, fun h' => h.2.2 (h12 (ball_subset_closedBall h'))⟩, h.2⟩⟩
  have hVW : Hom.mk V =
      Hom.mk ((W.sum (cylinder Y)).relabelIn (ClosedOrientedManifold.emptySum Y).symm hf) := by
    have hD := hW.1.comp_left_on (F := fibreScale (c (-(1 / 2))) (1 / 4)) isOpen_univ
      (subset_univ _) (injective_fibreScale (by norm_num)).injOn
      fun q _ => fibreScale_spec (by norm_num) q
    have hDr : range (fibreScale (c (-(1 / 2))) (1 / 4) ∘ ι) =
        univ ×ˢ closedBall (c (-(1 / 2))) (1 / 4) := by
      rw [range_comp, hW.2.1, image_fibreScale_closedBall _ (by norm_num)]
    obtain ⟨ιc, hιc, hcr, hci, hco⟩ := exists_isDomain_annulus he (c (1 / 2)) (r := 1 / 16)
      (s := 1 / 4) (by norm_num) (by norm_num)
    have hfar : ∀ x, x ∈ closedBall (c (-(1 / 2))) (1 / 4) → x ∉ closedBall (c (1 / 2)) (1 / 4) :=
      fun x h1 h2 => by
        rw [mem_closedBall, dist_eq_norm] at h1 h2
        have h3 := norm_sub_le (x - c (1 / 2)) (x - c (-(1 / 2)))
        rw [sub_sub_sub_cancel_left, hdist] at h3
        linarith
    have hsum : IsDomain ((Manifold.sphereOrientation 2).prod (Manifold.Orientation.euclidean 2))
        ((W.sum (cylinder Y)).relabelIn (ClosedOrientedManifold.emptySum Y).symm hf)
        (Sum.elim (fibreScale (c (-(1 / 2))) (1 / 4) ∘ ι) ιc) :=
      hD.sum hιc (Set.disjoint_left.2 fun x h1 h2 => by
        rw [hDr] at h1
        rw [hcr] at h2
        exact hfar _ h1.2 h2.2.1)
    refine Hom.mk_eq_mk (hV.equiv hsum ?_ (fun y => ?_) fun y => ?_)
    · refine Eq.trans ?_ (Set.Sum.elim_range _ _).symm
      have hin : ∀ a, |a| = 1 / 2 → closedBall (c a) (1 / 4) ⊆ closedBall 0 1 := fun a ha =>
        closedBall_subset_closedBall' (by rw [dist_zero_right, hc, ha]; norm_num)
      rw [hVr, hQr, hDr, hcr]
      ext x
      simp only [mem_inter_iff, Set.mem_sdiff, mem_union, mem_prod, mem_univ, true_and]
      constructor
      · rintro ⟨⟨-, h1⟩, h2 | h2⟩
        · exact Or.inl h2
        · exact Or.inr ⟨h2, h1⟩
      · rintro (h | ⟨h1, h2⟩)
        · exact ⟨⟨hin _ (by norm_num [abs_of_pos]) h, fun h' => hfar _ h
            (ball_subset_closedBall (ball_subset_ball (by norm_num) h'))⟩, Or.inl h⟩
        · exact ⟨⟨hin _ (abs_of_pos (by norm_num)) h1, h2⟩, Or.inr h1⟩
    · exact (hVi y).trans ((hQi' y).trans (hci y).symm)
    · rw [hVo]
      rcases y with y | y
      · refine (hPl y).trans ?_
        show _ = fibreScale (c (-(1 / 2))) (1 / 4) (ι (W.outEnd y))
        rw [hW.2.2]
        rfl
      · exact (hPl' y).trans (hco y).symm
  rw [← hVW, ← hQid, ← hVP]
  exact congrArg (Hom.comp (Hom.mk V)) hP₁P.symm

include he hW hP in
/-- **The unit law.**  In every theory the vector of `S² × D²` is a unit for the product of the
sphere times the pair of pants. -/
theorem TQFT.map_pants_unit {k : Type u} [CommRing k] (Z : TQFT 3 (ModuleCat.{u} k)) (x : Z.obj Y) :
    (μ Z.toFunctor Y Y ≫ Z.map (Hom.mk P : Y ⊗ Y ⟶ Y)).hom
      ((ε Z.toFunctor ≫ Z.map (Hom.mk W : 𝟙_ (ClosedOrientedManifold 3) ⟶ Y)).hom (1 : k) ⊗ₜ[k] x) =
        x := by
  have hf := (ClosedOrientedManifold.preserves_emptySum Y).diffeomorph_symm
  refine (congrArg (Z.map (Hom.mk P : Y ⊗ Y ⟶ Y)).hom
    (map_mk_sum_cylinder_apply Z W hf x).symm).trans ?_
  have hc : (Hom.mk ((W.sum (cylinder Y)).relabelIn (ClosedOrientedManifold.emptySum Y).symm hf) :
      Y ⟶ Y ⊗ Y) ≫ (Hom.mk P : Y ⊗ Y ⟶ Y) = 𝟙 Y := mk_comp_mk_eq_id_of_pants he hW hP hf
  exact congrArg (fun φ : Z.obj Y ⟶ Z.obj Y => φ.hom x)
    ((Z.toFunctor.map_comp _ _).symm.trans ((congrArg Z.map hc).trans (Z.toFunctor.map_id Y)))

include e in
/-- A manifold identified with `S² × S¹` has Euler characteristic zero. -/
theorem eulerCharacteristic_eq_zero_of_sphereCircle :
    AlgebraicTopology.eulerCharacteristic Y.carrier = 0 := by
  rw [AlgebraicTopology.eulerCharacteristic_eq_of_homotopyEquiv
    (e.toHomeomorph.trans (Homeomorph.prodComm _ Circle)).toHomotopyEquiv]
  exact (Manifold.eulerCharacteristic_circle_prod_eq_zero (Manifold.isHomologyFinite_sphere 2)).2

include hW in
/-- `S² × D²` has the weight `exp (2 κ)` in the Euler characteristic theories. -/
theorem eulerWeight_sphereDisc (κ ℓ : ℂ) : eulerWeight κ ℓ W = Complex.exp (2 * κ) := by
  have hχ : AlgebraicTopology.eulerCharacteristic W.carrier = 2 := by
    have : ContractibleSpace ↥(closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      (convex_closedBall _ _).contractibleSpace (nonempty_closedBall.2 zero_le_one)
    obtain ⟨c⟩ := ContractibleSpace.hequiv_unit ↥(closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
    let f : W.carrier ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
        closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      (((hW.1.2.1.continuous.isClosedEmbedding hW.1.1).isEmbedding.toHomeomorph.trans
        (Homeomorph.setCongr hW.2.1)).trans (Homeomorph.Set.prod _ _)).trans
          ((Homeomorph.Set.univ _).prodCongr (Homeomorph.refl _))
    rw [AlgebraicTopology.eulerCharacteristic_eq_of_homotopyEquiv (f.toHomotopyEquiv.trans
      (((ContinuousMap.HomotopyEquiv.refl _).prodCongr c).trans
        (Homeomorph.prodPUnit _).toHomotopyEquiv))]
    exact (AlgebraicTopology.eulerCharacteristic_unitSphere 2).trans (by norm_num)
  rw [eulerWeight, hχ, eulerCharacteristic_eq_zero_of_sphereCircle (e := e),
    ClosedOrientedManifold.eulerCharacteristic_empty]
  congr 1
  push_cast
  ring

include he hP in
/-- The sphere times the pair of pants has the weight `exp (-2 κ)` in the Euler characteristic
theories. -/
theorem eulerWeight_spherePants (κ ℓ : ℂ) : eulerWeight κ ℓ P = Complex.exp (-(2 * κ)) := by
  obtain ⟨W, ι, hW⟩ := exists_sphereDisc he
  have h := TQFT.map_pants_unit he hW hP (eulerTQFT 3 κ ℓ) (1 : ℂ)
  change eulerWeight κ ℓ P * (eulerWeight κ ℓ W * 1 * 1) = 1 at h
  rw [eulerWeight_sphereDisc hW, mul_one, mul_one] at h
  rw [Complex.exp_neg]
  exact eq_inv_of_mul_eq_one_left h

end BordismB
