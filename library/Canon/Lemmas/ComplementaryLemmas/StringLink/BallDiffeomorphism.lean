/-
A framed link of disks and its image under an orientation preserving diffeomorphism of the ball are
isotopic.
-/
import Canon.Lemmas.ComplementaryLemmas.StringLink.HalfSpaceGerm
import Canon.Lemmas.ComplementaryLemmas.StringLink.HalfSpaceModel
import Canon.Lemmas.ComplementaryLemmas.StringLink.MovedLink

/-!
# Diffeomorphisms of the ball and links of disks

* `ComplementaryLemmas.StringLink.IsBallMap`: the diffeomorphisms that keep the open ball and the sphere.
* `ComplementaryLemmas.StringLink.joined_of_fixed`: a framed link of disks and its image under an
  orientation preserving diffeomorphism of the ball with a suitable fixed point are joined by a path
  of framed links of disks.
-/

open Metric Set ContDiff Topology Function

noncomputable section

namespace ComplementaryLemmas.StringLink

variable {d : ℕ} {e : EuclideanSpace ℝ (Fin d)} {K : Set (EuclideanSpace ℝ (Fin d))}

/-- The map of the ball that a map `Θ` of the half space gives. -/
def inBall (e : EuclideanSpace ℝ (Fin d))
    (Θ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  halfSpace e (Θ (halfSpace e y))

/-- The map `Θ` keeps the two sides of the hyperplane orthogonal to `e`. -/
def KeepsSides (e : EuclideanSpace ℝ (Fin d))
    (Θ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ x, (0 < inner ℝ e (Θ x) ↔ 0 < inner ℝ e x) ∧ (inner ℝ e (Θ x) < 0 ↔ inner ℝ e x < 0)

/-- A map that keeps the sides does not map a point of the half space to the centre. -/
theorem KeepsSides.ne_neg {Θ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h : KeepsSides e Θ) (he : ‖e‖ = 1) {z : EuclideanSpace ℝ (Fin d)} (hz : 0 ≤ inner ℝ e z) :
    Θ z ≠ -e := by
  intro h1
  have h2 : inner ℝ e (Θ z) < 0 := by
    rw [h1, inner_neg_right, real_inner_self_eq_norm_sq, he]
    norm_num
  exact absurd ((h z).2.1 h2) (not_lt.2 hz)

/-- A diffeomorphism that keeps the half space moves the links in the ball. -/
theorem isMove_halfSpace (he : ‖e‖ = 1) (hK : ∀ y ∈ K, ‖y‖ ≤ 1) (heK : -e ∉ K)
    {Θ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hs : ContDiff ℝ ∞ Θ)
    (hb : ∀ x, Bijective (fderiv ℝ Θ x)) (hi : Injective Θ) (hk : KeepsSides e Θ) :
    IsMove K (inBall e Θ) := by
  have h1 (y) (hy : y ∈ K) : y ≠ -e := fun h => heK (h ▸ hy)
  have h2 (y) (hy : y ∈ K) : Θ (halfSpace e y) ≠ -e :=
    hk.ne_neg he (inner_halfSpace_nonneg he (h1 y hy) (hK y hy))
  refine ⟨fun y hy => ?_, fun y hy => ?_, fun y _ z _ h => ?_, fun y hy hy1 => ?_,
    fun y hy hy1 => ?_⟩
  · exact (contDiffAt_halfSpace (h2 y hy)).comp y
      (hs.contDiffAt.comp y (contDiffAt_halfSpace (h1 y hy)))
  · have h3 := ((contDiffAt_halfSpace (h2 y hy)).differentiableAt (by simp)).hasFDerivAt.comp y
      ((hs.differentiable (by simp) _).hasFDerivAt.comp y
        ((contDiffAt_halfSpace (h1 y hy)).differentiableAt (by simp)).hasFDerivAt)
    have h4 : fderiv ℝ (inBall e Θ) y = _ := h3.fderiv
    rw [h4]
    exact (bijective_fderiv_halfSpace (h2 y hy)).comp
      ((hb _).comp (bijective_fderiv_halfSpace (h1 y hy)))
  · have h3 : Injective (halfSpace e) := LeftInverse.injective (halfSpace_halfSpace e)
    exact h3 (hi (h3 h))
  · have h3 := (inner_halfSpace_pos_iff he (h1 y hy)).2 hy1
    rw [inBall, ← inner_halfSpace_pos_iff he (halfSpace_eq_neg_iff.not.2 (h2 y hy)),
      halfSpace_halfSpace]
    exact (hk _).1.2 h3
  · filter_upwards [eventually_ne_nhds (h1 y hy)] with z hz hz1
    have h3 := (inner_halfSpace_eq_zero_iff he hz).2 hz1
    rw [inBall, ← inner_halfSpace_eq_zero_iff he (halfSpace_eq_neg_iff.not.2 (hk.ne_neg he h3.ge)),
      halfSpace_halfSpace]
    exact le_antisymm (not_lt.1 fun h => ((hk _).1.1 h).ne' h3) (not_lt.1 fun h =>
      ((hk _).2.1 h).ne h3)

/-- A smooth family of maps of the half space gives a smooth family of maps of the ball. -/
theorem contDiffAt_inBall (he : ‖e‖ = 1)
    {Θ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hs : ContDiff ℝ ∞ (uncurry Θ)) {t : ℝ} (hk : KeepsSides e (Θ t))
    {y : EuclideanSpace ℝ (Fin d)} (hy : ‖y‖ ≤ 1) (hye : y ≠ -e) :
    ContDiffAt ℝ ∞ (uncurry fun t => inBall e (Θ t)) (t, y) := by
  have h1 : ContDiffAt ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin d) => halfSpace e q.2) (t, y) :=
    ContDiffAt.comp (t, y) (contDiffAt_halfSpace hye) contDiffAt_snd
  exact ContDiffAt.comp (t, y)
    (contDiffAt_halfSpace (hk.ne_neg he (inner_halfSpace_nonneg he hye hy)))
    (hs.contDiffAt.comp (t, y) (contDiffAt_fst.prodMk h1))

/-- A diffeomorphism that keeps the open unit ball and the unit sphere. -/
structure IsBallMap (Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop where
  /-- The map is smooth. -/
  contDiff : ContDiff ℝ ∞ Ψ
  /-- The derivatives are invertible. -/
  bijective : ∀ x, Bijective (fderiv ℝ Ψ x)
  /-- The map is injective. -/
  injective : Injective Ψ
  /-- The points of the open ball stay there. -/
  norm_lt : ∀ x, ‖x‖ < 1 → ‖Ψ x‖ < 1
  /-- The points of the sphere stay there. -/
  norm_eq : ∀ x, ‖x‖ = 1 → ‖Ψ x‖ = 1

/-- In the half space model the germ at the origin of an orientation preserving diffeomorphism of
the ball that fixes `e` is the end of a smooth family that keeps the half space. -/
theorem exists_halfSpace_family (he : ‖e‖ = 1)
    {Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hΨ : IsBallMap Ψ) (hΨe : Ψ e = e)
    (hdet : 0 < (fderiv ℝ Ψ e).det) :
    ∃ Θ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d), ContDiff ℝ ∞ (uncurry Θ) ∧
      (∀ x, Θ 0 x = x) ∧ (∀ t, Injective (Θ t)) ∧ (∀ t x, Bijective (fderiv ℝ (Θ t) x)) ∧
      (∀ t, KeepsSides e (Θ t)) ∧ ∀ᶠ x in 𝓝 0, Θ 1 x = inBall e Ψ x := by
  have h0 : (0 : EuclideanSpace ℝ (Fin d)) ≠ -e := fun h => by
    rw [neg_eq_zero.1 h.symm, norm_zero] at he
    exact zero_ne_one he
  have he0 : e ≠ -e := fun h => h0 (by
    rw [eq_neg_iff_add_eq_zero, ← two_smul ℝ, smul_eq_zero, or_iff_right two_ne_zero] at h
    rw [h, neg_zero])
  set W : Set (EuclideanSpace ℝ (Fin d)) := {-e}ᶜ ∩ (fun z => Ψ (halfSpace e z)) ⁻¹' {-e}ᶜ
  have hcont : ContinuousOn (fun z => Ψ (halfSpace e z)) {-e}ᶜ := fun z hz =>
    (hΨ.contDiff.continuous.continuousAt.comp
      (contDiffAt_halfSpace hz).continuousAt).continuousWithinAt
  have hW : IsOpen W := hcont.isOpen_inter_preimage isOpen_compl_singleton isOpen_compl_singleton
  have hW0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ W := ⟨h0, by
    rw [mem_preimage, halfSpace_zero he, hΨe]
    exact he0⟩
  have hdet' : 0 < (fderiv ℝ (inBall e Ψ) 0).det := by
    have hd0 := ((contDiffAt_halfSpace h0).differentiableAt (by simp)).hasFDerivAt
    have hde := ((contDiffAt_halfSpace he0).differentiableAt (by simp)).hasFDerivAt
    have hd1 : HasFDerivAt (halfSpace e) (fderiv ℝ (halfSpace e) e) (halfSpace e 0) := by
      rwa [halfSpace_zero he]
    have hd2 : HasFDerivAt (halfSpace e) (fderiv ℝ (halfSpace e) e) (Ψ (halfSpace e 0)) := by
      rwa [halfSpace_zero he, hΨe]
    have hd3 : HasFDerivAt Ψ (fderiv ℝ Ψ e) (halfSpace e 0) := by
      rw [halfSpace_zero he]
      exact (hΨ.contDiff.differentiable (by simp) e).hasFDerivAt
    have h1 : fderiv ℝ (inBall e Ψ) 0 = _ := (hd2.comp 0 (hd3.comp 0 hd0)).fderiv
    have h2 : (fderiv ℝ (halfSpace e) e).comp (fderiv ℝ (halfSpace e) 0) =
        ContinuousLinearMap.id ℝ _ := by
      have h3 : halfSpace e ∘ halfSpace e = id := funext (halfSpace_halfSpace e)
      rw [← fderiv_id (𝕜 := ℝ) (x := (0 : EuclideanSpace ℝ (Fin d))), ← h3]
      exact (hd1.comp 0 hd0).fderiv.symm
    have h4 := congrArg ContinuousLinearMap.det h2
    have h5 : (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))).det = 1 := LinearMap.det_id
    rw [h5] at h4
    simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
      LinearMap.det_comp] at h4
    rw [h1]
    simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
    refine hdet.trans_eq ?_
    rw [mul_left_comm, h4, mul_one]
  obtain ⟨Θ, h1, h2, h3, h4, h5, h6⟩ := exists_family_of_germ he hW hW0 (f := inBall e Ψ)
    (fun z hz => ((contDiffAt_halfSpace hz.2).comp z (hΨ.contDiff.contDiffAt.comp z
      (contDiffAt_halfSpace hz.1))).contDiffWithinAt)
    (by rw [inBall, halfSpace_zero he, hΨe, halfSpace_self he]) hdet'
    (fun z hz h => by
      have h1 : ‖halfSpace e z‖ = 1 := by
        rw [← inner_halfSpace_eq_zero_iff he (halfSpace_eq_neg_iff.not.2 hz.1),
          halfSpace_halfSpace, h]
      exact (inner_halfSpace_eq_zero_iff he hz.2).2 (hΨ.norm_eq _ h1))
    (fun z hz h => by
      have h1 : ‖halfSpace e z‖ < 1 := by
        rwa [← inner_halfSpace_pos_iff he (halfSpace_eq_neg_iff.not.2 hz.1),
          halfSpace_halfSpace]
      exact (inner_halfSpace_pos_iff he hz.2).2 (hΨ.norm_lt _ h1))
  exact ⟨Θ, h1, h2, h3, h4, h5, h6⟩

variable {ι : Type*} {p : ι → ℕ}

/-- The points of a link of disks lie in the ball. -/
theorem norm_le_of_mem_image {L : FramedDiskLink p d} {y : EuclideanSpace ℝ (Fin d)}
    (hy : y ∈ image L) : ‖y‖ ≤ 1 := by
  obtain ⟨i, x, rfl⟩ := mem_iUnion.1 hy
  exact (L.isNeat i x).1

/-- The identity maps a link to itself. -/
theorem isImageUnder_id (L : FramedDiskLink p d) : IsImageUnder id L L :=
  ⟨fun _ _ => rfl, fun i x => by
    rw [fderiv_id]
    rfl⟩

/-- The moved link is the image. -/
theorem isImageUnder_move {L : FramedDiskLink p d}
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hG : IsMove (image L) G) :
    IsImageUnder G L (move L hG) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-- A move followed by a diffeomorphism of the ball is a move. -/
theorem IsMove.comp {G Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hG : IsMove K G) (hΨ : IsBallMap Ψ) : IsMove K (Ψ ∘ G) where
  contDiffAt y hy := hΨ.contDiff.contDiffAt.comp y (hG.contDiffAt y hy)
  bijective y hy := by
    rw [fderiv_comp y (hΨ.contDiff.differentiable (by simp) _)
      ((hG.contDiffAt y hy).differentiableAt (by simp))]
    exact (hΨ.bijective _).comp (hG.bijective y hy)
  injOn := hΨ.injective.comp_injOn hG.injOn
  norm_lt y hy h := hΨ.norm_lt _ (hG.norm_lt y hy h)
  norm_eq y hy h := (hG.norm_eq y hy h).mono fun z hz h1 => hΨ.norm_eq _ (hz h1)

/-- The points of a link of finitely many disks form a compact set. -/
theorem isCompact_image [Finite ι] (L : FramedDiskLink p d) : IsCompact (image L) := by
  refine isCompact_iUnion fun i => ?_
  have h1 : range (L.comp i).toFun =
      Function.extend Subtype.val (L.comp i).toFun 0 '' closedBall 0 1 := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x, x.2, extend_val _ x⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, (extend_val _ ⟨x, hx⟩).symm⟩
  rw [h1]
  exact (isCompact_closedBall _ _).image_of_continuousOn (L.comp i).contDiffOn_toFun.continuousOn

/-- A framed link of disks and its image under an orientation preserving diffeomorphism of the ball
that fixes a point `e` of the sphere are joined by a path of framed links of disks, if `-e` does not
lie on the link. -/
theorem joined_of_fixed [Finite ι] (he : ‖e‖ = 1) {L L' : FramedDiskLink p d} (heL : -e ∉ image L)
    {Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hΨ : IsBallMap Ψ) (hΨe : Ψ e = e)
    (hdet : 0 < (fderiv ℝ Ψ e).det) (h : IsImageUnder Ψ L L') : Joined L L' := by
  obtain ⟨Θ, hΘ, hΘ0, hΘi, hΘb, hΘk, hΘ1⟩ := exists_halfSpace_family he hΨ hΨe hdet
  have hle (y : EuclideanSpace ℝ (Fin d)) (hy : y ∈ image L) : ‖y‖ ≤ 1 := norm_le_of_mem_image hy
  have hne (y : EuclideanSpace ℝ (Fin d)) (hy : y ∈ image L) : y ≠ -e := fun h => heL (h ▸ hy)
  -- the link is small after a contraction of the half space
  obtain ⟨c, hc, hc1, hsmall⟩ : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ y ∈ image L,
      ∀ᶠ z in 𝓝 (c • halfSpace e y), Θ 1 z = inBall e Ψ z := by
    obtain ⟨r, hr, hr1⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_eventually_nhds.2 hΘ1)
    obtain ⟨R, hR⟩ := (isCompact_image L).exists_bound_of_continuousOn (f := halfSpace e)
      fun y hy => (contDiffAt_halfSpace (hne y hy)).continuousAt.continuousWithinAt
    refine ⟨min 1 (r / (|R| + 1)), by positivity, min_le_left _ _, fun y hy => hr1 _ ?_⟩
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)]
    calc min 1 (r / (|R| + 1)) * ‖halfSpace e y‖ ≤ r / (|R| + 1) * |R| :=
          mul_le_mul (min_le_right _ _) ((hR y hy).trans (le_abs_self R)) (norm_nonneg _)
            (by positivity)
      _ < r := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith
  -- the contraction
  set S : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun t x => (1 + t * (c - 1)) • x
  have hpos (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 0 < 1 + t * (c - 1) := by
    nlinarith [ht.1, ht.2]
  have hS : ContDiff ℝ ∞ (uncurry S) :=
    (contDiff_const.add (contDiff_fst.mul contDiff_const)).smul contDiff_snd
  have hSk (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : KeepsSides e (S t) := fun x => by
    simp only [S, inner_smul_right]
    exact ⟨mul_pos_iff_of_pos_left (hpos t ht), smul_neg_iff_of_pos_left (hpos t ht)⟩
  have hSm (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : IsMove (image L) (inBall e (S t)) := by
    refine isMove_halfSpace he hle heL (contDiff_const_smul _) (fun x => ?_) ?_ (hSk t ht)
    · have h1 : fderiv ℝ (S t) x = _ := ((hasFDerivAt_id x).const_smul (1 + t * (c - 1))).fderiv
      rw [h1]
      exact MulAction.bijective₀ (hpos t ht).ne'
    · exact smul_right_injective _ (hpos t ht).ne'
  have hSs (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (y) (hy : y ∈ image L) :
      ContDiffAt ℝ ∞ (uncurry fun t => inBall e (S t)) (t, y) :=
    contDiffAt_inBall he hS (hSk t ht) (hle y hy) (hne y hy)
  have hS0 : inBall e (S 0) = id := funext fun y => by
    simp [inBall, S, halfSpace_halfSpace]
  have h01 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  -- the contracted link and its image
  set M := move L (hSm 1 h01)
  set M' := move L ((hSm 1 h01).comp hΨ)
  have hLM : Joined L M := joined_of_family hSs hSm (by rw [hS0]; exact isImageUnder_id L)
    (isImageUnder_move (hSm 1 h01))
  have hLM' : Joined L' M' := joined_of_family (G := fun t => Ψ ∘ inBall e (S t))
    (fun t ht y hy => hΨ.contDiff.contDiffAt.comp (t, y) (hSs t ht y hy))
    (fun t ht => (hSm t ht).comp hΨ) (by rw [hS0]; exact h) (isImageUnder_move _)
  -- near the contracted link the diffeomorphism is the end of the family
  have hS1 (z : EuclideanSpace ℝ (Fin d)) : S 1 z = c • z := by
    simp [S]
  have hneM (y) (hy : y ∈ image L) : inBall e (S 1) y ≠ -e := halfSpace_eq_neg_iff.not.2
    ((hSk 1 h01).ne_neg he (inner_halfSpace_nonneg he (hne y hy) (hle y hy)))
  have hgerm (y) (hy : y ∈ image L) : inBall e (Θ 1) =ᶠ[𝓝 (inBall e (S 1) y)] Ψ := by
    have h1 := (contDiffAt_halfSpace (hneM y hy)).continuousAt.tendsto
    rw [inBall, halfSpace_halfSpace, hS1] at h1
    have h2 := h1.eventually (hsmall y hy)
    rw [← hS1] at h2
    filter_upwards [h2] with z hz
    rw [inBall, hz, inBall, halfSpace_halfSpace, halfSpace_halfSpace]
  have hM (y) (hy : y ∈ image M) : ∃ x ∈ image L, y = inBall e (S 1) x := by
    obtain ⟨i, x, rfl⟩ := mem_iUnion.1 hy
    exact ⟨_, mem_iUnion.2 ⟨i, x, rfl⟩, rfl⟩
  have heM : -e ∉ image M := fun h => by
    obtain ⟨x, hx, h1⟩ := hM _ h
    exact hneM x hx h1.symm
  have hΘ' : inBall e (Θ 0) = id := funext fun y => by
    rw [inBall, hΘ0, halfSpace_halfSpace, id]
  have hMM' : Joined M M' := by
    refine joined_of_family (L := M) (G := fun t => inBall e (Θ t)) (fun t _ y hy =>
      contDiffAt_inBall he hΘ (hΘk t) (norm_le_of_mem_image hy) fun h => heM (h ▸ hy))
      (fun t _ => isMove_halfSpace he (fun y hy => norm_le_of_mem_image hy) heM
        (hΘ.comp (contDiff_const.prodMk contDiff_id)) (hΘb t) (hΘi t) (hΘk t))
      (by rw [hΘ']; exact isImageUnder_id M) ⟨fun i x => ?_, fun i x => ?_⟩
    · exact (hgerm _ (mem_iUnion.2 ⟨i, x, rfl⟩)).eq_of_nhds.symm
    · have hx : (L.comp i).toFun x ∈ image L := mem_iUnion.2 ⟨i, x, rfl⟩
      have h1 : fderiv ℝ (inBall e (Θ 1)) ((M.comp i).toFun x) =
        fderiv ℝ Ψ (inBall e (S 1) ((L.comp i).toFun x)) := (hgerm _ hx).fderiv_eq
      change (fderiv ℝ (Ψ ∘ inBall e (S 1)) ((L.comp i).toFun x)).comp ((L.comp i).frame x) =
        (fderiv ℝ (inBall e (Θ 1)) ((M.comp i).toFun x)).comp
          ((fderiv ℝ (inBall e (S 1)) ((L.comp i).toFun x)).comp ((L.comp i).frame x))
      rw [h1, fderiv_comp _ (hΨ.contDiff.differentiable (by simp) _)
        (((hSm 1 h01).contDiffAt _ hx).differentiableAt (by simp))]
      rfl
  exact hLM.trans (hMM'.trans hLM'.symm)

end ComplementaryLemmas.StringLink
