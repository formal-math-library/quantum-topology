/-
The ball as two half-balls, each the image of the ball.
-/
import Canon.Lemmas.Bordism.HalfBallMap
import Canon.Lemmas.Manifold.SmoothDomain

/-!
# The two halves of the ball

A manifold which is a smooth domain onto the closed ball is mapped onto its upper half by the
fold and onto its lower half by the mirrored fold, by orientation-preserving local
diffeomorphisms off the folded hemisphere.

## Main results

* `BordismB.HalfBall.exists_halves`: the two maps.
-/

open Real Set Function Module
open scoped ContDiff Manifold Topology

noncomputable section

namespace BordismB.HalfBall

open Classical in
/-- The fold, extended to the lower hemisphere by the vertical projection. -/
def foldExt (y : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  if y ∈ foldDomain then fold y else (y.1, y.2.1, 0)

/-- The mirrored fold. -/
def foldDown (y : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := mirror (foldExt (mirror y))

theorem mirror_mirror (y : ℝ × ℝ × ℝ) : mirror (mirror y) = y := by simp [mirror]

theorem continuous_mirror : Continuous mirror := by unfold mirror; fun_prop

theorem contDiff_mirror : ContDiff ℝ ∞ mirror := by unfold mirror; fun_prop

theorem mirror_mem_ball {y : ℝ × ℝ × ℝ} : mirror y ∈ ball ↔ y ∈ ball := by
  simp [ball, mirror, normSq]

theorem isOpen_foldDomain : IsOpen foldDomain := by
  refine isOpen_lt continuous_const ?_
  unfold polarRad
  exact (((continuous_snd.snd.comp contDiff_proj.continuous).pow 2).add
    (contDiff_height.continuous.pow 2)).sqrt.add (continuous_snd.snd.comp contDiff_proj.continuous)

theorem fold_snd_pos {y : ℝ × ℝ × ℝ} (hd : y ∈ foldDomain) : 0 < (fold y).2.2 := by
  refine mul_pos (polarRad_pos hd) ?_
  rw [sub_pos, div_lt_one pi_pos]
  linarith [arctan_lt_pi_div_two (height y / (polarRad y + (proj y).2.2))]

theorem foldExt_of_mem {y : ℝ × ℝ × ℝ} (hd : y ∈ foldDomain) : foldExt y = fold y := if_pos hd

theorem foldExt_of_notMem {y : ℝ × ℝ × ℝ} (hd : y ∉ foldDomain) :
    foldExt y = (y.1, y.2.1, 0) := if_neg hd

theorem foldExt_mem_half {y : ℝ × ℝ × ℝ} (hy : y ∈ ball) : foldExt y ∈ half := by
  by_cases hd : y ∈ foldDomain
  · rw [foldExt_of_mem hd]; exact fold_mem_half hy hd
  · rw [foldExt_of_notMem hd]; exact (unfold_equator hd).1

theorem unfold_foldExt (y : ℝ × ℝ × ℝ) : unfold (foldExt y) = y := by
  by_cases hd : y ∈ foldDomain
  · rw [foldExt_of_mem hd]; exact unfold_fold hd
  · rw [foldExt_of_notMem hd]; exact (unfold_equator hd).2.1

theorem foldExt_unfold {q : ℝ × ℝ × ℝ} (hq : q ∈ half) : foldExt (unfold q) = q :=
  injOn_unfold (foldExt_mem_half (unfold_mem_ball hq)) hq (unfold_foldExt _)

theorem unfold_mem_foldDomain {q : ℝ × ℝ × ℝ} (hq : q ∈ half) (hz : 0 < q.2.2) :
    unfold q ∈ foldDomain := by
  by_contra hd
  have h := foldExt_unfold hq
  rw [foldExt_of_notMem hd] at h
  rw [← h] at hz
  exact lt_irrefl _ hz

theorem mem_unfoldDomain {q : ℝ × ℝ × ℝ} (hq : q ∈ half) (hz : 0 < q.2.2) :
    q ∈ unfoldDomain := by
  have h := hq.1
  simp only [normSq] at h
  exact ⟨by nlinarith, one_add_pos hq⟩

theorem continuousOn_foldExt : ContinuousOn foldExt ball := by
  have hc : IsCompact half := by
    have hn : Continuous normSq := by unfold normSq; fun_prop
    have hcl : IsClosed half := (isClosed_le hn continuous_const).inter
      (isClosed_le continuous_const continuous_snd.snd)
    refine Metric.isCompact_of_isClosed_isBounded hcl ((Metric.isBounded_closedBall (x :=
      (0 : ℝ × ℝ × ℝ)) (r := 1)).subset fun q hq => ?_)
    have h := hq.1
    simp only [normSq] at h
    rw [mem_closedBall_zero_iff, Prod.norm_def, Prod.norm_def, norm_eq_abs, norm_eq_abs,
      norm_eq_abs, max_le_iff, max_le_iff]
    refine ⟨?_, ?_, ?_⟩ <;> rw [← sq_le_one_iff_abs_le_one] <;>
      nlinarith [sq_nonneg q.1, sq_nonneg q.2.1, sq_nonneg q.2.2]
  have : CompactSpace half := isCompact_iff_compactSpace.1 hc
  let e : half ≃ ball :=
    { toFun := fun q => ⟨unfold q, unfold_mem_ball q.2⟩
      invFun := fun y => ⟨foldExt y, foldExt_mem_half y.2⟩
      left_inv := fun q => Subtype.ext (foldExt_unfold q.2)
      right_inv := fun y => Subtype.ext (unfold_foldExt y) }
  have he : Continuous e :=
    (continuousOn_iff_continuous_domRestrict.1 continuousOn_unfold).subtype_mk _
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_subtype_val.comp (he.homeoOfEquivCompactToT2).symm.continuous

theorem continuousOn_foldDown : ContinuousOn foldDown ball :=
  continuous_mirror.comp_continuousOn (continuousOn_foldExt.comp continuous_mirror.continuousOn
    fun _ h => mirror_mem_ball.2 h)

/-- The Jacobian of the fold at the centre. -/
theorem hasFDerivAt_fold_zero :
    HasFDerivAt fold (((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ).prodMap
      (((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ).prodMap
        ((2 / π) • ContinuousLinearMap.id ℝ ℝ))) 0 := by
  have hx : HasFDerivAt (fun y : ℝ × ℝ × ℝ => y.1) (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) 0 :=
    hasFDerivAt_fst
  have hy : HasFDerivAt (fun y : ℝ × ℝ × ℝ => y.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) 0 :=
    hasFDerivAt_fst.comp _ hasFDerivAt_snd
  have hz : HasFDerivAt (fun y : ℝ × ℝ × ℝ => y.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) 0 :=
    hasFDerivAt_snd.comp _ hasFDerivAt_snd
  have hn : HasFDerivAt normSq (0 : ℝ × ℝ × ℝ →L[ℝ] ℝ) 0 :=
    (((hx.pow 2).add (hy.pow 2)).add (hz.pow 2)).congr_fderiv (by simp)
  have hn0 : normSq (0 : ℝ × ℝ × ℝ) = 0 := by simp [normSq]
  have hd : HasFDerivAt (fun y => (1 + normSq y)⁻¹) (0 : ℝ × ℝ × ℝ →L[ℝ] ℝ) 0 :=
    ((hasDerivAt_inv (by rw [hn0]; norm_num)).comp_hasFDerivAt (0 : ℝ × ℝ × ℝ)
      (hn.const_add 1)).congr_fderiv (by simp)
  have hlin : ∀ {l : ℝ × ℝ × ℝ →L[ℝ] ℝ} {g : ℝ × ℝ × ℝ → ℝ}, HasFDerivAt g l 0 → g 0 = 0 →
      HasFDerivAt (fun y => 2 * g y / (1 + normSq y)) ((2 : ℝ) • l) 0 := fun {l g} hg hg0 =>
    ((hg.const_mul 2).mul hd).congr_fderiv (by ext <;> simp [hn0, hg0])
  have hh : HasFDerivAt height (0 : ℝ × ℝ × ℝ →L[ℝ] ℝ) 0 :=
    ((hn.const_sub 1).mul hd).congr_fderiv (by simp)
  have hh0 : height 0 = 1 := by simp [height, hn0]
  have hc := hlin hz rfl
  have hc0 : (proj 0).2.2 = 0 := by simp [proj]
  have hR : HasFDerivAt polarRad (0 : ℝ × ℝ × ℝ →L[ℝ] ℝ) 0 :=
    ((((hc.pow 2).add (hh.pow 2))).sqrt (by simp [hn0, hh0])).congr_fderiv (by simp [hn0])
  have hR0 : polarRad 0 = 1 := by simp [polarRad, hh0, hc0]
  have hq : HasFDerivAt (fun y => arctan (height y / (polarRad y + (proj y).2.2)))
      (-((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) 0 := by
    have h1 : HasFDerivAt (fun y => (polarRad y + (proj y).2.2)⁻¹)
        (-((2 : ℝ) • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))
        0 :=
      ((hasDerivAt_inv (by simp [hR0])).comp_hasFDerivAt (0 : ℝ × ℝ × ℝ)
        (hR.add hc)).congr_fderiv (by ext <;> simp [hR0])
    exact ((hh.mul h1).arctan).congr_fderiv (by ext <;> simp [hh0, hR0, proj] <;> ring)
  have hthird : HasFDerivAt (fun y => (fold y).2.2)
      ((2 / π) • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) 0 :=
    (hR.mul (((hq.const_mul 2).mul_const π⁻¹).const_sub 1)).congr_fderiv
      (by ext <;> simp [hR0] <;> ring)
  exact ((hlin hx rfl).prodMk ((hlin hy rfl).prodMk hthird)).congr_fderiv (by ext <;> simp)

theorem det_fderiv_fold_zero_pos : 0 < (fderiv ℝ fold 0).det := by
  rw [hasFDerivAt_fold_zero.fderiv, ContinuousLinearMap.det, ContinuousLinearMap.coe_prodMap,
    LinearMap.det_prodMap, ContinuousLinearMap.coe_prodMap, LinearMap.det_prodMap]
  simp only [ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul, Module.finrank_self, pow_one,
    ContinuousLinearMap.coe_id, LinearMap.det_id, mul_one]
  positivity

/-- The fold has positive Jacobian on the ball off the lower hemisphere. -/
theorem det_fderiv_fold_pos {y : ℝ × ℝ × ℝ} (hy : y ∈ ball) (hd : y ∈ foldDomain) :
    0 < (fderiv ℝ fold y).det := by
  set S := ball ∩ foldDomain
  have hS : IsPreconnected S := by
    have himg : S = unfold '' {q | q ∈ half ∧ 0 < q.2.2} := by
      refine Subset.antisymm (fun z hz => ⟨fold z, ⟨fold_mem_half hz.1 hz.2, fold_snd_pos hz.2⟩,
        unfold_fold hz.2⟩) ?_
      rintro _ ⟨q, hq, rfl⟩
      exact ⟨unfold_mem_ball hq.1, unfold_mem_foldDomain hq.1 hq.2⟩
    rw [himg]
    refine (Convex.isPreconnected ?_).image _ (continuousOn_unfold.mono fun q hq => hq.1)
    intro a ha b hb t u ht hu htu
    have h1 := ha.1.1
    have h2 := hb.1.1
    simp only [normSq] at h1 h2
    have hp : 0 < (t • a + u • b).2.2 := by
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      rcases ht.lt_or_eq with ht' | ht'
      · nlinarith [mul_pos ht' ha.2, mul_nonneg hu hb.2.le]
      · subst ht'; obtain rfl : u = 1 := by linarith
        linarith [hb.2]
    refine ⟨⟨?_, hp.le⟩, hp⟩
    obtain rfl : u = 1 - t := by linarith
    simp only [normSq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    nlinarith [mul_nonneg (mul_nonneg ht hu) (sq_nonneg (a.1 - b.1)),
      mul_nonneg (mul_nonneg ht hu) (sq_nonneg (a.2.1 - b.2.1)),
      mul_nonneg (mul_nonneg ht hu) (sq_nonneg (a.2.2 - b.2.2)),
      mul_nonneg ht (sub_nonneg.2 h1), mul_nonneg hu (sub_nonneg.2 h2)]
  have hne : ∀ z ∈ S, (fderiv ℝ fold z).det ≠ 0 := by
    intro z hz
    have hu : DifferentiableAt ℝ unfold (fold z) :=
      (contDiffAt_unfold (mem_unfoldDomain (fold_mem_half hz.1 hz.2) (fold_snd_pos hz.2))
        ).differentiableAt (by simp)
    have hf : DifferentiableAt ℝ fold z := (contDiffAt_fold hz.2).differentiableAt (by simp)
    have heq : unfold ∘ fold =ᶠ[𝓝 z] id := by
      filter_upwards [isOpen_foldDomain.mem_nhds hz.2] with w hw using unfold_fold hw
    have h := heq.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp z hu hf, fderiv_id] at h
    intro h0
    have := congrArg ContinuousLinearMap.det h
    simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
      LinearMap.det_comp] at this h0
    rw [h0, mul_zero] at this
    simp at this
  have hC : ContDiffOn ℝ ∞ fold foldDomain := fun z hz => (contDiffAt_fold hz).contDiffWithinAt
  have hcont : ContinuousOn (fun z => (fderiv ℝ fold z).det) S :=
    ContinuousLinearMap.continuous_det.comp_continuousOn
      ((hC.continuousOn_fderiv_of_isOpen isOpen_foldDomain (by simp)).mono inter_subset_right)
  have h0 : (0 : ℝ × ℝ × ℝ) ∈ S := by
    refine ⟨by simp [ball, normSq], ?_⟩
    show 0 < polarRad 0 + (proj 0).2.2
    simp [polarRad, proj, height, normSq]
  by_contra hcon
  obtain ⟨z, hz, hz0⟩ := hS.intermediate_value₂ (f := fun z => (fderiv ℝ fold z).det)
    (g := fun _ => 0) (a := y) (b := 0) ⟨hy, hd⟩ h0 hcont continuousOn_const
    (not_lt.1 hcon) det_fderiv_fold_zero_pos.le
  exact hne z hz hz0

theorem mirror_foldExt_mem_ball {y : ℝ × ℝ × ℝ} (hy : y ∈ ball) : foldDown y ∈ ball :=
  mirror_mem_ball.2 (foldExt_mem_half (mirror_mem_ball.2 hy)).1

theorem det_fderiv_foldExt_pos {y : ℝ × ℝ × ℝ} (hy : y ∈ ball) (hd : y ∈ foldDomain) :
    DifferentiableAt ℝ foldExt y ∧ 0 < (fderiv ℝ foldExt y).det := by
  have h : foldExt =ᶠ[𝓝 y] fold := by
    filter_upwards [isOpen_foldDomain.mem_nhds hd] with w hw using foldExt_of_mem hw
  exact ⟨((contDiffAt_fold hd).differentiableAt (by simp)).congr_of_eventuallyEq h,
    by rw [h.fderiv_eq]; exact det_fderiv_fold_pos hy hd⟩

theorem det_fderiv_foldDown_pos {y : ℝ × ℝ × ℝ} (hy : y ∈ ball) (hd : mirror y ∈ foldDomain) :
    DifferentiableAt ℝ foldDown y ∧ 0 < (fderiv ℝ foldDown y).det := by
  obtain ⟨hdiff, hpos⟩ := det_fderiv_foldExt_pos (mirror_mem_ball.2 hy) hd
  let m : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ :=
    (ContinuousLinearMap.id ℝ ℝ).prodMap
      ((ContinuousLinearMap.id ℝ ℝ).prodMap (-ContinuousLinearMap.id ℝ ℝ))
  have hm : ∀ z, HasFDerivAt mirror m z := fun z => m.hasFDerivAt
  have hdet : m.det * m.det = 1 := by
    simp [m, ContinuousLinearMap.det, LinearMap.det_prodMap]
  have h : HasFDerivAt foldDown (m.comp ((fderiv ℝ foldExt (mirror y)).comp m)) y :=
    (hm _).comp y (hdiff.hasFDerivAt.comp y (hm y))
  refine ⟨h.differentiableAt, ?_⟩
  rw [h.fderiv]
  simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
    at hdet hpos ⊢
  nlinarith

section Halves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type} [TopologicalSpace X] [ChartedSpace H X]
  {ι : X → ℝ × ℝ × ℝ}

/-- A self-map of a smooth domain covered by a local diffeomorphism of space is a local
diffeomorphism. -/
theorem isLocalDiffeomorphAt_of_covered (hι : Manifold.IsSmoothDomain I ι)
    {F G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {S U : Set (ℝ × ℝ × ℝ)} (hS : IsOpen S) (hU : IsOpen U)
    {k : X → X} (hk : ∀ w, ι (k w) = F (ι w))
    (hFU : ∀ y ∈ S ∩ range ι, F y ∈ U ∧ G (F y) = y)
    (hGS : ∀ q ∈ U ∩ range ι, G q ∈ S ∩ range ι ∧ F (G q) = q)
    (hF : ∀ y ∈ S ∩ range ι, ContDiffAt ℝ ∞ F y) (hG : ∀ q ∈ U ∩ range ι, ContDiffAt ℝ ∞ G q)
    {w : X} (hw : ι w ∈ S) : IsLocalDiffeomorphAt I I ∞ k w := by
  have : Nonempty X := ⟨w⟩
  have hinv : ∀ x, ι x ∈ U → ι (invFun ι (G (ι x))) = G (ι x) := fun x hx =>
    invFun_eq (hGS _ ⟨hx, mem_range_self x⟩).1.2
  refine hι.isLocalDiffeomorphAt (γ := fun x => invFun ι (G (ι x))) (S := ι ⁻¹' S) (U := ι ⁻¹' U)
    (hS.preimage hι.contMDiff.continuous) (hU.preimage hι.contMDiff.continuous)
    (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_) ?_ ?_ hw
  · show ι (k x) ∈ U
    rw [hk]; exact (hFU _ ⟨hx, mem_range_self x⟩).1
  · show ι (invFun ι (G (ι x))) ∈ S
    rw [hinv x hx]; exact (hGS _ ⟨hx, mem_range_self x⟩).1.1
  · show invFun ι (G (ι (k x))) = x
    rw [hk, (hFU _ ⟨hx, mem_range_self x⟩).2]
    exact leftInverse_invFun hι.injective x
  · apply hι.injective
    show ι (k (invFun ι (G (ι x)))) = ι x
    rw [hk, hinv x hx, (hGS _ ⟨hx, mem_range_self x⟩).2]
  · intro x hx
    exact (((hF _ ⟨hx, mem_range_self x⟩).contMDiffAt.comp x (hι.contMDiff x)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall hk)).contMDiffWithinAt
  · refine hι.contMDiffOn_of_comp (hU.preimage hι.contMDiff.continuous) fun x hx => ?_
    refine ((hG _ ⟨hx, mem_range_self x⟩).contMDiffAt.comp x
      (hι.contMDiff x)).contMDiffWithinAt.congr (fun y hy => ?_) ?_
    · exact hinv y hy
    · exact hinv x hx

/-- **The two halves of the ball.** -/
theorem exists_halves [CompactSpace X] [T2Space X] [IsManifold I ∞ X] [IsManifold I 1 X]
    (hι : Manifold.IsSmoothDomain I ι) (hrange : range ι = ball)
    {o : Manifold.Orientation I X}
    {oV : _root_.Orientation ℝ (ℝ × ℝ × ℝ) (Fin (finrank ℝ (ℝ × ℝ × ℝ)))}
    (ho : o.Preserves (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) oV) ι) :
    ∃ k₁ k₂ : X → X, (Continuous k₁ ∧ Continuous k₂) ∧ (Injective k₁ ∧ Injective k₂) ∧
      range k₁ ∪ range k₂ = univ ∧ (∀ w, ι (k₁ w) = foldExt (ι w)) ∧
      (∀ w, ι (k₂ w) = foldDown (ι w)) ∧
      (∀ w, ι w ∈ foldDomain → IsLocalDiffeomorphAt I I ∞ k₁ w ∧ o.PreservesAt o k₁ w) ∧
      ∀ w, mirror (ι w) ∈ foldDomain → IsLocalDiffeomorphAt I I ∞ k₂ w ∧ o.PreservesAt o k₂ w := by
  have hb : ∀ w, ι w ∈ ball := fun w => hrange ▸ mem_range_self w
  have hlift : ∀ y ∈ ball, ∃ w, ι w = y := fun y hy => hrange.ge hy
  choose k₁ hk₁ using fun w => hlift _ (foldExt_mem_half (hb w)).1
  choose k₂ hk₂ using fun w => hlift _ (mirror_foldExt_mem_ball (hb w))
  have hind : Topology.IsInducing ι :=
    (hι.contMDiff.continuous.isClosedEmbedding hι.injective).isInducing
  have hinj₁ : Injective k₁ := fun a b h => hι.injective (by
    rw [← unfold_foldExt (ι a), ← unfold_foldExt (ι b), ← hk₁, ← hk₁, h])
  have hinj₂ : Injective k₂ := fun a b h => by
    have h' : mirror (foldExt (mirror (ι a))) = mirror (foldExt (mirror (ι b))) :=
      (hk₂ a).symm.trans ((congrArg ι h).trans (hk₂ b))
    have h2 := congrArg (fun y => mirror (unfold (mirror y))) h'
    simp only [mirror_mirror, unfold_foldExt] at h2
    exact hι.injective h2
  refine ⟨k₁, k₂, ⟨?_, ?_⟩, ⟨hinj₁, hinj₂⟩, ?_, hk₁, hk₂, fun w hw => ?_, fun w hw => ?_⟩
  · rw [hind.continuous_iff]
    exact (continuousOn_foldExt.comp_continuous hι.contMDiff.continuous hb).congr fun w =>
        (hk₁ w).symm
  · rw [hind.continuous_iff]
    exact (continuousOn_foldDown.comp_continuous hι.contMDiff.continuous hb).congr
      fun w => (hk₂ w).symm
  · refine eq_univ_of_forall fun w => ?_
    rcases le_total 0 (ι w).2.2 with hz | hz
    · obtain ⟨v, hv⟩ := hlift _ (unfold_mem_ball ⟨hb w, hz⟩)
      exact Or.inl ⟨v, hι.injective (by rw [hk₁, hv, foldExt_unfold ⟨hb w, hz⟩])⟩
    · have hm : mirror (ι w) ∈ half := ⟨mirror_mem_ball.2 (hb w), neg_nonneg.2 hz⟩
      obtain ⟨v, hv⟩ := hlift _ (mirror_mem_ball.2 (unfold_mem_ball hm))
      exact Or.inr ⟨v, hι.injective (by
        rw [hk₂, hv, foldDown, mirror_mirror, foldExt_unfold hm, mirror_mirror])⟩
  · have hloc : IsLocalDiffeomorphAt I I ∞ k₁ w := by
      refine isLocalDiffeomorphAt_of_covered hι (G := unfold) (S := foldDomain)
        (U := {q | 0 < q.2.2}) isOpen_foldDomain (isOpen_lt continuous_const continuous_snd.snd)
        hk₁ ?_ ?_ ?_ ?_ hw <;> rw [hrange]
      · exact fun y hy => ⟨by rw [foldExt_of_mem hy.1]; exact fold_snd_pos hy.1, unfold_foldExt y⟩
      · exact fun q hq => ⟨⟨unfold_mem_foldDomain ⟨hq.2, hq.1.le⟩ hq.1,
          unfold_mem_ball ⟨hq.2, hq.1.le⟩⟩, foldExt_unfold ⟨hq.2, hq.1.le⟩⟩
      · exact fun y hy => (contDiffAt_fold hy.1).congr_of_eventuallyEq (by
          filter_upwards [isOpen_foldDomain.mem_nhds hy.1] with z hz using foldExt_of_mem hz)
      · exact fun q hq => contDiffAt_unfold (mem_unfoldDomain ⟨hq.2, hq.1.le⟩ hq.1)
    obtain ⟨hFd, hdet⟩ := det_fderiv_foldExt_pos (hb w) hw
    exact ⟨hloc, Manifold.IsSmoothDomain.preservesAt_of_ambient oV hk₁ (ho w) (ho _) hdet hFd
      (hι.contMDiff.mdifferentiableAt (by simp)) (hι.contMDiff.mdifferentiableAt (by simp))
      (hloc.mdifferentiableAt (by simp))⟩
  · have hloc : IsLocalDiffeomorphAt I I ∞ k₂ w := by
      refine isLocalDiffeomorphAt_of_covered hι (G := fun q => mirror (unfold (mirror q)))
        (S := mirror ⁻¹' foldDomain) (U := {q | q.2.2 < 0})
        (isOpen_foldDomain.preimage continuous_mirror)
        (isOpen_lt continuous_snd.snd continuous_const) hk₂ ?_ ?_ ?_ ?_ hw <;> rw [hrange]
      · intro y hy
        refine ⟨?_, by simp only [foldDown, mirror_mirror, unfold_foldExt]⟩
        show -(foldExt (mirror y)).2.2 < 0
        rw [foldExt_of_mem hy.1]
        exact neg_lt_zero.2 (fold_snd_pos hy.1)
      · intro q hq
        have hm : mirror q ∈ half := ⟨mirror_mem_ball.2 hq.2, neg_nonneg.2 (le_of_lt hq.1)⟩
        refine ⟨⟨?_, mirror_mem_ball.2 (unfold_mem_ball hm)⟩, ?_⟩
        · show mirror (mirror (unfold (mirror q))) ∈ foldDomain
          rw [mirror_mirror]
          exact unfold_mem_foldDomain hm (neg_pos.2 hq.1)
        · simp only [foldDown, mirror_mirror, foldExt_unfold hm]
      · intro y hy
        have hm : mirror y ∈ foldDomain := hy.1
        have h1 : ContDiffAt ℝ ∞ foldExt (mirror y) :=
          (contDiffAt_fold hm).congr_of_eventuallyEq (by
            filter_upwards [isOpen_foldDomain.mem_nhds hm] with z hz using foldExt_of_mem hz)
        exact contDiff_mirror.contDiffAt.comp y (h1.comp y contDiff_mirror.contDiffAt)
      · exact fun q hq => contDiff_mirror.contDiffAt.comp q ((contDiffAt_unfold (mem_unfoldDomain
          ⟨mirror_mem_ball.2 hq.2, neg_nonneg.2 (le_of_lt hq.1)⟩ (neg_pos.2 hq.1))
          ).comp q contDiff_mirror.contDiffAt)
    obtain ⟨hFd, hdet⟩ := det_fderiv_foldDown_pos (hb w) hw
    exact ⟨hloc, Manifold.IsSmoothDomain.preservesAt_of_ambient oV hk₂ (ho w) (ho _) hdet hFd
      (hι.contMDiff.mdifferentiableAt (by simp)) (hι.contMDiff.mdifferentiableAt (by simp))
      (hloc.mdifferentiableAt (by simp))⟩

end Halves

end BordismB.HalfBall
