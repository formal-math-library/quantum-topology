/-
The signed self plumbings of a dual disc as an intersection number.
-/
import Canon.Lemmas.DiscEmbedding.Good.Fold.ClosedTube
import Canon.Lemmas.DiscEmbedding.Grope.FingerCommute.Step.SelfCount
import Canon.Lemmas.Manifold.TubeIntersection.Self

/-!
# The self plumbings of a dual disc as an intersection number

The core of a dual disc closed up by its small disc meets a small pushoff of itself, with signs,
twice as often as there are self plumbings, up to one sign common to all of them.

## Main results

* `DiscEmbedding.DualDisc.exists_intersectionNumber_eq`: the count.
-/

open Set Filter Metric Function Complex Topology Module
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

/-- The plane with its standard orientation as a manifold. -/
def planeOrientation : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ :=
  Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) (finBasis ℝ ℂ).orientation

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold J ∞ M] [IsManifold J 1 M]
  [T2Space M] {W : Set M} {ι : Type*} {S : DualSystem J W ι} {i : ι}

namespace DualDisc

omit [IsManifold J ∞ M] [IsManifold J 1 M] [FiniteDimensional ℝ EM] [T2Space M] in
/-- Values of a compact part of the disc avoid the nearby levels of the deep part of the small
disc. -/
theorem eventually_disc_ne (δ : DualDisc S i) [T2Space M] {T : Set ℂ} (hT : IsCompact T)
    (hT' : ∀ z ∈ T, ‖z‖ < δ.holeRadius) :
    ∀ᶠ w : ℂ × ℂ in 𝓝 0, ∀ a ∈ closedBall (0 : ℂ) 1, ∀ z ∈ T,
      δ.disc.toFun () (a, w.1) ≠ S.torus i (z, (δ.level : ℂ) + w.2) := by
  refine ((isCompact_closedBall (0 : ℂ) 1).prod hT).eventually_forall_of_forall_eventually
    (P := fun w p => δ.disc.toFun () (p.1, w.1) ≠ S.torus i (p.2, (δ.level : ℂ) + w.2))
    (fun p hp => ?_) |>.mono fun w h a ha z hz => h (a, z) ⟨ha, hz⟩
  obtain ⟨ha, hz⟩ := hp
  have h1 : ContinuousAt (fun q : (ℂ × ℂ) × ℂ × ℂ => δ.disc.toFun () (q.2.1, q.1.1)) (0, p) :=
    ((δ.disc.contMDiffOn ()).continuousOn.continuousAt ((isOpen_ball.prod isOpen_ball).mem_nhds
      (show (p.1, (0 : ℂ)) ∈ _ from ⟨closedBall_subset_ball one_lt_two ha,
        mem_ball_self δ.disc.radius_pos⟩))).comp'
      (f := fun q : (ℂ × ℂ) × ℂ × ℂ => (q.2.1, q.1.1)) (by fun_prop)
  have h2 : ContinuousAt
      (fun q : (ℂ × ℂ) × ℂ × ℂ => S.torus i (q.2.2, (δ.level : ℂ) + q.1.2)) (0, p) :=
    ((S.isTube i).contMDiff.continuous.comp (by fun_prop)).continuousAt
  exact h1.ne_iff_eventually_ne h2 |>.1 (by
    simp only [Prod.fst_zero, Prod.snd_zero, add_zero]
    exact fun h => δ.torus_mem p.2 (hT' _ hz) (mem_iUnion.2 ⟨(), p.1, ha, h⟩))

omit [IsManifold J ∞ M] [IsManifold J 1 M] [FiniteDimensional ℝ EM] in
/-- A small pushoff of the closed-up core and the core meet in a bounded region. -/
theorem eventually_closedTube_mem (δ : DualDisc S i) :
    ∀ᶠ v in 𝓝[≠] (0 : ℂ), ∀ a b : ℂ, δ.closedTube (a, 0) = δ.closedTube (b, v) →
      a ∈ closedBall (0 : ℂ) 2 ∧ b ∈ closedBall (0 : ℂ) 2 := by
  set φ := OpenPartialHomeomorph.univBall (0 : ℂ) δ.disc.radius
  have hφ : Tendsto φ (𝓝 0) (𝓝 0) := by
    simpa [φ] using (OpenPartialHomeomorph.continuous_univBall (0 : ℂ) δ.disc.radius).tendsto 0
  have hT' : ∀ z ∈ closedBall (0 : ℂ) (δ.holeRadius / 2), ‖z‖ < δ.holeRadius := fun z hz =>
    (mem_closedBall_zero_iff.1 hz).trans_lt (half_lt_self δ.holeRadius_mem.1)
  have h := δ.eventually_disc_ne (isCompact_closedBall _ _) hT'
  have h1 := ((hφ.prodMk_nhds (tendsto_const_nhds (x := (0 : ℂ)))).eventually h).filter_mono
    (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ))
  have h2 := (((tendsto_const_nhds (x := (0 : ℂ))).prodMk_nhds hφ).eventually h).filter_mono
    (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ))
  have hz : ∀ x : ℂ, 2 < ‖x‖ → (δ.holeRadius : ℂ) / x ∈ closedBall 0 (δ.holeRadius / 2) :=
    fun x hx => by
      rw [mem_closedBall_zero_iff, norm_div, Complex.norm_of_nonneg δ.holeRadius_mem.1.le]
      exact div_le_div_of_nonneg_left δ.holeRadius_mem.1.le two_pos hx.le
  filter_upwards [h1, h2, self_mem_nhdsWithin] with v hv1 hv2 hv0 a b he
  have hlev : ∀ x y : ℂ, 1 ≤ ‖x‖ → 1 ≤ ‖y‖ → δ.closedTube (x, 0) ≠ δ.closedTube (y, v) := by
    intro x y hx hy h
    rw [δ.closedTube_zero_of_one_le hx, δ.closedTube_of_one_le hy] at h
    exact univBall_ne_zero δ.disc.radius_pos hv0
      (by simpa using ((S.isTube i).eq_iff _ _).1 h |>.1.symm)
  simp only [mem_closedBall_zero_iff]
  rcases lt_or_ge 2 ‖a‖ with ha | ha
  · exfalso
    rcases lt_or_ge ‖b‖ 1 with hb | hb
    · rw [δ.closedTube_zero_of_one_le (by linarith), δ.closedTube_of_le_one hb.le] at he
      exact hv1 b (mem_closedBall_zero_iff.2 hb.le) _ (hz a ha) (by simpa using he.symm)
    · exact hlev a b (by linarith) hb he
  refine ⟨ha, not_lt.1 fun hb => ?_⟩
  rcases lt_or_ge ‖a‖ 1 with ha1 | ha1
  · rw [δ.closedTube_zero_of_le_one ha1.le, δ.closedTube_of_one_le (by linarith)] at he
    exact hv2 a (mem_closedBall_zero_iff.2 ha1.le) _ (hz b hb) he
  · exact hlev a b ha1 (by linarith) he

/-- The common sign of the double points. -/
def closedSign (δ : DualDisc S i) (o : Manifold.Orientation J M) : ℤ :=
  Manifold.pushoffSign planeOrientation planeOrientation o δ.closedTube (id : ℂ → ℂ) (0, 0) 0 *
    (SignType.sign (fderiv ℝ (OpenPartialHomeomorph.univBall (0 : ℂ) δ.disc.radius).symm 0).det : ℤ)

omit [T2Space M] [IsManifold J ∞ M] [FiniteDimensional ℝ EM] in
/-- The common sign is not zero. -/
theorem closedSign_ne_zero (δ : DualDisc S i) (o : Manifold.Orientation J M) :
    δ.closedSign o ≠ 0 := by
  refine mul_ne_zero (Manifold.pushoffSign_ne_zero _) ?_
  set φ := OpenPartialHomeomorph.univBall (0 : ℂ) δ.disc.radius with hφ
  have hρ := δ.disc.radius_pos
  have hd : HasFDerivAt φ.symm (fderiv ℝ φ.symm 0) (φ 0) := by
    rw [hφ, OpenPartialHomeomorph.univBall_apply_zero]
    exact (((OpenPartialHomeomorph.contDiffOn_univBall_symm (n := 1)).contDiffAt
      (isOpen_ball.mem_nhds (mem_ball_self hρ))).differentiableAt one_ne_zero).hasFDerivAt
  have hcomp := hd.comp (0 : ℂ)
    ((OpenPartialHomeomorph.contDiff_univBall (n := 1)).differentiable one_ne_zero 0).hasFDerivAt
  rw [show φ.symm ∘ φ = id from funext fun x => φ.left_inv (by simp [hφ])] at hcomp
  have h1 : LinearMap.det (fderiv ℝ φ.symm 0 : ℂ →ₗ[ℝ] ℂ) *
      LinearMap.det (fderiv ℝ φ 0 : ℂ →ₗ[ℝ] ℂ) = 1 := by
    have := congrArg (fun L : ℂ →L[ℝ] ℂ => LinearMap.det (L : ℂ →ₗ[ℝ] ℂ))
      (hcomp.unique (hasFDerivAt_id (0 : ℂ)))
    simpa [LinearMap.det_comp] using this
  rcases (left_ne_zero_of_mul_eq_one h1).lt_or_gt with h | h
  · rw [show (fderiv ℝ φ.symm 0).det = LinearMap.det (fderiv ℝ φ.symm 0 : ℂ →ₗ[ℝ] ℂ) from rfl,
      sign_neg h]
    decide
  · rw [show (fderiv ℝ φ.symm 0).det = LinearMap.det (fderiv ℝ φ.symm 0 : ℂ →ₗ[ℝ] ℂ) from rfl,
      sign_pos h]
    decide

omit [T2Space M] in
/-- The factor of the sheets does not depend on the points. -/
theorem pushoffSign_closedTube (δ : DualDisc S i) (o : Manifold.Orientation J M) (b x : ℂ) :
    Manifold.pushoffSign planeOrientation planeOrientation o δ.closedTube (id : ℂ → ℂ) (b, 0) x =
      Manifold.pushoffSign planeOrientation planeOrientation o δ.closedTube (id : ℂ → ℂ) (0, 0) 0 := by
  have hG := δ.isLocalDiffeomorph_closedTube
  have key := fun (p : ℂ → ℂ × ℂ) (hp : Continuous p) (y y' : ℂ) =>
    Manifold.pushoffSign_eq_of_isPreconnected (oA := planeOrientation) (oB := planeOrientation)
      (oN := o) (G := δ.closedTube) (ψ := (id : ℂ → ℂ)) (p := p) isOpen_univ isPreconnected_univ
      contMDiffOn_id (fun x _ => by rw [mfderiv_id]; exact bijective_id) hp.continuousOn
      (fun x _ => (hG.contMDiff.contMDiffAt).of_le (by simp))
      (fun x _ => (hG.mfderivToContinuousLinearEquiv (by simp) (p x)).bijective)
      (x₁ := y') (mem_univ y') (x := y) (mem_univ y)
  rw [key (fun _ => (b, 0)) continuous_const x b]
  exact key (fun y => (y, 0)) (by fun_prop) b 0

omit [T2Space M] in
/-- **The sign of a double point** is the common sign times the sign of its plumbing. -/
theorem intersectionSign_closedTube (δ : DualDisc S i) (o : Manifold.Orientation J M)
    {p q : ℂ} {σ : Bool}
    (hpl : ∀ᶠ x in 𝓝 p, δ.closedTube (x, 0) =
      δ.closedTube (q, (OpenPartialHomeomorph.univBall (0 : ℂ) δ.disc.radius).symm
        (sheetFlip σ (x - p)))) :
    Manifold.intersectionSign planeOrientation planeOrientation o
        (fun a => δ.closedTube (a, 0)) (fun a => δ.closedTube (a, 0)) p q =
      δ.closedSign o * if σ then 1 else -1 := by
  set φ := OpenPartialHomeomorph.univBall (0 : ℂ) δ.disc.radius with hφ
  set G := δ.closedTube with hG
  have hρ := δ.disc.radius_pos
  have hloc := δ.isLocalDiffeomorph_closedTube
  have hφ0 : φ.symm 0 = 0 := by
    rw [hφ]; exact OpenPartialHomeomorph.univBall_symm_apply_center 0 _
  have he : G (p, 0) = G (q, 0) := by
    rw [hpl.self_of_nhds, sub_self, sheetFlip_zero, hφ0]
  set s := (hloc (q, 0)).localInverse with hs
  have hsq : s (G (q, 0)) = (q, 0) :=
    (hloc (q, 0)).localInverse_left_inv (hloc (q, 0)).localInverse_mem_target
  have hGs : (fun y => G (s y)) =ᶠ[𝓝 (G (q, 0))] id :=
    (hloc (q, 0)).localInverse_eventuallyEq_right
  have hsd : MDifferentiableAt J (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) s (G (p, 0)) := by
    rw [he]
    exact (hloc (q, 0)).localInverse_contMDiffAt.mdifferentiableAt (by simp)
  have hf : MDifferentiableAt 𝓘(ℝ, ℂ) J (fun a => G (a, 0)) p :=
    ((Manifold.contMDiff_pushoff hloc (0 : ℂ)).mdifferentiableAt (by simp))
  have hkey := Manifold.intersectionSign_pushoff_eq (oA := planeOrientation)
    (oB := planeOrientation) (oN := o) (f := fun a => G (a, 0)) (G := G) (s := s)
    (ψ := (id : ℂ → ℂ)) (x := p) (b := q) (v := 0) (by simp only [id_eq, he, hsq])
    (by simp only [id_eq, he]; exact hGs) (hloc.mdifferentiable (by simp) _)
    (hloc.mfderivToContinuousLinearEquiv (by simp) _).bijective hsd hf mdifferentiableAt_id
    (by rw [mfderiv_id]; exact bijective_id)
  rw [id_eq, hG, δ.pushoffSign_closedTube] at hkey
  rw [hG] at *
  refine hkey.trans ?_
  rw [closedSign, mul_assoc]
  congr 1
  -- the fibre coordinate near `p`
  have hlim : Tendsto (fun x : ℂ => (q, φ.symm (sheetFlip σ (x - p)))) (𝓝 p) (𝓝 (q, 0)) := by
    have hc : ContinuousAt φ.symm 0 :=
      (OpenPartialHomeomorph.continuousOn_univBall_symm (0 : ℂ) _).continuousAt
        (isOpen_ball.mem_nhds (mem_ball_self hρ))
    have h1 : Tendsto (fun x : ℂ => PlumbedDiscs.flipMap σ (x - p)) (𝓝 p) (𝓝 0) := by
      simpa [Function.comp_def] using
        ((PlumbedDiscs.flipMap σ).continuous.comp (continuous_sub_right p)).tendsto p
    simp only [PlumbedDiscs.flipMap_apply] at h1
    exact tendsto_const_nhds.prodMk_nhds (hφ0 ▸ hc.tendsto.comp h1)
  have hev : (fun z => (s (G (id z, 0))).2) =ᶠ[𝓝 p]
      fun z => φ.symm (PlumbedDiscs.flipMap σ (z - p)) := by
    filter_upwards [hpl, hlim.eventually ((hloc (q, 0)).localInverse_eventuallyEq_left)] with x h1 h2
    rw [id, h1, PlumbedDiscs.flipMap_apply]
    exact congrArg Prod.snd h2
  have hd : HasFDerivAt (fun z => φ.symm (PlumbedDiscs.flipMap σ (z - p)))
      ((fderiv ℝ φ.symm 0).comp (PlumbedDiscs.flipMap σ)) p := by
    have h1 : HasFDerivAt (fun z => PlumbedDiscs.flipMap σ (z - p)) (PlumbedDiscs.flipMap σ) p := by
      exact (PlumbedDiscs.flipMap σ).hasFDerivAt.comp p ((hasFDerivAt_id p).sub_const p)
    refine HasFDerivAt.comp p ?_ h1
    rw [sub_self, map_zero]
    exact (((OpenPartialHomeomorph.contDiffOn_univBall_symm (n := 1)).contDiffAt
      (isOpen_ball.mem_nhds (mem_ball_self hρ))).differentiableAt one_ne_zero).hasFDerivAt
  rw [hev.fderiv_eq, hd.fderiv]
  rw [show ((fderiv ℝ φ.symm 0).comp (PlumbedDiscs.flipMap σ)).det =
    (fderiv ℝ φ.symm 0).det * (PlumbedDiscs.flipMap σ).det from LinearMap.det_comp _ _, sign_mul]
  push_cast
  congr 1
  cases σ
  · rw [show (PlumbedDiscs.flipMap false).det = -1 from Complex.det_conjLIE]
    simp
  · rw [show (PlumbedDiscs.flipMap true).det = 1 from LinearMap.det_id]
    simp

omit [IsManifold J ∞ M] [IsManifold J 1 M] [FiniteDimensional ℝ EM] [T2Space M] in
/-- Near a preimage of a pair the closed-up core is read in the fibre at its partner. -/
theorem eventually_closedTube_plumbed (δ : DualDisc S i) {pq : (Unit × ℂ) × (Unit × ℂ)}
    (hpq : pq ∈ δ.disc.pairs) :
    (∀ᶠ x in 𝓝 pq.1.2, δ.closedTube (x, 0) = δ.closedTube (pq.2.2,
      (OpenPartialHomeomorph.univBall (0 : ℂ) δ.disc.radius).symm
        (sheetFlip (δ.disc.sign pq) (x - pq.1.2)))) ∧
    ∀ᶠ x in 𝓝 pq.2.2, δ.closedTube (x, 0) = δ.closedTube (pq.1.2,
      (OpenPartialHomeomorph.univBall (0 : ℂ) δ.disc.radius).symm
        (sheetFlip (δ.disc.sign pq) (x - pq.2.2))) := by
  set D := δ.disc with hD
  set φ := OpenPartialHomeomorph.univBall (0 : ℂ) D.radius with hφ
  obtain ⟨hp, hq⟩ := D.norm_pairs pq hpq
  have hρ := D.radius_pos
  have h0 : ‖(0 : ℂ)‖ < D.radius := by simpa using hρ
  have hin : ∀ y : ℂ, ‖y‖ < D.radius → φ (φ.symm y) = y := fun y hy =>
    φ.right_inv (by rw [hφ, OpenPartialHomeomorph.univBall_target _ hρ]; simpa using hy)
  constructor
  · filter_upwards [ball_mem_nhds pq.1.2 hρ] with x hx
    rw [mem_ball, dist_eq_norm] at hx
    have hxn : ‖x‖ ≤ 1 := by linarith [norm_sub_norm_le x pq.1.2]
    have hf : ‖sheetFlip (D.sign pq) (x - pq.1.2)‖ < D.radius := by rwa [PlumbedDiscs.norm_sheetFlip]
    rw [δ.closedTube_zero_of_le_one hxn, δ.closedTube_of_le_one (by linarith), hin _ hf]
    have := D.plumbed pq hpq (x - pq.1.2) 0 hx h0
    rwa [add_sub_cancel, sheetFlip_zero, add_zero] at this
  · filter_upwards [ball_mem_nhds pq.2.2 hρ] with x hx
    rw [mem_ball, dist_eq_norm] at hx
    have hxn : ‖x‖ ≤ 1 := by linarith [norm_sub_norm_le x pq.2.2]
    have hf : ‖sheetFlip (D.sign pq) (x - pq.2.2)‖ < D.radius := by rwa [PlumbedDiscs.norm_sheetFlip]
    rw [δ.closedTube_zero_of_le_one hxn, δ.closedTube_of_le_one (by linarith), hin _ hf]
    have := D.plumbed pq hpq 0 (sheetFlip (D.sign pq) (x - pq.2.2)) h0 hf
    rw [add_zero, sheetFlip_sheetFlip, add_sub_cancel, sheetFlip_zero] at this
    exact this.symm

/-- **The count.** For small pushoffs the intersection number of the closed-up core with the
pushoff is twice the signed self count, up to a common sign. -/
theorem exists_intersectionNumber_eq (δ : DualDisc S i) (o : Manifold.Orientation J M) :
    ∃ k : ℤ, k ≠ 0 ∧ ∀ᶠ v in 𝓝[≠] (0 : ℂ),
      Manifold.intersectionNumber planeOrientation planeOrientation o
        (fun a => δ.closedTube (a, 0)) (fun b => δ.closedTube (b, v)) =
        k * δ.disc.selfCount () := by
  classical
  refine ⟨2 * δ.closedSign o, mul_ne_zero two_ne_zero (δ.closedSign_ne_zero o), ?_⟩
  set f : ℂ → M := fun a => δ.closedTube (a, 0)
  set sgn : ℂ × ℂ → ℤ := fun x =>
    Manifold.intersectionSign planeOrientation planeOrientation o f f x.1 x.2 with hsgn
  have hsign : ∀ pq ∈ δ.disc.pairs,
      sgn (pq.1.2, pq.2.2) = δ.closedSign o * (if δ.disc.sign pq then 1 else -1) ∧
      sgn (pq.2.2, pq.1.2) = δ.closedSign o * (if δ.disc.sign pq then 1 else -1) := fun pq hpq =>
    ⟨δ.intersectionSign_closedTube o (δ.eventually_closedTube_plumbed hpq).1,
      δ.intersectionSign_closedTube o (δ.eventually_closedTube_plumbed hpq).2⟩
  have hne : ∀ a b, a ≠ b → f a = f b → sgn (a, b) ≠ 0 := fun a b hab he => by
    obtain ⟨pq, hpq, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := δ.closedTube_eq_iff.1 ⟨hab, he⟩
    · rw [(hsign pq hpq).1]
      exact mul_ne_zero (δ.closedSign_ne_zero o) (by split_ifs <;> norm_num)
    · rw [(hsign pq hpq).2]
      exact mul_ne_zero (δ.closedSign_ne_zero o) (by split_ifs <;> norm_num)
  have hint : ∀ a b, a ≠ b → f a = f b →
      a ∈ interior (closedBall (0 : ℂ) 2) ∧ b ∈ interior (closedBall (0 : ℂ) 2) := fun a b hab he => by
    rw [interior_closedBall _ two_ne_zero, mem_ball_zero_iff, mem_ball_zero_iff]
    obtain ⟨pq, hpq, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := δ.closedTube_eq_iff.1 ⟨hab, he⟩ <;>
      obtain ⟨h1, h2⟩ := δ.disc.norm_pairs pq hpq <;>
      constructor <;> linarith [δ.disc.radius_pos]
  filter_upwards [Manifold.eventually_intersectionNumber_pushoff_self (oA := planeOrientation)
    (oN := o) δ.isLocalDiffeomorph_closedTube (g := f) (fun a => rfl) (isCompact_closedBall 0 2)
    hint hne δ.eventually_closedTube_mem] with v hv
  rw [hv.2]
  set A := δ.disc.pairs.image fun pq => (pq.1.2, pq.2.2) with hA
  set B := δ.disc.pairs.image fun pq => (pq.2.2, pq.1.2) with hB
  have hinj : ∀ pq ∈ δ.disc.pairs, ∀ pq' ∈ δ.disc.pairs, pq.1.2 = pq'.1.2 → pq = pq' :=
    fun pq hpq pq' hpq' h => by
      by_contra hne'
      have := (δ.disc.separated pq hpq pq' hpq').1 rfl hne'
      rw [h, sub_self, norm_zero] at this
      linarith [δ.disc.radius_pos]
  have hiA : Set.InjOn (fun pq : (Unit × ℂ) × (Unit × ℂ) => (pq.1.2, pq.2.2)) ↑δ.disc.pairs :=
    fun pq hpq pq' hpq' h => hinj pq hpq pq' hpq' (Prod.ext_iff.1 h).1
  have hiB : Set.InjOn (fun pq : (Unit × ℂ) × (Unit × ℂ) => (pq.2.2, pq.1.2)) ↑δ.disc.pairs :=
    fun pq hpq pq' hpq' h => hinj pq hpq pq' hpq' (Prod.ext_iff.1 h).2
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    obtain ⟨pq, hpq, rfl⟩ := Finset.mem_image.1 hxA
    obtain ⟨pq', hpq', he⟩ := Finset.mem_image.1 hxB
    have := (δ.disc.separated pq hpq pq' hpq').2.2 rfl
    rw [show pq'.2.2 = pq.1.2 from (Prod.ext_iff.1 he).1, sub_self, norm_zero] at this
    linarith [δ.disc.radius_pos]
  have hset : {p : ℂ × ℂ | p.1 ≠ p.2 ∧ f p.1 = f p.2} = ↑(A ∪ B) := by
    ext ⟨a, b⟩
    rw [mem_ofPred_eq, δ.closedTube_eq_iff, Finset.coe_union, hA, hB]
    simp only [Finset.coe_image, mem_union, mem_image, Finset.mem_coe, Prod.mk.injEq]
    constructor
    · rintro ⟨pq, hpq, h | h⟩
      exacts [Or.inl ⟨pq, hpq, h.1.symm, h.2.symm⟩, Or.inr ⟨pq, hpq, h.1.symm, h.2.symm⟩]
    · rintro (⟨pq, hpq, h⟩ | ⟨pq, hpq, h⟩)
      exacts [⟨pq, hpq, Or.inl ⟨h.1.symm, h.2.symm⟩⟩, ⟨pq, hpq, Or.inr ⟨h.1.symm, h.2.symm⟩⟩]
  refine (finsum_mem_congr hset fun _ _ => rfl).trans ?_
  rw [finsum_mem_coe_finset, Finset.sum_union hAB,
    Finset.sum_image hiA, Finset.sum_image hiB,
    ← Finset.sum_add_distrib, PlumbedDiscs.selfCount, Finset.mul_sum]
  refine Finset.sum_congr rfl fun pq hpq => ?_
  obtain ⟨h1, h2⟩ := hsign pq hpq
  simp only [hsgn] at h1 h2
  simp only [h1, h2, and_self, if_true]
  ring

end DualDisc

end DiscEmbedding
