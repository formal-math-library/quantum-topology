/-
Holomorphic curves that are graphs over a holomorphic curve tend to it with their functions.
-/
import Canon.Lemmas.EmbeddedContact.Adjunction.Basic
import Canon.Lemmas.EmbeddedContact.Index.Diffeomorphism
import Canon.Lemmas.EmbeddedContact.Nearby.GraphOrientation
import Canon.Lemmas.EmbeddedContact.Nearby.Subsequences
import Canon.Lemmas.EmbeddedContact.WeightedCurve.ActionInequality
import Canon.Lemmas.EmbeddedContact.WeightedCurve.FarCurve
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Official
import Canon.Lemmas.EmbeddedContact.WeightedCurve.OneCurve

/-!
# Graphs of functions that tend to zero

Let holomorphic curves for structures that tend to that of a symplectisation be graphs over an
embedded holomorphic curve. If their functions tend to zero, uniformly with the first derivatives,
then the curves tend to this one, at all heights.

## Main results

* `EmbeddedContact.eventually_forall_count_eq`: intersections with discs.
* `EmbeddedContact.IsFramedCurve.tendstoCurrent`: the limit of the curves.
-/

universe u

open Complex FarFloer.Taubes Filter Function Manifold Manifold3 Metric Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {E : TangentBundle (𝓡 3) M → M} {u : Parametrisation M}
  {τ : u.Domain → ℤˣ} {l : u.Domain → ℤ} {f : u.Domain → ℝ × Space} {Y : u.Domain → ℂ}
  {T : u.Domain → ℂ →L[ℝ] ℂ} {A : u.Domain → ℝ → ℂ →L[ℝ] ℂ}
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  {α' : ℕ → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {X' : ℕ → M → ℝ × Space →L[ℝ] ℝ × Space} {L : ℝ}

section Comparison

variable (hα : IsContactForm o α) (hn : IsNondegenerateReeb α) (hJ : IsCompatibleStructure α J)
  (hE : IsLocalAddition E) (hu : IsFramedCurve α J u τ l f Y T A)
include hα hn hJ hE hu

/-- Discs whose boundaries do not meet small normal discs of a curve meet the curve and the graphs
of small functions equally often. -/
theorem exists_forall_hasIntersectionNumber_moved : ∃ r₀ > 0, ∀ g : u.Domain → ℂ,
    ContinuousOn g u.interior → (∀ z ∈ u.interior, ‖g z‖ < r₀) → ∀ D : ℂ → ℝ × M, Continuous D →
      (∀ x, ‖x‖ = 1 → ∀ z ∈ u.interior, ∀ w, ‖w‖ ≤ ‖g z‖ → D x ≠ (constantMove α J E u f w).map z) →
        ∀ k, HasIntersectionNumber α (ball 0 1 ×ˢ u.interior) D u.map k →
          HasIntersectionNumber α (ball 0 1 ×ˢ u.interior) D
            (moved E u (frameSection α J u f g ())).map k := by
  obtain ⟨r₁, hr₁, h1⟩ := exists_forall_isInvertible_normalDeriv hα hn hJ hE hu
  obtain ⟨r₂, K, hr₂, h2⟩ := exists_forall_abs_height_sub_le hα hn hJ hE hu
  have hu' := (isStableStructure_of_isContactForm hα hJ).isTamedCurve_iff.2 hu.isCurve
  obtain ⟨-, hT2, -, hman, hs, -⟩ := id hu'
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun g hg hgr D hD hb k hk => ?_⟩
  let H (t : ℝ) (z : u.Domain) : ℝ × M := (constantMove α J E u f (t * g z)).map z
  have hle {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (z : u.Domain) : ‖t * g z‖ ≤ ‖g z‖ := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  have hH : ContinuousOn (fun q : ℝ × u.Domain => H q.1 q.2) (Icc 0 1 ×ˢ u.interior) := by
    intro q hq
    exact (h1 q.2 hq.2 (q.1 * g q.2) ((hle hq.1 q.2).trans_lt ((hgr q.2 hq.2).trans_le
      (min_le_left _ _)))).1.continuousAt.comp_continuousWithinAt
        (f := fun q : ℝ × u.Domain => (q.2, q.1 * g q.2)) (continuousWithinAt_snd.prodMk
          (continuous_ofReal.continuousAt.comp_continuousWithinAt continuousWithinAt_fst |>.mul
            ((hg q.2 hq.2).comp continuousWithinAt_snd fun q hq => hq.2)))
  have h3 : H 0 = u.map := funext fun z =>
    (congrArg (fun w : ℂ => (constantMove α J E u f w).map z) (by simp)).trans
      (congrFun (map_constantMove_zero hE) z)
  have h4 : H 1 = (moved E u (frameSection α J u f g ())).map := funext fun z =>
    congrArg (fun w : ℂ => (constantMove α J E u f w).map z) (by simp)
  rw [← h4]
  refine HasIntersectionNumber.of_homotopy (G := fun _ => D) (H := H) (U := univ) (U' := u.interior)
    (isOpen_ball.prod hu'.isOpen_interior) (prod_mono_left (subset_univ _))
    (hD.comp continuous_snd).continuousOn hH ?_ (h3 ▸ hk)
  obtain ⟨R, hR⟩ :=
    (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hD.fst.continuousOn
  have hKc := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    ((isCompact_closedBall (0 : ℂ) 1).prod (hu'.isCompact_height (R + K)))
  have h5 : ContinuousOn (fun q : ℝ × ℂ × u.Domain => H q.1 q.2.2)
      (Icc 0 1 ×ˢ closedBall 0 1 ×ˢ {w ∈ u.interior | |(u.map w).1| ≤ R + K}) :=
    hH.comp (f := fun q : ℝ × ℂ × u.Domain => (q.1, q.2.2)) (by fun_prop) fun q hq =>
      ⟨hq.1, hq.2.2.1⟩
  convert hKc.of_isClosed_subset (hKc.isClosed.isClosed_eq (f := fun q => D q.2.1)
    (by fun_prop) h5) fun q hq => hq.1 using 1
  ext ⟨t, x, z⟩
  refine ⟨fun ⟨ht, hz, h⟩ => ⟨⟨ht, ball_subset_closedBall hz.1, hz.2, ?_⟩, h⟩,
    fun ⟨⟨ht, hx, hz, _⟩, h⟩ => ⟨ht, ⟨mem_ball_zero_iff.2 (lt_of_le_of_ne
      (mem_closedBall_zero_iff.1 hx) fun h' => hb x h' z hz _ (hle ht z) h), hz⟩, h⟩⟩
  have h6 := hR x (ball_subset_closedBall hz.1)
  have h7 := h2 z hz.2 _ ((hle ht z).trans_lt ((hgr z hz.2).trans_le (min_le_right _ _)))
  rw [show (constantMove α J E u f (t * g z)).map z = D x from h.symm, abs_sub_comm] at h7
  rw [Real.norm_eq_abs] at h6
  linarith [abs_sub_abs_le_abs_sub (u.map z).1 (D x).1]

/-- Points that are not near a holomorphic curve, far up or far down, are not on small normal discs
of it. -/
theorem TendstoCurve.eventually_ne_constantMove {X : M → ℝ × Space →L[ℝ] ℝ × Space}
    {c : ℕ → (ℂ → ℝ × M) → ℤ} {a : ℕ → ℝ} {m : ℝ × M → ℕ}
    (h : TendstoCurve α X univ (fun _ => u.image) c a m) (hm : IsClosed {p | m p ≠ 0}) {r : ℕ → ℝ}
    (hr : Tendsto r atTop (𝓝 0)) {K : Set (ℝ × M)} (hK : IsCompact K) (hK0 : ∀ p ∈ K, m p = 0) :
    ∀ᶠ n in atTop, ∀ p ∈ K, ∀ z ∈ u.interior, ∀ w : ℂ, ‖w‖ ≤ r n →
      raise (a n) p ≠ (constantMove α J E u f w).map z := by
  obtain ⟨N, ι, hι, hιe, -⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 3) (M := M)
  obtain ⟨r₁, C, hr₁, h1⟩ := exists_forall_norm_constantMove_sub_le hα hn hJ hE hu hι
  let F (p : ℝ × M) : ℝ × EuclideanSpace ℝ (Fin N) := (p.1, ι p.2)
  have hF : IsClosedEmbedding F := IsClosedEmbedding.id.prodMap hιe
  obtain ⟨δ, hδ, h2⟩ := (hK.image hF.continuous).exists_cthickening_subset_open
    (hF.isClosedMap _ hm).isOpen_compl (image_subset_iff.2 fun p hp hpm => by
      obtain ⟨q, hq, hqp⟩ := hpm
      exact hq (hF.injective hqp ▸ hK0 p hp))
  have h3 := h.eventually_notMem _ (hF.isCompact_preimage (hK.image hF.continuous).cthickening)
    (subset_univ _) fun p hp => by_contra fun hpm => h2 hp (mem_image_of_mem F hpm)
  have h4 : Tendsto (fun n => |C| * r n) atTop (𝓝 0) := by simpa using hr.const_mul |C|
  filter_upwards [h3, hr.eventually_lt_const hr₁, h4.eventually_le_const hδ] with n h3 hrn hCn p hp
    z hz w hw hpw
  refine h3 (raise (-a n) (u.map z)) (mem_cthickening_of_dist_le _ (F p) _ _
    (mem_image_of_mem F hp) ?_) ?_
  · have h5 := h1 z hz w (hw.trans_lt hrn)
    rw [← show raise (a n) p = (constantMove α J E u f w).map z from hpw] at h5
    have h6 : F p - F (raise (-a n) (u.map z)) =
        ((raise (a n) p).1 - (u.map z).1, ι (raise (a n) p).2 - ι (u.map z).2) := by
      refine Prod.ext ?_ rfl
      change p.1 - ((u.map z).1 + -a n) = p.1 + a n - (u.map z).1
      ring
    rw [dist_comm, dist_eq_norm, h6]
    exact h5.trans ((mul_le_mul (le_abs_self C) hw (norm_nonneg _) (abs_nonneg C)).trans hCn)
  · rw [show raise (a n) (raise (-a n) (u.map z)) = u.map z from
      Prod.ext (neg_add_cancel_right (u.map z).1 (a n)) rfl]
    exact mem_image_of_mem u.map hz

variable (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (hs : IsNearSequence o α J L α' X')
  {g : ℕ → u.Domain → ℂ} {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0))
  (hg : ∀ n, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (g n) u.interior ∧
    ∀ z ∈ u.interior, ‖fieldJet Y (g n) z‖ ≤ r n)
  {v : ℕ → Parametrisation M} (hv : ∀ n, (v n).IsTamedCurve (α' n) (X' n))
  {φ : ∀ n, u.Domain → (v n).Domain} (hφ : ∀ n, BijOn (φ n) u.interior (v n).interior ∧
    IsCarried (moved E u (frameSection α J u f (g n) ())) (v n) (φ n))
  {c : ℕ → (ℂ → ℝ × M) → ℤ} (hc : ∀ n, IsIntersectionCount (α' n) (v n) (c n))
  {c₀ : (ℂ → ℝ × M) → ℤ} (hc₀ : IsIntersectionCount α u c₀)
include he hs hr hg hv hφ hc hc₀

/-- **Intersections of discs** with the graphs of small functions over a holomorphic curve are those
with the curve. -/
theorem eventually_forall_count_eq : ∀ᶠ n in atTop, ∀ D : ℂ → ℝ × M,
    ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ D → (∀ x, ‖x‖ = 1 → ∀ z ∈ u.interior, ∀ w : ℂ,
      ‖w‖ ≤ r n → D x ≠ (constantMove α J E u f w).map z) → c n D = c₀ D := by
  obtain ⟨r₀, hr₀, h1⟩ := exists_forall_hasIntersectionNumber_moved hα hn hJ hE hu
  obtain ⟨-, hT2, -, hman, hus, -⟩ := hu.isCurve
  filter_upwards [eventually_forall_det_pos hα hn hJ hE hu hs.toTendstoStructure hr hg hv
    fun n => (hφ n).2, hr.eventually_lt_const hr₀] with n h2 hrn D hD hDb
  obtain ⟨-, hT2', -, hman', hvs, -⟩ := hv n
  have hgr (z : u.Domain) (hz : z ∈ u.interior) : ‖g n z‖ ≤ r n :=
    (norm_fst_le _).trans ((hg n).2 z hz)
  have h3 := h1 (g n) (hg n).1.continuousOn (fun z hz => (hgr z hz).trans_lt hrn) D hD.continuous
    (fun x hx z hz w hw => hDb x hx z hz w (hw.trans (hgr z hz))) (c₀ D) (hc₀ D hD fun x hx h => ?_)
  · have h4 : HasIntersectionNumber α (ball 0 1 ×ˢ u.interior) D ((v n).map ∘ φ n) (c₀ D) :=
      h3.congr (fun _ _ => rfl) fun r hr => ((hφ n).2.map_apply r.2 hr.2).symm
    have h5 := (h4.of_comp (isOpen_punctured (v := u)) (hφ n).1 h2).congr_form hα
      (hs.isContactForm n)
    refine (hc n D hD fun x hx h => ?_).unique (hs.isContactForm n) he
      (isOpen_ball.prod (hv n).isOpen_interior)
      ((hD.continuous.comp continuous_fst).continuousOn.prodMk
        (hvs.continuousOn.comp continuousOn_snd fun r hr => hr.2)) h5
    obtain ⟨_, h, h6⟩ := h
    obtain ⟨z, hz, rfl⟩ := (hφ n).1.surjOn h
    exact hDb x hx z hz _ (hgr z hz) (h6.symm.trans ((hφ n).2.map_apply z hz))
  · obtain ⟨z, hz, h⟩ := h
    exact hDb x hx z hz 0 (norm_zero.trans_le ((norm_nonneg _).trans (hgr z hz)))
      (h.symm.trans (congrFun (map_constantMove_zero hE) z).symm)

/-- The graphs of functions that tend to zero over a holomorphic curve have the limits of the curve,
far up and far down. -/
theorem TendstoCurve.of_isCarried {a : ℕ → ℝ} {m : ℝ × M → ℕ}
    (h : TendstoCurve α (complexStructure α J) univ (fun _ => u.image) (fun _ => c₀) a m)
    (hm : IsClosed {p | m p ≠ 0}) :
    TendstoCurve α (complexStructure α J) univ (fun n => (v n).image) c a m where
  eventually_notMem K hK _ hK0 := by
    filter_upwards [h.eventually_ne_constantMove hα hn hJ hE hu hm hr hK hK0] with n h1 p hp hpv
    obtain ⟨_, h2, h3⟩ := hpv
    obtain ⟨z, hz, rfl⟩ := (hφ n).1.surjOn h2
    exact h1 p hp z hz _ ((norm_fst_le _).trans ((hg n).2 z hz))
      (h3.symm.trans ((hφ n).2.map_apply z hz))
  eventually_eq ψ D hψ hD hDΩ hD0 hψm hDm hs' := by
    have h0 : ∀ p ∈ D '' sphere 0 1, m p = 0 :=
      forall_mem_image.2 fun x hx => by_contra fun hx0 => by
        rw [(hDm x (sphere_subset_closedBall hx)).1 hx0, mem_sphere_zero_iff_norm, norm_zero] at hx
        exact zero_ne_one hx
    filter_upwards [h.eventually_eq ψ D hψ hD hDΩ hD0 hψm hDm hs',
      h.eventually_ne_constantMove hα hn hJ hE hu hm hr ((isCompact_sphere (0 : ℂ) 1).image
        hD.continuous) h0,
      eventually_forall_count_eq hα hn hJ hE hu he hs hr hg hv hφ hc hc₀] with n h1 h2 h3
    rw [← h1]
    have h4 : ContDiff ℝ ∞ fun t : ℝ => t + a n := contDiff_id.add contDiff_const
    have h5 := (h4.contMDiff.comp hD.fst).prodMk hD.snd
    exact h3 _ h5 fun x hx => h2 _
      (mem_image_of_mem D (mem_sphere_zero_iff_norm.2 hx))

end Comparison

/-- **Graphs of functions that tend to zero** tend to the curve. -/
theorem IsFramedCurve.tendstoCurrent (hα : IsContactForm o α) (hn : IsNondegenerateReeb α)
    (hJ : IsCompatibleStructure α J) (hE : IsLocalAddition E)
    (hu : IsFramedCurve α J u τ l f Y T A) {P N : Set M →₀ ℕ}
    (hPN : u.HasEnds α P N) (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (h0 : ¬ IsOrbitCylinder α u) (hs : IsNearSequence o α J L α' X') {g : ℕ → u.Domain → ℂ}
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    (hg : ∀ n, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (g n) u.interior ∧
      ∀ z ∈ u.interior, ‖fieldJet Y (g n) z‖ ≤ r n) {v : ℕ → Parametrisation M}
    (hv : ∀ n, (v n).IsTamedCurve (α' n) (X' n) ∧ (v n).HasEnds (α' n) P N)
    (φ : ∀ n, u.Domain → (v n).Domain) (hφ : ∀ n, BijOn (φ n) u.interior (v n).interior ∧
      IsCarried (moved E u (frameSection α J u f (g n) ())) (v n) (φ n)) :
    TendstoCurrent α J α' X' v P N (.single u.image 1) := by
  have hX := isTamedStructure_complexStructure hα hJ
  have hu' := (isStableStructure_of_isContactForm hα hJ).isTamedCurve_iff.2 hu.isCurve
  have hact := hu'.action_le_of_hasEnds hα hX hPN
  obtain ⟨c₀, hc₀, hd₀⟩ := exists_isIntersectionCount hα he hu'
  choose c hc using fun n => exists_isIntersectionCount (hs.isContactForm n) he (hv n).1
  have hsupp : (Finsupp.single u.image 1 : Set (ℝ × M) →₀ ℕ).support = {u.image} :=
    Finsupp.support_single _ one_ne_zero
  have hsum (q : Set M →₀ ℕ) : q = ∑ k : ↥(Finsupp.single u.image 1 : Set (ℝ × M) →₀ ℕ).support,
      (Finsupp.single u.image 1 : Set (ℝ × M) →₀ ℕ) (k : Set (ℝ × M)) • q := by
    rw [Finset.sum_coe_sort _ fun k => (Finsupp.single u.image 1 : Set (ℝ × M) →₀ ℕ) k • q, hsupp,
      Finset.sum_singleton, Finsupp.single_eq_same, one_smul]
  refine ⟨fun n => (hv n).1, fun n => (hv n).2, c, hc, fun i => ?_, fun i => ?_, fun i j hij => ?_,
    fun i => ?_, fun ψ b j hψ hj hj' => ?_⟩
  · obtain rfl := Subsingleton.elim i 0
    exact ⟨fun _ => u, fun _ => P, fun _ => N, fun k => ⟨hu', (Finset.mem_singleton.1
      (hsupp ▸ k.2)).symm, hPN⟩, hsum P, hsum N⟩
  · obtain rfl := Subsingleton.elim i 0
    exact hact.1.lt_of_ne fun h => h0 (hact.2 h)
  · exact (hij.ne (Subsingleton.elim i j)).elim
  · refine (hu'.tendstoCurve_single hα he hX hc₀ hd₀).of_isCarried hα hn hJ hE hu he hs hr hg
      (fun n => (hv n).1) hφ (fun n => (hc n).1) hc₀ ?_
    convert hu'.isClosed_image hα using 1
    ext p
    simp [currentWeight_ne_zero_iff]
  have key (σ : ℤˣ) (hb : Tendsto (fun n => (σ : ℤ) * b n) atTop atTop) :
      TendstoCurve α (complexStructure α J) univ (fun n => (v (ψ n)).image) (fun n => c (ψ n)) b
        (cylinderWeight (if σ = 1 then P else N)) := by
    have h1 := tendstoCurve_cylinderWeight hα he hX hu' hPN hc₀ hd₀ σ hb
    have h2 (n : ℕ) : ((σ : ℤ) : ℝ) * ((σ : ℤ) * b n) = b n := by
      rw [← mul_assoc, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one,
        Int.cast_one, one_mul]
    simp only [h2] at h1
    refine h1.of_isCarried hα hn hJ hE hu he (hs.comp hψ) (hr.comp hψ.tendsto_atTop)
      (fun n => hg (ψ n)) (fun n => (hv (ψ n)).1) (fun n => hφ (ψ n)) (fun n => (hc (ψ n)).1) hc₀
      (isClosed_setOf_cylinderWeight_ne_zero hα ?_)
    split_ifs
    exacts [hPN.isOrbitSet.1, hPN.isOrbitSet.2]
  fin_cases j
  · exact key (-1) (by simpa using hj' 0 le_rfl)
  · exact key 1 (by simpa using hj 0 Fin.zero_lt_one)

end EmbeddedContact
