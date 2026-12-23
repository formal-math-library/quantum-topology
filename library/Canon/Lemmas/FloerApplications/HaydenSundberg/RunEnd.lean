/-
Links near a polygon that keep the edges crossing a rectangle straight.
-/
import Canon.Lemmas.FloerApplications.HaydenSundberg.SupportedRun
import Canon.Lemmas.Knot.Polygon.SmoothParts

/-!
# The ends of runs at a rectangle

If one edge of each component of a polygonal link crosses a given rectangle and the other edges
of the component miss it, some link of the class of the polygons is straight where it crosses, so
a thin box round the rectangle meets each component in a single monotone arc.  The link may be
kept in given open sets round the components.

## Main results

* `FarFloer.HaydenSundberg.exists_boxes`.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.HaydenSundberg

open Knot Knot.PolygonChain PolyLink

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The translates by the period of an open interval. -/
def periodicIoo (a b : ℝ) : Set ℝ :=
  ⋃ k : ℤ, Ioo (a + k * (2 * Real.pi)) (b + k * (2 * Real.pi))

theorem add_two_pi_mem_periodicIoo {a b x : ℝ} :
    x + 2 * Real.pi ∈ periodicIoo a b ↔ x ∈ periodicIoo a b := by
  simp only [periodicIoo, mem_iUnion, mem_Ioo]
  constructor <;> rintro ⟨k, h₁, h₂⟩
  · exact ⟨k - 1, by push_cast; constructor <;> linarith⟩
  · exact ⟨k + 1, by push_cast; constructor <;> linarith⟩

/-- The closure of the translates of an interval lies in the translates of its closure. -/
theorem exists_mem_Icc_of_mem_closure {a b x : ℝ} (hx : x ∈ closure (periodicIoo a b)) :
    ∃ k : ℤ, x - k * (2 * Real.pi) ∈ Icc a b := by
  have hcl : IsClosed ((fun t : ℝ => (t : AddCircle (2 * Real.pi))) ⁻¹'
      ((fun t : ℝ => (t : AddCircle (2 * Real.pi))) '' Icc a b)) :=
    ((isCompact_Icc.image (AddCircle.continuous_mk' _)).isClosed).preimage
      (AddCircle.continuous_mk' _)
  have hsub : periodicIoo a b ⊆ (fun t : ℝ => (t : AddCircle (2 * Real.pi))) ⁻¹'
      ((fun t : ℝ => (t : AddCircle (2 * Real.pi))) '' Icc a b) := fun t ht => by
    obtain ⟨k, hk⟩ := mem_iUnion.1 ht
    refine ⟨t - k * (2 * Real.pi), ⟨by linarith [hk.1], by linarith [hk.2]⟩, ?_⟩
    exact QuotientAddGroup.eq_iff_sub_mem.2 (AddSubgroup.mem_zmultiples_iff.2 ⟨-k, by simp⟩)
  obtain ⟨t, ht, he⟩ := closure_minimal hsub hcl hx
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq_iff_sub_mem.1 he)
  rw [zsmul_eq_mul] at hk
  exact ⟨-k, by
    rwa [show x - ((-k : ℤ) : ℝ) * (2 * Real.pi) = t by push_cast; linarith]⟩

variable {n : ℕ} {P : PolyLink n} {U : Set E3} {L : Link 𝓘(ℝ, E3) E3 n}
  {A B : Fin n → E3} {x₀ x₁ : Fin n → ℝ} {y z₀ z₁ : ℝ}

/-- **The end of a run at a rectangle.**  Some link of the class lies in the given open sets round
the components, and a thin box round each rectangle meets its component in one monotone arc. -/
theorem exists_boxes (hP : P.Embedded) (hL : IsRoundedWithin U P L)
    (V : Fin n → Set E3) (hV : ∀ i, IsOpen (V i))
    (hPV : ∀ i, ∀ e ∈ edgeList (P i), segment ℝ e.1 e.2 ⊆ V i)
    (hAB : ∀ i, (A i, B i) ∈ edgeList (P i))
    (hy : ∀ i, y ∈ Ioo (A i 1) (B i 1) ∨ y ∈ Ioo (B i 1) (A i 1))
    (hcross : ∀ i, ∀ p ∈ segment ℝ (A i) (B i), p 1 = y →
      p 0 ∈ Ioo (x₀ i) (x₁ i) ∧ p 2 ∈ Ioo z₀ z₁)
    (hother : ∀ i, ∀ e ∈ edgeList (P i), e ≠ (A i, B i) → ∀ p ∈ segment ℝ e.1 e.2,
      p 1 = y → ¬(p 0 ∈ Icc (x₀ i) (x₁ i) ∧ p 2 ∈ Icc z₀ z₁)) :
    ∃ L' : Link 𝓘(ℝ, E3) E3 n, IsotopicWithin U L' L ∧ (∀ i t, L' i t ∈ V i) ∧
      ∀ i, ∃ a b y₀ y₁, a < b ∧ y ∈ Icc y₀ y₁ ∧
        ((StrictMonoOn (fun t => L' i t 1) (Icc a b) ∧ L' i a 1 = y₀ ∧ L' i b 1 = y₁) ∨
          (StrictAntiOn (fun t => L' i t 1) (Icc a b) ∧ L' i a 1 = y₁ ∧ L' i b 1 = y₀)) ∧
        (∀ t ∈ Icc a b, L' i t 0 ∈ Ioo (x₀ i) (x₁ i) ∧ L' i t 2 ∈ Ioo z₀ z₁) ∧
        ∀ t, L' i t 0 ∈ Icc (x₀ i) (x₁ i) → L' i t 1 ∈ Icc y₀ y₁ → L' i t 2 ∈ Icc z₀ z₁ →
          ∃ s ∈ Icc a b, L' i t = L' i s := by
  obtain ⟨Bs, γ, q, hR, ρ, hρ, ε, hε, H⟩ := hL
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨L', hL'⟩ := Link.exists_isNear (p := q) (fun i => i.elim0) (fun i => i.elim0)
      one_pos (fun i => i.elim0) (fun i => i.elim0) hρ hε
    exact ⟨L', H L' hL', fun i => i.elim0, fun i => i.elim0⟩
  have hγ : 0 < γ := hR.pos ⟨0, hn⟩
  have hπ := Real.pi_pos
  have hinj := hR.injective hP
  have hqc : ∀ i, Continuous (q i) := fun i => hR.continuous i
  choose a b hgap hqa hqb using fun i => hR.edge_mem i _ (hAB i)
  have hab : ∀ i, a i < b i := fun i => (hgap i).2.2.1
  have hne : ∀ i, A i 1 ≠ B i 1 := fun i => by
    rcases hy i with h | h
    · exact (h.1.trans h.2).ne
    · exact (h.1.trans h.2).ne'
  let θ : Fin n → ℝ := fun i => (y - A i 1) / (B i 1 - A i 1)
  have hθ : ∀ i, θ i ∈ Ioo (0 : ℝ) 1 := fun i => by
    rcases hy i with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · have hd : 0 < B i 1 - A i 1 := by linarith
      exact ⟨div_pos (by linarith) hd, (div_lt_one hd).2 (by linarith)⟩
    · have hd : B i 1 - A i 1 < 0 := by linarith
      exact ⟨div_pos_of_neg_of_neg (by linarith) hd, (div_lt_one_of_neg hd).2 (by linarith)⟩
  let τ : Fin n → ℝ := fun i => a i + θ i * (b i - a i)
  have hτ : ∀ i, τ i ∈ Ioo (a i) (b i) := fun i => by
    obtain ⟨h₁, h₂⟩ := hθ i
    have := sub_pos.2 (hab i)
    constructor <;> simp only [τ] <;> nlinarith
  have hon : ∀ i s, s ∈ Icc (a i) (b i) →
      q i s = A i + ((s - a i) / (b i - a i)) • (B i - A i) := fun i s hs => by
    rw [hR.apply_of_gap (hgap i) hs.1 hs.2, hqa, hqb]
  have hτy : ∀ i, q i (τ i) 1 = y := fun i => by
    rw [hon i _ (Ioo_subset_Icc_self (hτ i)),
      show (τ i - a i) / (b i - a i) = θ i by simp [τ, (sub_pos.2 (hab i)).ne']]
    have := sub_ne_zero.2 (hne i).symm
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, θ]
    field_simp
    ring
  -- the intervals where the link stays straight
  let a' : Fin n → ℝ := fun i => (a i + τ i) / 2
  let b' : Fin n → ℝ := fun i => (τ i + b i) / 2
  have hlen : ∀ i, b i ≤ a i + 2 * Real.pi := fun i => (hgap i).le_two_pi (hR.breaks i)
  have hord : ∀ i, a i < a' i ∧ a' i < τ i ∧ τ i < b' i ∧ b' i < b i := fun i => by
    obtain ⟨h₁, h₂⟩ := hτ i
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [a', b'] <;> linarith
  -- off the interval the path stays away from the rectangle
  let W : Fin n → Set E3 := fun i => {p | p 1 = y ∧ p 0 ∈ Icc (x₀ i) (x₁ i) ∧ p 2 ∈ Icc z₀ z₁}
  have hW : ∀ i, IsClosed (W i) := fun i =>
    (isClosed_eq (PiLp.continuous_apply 2 _ 1) continuous_const).inter
      ((isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 0)).inter
        (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 2)))
  have hdisj : ∀ i, Disjoint (q i '' Icc (b' i) (a' i + 2 * Real.pi)) (W i) := fun i => by
    rw [Set.disjoint_left]
    rintro _ ⟨t, ht, rfl⟩ ⟨h₁, h₀₂⟩
    obtain ⟨c, d, hg, hct, htd⟩ := (hR.breaks i).exists_gap t
    have hdc := sub_pos.2 hg.2.2.1
    have hseg : q i t ∈ segment ℝ (q i c) (q i d) := by
      rw [hR.apply_of_gap hg hct htd.le, segment_eq_image']
      exact ⟨_, ⟨div_nonneg (by linarith) hdc.le, (div_le_one hdc).2 (by linarith)⟩, rfl⟩
    by_cases he : (q i c, q i d) = (A i, B i)
    · obtain ⟨hc, hd⟩ := Prod.mk.inj he
      rw [hc, hd, segment_eq_image'] at hseg
      obtain ⟨s, -, hs⟩ := hseg
      have hsθ : s = θ i := by
        have h := congrArg (fun p : E3 => p 1) hs
        simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, h₁] at h
        rw [eq_div_iff (sub_ne_zero.2 (hne i).symm)]
        linarith
      have heq : q i (τ i) = q i t := by
        rw [← hs, hsθ, hon i _ (Ioo_subset_Icc_self (hτ i))]
        simp [τ, (sub_pos.2 (hab i)).ne']
      obtain ⟨-, k, hk⟩ := hinj i i _ _ heq
      obtain ⟨o₁, o₂, o₃, o₄⟩ := hord i
      rcases le_or_gt k (-2) with hk' | hk'
      · have : (k : ℝ) ≤ -2 := by exact_mod_cast hk'
        nlinarith [ht.1, ht.2, hlen i]
      rcases le_or_gt 0 k with hk'' | hk''
      · have : (0 : ℝ) ≤ k := by exact_mod_cast hk''
        nlinarith [ht.1, ht.2, hlen i]
      · obtain rfl : k = -1 := by omega
        push_cast at hk
        linarith [ht.1, ht.2]
    · exact hother i _ (hR.mem_edge i c d hg) he _ hseg h₁ h₀₂
  choose η hη hfar using fun i =>
    (hdisj i).exists_cthickenings (isCompact_Icc.image (hqc i)) (hW i)
  -- the room round the components
  have hroomV : ∀ i, ∃ δ, 0 < δ ∧ ∀ t p, ‖p - q i t‖ ≤ δ → p ∈ V i := fun i => by
    obtain ⟨δ, hδ, hsub⟩ := (isCompact_Icc.image (hqc i)).exists_cthickening_subset_open (hV i)
      (s := q i '' Icc 0 (2 * Real.pi)) (image_subset_iff.2 fun t _ => by
        obtain ⟨c, d, hg, hct, htd⟩ := (hR.breaks i).exists_gap t
        have hdc := sub_pos.2 hg.2.2.1
        refine hPV i _ (hR.mem_edge i c d hg) ?_
        rw [hR.apply_of_gap hg hct htd.le, segment_eq_image']
        exact ⟨_, ⟨div_nonneg (by linarith) hdc.le, (div_le_one hdc).2 (by linarith)⟩, rfl⟩)
    refine ⟨δ, hδ, fun t p hp => hsub (Metric.mem_cthickening_of_dist_le p (q i t) δ _
      ⟨toIcoMod Real.two_pi_pos 0 t, ?_, periodic_toIcoMod (hR.periodic i) t⟩
      (by rwa [dist_eq_norm]))⟩
    have := toIcoMod_mem_Ico Real.two_pi_pos 0 t
    rw [zero_add] at this
    exact ⟨this.1, this.2.le⟩
  choose δV hδV hV' using hroomV
  -- a short arc round each crossing
  have harc : ∀ i, ∃ w, 0 < w ∧ a' i < τ i - w ∧ τ i + w < b' i ∧
      |B i 1 - A i 1| * w < η i / 2 * (b i - a i) ∧
      ∀ s ∈ Icc (τ i - w) (τ i + w), q i s 0 ∈ Ioo (x₀ i) (x₁ i) ∧ q i s 2 ∈ Ioo z₀ z₁ := by
    intro i
    obtain ⟨-, o₂, o₃, -⟩ := hord i
    have hc := hcross i _ (by
      rw [hon i _ (Ioo_subset_Icc_self (hτ i)), segment_eq_image']
      exact ⟨_, ⟨div_nonneg (by linarith [(hτ i).1]) (sub_pos.2 (hab i)).le,
        (div_le_one (sub_pos.2 (hab i))).2 (by linarith [(hτ i).2])⟩, rfl⟩) (hτy i)
    have hopen : {s | q i s 0 ∈ Ioo (x₀ i) (x₁ i) ∧ q i s 2 ∈ Ioo z₀ z₁} ∈ nhds (τ i) :=
      ((isOpen_Ioo.preimage ((PiLp.continuous_apply 2 _ 0).comp (hqc i))).inter
        (isOpen_Ioo.preimage ((PiLp.continuous_apply 2 _ 2).comp (hqc i)))).mem_nhds hc
    obtain ⟨w₀, hw₀, hball⟩ := Metric.mem_nhds_iff.1 hopen
    have hD : 0 < |B i 1 - A i 1| := abs_pos.2 (sub_ne_zero.2 (hne i).symm)
    obtain ⟨w, hwdef⟩ : ∃ w, w = min (min (w₀ / 2) ((τ i - a' i) / 2))
        (min ((b' i - τ i) / 2) (η i / 4 * (b i - a i) / |B i 1 - A i 1|)) := ⟨_, rfl⟩
    have hr : 0 < η i / 4 * (b i - a i) :=
      mul_pos (by linarith [hη i]) (sub_pos.2 (hab i))
    have hw : 0 < w := hwdef ▸
      lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (div_pos hr hD))
    refine ⟨w, hw, ?_, ?_, ?_, fun s hs => hball ?_⟩
    · linarith [hwdef ▸ (min_le_left _ _).trans (min_le_right (w₀ / 2) ((τ i - a' i) / 2))]
    · linarith [hwdef ▸ (min_le_right (min (w₀ / 2) ((τ i - a' i) / 2)) _).trans (min_le_left _ _)]
    · have : w ≤ η i / 4 * (b i - a i) / |B i 1 - A i 1| :=
        hwdef ▸ (min_le_right _ _).trans (min_le_right _ _)
      rw [le_div_iff₀ hD] at this
      linarith
    · have : w ≤ w₀ / 2 := hwdef ▸ (min_le_left _ _).trans (min_le_left _ _)
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hs.1, hs.2]
  choose w hw hwa hwb hwη hwin using harc
  obtain ⟨η₀, hη₀, hη₀le⟩ := exists_pos_forall_le_of_finite
    (fun i => min (min (η i / 2) (δV i)) (min (a' i - a i) (b i - b' i)))
    fun i => lt_min (lt_min (half_pos (hη i)) (hδV i))
      (lt_min (sub_pos.2 (hord i).1) (sub_pos.2 (hord i).2.2.2))
  have hη₀' : ∀ i, η₀ ≤ η i / 2 ∧ η₀ ≤ δV i ∧ η₀ ≤ a' i - a i ∧ η₀ ≤ b i - b' i := fun i =>
    ⟨(hη₀le i).trans ((min_le_left _ _).trans (min_le_left _ _)),
      (hη₀le i).trans ((min_le_left _ _).trans (min_le_right _ _)),
      (hη₀le i).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (hη₀le i).trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  -- straight on the translates of the middle intervals
  have hline : ∀ i x, ∀ k : ℤ, x - k * (2 * Real.pi) ∈ Icc (a i) (b i) →
      q i x = A i + ((x - k * (2 * Real.pi) - a i) / (b i - a i)) • (B i - A i) :=
    fun i x k hk => by rw [← hon i _ hk, (hR.periodic i).sub_int_mul_eq k]
  have haff : ∀ i, ∀ x ∈ frontier (periodicIoo (a' i) (b' i)),
      ∃ d, ∀ t, |t - x| < η₀ → q i t = q i x + (t - x) • d := fun i x hx => by
    obtain ⟨k, hk⟩ := exists_mem_Icc_of_mem_closure (frontier_subset_closure hx)
    refine ⟨(b i - a i)⁻¹ • (B i - A i), fun t ht => ?_⟩
    obtain ⟨o₁, o₂, o₃, o₄⟩ := hord i
    obtain ⟨-, -, e₁, e₂⟩ := hη₀' i
    rw [abs_lt] at ht
    rw [hline i t k ⟨by linarith [hk.1], by linarith [hk.2]⟩,
      hline i x k ⟨by linarith [hk.1], by linarith [hk.2]⟩, smul_smul, add_assoc, ← add_smul]
    congr 2
    ring
  have hsm : ∀ i, ContDiffOn ℝ ∞ (q i) (periodicIoo (a' i) (b' i)) := fun i x hx => by
    obtain ⟨k, hk⟩ := mem_iUnion.1 hx
    have hev : q i =ᶠ[nhds x] fun t =>
        A i + ((t - k * (2 * Real.pi) - a i) / (b i - a i)) • (B i - A i) := by
      filter_upwards [Ioo_mem_nhds hk.1 hk.2] with t ht
      obtain ⟨o₁, -, -, o₄⟩ := hord i
      exact hline i t k ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine ContDiffAt.contDiffWithinAt (ContDiffAt.congr_of_eventuallyEq ?_ hev)
    fun_prop
  obtain ⟨r, hr, hex⟩ := Link.exists_isNear_eqOn hqc hR.periodic (half_pos hγ) hinj
    (fun i => (hR.pl i).locDir hγ hR.lt_pi fun s t hst => (hinj i i s t hst).2)
    (A := fun i => periodicIoo (a' i) (b' i)) (fun i => isOpen_iUnion fun k => isOpen_Ioo)
    (fun i x => add_two_pi_mem_periodicIoo) hsm hη₀ haff hρ (lt_min hε hη₀)
  obtain ⟨L', hnear, heq, -⟩ := hex ⟨r / 2, r, half_pos hr, half_lt_self hr⟩ le_rfl
  refine ⟨L', H L' (hnear.mono le_rfl (min_le_left _ _)), fun i t => hV' i t _ ((hnear.1 i t).trans
    ((min_le_right _ _).trans (hη₀' i).2.1)), fun i => ?_⟩
  obtain ⟨o₁, o₂, o₃, o₄⟩ := hord i
  have hD := sub_pos.2 (hab i)
  have hL' : ∀ s ∈ Ioo (a' i) (b' i), L' i s = q i s ∧
      L' i s 1 = y + (s - τ i) / (b i - a i) * (B i 1 - A i 1) := fun s hs => by
    have e := heq i s (mem_iUnion.2 ⟨0, by simpa using hs⟩)
    refine ⟨e, ?_⟩
    rw [e, ← hτy i, hon i s ⟨by linarith [hs.1], by linarith [hs.2]⟩,
      hon i _ (Ioo_subset_Icc_self (hτ i))]
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    field_simp
    ring
  have hmemI : ∀ s ∈ Icc (τ i - w i) (τ i + w i), s ∈ Ioo (a' i) (b' i) := fun s hs =>
    ⟨by linarith [hs.1, hwa i], by linarith [hs.2, hwb i]⟩
  set κ := |B i 1 - A i 1| * w i / (b i - a i) with hκ
  refine ⟨τ i - w i, τ i + w i, y - κ, y + κ, by linarith [hw i], ?_, ?_, fun t ht => ?_,
    fun t h₀ h₁ h₂ => ?_⟩
  · have : 0 ≤ κ := div_nonneg (mul_nonneg (abs_nonneg _) (hw i).le) hD.le
    constructor <;> linarith
  · have e₁ := (hL' _ (hmemI _ (left_mem_Icc.2 (by linarith [hw i])))).2
    have e₂ := (hL' _ (hmemI _ (right_mem_Icc.2 (by linarith [hw i])))).2
    rcases hy i with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · have hpos : 0 < B i 1 - A i 1 := by linarith
      refine Or.inl ⟨fun s hs t ht hst => ?_, ?_, ?_⟩
      · simp only [(hL' s (hmemI s hs)).2, (hL' t (hmemI t ht)).2]
        gcongr
      · rw [e₁, hκ, abs_of_pos hpos]; ring
      · rw [e₂, hκ, abs_of_pos hpos]; ring
    · have hneg : B i 1 - A i 1 < 0 := by linarith
      refine Or.inr ⟨fun s hs t ht hst => ?_, ?_, ?_⟩
      · simp only [(hL' s (hmemI s hs)).2, (hL' t (hmemI t ht)).2]
        have : (s - τ i) / (b i - a i) < (t - τ i) / (b i - a i) := by gcongr
        nlinarith
      · rw [e₁, hκ, abs_of_neg hneg]; ring
      · rw [e₂, hκ, abs_of_neg hneg]; ring
  · rw [(hL' t (hmemI t ht)).1]
    exact hwin i t ht
  · let t' := toIcoMod Real.two_pi_pos (a' i) t
    have ht' := toIcoMod_mem_Ico Real.two_pi_pos (a' i) t
    have hLt : L' i t' = L' i t := by
      simpa only [t', toIcoMod, zsmul_eq_mul] using (L'.periodic i).sub_int_mul_eq _
    by_cases hlt : t' < b' i ∧ a' i < t'
    · refine ⟨t', ?_, hLt.symm⟩
      rw [← hLt, (hL' t' ⟨hlt.2, hlt.1⟩).2] at h₁
      have hk : |(t' - τ i) / (b i - a i) * (B i 1 - A i 1)| ≤ κ := by
        rw [abs_le]
        constructor <;> linarith [h₁.1, h₁.2]
      rw [abs_mul, abs_div, abs_of_pos hD, hκ, div_mul_eq_mul_div,
        div_le_div_iff_of_pos_right hD, mul_comm _ (w i),
        mul_le_mul_iff_left₀ (abs_pos.2 (sub_ne_zero.2 (hne i).symm)), abs_le] at hk
      exact ⟨by linarith, by linarith⟩
    · exfalso
      obtain ⟨s, hs, hqs⟩ : ∃ s ∈ Icc (b' i) (a' i + 2 * Real.pi), q i s = q i t' := by
        rcases not_and_or.1 hlt with h | h
        · exact ⟨t', ⟨not_lt.1 h, ht'.2.le⟩, rfl⟩
        · refine ⟨t' + 2 * Real.pi, ⟨?_, ?_⟩, hR.periodic i t'⟩ <;>
            linarith [not_lt.1 h, ht'.1, hlen i]
      let p : E3 := !₂[L' i t' 0, y, L' i t' 2]
      have hp : p ∈ W i := ⟨by simp [p], by simpa [p, hLt] using h₀, by simpa [p, hLt] using h₂⟩
      have hd : dist (L' i t') p ≤ κ := by
        rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]
        simp only [p, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, sub_self]
        rw [zero_pow two_ne_zero, zero_add, add_zero, Real.sqrt_sq_eq_abs, abs_le, hLt]
        constructor <;> linarith [h₁.1, h₁.2]
      refine Set.disjoint_left.1 (hfar i) (Metric.mem_cthickening_of_dist_le p (q i s) (η i) _
        ⟨s, hs, rfl⟩ ?_) (Metric.self_subset_cthickening _ hp)
      have h1 : ‖L' i t' - q i s‖ ≤ η i / 2 := by
        rw [hqs]
        exact (hnear.1 i t').trans ((min_le_right _ _).trans (hη₀' i).1)
      have h2 : κ ≤ η i / 2 := by
        rw [hκ, div_le_iff₀ hD]
        exact (hwη i).le
      rw [dist_comm] at hd
      rw [← dist_eq_norm] at h1
      linarith [dist_triangle p (L' i t') (q i s)]

end FarFloer.HaydenSundberg

end
