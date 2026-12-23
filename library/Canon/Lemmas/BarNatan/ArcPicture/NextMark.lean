/-
The piece of a circle between a marked point and the next one.
-/
import Canon.Lemmas.BarNatan.ArcPicture.CirclePoints
import Canon.Lemmas.BarNatan.ArcPicture.CutLog
import Canon.Lemmas.BarNatan.PlanarCheckerboard

/-!
# The next marked point

The piece of a circle that begins at a marked point ends at the next one, possibly after passing the
base point, and it lies in one region.

## Main results

* `BarNatan.ArcPicture.eventually_mem_rotPerm`: the region after a marked point is the region before
  the next one.
* `BarNatan.ArcPicture.base_mem`: the region at the base point.
-/

open Set Filter Topology
open scoped Real

noncomputable section

namespace BarNatan.ArcPicture

variable {ι : Type} {ks : ι → ℕ} {k : ℕ} (P : ArcPicture ι ks k) {b : Option ι} {R : Set ℂ}

/-- The angle `θ` lies between the marked point `p` and the next one. -/
private def InGap (b : Option ι) (p : Fin (b.elim k ks)) (θ : ℝ) : Prop :=
  (P.angle (endOn b p) < θ ∧ θ ≤ 2 * π ∧ ∀ q, p < q → θ < P.angle (endOn b q)) ∨
    (0 ≤ θ ∧ (∀ q, θ < P.angle (endOn b q)) ∧ (p : ℕ) + 1 = b.elim k ks)

variable {P}

private theorem InGap.mem {p : Fin (b.elim k ks)} {θ θ' : ℝ} (h : P.InGap b p θ)
    (h' : P.InGap b p θ') (hR : R ∈ P.regions) (hθ : P.point b θ ∈ R) : P.point b θ' ∈ R := by
  have h2π : P.point b (2 * π) = P.point b 0 :=
    P.point_eq_point_iff.2 ⟨1, by push_cast; ring⟩
  have hle : ∀ q, q ≤ p → P.angle (endOn b q) ≤ P.angle (endOn b p) := fun q hq =>
    (P.strictMono_angle_endOn b).le_iff_le.2 hq
  -- both after the marked point `p`
  have key₁ : ∀ {s s' : ℝ}, (P.angle (endOn b p) < s ∧ s ≤ 2 * π ∧
      ∀ q, p < q → s < P.angle (endOn b q)) → (P.angle (endOn b p) < s' ∧ s' ≤ 2 * π ∧
      ∀ q, p < q → s' < P.angle (endOn b q)) → P.point b s ∈ R → P.point b s' ∈ R := by
    intro s s' hs hs' hsR
    refine point_mem_of_Icc hR (θ₁ := min s s') (θ₂ := max s s') ?_ (max_le hs.2.1 hs'.2.1)
      (fun q hq => ?_) ⟨min_le_left _ _, le_max_left _ _⟩ hsR ⟨min_le_right _ _, le_max_right _ _⟩
    · exact le_min ((P.angle_mem _).1.le.trans hs.1.le) ((P.angle_mem _).1.le.trans hs'.1.le)
    · rcases le_or_gt q p with hqp | hqp
      · exact ((hle q hqp).trans_lt (lt_min hs.1 hs'.1)).not_ge hq.1
      · exact (max_lt (hs.2.2 q hqp) (hs'.2.2 q hqp)).not_ge hq.2
  have key₂ : ∀ {s s' : ℝ}, 0 ≤ s → (∀ q, s < P.angle (endOn b q)) → 0 ≤ s' →
      (∀ q, s' < P.angle (endOn b q)) → P.point b s ∈ R → P.point b s' ∈ R := by
    intro s s' hs0 hs hs0' hs' hsR
    refine point_mem_of_Icc hR (θ₁ := min s s') (θ₂ := max s s') (le_min hs0 hs0')
      (max_le ((hs p).trans (P.angle_mem _).2).le ((hs' p).trans (P.angle_mem _).2).le)
      (fun q hq => (max_lt (hs q) (hs' q)).not_ge hq.2) ⟨min_le_left _ _, le_max_left _ _⟩ hsR
      ⟨min_le_right _ _, le_max_right _ _⟩
  have hlast : (p : ℕ) + 1 = b.elim k ks → P.angle (endOn b p) < 2 * π ∧ 2 * π ≤ 2 * π ∧
      ∀ q, p < q → 2 * π < P.angle (endOn b q) := fun hp =>
    ⟨(P.angle_mem _).2, le_rfl, fun q hq => absurd hq (by have := q.2; omega)⟩
  have h0 : ∀ q, 0 < P.angle (endOn b q) := fun q => (P.angle_mem _).1
  rcases h with h | ⟨h1, h2, h3⟩ <;> rcases h' with h' | ⟨h1', h2', h3'⟩
  · exact key₁ h h' hθ
  · exact key₂ le_rfl h0 h1' h2' (h2π ▸ key₁ h (hlast h3') hθ)
  · exact key₁ (hlast h3) h' (h2π ▸ key₂ h1 h2 le_rfl h0 hθ)
  · exact key₂ h1 h2 h1' h2' hθ

private theorem val_finRotate_of_eq : ∀ {n : ℕ} {p : Fin n}, (p : ℕ) + 1 = n →
    (finRotate n p : ℕ) = 0
  | 0, p, _ => p.elim0
  | n + 1, p, hp => by
    rw [show p = Fin.last n from Fin.ext (Nat.succ.inj hp), finRotate_last]
    rfl

private theorem eventually_inGap (p : Fin (b.elim k ks)) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), P.InGap b p (P.angle (endOn b p) + t) := by
  have hc : ContinuousAt (fun t : ℝ => P.angle (endOn b p) + t) 0 := by fun_prop
  have hlt : ∀ {c : ℝ}, P.angle (endOn b p) < c →
      ∀ᶠ t in 𝓝[>] (0 : ℝ), P.angle (endOn b p) + t < c := fun hc' =>
    (hc.eventually (Iio_mem_nhds (by simpa using hc'))).filter_mono nhdsWithin_le_nhds
  have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ q, p < q → P.angle (endOn b p) + t < P.angle (endOn b q) := by
    refine eventually_all.2 fun q => ?_
    by_cases hq : p < q
    · filter_upwards [hlt (P.strictMono_angle_endOn b hq)] with t ht _ using ht
    · exact Eventually.of_forall fun t h => absurd h hq
  filter_upwards [h1, hlt (P.angle_mem _).2, self_mem_nhdsWithin] with t h2 h3 h4
  exact Or.inl ⟨lt_add_of_pos_right _ h4, h3.le, h2⟩

private theorem eventually_inGap_next (p : Fin (b.elim k ks)) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), P.InGap b p (P.angle (endOn b (finRotate _ p)) - t) := by
  set p' := finRotate _ p with hp'
  have hc : ContinuousAt (fun t : ℝ => P.angle (endOn b p') - t) 0 := by fun_prop
  have hlt : ∀ {c : ℝ}, c < P.angle (endOn b p') →
      ∀ᶠ t in 𝓝[>] (0 : ℝ), c < P.angle (endOn b p') - t := fun hc' =>
    (hc.eventually (Ioi_mem_nhds (by simpa using hc'))).filter_mono nhdsWithin_le_nhds
  have hle : ∀ q, p' ≤ q → P.angle (endOn b p') ≤ P.angle (endOn b q) := fun q hq =>
    (P.strictMono_angle_endOn b).le_iff_le.2 hq
  rcases Nat.lt_or_ge ((p : ℕ) + 1) (b.elim k ks) with h | h
  · have hv : (p' : ℕ) = p + 1 := val_finRotate_of_lt p h
    filter_upwards [hlt (P.strictMono_angle_endOn b (show p < p' by rw [Fin.lt_def]; omega)),
      self_mem_nhdsWithin] with t h1 h2
    exact Or.inl ⟨h1, ((sub_lt_self _ h2).trans (P.angle_mem _).2).le, fun q hq =>
      (sub_lt_self _ h2).trans_le (hle q (by rw [Fin.le_def]; rw [Fin.lt_def] at hq; omega))⟩
  · have hp : (p : ℕ) + 1 = b.elim k ks := by have := p.2; omega
    have hv : (p' : ℕ) = 0 := val_finRotate_of_eq hp
    filter_upwards [hlt (P.angle_mem _).1, self_mem_nhdsWithin] with t h1 h2
    exact Or.inr ⟨h1.le, fun q => (sub_lt_self _ h2).trans_le (hle q (by rw [Fin.le_def]; omega)),
      hp⟩

/-- The piece of a circle between a marked point and the next one lies in one region. -/
private theorem eventually_mem_iff (hR : R ∈ P.regions) (p : Fin (b.elim k ks)) :
    (∀ᶠ t in 𝓝[>] (0 : ℝ), P.point b (P.angle (endOn b p) + t) ∈ R) ↔
      ∀ᶠ t in 𝓝[>] (0 : ℝ), P.point b (P.angle (endOn b (finRotate _ p)) - t) ∈ R := by
  constructor <;> intro h
  · obtain ⟨t, ht, ht'⟩ := (h.and (eventually_inGap p)).exists
    filter_upwards [eventually_inGap_next p] with s hs using ht'.mem hs hR ht
  · obtain ⟨t, ht, ht'⟩ := (h.and (eventually_inGap_next p)).exists
    filter_upwards [eventually_inGap p] with s hs using ht'.mem hs hR ht

/-- **The next marked point.**  The region after a marked point, in the sense in which the circles
are run through, is the region before the next one. -/
theorem eventually_mem_rotPerm (P : ArcPicture ι ks k) {R : Set ℂ} (hR : R ∈ P.regions)
    (x : ArcEnd ι ks k)
    (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), P.point (ArcDiagram.circle x)
      (P.angle x + HoledDisc.sense (ArcDiagram.circle x) * t) ∈ R) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), P.point (ArcDiagram.circle x)
      (P.angle (ArcDiagram.rotPerm ι ks k x) - HoledDisc.sense (ArcDiagram.circle x) * t) ∈ R := by
  rcases x with q | ⟨i, p⟩
  · obtain ⟨q, rfl⟩ := (finRotate k).surjective q
    have hr : ArcDiagram.rotPerm ι ks k (Sum.inl (finRotate k q)) = Sum.inl q :=
      congrArg Sum.inl ((finRotate k).symm_apply_apply q)
    rw [hr]
    refine ((eventually_mem_iff (b := none) hR q).2 (h.mono fun t ht => ?_)).mono fun t ht => ?_
    · rwa [show HoledDisc.sense (ArcDiagram.circle (Sum.inl (finRotate k q) : ArcEnd ι ks k)) = -1
        from rfl, neg_one_mul] at ht
    · rwa [show HoledDisc.sense (ArcDiagram.circle (Sum.inl (finRotate k q) : ArcEnd ι ks k)) = -1
        from rfl, neg_one_mul, sub_neg_eq_add]
  · refine ((eventually_mem_iff (b := some i) hR p).1 (h.mono fun t ht => ?_)).mono fun t ht => ?_
    · rwa [show HoledDisc.sense (ArcDiagram.circle (Sum.inr ⟨i, p⟩ : ArcEnd ι ks k)) = 1 from rfl,
        one_mul] at ht
    · rwa [show HoledDisc.sense (ArcDiagram.circle (Sum.inr ⟨i, p⟩ : ArcEnd ι ks k)) = 1 from rfl,
        one_mul]

/-- **The region at the base point** is the one after the last marked point of the outer circle, and
the one before the first marked point of a hole. -/
theorem base_mem (hR : R ∈ P.regions) :
    (∀ q : Fin k, (q : ℕ) + 1 = k →
      (∀ᶠ θ in 𝓝[>] P.angle (Sum.inl q), P.point none θ ∈ R) → P.point none 0 ∈ R) ∧
    ∀ (i : ι) (p : Fin (ks i)), (p : ℕ) = 0 →
      (∀ᶠ θ in 𝓝[<] P.angle (Sum.inr ⟨i, p⟩), P.point (some i) θ ∈ R) → P.point (some i) 0 ∈ R := by
  refine ⟨fun q hq h => ?_, fun i p hp h => ?_⟩
  · obtain ⟨s, hs, hsp⟩ := (h.and (Ioo_mem_nhdsGT (P.angle_mem (Sum.inl q)).2)).exists
    have hlast : ∀ r : Fin k, ¬q < r := fun r hr => by
      rw [Fin.lt_def] at hr
      omega
    exact InGap.mem (b := none) (p := q) (Or.inl ⟨hsp.1, hsp.2.le, fun r hr => absurd hr (hlast r)⟩)
      (Or.inr ⟨le_rfl, fun r => (P.angle_mem _).1, hq⟩) hR hs
  · obtain ⟨s, hs, hsp⟩ := (h.and (Ioo_mem_nhdsLT (P.angle_mem (Sum.inr ⟨i, p⟩)).1)).exists
    have hfirst : ∀ q : Fin (ks i), p ≤ q := fun q => by
      rw [Fin.le_def]
      omega
    exact point_mem_of_Icc (b := some i) hR le_rfl (hsp.2.le.trans (P.angle_mem _).2.le)
      (fun q hq => (((P.angle_hole i).le_iff_le.2 (hfirst q)).trans hq.2).not_gt hsp.2)
      ⟨hsp.1.le, le_rfl⟩ hs ⟨le_rfl, hsp.1.le⟩

end BarNatan.ArcPicture
