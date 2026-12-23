/-
The vectors of pictures of petals.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.LollipopStates.CurveClass
import Canon.Bridge.Proofs.GilmerMasbaum.LollipopStates.PictureHomotopy
import Canon.Bridge.Proofs.GilmerMasbaum.LollipopStates.PictureLinks
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PetalBottom

/-!
# The vector of a picture of petals

The net of petals over the caps of a matching, with small circles below it, is a picture of
petals, and so any picture of that matching with as many circles has its vector in the state
space of the standard handlebody: the vector of the petals times a loop value for each circle.

## Main results

* `Canon.BHMVPlanar.isPetalPicture_petalNet`
* `Canon.BHMVPlanar.transferVector_mk_of_isPetalPicture`
-/

noncomputable section

open Set Function Bundle Real
open scoped Manifold ContDiff

namespace Canon.BHMVPlanar

open Canon.PlanarMatching (petalSize petalPlace)
open Canon.Skein (IsPlanarTangle stripEnd)
open Skein.LineKink (Space framed)
open Skein.Encircling (planarLift)
open Skein.Torus (planeManifoldOrientation)

variable {g : ℕ}

/-- A small circle below the caps, the `i`th of `c`. -/
def lowCircle (c : ℕ) (i : Fin c) (t : ℝ) : ℝ × ℝ :=
  (((i : ℝ) + 1) / (c + 1) + cos (2 * π * t) / (8 * ((c : ℝ) + 1)),
    -(17 / 10) + sin (2 * π * t) / (8 * ((c : ℝ) + 1)))

/-- The small circles below the caps. -/
def lowCircles (c : ℕ) : Set (ℝ × ℝ) := ⋃ i, range (lowCircle c i)

theorem lowCircle_spec {c : ℕ} (i : Fin c) :
    ContDiff ℝ ∞ (lowCircle c i) ∧ Periodic (lowCircle c i) 1 ∧
      (∀ t, deriv (lowCircle c i) t ≠ 0) ∧
      ∀ t, (lowCircle c i t).1 ∈ Ioo (0 : ℝ) 2 ∧
        (lowCircle c i t).2 ∈ Ioo (-(19 / 10) : ℝ) (-(3 / 2)) ∧
        |(lowCircle c i t).1 - ((i : ℝ) + 1) / (c + 1)| ≤ 1 / (8 * ((c : ℝ) + 1)) := by
  refine ⟨by unfold lowCircle; fun_prop, fun t => ?_, fun t h => ?_, fun t => ?_⟩
  · simp [lowCircle, mul_add]
  · have hd := ((((Real.hasDerivAt_cos _).comp t ((hasDerivAt_id t).const_mul (2 * π))).div_const
      (8 * ((c : ℝ) + 1))).const_add (((i : ℝ) + 1) / (c + 1))).prodMk
      ((((Real.hasDerivAt_sin _).comp t ((hasDerivAt_id t).const_mul (2 * π))).div_const
        (8 * ((c : ℝ) + 1))).const_add (-(17 / 10)))
    have e := hd.deriv.symm.trans h
    simp [Prod.ext_iff, Real.pi_ne_zero, Nat.cast_add_one_ne_zero] at e
    have := Real.sin_sq_add_cos_sq (2 * π * t)
    rw [e.1, e.2] at this
    norm_num at this
  · have hc : (1 : ℝ) ≤ c + 1 := le_add_of_nonneg_left (Nat.cast_nonneg c)
    have hr : (0 : ℝ) < 8 * ((c : ℝ) + 1) := by positivity
    have h1 : |cos (2 * π * t) / (8 * ((c : ℝ) + 1))| ≤ 1 / (8 * ((c : ℝ) + 1)) := by
      rw [abs_div, abs_of_pos hr]
      exact div_le_div_of_nonneg_right (abs_cos_le_one _) hr.le
    have h2 : |sin (2 * π * t) / (8 * ((c : ℝ) + 1))| ≤ 1 / (8 * ((c : ℝ) + 1)) := by
      rw [abs_div, abs_of_pos hr]
      exact div_le_div_of_nonneg_right (abs_sin_le_one _) hr.le
    have h8 : 1 / (8 * ((c : ℝ) + 1)) ≤ 1 / 8 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hi : 1 / ((c : ℝ) + 1) ≤ ((i : ℝ) + 1) / (c + 1) ∧ ((i : ℝ) + 1) / (c + 1) ≤ 1 := by
      have : (i : ℝ) + 1 ≤ c := by exact_mod_cast i.isLt
      exact ⟨div_le_div_of_nonneg_right (by linarith [(Nat.cast_nonneg i.1 : (0 : ℝ) ≤ i)])
        (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩
    have h18 : 1 / (8 * ((c : ℝ) + 1)) < 1 / ((c : ℝ) + 1) :=
      one_div_lt_one_div_of_lt (by linarith) (by linarith)
    obtain ⟨a1, b1⟩ := abs_le.1 h1
    obtain ⟨a2, b2⟩ := abs_le.1 h2
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> simp only [lowCircle]
    · linarith
    · linarith
    · linarith
    · linarith
    · rwa [add_sub_cancel_left]

theorem lowCircle_inj {c : ℕ} {i j : Fin c} {s t : ℝ} (h : lowCircle c i s = lowCircle c j t) :
    i = j ∧ ∃ k : ℤ, t = s + k := by
  have hc : (0 : ℝ) < (c : ℝ) + 1 := by positivity
  have h1 := ((lowCircle_spec i).2.2.2 s).2.2
  have h2 := ((lowCircle_spec j).2.2.2 t).2.2
  rw [h] at h1
  obtain rfl : i = j := by
    by_contra hne
    have h3 : 1 / ((c : ℝ) + 1) ≤ |((i : ℝ) + 1) / (c + 1) - ((j : ℝ) + 1) / (c + 1)| := by
      rw [← sub_div, abs_div, abs_of_pos hc]
      refine div_le_div_of_nonneg_right ?_ hc.le
      rcases lt_or_gt_of_ne hne with h' | h'
      · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast (show (i : ℕ) + 1 ≤ j from h')
        exact le_abs.2 (.inr (by linarith))
      · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast (show (j : ℕ) + 1 ≤ i from h')
        exact le_abs.2 (.inl (by linarith))
    have h4 := abs_sub_le (((i : ℝ) + 1) / (c + 1)) (lowCircle c j t).1 (((j : ℝ) + 1) / (c + 1))
    rw [abs_sub_comm _ (lowCircle c j t).1] at h4
    have h5 : 2 * (1 / (8 * ((c : ℝ) + 1))) < 1 / ((c : ℝ) + 1) := by
      rw [mul_one_div, div_lt_div_iff₀ (by positivity) hc]
      linarith
    linarith
  refine ⟨rfl, ?_⟩
  simp only [lowCircle, Prod.mk.injEq, add_right_inj, div_left_inj' (by positivity :
    (8 * ((c : ℝ) + 1)) ≠ 0)] at h
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
    (Real.Angle.cos_sin_inj h.1.symm h.2.symm)
  refine ⟨k, mul_left_cancel₀ (by positivity : 2 * π ≠ 0) ?_⟩
  linarith

/-- A tangle from no points whose part above a level consists of straight legs is cut higher up. -/
theorem _root_.Canon.Skein.IsPlanarTangle.cut {n : ℕ} {e : Fin 0 → ℝ} {y : Fin n → ℝ}
    {lo b₀ m b : ℝ} {T : Set (ℝ × ℝ)} {D : PlanarMatching 0 n} {c : ℕ}
    (hT : IsPlanarTangle e y lo b T D c) (hy : Injective y) (hlo : lo ≤ b₀) (hm : b₀ < m)
    (hmb : m < b) (h : ∀ q ∈ T, b₀ ≤ q.2 → ∃ r, q.1 = y r) :
    IsPlanarTangle e y lo m (T ∩ {q | q.2 ≤ m}) D c := by
  have hbb : 0 < b - b₀ := by linarith
  set κ := (m - b₀) / (b - b₀) with hκ
  have hκ0 : 0 < κ ∧ κ < 1 := ⟨div_pos (by linarith) hbb, (div_lt_one hbb).2 (by linarith)⟩
  let σ : ℝ → ℝ := fun t => min t b₀ + κ * max (t - b₀) 0
  have hlow : ∀ t ≤ b₀, σ t = t := fun t ht => by
    simp only [σ, min_eq_left ht, max_eq_right (by linarith : t - b₀ ≤ 0)]
    ring
  have hhigh : ∀ t, b₀ ≤ t → σ t = b₀ + κ * (t - b₀) := fun t ht => by
    simp only [σ, min_eq_right ht, max_eq_left (by linarith : 0 ≤ t - b₀)]
  have hmono : StrictMono σ := fun s t hst => by
    rcases le_total s b₀ with hs | hs <;> rcases le_total t b₀ with ht | ht
    · rw [hlow s hs, hlow t ht]; exact hst
    · rw [hlow s hs, hhigh t ht]
      rcases ht.eq_or_lt with rfl | ht'
      · simpa using hst
      · nlinarith
    · linarith
    · rw [hhigh s hs, hhigh t ht]; nlinarith
  have hσb : σ b = m := by rw [hhigh b (by linarith), hκ, div_mul_cancel₀ _ hbb.ne']; ring
  have himg : (fun q : ℝ × ℝ => (q.1, σ q.2)) '' T = T ∩ {q | q.2 ≤ m} := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨q, hq, rfl⟩
      have hqb := (hT.level_mem hq).2
      refine ⟨?_, hσb ▸ hmono.monotone hqb⟩
      show (q.1, σ q.2) ∈ T
      rcases le_total q.2 b₀ with hq' | hq'
      · rwa [hlow _ hq']
      · obtain ⟨r, hr⟩ := h q hq hq'
        rw [hr, hhigh _ hq']
        exact hT.mem_of_leg hy h r ⟨by nlinarith, by nlinarith⟩
    · rintro q ⟨hq, hqm : q.2 ≤ m⟩
      rcases le_total q.2 b₀ with hq' | hq'
      · exact ⟨q, hq, Prod.ext rfl (hlow _ hq')⟩
      · obtain ⟨r, hr⟩ := h q hq hq'
        have hle : (q.2 - b₀) / κ ≤ b - b₀ := by
          rw [div_le_iff₀ hκ0.1, hκ, mul_div_cancel₀ _ hbb.ne']
          linarith
        have h0 : 0 ≤ (q.2 - b₀) / κ := div_nonneg (by linarith) hκ0.1.le
        refine ⟨(y r, b₀ + (q.2 - b₀) / κ),
          hT.mem_of_leg hy h r ⟨by linarith, by linarith⟩, Prod.ext hr.symm ?_⟩
        show σ (b₀ + (q.2 - b₀) / κ) = q.2
        rw [hhigh _ (by linarith), add_sub_cancel_left, mul_div_cancel₀ _ hκ0.1.ne']
        ring
  rw [← himg]
  exact hT.imageOn (by fun_prop) (fun p _ q _ e' => Prod.ext (congrArg Prod.fst e' :)
      (hmono.injective (congrArg Prod.snd e' :)))
    (fun i => i.elim0) (fun j => Prod.ext rfl hσb) fun p hp =>
    ⟨⟨hlow lo hlo ▸ hmono.monotone (hT.level_mem hp).1,
      hσb ▸ hmono.monotone (hT.level_mem hp).2⟩,
      fun e' => hmono.injective (e'.trans (hlow lo hlo).symm),
      fun e' => hmono.injective (e'.trans hσb.symm)⟩

/-- A leg of a strand of a petal continued down to the cut. -/
def strandLeg (x : ℝ) : Set (ℝ × ℝ) :=
  (fun y => (x, y)) '' Icc (-(101 / 100)) (4 / 5)

/-- A strand of a petal continued down to the cut. -/
def longStrand (a : Fin g → ℕ) (j : Fin g) (i : Fin (a j)) : Set (ℝ × ℝ) :=
  strandLeg (legX a j false i) ∪ petalCap a j i ∪ strandLeg (legX a j true i.rev)

variable {a : Fin g → ℕ} {j : Fin g}

theorem mem_strandLeg {x : ℝ} {q : ℝ × ℝ} :
    q ∈ strandLeg x ↔ q.1 = x ∧ q.2 ∈ Icc (-(101 / 100)) (4 / 5) :=
  ⟨by rintro ⟨y, hy, rfl⟩; exact ⟨rfl, hy⟩, fun ⟨h, h'⟩ => ⟨q.2, h', Prod.ext h.symm rfl⟩⟩

theorem longStrand_spec (i : Fin (a j)) :
    IsCompact (longStrand a j i) ∧ IsConnected (longStrand a j i) ∧
      (legX a j false i, -(101 / 100)) ∈ longStrand a j i ∧
      (legX a j true i.rev, -(101 / 100)) ∈ longStrand a j i ∧
      ∀ q ∈ longStrand a j i, q ∈ petalCell (petalCentre j) ∧
        (q.2 < 4 / 5 → q.1 = legX a j false i ∨ q.1 = legX a j true i.rev) := by
  have seg : ∀ x, IsCompact (strandLeg x) ∧ IsConnected (strandLeg x) := fun x =>
    ⟨isCompact_Icc.image (by fun_prop),
      (isConnected_Icc (by norm_num)).image _ (by fun_prop : Continuous _).continuousOn⟩
  have hc : Continuous fun t => profileMap (petalSize a) (Skein.Encircling.capCurve (petalRow a) 1
      (petalPlace a j false i) (petalPlace a j true i.rev) t) :=
    (contDiff_profileMap _).continuous.comp
      (Skein.Encircling.contDiff_capCurve _ _ _ _).continuous
  have hcap : IsCompact (petalCap a j i) ∧ IsConnected (petalCap a j i) := by
    rw [petalCap, image_image]
    exact ⟨isCompact_Icc.image hc, (isConnected_Icc (by norm_num)).image _ hc.continuousOn⟩
  have hcut := Skein.Encircling.capCurve_cut (petalRow a) 1 (petalPlace a j false i)
    (petalPlace a j true i.rev) (show (1 / 6 : ℝ) ≤ 1 / 3 by norm_num)
  rw [show 1 * (6 * (1 / 6)) = (1 : ℝ) by norm_num, petalRow_place, petalRow_place,
    show (1 : ℝ) - 1 / 6 = 5 / 6 by norm_num] at hcut
  have h45 := (petalProfile_spec (petalSize a)).2.2.2.1
  have hl : (legX a j false i, (4 / 5 : ℝ)) ∈ petalCap a j i :=
    ⟨_, ⟨1 / 6, ⟨le_rfl, by norm_num⟩, hcut.1⟩, Prod.ext rfl h45⟩
  have hr : (legX a j true i.rev, (4 / 5 : ℝ)) ∈ petalCap a j i :=
    ⟨_, ⟨5 / 6, ⟨by norm_num, le_rfl⟩, hcut.2⟩, Prod.ext rfl h45⟩
  refine ⟨((seg _).1.union hcap.1).union (seg _).1,
    IsConnected.union ⟨_, .inr hr, mem_strandLeg.2 ⟨rfl, by norm_num⟩⟩
      (IsConnected.union ⟨_, mem_strandLeg.2 ⟨rfl, by norm_num⟩, hl⟩ (seg _).2 hcap.2) (seg _).2,
    .inl (.inl (mem_strandLeg.2 ⟨rfl, by norm_num⟩)), .inr (mem_strandLeg.2 ⟨rfl, by norm_num⟩),
    fun q hq => ?_⟩
  have hL := (legX_mem a j i).1
  have hR := (legX_mem a j i.rev).2
  simp only [mem_Ioo] at hL hR
  have hbox : |q.1 - petalCentre j| ≤ 5 / 4 ∧ q.2 ∈ Icc (-(101 / 100)) (8 / 5 : ℝ) ∧
      ((q.1 = legX a j false i ∨ q.1 = legX a j true i.rev) ∨ 21 / 20 ≤ q.2) ∧
      (q.2 < 4 / 5 → q.1 = legX a j false i ∨ q.1 = legX a j true i.rev) := by
    rcases hq with (hq | hq) | hq
    · obtain ⟨e, h1, h2⟩ := mem_strandLeg.1 hq
      exact ⟨by rw [e]; exact abs_le.2 ⟨by linarith, by linarith⟩, ⟨h1, by linarith⟩,
        .inl (.inl e), fun _ => .inl e⟩
    · obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, -⟩ := petalCap_cases hq
      exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
        or_assoc.2 h5, fun h => absurd h3 (not_le.2 h)⟩
    · obtain ⟨e, h1, h2⟩ := mem_strandLeg.1 hq
      exact ⟨by rw [e]; exact abs_le.2 ⟨by linarith, by linarith⟩, ⟨h1, by linarith⟩,
        .inl (.inr e), fun _ => .inr e⟩
  refine ⟨⟨hbox.1, hbox.2.1, ?_⟩, hbox.2.2.2⟩
  rcases hbox.2.2.1 with (e | e) | e
  · nlinarith [sq_nonneg (max q.2 0)]
  · nlinarith [sq_nonneg (max q.2 0)]
  · nlinarith [le_max_left q.2 0, sq_nonneg (q.1 - petalCentre j)]

theorem disjoint_longStrand {i i' : Fin (a j)} (h : i ≠ i') :
    Disjoint (longStrand a j i) (longStrand a j i') := by
  refine Set.disjoint_left.2 fun q hq hq' => ?_
  rcases lt_or_ge q.2 (4 / 5) with hlt | hge
  · have hne : ∀ k k' : Fin (a j), legX a j false k ≠ legX a j true k' := fun k k' e => by
      have := (legX_mem a j k).1; have := (legX_mem a j k').2
      simp only [mem_Ioo] at *
      linarith
    rcases ((longStrand_spec i).2.2.2.2 q hq).2 hlt with e | e <;>
      rcases ((longStrand_spec i').2.2.2.2 q hq').2 hlt with e' | e' <;> rw [e] at e'
    · exact h ((legPos_strictMono (a j)).injective (by simpa [legX] using e'))
    · exact hne _ _ e'
    · exact hne _ _ e'.symm
    · exact h (Fin.rev_injective ((legPos_strictMono (a j)).injective (by simpa [legX] using e')))
  · have up : ∀ k : Fin (a j), q ∈ longStrand a j k → q ∈ petalArc a j (-4) k := by
      rintro k ((hk | hk) | hk)
      · obtain ⟨e, h1, h2⟩ := mem_strandLeg.1 hk
        refine .inl (.inl ⟨e, ?_, h2⟩)
        have := (legPos_mem (a j) k).1
        rw [exitLevel, Real.arctan_neg, Real.arctan_one]
        linarith [pi_gt_three]
      · exact .inl (.inr hk)
      · obtain ⟨e, -, h2⟩ := mem_strandLeg.1 hk
        exact .inr ⟨e, by linarith, h2⟩
    exact Set.disjoint_left.1 (disjoint_petalArc h) (up i hq) (up i' hq')

theorem petalStrand_subset_longStrand (i : Fin (a j)) :
    petalStrand a j i ⊆ longStrand a j i := by
  rintro q ((⟨e, h, h'⟩ | hq) | ⟨e, h, h'⟩)
  exacts [.inl (.inl (mem_strandLeg.2 ⟨e, by linarith, h'⟩)), .inl (.inr hq),
    .inr (mem_strandLeg.2 ⟨e, by linarith, h'⟩)]

variable (a) (M : PlanarMatching 0 (petalSize a)) (c : ℕ)

/-- The caps of a matching with small circles below them are a tangle with those circles. -/
theorem isPlanarTangle_petalBottom_union_lowCircles :
    IsPlanarTangle Fin.elim0 (petalRow a) (-(19 / 10)) (-(4 / 5))
      (petalBottom a M ∪ lowCircles c) M c := by
  have hb : ∀ q ∈ petalBottom a M, -(3 / 2) ≤ q.2 := fun q hq =>
    (abs_le.1 (mem_petalNet_bounds (petalNet_eq a M ▸ Or.inl hq : q ∈ petalNet a M)).2.2.1).1
  obtain ⟨K, O, hT, hK, -, hKK, -, -⟩ := ((isPlanarTangle_petalBottom a M).change_low
    fun q hq => (show -(19 / 10 : ℝ) < -(3 / 2) by norm_num).trans_le (hb q hq)).exists_pieces
  have hT' : petalBottom a M = ⋃ z, K z := by simpa using hT
  refine ⟨⟨K, fun i => range (lowCircle c i), by rw [hT', lowCircles], hK, fun i => ?_, hKK,
    fun z i => ?_, fun i k hik => ?_⟩⟩
  · obtain ⟨hs, hp, -, hq⟩ := lowCircle_spec i
    refine ⟨hp.compact_of_continuous one_ne_zero hs.continuous,
      isConnected_range hs.continuous, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact ⟨(hq t).2.1.1, (hq t).2.1.2.trans (by norm_num)⟩
  · refine Set.disjoint_left.2 ?_
    rintro _ hz ⟨t, rfl⟩
    exact absurd (hb _ (hT' ▸ mem_iUnion.2 ⟨z, hz⟩))
      (not_le.2 ((lowCircle_spec i).2.2.2 t).2.1.2)
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨s, rfl⟩ ⟨t, e⟩
    exact hik (lowCircle_inj e).1.symm

/-- The net of petals with small circles lies over disjoint smooth simple closed curves of the
region. -/
theorem exists_planeCurves_petalNet (hg : 1 ≤ g) :
    ∃ (n : ℕ) (γ : Fin n → ℝ → ℝ × ℝ), (∀ i, ContDiff ℝ ∞ (γ i)) ∧ (∀ i, Periodic (γ i) 1) ∧
      (∀ i t, deriv (γ i) t ≠ 0) ∧
      (∀ i k s t, γ i s = γ k t → i = k ∧ ∃ l : ℤ, t = s + l) ∧
      (∀ i t, γ i t ∈ planarRegion g) ∧
      petalNet a M ∪ lowCircles c = ⋃ i, range (γ i) := by
  obtain ⟨L, hL⟩ := exists_link_petalNet a M
  obtain ⟨hsub, n, γ, hγ, hγp, hγd, hγi, hN⟩ := exists_planeCurves_of_support hL
  have hlow : ∀ i t, lowCircle c i t ∉ petalNet a M := fun i t h =>
    absurd (abs_le.1 (mem_petalNet_bounds h).2.2.1).1
      (not_le.2 ((lowCircle_spec i).2.2.2 t).2.1.2)
  refine ⟨n + c, Fin.append γ (lowCircle c), fun i => ?_, fun i => ?_, fun i => ?_,
    fun i k s t e => ?_, fun i t => ?_, ?_⟩
  · cases i using Fin.addCases <;> simp [hγ, (lowCircle_spec _).1]
  · cases i using Fin.addCases with
    | left i => simpa using hγp i
    | right i => simpa using (lowCircle_spec i).2.1
  · cases i using Fin.addCases <;> simp [hγd, (lowCircle_spec _).2.2.1]
  · cases i using Fin.addCases <;> cases k using Fin.addCases <;>
      simp only [Fin.append_left, Fin.append_right] at e
    · obtain ⟨rfl, h⟩ := hγi _ _ s t e
      exact ⟨rfl, h⟩
    · exact absurd (hN.symm.subset (mem_iUnion.2 ⟨_, s, e⟩)) (hlow _ t)
    · exact absurd (hN.symm.subset (mem_iUnion.2 ⟨_, t, e.symm⟩)) (hlow _ s)
    · obtain ⟨rfl, h⟩ := lowCircle_inj e
      exact ⟨rfl, h⟩
  · cases i using Fin.addCases with
    | left i => simpa using hsub (hN ▸ mem_iUnion.2 ⟨i, t, rfl⟩)
    | right i =>
      simp only [Fin.append_right]
      obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, -⟩ := (lowCircle_spec i).2.2.2 t
      have : (1 : ℝ) ≤ g := by exact_mod_cast hg
      exact lowBox_subset hg ⟨⟨h1.le, by linarith⟩, h3.le, by linarith⟩
  · rw [hN, lowCircles]
    ext q
    constructor
    · rintro (hq | hq) <;> obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hq
      exacts [mem_iUnion.2 ⟨Fin.castAdd c i, t, by simp⟩,
        mem_iUnion.2 ⟨Fin.natAdd n i, t, by simp⟩]
    · intro hq
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hq
      cases i using Fin.addCases <;> simp only [Fin.append_left, Fin.append_right]
      exacts [.inl (mem_iUnion.2 ⟨_, t, rfl⟩), .inr (mem_iUnion.2 ⟨_, t, rfl⟩)]

/-- Above the lower part a point of the caps with circles is on a leg. -/
theorem exists_leg_of_mem_petalBottom {q : ℝ × ℝ} (hq : q ∈ petalBottom a M ∪ lowCircles c)
    (h : -(26 / 25) ≤ q.2) : ∃ r, q.1 = petalRow a r := by
  rcases hq with hq | hq
  · exact (mem_petalNet_iff_of_leg a M ⟨by linarith, by
      linarith [((isPlanarTangle_petalBottom a M).level_mem hq).2]⟩).1
      (petalNet_eq a M ▸ Or.inl hq)
  · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hq
    linarith [((lowCircle_spec i).2.2.2 t).2.1.2]

/-- **The standard picture.** The net of petals over a matching with small circles below. -/
theorem isPetalPicture_petalNet (hg : 1 ≤ g) :
    IsPetalPicture a (petalRow a) M c (petalNet a M ∪ lowCircles c) := by
  have hU := isPlanarTangle_petalBottom_union_lowCircles a M c
  have hleg := fun q => exists_leg_of_mem_petalBottom a M c (q := q)
  have hbox : ∀ q ∈ petalBottom a M ∪ lowCircles c, q.2 ≤ -(101 / 100) → q ∈ lowBox g := by
    intro q hq hy
    have : (1 : ℝ) ≤ g := by exact_mod_cast hg
    rcases hq with hq | hq
    · obtain ⟨h1, h2, h3, -⟩ :=
        mem_petalNet_bounds (petalNet_eq a M ▸ Or.inl hq : q ∈ petalNet a M)
      exact ⟨⟨h1.le, by linarith⟩, by linarith [(abs_le.1 h3).1], hy⟩
    · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hq
      obtain ⟨⟨h1, h2⟩, ⟨h3, -⟩, -⟩ := (lowCircle_spec i).2.2.2 t
      exact ⟨⟨h1.le, by linarith⟩, h3.le, hy⟩
  have hdec : petalNet a M ∪ lowCircles c =
      (petalBottom a M ∪ lowCircles c) ∪ ⋃ j, ⋃ i, petalStrand a j i := by
    rw [petalNet_eq, union_right_comm]
  -- a point of the tangle above the cut is on a long strand
  have hup : ∀ q ∈ petalBottom a M ∪ lowCircles c, -(101 / 100) ≤ q.2 →
      ∃ j i, q ∈ longStrand a j i := by
    intro q hq hy
    obtain ⟨r, hr⟩ := hleg q hq (by linarith)
    have hy' := (hU.level_mem hq).2
    obtain ⟨j, s, i, rfl⟩ := PlanarMatching.exists_petalPlace a r
    rw [petalRow_place] at hr
    cases s
    exacts [⟨j, i, .inl (.inl (mem_strandLeg.2 ⟨hr, hy, by linarith⟩))⟩,
      ⟨j, i.rev, .inr (mem_strandLeg.2 ⟨by rw [Fin.rev_rev, hr], hy, by linarith⟩)⟩]
  have hlong : ∀ j i, longStrand a j i ⊆ petalNet a M ∪ lowCircles c := by
    intro j i q hq
    rw [hdec]
    rcases le_or_gt (-(4 / 5) : ℝ) q.2 with hy | hy
    · refine .inr (mem_iUnion₂.2 ⟨j, i, ?_⟩)
      rcases hq with (hq | hq) | hq
      exacts [.inl (.inl ⟨(mem_strandLeg.1 hq).1, hy, (mem_strandLeg.1 hq).2.2⟩), .inl (.inr hq),
        .inr ⟨(mem_strandLeg.1 hq).1, hy, (mem_strandLeg.1 hq).2.2⟩]
    · obtain ⟨hcell, hx⟩ := (longStrand_spec i).2.2.2.2 q hq
      obtain ⟨r, hr⟩ : ∃ r, q.1 = petalRow a r := by
        rcases hx (by linarith) with e | e
        exacts [⟨petalPlace a j false i, by rw [petalRow_place, e]⟩,
          ⟨petalPlace a j true i.rev, by rw [petalRow_place, e]⟩]
      have := hU.mem_of_leg (strictMono_petalRow a).injective hleg r
        (t := q.2) ⟨by linarith [hcell.2.1.1], hy.le⟩
      exact .inl (by rwa [← hr] at this)
  have hlow : (petalNet a M ∪ lowCircles c) ∩ lowBox g =
      (petalBottom a M ∪ lowCircles c) ∩ {q | q.2 ≤ -(101 / 100)} := by
    refine Subset.antisymm ?_ fun q hq => ⟨hdec ▸ .inl hq.1, hbox q hq.1 hq.2⟩
    rintro q ⟨hq, hb⟩
    rw [hdec] at hq
    refine ⟨hq.resolve_right fun h => ?_, hb.2.2⟩
    obtain ⟨j, i, h⟩ := mem_iUnion₂.1 h
    have hs : -(4 / 5) ≤ q.2 := by
      rcases h with (⟨-, h, -⟩ | h) | ⟨-, h, -⟩
      exacts [h, le_trans (by norm_num) (petalCap_cases h).2.1.1, h]
    linarith [hb.2.2]
  have hall : ∀ q ∈ petalNet a M ∪ lowCircles c,
      (q ∈ lowBox g ∧ q.2 < -(101 / 100)) ∨ ∃ j i, q ∈ longStrand a j i := by
    intro q hq
    rw [hdec] at hq
    rcases hq with hq | hq
    · rcases lt_or_ge q.2 (-(101 / 100) : ℝ) with h | h
      exacts [.inl ⟨hbox q hq h.le, h⟩, .inr (hup q hq h)]
    · obtain ⟨j, i, h⟩ := mem_iUnion₂.1 hq
      exact .inr ⟨j, i, petalStrand_subset_longStrand i h⟩
  refine ⟨(strictMono_petalRow a).injective, fun p => ?_, ?_, fun q hq => ?_,
    ⟨-(19 / 10), hlow ▸ hU.cut (strictMono_petalRow a).injective (b₀ := -(26 / 25)) (by norm_num)
      (by norm_num) (by norm_num) hleg⟩,
    fun j => ⟨fun i => longStrand a j i, ?_, fun i => ?_, fun i k h => disjoint_longStrand h⟩⟩
  · simp only [leftLeg, rightLeg, petalRow_place]
    have hl := (legX_mem a p.1 p.2).1
    have hr := (legX_mem a p.1 p.2.rev).2
    simp only [mem_Ioo] at hl hr
    constructor <;> linarith
  · obtain ⟨n, γ, hγ, hγp, -, hγi, -, e⟩ := exists_planeCurves_petalNet a M c hg
    exact ⟨n, γ, fun i => (hγ i).continuous, hγp, hγi, e⟩
  · rcases hall q hq with h | ⟨j, i, h⟩
    exacts [.inl h.1, .inr (mem_iUnion.2 ⟨j, ((longStrand_spec i).2.2.2.2 q h).1⟩)]
  · refine Subset.antisymm ?_ (iUnion_subset fun i q hq =>
      ⟨hlong j i hq, ((longStrand_spec i).2.2.2.2 q hq).1⟩)
    rintro q ⟨hq, hcell⟩
    rcases hall q hq with ⟨-, h⟩ | ⟨k, i, h⟩
    · linarith [hcell.2.1.1]
    · obtain rfl := eq_of_mem_petalCell hcell ((longStrand_spec i).2.2.2.2 q h).1
      exact mem_iUnion.2 ⟨i, h⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := longStrand_spec i
    have el : cutPoint (petalRow a) (leftLeg ⟨j, i⟩) = (legX a j false i, -(101 / 100)) := by
      simp [cutPoint, leftLeg]
    have er : cutPoint (petalRow a) (rightLeg ⟨j, i⟩) =
        (legX a j true i.rev, -(101 / 100)) := by simp [cutPoint, rightLeg]
    refine ⟨h1, h2, el ▸ h3, er ▸ h4, fun q hq e => ?_⟩
    rw [el, er]
    rcases (h5 q hq).2 (by rw [e]; norm_num) with hx | hx
    exacts [.inl (Prod.ext hx e), .inr (Prod.ext hx e)]

variable {a M c}
variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] (o : Manifold.Orientation (𝓡 2) F)
  (ψ : F ≃ₘ^∞⟮𝓡 2, 𝓘(ℝ, ℝ × ℝ)⟯ planarRegion g)
  (hψ : IsOrientationPreserving o.toOther (planeManifoldOrientation.restrict (planarRegion g)) ψ)

/-- **The vector of a picture.** The vertical band over a picture of petals of a matching with
some circles has the vector of the petals over the matching times a loop value for each circle. -/
theorem transferVector_mk_of_isPetalPicture (hg : 1 ≤ g) (A : ℂˣ) {δ : ℂ}
    (hδA : δ = -(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) {x : Fin (petalSize a) → ℝ}
    {C : Set (ℝ × ℝ)} (h : IsPetalPicture a x M c C)
    {L : _root_.Skein.FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (hL : (L : Set (F × ℝ)) = {p : F | (ψ p : ℝ × ℝ) ∈ C} ×ˢ Icc (-1 : ℝ) 1) :
    transferVector ψ o hψ A
        (_root_.Skein.SkeinModule.mk (_root_.Skein.thickenedOrientation o) ℂ A L) =
      Submodule.Quotient.mk (δ ^ c • petalVector A δ a (TL.diagram δ M)) := by
  obtain ⟨n, γ, hγ, hγp, hγd, hγi, hmem, hC₀⟩ := exists_planeCurves_petalNet a M c hg
  obtain ⟨L₁, L₀, hL₁, hL₀, hvec⟩ :=
    exists_framedLink_transferVector_eq o ψ hψ A hγ hγp hγd hγi hmem
  rw [← hC₀] at hL₁ hL₀
  obtain ⟨φ, hφ, hφW, hφ0, hφi, hφim⟩ :=
    h.exists_homotopy hg (isPetalPicture_petalNet a M c hg)
  classical
  let Φ : ℝ × F → F := fun p =>
    if hp : φ (p.1, (ψ p.2 : ℝ × ℝ)) ∈ planarRegion g then ψ.symm ⟨_, hp⟩ else p.2
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hΦ : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p : F, (ψ p : ℝ × ℝ) ∈ C →
      (ψ (Φ (u, p)) : ℝ × ℝ) = φ (u, (ψ p : ℝ × ℝ)) := fun u hu p hp => by
    have hm : φ (u, (ψ p : ℝ × ℝ)) ∈ planarRegion g :=
      hφW (show (u, (ψ p : ℝ × ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ C from ⟨hu, hp⟩)
    simp only [Φ]
    rw [dif_pos hm, Diffeomorph.apply_symm_apply]
  have hcont : ContinuousOn Φ (Icc 0 1 ×ˢ {p : F | (ψ p : ℝ × ℝ) ∈ C}) := by
    have hψc : Continuous fun p : F => (ψ p : ℝ × ℝ) :=
      continuous_subtype_val.comp ψ.continuous
    have : ContinuousOn (fun p => ψ (Φ p)) (Icc 0 1 ×ˢ {p : F | (ψ p : ℝ × ℝ) ∈ C}) := by
      refine Topology.IsInducing.subtypeVal.continuousOn_iff.2 ?_
      exact (hφ.comp ((continuous_fst.prodMk (hψc.comp continuous_snd)).continuousOn)
        fun p hp => hp).congr fun p hp => hΦ p.1 hp.1 p.2 hp.2
    refine (ψ.symm.continuous.comp_continuousOn this).congr fun p _ => ?_
    simp
  rw [WRT.homotopyInvariant o ℂ A hL hL₁ hcont (fun p hp => ψ.injective (Subtype.ext
      ((hΦ 0 (left_mem_Icc.2 zero_le_one) p hp).trans (hφ0 _ hp))))
    (fun p hp q hq e => ψ.injective (Subtype.ext (hφi hp hq
      ((hΦ 1 h1 p hp).symm.trans ((congrArg (fun z => (ψ z : ℝ × ℝ)) e).trans (hΦ 1 h1 q hq))))))
    ?_, hvec]
  · refine congrArg Submodule.Quotient.mk ?_
    have hb : ∀ q ∈ petalBottom a M ∪ lowCircles c,
        0 < q.1 ∧ q.1 < 3 * g + 6 / 5 ∧ -(19 / 10) < q.2 := by
      rintro q (hq | hq)
      · obtain ⟨h1, h2, h3, -⟩ :=
          mem_petalNet_bounds (petalNet_eq a M ▸ Or.inl hq : q ∈ petalNet a M)
        exact ⟨h1, h2, by linarith [(abs_le.1 h3).1]⟩
      · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hq
        obtain ⟨⟨h1, h2⟩, ⟨h3, -⟩, -⟩ := (lowCircle_spec i).2.2.2 t
        have : (1 : ℝ) ≤ g := by exact_mod_cast hg
        exact ⟨h1, by linarith, h3⟩
    refine mk_eq_pow_smul_petalVector (xr := 3 * g + 6 / 5) (yl := -(19 / 10)) le_rfl
      (by norm_num) ?_ hδA (isPlanarTangle_petalBottom_union_lowCircles a M c) hb
      (fun q hq hy => exists_leg_of_mem_petalBottom a M c hq (by linarith))
      (by rw [hL₀, petalNet_eq, union_right_comm])
    have : (1 : ℝ) ≤ g := by exact_mod_cast hg
    nlinarith
  · refine Subset.antisymm ?_ fun q hq => ?_
    · rintro _ ⟨p, hp, rfl⟩
      show (ψ (Φ (1, p)) : ℝ × ℝ) ∈ petalNet a M ∪ lowCircles c
      rw [hΦ 1 h1 p hp, ← hφim]
      exact mem_image_of_mem _ hp
    · obtain ⟨z, hz, e⟩ := hφim.symm.subset (show (ψ q : ℝ × ℝ) ∈ _ from hq)
      have hzr : z ∈ planarRegion g := hφ0 z hz ▸ hφW ⟨left_mem_Icc.2 zero_le_one, hz⟩
      have hp : (ψ (ψ.symm ⟨z, hzr⟩) : ℝ × ℝ) = z := by simp
      refine ⟨ψ.symm ⟨z, hzr⟩, show (ψ (ψ.symm ⟨z, hzr⟩) : ℝ × ℝ) ∈ C by rw [hp]; exact hz, ?_⟩
      exact ψ.injective (Subtype.ext ((hΦ 1 h1 _ (by rw [hp]; exact hz)).trans (by rw [hp]; exact e)))

end Canon.BHMVPlanar

end
