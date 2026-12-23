/-
The tracks of the flat pictures of lollipops and sticks.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.SectorTangles.PictureSets
import Canon.Bridge.Proofs.GilmerMasbaum.SectorTangles.PictureWebs
import Canon.Bridge.Proofs.GilmerMasbaum.SectorArcs

/-!
# The tracks of lollipops and sticks

The tangles of a point are drawn by smooth arcs, below the hole pushed down past it.  With the
straight parts of the strands, caps over the holes and lines closed by caps outside the strip they
are webs without free ends, so their parts in the strip are tracks of flat pictures.

## Main results

* `GilmerMasbaum.exists_lowerTangles`, `GilmerMasbaum.exists_upperTangles`: the lollipops.
* `GilmerMasbaum.hasWeb_stickArcs`, `GilmerMasbaum.exists_stickTrack`: the sticks.
-/

noncomputable section

open Set Function Real Filter
open Canon (PlanarMatching)
open Canon.PlanarMatching (petalSize rowMap petalNest)
open Canon.Skein (IsArcSystem IsPlanarTangle graphPiece)
open Canon.Skein.Encircling (capCurve capDepth capHeight capSet)
open Canon.BHMVPlanar
  (petalRow petalStrand petalProfile profileMap netHeight sectorMap stripRow stickColumn)
open scoped ContDiff Topology

namespace GilmerMasbaum

variable {A B : Set ℝ} {lo hi : ℝ} {U : Set (ℝ × ℝ)}

/-- A web stays in its strip. -/
theorem HasWeb.snd_mem (h : HasWeb A B lo hi U) (hlh : lo ≤ hi) {p : ℝ × ℝ} (hp : p ∈ U) :
    p.2 ∈ Icc lo hi := by
  obtain ⟨Z, f, γ, r, m, h, rfl⟩ := h
  obtain ⟨z, t, ht, rfl⟩ := mem_iUnion.1 hp
  exact h.mem_Icc hlh z ht

/-! ### Webs in one layer -/

/-- Straight lines make a web. -/
theorem hasWeb_lines {a : ℕ} {x : Fin a → ℝ} (hx : Injective x) (hlh : lo < hi)
    (hmid : ∀ v ∈ Icc lo hi, |v| = 24 → v = (lo + hi) / 2) :
    HasWeb (range x) (range x) lo hi {p | p.2 ∈ Icc lo hi ∧ ∃ r, p.1 = x r} := by
  set ln : Fin a ⊕ Fin a → ℝ → ℝ × ℝ := Sum.elim (fun r t => (x r, lo + (hi - lo) * t))
    fun r t => (x r, hi - (hi - lo) * t) with hln
  have hd : ∀ z t, HasDerivAt (ln z)
      (0, Sum.elim (fun _ => hi - lo) (fun _ => lo - hi) z) t := by
    rintro (r | r) t
    · exact (hasDerivAt_const t (x r)).prodMk
        (((hasDerivAt_id t).const_mul (hi - lo)).const_add lo |>.congr_deriv (mul_one _))
    · exact (hasDerivAt_const t (x r)).prodMk
        ((((hasDerivAt_id t).const_mul (hi - lo)).const_sub hi).congr_deriv (by simp))
  have hd0 : ∀ z : Fin a ⊕ Fin a, Sum.elim (fun _ => hi - lo) (fun _ => lo - hi) z ≠ (0 : ℝ) := by
    rintro (r | r) <;> simp [sub_eq_zero, hlh.ne, hlh.ne']
  have hslope : ∀ z, startSlope (ln z) = Sum.elim (fun _ => hi - lo) (fun _ => lo - hi) z :=
    fun z => ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hd z 0)).deriv
  have hlev : ∀ z, ∀ t ∈ Icc (0 : ℝ) 1, (ln z t).2 ∈ Icc lo hi := by
    rintro (r | r) t ⟨t0, t1⟩ <;>
      simp only [hln, Sum.elim_inl, Sum.elim_inr, mem_Icc] <;> constructor <;> nlinarith
  refine ⟨Fin a ⊕ Fin a, inferInstance, ln, Sum.swap, id, ?_, ?_⟩
  swap
  · ext p
    simp only [mem_iUnion, mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨z, t, ht, rfl⟩
      refine ⟨hlev z t ht, ?_⟩
      rcases z with r | r <;> exact ⟨r, rfl⟩
    · rintro ⟨⟨h₁, h₂⟩, r, e⟩
      refine ⟨.inl r, (p.2 - lo) / (hi - lo),
        ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩, ?_⟩
      refine Prod.ext e.symm ?_
      simp only [hln, Sum.elim_inl]
      rw [mul_div_cancel₀ _ (by linarith : hi - lo ≠ 0)]
      ring
  refine
    { contDiff := ?_, immersed := fun z t _ e => hd0 z ?_
      rev_ne := Sum.rec (fun r => Sum.inr_ne_inl) fun r => Sum.inl_ne_inr
      rev_rev := Sum.swap_swap, rev_apply := ?_
      upright := fun z => .of_forall fun t => by rcases z with r | r <;> rfl
      mate_mate := fun _ => rfl, mate_apply := fun _ => rfl
      turn := fun z hz => absurd rfl hz, start_eq := ?_, eq_or_eq := ?_
      inner := ?_, start_inner := fun z hz => absurd rfl hz
      free := ?_, bottom := ?_, top := ?_, crossing := ?_ }
  · rintro (r | r)
    · exact contDiff_const.prodMk (contDiff_const.add (contDiff_const.mul contDiff_id))
    · exact contDiff_const.prodMk (contDiff_const.sub (contDiff_const.mul contDiff_id))
  · rw [(hd z t).deriv] at e
    exact congrArg Prod.snd e
  · rintro (r | r) t <;> simp [hln] <;> ring
  · rintro (r | r) (r' | r') e <;> simp [hln, hlh.ne, hlh.ne'] at e <;> simp [hx e]
  · rintro (r | r) (r' | r') s hs t ht e <;>
      simp only [hln, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq] at e <;>
      obtain ⟨e₁, e₂⟩ := e <;> obtain rfl := hx e₁
    · exact .inl ⟨rfl, mul_left_cancel₀ (by linarith : hi - lo ≠ 0) (by linarith)⟩
    · exact .inr ⟨rfl, mul_left_cancel₀ (by linarith : hi - lo ≠ 0) (by linarith)⟩
    · exact .inr ⟨rfl, mul_left_cancel₀ (by linarith : hi - lo ≠ 0) (by linarith)⟩
    · exact .inl ⟨rfl, mul_left_cancel₀ (by linarith : hi - lo ≠ 0) (by linarith)⟩
  · rintro (r | r) t ⟨t0, t1⟩ <;>
      simp only [hln, Sum.elim_inl, Sum.elim_inr, mem_Ioo] <;> constructor <;> nlinarith
  · rintro (r | r) -
    · exact .inl ⟨⟨r, rfl⟩, by simp [hln], by rw [hslope]; simpa using hlh⟩
    · exact .inr ⟨⟨r, rfl⟩, by simp [hln], by rw [hslope]; simpa using hlh⟩
  · rintro _ ⟨r, rfl⟩; exact ⟨.inl r, rfl, by simp [hln]⟩
  · rintro _ ⟨r, rfl⟩; exact ⟨.inr r, rfl, by simp [hln]⟩
  · intro z t ht e
    have h := hmid _ (hlev z t ht) e
    rcases z with r | r <;> simp only [hln, Sum.elim_inl, Sum.elim_inr] at h ⊢
    · refine ⟨mul_left_cancel₀ (by linarith : hi - lo ≠ 0) (by linarith), hi - lo, by linarith,
        fun s => ?_⟩
      ext <;> simp
      ring
    · refine ⟨mul_left_cancel₀ (by linarith : hi - lo ≠ 0) (by linarith), lo - hi, by linarith,
        fun s => ?_⟩
      ext <;> simp
      ring

/-- The arcs of a matching make a web. -/
theorem hasWeb_arcs {a b : ℕ} {x : Fin a → ℝ} {y : Fin b → ℝ} {c w : ℝ} {D : PlanarMatching a b}
    {γ : Fin a ⊕ Fin b → ℝ → ℝ × ℝ} (h : IsArcSystem x y lo hi c w D γ) (hlh : lo ≤ hi)
    (hfar : ∀ v ∈ Icc lo hi, |v| ≠ 24) :
    HasWeb (range x) (range y) lo hi (⋃ z, γ z '' Icc 0 1) := by
  have h0 : Iic (1 / 6 : ℝ) ∈ 𝓝 (0 : ℝ) := Iic_mem_nhds (by norm_num)
  have hne : ∀ z, startSlope (γ z) ≠ 0 := fun z =>
    startSlope_ne_zero ((h.contDiff z).differentiable (by simp) 0)
      (eventually_of_mem h0 fun t ht => by rw [h.upright z t ht, h.apply_zero])
      (h.deriv_ne_zero z 0)
  have hpos : ∀ i, 0 < startSlope (γ (.inl i)) := fun i =>
    (lt_of_le_of_ne (by
      rw [startSlope, ← derivWithin_of_mem_nhds h0]
      exact (h.strict.1 i).monotoneOn.derivWithin_nonneg) (hne _).symm)
  have hneg : ∀ j, startSlope (γ (.inr j)) < 0 := fun j =>
    (lt_of_le_of_ne (by
      rw [startSlope, ← derivWithin_of_mem_nhds h0]
      exact (h.strict.2 j).antitoneOn.derivWithin_nonpos) (hne _))
  refine ⟨_, inferInstance, γ, D.partner, id, ?_, rfl⟩
  exact
    { contDiff := h.contDiff
      immersed := fun z t _ => h.deriv_ne_zero z t
      rev_ne := D.partner_ne
      rev_rev := D.partner_partner
      rev_apply := h.apply_partner
      upright := fun z => eventually_of_mem h0 fun t ht => by rw [h.upright z t ht, h.apply_zero]
      mate_mate := fun _ => rfl
      mate_apply := fun _ => rfl
      turn := fun z hz => absurd rfl hz
      start_eq := fun z z' e => .inl <| by
        rcases h.eq_or_eq z z' 0 0 (by simp) (by simp) e with h' | h'
        exacts [h'.1, absurd h'.2 (by norm_num)]
      eq_or_eq := fun z z' s hs t ht => h.eq_or_eq z z' s t (Ioo_subset_Icc_self hs) ht
      inner := h.mem_strip
      start_inner := fun z hz => absurd rfl hz
      free := fun z _ => by
        rcases z with i | j
        · exact .inl ⟨⟨i, by simp [h.apply_zero, Canon.Skein.stripEnd]⟩,
            by simp [h.apply_zero, Canon.Skein.stripEnd], hpos i⟩
        · exact .inr ⟨⟨j, by simp [h.apply_zero, Canon.Skein.stripEnd]⟩,
            by simp [h.apply_zero, Canon.Skein.stripEnd], hneg j⟩
      bottom := fun u ⟨i, e⟩ => ⟨.inl i, rfl, e ▸ h.apply_zero _⟩
      top := fun u ⟨j, e⟩ => ⟨.inr j, rfl, e ▸ h.apply_zero _⟩
      crossing := fun z t ht e => by
        refine absurd e (hfar _ ?_)
        rcases eq_or_lt_of_le ht.1 with rfl | h0
        · rw [h.apply_zero]; rcases z with i | j <;> simp [Canon.Skein.stripEnd, hlh]
        rcases eq_or_lt_of_le ht.2 with rfl | h1
        · have e := h.apply_partner z 0
          rw [sub_zero, h.apply_zero] at e
          rw [← e]; rcases D.partner z with i | j <;> simp [Canon.Skein.stripEnd, hlh]
        exact Ioo_subset_Icc_self (h.mem_strip z t ⟨h0, h1⟩) }

/-- The caps of a matching over a row, with the levels changed, make a web. -/
theorem hasWeb_caps {n : ℕ} {x : Fin n → ℝ} (hx : StrictMono x) (D : PlanarMatching 0 n)
    {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hg' : ∀ v, 0 < deriv g v) {u : ℝ} (hu : u ≤ 1 / 6)
    (hfar : ∀ v ∈ Icc (g (6 * u)) (g (5 * n + 4)), |v| ≠ 24) :
    HasWeb (range x) ∅ (g (6 * u)) (g (5 * n + 4))
      ((fun p : ℝ × ℝ => (p.1, g p.2)) '' capSet x 1 u (rowMap D)) := by
  have hm := strictMono_of_deriv_pos hg'
  set T : ℝ → ℝ := fun t => u + (1 - 2 * u) * t with hT
  have hu' : 0 < 1 - 2 * u := by linarith
  have hTd : ∀ t, HasDerivAt T (1 - 2 * u) t := fun t =>
    (((hasDerivAt_id t).const_mul (1 - 2 * u)).const_add u).congr_deriv (mul_one _)
  set γ : Fin n → ℝ → ℝ × ℝ :=
    fun i t => ((capCurve x 1 i (rowMap D i) (T t)).1, g (capCurve x 1 i (rowMap D i) (T t)).2)
    with hγ
  have hinj : ∀ {i j s t}, γ i s = γ j t →
      (j = i ∧ t = s) ∨ (j = rowMap D i ∧ t = 1 - s) := fun {i j s t} e => by
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    rcases Canon.Skein.Encircling.capCurve_inj hx one_ne_zero D (Prod.ext e₁ (hm.injective e₂))
      with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact .inl ⟨h₁, mul_left_cancel₀ hu'.ne' (by simp only [hT] at h₂; linarith)⟩
    · exact .inr ⟨h₁, mul_left_cancel₀ hu'.ne' (by simp only [hT] at h₂; linarith)⟩
  have hlev : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (γ i t).2 ∈ Icc (g (6 * u)) (g (5 * n + 4)) ∧
      (t ∈ Ioo (0 : ℝ) 1 → (γ i t).2 ∈ Ioo (g (6 * u)) (g (5 * n + 4))) := fun i t ht => by
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := Canon.Skein.Encircling.capHeight_bounds (t := T t) hu i (rowMap D i)
      (by simp only [hT]; constructor <;> nlinarith [ht.1, ht.2])
    simp only [hγ, capCurve, one_mul]
    refine ⟨⟨hm.monotone h₁, hm.monotone h₂.le⟩, fun ht' => ⟨hm ?_, hm h₂⟩⟩
    refine lt_of_le_of_ne h₁ fun e => ?_
    rcases h₃ e.symm with e' | e' <;> simp only [hT] at e' <;> nlinarith [ht'.1, ht'.2]
  have hnear : ∀ i, ∀ᶠ t in 𝓝 (0 : ℝ), γ i t = (x i, g (6 * T t)) := fun i => by
    have : ∀ᶠ t in 𝓝 (0 : ℝ), T t < 1 / 3 :=
      ((continuous_const.add (continuous_const.mul continuous_id)).tendsto 0).eventually
        (gt_mem_nhds (by simp; linarith))
    filter_upwards [this] with t ht
    simp only [hγ, (Canon.Skein.Encircling.capCurve_cut x 1 i _ ht.le).1, one_mul]
  have hslope : ∀ i, 0 < startSlope (γ i) := fun i => by
    have : HasDerivAt (fun t => (γ i t).2) (deriv g (6 * T 0) * (6 * (1 - 2 * u))) 0 :=
      ((hg.differentiable (by simp) _).hasDerivAt.comp (0 : ℝ)
        ((hTd 0).const_mul 6)).congr_of_eventuallyEq
          ((hnear i).mono fun t e => by simp [e])
    rw [startSlope, this.deriv]
    exact mul_pos (hg' _) (by linarith)
  refine ⟨Fin n, inferInstance, γ, rowMap D, id, ?_, ?_⟩
  swap
  · ext p
    simp only [mem_iUnion, mem_image, capSet]
    constructor
    · rintro ⟨i, t, ht, rfl⟩
      exact ⟨_, ⟨i, T t, ⟨by simp only [hT]; nlinarith [ht.1],
        by simp only [hT]; nlinarith [ht.2]⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨i, s, hs, rfl⟩, rfl⟩
      refine ⟨i, (s - u) / (1 - 2 * u), ⟨div_nonneg (by linarith [hs.1]) hu'.le,
        (div_le_one hu').2 (by linarith [hs.2])⟩, ?_⟩
      simp [hγ, hT, mul_div_cancel₀ _ hu'.ne']
  refine
    { contDiff := fun i => ?_, immersed := fun i t _ e => ?_
      rev_ne := Canon.PlanarMatching.rowMap_ne D
      rev_rev := Canon.PlanarMatching.rowMap_involutive D
      rev_apply := fun i t => ?_
      upright := fun i => (hnear i).mono fun t e => by rw [e, (hnear i).self_of_nhds]
      mate_mate := fun _ => rfl, mate_apply := fun _ => rfl
      turn := fun z hz => absurd rfl hz
      start_eq := fun i j e => .inl <| (hinj e).elim And.left fun h => absurd h.2 (by norm_num)
      eq_or_eq := fun i j s _ t _ e => hinj e
      inner := fun i t ht => (hlev i t (Ioo_subset_Icc_self ht)).2 ht
      start_inner := fun z hz => absurd rfl hz
      free := fun i _ => .inl ?_, bottom := ?_, top := fun u hu => hu.elim
      crossing := fun i t ht e => absurd e (hfar _ (hlev i t ht).1) }
  · have hc : ContDiff ℝ ∞ fun t => capCurve x 1 i (rowMap D i) (T t) :=
      (Canon.Skein.Encircling.contDiff_capCurve _ _ _ _).comp
        (contDiff_const.add (contDiff_const.mul contDiff_id))
    exact hc.fst.prodMk (hg.comp hc.snd)
  · have hc := ((Canon.Skein.Encircling.contDiff_capCurve x 1 i (rowMap D i)).differentiable
      (by simp) (T t)).hasDerivAt
    have hk := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt _ hc).comp t (hTd t)
    have hl := (hg.differentiable (by simp) _).hasDerivAt.comp t
      (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt _ hc).comp t (hTd t))
    have e' := (hk.prodMk hl).deriv.symm.trans e
    simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, mul_eq_zero, (hg' _).ne', hu'.ne',
      or_false, false_or] at e'
    exact Canon.Skein.Encircling.deriv_capCurve_ne_zero hx.injective one_ne_zero
      (Canon.PlanarMatching.rowMap_ne D i).symm (T t) (Prod.ext e'.1 e'.2)
  · simp only [hγ, Canon.PlanarMatching.rowMap_involutive D i,
      ← Canon.Skein.Encircling.capCurve_symm x 1 i (rowMap D i)]
    rw [show 1 - T t = T (1 - t) by simp [hT]; ring]
  · refine ⟨⟨i, by rw [(hnear i).self_of_nhds]⟩, ?_, hslope i⟩
    rw [(hnear i).self_of_nhds]
    simp [hT]
  · rintro _ ⟨i, rfl⟩
    exact ⟨i, rfl, by rw [(hnear i).self_of_nhds]; simp [hT]⟩

/-! ### The lines closed by caps -/

/-- Lines of an even number over a level, closed by caps above the strip. -/
theorem exists_web_above {c : ℕ} (hc : Even c) {x : Fin c → ℝ} (hx : StrictMono x) {a : ℝ}
    (ha : a ∈ Ioo (-24 : ℝ) 23) :
    ∃ top U, 25 ≤ top ∧ HasWeb (range x) ∅ a top U ∧
      U ∩ {p | p.2 ≤ 24} = {p | p.2 ∈ Icc a 24 ∧ ∃ r, p.1 = x r} := by
  obtain ⟨k, rfl⟩ := hc
  set D := Canon.PlanarMatching.leftBend (Canon.PlanarMatching.id k) with hD
  have hn : (0 : ℝ) ≤ ((k + k : ℕ) : ℝ) := Nat.cast_nonneg _
  have h₁ := hasWeb_lines (lo := a) (hi := 23) hx.injective ha.2 fun v hv e => by
    rcases eq_or_eq_neg_of_abs_eq e with e | e <;> linarith [hv.1, hv.2, ha.1]
  have h₂ := hasWeb_lines (lo := 23) (hi := 25) hx.injective (by norm_num) fun v hv e => by
    rcases eq_or_eq_neg_of_abs_eq e with e | e <;> linarith [hv.1, hv.2]
  have h₃ : HasWeb (range x) ∅ 25 (25 + (5 * ((k + k : ℕ) : ℝ) + 4))
      ((fun p : ℝ × ℝ => (p.1, 25 + p.2)) '' capSet x 1 0 (rowMap D)) := by
    have := hasWeb_caps hx D (g := fun v => 25 + v) (u := 0) (contDiff_const.add contDiff_id)
      (fun v => by simp) (by norm_num) (fun v hv e => by
        rcases eq_or_eq_neg_of_abs_eq e with e | e <;> linarith [hv.1, hv.2])
    simpa only [mul_zero, add_zero] using this
  refine ⟨_, _, by linarith, (h₁.stack h₂ ha.2 (by norm_num)).stack h₃ (by linarith [ha.2])
    (by linarith), ?_⟩
  ext p
  constructor
  · rintro ⟨(⟨⟨p1, -⟩, hr⟩ | ⟨⟨p1, -⟩, hr⟩) | hp, hp'⟩
    · exact ⟨⟨p1, hp'⟩, hr⟩
    · exact ⟨⟨ha.2.le.trans p1, hp'⟩, hr⟩
    · have hp' : p.2 ≤ 24 := hp'
      linarith [(h₃.snd_mem (by linarith) hp).1]
  · rintro ⟨⟨p1, p2⟩, hr⟩
    refine ⟨.inl ?_, p2⟩
    rcases le_total p.2 23 with h | h
    exacts [.inl ⟨⟨p1, h⟩, hr⟩, .inr ⟨⟨h, p2.trans (by norm_num)⟩, hr⟩]

/-- Lines of an even number under a level, closed by caps below the strip. -/
theorem exists_web_below {c : ℕ} (hc : Even c) {x : Fin c → ℝ} (hx : StrictMono x) {a : ℝ}
    (ha : a ∈ Ioo (-23 : ℝ) 24) :
    ∃ bot U, bot ≤ -25 ∧ HasWeb ∅ (range x) bot a U ∧
      U ∩ {p | -24 ≤ p.2} = {p | p.2 ∈ Icc (-24) a ∧ ∃ r, p.1 = x r} := by
  obtain ⟨top, U, htop, h, hU⟩ :=
    exists_web_above hc hx (a := -a) ⟨by linarith [ha.2], by linarith [ha.1]⟩
  have h' := h.mirror (by linarith [ha.1]) 0 fun v _ e => by rwa [zero_sub, abs_neg] at e
  rw [zero_sub, zero_sub, neg_neg] at h'
  refine ⟨-top, _, by linarith, h', ?_⟩
  ext p
  have hp : p ∈ Canon.BHMVPlanar.mirror 0 '' U ↔ (p.1, -p.2) ∈ U := by
    constructor
    · rintro ⟨q, hq, rfl⟩; simpa [Canon.BHMVPlanar.mirror] using hq
    · intro hq; exact ⟨_, hq, by simp [Canon.BHMVPlanar.mirror]⟩
  have := Set.ext_iff.1 hU (p.1, -p.2)
  simp only [mem_inter_iff, mem_ofPred_eq, mem_Icc, hp] at this ⊢
  constructor
  · rintro ⟨h₁, h₂⟩
    obtain ⟨⟨e₁, e₂⟩, e₃⟩ := this.1 ⟨h₁, by linarith⟩
    exact ⟨⟨h₂, by linarith⟩, e₃⟩
  · rintro ⟨⟨h₁, h₂⟩, h₃⟩
    exact ⟨(this.2 ⟨⟨by linarith, by linarith⟩, h₃⟩).1, h₁⟩

/-! ### The strands of a petal -/

/-- The strands of a petal make a web over the lower cut, lower than three halves. -/
theorem exists_web_strands (e : ℕ) :
    ∃ top, top ∈ Ioo (4 / 5 : ℝ) (3 / 2) ∧
      HasWeb (range (petalRow ![e])) ∅ (-(4 / 5)) top (⋃ i, petalStrand ![e] 0 i) := by
  obtain ⟨hψ, hψ', -, h1, -, -, -, hN, -⟩ := Canon.BHMVPlanar.petalProfile_spec (petalSize ![e])
  have hm := Canon.BHMVPlanar.strictMono_petalProfile (petalSize ![e])
  have hn : (0 : ℝ) ≤ (petalSize ![e] : ℝ) := Nat.cast_nonneg _
  set top := petalProfile (petalSize ![e]) (5 * (petalSize ![e] : ℕ) + 4)
  have hlt : 4 / 5 < top := h1 ▸ hm (by linarith)
  have hlt' : top < 3 / 2 := hN ▸ hm (by linarith)
  have hx := Canon.BHMVPlanar.strictMono_petalRow (![e] : Fin 1 → ℕ)
  have h₁ := hasWeb_lines (lo := -(4 / 5)) (hi := 4 / 5) hx.injective (by norm_num) fun v hv e => by
    rcases eq_or_eq_neg_of_abs_eq e with e | e <;> linarith [hv.1, hv.2]
  have h₂ := hasWeb_caps hx (petalNest ![e]) hψ hψ' (u := 1 / 6) le_rfl fun v hv e => by
    rw [show (6 : ℝ) * (1 / 6) = 1 by norm_num, h1] at hv
    rcases eq_or_eq_neg_of_abs_eq e with e | e <;> linarith [hv.1, hv.2]
  rw [show (6 : ℝ) * (1 / 6) = 1 by norm_num, h1] at h₂
  refine ⟨top, ⟨hlt, hlt'⟩, ?_⟩
  have e₀ : (⋃ i, petalStrand ![e] 0 i) = ⋃ j, ⋃ i, petalStrand ![e] j i :=
    subset_antisymm (subset_iUnion (fun j => ⋃ i, petalStrand ![e] j i) 0)
      (iUnion_subset fun j => by rw [Subsingleton.elim j 0])
  rw [e₀, ← Canon.BHMVPlanar.iUnion_petalStrand, union_comm]
  convert h₁.stack h₂ (by norm_num) hlt using 2
  · ext p
    simp [and_comm]
  · rfl

/-- Where the strands of a petal are. -/
theorem strands_bounds {e : ℕ} {p : ℝ × ℝ} (hp : p ∈ ⋃ i, petalStrand ![e] 0 i) :
    |p.1 - 3| < 6 / 5 ∧ (21 / 20 < |p.1 - 3| ∨ 21 / 20 ≤ p.2) := by
  obtain ⟨i, hp⟩ := mem_iUnion.1 hp
  have hc : Canon.BHMVPlanar.petalCentre (0 : Fin 1) = 3 := by
    simp [Canon.BHMVPlanar.petalCentre]
  have hL := (Canon.BHMVPlanar.legX_mem ![e] 0 i).1
  have hR := (Canon.BHMVPlanar.legX_mem ![e] 0 i.rev).2
  rw [hc, mem_Ioo] at hL hR
  rcases hp with (⟨e', -⟩ | hp) | ⟨e', -⟩
  · rw [e', abs_of_neg (by linarith)]; exact ⟨by linarith, .inl (by linarith)⟩
  · obtain ⟨h₁, -, h₃, -⟩ := Canon.BHMVPlanar.petalCap_cases hp
    refine ⟨abs_lt.2 ⟨by linarith [h₁.1], by linarith [h₁.2]⟩, ?_⟩
    rcases h₃ with e' | e' | h
    · exact .inl (by rw [e', abs_of_neg (by linarith)]; linarith)
    · exact .inl (by rw [e', abs_of_pos (by linarith)]; linarith)
    · exact .inr h
  · rw [e', abs_of_pos (by linarith)]; exact ⟨by linarith, .inl (by linarith)⟩

/-! ### The arcs pushed below the hole -/

/-- The share of the height over the level `-2` which a point keeps: two thirds over the middle of
the hole, all of it away from the hole. -/
def pushShare (u : ℝ) : ℝ := 2 / 3 + 1 / 3 * smoothTransition (((u - 3) ^ 2 - 49 / 100) / (8 / 25))

/-- The points under the hole pushed down towards the level `-2`. -/
def pushDown (p : ℝ × ℝ) : ℝ × ℝ := (p.1, -2 + (p.2 + 2) * pushShare p.1)

theorem pushShare_mem (u : ℝ) : pushShare u ∈ Icc (2 / 3 : ℝ) 1 := by
  have h₁ := smoothTransition.nonneg (((u - 3) ^ 2 - 49 / 100) / (8 / 25))
  have h₂ := smoothTransition.le_one (((u - 3) ^ 2 - 49 / 100) / (8 / 25))
  simp only [pushShare, mem_Icc]
  constructor <;> linarith

theorem pushShare_eq_one {u : ℝ} (hu : 9 / 10 ≤ |u - 3|) : pushShare u = 1 := by
  rw [pushShare, smoothTransition.one_of_one_le]
  · norm_num
  · rw [le_div_iff₀ (by norm_num), ← sq_abs]
    nlinarith

theorem contDiff_pushShare : ContDiff ℝ ∞ pushShare :=
  contDiff_const.add (contDiff_const.mul (smoothTransition.contDiff.comp (by fun_prop)))

/-- A point between the levels `-2` and `-4/5` is pushed clear of the hole. -/
theorem pushDown_clear {p : ℝ × ℝ} (hp : p.2 ∈ Icc (-2 : ℝ) (-(4 / 5))) :
    (pushDown p).2 ≤ -(4 / 5) ∧ 1 + 1 / 20 < ((pushDown p).1 - 3) ^ 2 + (pushDown p).2 ^ 2 := by
  obtain ⟨s₀, s₁⟩ := pushShare_mem p.1
  have hle : -2 + (p.2 + 2) * pushShare p.1 ≤ -(4 / 5) := by nlinarith [hp.1, hp.2]
  refine ⟨hle, ?_⟩
  simp only [pushDown]
  rcases le_or_gt ((p.1 - 3) ^ 2) (49 / 100) with h | h
  · have e : pushShare p.1 = 2 / 3 := by
      rw [pushShare, smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
        (by norm_num))]
      norm_num
    rw [e]
    nlinarith [hp.2, sq_nonneg (p.1 - 3)]
  · nlinarith

/-- Arcs from the lines to the legs stay arcs when pushed down. -/
theorem pushDown_isArcSystem {a b : ℕ} {x : Fin a → ℝ} {y : Fin b → ℝ} {c w : ℝ}
    {D : PlanarMatching a b} {γ : Fin a ⊕ Fin b → ℝ → ℝ × ℝ}
    (h : IsArcSystem x y (-2) (-(4 / 5)) c w D γ) (hy : ∀ j, 9 / 10 ≤ |y j - 3|) :
    IsArcSystem x y (-2) (-(4 / 5)) c w D fun z t => pushDown (γ z t) := by
  have hs : ∀ u, 0 < pushShare u := fun u => lt_of_lt_of_le (by norm_num) (pushShare_mem u).1
  have hinj : Injective pushDown := fun p q e => by
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    simp only [pushDown] at e₁ e₂
    rw [e₁] at e₂
    exact Prod.ext e₁ (by simpa [(hs q.1).ne'] using e₂)
  have hcont : ContDiff ℝ ∞ pushDown :=
    contDiff_fst.prodMk (contDiff_const.add
      ((contDiff_snd.add contDiff_const).mul (contDiff_pushShare.comp contDiff_fst)))
  refine ⟨fun z => hcont.comp (h.contDiff z), fun z t e => h.deriv_ne_zero z t ?_, fun z => ?_,
    fun z t => congrArg pushDown (h.apply_partner z t), fun z t ht => h.upright z t ht,
    ⟨fun i s hs' t ht hst => ?_, fun j s hs' t ht hst => ?_⟩, fun z t => h.abs_fst_lt z t,
    fun z t ht => ?_, fun z z' s t hs' ht e => h.eq_or_eq z z' s t hs' ht (hinj e)⟩
  · have hd := ((h.contDiff z).differentiable (by simp) t).hasDerivAt
    have hk := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd
    have hl := ((((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd).add_const 2).mul
      ((contDiff_pushShare.differentiable (by simp) _).hasDerivAt.comp t hk)).const_add (-2)
    have e' := (hk.prodMk hl).deriv.symm.trans e
    simp only [ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Prod.ext_iff,
      Prod.fst_zero, Prod.snd_zero] at e'
    obtain ⟨e₁, e₂⟩ := e'
    rw [e₁, mul_zero, mul_zero, add_zero, mul_eq_zero] at e₂
    exact Prod.ext e₁ (e₂.resolve_right (hs _).ne')
  · rcases z with i | j <;> simp only [pushDown, h.apply_zero, Canon.Skein.stripEnd, Sum.elim_inl,
      Sum.elim_inr] <;> refine Prod.ext rfl ?_
    · simp
    · simp [pushShare_eq_one (hy j)]
  · simp only [pushDown, h.upright _ _ hs', h.upright _ _ ht]
    have := h.strict.1 i hs' ht hst
    simp only at this
    nlinarith [hs (Canon.Skein.stripEnd x y (-2) (-(4 / 5)) (.inl i)).1]
  · simp only [pushDown, h.upright _ _ hs', h.upright _ _ ht]
    have := h.strict.2 j hs' ht hst
    simp only at this
    nlinarith [hs (Canon.Skein.stripEnd x y (-2) (-(4 / 5)) (.inr j)).1]
  · obtain ⟨h₁, h₂⟩ := h.mem_strip z t ht
    obtain ⟨-, s₁⟩ := pushShare_mem (γ z t).1
    simp only [pushDown, mem_Ioo]
    constructor <;> nlinarith [hs (γ z t).1]

/-! ### The places of the lines -/

theorem strandPlace_zero (c : ℕ) (r : Fin c) :
    strandPlace c r 0 = 3 + 3 / 2 * Skein.cableCentre c r := by
  simp [strandPlace, Skein.cableStrand]

theorem strandPlace_spec (c : ℕ) :
    StrictMono (fun r => strandPlace c r 0) ∧ ∀ r, |strandPlace c r 0 - 3| < 3 / 2 := by
  simp only [strandPlace_zero]
  exact Canon.BHMVPlanar.strictMono_line_and_abs_lt (lam := 3 / 2) ⟨by norm_num, le_rfl⟩ c

theorem strandLines_zero (V : Set ℝ) : strandLines 0 V = ∅ := by
  ext p
  simp [strandLines]

/-! ### The lollipops -/

/-- The legs of a petal are beside the hole. -/
theorem lt_abs_petalRow_sub (e : ℕ) (r : Fin (petalSize ![e])) :
    21 / 20 < |petalRow ![e] r - 3| := by
  obtain ⟨j, s, i, rfl⟩ := Canon.PlanarMatching.exists_petalPlace ![e] r
  have hm := Canon.BHMVPlanar.legX_mem ![e] j i
  have hj : Canon.BHMVPlanar.petalCentre j = 3 := by
    simp [Canon.BHMVPlanar.petalCentre, Subsingleton.elim j 0]
  simp only [hj, mem_Ioo] at hm
  rw [Canon.BHMVPlanar.petalRow_place]
  cases s
  · exact lt_abs.2 (.inr (by linarith [hm.1.2]))
  · exact lt_abs.2 (.inl (by linarith [hm.2.1]))

/-- Every matching of the lines with the legs of a petal is drawn by smooth arcs clear of the
hole. -/
theorem exists_clearArcs (e c : ℕ) (P : PlanarMatching c (petalSize ![e])) : ∃ γ,
    IsArcSystem (fun r => 3 + 3 / 2 * Skein.cableCentre c r) (petalRow ![e]) (-2) (-(4 / 5)) 3
        (3 / 2) P γ ∧
      ∀ z, ∀ t ∈ Icc (0 : ℝ) 1, 1 + 1 / 20 < ((γ z t).1 - 3) ^ 2 + (γ z t).2 ^ 2 := by
  obtain ⟨γ, hγ⟩ := Canon.BHMVPlanar.exists_lowerArcs (lam := 3 / 2) ⟨by norm_num, le_rfl⟩ e c P
  exact ⟨_, pushDown_isArcSystem hγ fun r => le_trans (by norm_num) (lt_abs_petalRow_sub e r).le,
    fun z t ht => (pushDown_clear ((hγ.isPlanarTangle (by norm_num)).level_mem
      (mem_iUnion.2 ⟨z, mem_image_of_mem _ ht⟩))).2⟩

/-- A web under the legs of a petal, clear of the hole, makes with the strands of the petal and the
lines below it the track of a flat picture, clear of the hole too. -/
theorem exists_lowerTrack {e c : ℕ} (hc : Even c) {T : Set (ℝ × ℝ)}
    (hT : HasWeb (range fun r => strandPlace c r 0) (range (petalRow ![e])) (-2) (-(4 / 5)) T)
    (hclear : ∀ z ∈ T, |z.1 - 3| < 3 / 2 ∧ 1 + 1 / 20 < (z.1 - 3) ^ 2 + z.2 ^ 2) :
    (∀ z ∈ lowerSet e c T, z.2 < 3 / 2 ∧ 1 + 1 / 20 < (z.1 - 3) ^ 2 + z.2 ^ 2) ∧
      ∃ (ι : Type) (_ : Finite ι) (succ : Equiv.Perm ι) (δ : ι → ℝ → ℝ × ℝ),
        IsPictureTrack c 0 (lowerSet e c T) succ δ := by
  have hlev : ∀ z ∈ T, z.2 ∈ Icc (-2 : ℝ) (-(4 / 5)) := fun z hz => hT.snd_mem (by norm_num) hz
  obtain ⟨top, ⟨htop, htop'⟩, hstr⟩ := exists_web_strands e
  refine ⟨?_, ?_⟩
  · rintro z ((hz | hz) | ⟨⟨h₁, h₂⟩, -⟩)
    · exact ⟨(hlev z hz).2.trans_lt (by norm_num), (hclear z hz).2⟩
    · refine ⟨(hstr.snd_mem (by linarith) hz).2.trans_lt htop', ?_⟩
      rcases (strands_bounds hz).2 with h | h
      · have := sq_abs (z.1 - 3)
        nlinarith [sq_nonneg z.2]
      · nlinarith [sq_nonneg (z.1 - 3)]
    · exact ⟨by linarith, by nlinarith [sq_nonneg (z.1 - 3)]⟩
  obtain ⟨bot, U, hbot, hU, hUeq⟩ := exists_web_below hc (strandPlace_spec c).1 (a := -2)
    (by norm_num)
  have hall := (hU.stack hT (by linarith) (by norm_num)).stack hstr (by linarith) (by linarith)
  have hlines : U ∩ {p | -24 ≤ p.2} = strandLines c (Icc (-24) (-2)) := hUeq
  refine hall.exists_isPictureTrack ?_ ?_ ?_ ?_
  · ext p
    constructor
    · rintro ⟨(hp | hp) | hp, hreg⟩
      exacts [.inr (hlines ▸ ⟨hp, hreg.1⟩), .inl (.inl hp), .inl (.inr hp)]
    · rintro ((hp | hp) | hp)
      · exact ⟨.inl (.inr hp), by linarith [(hlev p hp).1], by linarith [(hlev p hp).2]⟩
      · exact ⟨.inr hp, by linarith [(hstr.snd_mem (by linarith) hp).1],
          by linarith [(hstr.snd_mem (by linarith) hp).2]⟩
      · exact ⟨.inl (.inl (hlines.symm ▸ hp : p ∈ U ∩ _).1), hp.1.1, by linarith [hp.1.2]⟩
  · rintro z ((hz | hz) | ⟨-, r, hr⟩)
    · exact (hclear z hz).1
    · exact (strands_bounds hz).1.trans (by norm_num)
    · rw [hr]; exact (strandPlace_spec c).2 r
  · ext p
    constructor
    · rintro ⟨(hp | hp) | hp, h⟩ <;> simp only [mem_ofPred_eq] at h
      · linarith [(hlev p hp).1]
      · linarith [(hstr.snd_mem (by linarith) hp).1]
      · exact ⟨⟨hp.1.1, h⟩, hp.2⟩
    · rintro ⟨⟨h₁, h₂⟩, hr⟩
      exact ⟨.inr ⟨⟨h₁, h₂.trans (by norm_num)⟩, hr⟩, h₂⟩
  · rw [strandLines_zero, eq_empty_iff_forall_notMem]
    rintro p ⟨(hp | hp) | hp, h⟩ <;> simp only [mem_ofPred_eq] at h
    · linarith [(hlev p hp).2]
    · linarith [(hstr.snd_mem (by linarith) hp).2]
    · linarith [hp.1.2]

/-- **Lollipops below the hole**: tangles at the legs of a petal, clear of the hole, which make
with the strands of the petal and the lines below them tracks of flat pictures. -/
theorem exists_lowerTangles : ∃ T : ∀ e c, PlanarMatching c (petalSize ![e]) → Set (ℝ × ℝ),
    ∀ e c (P : PlanarMatching c (petalSize ![e])),
      IsPlanarTangle (fun r => 3 + 3 / 2 * Skein.cableCentre c r) (petalRow ![e]) (-2) (-(4 / 5))
        (T e c P) P 0 ∧
      (∀ z ∈ T e c P, |z.1 - 3| < 3 / 2) ∧
      (∀ z ∈ lowerSet e c (T e c P), z.2 < 3 / 2 ∧ 1 + 1 / 20 < (z.1 - 3) ^ 2 + z.2 ^ 2) ∧
      ∃ (ι : Type) (_ : Finite ι) (succ : Equiv.Perm ι) (δ : ι → ℝ → ℝ × ℝ),
        IsPictureTrack c 0 (lowerSet e c (T e c P)) succ δ := by
  choose γ hγ hclear using exists_clearArcs
  have h : ∀ e c P, ∀ z ∈ ⋃ w, γ e c P w '' Icc 0 1,
      |z.1 - 3| < 3 / 2 ∧ 1 + 1 / 20 < (z.1 - 3) ^ 2 + z.2 ^ 2 := fun e c P z hz => by
    obtain ⟨w, t, ht, rfl⟩ := mem_iUnion.1 hz
    exact ⟨(hγ e c P).abs_fst_lt w t, hclear e c P w t ht⟩
  refine ⟨_, fun e c P => ⟨(hγ e c P).isPlanarTangle (by norm_num), fun z hz => (h e c P z hz).1,
    exists_lowerTrack ?_ ?_ (h e c P)⟩⟩
  · have := Canon.TL.even_add_of_planarMatching P
    simpa [petalSize, Nat.even_add, parity_simps] using this
  · simpa only [strandPlace_zero] using hasWeb_arcs (hγ e c P) (by norm_num) fun v hv e => by
      rcases eq_or_eq_neg_of_abs_eq e with e | e <;> linarith [hv.1, hv.2]

/-- **Lollipops above the hole**: tangles at the legs of a petal turned upside down which make
with its strands and the lines above them tracks of flat pictures. -/
theorem exists_upperTangles : ∃ T : ∀ e c, PlanarMatching (petalSize ![e]) c → Set (ℝ × ℝ),
    ∀ e c (R : PlanarMatching (petalSize ![e]) c),
      IsPlanarTangle (petalRow ![e]) (fun r => 3 + 3 / 2 * Skein.cableCentre c r)
        (netHeight 1 + 4 / 5) 9 (T e c R) R 0 ∧
      (∀ z ∈ T e c R, |z.1 - 3| < 3 / 2) ∧
      (∀ z ∈ upperSet e c (T e c R), 11 / 2 < z.2) ∧
      ∃ (ι : Type) (_ : Finite ι) (succ : Equiv.Perm ι) (δ : ι → ℝ → ℝ × ℝ),
        IsPictureTrack 0 c (upperSet e c (T e c R)) succ δ := by
  have hex := fun e c (R : PlanarMatching (petalSize ![e]) c) =>
    Canon.BHMVPlanar.exists_upperArcs (lam := 3 / 2) ⟨by norm_num, le_rfl⟩ e c R
  choose γ hγ using hex
  refine ⟨fun e c R => ⋃ z, γ e c R z '' Icc 0 1, fun e c R => ?_⟩
  have hH : netHeight 1 = 7 := by norm_num [netHeight]
  have hc : Even c := by
    have := Canon.TL.even_add_of_planarMatching R
    simpa [petalSize, Nat.even_add, parity_simps] using this
  have hmid := hasWeb_arcs (hγ e c R) (by rw [hH]; norm_num) fun v hv e => by
    rw [hH] at hv
    rcases eq_or_eq_neg_of_abs_eq e with e | e <;> linarith [hv.1, hv.2]
  set T : Set (ℝ × ℝ) := ⋃ z, γ e c R z '' Icc 0 1 with hT
  have hTwin : ∀ z ∈ T, |z.1 - 3| < 3 / 2 := fun z hz => by
    obtain ⟨w, t, -, rfl⟩ := mem_iUnion.1 hz
    exact (hγ e c R).abs_fst_lt w t
  have hTlev : ∀ z ∈ T, z.2 ∈ Icc (39 / 5 : ℝ) 9 := fun z hz => by
    have := hmid.snd_mem (by rw [hH]; norm_num) hz
    rw [hH] at this
    norm_num at this ⊢
    exact this
  obtain ⟨top, ⟨htop, htop'⟩, hstr⟩ := exists_web_strands e
  have hupper := hstr.mirror (by linarith) (netHeight 1) fun v hv e => by
    rw [hH] at e
    rcases eq_or_eq_neg_of_abs_eq e with e | e <;> linarith [hv.1, hv.2]
  rw [sub_neg_eq_add] at hupper
  set S₀ := Canon.BHMVPlanar.mirror (netHeight 1) '' ⋃ i, petalStrand ![e] 0 i with hS₀
  have hS₀lev : ∀ z ∈ S₀, z.2 ∈ Icc (7 - top) (39 / 5) := fun z hz => by
    have := hupper.snd_mem (by rw [hH]; linarith) hz
    rw [hH] at this
    norm_num at this ⊢
    exact this
  refine ⟨(hγ e c R).isPlanarTangle (by rw [hH]; norm_num), hTwin, ?_, ?_⟩
  · rintro z ((hz | hz) | ⟨⟨h₁, -⟩, -⟩)
    · linarith [(hTlev z hz).1]
    · linarith [(hS₀lev z hz).1]
    · linarith
  obtain ⟨hi, U, hhi, hU, hUeq⟩ := exists_web_above hc (strandPlace_spec c).1 (a := 9)
    (by norm_num)
  simp only [← strandPlace_zero] at hmid
  have hall := (hupper.stack hmid (by rw [hH]; linarith) (by rw [hH]; norm_num)).stack hU
    (by rw [hH]; linarith) (by linarith)
  have hlines : U ∩ {p | p.2 ≤ 24} = strandLines c (Icc 9 24) := hUeq
  refine hall.exists_isPictureTrack ?_ ?_ ?_ ?_
  · ext p
    constructor
    · rintro ⟨(hp | hp) | hp, hreg⟩
      exacts [.inl (.inr hp), .inl (.inl hp), .inr (hlines ▸ ⟨hp, hreg.2⟩)]
    · rintro ((hp | hp) | hp)
      · exact ⟨.inl (.inr hp), by linarith [(hTlev p hp).1], by linarith [(hTlev p hp).2]⟩
      · exact ⟨.inl (.inl hp), by linarith [(hS₀lev p hp).1], by linarith [(hS₀lev p hp).2]⟩
      · exact ⟨.inr (hlines.symm ▸ hp : p ∈ U ∩ _).1, by linarith [hp.1.1], hp.1.2⟩
  · rintro z ((hz | ⟨q, hq, rfl⟩) | ⟨-, r, hr⟩)
    · exact hTwin z hz
    · exact (strands_bounds hq).1.trans (by norm_num)
    · rw [hr]; exact (strandPlace_spec c).2 r
  · rw [strandLines_zero, eq_empty_iff_forall_notMem]
    rintro p ⟨(hp | hp) | hp, h⟩ <;> simp only [mem_ofPred_eq] at h
    · linarith [(hTlev p hp).1]
    · linarith [(hS₀lev p hp).1]
    · linarith [hp.1.1]
  · ext p
    constructor
    · rintro ⟨(hp | hp) | hp, h⟩ <;> simp only [mem_ofPred_eq] at h
      · linarith [(hTlev p hp).2]
      · linarith [(hS₀lev p hp).2]
      · exact ⟨⟨h, hp.1.2⟩, hp.2⟩
    · rintro ⟨⟨h₁, h₂⟩, hr⟩
      exact ⟨.inr ⟨⟨le_trans (by norm_num) h₁, h₂⟩, hr⟩, h₁⟩

/-! ### The sticks -/

/-- A cap alone in a column with straight lines beside it and arcs above make a web of the strip
over the middle three quarters. -/
theorem hasWeb_stickArcs {n : ℕ} {k : Fin (n + 1)} {D : PlanarMatching n (n + 2)}
    {K : Fin 2 ⊕ Fin 0 → ℝ → ℝ × ℝ} {γ : Fin n ⊕ Fin (n + 2) → ℝ → ℝ × ℝ} {c w : ℝ}
    (hK : IsArcSystem (fun s => stripRow (fun r => 3 + 3 / 2 * Skein.cableCentre (n + 2) r)
      (Canon.PlanarMatching.skipEquiv k (.inl s))) Fin.elim0 (-1) (-(1 / 4)) c w
      Canon.PlanarMatching.cap K)
    (hγ : IsArcSystem (fun j => stripRow (fun r => 3 + 3 / 2 * Skein.cableCentre (n + 2) r)
      (Canon.PlanarMatching.skipEquiv k (.inr j)))
      (stripRow fun r => 3 + 3 / 2 * Skein.cableCentre (n + 2) r) (-(1 / 4)) 1 0 (3 / 4) D γ)
    (hcol : (⋃ z, K z '' Icc 0 1) ⊆
      {p | p.2 < -(1 / 4) ∧ p.1 ∈ interior (stickColumn (3 / 2) k)}) :
    let W := ((⋃ z, K z '' Icc 0 1) ∪ ⋃ j, graphPiece (fun _ =>
        stripRow (fun r => 3 + 3 / 2 * Skein.cableCentre (n + 2) r)
          (Canon.PlanarMatching.skipEquiv k (.inr j))) (-1) (-(1 / 4))) ∪ ⋃ z, γ z '' Icc 0 1
    HasWeb (range (stripRow fun r => 3 + 3 / 2 * Skein.cableCentre (n + 2) r))
        (range (stripRow fun r => 3 + 3 / 2 * Skein.cableCentre (n + 2) r)) (-1) 1 W ∧
      ∀ p ∈ W, |p.1| < 3 / 4 := by
  intro W
  set x := stripRow fun r => 3 + 3 / 2 * Skein.cableCentre (n + 2) r with hx
  set e := Canon.PlanarMatching.skipEquiv k
  obtain ⟨hmono, hwin⟩ :=
    Canon.BHMVPlanar.strictMono_line_and_abs_lt (lam := 3 / 2) ⟨by norm_num, le_rfl⟩ (n + 2)
  have hxm : StrictMono x := fun r r' h => by
    simp only [hx, stripRow]
    linarith [hmono h]
  have hxw : ∀ r, |x r| < 3 / 4 := fun r => by
    have := hwin r
    simp only [hx, stripRow, add_sub_cancel_left, abs_div, abs_two] at this ⊢
    linarith
  have hfar : ∀ v ∈ Icc (-1 : ℝ) 1, |v| ≠ 24 := fun v hv e => by
    linarith [abs_le.2 ⟨hv.1, hv.2⟩]
  have hlines : (⋃ j, graphPiece (fun _ => x (e (.inr j))) (-1) (-(1 / 4))) =
      {p | p.2 ∈ Icc (-1) (-(1 / 4)) ∧ ∃ j, p.1 = x (e (.inr j))} := by
    ext p
    simp [Canon.Skein.mem_graphPiece]
  have hout : ∀ j, x (e (.inr j)) ∉ stickColumn (3 / 2) k := fun j => by
    have : x (e (.inr j)) = 3 / 2 * Skein.cableCentre (n + 2) (e (.inr j)) / 2 := by
      simp [hx, stripRow]
    rw [this]
    refine fun hin => Canon.BHMVPlanar.notMem_stickShare (lam := 3 / 2) (by norm_num) k
      (r := e (.inr j)) ⟨fun h => ?_, fun h => ?_⟩ (Icc_subset_Icc ?_ ?_ hin)
    rotate_right 2
    iterate 2
      simp only [Skein.cableStrand]
      gcongr
      norm_num
    all_goals
      have := congrArg Fin.val h
      simp only [e, Canon.PlanarMatching.skipEquiv_inr, Fin.val_castSucc, Fin.val_succ] at this
      split_ifs at this <;> omega
  have hcap := hasWeb_arcs hK (by norm_num) fun v hv =>
    hfar v ⟨hv.1, hv.2.trans (by norm_num)⟩
  have hside := hasWeb_lines (x := fun j => x (e (.inr j))) (lo := -1) (hi := -(1 / 4))
    (hxm.injective.comp (e.injective.comp Sum.inr_injective)) (by norm_num)
    fun v hv h => absurd h (hfar v ⟨hv.1, hv.2.trans (by norm_num)⟩)
  have hd : Disjoint (⋃ z, K z '' Icc 0 1)
      {p : ℝ × ℝ | p.2 ∈ Icc (-1) (-(1 / 4)) ∧ ∃ j, p.1 = x (e (.inr j))} :=
    Set.disjoint_left.2 fun p hp ⟨_, j, hj⟩ => hout j (hj ▸ interior_subset (hcol hp).2)
  have hup := hasWeb_arcs hγ (by norm_num) fun v hv => hfar v ⟨by linarith [hv.1], hv.2⟩
  have hlow := hcap.beside hside hd
  have e₁ : range (fun s => x (e (.inl s))) ∪ range (fun j => x (e (.inr j))) = range x := by
    rw [← Sum.elim_range, ← e.surjective.range_comp x]
    congr 1
    funext z
    rcases z with s | j <;> rfl
  rw [e₁, range_eq_empty (Fin.elim0 : Fin 0 → ℝ), empty_union] at hlow
  refine ⟨?_, ?_⟩
  · show HasWeb _ _ _ _ (((⋃ z, K z '' Icc 0 1) ∪
      ⋃ j, graphPiece (fun _ => x (e (.inr j))) (-1) (-(1 / 4))) ∪ ⋃ z, γ z '' Icc 0 1)
    rw [hlines]
    exact hlow.stack hup (by norm_num) (by norm_num)
  · rintro p ((hp | hp) | hp)
    · obtain ⟨h₁, h₂⟩ := interior_subset (hcol hp).2
      have hN : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
      have hk : (k : ℝ) + 2 ≤ ((n + 2 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : (k : ℕ) + 2 ≤ n + 2)
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      simp only [Skein.cableStrand, Skein.cableCentre, Fin.val_castSucc, Fin.val_succ] at h₁ h₂
      push_cast at h₁ h₂ hN hk
      field_simp at h₁ h₂
      rw [abs_lt]
      constructor <;> nlinarith
    · rw [hlines] at hp
      obtain ⟨-, j, hj⟩ := hp
      rw [hj]; exact hxw _
    · obtain ⟨z, t, -, rfl⟩ := mem_iUnion.1 hp
      simpa using hγ.abs_fst_lt z t

/-- **Sticks**: a web of the strip round the hole with the lines of an even cable at both sides
makes with the lines to the edges a track of a flat picture. -/
theorem exists_stickTrack {c : ℕ} (hc : Even c) {W : Set (ℝ × ℝ)}
    (hW : HasWeb (range (stripRow fun r => 3 + 3 / 2 * Skein.cableCentre c r))
      (range (stripRow fun r => 3 + 3 / 2 * Skein.cableCentre c r)) (-1) 1 W)
    (hwin : ∀ p ∈ W, |p.1| < 3 / 4) :
    ∃ (ι : Type) (_ : Finite ι) (succ : Equiv.Perm ι) (δ : ι → ℝ → ℝ × ℝ),
      IsPictureTrack c c (stickSet c W) succ δ := by
  have hd : ∀ v : ℝ, deriv (fun w => 7 / 2 + 11 / 2 * w) v = 11 / 2 := fun v => by simp
  have hmid := hW.image (by norm_num) (α := 2) (β := 3) (ψ := fun w => 7 / 2 + 11 / 2 * w)
    (lo' := -2) (hi' := 9) two_ne_zero (contDiff_const.add (contDiff_const.mul contDiff_id))
    (fun v => by rw [hd]; norm_num) (by norm_num) (by norm_num) fun v hv e => by
      rcases eq_or_eq_neg_of_abs_eq e with e | e <;> linarith [hv.1, hv.2]
  have hrow : (fun u => 2 * u + 3) '' range (stripRow fun r => 3 + 3 / 2 * Skein.cableCentre c r) =
      range fun r => strandPlace c r 0 := by
    rw [← range_comp]
    congr 1
    funext r
    simp [stripRow, strandPlace_zero]
    ring
  have hF : (fun p : ℝ × ℝ => (2 * p.1 + 3, 7 / 2 + 11 / 2 * p.2)) = sectorMap :=
    funext fun p => Prod.ext (add_comm _ _) rfl
  rw [hrow, hF] at hmid
  have hlev : ∀ z ∈ sectorMap '' W, z.2 ∈ Icc (-2 : ℝ) 9 := fun z hz =>
    hmid.snd_mem (by norm_num) hz
  obtain ⟨bot, U, hbot, hU, hUeq⟩ := exists_web_below hc (strandPlace_spec c).1 (a := -2)
    (by norm_num)
  obtain ⟨top, U', htop, hU', hUeq'⟩ := exists_web_above hc (strandPlace_spec c).1 (a := 9)
    (by norm_num)
  have hall := (hU.stack hmid (by linarith) (by norm_num)).stack hU' (by linarith) (by linarith)
  have hlines : U ∩ {p | -24 ≤ p.2} = strandLines c (Icc (-24) (-2)) := hUeq
  have hlines' : U' ∩ {p | p.2 ≤ 24} = strandLines c (Icc 9 24) := hUeq'
  refine hall.exists_isPictureTrack ?_ ?_ ?_ ?_
  · ext p
    constructor
    · rintro ⟨(hp | hp) | hp, hreg⟩
      exacts [.inl (.inr (hlines ▸ ⟨hp, hreg.1⟩)), .inl (.inl hp), .inr (hlines' ▸ ⟨hp, hreg.2⟩)]
    · rintro ((hp | hp) | hp)
      · exact ⟨.inl (.inr hp), by linarith [(hlev p hp).1], by linarith [(hlev p hp).2]⟩
      · exact ⟨.inl (.inl (hlines.symm ▸ hp : p ∈ U ∩ _).1), hp.1.1, by linarith [hp.1.2]⟩
      · exact ⟨.inr (hlines'.symm ▸ hp : p ∈ U' ∩ _).1, by linarith [hp.1.1], hp.1.2⟩
  · rintro z ((⟨q, hq, rfl⟩ | ⟨-, r, hr⟩) | ⟨-, r, hr⟩)
    · have := hwin q hq
      simp only [sectorMap, add_sub_cancel_left, abs_mul, abs_two]
      linarith
    all_goals rw [hr]; exact (strandPlace_spec c).2 r
  · ext p
    constructor
    · rintro ⟨(hp | hp) | hp, h⟩ <;> simp only [mem_ofPred_eq] at h
      · linarith [(hlev p hp).1]
      · exact ⟨⟨hp.1.1, h⟩, hp.2⟩
      · linarith [hp.1.1]
    · rintro ⟨⟨h₁, h₂⟩, hr⟩
      exact ⟨.inl (.inr ⟨⟨h₁, h₂.trans (by norm_num)⟩, hr⟩), h₂⟩
  · ext p
    constructor
    · rintro ⟨(hp | hp) | hp, h⟩ <;> simp only [mem_ofPred_eq] at h
      · linarith [(hlev p hp).2]
      · linarith [hp.1.2]
      · exact ⟨⟨h, hp.1.2⟩, hp.2⟩
    · rintro ⟨⟨h₁, h₂⟩, hr⟩
      exact ⟨.inr ⟨⟨le_trans (by norm_num) h₁, h₂⟩, hr⟩, h₁⟩

end GilmerMasbaum

end
