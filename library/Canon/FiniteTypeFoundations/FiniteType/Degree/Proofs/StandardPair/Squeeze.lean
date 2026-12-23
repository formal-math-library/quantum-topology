/-
The region of the flat Y-clasper squeezed into the standard handlebody.
-/
import Canon.FiniteTypeFoundations.FiniteType.Degree.Proofs.StandardPair.HolePush
import Canon.FiniteTypeFoundations.FiniteType.Degree.Proofs.StandardPair.Placement

/-!
# The squeeze into the placed handlebody

Space less the three lines through the holes is embedded, preserving orientation, in the image of
the interior of the placed handlebody, fixing the open set round the six solid tori of the flat
Y-clasper.  The plane is squeezed into the hexagon with the three filled windows, then the three
holes of the windows are pushed open.

## Main results

* `FiniteTypeFoundations.exists_handlebodySqueeze`.
-/

open Set Metric Clasper
open scoped Manifold ContDiff Topology

noncomputable section

namespace FiniteTypeFoundations

/-- A point seen from slot `k`. -/
def fromSlot (k : Fin 3) (z : ℂ) : ℂ := (starRingEnd ℂ) (slotDir k) * z

theorem continuous_fromSlot (k : Fin 3) : Continuous (fromSlot k) :=
  continuous_const.mul continuous_id

theorem slotDir_mul_fromSlot (k : Fin 3) (z : ℂ) : slotDir k * fromSlot k z = z := by
  rw [fromSlot, ← mul_assoc, slotDir_mul_conj, one_mul]

theorem fromSlot_slotDir_mul (k : Fin 3) (z : ℂ) : fromSlot k (slotDir k * z) = z := by
  rw [fromSlot, ← mul_assoc, mul_comm _ (slotDir k), slotDir_mul_conj, one_mul]

theorem fromSlot_smul (k : Fin 3) (s : ℝ) (z : ℂ) : fromSlot k (s • z) = s • fromSlot k z :=
  mul_smul_comm s _ z

/-- The real part from another slot. -/
theorem abs_re_fromSlot_add_le {j k : Fin 3} (h : j ≠ k) (z : ℂ) :
    |(fromSlot j z).re + (fromSlot k z).re / 2| ≤
      Real.sqrt 3 / 2 * |(fromSlot k z).im| := by
  have e : fromSlot j z = (starRingEnd ℂ) (slotDir (j - k)) * fromSlot k z := by
    conv_lhs => rw [fromSlot, show j = k + (j - k) by abel, slotDir_add, map_mul]
    rw [fromSlot]
    ring
  rw [e]
  generalize fromSlot k z = w
  have hjk : j - k ≠ 0 := sub_ne_zero.2 h
  generalize j - k = l at hjk
  have hs : (0 : ℝ) < Real.sqrt 3 / 2 := by positivity
  fin_cases l
  · exact absurd rfl hjk
  all_goals
    simp [slotDir_eq_cases]
    rw [abs_le]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left (le_abs_self w.im) hs.le,
      mul_le_mul_of_nonneg_left (neg_abs_le w.im) hs.le]

/-- The hexagon has one pair of parallel bounds for each slot. -/
theorem mem_hexagon_iff {z : ℂ} : z ∈ hexagon ↔
    ∀ k, -(337 / 80) < (fromSlot k z).re ∧ (fromSlot k z).re < 19 / 4 := by
  have hs : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hs0 : Real.sqrt 3 ≠ 0 := by positivity
  have e : 80 * z.im / Real.sqrt 3 = 80 / 3 * (Real.sqrt 3 * z.im) := by
    rw [div_eq_iff hs0]
    linear_combination (-(80 / 3) * z.im) * hs
  simp [hexagon, hexBound, fromSlot, planeFunctional_apply, Fin.forall_fin_succ, slotDir_eq_cases,
    e]
  constructor <;> intro h <;> refine ⟨?_, ?_, ?_⟩ <;> grind

/-- The height over the feet of a point seen from a slot. -/
def windowZ (w : ℂ) : ℝ := 17 / 100 * (w.re - 19 / 4)

/-- The coordinate along the feet of a point seen from a slot. -/
def windowX (w : ℂ) : ℝ := 40 / 147 / Real.sqrt 3 * w.im

/-- The filled window of slot `k` with its foot strip, of radius `r`. -/
def windowBand (r : ℝ) (k : Fin 3) : Set ℂ :=
  {z | 9 / 2 < (fromSlot k z).re ∧
    windowX (fromSlot k z) ^ 2 + max 0 (windowZ (fromSlot k z)) ^ 2 < r ^ 2}

/-- The hole of the window of slot `k`. -/
def windowHole (k : Fin 3) : Set ℂ :=
  {z | 19 / 4 ≤ (fromSlot k z).re ∧
    windowX (fromSlot k z) ^ 2 + windowZ (fromSlot k z) ^ 2 ≤ (9 / 50) ^ 2}

/-- The centre of the hole of a leaf. -/
def leafHole (k : Fin 3) : ℂ := 26 / 5 * slotDir k

/-- The discs of the six circles cut down to the closed annuli round them. -/
def sixAnnuli : Set ℂ :=
  ⋃ k : Fin 3, {z | |‖z - slotDir k‖ - 2| ≤ 3 / 25} ∪
    {z | |‖z - 21 / 5 * slotDir k‖ - 2| ≤ 3 / 25}

/-- The hexagon with the three filled windows. -/
def filledPlan : Set ℂ := hexagon ∪ ⋃ k, windowBand (13 / 40) k

theorem windowX_sq (w : ℂ) : windowX w ^ 2 = w.im ^ 2 * (1600 / 64827) := by
  rw [windowX, mul_pow, div_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  ring

theorem windowPlane_windowX (w : ℂ) : windowPlane (windowX w) (windowZ w) = w := by
  have : Real.sqrt 3 ≠ 0 := by positivity
  apply Complex.ext <;> simp [windowPlane, windowX, windowZ] <;> field_simp <;> ring

theorem sqrt_three_mul_abs_le {w : ℂ} {b : ℝ} (hb : 0 ≤ b) (h : 3 * w.im ^ 2 ≤ (2 * b) ^ 2) :
    Real.sqrt 3 / 2 * |w.im| ≤ b := by
  refine le_of_pow_le_pow_left₀ two_ne_zero hb ?_
  rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), sq_abs]
  linarith

/-- A point between the foot strip and the centre lies in the hexagon. -/
theorem mem_hexagon_of_strip {z : ℂ} {k : Fin 3} {b : ℝ} (h1 : 0 ≤ (fromSlot k z).re)
    (h2 : (fromSlot k z).re < 19 / 4) (hb : 0 ≤ b)
    (hb' : (fromSlot k z).re / 2 + b < 337 / 80)
    (hi : 3 * (fromSlot k z).im ^ 2 ≤ (2 * b) ^ 2) : z ∈ hexagon := by
  refine mem_hexagon_iff.2 fun j => ?_
  rcases eq_or_ne j k with rfl | hjk
  · exact ⟨by linarith, h2⟩
  have h := abs_le.1 ((abs_re_fromSlot_add_le hjk z).trans (sqrt_three_mul_abs_le hb hi))
  constructor <;> linarith

/-- A point of a band behind the feet lies in the hexagon, as does its shrinking. -/
theorem smul_mem_filledPlan_of_band {z : ℂ} {k : Fin 3} (hz : z ∈ windowBand (13 / 40) k) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : s • z ∈ filledPlan := by
  obtain ⟨hre, hr⟩ := hz
  set w := fromSlot k z
  rw [windowX_sq] at hr
  have hi : w.im ^ 2 ≤ (207 / 100) ^ 2 := by nlinarith [sq_nonneg (max 0 (windowZ w))]
  have hw : fromSlot k (s • z) = s • w := fromSlot_smul k s z
  have hsre : (s • w).re = s * w.re := Complex.smul_re ..
  have hsim : (s • w).im ^ 2 ≤ w.im ^ 2 := by
    rw [Complex.smul_im, smul_eq_mul, mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hs.1 hs.2)
  have hnn : 0 ≤ s * w.re := mul_nonneg hs.1 (by linarith)
  rcases lt_or_ge (s * w.re) (19 / 4) with h | h
  · refine Or.inl (mem_hexagon_of_strip (k := k) (b := 9 / 5) ?_ ?_ (by norm_num) ?_ ?_) <;>
      rw [hw]
    · rw [hsre]; exact hnn
    · rw [hsre]; exact h
    · rw [hsre]; linarith
    · nlinarith
  · refine Or.inr (mem_iUnion.2 ⟨k, ?_, ?_⟩)
    · rw [hw, hsre]; linarith
    · rw [hw, windowX_sq]
      refine lt_of_le_of_lt ?_ hr
      have hmax : max 0 (windowZ (s • w)) ≤ max 0 (windowZ w) := by
        refine max_le_max le_rfl ?_
        unfold windowZ
        rw [hsre]
        nlinarith [hs.2]
      have := pow_le_pow_left₀ (le_max_left _ _) hmax 2
      nlinarith

theorem smul_mem_hexagon {z : ℂ} (hz : z ∈ hexagon) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    s • z ∈ hexagon := by
  rw [mem_hexagon_iff] at hz ⊢
  intro k
  rw [fromSlot_smul, Complex.smul_re, smul_eq_mul]
  obtain ⟨h1, h2⟩ := hz k
  constructor <;> nlinarith [hs.1, hs.2]

theorem isOpen_windowBand (r : ℝ) (k : Fin 3) : IsOpen (windowBand r k) :=
  (isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_fromSlot k))).inter
    (isOpen_lt (show Continuous fun z => windowX (fromSlot k z) ^ 2 +
      max 0 (windowZ (fromSlot k z)) ^ 2 by unfold windowX windowZ fromSlot; fun_prop)
      continuous_const)

theorem isOpen_filledPlan : IsOpen filledPlan := by
  refine IsOpen.union ?_ (isOpen_iUnion fun k => isOpen_windowBand _ k)
  simp only [hexagon, ofPred_forall]
  refine isOpen_iInter_of_finite fun k => isOpen_lt ?_ continuous_const
  exact (hexBound k).continuous_of_finiteDimensional.comp (by fun_prop)

/-- A closed annulus is compact. -/
theorem isCompact_annulus (c : ℂ) : IsCompact {z | |‖z - c‖ - 2| ≤ 3 / 25} :=
  (isCompact_closedBall c 3).of_isClosed_subset (isClosed_le (by fun_prop) continuous_const)
    fun z hz => by
      have h : |‖z - c‖ - 2| ≤ 3 / 25 := hz
      rw [mem_closedBall, dist_eq_norm]
      linarith [(abs_le.1 h).2]

/-- Coordinates of a point of an annulus seen from its slot. -/
theorem annulus_coords {z : ℂ} {k : Fin 3} {c : ℝ}
    (h : |‖z - c * slotDir k‖ - 2| ≤ 3 / 25) :
    ((fromSlot k z).re - c) ^ 2 + (fromSlot k z).im ^ 2 ≤ (53 / 25) ^ 2 ∧
      (47 / 25) ^ 2 ≤ ((fromSlot k z).re - c) ^ 2 + (fromSlot k z).im ^ 2 := by
  have e : ‖z - c * slotDir k‖ = ‖fromSlot k z - c‖ := by
    conv_lhs => rw [← slotDir_mul_fromSlot k z, mul_comm (c : ℂ), ← mul_sub, norm_mul, norm_slotDir,
      one_mul]
  rw [e, abs_le] at h
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (show ‖fromSlot k z - c‖ ≤ 53 / 25 by linarith) 2
  have h2 := pow_le_pow_left₀ (by norm_num) (show (47 / 25 : ℝ) ≤ ‖fromSlot k z - c‖ by linarith) 2
  rw [Complex.sq_norm, Complex.normSq_apply] at h1 h2
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero] at h1 h2
  constructor <;> linarith

/-- The annuli lie in the plan, off the holes and a little more. -/
theorem sixAnnuli_spec {z : ℂ} (hz : z ∈ sixAnnuli) :
    (z ∈ hexagon ∨ ∃ k, z ∈ windowBand (13 / 40) k) ∧
      ∀ k, z ∉ windowBand (11 / 50) k := by
  obtain ⟨k, hk⟩ := mem_iUnion.1 hz
  rcases hk with hk | hk
  · obtain ⟨hsq, -⟩ := annulus_coords (c := 1) (by simpa using hk)
    set w := fromSlot k z
    have hre := abs_le.1 (abs_le_of_sq_le_sq (show (w.re - 1) ^ 2 ≤ (53 / 25) ^ 2 by nlinarith)
      (by norm_num))
    have key : z ∈ hexagon ∧ ∀ j, (fromSlot j z).re ≤ 79 / 25 := by
      refine ⟨mem_hexagon_iff.2 fun j => ?_, fun j => ?_⟩ <;> rcases eq_or_ne j k with rfl | hjk
      · constructor <;> linarith
      · have h := abs_le.1 ((abs_re_fromSlot_add_le hjk z).trans
          (sqrt_three_mul_abs_le (b := 2) (by norm_num) (by nlinarith [sq_nonneg (w.re - 1)])))
        constructor <;> linarith
      · linarith
      · have h := abs_le.1 ((abs_re_fromSlot_add_le hjk z).trans
          (sqrt_three_mul_abs_le (b := 2) (by norm_num) (by nlinarith [sq_nonneg (w.re - 1)])))
        linarith
    exact ⟨Or.inl key.1, fun j h => by linarith [h.1, key.2 j]⟩
  · obtain ⟨hsq, hsq'⟩ := annulus_coords (c := 21 / 5) (by simpa using hk)
    set w := fromSlot k z
    have hre := abs_le.1 (abs_le_of_sq_le_sq
      (show (w.re - 21 / 5) ^ 2 ≤ (53 / 25) ^ 2 by nlinarith) (by norm_num))
    refine ⟨?_, fun j hj => ?_⟩
    · rcases lt_or_ge w.re (19 / 4) with h | h
      · refine Or.inl (mem_hexagon_of_strip (k := k) (b := 337 / 80 - 1 / 1000 - w.re / 2)
          (by linarith) h (by linarith) (by linarith) ?_)
        nlinarith
      · refine Or.inr ⟨k, by linarith, ?_⟩
        rw [windowX_sq, max_eq_right (by unfold windowZ; linarith), windowZ]
        nlinarith
    · obtain ⟨hjre, hjr⟩ := hj
      rcases eq_or_ne j k with rfl | hjk
      · rw [windowX_sq, windowZ] at hjr
        rcases lt_or_ge w.re (19 / 4) with h | h
        · nlinarith [sq_nonneg (max 0 (17 / 100 * (w.re - 19 / 4)))]
        · rw [max_eq_right (by linarith)] at hjr
          nlinarith
      · have h := abs_le.1 ((abs_re_fromSlot_add_le hjk z).trans
          (sqrt_three_mul_abs_le (b := 2) (by norm_num) (by nlinarith [sq_nonneg (w.re - 21 / 5)])))
        linarith

theorem fromSlot_leafHole (k : Fin 3) : fromSlot k (leafHole k) = 26 / 5 := by
  rw [leafHole, mul_comm, fromSlot_slotDir_mul]

theorem leafHole_mem_band {r : ℝ} (hr : 2 / 25 < r) (k : Fin 3) :
    leafHole k ∈ windowBand r k := by
  refine ⟨?_, ?_⟩ <;> rw [fromSlot_leafHole]
  · norm_num
  · norm_num [windowX, windowZ]
    nlinarith

theorem leafHole_mem_hole (k : Fin 3) : leafHole k ∈ windowHole k := by
  refine ⟨?_, ?_⟩ <;> rw [fromSlot_leafHole] <;> norm_num [windowX, windowZ]

/-- A band over one slot is far from another slot. -/
theorem re_fromSlot_lt_of_band {j k : Fin 3} (h : j ≠ k) {z : ℂ}
    (hz : z ∈ windowBand (13 / 40) k) : (fromSlot j z).re < 0 := by
  obtain ⟨hre, hr⟩ := hz
  rw [windowX_sq] at hr
  have hb := abs_le.1 ((abs_re_fromSlot_add_le h z).trans (sqrt_three_mul_abs_le (b := 9 / 5)
    (by norm_num) (by nlinarith [sq_nonneg (max 0 (windowZ (fromSlot k z)))])))
  linarith

theorem windowBand_mono {r r' : ℝ} (hr : 0 ≤ r) (h : r ≤ r') (k : Fin 3) :
    windowBand r k ⊆ windowBand r' k := fun _ hz =>
  ⟨hz.1, hz.2.trans_le (pow_le_pow_left₀ hr h 2)⟩

theorem windowHole_subset (k : Fin 3) : windowHole k ⊆ windowBand (11 / 50) k := fun z hz => by
  refine ⟨by linarith [hz.1], lt_of_le_of_lt ?_ (show (9 / 50 : ℝ) ^ 2 < (11 / 50) ^ 2 by norm_num)⟩
  rw [max_eq_right (by unfold windowZ; linarith [hz.1])]
  exact hz.2

theorem isCompact_windowHole (k : Fin 3) : IsCompact (windowHole k) := by
  refine Metric.isCompact_of_isClosed_isBounded ((isClosed_le continuous_const
    (Complex.continuous_re.comp (continuous_fromSlot k))).inter
    (isClosed_le (show Continuous fun z => windowX (fromSlot k z) ^ 2 + windowZ (fromSlot k z) ^ 2 by
      unfold windowX windowZ fromSlot; fun_prop) continuous_const)) ?_
  refine (isBounded_closedBall (x := (0 : ℂ)) (r := 10)).subset fun z hz => ?_
  obtain ⟨hre, hr⟩ := hz
  rw [windowX_sq, windowZ] at hr
  rw [mem_closedBall_zero_iff, ← slotDir_mul_fromSlot k z, norm_mul, norm_slotDir, one_mul]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have h1 : |(fromSlot k z).im| ≤ 2 := abs_le_of_sq_le_sq (by nlinarith) (by norm_num)
  have h2 : |(fromSlot k z).re - 19 / 4| ≤ 2 := abs_le_of_sq_le_sq (by nlinarith) (by norm_num)
  rw [abs_le] at h2
  rw [abs_of_nonneg (by linarith : 0 ≤ (fromSlot k z).re)]
  linarith

theorem convex_windowHole (k : Fin 3) : Convex ℝ (windowHole k) := by
  intro x hx y hy a b ha hb hab
  obtain rfl : b = 1 - a := by linarith
  have e : fromSlot k (a • x + (1 - a) • y) = a • fromSlot k x + (1 - a) • fromSlot k y := by
    rw [← fromSlot_smul, ← fromSlot_smul]
    exact mul_add _ _ _
  simp only [windowHole, mem_ofPred_eq, e, windowX_sq, windowZ, Complex.add_re, Complex.add_im,
    Complex.smul_re, Complex.smul_im, smul_eq_mul] at hx hy ⊢
  refine ⟨by nlinarith, ?_⟩
  nlinarith [mul_le_mul_of_nonneg_left hx.2 ha, mul_le_mul_of_nonneg_left hy.2 hb,
    mul_nonneg (mul_nonneg ha hb) (sq_nonneg ((fromSlot k x).im - (fromSlot k y).im)),
    mul_nonneg (mul_nonneg ha hb) (sq_nonneg ((fromSlot k x).re - (fromSlot k y).re))]

/-- The push of one hole: it keeps the plan and the other holes, and opens its own. -/
theorem exists_windowPush (k : Fin 3) :
    ∃ P : ℂ → ℂ, InjOn P {leafHole k}ᶜ ∧
      (∀ z ≠ leafHole k, ContDiffAt ℝ ∞ P z ∧ 0 < (fderiv ℝ P z).det) ∧
      (∀ z ∈ filledPlan, z ≠ leafHole k → P z ∈ filledPlan ∧ P z ∉ windowHole k) ∧
      (∀ z ≠ leafHole k, P z = z ∨ P z ∈ windowBand (11 / 50) k) ∧
      EqOn P id (windowBand (11 / 50) k)ᶜ := by
  obtain ⟨P, hinj, hd, hH, hfix⟩ := exists_holePush (isCompact_windowHole k) (convex_windowHole k)
    (leafHole_mem_hole k) (isOpen_windowBand (11 / 50) k).isClosed_compl
    (disjoint_compl_left_iff_subset.2 (windowHole_subset k))
  have hcases : ∀ z ≠ leafHole k, P z = z ∨ P z ∈ windowBand (11 / 50) k := fun z hz => by
    by_contra hn
    simp only [not_or] at hn
    have hw : P z ≠ leafHole k := fun e =>
      hn.2 (e ▸ leafHole_mem_band (by norm_num) k)
    exact hn.1 (hinj hw hz (hfix hn.2))
  refine ⟨P, hinj, hd, fun z hz hne => ⟨?_, hH z hne⟩, hcases, hfix⟩
  rcases hcases z hne with h | h
  · rwa [h]
  · exact Or.inr (mem_iUnion.2 ⟨k, windowBand_mono (by norm_num) (by norm_num) k h⟩)

/-- **The squeeze into the placed handlebody**: space less the three lines goes into the image of
the inside of the handlebody, preserving orientation and fixing the open set round the solid tori
of the flat Y-clasper. -/
theorem exists_handlebodySqueeze :
    ∃ S : ℝ × ℂ → ℝ × ℂ, InjOn S flatYPunctured ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ S flatYPunctured ∧
      (∀ p ∈ flatYPunctured, stdOr.PreservesAt stdOr S p) ∧
      MapsTo S flatYPunctured (handlebodyPlacement '' interior (standardHandlebody 3)) ∧
      EqOn S id flatYTubeRegion := by
  let K : Set ℂ := sixAnnuli ∪ range leafHole
  have hKc : IsCompact K := by
    exact IsCompact.union (isCompact_iUnion fun k =>
      (isCompact_annulus _).union (isCompact_annulus _)) (finite_range leafHole).isCompact
  obtain ⟨g, hg, hginj, hgd, hgU, hgK⟩ := exists_planeSqueeze isOpen_filledPlan
    (Or.inl (mem_hexagon_iff.2 fun k => by norm_num [fromSlot])) hKc fun z hz s hs => by
      rcases hz with hz | ⟨k, rfl⟩
      · rcases (sixAnnuli_spec hz).1 with h | ⟨k, h⟩
        · exact Or.inl (smul_mem_hexagon h hs)
        · exact smul_mem_filledPlan_of_band h hs
      · exact smul_mem_filledPlan_of_band (leafHole_mem_band (by norm_num) k) hs
  choose P hPinj hPd hPU hPcases hPfix using exists_windowPush
  have hne : ∀ {j k : Fin 3}, j ≠ k → ∀ {w}, w ∈ windowBand (11 / 50) j →
      w ≠ leafHole k ∧ w ∉ windowHole k := fun {j k} hjk {w} hw => by
    have h := re_fromSlot_lt_of_band hjk.symm (windowBand_mono (by norm_num) (by norm_num) j hw)
    refine ⟨fun e => ?_, fun hm => by linarith [hm.1]⟩
    subst e
    rw [fromSlot_leafHole] at h
    norm_num at h
  -- one push keeps what the earlier ones achieved
  let Good : Set (Fin 3) → Set ℂ := fun T => {z | z ∈ filledPlan ∧
    (∀ k, z ≠ leafHole k) ∧ ∀ k ∈ T, z ∉ windowHole k}
  have hstep : ∀ (j : Fin 3) (T : Set (Fin 3)), MapsTo (P j) (Good T) (Good (insert j T)) := by
    intro j T z hz
    obtain ⟨hU, hH⟩ := hPU j z hz.1 (hz.2.1 j)
    refine ⟨hU, fun k e => ?_, fun k hk hm => ?_⟩
    · rcases eq_or_ne j k with rfl | hjk
      · exact hH (e ▸ leafHole_mem_hole j)
      · rcases hPcases j z (hz.2.1 j) with h | h
        · exact hz.2.1 k (h.symm.trans e)
        · exact (hne hjk h).1 e
    · rcases eq_or_ne j k with rfl | hjk
      · exact hH hm
      · rcases hPcases j z (hz.2.1 j) with h | h
        · exact hz.2.2 k (hk.resolve_left hjk.symm) (h ▸ hm)
        · exact (hne hjk h).2 hm
  have hg0 : ∀ p ∈ flatYPunctured, g p.2 ∈ Good ∅ := fun p hp =>
    ⟨hgU _, fun k e => hp k (hginj (e.trans (hgK (Or.inr ⟨k, rfl⟩)).symm)),
      fun _ h => h.elim⟩
  let pushes : ℂ → ℂ := P 2 ∘ P 1 ∘ P 0
  have hpushes : ∀ z ∈ Good ∅, pushes z ∈ Good univ ∧ ContDiffAt ℝ ∞ pushes z ∧
      0 < (fderiv ℝ pushes z).det := fun z hz => by
    have h1 := hstep 0 _ hz
    have h2 := hstep 1 _ h1
    obtain ⟨a0, b0⟩ := hPd 0 z (hz.2.1 0)
    obtain ⟨a1, b1⟩ := hPd 1 _ (h1.2.1 1)
    obtain ⟨a2, b2⟩ := hPd 2 _ (h2.2.1 2)
    have h3 := hstep 2 _ h2
    refine ⟨⟨h3.1, h3.2.1, fun k _ => h3.2.2 k ?_⟩, a2.comp z (a1.comp z a0), ?_⟩
    · fin_cases k <;> simp
    have e := ((a2.differentiableAt (by simp)).hasFDerivAt.comp z
      ((a1.differentiableAt (by simp)).hasFDerivAt.comp z
        (a0.differentiableAt (by simp)).hasFDerivAt)).fderiv
    rw [show fderiv ℝ pushes z = _ from e]
    simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
    exact mul_pos b2 (mul_pos b1 b0)
  let S : ℝ × ℂ → ℝ × ℂ :=
    (fun q => (q.1, pushes q.2)) ∘ heightMap (heightSqueeze (9 / 20)) ∘ fun q => (q.1, g q.2)
  have hS : ∀ p, S p = (heightSqueeze (9 / 20) p.1, pushes (g p.2)) := fun p => rfl
  have hpos : ∀ p ∈ flatYPunctured, SmoothPosAt S p := fun p hp => by
    obtain ⟨-, hs, hd⟩ := hpushes _ (hg0 p hp)
    exact (smoothPosAt_planeMap (p := (heightSqueeze (9 / 20) p.1, g p.2)) hs hd).comp
      ((smoothPosAt_heightMap (contDiff_heightSqueeze _)
        (exists_hasDerivAt_heightSqueeze (by norm_num)) _).comp
        (smoothPosAt_planeMap hg.contDiffAt (hgd p.2)))
  refine ⟨S, fun p hp q hq h => ?_, fun p hp => (hpos p hp).contMDiffAt.contMDiffWithinAt,
    fun p hp => (hpos p hp).preservesAt, fun p hp => ?_, ?_⟩
  · rw [hS, hS, Prod.mk.injEq] at h
    refine Prod.ext ((strictMono_heightSqueeze (by norm_num)).injective h.1) (hginj ?_)
    have hp0 := hg0 p hp
    have hq0 := hg0 q hq
    have hp1 := hstep 0 _ hp0
    have hq1 := hstep 0 _ hq0
    exact hPinj 0 (hp0.2.1 0) (hq0.2.1 0) (hPinj 1 (hp1.2.1 1) (hq1.2.1 1)
      (hPinj 2 ((hstep 1 _ hp1).2.1 2) ((hstep 1 _ hq1).2.1 2) h.2))
  · obtain ⟨hgood, -, -⟩ := hpushes _ (hg0 p hp)
    rw [hS]
    have hh : |heightSqueeze (9 / 20) p.1| ≤ 9 / 10 := by
      have := abs_heightSqueeze_le (r := 9 / 20) (by norm_num) p.1
      linarith
    revert hgood hh
    generalize heightSqueeze (9 / 20) p.1 = η, pushes (g p.2) = z
    rintro ⟨hU, -, hnh⟩ hh
    by_cases hhex : z ∈ hexagon
    · exact mem_image_of_mem_hexagon (by linarith) hhex
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hU.resolve_left hhex)
    obtain ⟨i, rfl⟩ : ∃ i : Fin 3, k = i + 2 := ⟨k - 2, (sub_add_cancel k 2).symm⟩
    obtain ⟨hre, hr⟩ := hk
    set w := fromSlot (i + 2) z
    rw [windowX_sq] at hr
    have h19 : 19 / 4 ≤ w.re := by
      by_contra hlt
      exact hhex (mem_hexagon_of_strip (k := i + 2) (b := 9 / 5) (by linarith) (not_le.1 hlt)
        (by norm_num) (by linarith [not_le.1 hlt]) (by nlinarith [sq_nonneg (max 0 (windowZ w))]))
    have hz0 : 0 ≤ windowZ w := by unfold windowZ; linarith
    rw [max_eq_right hz0, ← windowX_sq] at hr
    have hout : (9 / 50) ^ 2 < windowX w ^ 2 + windowZ w ^ 2 := by
      by_contra hle
      exact hnh (i + 2) trivial ⟨h19, not_lt.1 hle⟩
    have himg := mem_image_of_mem_window i (X := windowX w) (h := η) hz0 ?_
    · rwa [show slotRot (i + 2) (η, windowPlane (windowX w) (windowZ w)) = (η, z) from
        Prod.ext rfl (by rw [windowPlane_windowX]; exact slotDir_mul_fromSlot _ z)] at himg
    set r := √(windowX w ^ 2 + windowZ w ^ 2)
    have hr0 : r ^ 2 = windowX w ^ 2 + windowZ w ^ 2 := Real.sq_sqrt (by positivity)
    have hrlo : 9 / 50 < r := lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _) (hr0 ▸ hout)
    have hrhi : r < 13 / 40 := lt_of_pow_lt_pow_left₀ 2 (by norm_num) (hr0 ▸ hr)
    rw [abs_le] at hh
    nlinarith
  · rintro p ⟨hh, k, hk⟩
    have hmem : p.2 ∈ sixAnnuli :=
      mem_iUnion.2 ⟨k, hk.imp (fun h => le_of_lt h) fun h => le_of_lt h⟩
    obtain ⟨-, hoff⟩ := sixAnnuli_spec hmem
    rw [hS, hgK (Or.inl hmem), heightSqueeze_of_abs_le (by norm_num) hh.le, id_eq]
    refine Prod.ext rfl ?_
    show P 2 (P 1 (P 0 p.2)) = p.2
    rw [hPfix 0 (hoff 0), id_eq, hPfix 1 (hoff 1), id_eq, hPfix 2 (hoff 2), id_eq]

end FiniteTypeFoundations

end
