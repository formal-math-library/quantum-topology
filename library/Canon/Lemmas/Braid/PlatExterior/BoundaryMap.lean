/-
The boundary of the exterior of a plat as the boundary of the exterior of the trivial plat.
-/
import Canon.Lemmas.Braid.PlatExterior.Connected
import Canon.Lemmas.Braid.PlatExterior.Faces
import Canon.Lemmas.Braid.PlatExterior.SolidFrontier
import Canon.Lemmas.Braid.PlatExterior.TubeChain

/-!
# The boundary map

When all places of a plat lie on open components and these join like free ends, the boundary of
its exterior is a copy of that of the exterior of the trivial plat: the bottom is widened, so is
the top, which then follows the word, the walls are widened, and each of the `m` tubes becomes
the cylinder over one component.

## Main results

* `Braid.PlatExterior.exists_boundaryMap`: the embedding onto the boundary with its values on
  the bottom, the top and the walls.
-/

noncomputable section

open Set Filter Topology
open scoped Real

namespace Braid

namespace PlatExterior

open Straighten

variable {m r n : ℕ}

/-- The map of a word fixes the boundary of the rectangle. -/
theorem twistHomeo_of_mem_boxWall (w : List (Fin (n - 1) × Bool)) {p : ℂ} (hp : p ∈ boxWall n) :
    twistHomeo w p = p ∧ (twistHomeo w).symm p = p := by
  suffices twistHomeo w p = p from ⟨this, (twistHomeo w).symm_apply_eq.2 this.symm⟩
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w a ih =>
    rw [twistHomeo_concat, letterMap_one_of_le a ?_, ih]
    have h1 := val_add_two_le a
    have h2 : (0 : ℝ) ≤ a.1.val := Nat.cast_nonneg _
    rcases hp.2 with e | e | e | e
    all_goals
      first
        | refine le_trans ?_ (Complex.abs_re_le_norm _)
          rw [Complex.sub_re, centre_re, e, le_abs]
          first
            | exact Or.inr (by linarith)
            | exact Or.inl (by linarith)
        | refine le_trans ?_ (Complex.abs_im_le_norm _)
          rw [Complex.sub_im, centre_im, e]
          norm_num

/-- The widening map carries the boundary of one rectangle to that of the other. -/
theorem stretch_mem_boxWall_iff {M : ℕ} (h : m ≤ M) (hm : 1 ≤ m) (p : ℂ) :
    stretch h p ∈ boxWall M ↔ p ∈ boxWall m := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h1 : stretchRe m M (-1) = -1 := by
    rw [stretchRe, max_eq_left (by linarith), zero_mul, add_zero]
  have h2 : stretchRe m M ((m : ℝ) - 1 / 8) = (M : ℝ) - 1 / 8 := by
    rw [stretchRe, max_eq_right (by linarith)]
    ring
  have hs := (stretchRe_strictMono h).injective
  simp only [boxWall, mem_ofPred_eq, stretch_mem_box_iff h hm, stretch_re, stretch_im]
  rw [← h2]
  conv_lhs => rw [← h1]
  rw [hs.eq_iff, hs.eq_iff]

/-- The widening map neither adds points to the holes nor removes points from them. -/
theorem le_norm_stretch_sub_iff {M : ℕ} (h : m ≤ M) (k : Fin m) (p : ℂ) :
    1 / 8 ≤ ‖stretch h p - (k.val : ℂ)‖ ↔ 1 / 8 ≤ ‖p - (k.val : ℂ)‖ := by
  rcases le_or_gt p.re ((m : ℝ) - 1 / 2) with hp | hp
  · rw [stretch_eq_self h hp]
  have hk : (k.val : ℝ) + 1 ≤ m := by exact_mod_cast k.isLt
  have hmM : (m : ℝ) ≤ M := by exact_mod_cast h
  have hs : p.re ≤ stretchRe m M p.re := le_add_of_nonneg_right (by positivity)
  refine iff_of_true (le_trans ?_ (Complex.abs_re_le_norm _))
    (le_trans ?_ (Complex.abs_re_le_norm _))
  all_goals
    simp only [Complex.sub_re, stretch_re, Complex.natCast_re]
    rw [le_abs]
    exact Or.inl (by linarith)

/-- Off the levels of the pairs the exterior of the empty word is the box less the straight
tubes. -/
theorem mem_straight_iff_of_lt_abs {q : ℂ × ℝ} (hz : 13 / 8 < |q.2|) :
    q ∈ straight m r ↔
      q.1 ∈ box (m + 2 * r) ∧ q.2 ∈ Icc (-2 : ℝ) 2 ∧
        ∀ k : Fin m, 1 / 8 ≤ ‖q.1 - (k.val : ℂ)‖ :=
  ⟨fun h => ⟨h.1, h.2.1, h.2.2.1⟩, fun h => ⟨h.1, h.2.1, h.2.2, fun i => by
    by_contra hc
    linarith [(bounds_of_loopFun_nonpos (not_le.1 hc).le).2.2.1]⟩⟩

/-- The walls of the box belong to the exterior of the empty word. -/
theorem mem_straight_of_mem_boxWall {p : ℂ} {z : ℝ} (hp : p ∈ boxWall (m + 2 * r))
    (hz : z ∈ Icc (-2 : ℝ) 2) : (p, z) ∈ straight m r := by
  refine ⟨hp.1, hz, fun k => ?_, fun i => ?_⟩ <;> by_contra hc <;>
    obtain ⟨-, he⟩ := hp <;> push_cast at he
  · have h1 := abs_le.1 ((Complex.abs_re_le_norm _).trans (not_le.1 hc).le)
    have h2 := abs_le.1 ((Complex.abs_im_le_norm _).trans (not_le.1 hc).le)
    simp only [Complex.sub_re, Complex.natCast_re] at h1
    simp only [Complex.sub_im, Complex.natCast_im, sub_zero] at h2
    have hk : (k.val : ℝ) + 1 ≤ m := by exact_mod_cast k.isLt
    have hk0 : (0 : ℝ) ≤ k.val := Nat.cast_nonneg _
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
    rcases he with e | e | e | e <;> linarith
  · obtain ⟨h1, h2, -, -⟩ := bounds_of_loopFun_nonpos (not_le.1 hc).le
    rw [abs_le] at h2
    rw [abs_le, pairCentre] at h1
    simp only at h1 h2
    have hi : (i.val : ℝ) + 1 ≤ r := by exact_mod_cast i.isLt
    have hi0 : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    rcases he with e | e | e | e <;> linarith

section Word

variable (w : List (Fin (m + 2 * r - 1) × Bool))

/-- Below the level `1` the boundary is that of the exterior of the empty word. -/
theorem notMem_nhds_carrier_iff {q : ℂ × ℝ} (hq : q.2 < 1) :
    carrier m r w ∉ 𝓝 q ↔ straight m r ∉ 𝓝 q := by
  refine not_congr (Filter.congr_sets ?_)
  filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds hq] with x hx
  exact mem_carrier_iff_straight w hx

/-- Above the level `-1` the boundary is the image of that of the exterior of the empty word. -/
theorem notMem_nhds_carrier_iff_symm {q : ℂ × ℝ} (hq : -1 < q.2) :
    carrier m r w ∉ 𝓝 q ↔ straight m r ∉ 𝓝 (((twistHomeo w).symm q.1, q.2) : ℂ × ℝ) := by
  let e : ℂ × ℝ ≃ₜ ℂ × ℝ := ((twistHomeo w).symm).prodCongr (Homeomorph.refl ℝ)
  refine not_congr ?_
  rw [show (((twistHomeo w).symm q.1, q.2) : ℂ × ℝ) = e q from rfl, ← e.map_nhds_eq q, mem_map]
  refine Filter.congr_sets ?_
  filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds hq] with x hx
  exact mem_carrier_iff_symm w hx

/-- The widened frontier: the bottom, the top carried along by the word, and the walls. -/
def outerMap (q : ℂ × ℝ) : ℂ × ℝ :=
  (stretch (Nat.le_add_right m (2 * r)) q.1 + ((q.2 + 2) / 4) •
    (twistHomeo w (stretch (Nat.le_add_right m (2 * r)) q.1) -
      stretch (Nat.le_add_right m (2 * r)) q.1), q.2)

/-- The map of the outer part of the boundary is continuous. -/
theorem continuous_outerMap : Continuous (outerMap w) := by
  unfold outerMap
  have h1 : Continuous fun q : ℂ × ℝ => stretch (Nat.le_add_right m (2 * r)) q.1 :=
    (stretch _).continuous.comp continuous_fst
  exact (h1.add (((continuous_snd.add continuous_const).div_const 4).smul
    (((twistHomeo w).continuous.comp h1).sub h1))).prodMk continuous_snd

/-- On the bottom the outer map widens the point and keeps the level. -/
theorem outerMap_bottom (p : ℂ) :
    outerMap w (p, -2) = (stretch (Nat.le_add_right m (2 * r)) p, -2) := by
  simp [outerMap]

/-- On the top the outer map widens the point and then follows the braid word. -/
theorem outerMap_top (p : ℂ) :
    outerMap w (p, 2) = (twistHomeo w (stretch (Nat.le_add_right m (2 * r)) p), 2) := by
  norm_num [outerMap]

/-- On the walls of the box the outer map widens the point and keeps the height. -/
theorem outerMap_wall (hm : 1 ≤ m) {p : ℂ} (hp : p ∈ boxWall m) (z : ℝ) :
    outerMap w (p, z) = (stretch (Nat.le_add_right m (2 * r)) p, z) := by
  simp [outerMap, (twistHomeo_of_mem_boxWall w ((stretch_mem_boxWall_iff _ hm p).2 hp)).1]

/-- The sign with which the component of `a` brings back the vectors at its free ends. -/
def endSign (a : ℕ) : ℂ :=
  holeSign w (chainPlace m (wordPerm w) a (chainLength m (wordPerm w) a)) *
    chainSign w a (chainLength m (wordPerm w) a)

open Classical in
/-- The map of the tube over the free end `a`: it runs along the component and turns back by a
half turn if the component reverses the vectors. -/
def tubeMap (a : ℕ) (u : ℂ) (z : ℝ) : ℂ × ℝ :=
  chainMap w a (Complex.exp (((if endSign w a = 1 then 0 else π) * ((2 - z) / 4) : ℝ) *
    Complex.I) * u) (-1 + (2 - z) / 4 * ((chainLength m (wordPerm w) a : ℝ) + 2))

variable {w} {z : ℕ → Multiplicative (ℕ →₀ ℤ)} (h : IsPlatLabelling m r (wordPerm w) z)
  {a : ℕ} {u v : ℂ} {s t : ℝ}

include h

omit h in
/-- A half tube above the middle level is on the boundary, off the walls of the box. -/
theorem topPoint_mem_boundary {P : ℕ} (hP : P < m + 2 * r) (hu : ‖u‖ = 1 / 8)
    (hs : s ∈ Icc (0 : ℝ) 1) :
    topPoint w P u s ∈ carrier m r w ∧ carrier m r w ∉ 𝓝 (topPoint w P u s) := by
  obtain ⟨h0, -⟩ := arc_snd_bounds (m := m) (P := P) hu hs
  have hz : -1 < (topPoint w P u s).2 := show -1 < (arc m P u s).2 by linarith
  obtain ⟨hmem, hj⟩ := exists_straightFun_arc_eq_zero (r := r) hP hu hs
    (q := arc m P u s) rfl (abs_of_nonneg h0)
  rw [mem_carrier_iff_symm w hz, notMem_nhds_carrier_iff_symm w hz]
  simp only [topPoint, Homeomorph.symm_apply_apply]
  exact ⟨hmem, (straight_notMem_nhds_iff hmem).2 hj⟩

omit h in
/-- A half tube below the middle level is on the boundary. -/
theorem bottomPoint_mem_boundary {P : ℕ} (hP : P < m + 2 * r) (hu : ‖u‖ = 1 / 8)
    (hs : s ∈ Icc (0 : ℝ) 1) :
    bottomPoint m P u s ∈ carrier m r w ∧ carrier m r w ∉ 𝓝 (bottomPoint m P u s) := by
  obtain ⟨h0, -⟩ := arc_snd_bounds (m := m) (P := P) hu hs
  have hz : (bottomPoint m P u s).2 < 1 := show -(arc m P u s).2 < 1 by linarith
  obtain ⟨hmem, hj⟩ := exists_straightFun_arc_eq_zero (r := r) hP hu hs
    (q := bottomPoint m P u s) rfl (by rw [bottomPoint, abs_neg, abs_of_nonneg h0])
  rw [mem_carrier_iff_straight w hz, notMem_nhds_carrier_iff w hz]
  exact ⟨hmem, (straight_notMem_nhds_iff hmem).2 hj⟩

omit h in
/-- The cylinders of the tubes do not reach the walls of the box. -/
theorem arc_fst_notMem_boxWall {P : ℕ} (hP : P < m + 2 * r) (hu : ‖u‖ = 1 / 8) :
    (arc m P u s).1 ∉ boxWall (m + 2 * r) := fun hw => by
  have him := abs_le.1 (abs_arc_fst_le (m := m) (P := P) (s := s) hu).2.2.1
  have hre : -1 < (arc m P u s).1.re ∧ (arc m P u s).1.re < ((m + 2 * r : ℕ) : ℝ) - 1 / 8 := by
    push_cast
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
    rcases place_cases m P with hPm | ⟨i, hPi⟩
    · have h1 := abs_le.1 (norm_eighth_bounds hu).1
      have h2 : (P : ℝ) + 1 ≤ m := by exact_mod_cast hPm
      have h3 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
      rw [arc_of_lt hPm, Complex.add_re, Complex.natCast_re]
      constructor <;> linarith
    · obtain ⟨x, τ, hx, he⟩ : ∃ x τ, ‖x‖ = 1 / 8 ∧ arc m P u s = loopPoint m i x τ := by
        rcases hPi with rfl | rfl
        exacts [⟨_, _, (norm_neg_conj u).trans hu, arc_first m i u s⟩,
          ⟨_, _, hu, arc_second m i u s⟩]
      obtain ⟨g, -⟩ := abs_loopPoint_re_le (m := m) (i := i) (s := τ) hx
      rw [abs_le, pairCentre, ← he] at g
      have hir : (i : ℝ) + 1 ≤ r := by exact_mod_cast (show i + 1 ≤ r by omega)
      have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
      constructor <;> linarith
  rcases hw.2 with e | e | e | e <;> linarith [hre.1, hre.2]

/-- The cylinder of a component consists of boundary points off the walls. -/
theorem chainMap_mem_boundary (ha : a < m) (hv : ‖v‖ = 1 / 8)
    (ht : t ∈ Icc (-1 : ℝ) ((chainLength m (wordPerm w) a : ℝ) + 1)) :
    (chainMap w a v t ∈ carrier m r w ∧ carrier m r w ∉ 𝓝 (chainMap w a v t)) ∧
      (chainMap w a v t).1 ∉ boxWall (m + 2 * r) := by
  rcases chainMap_cases h ha hv ht with ⟨q, -, -, e⟩ | ⟨-, q, s, hs, -, e⟩ |
    ⟨-, q, s, hs, -, -, -, e⟩
  · have hP := h.perm_lt (h.chainPlace_lt ha q)
    have hn := (norm_chainVec h ha q hv).2
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have e' : chainMap w a v t = bottomPoint m (wordPerm w (chainPlace m (wordPerm w) a q))
        (holeSign w (chainPlace m (wordPerm w) a q) * chainVec w a q v) 0 := by
      rw [e, levelPoint, bottomPoint, arc_zero, neg_zero]
    rw [e']
    exact ⟨bottomPoint_mem_boundary hP hn h0, arc_fst_notMem_boxWall hP hn⟩
  · rw [e]
    have hP := h.chainPlace_lt ha q
    have hn := (norm_chainVec h ha q hv).1
    refine ⟨topPoint_mem_boundary hP hn hs, fun hw => ?_⟩
    have hfix := (twistHomeo_of_mem_boxWall w hw).1
    simp only [topPoint] at hfix hw
    rw [(twistHomeo w).injective hfix] at hw
    exact arc_fst_notMem_boxWall hP hn hw
  · rw [e]
    have hP := h.perm_lt (h.chainPlace_lt ha q)
    have hn := (norm_chainVec h ha q hv).2
    exact ⟨bottomPoint_mem_boundary hP hn hs, arc_fst_notMem_boxWall hP hn⟩

/-- The sign at the end of an open component is `1` or `-1`. -/
theorem endSign_eq (ha : a < m) : endSign w a = 1 ∨ endSign w a = -1 := by
  rcases (holeSign_spec w (h.chainPlace_lt ha (chainLength m (wordPerm w) a))).1 with e | e <;>
    rcases chainSign_eq h ha (chainLength m (wordPerm w) a) with e' | e' <;>
    simp [endSign, e, e']

omit h in
open Classical in
/-- The parameters of the tube map. -/
theorem tubeMap_param (hu : ‖u‖ = 1 / 8) {x : ℝ} (hx : x ∈ Icc (-2 : ℝ) 2) :
    ‖Complex.exp (((if endSign w a = 1 then 0 else π) * ((2 - x) / 4) : ℝ) * Complex.I) * u‖ =
        1 / 8 ∧
      -1 + (2 - x) / 4 * ((chainLength m (wordPerm w) a : ℝ) + 2) ∈
        Icc (-1 : ℝ) ((chainLength m (wordPerm w) a : ℝ) + 1) := by
  have hN : (0 : ℝ) ≤ (chainLength m (wordPerm w) a : ℝ) := Nat.cast_nonneg _
  refine ⟨by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, hu], ?_, ?_⟩
  · nlinarith [hx.2]
  · nlinarith [hx.1]

/-- At the levels of the bottom and the top the tube map agrees with the outer map. -/
theorem tubeMap_level (ha : a < m) (hu : ‖u‖ = 1 / 8) {x : ℝ} (hx : x = -2 ∨ x = 2) :
    tubeMap w a u x = outerMap w ((a : ℂ) + u, x) := by
  have hre : ((a : ℂ) + u).re ≤ (m : ℝ) - 1 / 2 := by
    have h1 := abs_le.1 (norm_eighth_bounds hu).1
    have h2 : (a : ℝ) + 1 ≤ m := by exact_mod_cast ha
    rw [Complex.add_re, Complex.natCast_re]
    linarith
  rcases hx with rfl | rfl
  · obtain ⟨hn, -⟩ := tubeMap_param (w := w) (a := a) hu (x := -2) ⟨le_rfl, by norm_num⟩
    rw [tubeMap, outerMap_bottom, stretch_eq_self _ hre,
      show -1 + (2 - -2) / 4 * ((chainLength m (wordPerm w) a : ℝ) + 2) =
        (chainLength m (wordPerm w) a : ℝ) + 1 by ring, chainMap_end h ha hn]
    refine Prod.ext ?_ rfl
    show (a : ℂ) + endSign w a * _ = _
    rcases endSign_eq h ha with e | e
    · simp [e]
    · rw [if_neg (by rw [e]; norm_num), e, show π * ((2 - -2) / 4) = π by ring,
        Complex.exp_pi_mul_I]
      ring
  · rw [tubeMap, outerMap_top, stretch_eq_self _ hre, sub_self, zero_div, mul_zero, zero_mul,
      add_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul, chainMap_neg_one ha]

/-- The tube map is continuous in the circle and the height together. -/
theorem continuous_tubeMap (ha : a < m) :
    Continuous fun p : Metric.sphere (0 : ℂ) (1 / 8) × ℝ => tubeMap w a p.1 p.2 := by
  unfold tubeMap
  exact (continuous_chainMap h ha).comp
    (f := fun p : Metric.sphere (0 : ℂ) (1 / 8) × ℝ =>
      ((⟨Complex.exp (((if endSign w a = 1 then 0 else π) * ((2 - p.2) / 4) : ℝ) *
        Complex.I) * p.1, mem_sphere_zero_iff_norm.2 (by
          rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
          exact mem_sphere_zero_iff_norm.1 p.1.2)⟩ : Metric.sphere (0 : ℂ) (1 / 8)),
        -1 + (2 - p.2) / 4 * ((chainLength m (wordPerm w) a : ℝ) + 2)))
    (by fun_prop)

omit h in
open Classical in
/-- Every point of the cylinder is a value of the tube map. -/
theorem exists_tubeMap_eq (hv : ‖v‖ = 1 / 8)
    (ht : t ∈ Icc (-1 : ℝ) ((chainLength m (wordPerm w) a : ℝ) + 1)) :
    ∃ u : ℂ, ‖u‖ = 1 / 8 ∧ ∃ x ∈ Icc (-2 : ℝ) 2, tubeMap w a u x = chainMap w a v t := by
  have hN : (0 : ℝ) ≤ (chainLength m (wordPerm w) a : ℝ) := Nat.cast_nonneg _
  set N : ℝ := (chainLength m (wordPerm w) a : ℝ) with hNdef
  set x := 2 - 4 * ((t + 1) / (N + 2)) with hx
  have h0 : 0 ≤ (t + 1) / (N + 2) := div_nonneg (by linarith [ht.1]) (by linarith)
  have h1 : (t + 1) / (N + 2) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith [ht.2]
  refine ⟨Complex.exp (-(((if endSign w a = 1 then 0 else π) * ((2 - x) / 4) : ℝ) *
    Complex.I)) * v, ?_, x, ⟨by linarith, by linarith⟩, ?_⟩
  · rw [norm_mul, ← neg_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, one_mul, hv]
  · rw [tubeMap, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul,
      ← hNdef]
    congr 1
    rw [hx]
    field_simp
    ring

/-- **The boundary map of a plat exterior.**  If every place of the plat is on an open component
and these join like free ends, the frontier of the trivial exterior is embedded onto the boundary
of the exterior, widened at the bottom and on the walls, widened and carried along by the word at
the top. -/
theorem exists_boundaryMap (hm : 1 ≤ m)
    (hopen : ∀ p < m + 2 * r, IsOnOpen m (wordPerm w) p) :
    ∃ Θ : C(↥(frontier (solid m)), ↥(carrier m r w)),
      IsEmbedding Θ ∧ range Θ = TopManifold.manifoldBoundary 3 (carrier m r w) ∧
      (∀ x : ↥(frontier (solid m)), (x : ℂ × ℝ).2 = -2 →
        (Θ x : ℂ × ℝ) = (stretch (Nat.le_add_right m (2 * r)) (x : ℂ × ℝ).1, -2)) ∧
      (∀ x : ↥(frontier (solid m)), (x : ℂ × ℝ).2 = 2 →
        (Θ x : ℂ × ℝ) =
          (twistHomeo w (stretch (Nat.le_add_right m (2 * r)) (x : ℂ × ℝ).1), 2)) ∧
      ∀ x : ↥(frontier (solid m)), (x : ℂ × ℝ).1 ∈ boxWall m →
        (Θ x : ℂ × ℝ) =
          (stretch (Nat.le_add_right m (2 * r)) (x : ℂ × ℝ).1, (x : ℂ × ℝ).2) := by
  classical
  set σ := stretch (Nat.le_add_right m (2 * r)) with hσ
  let f : ℂ × ℝ → ℂ × ℝ := onTubes (outerMap w) fun k : Fin m => tubeMap w k.val
  have hlevel : ∀ (k : Fin m) (u : ℂ) (x : ℝ), ‖u‖ = 1 / 8 → x = -2 ∨ x = 2 →
      tubeMap w k.val u x = outerMap w ((k.val : ℂ) + u, x) := fun k u x hu hx =>
    tubeMap_level h k.isLt hu hx
  have hf_bottom : ∀ q : ℂ × ℝ, q.2 = -2 → f q = (σ q.1, -2) := fun q hq => by
    simp only [f, onTubes_eq_of_level hlevel (Or.inl hq)]
    rw [show q = (q.1, -2) from Prod.ext rfl hq, outerMap_bottom]
  have hf_top : ∀ q : ℂ × ℝ, q.2 = 2 → f q = (twistHomeo w (σ q.1), 2) := fun q hq => by
    simp only [f, onTubes_eq_of_level hlevel (Or.inr hq)]
    rw [show q = (q.1, 2) from Prod.ext rfl hq, outerMap_top]
  have hf_wall : ∀ q : ℂ × ℝ, q.1 ∈ boxWall m → f q = (σ q.1, q.2) := fun q hq => by
    refine (onTubes_of_not fun k hk => ?_).trans (outerMap_wall w hm hq q.2)
    exact arc_fst_notMem_boxWall (m := m) (r := 0) (P := k.val) (s := 0)
      (by omega) hk (by rwa [arc_zero, add_sub_cancel, Nat.mul_zero, Nat.add_zero])
  -- the three kinds of points
  have hkind : ∀ q ∈ frontier (solid m),
      (q.2 = -2 ∨ q.2 = 2) ∨ (q.2 ≠ -2 ∧ q.2 ≠ 2) ∧
        (q.1 ∈ boxWall m ∨ ∃ k : Fin m, ‖q.1 - (k.val : ℂ)‖ = 1 / 8 ∧
          f q = tubeMap w k.val (q.1 - (k.val : ℂ)) q.2) := by
    intro q hq
    by_cases h2 : q.2 = -2 ∨ q.2 = 2
    · exact Or.inl h2
    rw [not_or] at h2
    by_cases hk : ∃ k : Fin m, ‖q.1 - (k.val : ℂ)‖ = 1 / 8
    · obtain ⟨k, hk⟩ := hk
      exact Or.inr ⟨h2, Or.inr ⟨k, hk, onTubes_of_eq k hk⟩⟩
    · exact Or.inr ⟨h2, Or.inl (mem_boxWall_of_mem_frontier hq (fun k e => hk ⟨k, e⟩) h2.1 h2.2)⟩
  -- the values are boundary points
  have hval : ∀ q ∈ frontier (solid m), f q ∈ carrier m r w ∧ carrier m r w ∉ 𝓝 (f q) := by
    intro q hq
    obtain ⟨hsolid, -⟩ := mem_frontier_solid_cases.1 hq
    rcases hkind q hq with hz | ⟨-, hp | ⟨k, hk, he⟩⟩
    · have hp : σ q.1 ∈ box (m + 2 * r) := (stretch_mem_box_iff _ hm _).2 hsolid.1.1
      have hmem : ∀ x : ℝ, x = -2 ∨ x = 2 →
          ((σ q.1, x) : ℂ × ℝ) ∈ straight m r ∧ straight m r ∉ 𝓝 ((σ q.1, x) : ℂ × ℝ) := by
        intro x hx
        have h1 : ((σ q.1, x) : ℂ × ℝ) ∈ straight m r := by
          refine (mem_straight_iff_of_lt_abs ?_).2 ⟨hp, ?_, fun k =>
            (le_norm_stretch_sub_iff _ k _).2 (hsolid.1.2 k)⟩
          · rcases hx with rfl | rfl <;> norm_num
          · rcases hx with rfl | rfl <;> norm_num
        refine ⟨h1, (straight_notMem_nhds_iff h1).2 ?_⟩
        obtain ⟨j, hj⟩ := (exists_straightFun_inl_eq_zero_iff h1).2 (Or.inr hx)
        exact ⟨_, hj⟩
      rcases hz with hz | hz
      · obtain ⟨h1, h2⟩ := hmem (-2) (Or.inl rfl)
        rw [hf_bottom q hz, mem_carrier_iff_straight w (by norm_num),
          notMem_nhds_carrier_iff w (by norm_num)]
        exact ⟨h1, h2⟩
      · obtain ⟨h1, h2⟩ := hmem 2 (Or.inr rfl)
        rw [hf_top q hz, mem_carrier_iff_symm w (by norm_num),
          notMem_nhds_carrier_iff_symm w (by norm_num)]
        simp only [Homeomorph.symm_apply_apply]
        exact ⟨h1, h2⟩
    · have hwall : σ q.1 ∈ boxWall (m + 2 * r) := (stretch_mem_boxWall_iff _ hm _).2 hp
      have h1 := mem_straight_of_mem_boxWall (r := r) hwall hsolid.2
      obtain ⟨j, hj⟩ := (exists_straightFun_inl_eq_zero_iff h1).2 (Or.inl hwall)
      have h2 := (straight_notMem_nhds_iff h1).2 ⟨_, hj⟩
      rw [hf_wall q hp]
      rcases lt_or_ge q.2 1 with hlt | hge
      · rw [mem_carrier_iff_straight w (q := (σ q.1, q.2)) hlt,
          notMem_nhds_carrier_iff w (q := (σ q.1, q.2)) hlt]
        exact ⟨h1, h2⟩
      · rw [mem_carrier_iff_symm w (q := (σ q.1, q.2)) (show -1 < q.2 by linarith),
          notMem_nhds_carrier_iff_symm w (q := (σ q.1, q.2)) (show -1 < q.2 by linarith)]
        simp only [(twistHomeo_of_mem_boxWall w hwall).2]
        exact ⟨h1, h2⟩
    · obtain ⟨hn, ht⟩ := tubeMap_param (w := w) (a := k.val) hk hsolid.2
      rw [he]
      exact (chainMap_mem_boundary h k.isLt hn ht).1
  -- every boundary point is a value
  have hsurj : ∀ x ∈ carrier m r w, carrier m r w ∉ 𝓝 x →
      ∃ q ∈ frontier (solid m), f q = x := by
    intro x hx hnhd
    have hmkTube : ∀ {b : ℕ} {v : ℂ} {t : ℝ}, b < m → ‖v‖ = 1 / 8 →
        t ∈ Icc (-1 : ℝ) ((chainLength m (wordPerm w) b : ℝ) + 1) → chainMap w b v t = x →
        ∃ q ∈ frontier (solid m), f q = x := by
      intro b v t hb hv ht he
      obtain ⟨u, hu, y, hy, hu'⟩ := exists_tubeMap_eq (w := w) (a := b) hv ht
      refine ⟨_, tube_mem_frontier_solid ⟨b, hb⟩ hu hy, ?_⟩
      rw [← he, ← hu']
      exact onTubes_add ⟨b, hb⟩ hu y
    have hmkFace : ∀ y : ℂ × ℝ, y ∈ straight m r →
        y.1 ∈ boxWall (m + 2 * r) ∨ y.2 = -2 ∨ y.2 = 2 →
        ((σ.symm y.1, y.2) : ℂ × ℝ) ∈ frontier (solid m) := by
      intro y hy hcase
      refine mem_frontier_solid_cases.2 ⟨⟨⟨(stretch_mem_box_iff _ hm _).1
        (by rw [σ.apply_symm_apply]; exact hy.1), fun k => (le_norm_stretch_sub_iff _ k _).1
          (by rw [σ.apply_symm_apply]; exact hy.2.2.1 k)⟩, hy.2.1⟩, ?_⟩
      rcases hcase with c | c | c
      · exact Or.inl ((stretch_mem_boxWall_iff _ hm _).1 (by rwa [σ.apply_symm_apply]))
      · exact Or.inr (Or.inl c)
      · exact Or.inr (Or.inr (Or.inl c))
    rcases lt_or_ge x.2 0 with hneg | hpos
    · have hlt : x.2 < 1 := by linarith
      rw [mem_carrier_iff_straight w hlt] at hx
      rw [notMem_nhds_carrier_iff w hlt, straight_notMem_nhds_iff hx] at hnhd
      obtain ⟨j | j, hj⟩ := hnhd
      · have hc := (exists_straightFun_inl_eq_zero_iff hx).1 ⟨j, hj⟩
        refine ⟨_, hmkFace x hx hc, ?_⟩
        rcases hc with c | c | c
        · rw [hf_wall _ ((stretch_mem_boxWall_iff _ hm _).1 (by rwa [σ.apply_symm_apply]))]
          simp
        · rw [hf_bottom (σ.symm x.1, x.2) c, σ.apply_symm_apply]
          exact Prod.ext rfl c.symm
        · linarith
      · obtain ⟨P, hP, u, hu, s, hs, he⟩ := exists_arc_eq hx j hj
        have hP' : (wordPerm w).symm P < m + 2 * r := by
          by_contra hc
          have := h.perm_eq _ (not_lt.1 hc)
          rw [Equiv.apply_symm_apply] at this
          omega
        obtain ⟨b, hb, v, hv, t, ht, he'⟩ :=
          exists_chainMap_eq_bottomPoint h (hopen _ hP') hu hs
        refine hmkTube hb hv ht (he'.trans ?_)
        rw [bottomPoint, he, abs_of_neg hneg, neg_neg]
    · have hgt : -1 < x.2 := by linarith
      rw [mem_carrier_iff_symm w hgt] at hx
      rw [notMem_nhds_carrier_iff_symm w hgt, straight_notMem_nhds_iff hx] at hnhd
      obtain ⟨j | j, hj⟩ := hnhd
      · have hc := (exists_straightFun_inl_eq_zero_iff hx).1 ⟨j, hj⟩
        refine ⟨_, hmkFace _ hx hc, ?_⟩
        rcases hc with c | c | c
        · have hfix := (twistHomeo_of_mem_boxWall w c).1
          rw [Homeomorph.apply_symm_apply] at hfix
          rw [hf_wall _ ((stretch_mem_boxWall_iff _ hm _).1 (by rwa [σ.apply_symm_apply]))]
          simp only [σ.apply_symm_apply]
          exact Prod.ext hfix.symm rfl
        · simp only at c
          linarith
        · rw [hf_top (σ.symm ((twistHomeo w).symm x.1), x.2) c, σ.apply_symm_apply,
            Homeomorph.apply_symm_apply]
          exact Prod.ext rfl c.symm
      · obtain ⟨P, hP, u, hu, s, hs, he⟩ := exists_arc_eq hx j hj
        obtain ⟨b, hb, v, hv, t, ht, he'⟩ := exists_chainMap_eq_topPoint h (hopen _ hP) hu hs
        refine hmkTube hb hv ht (he'.trans ?_)
        simp [topPoint, he, abs_of_nonneg hpos]
  -- injectivity
  have hinj : InjOn f (frontier (solid m)) := by
    intro q hq q' hq' he
    have hlev : ∀ q ∈ frontier (solid m), ((f q).2 = -2 ∨ (f q).2 = 2 → q.2 = -2 ∨ q.2 = 2) ∧
        ((q.2 = -2 ∨ q.2 = 2) → (f q).2 = q.2) := by
      intro q hq
      refine ⟨fun hv => ?_, fun hz => ?_⟩
      · rcases hkind q hq with hz | ⟨-, hp | ⟨k, hk, he⟩⟩
        · exact hz
        · rwa [hf_wall q hp] at hv
        · obtain ⟨hn, ht⟩ :=
            tubeMap_param (w := w) (a := k.val) hk (mem_frontier_solid_cases.1 hq).1.2
          obtain ⟨h1, h2⟩ := chainMap_snd h k.isLt hn ht
          have hN : (0 : ℝ) ≤ (chainLength m (wordPerm w) k.val : ℝ) := Nat.cast_nonneg _
          rw [he, tubeMap] at hv
          rcases hv with hv | hv
          · exact Or.inl (by have := h2 hv; nlinarith)
          · exact Or.inr (by have := h1 hv; nlinarith)
      · rcases hz with hz | hz
        · rw [hf_bottom q hz, hz]
        · rw [hf_top q hz, hz]
    rcases hkind q hq with hz | ⟨hz, hcase⟩
    · have hz' := (hlev q' hq').1 (by rw [← he, (hlev q hq).2 hz]; exact hz)
      have hzz : q.2 = q'.2 := by rw [← (hlev q hq).2 hz, ← (hlev q' hq').2 hz', he]
      rcases hz with hz | hz
      · rw [hf_bottom q hz, hf_bottom q' (hzz ▸ hz)] at he
        exact Prod.ext (σ.injective (Prod.mk.inj he).1) hzz
      · rw [hf_top q hz, hf_top q' (hzz ▸ hz)] at he
        exact Prod.ext (σ.injective ((twistHomeo w).injective (Prod.mk.inj he).1)) hzz
    · rcases hkind q' hq' with hz' | ⟨-, hcase'⟩
      · have := (hlev q hq).1 (by rw [he, (hlev q' hq').2 hz']; exact hz')
        tauto
      have hoff : ∀ (y : ℂ × ℝ) (k : Fin m), y ∈ frontier (solid m) →
          ‖y.1 - (k.val : ℂ)‖ = 1 / 8 → f y = tubeMap w k.val (y.1 - (k.val : ℂ)) y.2 →
          (f y).1 ∉ boxWall (m + 2 * r) := fun y k hy hk e => by
        obtain ⟨hn, ht⟩ :=
          tubeMap_param (w := w) (a := k.val) hk (mem_frontier_solid_cases.1 hy).1.2
        rw [e]
        exact (chainMap_mem_boundary h k.isLt hn ht).2
      rcases hcase with hp | ⟨k, hk, e⟩ <;> rcases hcase' with hp' | ⟨k', hk', e'⟩
      · rw [hf_wall q hp, hf_wall q' hp'] at he
        exact Prod.ext (σ.injective (Prod.mk.inj he).1) (Prod.mk.inj he).2
      · refine absurd ?_ (hoff q' k' hq' hk' e')
        rw [← he, hf_wall q hp]
        exact (stretch_mem_boxWall_iff _ hm _).2 hp
      · refine absurd ?_ (hoff q k hq hk e)
        rw [he, hf_wall q' hp']
        exact (stretch_mem_boxWall_iff _ hm _).2 hp'
      · rw [e, e'] at he
        obtain ⟨hn, ht⟩ :=
          tubeMap_param (w := w) (a := k.val) hk (mem_frontier_solid_cases.1 hq).1.2
        obtain ⟨hn', ht'⟩ :=
          tubeMap_param (w := w) (a := k'.val) hk' (mem_frontier_solid_cases.1 hq').1.2
        obtain ⟨hkk, hv, htt⟩ := chainMap_inj h k.isLt k'.isLt hn hn' ht ht' he
        obtain rfl : k = k' := Fin.ext hkk
        have hN : (0 : ℝ) ≤ (chainLength m (wordPerm w) k.val : ℝ) := Nat.cast_nonneg _
        have hzz : q.2 = q'.2 := by nlinarith
        rw [hzz] at hv
        exact Prod.ext (sub_left_injective (mul_left_cancel₀ (Complex.exp_ne_zero _) hv)) hzz
  have hcont : ContinuousOn f (frontier (solid m)) :=
    continuousOn_onTubes (continuous_outerMap w) (fun k => continuous_tubeMap h k.isLt) hlevel
  let Θ : C(↥(frontier (solid m)), ↥(carrier m r w)) :=
    ⟨fun q => ⟨f q, (hval q q.2).1⟩,
      Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.1 hcont) _⟩
  have : CompactSpace ↥(frontier (solid m)) := isCompact_iff_compactSpace.1 <| by
    refine ((isCompact_Icc.reProdIm isCompact_Icc).prod isCompact_Icc).of_isClosed_subset
      (s := (Icc (-1 : ℝ) ((m : ℝ) - 1 / 8) ×ℂ Icc (-3 : ℝ) 3) ×ˢ Icc (-2 : ℝ) 2)
      isClosed_frontier fun q hq => ?_
    obtain ⟨⟨⟨hb, -⟩, hz⟩, -⟩ := mem_frontier_solid_cases.1 hq
    exact ⟨hb, hz⟩
  refine ⟨Θ, (Continuous.isClosedEmbedding Θ.continuous fun q q' e =>
      Subtype.ext (hinj q.2 q'.2 (congrArg Subtype.val e))).isEmbedding, ?_,
    fun x hx => hf_bottom _ hx, fun x hx => hf_top _ hx, fun x hx => hf_wall _ hx⟩
  rw [manifoldBoundary_carrier]
  ext x
  constructor
  · rintro ⟨q, rfl⟩
    exact (hval q q.2).2
  · intro hx
    obtain ⟨q, hq, he⟩ := hsurj x.1 x.2 hx
    exact ⟨⟨q, hq⟩, Subtype.ext he⟩

end Word

end PlatExterior

end Braid
