import Canon.Lemmas.DiscEmbedding.Grope.TorusSources
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Topology.Homotopy.Path

/-!
# Loops on the dual tori

On a once punctured torus the loop round the puncture is the commutator of the two lines, after
moving the base point. A line or a normal circle of a normal circle torus is homotopic, after
moving the base point, to the same loop at any other radius, angle and position, in any set which
holds the punctured tube between the radii.

## Main results

* `DiscEmbedding.exists_whisker_of_convex`: loops along one period from two points of a convex set.
* `DiscEmbedding.exists_whisker_puncture`: the puncture loop is the commutator.
-/

open Set Metric Function Complex
open scoped unitInterval

noncomputable section

namespace DiscEmbedding

section Convex

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E]
  [ContinuousSMul ℝ E] {X : Type*} [TopologicalSpace X] {K : Set E} {g : E → X}

/-- Two paths read in a convex set with the same ends there are homotopic. -/
theorem homotopic_of_convex (hK : Convex ℝ K) (hg : ContinuousOn g K) {x y : X}
    {γ γ' : Path x y} (a a' : I → E) (ha : Continuous a) (ha' : Continuous a')
    (haK : ∀ t, a t ∈ K) (ha'K : ∀ t, a' t ∈ K) (hγ : ∀ t, γ t = g (a t))
    (hγ' : ∀ t, γ' t = g (a' t)) (h0 : a 0 = a' 0) (h1 : a 1 = a' 1) : γ.Homotopic γ' := by
  have hmem : ∀ p : I × I, (1 - (p.1 : ℝ)) • a p.2 + (p.1 : ℝ) • a' p.2 ∈ K := fun p =>
    hK (haK _) (ha'K _) (by linarith [p.1.2.2]) p.1.2.1 (by ring)
  refine ⟨{
    toFun := fun p => g ((1 - (p.1 : ℝ)) • a p.2 + (p.1 : ℝ) • a' p.2)
    continuous_toFun := hg.comp_continuous
      (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (ha.comp continuous_snd)).add
          ((continuous_subtype_val.comp continuous_fst).smul (ha'.comp continuous_snd))) hmem
    map_zero_left := fun t => by simp [hγ]
    map_one_left := fun t => by simp [hγ']
    prop' := ?_ }⟩
  intro s t ht
  rcases ht with rfl | rfl
  · simp [← h0, hγ, ← add_smul]
  · simp [← h1, hγ, ← add_smul]

/-- A concatenation of two paths read in a convex set is homotopic to any path read there between
the same ends. -/
theorem homotopic_trans_of_convex (hK : Convex ℝ K) (hg : ContinuousOn g K) {x y z : X}
    {γ₁ : Path x y} {γ₂ : Path y z} {γ : Path x z} (a₁ a₂ a : I → E) (h₁ : Continuous a₁)
    (h₂ : Continuous a₂) (h : Continuous a) (h₁K : ∀ t, a₁ t ∈ K) (h₂K : ∀ t, a₂ t ∈ K)
    (hK' : ∀ t, a t ∈ K) (hγ₁ : ∀ t, γ₁ t = g (a₁ t)) (hγ₂ : ∀ t, γ₂ t = g (a₂ t))
    (hγ : ∀ t, γ t = g (a t)) (h12 : a₁ 1 = a₂ 0) (h0 : a₁ 0 = a 0) (h1 : a₂ 1 = a 1) :
    (γ₁.trans γ₂).Homotopic γ := by
  let P₁ : Path (a₁ 0) (a₁ 1) := ⟨⟨a₁, h₁⟩, rfl, rfl⟩
  let P₂ : Path (a₁ 1) (a₂ 1) := ⟨⟨a₂, h₂⟩, h12.symm, rfl⟩
  refine homotopic_of_convex hK hg (P₁.trans P₂) a (P₁.trans P₂).continuous h (fun t => ?_) hK'
    (fun t => ?_) hγ (by rw [(P₁.trans P₂).source, h0]) (by rw [(P₁.trans P₂).target, h1])
  · rw [Path.trans_apply]
    split_ifs
    exacts [h₁K _, h₂K _]
  · rw [Path.trans_apply, Path.trans_apply]
    split_ifs
    exacts [hγ₁ _, hγ₂ _]

/-- The loops along one period `l` from two points of a convex set on which the map is periodic
are homotopic after moving the base point along the segment. -/
theorem exists_whisker_of_convex (hK : Convex ℝ K) (hg : ContinuousOn g K) {p q l : E}
    (hp : p ∈ K) (hpl : p + l ∈ K) (hq : q ∈ K) (hql : q + l ∈ K)
    (hper : ∀ x ∈ K, x + l ∈ K → g (x + l) = g x) {γ : Path (g p) (g p)} {γ' : Path (g q) (g q)}
    (hγ : ∀ t : I, γ t = g (p + (t : ℝ) • l)) (hγ' : ∀ t : I, γ' t = g (q + (t : ℝ) • l)) :
    ∃ w : Path (g p) (g q), (∀ t : I, w t = g (p + (t : ℝ) • (q - p))) ∧
      γ.Homotopic ((w.trans γ').trans w.symm) := by
  have hline : ∀ {a b : E}, a ∈ K → a + b ∈ K → ∀ t : I, a + (t : ℝ) • b ∈ K := fun {a b} ha hb t =>
    hK.add_smul_mem ha hb ⟨t.2.1, t.2.2⟩
  have hc : ∀ a b : E, Continuous fun t : I => a + (t : ℝ) • b := fun a b =>
    continuous_const.add (continuous_subtype_val.smul continuous_const)
  have hpq : p + (q - p) = q := add_sub_cancel p q
  let w : Path (g p) (g q) :=
    ⟨⟨fun t => g (p + (t : ℝ) • (q - p)),
      hg.comp_continuous (hc p (q - p)) (hline hp (by rwa [hpq]))⟩, by simp, by simp⟩
  let d : Path (g p) (g q) :=
    ⟨⟨fun t => g (p + (t : ℝ) • (q + l - p)),
      hg.comp_continuous (hc p (q + l - p)) (hline hp (by simpa using hql))⟩,
      by simp, by simpa using hper q hq hql⟩
  refine ⟨w, fun t => rfl, Path.Homotopic.symm ?_⟩
  refine Path.Homotopic.trans (Path.Homotopic.hcomp
    (homotopic_trans_of_convex hK hg (γ₁ := w) (γ₂ := γ') (γ := d) _ _ _ (hc p (q - p)) (hc q l)
      (hc p (q + l - p)) (hline hp (by rwa [hpq])) (hline hq hql)
      (hline hp (by simpa using hql)) (fun t => rfl) hγ' (fun t => rfl) (by simp) (by simp)
      (by simp)) (Path.Homotopic.refl w.symm)) ?_
  refine homotopic_trans_of_convex hK hg (γ₁ := d) (γ₂ := w.symm)
    (fun t => p + (t : ℝ) • (q + l - p)) (fun t => q + l + (t : ℝ) • (p - q))
    (fun t => p + (t : ℝ) • l) (hc p _) (hc (q + l) _) (hc p l) (hline hp (by simpa using hql))
    (hline hql (by rwa [show q + l + (p - q) = p + l by abel])) (hline hp hpl) (fun t => rfl)
    (fun t => ?_) hγ (by simp) (by simp) (by simp; abel)
  have hb : (1 - (t : ℝ)) • (q - p) + p = q + (t : ℝ) • (p - q) := by
    rw [sub_smul, one_smul, smul_sub, smul_sub]
    abel
  have hm : q + (t : ℝ) • (p - q) ∈ K := hline hq (by rwa [add_sub_cancel]) t
  have hm' : q + (t : ℝ) • (p - q) + l ∈ K := by
    rw [add_right_comm]
    exact hline hql (by rwa [show q + l + (p - q) = p + l by abel]) t
  show g (p + ((σ t : I) : ℝ) • (q - p)) = _
  rw [unitInterval.coe_symm_eq, add_comm p, hb, ← hper _ hm hm', add_right_comm]

end Convex

/-- The plane minus the open discs of radius `r` about the Gaussian integers. -/
def puncturedPlane (r : ℝ) : Set ℂ := {z | ∀ l ∈ gaussLattice, r ≤ ‖z - l‖}

/-- A non-zero Gaussian integer has norm at least one. -/
theorem one_le_norm_of_mem_gaussLattice {l : ℂ} (hl : l ∈ gaussLattice) (h0 : l ≠ 0) :
    1 ≤ ‖l‖ := by
  obtain ⟨⟨m, hm⟩, n, hn⟩ := mem_gaussLattice.1 hl
  by_cases h : m = 0
  · have hn0 : n ≠ 0 := fun h' => h0 (Complex.ext (by simp [hm, h]) (by simp [hn, h']))
    refine le_trans ?_ (abs_im_le_norm l)
    rw [hn, ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hn0
  · refine le_trans ?_ (abs_re_le_norm l)
    rw [hm, ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs h

/-- An annulus about the puncture at `0` lies in the punctured plane. -/
theorem mem_puncturedPlane {r : ℝ} (hr : r ≤ 1 / 4) {z : ℂ} (h : r ≤ ‖z‖) (h' : ‖z‖ ≤ 3 / 4) :
    z ∈ puncturedPlane r := fun l hl => by
  by_cases h0 : l = 0
  · simpa [h0] using h
  · linarith [norm_sub_norm_le l z, norm_sub_rev l z, one_le_norm_of_mem_gaussLattice hl h0]

/-- A turn in terms of its sine and cosine. -/
theorem circlePoint_eq (θ : ℝ) : circlePoint θ =
    (Real.cos (2 * Real.pi * θ) : ℂ) + (Real.sin (2 * Real.pi * θ) : ℂ) * Complex.I := by
  rw [circlePoint, exp_mul_I, ← ofReal_cos, ← ofReal_sin]

/-- A quarter turn is `I`. -/
theorem circlePoint_quarter : circlePoint (1 / 4) = Complex.I := by
  rw [circlePoint_eq, show 2 * Real.pi * (1 / 4) = Real.pi / 2 by ring]
  simp

variable {X : Type*} [TopologicalSpace X] {f : ℂ → X} {r : ℝ}

/-- The lower side of the fundamental square, turned by `k`, is homotopic in the punctured plane
to the arc with the same ends. -/
theorem homotopic_side_arc (hr : 0 < r) (hr' : r ≤ 1 / 4) (hf : ContinuousOn f (puncturedPlane r))
    {c : ℂ} (hc : c = -(1 + Complex.I) / 2) {k : ℂ} (hk : ‖k‖ = 1) {x : X} {γ γ' : Path x x}
    (hγ : ∀ t : I, γ t = f (k * (c + ((t : ℝ) : ℂ))))
    (hγ' : ∀ t : I, γ' t = f (k * (c * circlePoint ((t : ℝ) / 4)))) : γ.Homotopic γ' := by
  set K : Set ℂ := closedBall 0 (3 / 4) ∩ {z : ℂ | z.im ≤ -(1 / 2)}
  have hK : Convex ℝ K :=
    (convex_closedBall _ _).inter (convex_halfSpace_le imCLM.isLinear _)
  have hmaps : MapsTo (fun z => k * z) K (puncturedPlane r) := fun z hz => by
    have h1 : 1 / 2 ≤ |z.im| := by
      rw [abs_of_nonpos (by linarith [hz.2.out])]
      linarith [hz.2.out]
    refine mem_puncturedPlane hr' ?_ ?_ <;> rw [norm_mul, hk, one_mul]
    · linarith [abs_im_le_norm z]
    · exact mem_closedBall_zero_iff.1 hz.1
  have hmem : ∀ z : ℂ, normSq z ≤ 1 / 2 → z.im ≤ -(1 / 2) → z ∈ K := fun z h1 h2 => by
    refine ⟨mem_closedBall_zero_iff.2 ?_, h2⟩
    have := Complex.normSq_eq_norm_sq z
    nlinarith [norm_nonneg z]
  refine homotopic_of_convex hK (hf.comp (continuous_const.mul continuous_id).continuousOn hmaps)
    (fun t : I => c + ((t : ℝ) : ℂ)) (fun t : I => c * circlePoint ((t : ℝ) / 4)) (by fun_prop)
    ?_ (fun t => ?_) (fun t => ?_) hγ hγ' ?_ ?_
  · unfold circlePoint
    fun_prop
  · refine hmem _ ?_ (by simp [hc]; norm_num)
    rw [normSq_apply]
    simp [hc]
    nlinarith [t.2.1, t.2.2]
  · have h0 : 0 ≤ 2 * Real.pi * ((t : ℝ) / 4) := by
      have := t.2.1
      positivity
    have h1 : 2 * Real.pi * ((t : ℝ) / 4) ≤ Real.pi / 2 := by
      nlinarith [Real.pi_pos, t.2.2]
    have hcos := Real.cos_nonneg_of_neg_pi_div_two_le_of_le
      (x := 2 * Real.pi * ((t : ℝ) / 4)) (by linarith [Real.pi_pos]) h1
    have hsin := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos])
    have hsq := Real.sin_sq_add_cos_sq (2 * Real.pi * ((t : ℝ) / 4))
    refine hmem _ (le_of_eq ?_) ?_
    · rw [map_mul, Complex.normSq_eq_norm_sq (circlePoint _), norm_circlePoint, normSq_apply]
      simp [hc]
      norm_num
    · rw [circlePoint_eq, hc]
      simp [- ofReal_cos, - ofReal_sin]
      nlinarith [Real.cos_le_one (2 * Real.pi * ((t : ℝ) / 4)),
        Real.sin_le_one (2 * Real.pi * ((t : ℝ) / 4))]
  · simp [circlePoint]
  · simp only [Set.Icc.coe_one]
    rw [circlePoint_quarter, hc]
    simp [Complex.ext_iff]
    norm_num

/-- **The puncture loop is the commutator of the two lines.** On a map of the punctured plane
with the Gaussian integers as periods, the lines `u`, `v` from the corner `c` of the square about
`0` have as commutator the circle round `0`, with a whisker to it. -/
theorem exists_whisker_puncture (hr : 0 < r) (hr' : r ≤ 1 / 4)
    (hf : ContinuousOn f (puncturedPlane r))
    (hper : ∀ z ∈ puncturedPlane r, ∀ l ∈ gaussLattice, f (z + l) = f z)
    {c : ℂ} (hc : c = -(1 + Complex.I) / 2)
    {u v : Path (f c) (f c)} (hu : ∀ t : I, u t = f (c + ((t : ℝ) : ℂ)))
    (hv : ∀ t : I, v t = f (c + ((t : ℝ) : ℂ) * Complex.I))
    {circ : Path (f r) (f r)} (hcirc : ∀ t : I, circ t = f (r * circlePoint t)) :
    ∃ w : Path (f c) (f r),
      ((u.trans v).trans (u.symm.trans v.symm)).Homotopic ((w.trans circ).trans w.symm) := by
  set R : ℝ := Real.sqrt 2 / 2 with hR
  have hR0 : 0 < R := by positivity
  have hR2 : R ≤ 3 / 4 := by
    have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    nlinarith [Real.sqrt_nonneg 2]
  have hR1 : r ≤ R := by
    have h : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.2 one_le_two
    linarith [show R = Real.sqrt 2 / 2 from hR]
  set K : Set (ℝ × ℝ) := Icc r R ×ˢ univ
  have hK : Convex ℝ K := (convex_Icc r R).prod convex_univ
  have hmaps : MapsTo polarPoint K (puncturedPlane r) := fun q hq => by
    refine mem_puncturedPlane hr' ?_ ?_ <;> rw [norm_polarPoint (hr.le.trans hq.1.1)]
    exacts [hq.1.1, hq.1.2.trans hR2]
  have hg : ContinuousOn (f ∘ polarPoint) K :=
    hf.comp contDiff_polarPoint.continuous.continuousOn hmaps
  have hP : ∀ s : ℝ, polarPoint (R, -(3 / 8) + s) = c * circlePoint s := fun s => by
    rw [polarPoint, circlePoint_add, ← mul_assoc]
    congr 1
    rw [circlePoint_eq, show 2 * Real.pi * -(3 / 8) = -(Real.pi - Real.pi / 4) by ring,
      Real.cos_neg, Real.sin_neg, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_four,
      Real.sin_pi_div_four, hc]
    have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    refine Complex.ext ?_ ?_ <;> simp [hR] <;> nlinarith
  have hquarter : ∀ n : ℕ, circlePoint ((n : ℝ) / 4) = Complex.I ^ n := fun n => by
    induction n with
    | zero => simp [circlePoint]
    | succ n ih =>
      rw [pow_succ, ← ih, ← circlePoint_quarter, ← circlePoint_add]
      congr 1
      push_cast
      ring
  have hcW : c ∈ puncturedPlane r := by
    have h := hmaps (show (R, -(3 / 8 : ℝ) + 0) ∈ K from ⟨⟨hR1, le_rfl⟩, trivial⟩)
    rw [hP] at h
    simpa [circlePoint] using h
  have hlat : ∀ m n : ℤ, (m : ℂ) + (n : ℂ) * Complex.I ∈ gaussLattice := fun m n =>
    mem_gaussLattice.2 ⟨⟨m, by simp⟩, n, by simp⟩
  have hcorner : ∀ n : ℕ, f (c * circlePoint ((n : ℝ) / 4)) = f c := by
    have hI : ∀ n : ℕ, c * Complex.I ^ n - c ∈ gaussLattice := fun n => by
      induction n with
      | zero => simp
      | succ n ih =>
        have hmul : ∀ z ∈ gaussLattice, z * Complex.I ∈ gaussLattice := fun z hz => by
          obtain ⟨⟨m, hm⟩, k, hk⟩ := mem_gaussLattice.1 hz
          exact mem_gaussLattice.2 ⟨⟨-k, by simp [hk]⟩, m, by simp [hm]⟩
        have hd : c * Complex.I - c ∈ gaussLattice := by
          convert hlat 1 0 using 1
          rw [hc]
          refine Complex.ext ?_ ?_ <;> norm_num
        have := add_mem (hmul _ ih) hd
        rwa [show (c * Complex.I ^ n - c) * Complex.I + (c * Complex.I - c) =
          c * Complex.I ^ (n + 1) - c by ring] at this
    intro n
    rw [hquarter, ← add_sub_cancel c (c * Complex.I ^ n), hper c hcW _ (hI n)]
  have hlift : ∀ a b : ℝ, Continuous fun t : I => (R, a + (t : ℝ) * b) := fun a b => by fun_prop
  have hliftK : ∀ a : ℝ, (R, a) ∈ K := fun a => ⟨⟨hR1, le_rfl⟩, trivial⟩
  -- the arc of length `b` turns from the angle `a`, as a loop at the corner
  have mk : ∀ a b : ℝ, f (polarPoint (R, a)) = f c → f (polarPoint (R, a + b)) = f c →
      ∃ γ : Path (f c) (f c), ∀ t : I, γ t = f (polarPoint (R, a + (t : ℝ) * b)) := by
    intro a b h0 h1
    exact ⟨⟨⟨_, hg.comp_continuous (hlift a b) fun t => hliftK _⟩, by simpa using h0,
      by simpa using h1⟩, fun t => rfl⟩
  have hend : ∀ n : ℕ, f (polarPoint (R, -(3 / 8) + (n : ℝ) / 4)) = f c := fun n => by
    rw [hP, hcorner]
  obtain ⟨A₀, hA₀⟩ := mk (-(3 / 8)) (1 / 4) (by simpa using hend 0) (by simpa using hend 1)
  obtain ⟨A₁, hA₁⟩ := mk (-(3 / 8) + 1 / 4) (1 / 4) (by simpa using hend 1)
    (by convert hend 2 using 4; norm_num)
  obtain ⟨A₂, hA₂⟩ := mk (-(3 / 8) + 2 / 4) (1 / 4) (by simpa using hend 2)
    (by convert hend 3 using 4; norm_num)
  obtain ⟨A₃, hA₃⟩ := mk (-(3 / 8) + 3 / 4) (1 / 4) (by simpa using hend 3)
    (by convert hend 4 using 4; norm_num)
  obtain ⟨B₀, hB₀⟩ := mk (-(3 / 8)) (1 / 2) (by simpa using hend 0)
    (by convert hend 2 using 4; norm_num)
  obtain ⟨B₂, hB₂⟩ := mk (-(3 / 8) + 2 / 4) (1 / 2) (by simpa using hend 2)
    (by convert hend 4 using 4; norm_num)
  obtain ⟨L, hL⟩ := mk (-(3 / 8)) 1 (by simpa using hend 0) (by convert hend 4 using 4; norm_num)
  have hside : ∀ (n : ℕ) (γ A : Path (f c) (f c)),
      (∀ t : I, γ t = f (Complex.I ^ n * (c + ((t : ℝ) : ℂ)))) →
      (∀ t : I, A t = f (polarPoint (R, -(3 / 8) + (n : ℝ) / 4 + (t : ℝ) * (1 / 4)))) →
      γ.Homotopic A := fun n γ A hγ hA => by
    refine homotopic_side_arc hr hr' hf hc (k := Complex.I ^ n) (by simp) hγ fun t => ?_
    rw [hA, add_assoc, hP, circlePoint_add, hquarter, mul_one_div]
    congr 1
    ring
  have hsq : ∀ t : I, c + ((t : ℝ) : ℂ) ∈ puncturedPlane r ∧
      c + ((t : ℝ) : ℂ) * Complex.I ∈ puncturedPlane r := fun t => by
    constructor <;> refine mem_puncturedPlane hr' ?_ ?_
    · refine le_trans ?_ (abs_im_le_norm _)
      rw [hc]; simp; norm_num; linarith
    · rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_le_iff, hc]
      refine ⟨by norm_num, ?_⟩
      simp
      nlinarith [t.2.1, t.2.2]
    · refine le_trans ?_ (abs_re_le_norm _)
      rw [hc]; simp; norm_num; linarith
    · rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_le_iff, hc]
      refine ⟨by norm_num, ?_⟩
      simp
      nlinarith [t.2.1, t.2.2]
  have e₀ : u.Homotopic A₀ := hside 0 u A₀ (fun t => by simp [hu]) (fun t => by simp [hA₀])
  have e₁ : v.Homotopic A₁ := hside 1 v A₁ (fun t => by
    rw [hv, pow_one, show Complex.I * (c + ((t : ℝ) : ℂ)) =
      c + ((t : ℝ) : ℂ) * Complex.I + (((1 : ℤ) : ℂ) + ((0 : ℤ) : ℂ) * Complex.I) by
        rw [hc]; refine Complex.ext ?_ ?_ <;> norm_num,
      hper _ (hsq t).2 _ (hlat 1 0)]) (fun t => by simp [hA₁])
  have e₂ : u.symm.Homotopic A₂ := hside 2 u.symm A₂ (fun t => by
    rw [Path.symm_apply, comp_apply, hu, show Complex.I ^ 2 * (c + ((t : ℝ) : ℂ)) =
      c + ((σ t : ℝ) : ℂ) + (((0 : ℤ) : ℂ) + ((1 : ℤ) : ℂ) * Complex.I) by
        rw [hc]
        refine Complex.ext ?_ ?_ <;> norm_num
        ring,
      hper _ (hsq (σ t)).1 _ (hlat 0 1)]) (fun t => by simp [hA₂])
  have e₃ : v.symm.Homotopic A₃ := hside 3 v.symm A₃ (fun t => by
    rw [Path.symm_apply, comp_apply, hv]
    congr 1
    rw [hc]
    refine Complex.ext ?_ ?_ <;> norm_num [pow_succ]
    ring) (fun t => by simp [hA₃])
  have j₀ : (A₀.trans A₁).Homotopic B₀ :=
    homotopic_trans_of_convex hK hg (fun t : I => (R, -(3 / 8) + (t : ℝ) * (1 / 4)))
      (fun t : I => (R, -(3 / 8) + 1 / 4 + (t : ℝ) * (1 / 4)))
      (fun t : I => (R, -(3 / 8) + (t : ℝ) * (1 / 2))) (hlift _ _) (hlift _ _) (hlift _ _)
      (fun t => hliftK _) (fun t => hliftK _) (fun t => hliftK _) hA₀ hA₁ hB₀ (by simp) (by simp)
      (by simp; norm_num)
  have j₂ : (A₂.trans A₃).Homotopic B₂ :=
    homotopic_trans_of_convex hK hg (fun t : I => (R, -(3 / 8) + 2 / 4 + (t : ℝ) * (1 / 4)))
      (fun t : I => (R, -(3 / 8) + 3 / 4 + (t : ℝ) * (1 / 4)))
      (fun t : I => (R, -(3 / 8) + 2 / 4 + (t : ℝ) * (1 / 2))) (hlift _ _) (hlift _ _) (hlift _ _)
      (fun t => hliftK _) (fun t => hliftK _) (fun t => hliftK _) hA₂ hA₃ hB₂
      (by simp; norm_num) (by simp) (by simp; norm_num)
  have j : (B₀.trans B₂).Homotopic L :=
    homotopic_trans_of_convex hK hg (fun t : I => (R, -(3 / 8) + (t : ℝ) * (1 / 2)))
      (fun t : I => (R, -(3 / 8) + 2 / 4 + (t : ℝ) * (1 / 2)))
      (fun t : I => (R, -(3 / 8) + (t : ℝ) * 1)) (hlift _ _) (hlift _ _) (hlift _ _)
      (fun t => hliftK _) (fun t => hliftK _) (fun t => hliftK _) hB₀ hB₂ hL
      (by simp; norm_num) (by simp) (by simp; norm_num)
  have hL' : ((u.trans v).trans (u.symm.trans v.symm)).Homotopic L :=
    ((Path.Homotopic.hcomp (Path.Homotopic.hcomp e₀ e₁) (Path.Homotopic.hcomp e₂ e₃)).trans
      (Path.Homotopic.hcomp j₀ j₂)).trans j
  -- move the circle of radius `R` from the corner to the radius `r` and angle zero
  have hp : (f ∘ polarPoint) (R, -(3 / 8)) = f c := by simpa using hend 0
  have hq : (f ∘ polarPoint) (r, 0) = f r := by simp [polarPoint, circlePoint]
  obtain ⟨w, -, hw⟩ := exists_whisker_of_convex hK hg (p := (R, -(3 / 8))) (q := (r, 0))
    (l := (0, 1)) (hliftK _) (by simpa using hliftK _) ⟨⟨le_rfl, hR1⟩, trivial⟩
    (by simpa using ⟨⟨le_rfl, hR1⟩, trivial⟩)
    (fun x hx _ => by
      simp [comp_apply, polarPoint, circlePoint_add,
        (circlePoint_eq_one_iff (θ := 1)).2 ⟨1, by simp⟩])
    (γ := L.cast hp hp) (γ' := circ.cast hq hq)
    (fun t => by simp [hL]) (fun t => by simp [polarPoint]; exact hcirc t)
  exact ⟨w.cast hp.symm hq.symm, hL'.trans hw⟩

open scoped Manifold ContDiff

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {J : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

end DiscEmbedding
