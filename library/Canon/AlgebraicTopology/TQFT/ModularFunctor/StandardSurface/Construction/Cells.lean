import Canon.AlgebraicTopology.TQFT.ModularFunctor.StandardSurface.Construction.Base
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Topology.GDelta.MetrizableSpace

noncomputable section
open Set Topology Complex ComplexConjugate ExtendedSurface ModularFunctor
open ModularFunctor.LabelSet
open scoped Real unitInterval Classical

namespace StandardSurfaceConstruction

open Raw

open Filter

namespace Cells

/-- a point of a real-parametrised continuous path in a neighbourhood persists slightly beyond -/
lemma exists_gt_of_mem_interior {C : Set ℂ} {p d : ℂ} {L : ℝ} (h : p + L • d ∈ interior C) :
    ∃ μ > L, p + μ • d ∈ C := by
  have hc : Continuous fun μ : ℝ => p + μ • d := by fun_prop
  have h1 : ∀ᶠ μ in 𝓝 L, p + μ • d ∈ C :=
    hc.continuousAt.preimage_mem_nhds (mem_interior_iff_mem_nhds.mp h)
  obtain ⟨μ, hμ, hμL⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Ioi L ∈ 𝓝[>] L)).exists
  exact ⟨μ, hμL, hμ⟩

lemma ray_hit {C : Set ℂ} {p : ℂ} (hC : IsCompact C) (hp : p ∈ interior C) {d : ℂ}
    (hd : d ≠ 0) : ∃ L > 0, p + L • d ∈ frontier C ∧ ∀ μ : ℝ, 0 ≤ μ → p + μ • d ∈ C → μ ≤ L := by
  set S : Set ℝ := {μ | 0 ≤ μ ∧ p + μ • d ∈ C} with hS
  obtain ⟨M, hM⟩ := hC.isBounded.exists_norm_le
  have hdn : 0 < ‖d‖ := norm_pos_iff.mpr hd
  have hbdd : BddAbove S := by
    refine ⟨(M + ‖p‖) / ‖d‖, fun μ hμ => ?_⟩
    rw [le_div_iff₀ hdn]
    have h1 := hM _ hμ.2
    have h2 : ‖μ • d‖ ≤ ‖p + μ • d‖ + ‖p‖ := by
      have := norm_sub_le (p + μ • d) p
      simpa [add_sub_cancel_left] using this
    rw [norm_smul, Real.norm_of_nonneg hμ.1] at h2
    linarith
  have hne : S.Nonempty := ⟨0, le_rfl, by simpa using interior_subset hp⟩
  have hcl : IsClosed S := by
    apply IsClosed.inter isClosed_Ici
    exact hC.isClosed.preimage (by fun_prop)
  have hL : sSup S ∈ S := hcl.csSup_mem hne hbdd
  have hmax : ∀ μ : ℝ, 0 ≤ μ → p + μ • d ∈ C → μ ≤ sSup S := fun μ h0 h1 =>
    le_csSup hbdd ⟨h0, h1⟩
  refine ⟨sSup S, ?_, ?_, hmax⟩
  · obtain ⟨μ, hμ, hμC⟩ := exists_gt_of_mem_interior (L := 0) (d := d) (by simpa using hp)
    exact lt_of_lt_of_le hμ (hmax μ hμ.le hμC)
  · rw [hC.isClosed.frontier_eq]
    refine ⟨hL.2, fun hint => ?_⟩
    obtain ⟨μ, hμ, hμC⟩ := exists_gt_of_mem_interior hint
    exact absurd (hmax μ (hL.1.trans hμ.le) hμC) (not_le.mpr hμ)

lemma cone_exists {C : Set ℂ} {p : ℂ} (hC : IsCompact C) (hp : p ∈ interior C) (z : ℂ)
    (hz : z ∈ C) : ∃ t ∈ Icc (0 : ℝ) 1, ∃ y ∈ frontier C,
      z = ((1 - t : ℝ) : ℂ) * p + (t : ℂ) * y := by
  by_cases hzp : z = p
  · obtain ⟨L, -, hL, -⟩ := ray_hit hC hp (one_ne_zero (α := ℂ))
    exact ⟨0, ⟨le_rfl, zero_le_one⟩, _, hL, by simp [hzp]⟩
  · have hd : z - p ≠ 0 := sub_ne_zero.mpr hzp
    obtain ⟨L, hL0, hL, hmax⟩ := ray_hit hC hp hd
    have h1 : 1 ≤ L := hmax 1 zero_le_one (by simpa using hz)
    refine ⟨1 / L, ⟨by positivity, by rw [div_le_one hL0]; exact h1⟩, _, hL, ?_⟩
    rw [Complex.real_smul]
    have : (L : ℂ) ≠ 0 := by exact_mod_cast hL0.ne'
    push_cast
    field_simp
    ring

lemma cone_key {C : Set ℂ} {p : ℂ} (hconv : Convex ℝ C) (hp : p ∈ interior C) {t t' : ℝ}
    {y y' : ℂ} (ht : 0 < t) (htt : t < t') (hy : y ∈ closure C)
    (h : ((1 - t : ℝ) : ℂ) * p + (t : ℂ) * y = ((1 - t' : ℝ) : ℂ) * p + (t' : ℂ) * y') :
    y' ∈ interior C := by
  have ht' : 0 < t' := ht.trans htt
  have hy' : y' = (1 - t / t') • p + (t / t') • y := by
    simp only [Complex.real_smul]
    have : (t' : ℂ) ≠ 0 := by exact_mod_cast ht'.ne'
    push_cast at h ⊢
    field_simp
    linear_combination -h
  rw [hy']
  refine hconv.combo_interior_closure_mem_interior hp hy ?_ (by positivity) (by ring)
  rw [sub_pos, div_lt_one ht']; exact htt

theorem coneFacts_aux : ConeFacts := by
  intro C p hconv hC hp
  refine ⟨cone_exists hC hp, fun t t' y y' ht ht' hy hy' h => ?_⟩
  have hdis : ∀ w ∈ frontier C, w ∉ interior C := fun w hw => by
    rw [hC.isClosed.frontier_eq] at hw; exact hw.2
  have htt : t = t' := by
    rcases lt_trichotomy t t' with h1 | h1 | h1
    · exact absurd (cone_key hconv hp ht h1 (frontier_subset_closure hy) h) (hdis _ hy')
    · exact h1
    · exact absurd (cone_key hconv hp ht' h1 (frontier_subset_closure hy') h.symm) (hdis _ hy)
  subst htt
  refine ⟨rfl, ?_⟩
  have : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have h2 : (t : ℂ) * y = t * y' := by linear_combination h
  exact mul_left_cancel₀ this h2

/-- the direction of a nonzero complex number, 1 at the origin -/
def nrm (z : ℂ) : Circle :=
  if h : z = 0 then 1 else ⟨z / (‖z‖ : ℂ), mem_sphere_zero_iff_norm.2 (by simp [h])⟩

lemma nrm_spec (z : ℂ) (hz : z ≠ 0) : ((nrm z : Circle) : ℂ) = z / (‖z‖ : ℂ) := by
  simp [nrm, hz]

lemma nrm_eq (z : ℂ) (hz : z ≠ 0) : z = (‖z‖ : ℂ) * nrm z := by
  have : (‖z‖ : ℂ) ≠ 0 := by simpa using hz
  rw [nrm_spec z hz]; field_simp

lemma circle_ne_zero (w : Circle) : (w : ℂ) ≠ 0 := by
  intro h; have := Circle.norm_coe w; rw [h, norm_zero] at this; exact zero_ne_one this

lemma norm_mul_circle {t : ℝ} (ht : 0 ≤ t) (w : Circle) : ‖(t : ℂ) * w‖ = t := by
  rw [norm_mul, Circle.norm_coe, Complex.norm_real, Real.norm_of_nonneg ht, mul_one]

lemma nrm_mul {t : ℝ} (ht : 0 < t) (w : Circle) : nrm ((t : ℂ) * w) = w := by
  have h0 : (t : ℂ) * w ≠ 0 := mul_ne_zero (by exact_mod_cast ht.ne') (circle_ne_zero w)
  apply Circle.coe_injective
  rw [nrm_spec _ h0, norm_mul_circle ht.le]
  have : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  field_simp

lemma nrm_circle (w : Circle) : nrm w = w := by
  simpa using nrm_mul one_pos w

lemma nrm_contAt (z : ℂ) (hz : z ≠ 0) : ContinuousAt nrm z := by
  have hi : Topology.IsInducing ((↑) : Circle → ℂ) := Topology.IsInducing.subtypeVal
  refine hi.continuousAt_iff.2 ?_
  have : (fun z => ((nrm z : Circle) : ℂ)) =ᶠ[𝓝 z] fun z => z / (‖z‖ : ℂ) := by
    filter_upwards [isOpen_ne.mem_nhds hz] with y hy using nrm_spec y hy
  refine ContinuousAt.congr ?_ this.symm
  exact continuousAt_id.div (Complex.continuous_ofReal.comp continuous_norm).continuousAt
    (by simpa using hz)

/-- a continuous injective loop onto the frontier of a convex body gives a cell with that
boundary -/
lemma cone_homeo (hcf : ConeFacts) {C : Set ℂ} {p : ℂ} (hconv : Convex ℝ C) (hC : IsCompact C)
    (hp : p ∈ interior C) (β : Circle → ℂ) (hβc : Continuous β) (hβi : Function.Injective β)
    (hβr : range β = frontier C) :
    ∃ E : Metric.closedBall (0 : ℂ) 1 ≃ₜ C,
      ∀ (w : Circle) (z : Metric.closedBall (0 : ℂ) 1), (z : ℂ) = w → (E z : ℂ) = β w := by
  obtain ⟨hex, huniq⟩ := hcf C p hconv hC hp
  set F : ℂ → ℂ := fun z => ((1 - ‖z‖ : ℝ) : ℂ) * p + (‖z‖ : ℂ) * β (nrm z) with hF
  have hfr : ∀ w, β w ∈ frontier C := fun w => hβr ▸ mem_range_self w
  have hpf : p ∉ frontier C := fun h => by rw [hC.isClosed.frontier_eq] at h; exact h.2 hp
  have hmem : ∀ z : Metric.closedBall (0 : ℂ) 1, F z ∈ C := by
    intro z
    have hz : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
    have := hconv (interior_subset hp) (hC.isClosed.frontier_subset (hfr (nrm z)))
      (sub_nonneg.2 hz) (norm_nonneg _) (by ring)
    simpa [Complex.real_smul, hF] using this
  obtain ⟨M, hM⟩ := (isCompact_range hβc).isBounded.exists_norm_le
  have hcont : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : z = 0
    · subst hz
      rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
      have hF0 : F 0 = p := by simp [hF]
      rw [hF0]
      refine squeeze_zero (fun _ => norm_nonneg _) (g := fun y => ‖y‖ * (M + ‖p‖))
        (fun y => ?_) ?_
      · have h1 : F y - p = (‖y‖ : ℂ) * (β (nrm y) - p) := by simp only [hF]; push_cast; ring
        rw [h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
        gcongr
        exact (norm_sub_le _ _).trans (by linarith [hM _ (mem_range_self (nrm y))])
      · have : Tendsto (fun y : ℂ => ‖y‖ * (M + ‖p‖)) (𝓝 0) (𝓝 (‖(0 : ℂ)‖ * (M + ‖p‖))) :=
          (continuous_norm.mul continuous_const).tendsto 0
        simpa using this
    · have : ContinuousAt (fun y => β (nrm y)) z := hβc.continuousAt.comp (nrm_contAt z hz)
      exact ((Complex.continuous_ofReal.comp
        (continuous_const.sub continuous_norm)).continuousAt.mul continuousAt_const).add
        ((Complex.continuous_ofReal.comp continuous_norm).continuousAt.mul this)
  let G : Metric.closedBall (0 : ℂ) 1 → C := fun z => ⟨F z, hmem z⟩
  have hGc : Continuous G := (hcont.comp continuous_subtype_val).subtype_mk _
  have hGi : Function.Injective G := by
    intro z z' hzz
    have h : F z = F z' := congrArg Subtype.val hzz
    simp only [hF] at h
    have key : ∀ a b : Metric.closedBall (0 : ℂ) 1, (a : ℂ) = 0 → (b : ℂ) ≠ 0 →
        ((1 - ‖(a : ℂ)‖ : ℝ) : ℂ) * p + (‖(a : ℂ)‖ : ℂ) * β (nrm a) ≠
        ((1 - ‖(b : ℂ)‖ : ℝ) : ℂ) * p + (‖(b : ℂ)‖ : ℂ) * β (nrm b) := by
      intro a b ha hb hab
      rw [ha] at hab
      have hb' : (‖(b : ℂ)‖ : ℂ) ≠ 0 := by simpa using hb
      have h2 : (‖(b : ℂ)‖ : ℂ) * (β (nrm b) - p) = 0 := by
        simp only [norm_zero] at hab; push_cast at hab ⊢; linear_combination -hab
      have h3 : β (nrm b) = p := sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left hb')
      exact hpf (h3 ▸ hfr _)
    by_cases hz : (z : ℂ) = 0 <;> by_cases hz' : (z' : ℂ) = 0
    · exact Subtype.ext (hz.trans hz'.symm)
    · exact absurd h (key z z' hz hz')
    · exact absurd h.symm (key z' z hz' hz)
    · obtain ⟨h1, h2⟩ := huniq _ _ _ _ (norm_pos_iff.2 hz) (norm_pos_iff.2 hz') (hfr _) (hfr _) h
      apply Subtype.ext
      rw [nrm_eq _ hz, nrm_eq _ hz', h1, hβi h2]
  have hGs : Function.Surjective G := by
    intro x
    obtain ⟨t, ht, y, hy, hx⟩ := hex x x.2
    obtain ⟨w, rfl⟩ := hβr ▸ hy
    have hn := norm_mul_circle ht.1 w
    refine ⟨⟨(t : ℂ) * w, by rw [mem_closedBall_zero_iff, hn]; exact ht.2⟩, Subtype.ext ?_⟩
    show F _ = x
    rw [hx]
    simp only [hF, hn]
    rcases ht.1.eq_or_lt with h0 | h0
    · subst h0; simp
    · rw [nrm_mul h0]
  have : CompactSpace (Metric.closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective G ⟨hGi, hGs⟩) hGc, ?_⟩
  intro w z hz
  show F z = β w
  simp [hF, hz, nrm_circle, Circle.norm_coe]

end Cells

theorem coneFacts : ConeFacts := Cells.coneFacts_aux

namespace Cells

/-- radius of the half disc -/
def RR (n : ℕ) : ℝ := 1 - dlt n
/-- radius of the depth-one circles about the holes -/
def rho (n : ℕ) : ℝ := modelRadius n + dlt n
/-- real centre of hole j -/
def cR (n j : ℕ) : ℝ := (2 * (j : ℝ) - n) / n
/-- left end of gap j -/
def lft (n j : ℕ) : ℝ := if j = 0 then -RR n else cR n j + rho n
/-- right end of gap j -/
def rgt (n j : ℕ) : ℝ := if j + 1 = n then RR n else cR n (j + 1) - rho n
/-- the diameter point under the arc of hole j -/
def hole (n j : ℕ) (v : ℝ) : ℝ := cR n j - rho n * Real.cos (π * v / 2)
/-- the point of gap j at parameter u ∈ [0, 2] -/
def gapP (n j : ℕ) (u : ℝ) : ℝ := (1 - u / 2) * lft n j + (u / 2) * rgt n j
/-- the diameter part of the loop, for τ ∈ [2, 4n] -/
def gg (n : ℕ) (τ : ℝ) : ℝ :=
  if τ - 4 * (⌊(τ - 2) / 4⌋₊ : ℝ) - 2 ≤ 2 then gapP n ⌊(τ - 2) / 4⌋₊ (τ - 4 * ⌊(τ - 2) / 4⌋₊ - 2)
  else hole n (⌊(τ - 2) / 4⌋₊ + 1) (τ - 4 * ⌊(τ - 2) / 4⌋₊ - 4)
/-- the outer arc -/
def arc (n : ℕ) (sg v : ℝ) : ℂ :=
  ⟨RR n * Real.cos (π * v / 2), sg * RR n * Real.sin (π * v / 2)⟩
/-- the boundary loop of the half disc, for τ ∈ [0, 4n] -/
def ff (n : ℕ) (sg τ : ℝ) : ℂ := if τ ≤ 2 then arc n sg τ else (gg n τ : ℂ)

lemma add_num (n : ℕ) (a b : ℝ) : a / (4 * n) + b / (4 * n) = (a + b) / (4 * n) := by ring
lemma sub_num (n : ℕ) (a b : ℝ) : a / (4 * n) - b / (4 * n) = (a - b) / (4 * n) := by ring

section nums
variable {n : ℕ} (hn : 0 < n)
include hn

lemma N_pos : (0 : ℝ) < n := by exact_mod_cast hn

lemma RR_val : RR n = (4 * n - 1) / (4 * n) := by
  have := N_pos hn
  unfold RR dlt modelRadius; field_simp; ring

lemma rho_val : rho n = 3 / (4 * n) := by
  have := N_pos hn
  unfold rho dlt modelRadius; field_simp; ring

lemma cR_val (j : ℕ) : cR n j = (8 * j - 4 * n) / (4 * n) := by
  have := N_pos hn
  unfold cR; field_simp; ring

lemma RR_pos : 0 < RR n := by
  have := N_pos hn
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [RR_val hn]; apply div_pos <;> linarith

lemma rho_pos : 0 < rho n := by
  have := N_pos hn
  rw [rho_val hn]; positivity

lemma lt_num {a b : ℝ} (h : a < b) : a / (4 * n) < b / (4 * n) :=
  div_lt_div_of_pos_right h (by have := N_pos hn; positivity)

lemma le_num {a b : ℝ} (h : a ≤ b) : a / (4 * n) ≤ b / (4 * n) :=
  div_le_div_of_nonneg_right h (by have := N_pos hn; positivity)

lemma lft_lt_rgt (j : ℕ) (hj : j < n) : lft n j < rgt n j := by
  have hjn : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
  unfold lft rgt
  rw [cR_val hn, cR_val hn, rho_val hn, RR_val hn]
  split_ifs with h1 h2 h2
  · rw [← neg_div]; apply lt_num hn; have := N_pos hn; linarith
  · rw [← neg_div, sub_num]; apply lt_num hn; push_cast; linarith
  · rw [add_num]; apply lt_num hn
    have : (j : ℝ) + 1 = n := by exact_mod_cast h2
    linarith
  · rw [add_num, sub_num]; apply lt_num hn; push_cast; linarith

lemma cR_mono {j k : ℕ} (h : j ≤ k) : cR n j ≤ cR n k := by
  rw [cR_val hn, cR_val hn]; apply le_num hn
  have : (j : ℝ) ≤ k := by exact_mod_cast h
  linarith

/-- the gaps stay away from the holes -/
lemma gap_far (j k : ℕ) (hj : j < n) (hk1 : 1 ≤ k) (hkn : k < n) (x : ℝ)
    (hx : x ∈ Icc (lft n j) (rgt n j)) : rho n ≤ |x - cR n k| := by
  rcases le_or_gt k j with h | h
  · have h0 : j ≠ 0 := by omega
    have : lft n j = cR n j + rho n := by simp [lft, h0]
    have := cR_mono hn h
    rw [abs_of_nonneg] <;> linarith [hx.1, rho_pos hn]
  · have h0 : j + 1 ≠ n := by omega
    have : rgt n j = cR n (j + 1) - rho n := by simp [rgt, h0]
    have := cR_mono hn (show j + 1 ≤ k by omega)
    rw [abs_of_nonpos] <;> linarith [hx.2, rho_pos hn]

end nums

lemma gg_gap (n j : ℕ) (τ : ℝ) (h1 : 4 * (j : ℝ) + 2 ≤ τ) (h2 : τ ≤ 4 * j + 4) :
    gg n τ = gapP n j (τ - 4 * j - 2) := by
  have hf : ⌊(τ - 2) / 4⌋₊ = j := by
    rw [Nat.floor_eq_iff (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])]
    constructor <;> [rw [le_div_iff₀ (by norm_num)]; rw [div_lt_iff₀ (by norm_num)]] <;> linarith
  unfold gg; rw [hf, if_pos (by linarith)]

lemma gg_hole (n i : ℕ) (τ : ℝ) (h1 : 4 * (i : ℝ) + 4 ≤ τ) (h2 : τ ≤ 4 * i + 6) (hi : i + 1 < n) :
    gg n τ = hole n (i + 1) (τ - 4 * i - 4) := by
  rcases h1.eq_or_lt with h | h
  · subst h
    rw [gg_gap n i _ (by linarith) le_rfl]
    have h0 : i + 1 ≠ n := by omega
    norm_num [hole, gapP, rgt, h0]
  rcases h2.eq_or_lt with h' | h'
  · subst h'
    rw [gg_gap n (i + 1) _ (by push_cast; linarith) (by push_cast; linarith)]
    have e : (π * (4 * (i : ℝ) + 6 - 4 * i - 4) / 2) = π := by ring
    rw [show (4 * (i : ℝ) + 6 - 4 * ((i + 1 : ℕ) : ℝ) - 2) = 0 by push_cast; ring]
    norm_num [hole, gapP, lft, e]
  · have hf : ⌊(τ - 2) / 4⌋₊ = i := by
      rw [Nat.floor_eq_iff (by linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)])]
      constructor <;> [rw [le_div_iff₀ (by norm_num)]; rw [div_lt_iff₀ (by norm_num)]] <;> linarith
    unfold gg; rw [hf, if_neg (by linarith)]

lemma glue {g : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (h1 : ContinuousOn g (Icc a b) ∧ StrictMonoOn g (Icc a b))
    (h2 : ContinuousOn g (Icc b c) ∧ StrictMonoOn g (Icc b c)) :
    ContinuousOn g (Icc a c) ∧ StrictMonoOn g (Icc a c) := by
  refine ⟨?_, ?_⟩
  · rw [← Icc_union_Icc_eq_Icc hab hbc]
    exact h1.1.union_of_isClosed h2.1 isClosed_Icc isClosed_Icc
  · intro x hx y hy hxy
    rcases le_total y b with hyb | hyb
    · exact h1.2 ⟨hx.1, hxy.le.trans hyb⟩ ⟨hy.1, hyb⟩ hxy
    rcases le_total b x with hbx | hbx
    · exact h2.2 ⟨hbx, hx.2⟩ ⟨hbx.trans hxy.le, hy.2⟩ hxy
    rcases hbx.eq_or_lt with e | e
    · subst e; exact h2.2 ⟨le_rfl, hbc⟩ ⟨hyb, hy.2⟩ hxy
    rcases hyb.eq_or_lt with e' | e'
    · subst e'; exact h1.2 ⟨hx.1, hbx⟩ ⟨hab, le_rfl⟩ hxy
    exact (h1.2 ⟨hx.1, hbx⟩ ⟨hab, le_rfl⟩ e).trans (h2.2 ⟨le_rfl, hbc⟩ ⟨hyb, hy.2⟩ e')

lemma piece_gap {n : ℕ} (hn : 0 < n) (j : ℕ) (hj : j < n) :
    ContinuousOn (gg n) (Icc (4 * (j : ℝ) + 2) (4 * j + 4)) ∧
      StrictMonoOn (gg n) (Icc (4 * (j : ℝ) + 2) (4 * j + 4)) := by
  have hl := lft_lt_rgt hn j hj
  refine ⟨?_, ?_⟩
  · refine ContinuousOn.congr (f := fun τ => gapP n j (τ - 4 * j - 2)) ?_
      (fun τ hτ => gg_gap n j τ hτ.1 hτ.2)
    unfold gapP; fun_prop
  · intro x hx y hy hxy
    rw [gg_gap n j x hx.1 hx.2, gg_gap n j y hy.1 hy.2]
    unfold gapP; nlinarith

lemma piece_hole {n : ℕ} (hn : 0 < n) (i : ℕ) (hi : i + 1 < n) :
    ContinuousOn (gg n) (Icc (4 * (i : ℝ) + 4) (4 * i + 6)) ∧
      StrictMonoOn (gg n) (Icc (4 * (i : ℝ) + 4) (4 * i + 6)) := by
  refine ⟨?_, ?_⟩
  · refine ContinuousOn.congr (f := fun τ => hole n (i + 1) (τ - 4 * i - 4)) ?_
      (fun τ hτ => gg_hole n i τ hτ.1 hτ.2 hi)
    unfold hole; fun_prop
  · intro x hx y hy hxy
    rw [gg_hole n i x hx.1 hx.2 hi, gg_hole n i y hy.1 hy.2 hi]
    unfold hole
    have hc : Real.cos (π * (y - 4 * i - 4) / 2) < Real.cos (π * (x - 4 * i - 4) / 2) := by
      apply Real.strictAntiOn_cos
      · constructor <;> nlinarith [Real.pi_pos, hx.1, hx.2]
      · constructor <;> nlinarith [Real.pi_pos, hy.1, hy.2]
      · nlinarith [Real.pi_pos]
    nlinarith [rho_pos hn]

lemma gg_upto {n : ℕ} (hn : 0 < n) : ∀ k : ℕ, k < n →
    ContinuousOn (gg n) (Icc 2 (4 * (k : ℝ) + 4)) ∧ StrictMonoOn (gg n) (Icc 2 (4 * (k : ℝ) + 4))
  | 0, h => by simpa using piece_gap hn 0 h
  | k + 1, h => by
    have ih := gg_upto hn k (by omega)
    have h2 := piece_hole hn k h
    have h3 := piece_gap hn (k + 1) h
    have e1 : (4 * ((k + 1 : ℕ) : ℝ) + 2) = 4 * k + 6 := by push_cast; ring
    have e2 : (4 * ((k + 1 : ℕ) : ℝ) + 4) = 4 * k + 8 := by push_cast; ring
    rw [e1, e2] at h3
    rw [e2]
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    exact glue (by linarith) (by linarith) (glue (by linarith) (by linarith) ih h2) h3

lemma gg_all {n : ℕ} (hn : 0 < n) :
    ContinuousOn (gg n) (Icc 2 (4 * n)) ∧ StrictMonoOn (gg n) (Icc 2 (4 * n)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have := gg_upto hn m (by omega)
  have e : (4 * ((m + 1 : ℕ) : ℝ)) = 4 * m + 4 := by push_cast; ring
  rwa [e]

lemma gg_two {n : ℕ} : gg n 2 = -RR n := by
  rw [gg_gap n 0 2 (by simp) (by norm_num)]; simp [gapP, lft]

lemma gg_top {n : ℕ} (hn : 0 < n) : gg n (4 * n) = RR n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [gg_gap (m + 1) m _ (by push_cast; linarith) (by push_cast; linarith)]
  simp [gapP, rgt]; ring

end Cells

namespace Cells

/-- the half disc -/
abbrev Hs (n : ℕ) (sg : ℝ) : Set ℂ := {z : ℂ | 0 ≤ sg * z.im ∧ ‖z‖ ≤ 1 - dlt n}

lemma sg_sq {sg : ℝ} (hsg : sg = 1 ∨ sg = -1) : sg * sg = 1 := by
  rcases hsg with rfl | rfl <;> norm_num

/-- a point of a circle about a real centre is fixed by its real part and its side -/
lemma circ_unique {sg : ℝ} (hsg : sg = 1 ∨ sg = -1) (c : ℝ) (a b : ℂ)
    (h1 : ‖a - c‖ = ‖b - c‖) (h2 : a.re = b.re) (h3 : 0 ≤ sg * a.im) (h4 : 0 ≤ sg * b.im) :
    a = b := by
  have h := congrArg (· ^ 2) h1
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, sub_zero, h2] at h
  have h5 : (sg * a.im) ^ 2 = (sg * b.im) ^ 2 := by
    linear_combination sg ^ 2 * h
  have h6 := (pow_left_inj₀ h3 h4 two_ne_zero).1 h5
  have hs : sg ≠ 0 := by rcases hsg with rfl | rfl <;> norm_num
  exact Complex.ext h2 (mul_left_cancel₀ hs h6)

lemma arc_eq (n : ℕ) (sg v : ℝ) : arc n sg v =
    ((RR n * Real.cos (π * v / 2) : ℝ) : ℂ) + ((sg * RR n * Real.sin (π * v / 2) : ℝ) : ℂ) *
      Complex.I := by
  apply Complex.ext <;> simp only [arc, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im, Complex.mul_im] <;> ring

lemma arc_cont (n : ℕ) (sg : ℝ) : Continuous (arc n sg) := by
  have : arc n sg = fun v => ((RR n * Real.cos (π * v / 2) : ℝ) : ℂ) +
      ((sg * RR n * Real.sin (π * v / 2) : ℝ) : ℂ) * Complex.I := funext (arc_eq n sg)
  rw [this]
  exact (Complex.continuous_ofReal.comp (by fun_prop)).add
    ((Complex.continuous_ofReal.comp (by fun_prop)).mul continuous_const)

lemma arc_two (n : ℕ) (sg : ℝ) : arc n sg 2 = ((-RR n : ℝ) : ℂ) := by
  have e : π * 2 / 2 = π := by ring
  apply Complex.ext <;> simp [arc, e]

lemma arc_zero (n : ℕ) (sg : ℝ) : arc n sg 0 = ((RR n : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [arc]

lemma arc_norm {n : ℕ} (hn : 0 < n) {sg : ℝ} (hsg : sg = 1 ∨ sg = -1) (v : ℝ) :
    ‖arc n sg v‖ = RR n := by
  rw [Complex.norm_def, Complex.normSq_apply]
  have hs := sg_sq hsg
  have : (arc n sg v).re * (arc n sg v).re + (arc n sg v).im * (arc n sg v).im = RR n ^ 2 := by
    simp only [arc]
    linear_combination (RR n ^ 2 * Real.sin (π * v / 2) ^ 2) * hs +
      RR n ^ 2 * Real.cos_sq_add_sin_sq (π * v / 2)
  rw [this, Real.sqrt_sq (RR_pos hn).le]

lemma arc_side {n : ℕ} (hn : 0 < n) {sg : ℝ} (hsg : sg = 1 ∨ sg = -1) {v : ℝ}
    (hv : v ∈ Icc (0 : ℝ) 2) : 0 ≤ sg * (arc n sg v).im := by
  simp only [arc]
  have : sg * (sg * RR n * Real.sin (π * v / 2)) = RR n * Real.sin (π * v / 2) := by
    linear_combination (RR n * Real.sin (π * v / 2)) * sg_sq hsg
  rw [this]
  apply mul_nonneg (RR_pos hn).le
  apply Real.sin_nonneg_of_nonneg_of_le_pi
  · have := Real.pi_pos; nlinarith [hv.1]
  · have := Real.pi_pos; nlinarith [hv.2]

lemma ff_eq_gg {n : ℕ} (sg : ℝ) {τ : ℝ} (h : 2 ≤ τ) : ff n sg τ = gg n τ := by
  unfold ff
  split_ifs with h'
  · rw [le_antisymm h' h, arc_two, gg_two]
  · rfl

lemma ff_cont {n : ℕ} (hn : 0 < n) (sg : ℝ) : ContinuousOn (ff n sg) (Icc 0 (4 * n)) := by
  have hN := N_pos hn
  rw [← Icc_union_Icc_eq_Icc (show (0 : ℝ) ≤ 2 by norm_num) (show (2 : ℝ) ≤ 4 * n by linarith [
    (show (1 : ℝ) ≤ n by exact_mod_cast hn)])]
  refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
  · exact (arc_cont n sg).continuousOn.congr (fun τ hτ => by simp [ff, hτ.2])
  · exact (Complex.continuous_ofReal.comp_continuousOn (gg_all hn).1).congr
      (fun τ hτ => ff_eq_gg sg hτ.1)

lemma ff_period {n : ℕ} (hn : 0 < n) (sg : ℝ) : ff n sg 0 = ff n sg (4 * n) := by
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [ff_eq_gg sg (τ := 4 * n) (by linarith), gg_top hn]
  simp [ff, arc_zero]

lemma gg_inside {n : ℕ} (hn : 0 < n) {τ : ℝ} (h1 : 2 ≤ τ) (h2 : τ ≤ 4 * n) :
    -RR n ≤ gg n τ ∧ gg n τ ≤ RR n := by
  have hm := (gg_all hn).2.monotoneOn
  have h24 : (2 : ℝ) ≤ 4 * n := h1.trans h2
  have a := hm ⟨le_rfl, h24⟩ ⟨h1, h2⟩ h1
  have b := hm ⟨h1, h2⟩ ⟨h24, le_rfl⟩ h2
  rw [gg_two] at a; rw [gg_top hn] at b
  exact ⟨a, b⟩

lemma gg_strict_inside {n : ℕ} (hn : 0 < n) {τ : ℝ} (h1 : 2 < τ) (h2 : τ < 4 * n) :
    |gg n τ| < RR n := by
  have hm := (gg_all hn).2
  have h24 : (2 : ℝ) ≤ 4 * n := h1.le.trans h2.le
  have a := hm ⟨le_rfl, h24⟩ ⟨h1.le, h2.le⟩ h1
  have b := hm ⟨h1.le, h2.le⟩ ⟨h24, le_rfl⟩ h2
  rw [gg_two] at a; rw [gg_top hn] at b
  exact abs_lt.2 ⟨a, b⟩

lemma ff_injOn {n : ℕ} (hn : 0 < n) {sg : ℝ} (hsg : sg = 1 ∨ sg = -1) :
    InjOn (ff n sg) (Ico 0 (4 * n)) := by
  have key : ∀ a b : ℝ, a ≤ 2 → 2 < b → b < 4 * n → ff n sg a ≠ ff n sg b := by
    intro a b ha hb hb' e
    have h1 : ‖ff n sg a‖ = RR n := by simp only [ff, if_pos ha]; exact arc_norm hn hsg a
    rw [e, ff_eq_gg sg hb.le, Complex.norm_real, Real.norm_eq_abs] at h1
    exact (gg_strict_inside hn hb hb').ne h1
  intro x hx y hy hxy
  rcases le_or_gt x 2 with h1 | h1 <;> rcases le_or_gt y 2 with h2 | h2
  · simp only [ff, if_pos h1, if_pos h2] at hxy
    have e := congrArg Complex.re hxy
    simp only [arc] at e
    have e2 := mul_left_cancel₀ (RR_pos hn).ne' e
    have := Real.pi_pos
    have := Real.strictAntiOn_cos.injOn ⟨by nlinarith [hx.1], by nlinarith⟩
      ⟨by nlinarith [hy.1], by nlinarith⟩ e2
    nlinarith
  · exact absurd hxy (key x y h1 h2 hy.2)
  · exact absurd hxy.symm (key y x h2 h1 hx.2)
  · rw [ff_eq_gg sg h1.le, ff_eq_gg sg h2.le] at hxy
    exact (gg_all hn).2.injOn ⟨h1.le, hx.2.le⟩ ⟨h2.le, hy.2.le⟩ (Complex.ofReal_injective hxy)

lemma mem_frontier_Hs {n : ℕ} (hn : 0 < n) {sg : ℝ} (hsg : sg = 1 ∨ sg = -1) (z : ℂ) :
    z ∈ frontier (Hs n sg) ↔ z ∈ Hs n sg ∧ (z.im = 0 ∨ ‖z‖ = RR n) := by
  have hcl : IsClosed (Hs n sg) :=
    (isClosed_le continuous_const (continuous_const.mul Complex.continuous_im)).inter
      (isClosed_le continuous_norm continuous_const)
  have hR := RR_pos hn
  have hint : interior (Hs n sg) = {z | 0 < sg * z.im ∧ ‖z‖ < RR n} := by
    have e : Hs n sg = {z : ℂ | 0 ≤ sg * z.im} ∩ Metric.closedBall 0 (RR n) := by
      ext z; simp [Hs, RR]
    rw [e, interior_inter, interior_closedBall _ hR.ne']
    rcases hsg with rfl | rfl
    · ext z; simp [Complex.interior_setOfPred_le_im]
    · have : {z : ℂ | 0 ≤ -1 * z.im} = {z : ℂ | z.im ≤ 0} := by ext z; simp
      rw [this, Complex.interior_setOfPred_im_le]
      ext z; simp
  rw [hcl.frontier_eq, hint]
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, not_and_or, not_lt]
  constructor
  · rintro ⟨hz, h⟩
    refine ⟨hz, ?_⟩
    rcases h with h | h
    · left
      have : sg * z.im = 0 := le_antisymm h hz.1
      rcases hsg with rfl | rfl <;> linarith
    · right; exact le_antisymm hz.2 h
  · rintro ⟨hz, h⟩
    refine ⟨hz, ?_⟩
    rcases h with h | h
    · left; simp [h]
    · right; exact h.ge

lemma ff_image {n : ℕ} (hn : 0 < n) {sg : ℝ} (hsg : sg = 1 ∨ sg = -1) :
    ff n sg '' Ico 0 (4 * n) = frontier (Hs n sg) := by
  have hN : (1 : ℝ) ≤ n := by exact_mod_cast hn
  ext z
  rw [mem_frontier_Hs hn hsg]
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    rcases le_or_gt τ 2 with h | h
    · simp only [ff, if_pos h]
      refine ⟨⟨arc_side hn hsg ⟨hτ.1, h⟩, (arc_norm hn hsg τ).le⟩, Or.inr (arc_norm hn hsg τ)⟩
    · rw [ff_eq_gg sg h.le]
      have := gg_inside hn h.le hτ.2.le
      refine ⟨⟨by simp, ?_⟩, Or.inl (by simp)⟩
      rw [Complex.norm_real, Real.norm_eq_abs, abs_le]; exact this
  · rintro ⟨hz, h⟩
    have hre : |z.re| ≤ RR n := (Complex.abs_re_le_norm z).trans hz.2
    rw [abs_le] at hre
    rcases h with h | h
    · obtain ⟨τ, hτ, he⟩ := intermediate_value_Icc (show (2 : ℝ) ≤ 4 * n by linarith)
        (gg_all hn).1 (show z.re ∈ Icc (gg n 2) (gg n (4 * n)) by
          rw [gg_two, gg_top hn]; exact hre)
      have hz' : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [h])
      rcases hτ.2.eq_or_lt with e | e
      · refine ⟨0, ⟨le_rfl, by linarith⟩, ?_⟩
        rw [ff_period hn, ff_eq_gg sg (by linarith), hz', ← he, e]
      · refine ⟨τ, ⟨by linarith [hτ.1], e⟩, ?_⟩
        rw [ff_eq_gg sg hτ.1, he, ← hz']
    · have hc : ContinuousOn (fun v : ℝ => RR n * Real.cos (π * v / 2)) (Icc 0 2) := by
        fun_prop
      obtain ⟨v, hv, he⟩ := intermediate_value_Icc' (show (0 : ℝ) ≤ 2 by norm_num) hc
        (show z.re ∈ Icc (RR n * Real.cos (π * 2 / 2)) (RR n * Real.cos (π * 0 / 2)) by
          have e : π * 2 / 2 = π := by ring
          simp only [e, Real.cos_pi, mul_zero, zero_div, Real.cos_zero]
          constructor <;> linarith)
      refine ⟨v, ⟨hv.1, by linarith [hv.2]⟩, ?_⟩
      simp only [ff, if_pos hv.2]
      refine circ_unique hsg 0 _ _ (by simp [arc_norm hn hsg, h]) (by simp [arc, he])
        (arc_side hn hsg hv) hz.1

lemma loop_exists {n : ℕ} (hn : 0 < n) {sg : ℝ} (hsg : sg = 1 ∨ sg = -1) :
    ∃ β : Circle → ℂ, Continuous β ∧ Function.Injective β ∧ range β = frontier (Hs n sg) ∧
      ∀ τ ∈ Icc (0 : ℝ) (4 * n), β (Circle.exp (2 * π * τ / (4 * n))) = ff n sg τ := by
  have hN := N_pos hn
  have hT : (4 * n : ℝ) ≠ 0 := by positivity
  have : Fact (0 < (4 * n : ℝ)) := ⟨by positivity⟩
  set L := AddCircle.liftIco (4 * n : ℝ) 0 (ff n sg) with hL
  have hLc : Continuous L := AddCircle.liftIco_continuous (by simpa using ff_period hn sg)
    (by simpa using ff_cont hn sg)
  have hLe : ∀ x, L x = ff n sg (AddCircle.equivIco (4 * n : ℝ) 0 x) := fun x => rfl
  set h := AddCircle.homeomorphCircle hT
  refine ⟨fun w => L (h.symm w), hLc.comp h.symm.continuous, ?_, ?_, ?_⟩
  · intro w w' e
    simp only [hLe] at e
    have h1 := ff_injOn hn hsg (by simpa using (AddCircle.equivIco (4 * n : ℝ) 0 _).2)
      (by simpa using (AddCircle.equivIco (4 * n : ℝ) 0 _).2) e
    exact h.symm.injective ((AddCircle.equivIco (4 * n : ℝ) 0).injective (Subtype.ext h1))
  · rw [← ff_image hn hsg]
    ext y
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨_, by simpa using (AddCircle.equivIco (4 * n : ℝ) 0 (h.symm w)).2, (hLe _).symm⟩
    · rintro ⟨τ, hτ, rfl⟩
      refine ⟨h ((AddCircle.equivIco (4 * n : ℝ) 0).symm ⟨τ, by simpa using hτ⟩), ?_⟩
      simp [hLe]
  · intro τ hτ
    have e : h.symm (Circle.exp (2 * π * τ / (4 * n))) = (τ : AddCircle (4 * n : ℝ)) := by
      rw [Homeomorph.symm_apply_eq, AddCircle.homeomorphCircle_apply,
        AddCircle.toCircle_apply_mk]
      congr 1; field_simp
    show L _ = _
    rw [e]
    rcases hτ.2.eq_or_lt with e' | e'
    · rw [e', AddCircle.coe_period, ← ff_period hn sg, ← QuotientAddGroup.mk_zero, hL,
        AddCircle.liftIco_coe_apply (by simp; positivity)]
    · rw [hL, AddCircle.liftIco_coe_apply (by simpa using ⟨hτ.1, e'⟩)]

end Cells

namespace Cells

lemma Hs_convex (n : ℕ) (sg : ℝ) : Convex ℝ (Hs n sg) := by
  have e : Hs n sg = {z : ℂ | 0 ≤ sg * z.im} ∩ Metric.closedBall 0 (1 - dlt n) := by
    ext z; simp [Hs]
  rw [e]
  refine (convex_halfSpace_ge ?_ 0).inter (convex_closedBall _ _)
  exact ⟨fun x y => by simp [mul_add], fun c x => by simp; ring⟩

lemma Hs_compact (n : ℕ) (sg : ℝ) : IsCompact (Hs n sg) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact (isClosed_le continuous_const (continuous_const.mul Complex.continuous_im)).inter
      (isClosed_le continuous_norm continuous_const)
  · exact (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 1 - dlt n)).subset
      (fun z hz => by simpa using hz.2)

lemma p_mem {n : ℕ} (hn : 0 < n) {sg : ℝ} (hsg : sg = 1 ∨ sg = -1) :
    ((sg * (RR n / 2) : ℝ) : ℂ) * Complex.I ∈ interior (Hs n sg) := by
  have ho : IsOpen {z : ℂ | 0 < sg * z.im ∧ ‖z‖ < RR n} :=
    (isOpen_lt continuous_const (continuous_const.mul Complex.continuous_im)).inter
      (isOpen_lt continuous_norm continuous_const)
  refine interior_maximal ?_ ho ?_
  · intro z hz; obtain ⟨h1, h2⟩ := hz; exact ⟨h1.le, h2.le⟩
  have hR := RR_pos hn
  rcases hsg with rfl | rfl
  · refine ⟨by simp; linarith, ?_⟩
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith)]; linarith
  · refine ⟨by simp; linarith, ?_⟩
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_neg (by linarith)]; linarith

lemma pol0 {n : ℕ} (j : Fin n) (hj : (j : ℕ) = 0) (θ : ℝ) :
    Pol n j θ 1 = ⟨RR n * Real.cos (π / 2 * (θ + 1)), RR n * Real.sin (π / 2 * (θ + 1))⟩ := by
  unfold Pol; rw [if_pos hj]
  apply Complex.ext <;> simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul, Circle.coe_exp,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, one_mul, RR]

lemma pol1 {n : ℕ} (j : Fin n) (hj : (j : ℕ) ≠ 0) (θ : ℝ) :
    Pol n j θ 1 = ⟨cR n j + rho n * Real.cos (π / 2 * (θ - 1)),
      -(rho n * Real.sin (π / 2 * (θ - 1)))⟩ := by
  unfold Pol; rw [if_neg hj]
  apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, modelCentre,
    Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
    Complex.conj_re, Complex.conj_im, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, one_mul, rho, cR] <;> ring

lemma pol_norm {n : ℕ} (hn : 0 < n) (j : Fin n) (hj : (j : ℕ) ≠ 0) (θ : ℝ) :
    ‖Pol n j θ 1 - modelCentre n j‖ = rho n := by
  rw [pol1 j hj, Complex.norm_def, Complex.normSq_apply]
  have : (⟨cR n j + rho n * Real.cos (π / 2 * (θ - 1)),
      -(rho n * Real.sin (π / 2 * (θ - 1)))⟩ - modelCentre n j : ℂ).re *
      (⟨cR n j + rho n * Real.cos (π / 2 * (θ - 1)),
      -(rho n * Real.sin (π / 2 * (θ - 1)))⟩ - modelCentre n j : ℂ).re +
      (⟨cR n j + rho n * Real.cos (π / 2 * (θ - 1)),
      -(rho n * Real.sin (π / 2 * (θ - 1)))⟩ - modelCentre n j : ℂ).im *
      (⟨cR n j + rho n * Real.cos (π / 2 * (θ - 1)),
      -(rho n * Real.sin (π / 2 * (θ - 1)))⟩ - modelCentre n j : ℂ).im = rho n ^ 2 := by
    simp only [Complex.sub_re, Complex.sub_im, modelCentre, Complex.ofReal_re,
      Complex.ofReal_im, cR]
    linear_combination rho n ^ 2 * Real.cos_sq_add_sin_sq (π / 2 * (θ - 1))
  rw [this, Real.sqrt_sq (rho_pos hn).le]

lemma pol_arc {n : ℕ} {sg : ℝ} (hsg : sg = 1 ∨ sg = -1) (j : Fin n) (hj : (j : ℕ) = 0)
    (v : ℝ) : Pol n j (3 + sg * v) 1 = arc n sg v := by
  rw [pol0 j hj]
  have e : π / 2 * (3 + sg * v + 1) = sg * (π * v / 2) + 2 * π := by ring
  rw [e, Real.cos_add_two_pi, Real.sin_add_two_pi]
  rcases hsg with rfl | rfl <;> apply Complex.ext <;> simp [arc]

lemma pol_hole {n : ℕ} {sg : ℝ} (hsg : sg = 1 ∨ sg = -1) (j : Fin n) (hj : (j : ℕ) ≠ 0)
    {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 2) :
    (Pol n j (3 + sg * v) 1).re = hole n j v ∧ 0 ≤ sg * (Pol n j (3 + sg * v) 1).im := by
  rw [pol1 j hj]
  have e : π / 2 * (3 + sg * v - 1) = sg * (π * v / 2) + π := by ring
  rw [e, Real.cos_add_pi, Real.sin_add_pi]
  have hs : 0 ≤ Real.sin (π * v / 2) := by
    apply Real.sin_nonneg_of_nonneg_of_le_pi
    · have := Real.pi_pos; nlinarith [hv.1]
    · have := Real.pi_pos; nlinarith [hv.2]
  have hr := rho_pos (n := n) (by have := j.2; omega)
  rcases hsg with rfl | rfl
  · simp only [one_mul, hole]; constructor
    · ring
    · nlinarith
  · simp only [neg_one_mul, Real.cos_neg, Real.sin_neg, hole]; constructor
    · ring
    · nlinarith

lemma pol_left {n : ℕ} (j : Fin n) : Pol n j 1 1 = (lft n j : ℂ) := by
  by_cases hj : (j : ℕ) = 0
  · rw [pol0 j hj]
    have e : π / 2 * (1 + 1) = π := by ring
    apply Complex.ext <;> simp [e, lft, hj]
  · rw [pol1 j hj]
    apply Complex.ext <;> simp [lft, hj]

lemma pol_right {n : ℕ} (j : Fin n) : Pol n (finRotate n j) 3 1 = (rgt n j : ℂ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := j.2; omega⟩
  have hc := coe_finRotate j
  by_cases hl : j = Fin.last m
  · rw [if_pos hl] at hc
    have hj : (j : ℕ) + 1 = m + 1 := by rw [hl]; simp
    have hj' : (j : ℕ) = m := by omega
    rw [pol0 _ hc]
    have e : π / 2 * (3 + 1) = 2 * π := by ring
    apply Complex.ext <;> simp [e, rgt, hj']
  · rw [if_neg hl] at hc
    have hj : (j : ℕ) + 1 ≠ m + 1 := by
      intro h; apply hl; exact Fin.ext (by rw [Fin.val_last]; omega)
    have hj' : (j : ℕ) ≠ m := by omega
    have hc' : ((finRotate (m + 1) j : Fin (m + 1)) : ℕ) = j + 1 := hc
    rw [pol1 _ (by rw [hc']; omega), hc']
    have e : π / 2 * (3 - 1) = π := by ring
    apply Complex.ext <;> simp [e, rgt, hj'] <;> ring

end Cells

open StandardSurfaceConstruction.Cells in
theorem halfCell : Flatten → ConeFacts → HalfCell := by
  intro hfl hcf n hn sg hsg
  obtain ⟨Ψ, hre, harc, hgap, hhole⟩ := hfl n hn sg hsg
  obtain ⟨β, hβc, hβi, hβr, hβe⟩ := loop_exists hn hsg
  obtain ⟨E₀, hE₀⟩ := cone_homeo hcf (Hs_convex n sg) (Hs_compact n sg) (p_mem hn hsg) β hβc
    hβi hβr
  refine ⟨E₀.trans Ψ, fun j v z hv => ⟨fun hz => ?_, fun hz => ?_⟩⟩
  · have hjn : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast j.2
    have h1 : (E₀ z : ℂ) = ff n sg (4 * (j : ℕ) + v) := by
      rw [hE₀ _ z hz, hβe _ ⟨by linarith [hv.1, (Nat.cast_nonneg (j : ℕ) : (0 : ℝ) ≤ (j : ℕ))],
        by linarith [hv.2]⟩]
    rw [Homeomorph.trans_apply]
    by_cases hj : (j : ℕ) = 0
    · have h2 : ff n sg (4 * (j : ℕ) + v) = arc n sg v := by simp [ff, hj, hv.2]
      rw [harc (E₀ z) (by rw [h1, h2]; exact arc_norm hn hsg v), h1, h2, pol_arc hsg j hj]
    · obtain ⟨i, hi⟩ : ∃ i, (j : ℕ) = i + 1 := ⟨j - 1, by omega⟩
      have hin : i + 1 < n := by have := j.2; omega
      have hji : ((j : ℕ) : ℝ) = i + 1 := by rw [hi]; push_cast; ring
      have h2 : ff n sg (4 * (j : ℕ) + v) = hole n j v := by
        rw [ff_eq_gg sg (by rw [hji]; linarith [hv.1, (Nat.cast_nonneg i : (0 : ℝ) ≤ i)]),
          gg_hole n i _ (by rw [hji]; linarith [hv.1]) (by rw [hji]; linarith [hv.2]) hin, hi]
        congr 1; push_cast; ring
      rw [h2] at h1
      have him : (E₀ z : ℂ).im = 0 := by rw [h1]; simp
      have hle : ‖(E₀ z : ℂ) - modelCentre n j‖ ≤ modelRadius n + dlt n := by
        rw [h1]
        have : (hole n j v : ℂ) - modelCentre n j =
            ((-(rho n * Real.cos (π * v / 2)) : ℝ) : ℂ) := by
          simp only [hole, modelCentre, cR]; push_cast; ring
        rw [this, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_mul,
          abs_of_pos (rho_pos hn)]
        exact mul_le_of_le_one_right (rho_pos hn).le (Real.abs_cos_le_one _)
      have h3 := hhole (E₀ z) j him hj hle
      obtain ⟨hp1, hp2⟩ := pol_hole hsg j hj hv
      refine circ_unique hsg (cR n j) _ _ ?_ ?_ (Ψ (E₀ z)).2.1 hp2
      · have := pol_norm hn j hj (3 + sg * v)
        exact h3.trans this.symm
      · rw [hre, h1, hp1]; simp
  · have hjn : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast j.2
    have h1 : (E₀ z : ℂ) = ff n sg (4 * (j : ℕ) + 2 + v) := by
      rw [hE₀ _ z hz, hβe _ ⟨by linarith [hv.1, (Nat.cast_nonneg (j : ℕ) : (0 : ℝ) ≤ (j : ℕ))],
        by linarith [hv.2]⟩]
    rw [ff_eq_gg sg (by linarith [hv.1, (Nat.cast_nonneg (j : ℕ) : (0 : ℝ) ≤ (j : ℕ))]),
      gg_gap n j _ (by linarith [hv.1]) (by linarith [hv.2])] at h1
    have e : 4 * ((j : ℕ) : ℝ) + 2 + v - 4 * (j : ℕ) - 2 = v := by ring
    rw [e] at h1
    have hl := lft_lt_rgt hn j j.2
    have hx : gapP n j v ∈ Icc (lft n j) (rgt n j) := by
      unfold gapP; constructor <;> nlinarith [hv.1, hv.2]
    rw [Homeomorph.trans_apply]
    rw [hgap (E₀ z) (by rw [h1]; simp) ?_, h1, pol_left, pol_right]
    · simp only [gapP]; push_cast; ring
    · intro k hk
      rw [h1]
      have : (gapP n j v : ℂ) - modelCentre n k = ((gapP n j v - cR n k : ℝ) : ℂ) := by
        simp only [modelCentre, cR]; push_cast; ring
      rw [this, Complex.norm_real, Real.norm_eq_abs]
      exact gap_far hn j k j.2 (by omega) k.2 _ hx

end StandardSurfaceConstruction

end
