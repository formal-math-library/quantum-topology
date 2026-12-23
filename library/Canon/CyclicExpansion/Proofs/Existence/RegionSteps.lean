import Canon.CyclicExpansion.Proofs.Existence.RegionWindow
import Canon.CyclicExpansion.Proofs.Existence.SaddleShapes
import Canon.Other.Proofs.Lemmas.Knot.ExteriorGroup.CollarComplementGroup
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# A saddle across an isolated region and the removal of an isolated disc

A region is isolated when the colours next to it on the other sides of its curves are one colour
`s`. A saddle across such a region which does not disconnect it leaves it isolated, with one more
Euler characteristic, and an isolated disc is removed together with its circle. In both cases the
number of regions does not grow, the Euler characteristics of the parts of each colour change by a
transfer of one between the colour of the region and `s`, and so do the values of the colour rules.

## Main definitions

* `Canon.CurveSystem.levelSet`: the points of a colour.
* `Canon.CurveSystem.IsIsolated`: isolated regions.
* `Canon.CurveSystem.IsTransfer`: one more Euler characteristic at a colour, one less at another.

## Main results

* `Canon.CurveSystem.IsIsolated.saddle_step`: the saddle.
* `Canon.CurveSystem.IsIsolated.disc_step`: the disc.
-/

noncomputable section

open Set Function Filter Topology Metric
open scoped Manifold ContDiff

namespace Canon.CurveSystem

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]

/-- The points off the curves of a colour. -/
def levelSet (C : CurveSystem X) (σ : X → ℤ) (c : ℤ) : Set X := C.supportᶜ ∩ σ ⁻¹' {c}

/-- A region of colour `t` next to which, off it, there is only the colour `s ≠ t`. -/
structure IsIsolated (C : CurveSystem X) (σ : X → ℤ) (P : Set X) (t s : ℤ) : Prop where
  mem : P ∈ C.regions
  colour : ∀ x ∈ P, σ x = t
  ne : t ≠ s
  neighbour : ∀ x ∈ closure P ∩ C.support, ∀ᶠ y in 𝓝[C.supportᶜ] x, y ∈ P ∨ σ y = s

/-- The parts of the colours of `(C', σ')` have the Euler characteristics of those of `(C, σ)`,
except for `m` more at the colour `t` and `m` less at `s`. -/
def IsTransfer (C : CurveSystem X) (σ : X → ℤ) (C' : CurveSystem X) (σ' : X → ℤ) (t s m : ℤ) :
    Prop :=
  ∀ c χ, HasEulerChar ↥(C.levelSet σ c) χ → HasEulerChar ↥(C'.levelSet σ' c)
    (χ + (if c = t then m else 0) - if c = s then m else 0)

variable {C : CurveSystem X} {σ : X → ℤ}

/-- A colouring is constant on connected sets off the curves. -/
theorem IsColouring.eq_of_isPreconnected (hσ : C.IsColouring σ) {S : Set X} (hS : IsPreconnected S)
    (hSC : S ⊆ C.supportᶜ) {x y : X} (hx : x ∈ S) (hy : y ∈ S) : σ x = σ y :=
  hS.constant (f := σ) (fun z hz =>
    ((continuousAt_const (y := σ z)).congr
      (EventuallyEq.symm (hσ.eventually_eq z (hSC hz)))).continuousWithinAt) hx hy

/-- The points of a colour form an open set. -/
theorem isOpen_levelSet [T2Space X] (hσ : C.IsColouring σ) (c : ℤ) : IsOpen (C.levelSet σ c) :=
  isOpen_iff_mem_nhds.2 fun x hx => by
    filter_upwards [C.isOpen_compl_support.mem_nhds hx.1, hσ.eventually_eq x hx.1] with y hy hyx
    exact ⟨hy, hyx.trans hx.2⟩

/-- Next to each point of its boundary an isolated region has something else. -/
theorem IsIsolated.frequently_notMem {P : Set X} {t s : ℤ} (h : C.IsIsolated σ P t s)
    (hσ : C.IsColouring σ) {x : X} (hx : x ∈ closure P ∩ C.support) :
    ∃ᶠ y in 𝓝[C.supportᶜ] x, y ∉ P := by
  obtain ⟨a, -, hfa, hfa'⟩ := hσ.exists_step x hx.2
  rcases eq_or_ne a t with rfl | ha
  · exact hfa'.mono fun y hy hyP => by linarith [h.colour y hyP]
  · exact hfa.mono fun y hy hyP => ha (by rw [← hy, h.colour y hyP])

open Saddle in
/-- A saddle across an isolated region along a window whose two sides are joined in the rest of
the region. -/
theorem IsIsolated.saddle_step [T2Space X] {P : Set X} {t s : ℤ}
    (h : C.IsIsolated σ P t s) (hσ : C.IsColouring σ) (hfin : C.regions.Finite) {w : ℝ × ℝ → X}
    {Γ : Set X} (hw : IsOpenEmbedding w) (hC : w ⁻¹' C.support = strandPair) (hP : w (0, 0) ∈ P)
    (hΓ : IsPreconnected Γ) (hΓP : Γ ⊆ P \ w '' (Icc (-1) 1 ×ˢ Icc (-1) 1))
    (hΓ₁ : w (0, 2) ∈ Γ) (hΓ₂ : w (0, -2) ∈ Γ) :
    σ (w (-1, 0)) = s ∧ σ (w (1, 0)) = s ∧
    ∀ (C' : CurveSystem X) (σ' : X → ℤ), C'.IsColouring σ' → w ⁻¹' C'.support = turnPair →
      C.support \ range w = C'.support \ range w →
      EqOn σ σ' (C.support ∪ w '' (Icc (-1) 1 ×ˢ Icc (-1) 1))ᶜ →
      ∃ P' : Set X, C'.IsIsolated σ' P' t s ∧ C'.regions.ncard ≤ C.regions.ncard ∧
        (∀ χ, HasEulerChar P χ → HasEulerChar P' (χ + 1)) ∧ IsTransfer C σ C' σ' t s 1 ∧
        ∀ y, y ∉ C'.support → y ∉ P' → ∃ z, z ∉ C.support ∧ z ∉ P ∧ σ z = σ' y := by
  have hwc := hw.continuous
  have hmemC : ∀ p, w p ∈ C.support ↔ 4 * p.1 ^ 2 = 1 := fun p => Set.ext_iff.1 hC p
  obtain ⟨hPc, hPC⟩ := isConnected_region h.mem
  have hstrip : IsPreconnected Saddle.strip := by
    have e : Saddle.strip = Ioo (-(1 / 2) : ℝ) (1 / 2) ×ˢ univ := by
      ext p
      simp only [Saddle.strip, mem_ofPred_eq, mem_prod, mem_Ioo, mem_univ, and_true]
      exact ⟨fun h => ⟨by nlinarith, by nlinarith⟩, fun h => by nlinarith [h.1, h.2]⟩
    rw [e]
    exact isPreconnected_Ioo.prod isPreconnected_univ
  have hmid : w '' Saddle.strip ⊆ P := by
    refine subset_region h.mem (hstrip.image w hwc.continuousOn) ?_
      ⟨(0, 0), by simp [Saddle.strip], rfl⟩ hP
    rintro _ ⟨p, hp, rfl⟩ hc
    exact (show 4 * p.1 ^ 2 < 1 from hp).ne ((hmemC p).1 hc)
  -- the two outer half planes have the other colour
  have hout : ∀ ε : ℝ, ε = 1 ∨ ε = -1 → ∀ p : ℝ × ℝ, 1 / 2 < ε * p.1 → σ (w p) = s ∧ w p ∉ P := by
    intro ε hε
    have hεx : ∀ p : ℝ × ℝ, p.1 ^ 2 = (ε * p.1) ^ 2 := fun p => by
      rcases hε with rfl | rfl <;> ring
    set S : Set (ℝ × ℝ) := {p | 1 / 2 < ε * p.1}
    have hSc : IsPreconnected (w '' S) := ((convex_Ioi (1 / 2 : ℝ)).linear_preimage
      (ε • LinearMap.fst ℝ ℝ ℝ)).isPreconnected.image w hwc.continuousOn
    have hSC : w '' S ⊆ C.supportᶜ := by
      rintro _ ⟨p, hp, rfl⟩ hc
      have := (hmemC p).1 hc
      simp only [S, mem_ofPred_eq] at hp
      nlinarith [hεx p]
    set x₀ := w (ε / 2, 0)
    have hx₀ : x₀ ∈ closure P ∩ C.support := by
      refine ⟨closure_mono hmid (image_closure_subset_closure_image hwc ⟨(ε / 2, 0), ?_, rfl⟩),
        (hmemC _).2 (by rcases hε with rfl | rfl <;> norm_num)⟩
      refine mem_closure_of_tendsto (f := fun u : ℝ => (ε * u, (0 : ℝ))) (b := 𝓝[<] (1 / 2)) ?_ ?_
      · have hc : Continuous fun u : ℝ => (ε * u, (0 : ℝ)) := by fun_prop
        simpa [div_eq_mul_inv] using (hc.tendsto (1 / 2)).mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 / 2 by norm_num)] with u hu
        change 4 * (ε * u) ^ 2 < 1
        rw [mul_pow, show ε ^ 2 = 1 by rcases hε with rfl | rfl <;> ring, one_mul]
        nlinarith [hu.1, hu.2]
    obtain ⟨p, hp, hps⟩ : ∃ p ∈ S, w p ∉ P := by
      by_contra hall
      push Not at hall
      obtain ⟨y, hyP, hyw, hyC⟩ := ((h.frequently_notMem hσ hx₀).and_eventually
        ((eventually_nhdsWithin_of_eventually_nhds ((hw.isOpenMap _ (isOpen_lt continuous_const
          (continuous_const.mul continuous_fst))).eventually_mem (x := x₀)
          ⟨(ε / 2, 0),
            show (0 : ℝ) < ε * (ε / 2) by rcases hε with rfl | rfl <;> norm_num, rfl⟩)).and
          self_mem_nhdsWithin)).exists
      obtain ⟨q, hq : 0 < ε * q.1, rfl⟩ := hyw
      rcases lt_trichotomy (4 * q.1 ^ 2) 1 with h1 | h1 | h1
      · exact hyP (hmid ⟨q, h1, rfl⟩)
      · exact hyC ((hmemC q).2 h1)
      · exact hyP (hall q (show 1 / 2 < ε * q.1 by nlinarith [hεx q]))
    have hdis : Disjoint (w '' S) P := disjoint_left.2 fun y hy hyP =>
      hps (subset_region h.mem hSc hSC hy hyP ⟨p, hp, rfl⟩)
    obtain ⟨y, hy, hyS⟩ : ∃ y, (y ∈ P ∨ σ y = s) ∧ y ∈ w '' S := by
      have hev := eventually_nhdsWithin_iff.1 (h.neighbour x₀ hx₀)
      have hlim : Tendsto (fun u : ℝ => w (ε * u, 0)) (𝓝[>] (1 / 2)) (𝓝 x₀) := by
        have hc : Continuous fun u : ℝ => w (ε * u, (0 : ℝ)) := hwc.comp (by fun_prop)
        simpa [x₀, div_eq_mul_inv] using (hc.tendsto (1 / 2)).mono_left nhdsWithin_le_nhds
      obtain ⟨u, hu, hu'⟩ := ((hlim.eventually hev).and self_mem_nhdsWithin).exists
      have hmem : w (ε * u, 0) ∈ w '' S := ⟨_, show 1 / 2 < ε * (ε * u) by
        rw [← mul_assoc, show ε * ε = 1 by rcases hε with rfl | rfl <;> ring, one_mul]
        exact hu', rfl⟩
      exact ⟨_, hu (hSC hmem), hmem⟩
    intro q hq
    refine ⟨?_, disjoint_left.1 hdis ⟨q, hq, rfl⟩⟩
    rw [← hy.resolve_left (disjoint_left.1 hdis hyS)]
    exact hσ.eq_of_isPreconnected hSc hSC ⟨q, hq, rfl⟩ hyS
  have houts : ∀ p ∈ outside, σ (w p) = s ∧ w p ∉ P := fun p (hp : 1 < 4 * p.1 ^ 2) => by
    rcases le_or_gt 0 p.1 with h0 | h0
    · exact hout 1 (.inl rfl) p (by nlinarith)
    · exact hout (-1) (.inr rfl) p (by nlinarith)
  refine ⟨(houts _ (by norm_num [outside])).1, (houts _ (by norm_num [outside])).1,
    fun C' σ' hσ' hC' hsupp heq => ?_⟩
  classical
  have hmemC' : ∀ p, w p ∈ C'.support ↔ 4 * p.1 ^ 2 = saddleProfile p.2 :=
    fun p => Set.ext_iff.1 hC' p
  set K := w '' (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
  have hKc : IsClosed K := ((isCompact_Icc.prod isCompact_Icc).image hwc).isClosed
  have hsame : ∀ y, y ∉ K → (y ∈ C'.support ↔ y ∈ C.support) := fun y hy => by
    by_cases hyr : y ∈ range w
    · obtain ⟨p, rfl⟩ := hyr
      rw [hmemC, hmemC']
      have hp : p ∉ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := fun hp => hy ⟨p, hp, rfl⟩
      by_cases hy1 : |p.2| ≤ 1
      · have hx : 1 < |p.1| := not_le.1 fun hx => hp ⟨abs_le.1 hx, abs_le.1 hy1⟩
        have hbig : 1 < 4 * p.1 ^ 2 := by nlinarith [sq_abs p.1]
        exact iff_of_false (fun e => by linarith [saddleProfile_le_one p.2]) (fun e => by linarith)
      · rw [saddleProfile_eq_one (by linarith [not_le.1 hy1])]
    · exact ⟨fun hc => (hsupp.symm.subset ⟨hc, hyr⟩).1, fun hc => (hsupp.subset ⟨hc, hyr⟩).1⟩
  have heqK : ∀ y, y ∉ C.support → y ∉ K → σ' y = σ y := fun y h1 h2 =>
    (heq fun hy => hy.elim h1 h2).symm
  have hKr : K ⊆ range w := image_subset_range _ _
  -- the colours in the window
  have hinside : ∀ p ∈ insideTurns, σ' (w p) = t :=
    fun p (hp : 4 * p.1 ^ 2 < saddleProfile p.2) => by
    set e : ℝ := if 0 ≤ p.2 then 1 else -1
    have he : e * p.2 = |p.2| := by
      simp only [e]
      split_ifs with h0
      · rw [one_mul, abs_of_nonneg h0]
      · rw [neg_one_mul, abs_of_neg (not_le.1 h0)]
    have he1 : e * e = 1 := by simp only [e]; split_ifs <;> norm_num
    set V : Set (ℝ × ℝ) := (fun u : ℝ => (p.1, e * u)) '' Ici |p.2|
    have hV : IsPreconnected (w '' V) :=
      (isPreconnected_Ici.image _ (by fun_prop : Continuous fun u : ℝ =>
        (p.1, e * u)).continuousOn).image w hwc.continuousOn
    have hVC : w '' V ⊆ C'.supportᶜ := by
      rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩ hc
      rw [hmemC'] at hc
      have := saddleProfile_mono (a := p.2) (b := e * u)
        (by rw [mul_pow, sq, sq e, he1, one_mul, ← sq, ← sq_abs p.2]
            exact pow_le_pow_left₀ (abs_nonneg _) hu 2)
      linarith
    set q : ℝ × ℝ := (p.1, e * (|p.2| + 2))
    have hqy : 2 ≤ |q.2| := by
      rw [abs_mul, show |e| = 1 by simp only [e]; split_ifs <;> norm_num, one_mul,
        abs_of_pos (by positivity)]
      linarith [abs_nonneg p.2]
    rw [hσ'.eq_of_isPreconnected hV hVC
      ⟨p, ⟨|p.2|, self_mem_Ici, by
        change (p.1, e * |p.2|) = p
        rw [← he, ← mul_assoc, he1, one_mul]⟩, rfl⟩
      ⟨q, ⟨|p.2| + 2, show |p.2| ≤ _ by linarith, rfl⟩, rfl⟩]
    have hq : q ∈ Saddle.strip := show 4 * p.1 ^ 2 < 1 from hp.trans_le (saddleProfile_le_one _)
    rw [heqK _ (hPC (hmid ⟨q, hq, rfl⟩)) fun ⟨z, hz, hzq⟩ => ?_, h.colour _ (hmid ⟨q, hq, rfl⟩)]
    rw [hw.injective hzq] at hz
    linarith [abs_le.2 hz.2]
  have hbetween : ∀ p ∈ betweenTurns, σ' (w p) = s := fun p (hp : saddleProfile p.2 < _) => by
    set e : ℝ := if 0 ≤ p.1 then 1 else -1
    have he : e * p.1 = |p.1| := by
      simp only [e]
      split_ifs with h0
      · rw [one_mul, abs_of_nonneg h0]
      · rw [neg_one_mul, abs_of_neg (not_le.1 h0)]
    have he1 : e * e = 1 := by simp only [e]; split_ifs <;> norm_num
    set V : Set (ℝ × ℝ) := (fun u : ℝ => (e * u, p.2)) '' Ici |p.1|
    have hV : IsPreconnected (w '' V) :=
      (isPreconnected_Ici.image _ (by fun_prop : Continuous fun u : ℝ =>
        (e * u, p.2)).continuousOn).image w hwc.continuousOn
    have hVC : w '' V ⊆ C'.supportᶜ := by
      rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩ hc
      rw [hmemC', mul_pow, sq e, he1, one_mul] at hc
      have : p.1 ^ 2 ≤ u ^ 2 := by
        rw [← sq_abs p.1]
        exact pow_le_pow_left₀ (abs_nonneg _) hu 2
      linarith
    set q : ℝ × ℝ := (e * (|p.1| + 2), p.2)
    have hq1 : 2 ≤ |q.1| := by
      rw [abs_mul, show |e| = 1 by simp only [e]; split_ifs <;> norm_num, one_mul,
        abs_of_pos (by positivity)]
      linarith [abs_nonneg p.1]
    have hqo : q ∈ outside := show 1 < 4 * q.1 ^ 2 by nlinarith [sq_abs q.1]
    rw [hσ'.eq_of_isPreconnected hV hVC
      ⟨p, ⟨|p.1|, self_mem_Ici, by
        change (e * |p.1|, p.2) = p
        rw [← he, ← mul_assoc, he1, one_mul]⟩, rfl⟩
      ⟨q, ⟨|p.1| + 2, show |p.1| ≤ _ by linarith, rfl⟩, rfl⟩]
    rw [heqK _ (fun hc => (show 1 < 4 * q.1 ^ 2 from hqo).ne' ((hmemC q).1 hc))
      fun ⟨z, hz, hzq⟩ => ?_, (houts q hqo).1]
    rw [hw.injective hzq] at hz
    linarith [abs_le.2 hz.1]
  have htri : ∀ p, w p ∉ C'.support → p ∈ insideTurns ∨ p ∈ betweenTurns := fun p hp =>
    (lt_or_gt_of_ne fun e => hp ((hmemC' p).2 e) :
      4 * p.1 ^ 2 < saddleProfile p.2 ∨ saddleProfile p.2 < 4 * p.1 ^ 2)
  -- the new region
  set P' := P \ w '' core
  have hPr : P ∩ range w = w '' Saddle.strip := by
    refine Subset.antisymm ?_ (subset_inter hmid (image_subset_range _ _))
    rintro _ ⟨hyP, p, rfl⟩
    rcases lt_trichotomy (4 * p.1 ^ 2) 1 with h1 | h1 | h1
    · exact ⟨p, h1, rfl⟩
    · exact absurd ((hmemC p).2 h1) (hPC hyP)
    · exact absurd hyP (houts p h1).2
  have hP'mem : ∀ p, w p ∈ P' ↔ p ∈ insideTurns := fun p => by
    rw [← strip_diff_core]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨q, hq, hqp⟩ := hPr.subset ⟨h1, p, rfl⟩
      rw [hw.injective hqp] at hq
      exact ⟨hq, fun hc => h2 ⟨p, hc, rfl⟩⟩
    · exact fun hp => ⟨hmid ⟨p, hp.1, rfl⟩, fun hc => hp.2 (hw.injective.mem_set_image.1 hc)⟩
  have hcoreK : w '' core ⊆ K := by
    refine image_mono fun p ⟨⟨_, hx⟩, hy⟩ => ⟨abs_le.1 ?_, abs_le.1 hy⟩
    nlinarith [sq_abs p.1, abs_nonneg p.1, show 4 * p.1 ^ 2 ≤ 1 from hx]
  have hP'C : P' ⊆ C'.supportᶜ := fun y hy hc => by
    by_cases hyr : y ∈ range w
    · obtain ⟨p, rfl⟩ := hyr
      exact (show 4 * p.1 ^ 2 < saddleProfile p.2 from (hP'mem p).1 hy).ne ((hmemC' p).1 hc)
    · exact hPC hy.1 ((hsame y fun hK => hyr (hKr hK)).1 hc)
  have hhalf : ∀ ε : ℝ, ε = 1 ∨ ε = -1 → ∀ p ∈ insideTurns, 0 < ε * p.2 →
      ∃ S : Set (ℝ × ℝ), IsPreconnected S ∧ S ⊆ insideTurns ∧ p ∈ S ∧ (0, ε * 2) ∈ S := by
    intro ε hε p hp hpy
    have habs : |p.2| = ε * p.2 := by
      rcases hε with rfl | rfl <;> simp only [one_mul, neg_one_mul] at hpy ⊢
      · exact abs_of_pos hpy
      · exact abs_of_neg (by linarith)
    have hlow : 1 / 2 < ε * p.2 := habs ▸ saddleProfile_pos_iff.1
      (lt_of_le_of_lt (by positivity) (show 4 * p.1 ^ 2 < _ from hp))
    refine ⟨segment ℝ p (0, p.2) ∪ segment ℝ ((0 : ℝ), p.2) (0, ε * 2),
      IsPreconnected.union (0, p.2) (right_mem_segment ℝ _ _) (left_mem_segment ℝ _ _)
        (convex_segment _ _).isPreconnected (convex_segment _ _).isPreconnected,
      union_subset ?_ ?_, .inl (left_mem_segment ℝ _ _), .inr (right_mem_segment ℝ _ _)⟩
    · rintro z ⟨a, b, ha, hb, hab, rfl⟩
      change 4 * (a • p + b • ((0 : ℝ), p.2)).1 ^ 2 < saddleProfile (a • p + b • ((0 : ℝ), p.2)).2
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_zero,
        add_zero]
      rw [← add_mul, hab, one_mul]
      refine lt_of_le_of_lt ?_ (show 4 * p.1 ^ 2 < _ from hp)
      nlinarith [mul_nonneg (mul_nonneg (show 0 ≤ 1 - a by linarith) (show 0 ≤ 1 + a by linarith))
        (sq_nonneg p.1)]
    · rintro z ⟨a, b, ha, hb, hab, rfl⟩
      change 4 * (a • ((0 : ℝ), p.2) + b • ((0 : ℝ), ε * 2)).1 ^ 2 < saddleProfile _
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_zero,
        add_zero]
      rw [sq, zero_mul, mul_zero, saddleProfile_pos_iff]
      have : ε * (a * p.2 + b * (ε * 2)) = a * (ε * p.2) + b * 2 := by
        rcases hε with rfl | rfl <;> ring
      have hlarge : 1 / 2 < ε * (a * p.2 + b * (ε * 2)) := by
        rw [this]
        rcases ha.eq_or_lt with rfl | ha'
        · linarith
        · nlinarith [mul_lt_mul_of_pos_left hlow ha']
      exact hlarge.trans_le (by
        rcases hε with rfl | rfl <;> [exact (one_mul _).trans_le (le_abs_self _);
        exact (neg_one_mul _).trans_le (neg_le_abs _)])
  have hΓP' : Γ ⊆ P' := fun y hy => ⟨(hΓP hy).1, fun hc => (hΓP hy).2 (hcoreK hc)⟩
  have hP'conn : P' ⊆ connectedComponentIn P' (w (0, 2)) := by
    intro z hz
    have hP'o : IsOpen P' :=
      (isOpen_region h.mem).sdiff (isCompact_core.image hwc).isClosed
    have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) X
    set O := connectedComponentIn P' z
    have hzO : z ∈ O := mem_connectedComponentIn hz
    obtain ⟨p, hp, hpO⟩ : ∃ p ∈ insideTurns, w p ∈ O := by
      by_contra hnone
      push Not at hnone
      have hcl : ∀ x ∈ P, x ∈ closure O → x ∈ O := fun x hxP hxO => by
        by_cases hxc : x ∈ w '' core
        · obtain ⟨q, hq, rfl⟩ := hxc
          obtain ⟨q', hq'', hqq⟩ := hPr.subset ⟨hxP, q, rfl⟩
          rw [hw.injective hqq] at hq''
          obtain ⟨y, hy, hyO⟩ := mem_closure_iff.1 hxO _ (hw.isOpenMap _
            (isOpen_lt (by fun_prop : Continuous fun p : ℝ × ℝ => 4 * p.1 ^ 2) continuous_const))
            ⟨q, hq'', rfl⟩
          obtain ⟨r, -, rfl⟩ := hy
          exact absurd hyO (hnone r ((hP'mem r).1 (connectedComponentIn_subset _ _ hyO)))
        · obtain ⟨y, hyx, hyO⟩ := mem_closure_iff.1 hxO _ hP'o.connectedComponentIn
            (mem_connectedComponentIn ⟨hxP, hxc⟩)
          change x ∈ connectedComponentIn P' z
          rw [connectedComponentIn_eq hyO, ← connectedComponentIn_eq hyx]
          exact mem_connectedComponentIn ⟨hxP, hxc⟩
      have hsub := hPc.isPreconnected.subset_left_of_subset_union (u := O)
        (v := (closure O)ᶜ) hP'o.connectedComponentIn isClosed_closure.isOpen_compl
        (disjoint_left.2 fun x hx hx' => hx' (subset_closure hx))
        (fun x hx => (em (x ∈ closure O)).imp (hcl x hx) id) ⟨z, hz.1, hzO⟩
      have h0 := connectedComponentIn_subset _ _ (hsub hP)
      have : (4 : ℝ) * (0 : ℝ) ^ 2 < saddleProfile 0 := (hP'mem (0, 0)).1 h0
      rw [saddleProfile_zero] at this
      norm_num at this
    have hp0 : 1 / 2 < |p.2| := saddleProfile_pos_iff.1
      (lt_of_le_of_lt (by positivity) (show 4 * p.1 ^ 2 < _ from hp))
    obtain ⟨ε, hε, hpy⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ 0 < ε * p.2 := by
      rcases le_or_gt 0 p.2 with h0 | h0
      · exact ⟨1, .inl rfl, by rw [abs_of_nonneg h0] at hp0; linarith⟩
      · exact ⟨-1, .inr rfl, by linarith⟩
    obtain ⟨S, hS, hSi, hpS, hendS⟩ := hhalf ε hε p hp hpy
    have hSP : w '' S ⊆ P' := image_subset_iff.2 fun q hq => (hP'mem q).2 (hSi hq)
    have he : w (0, ε * 2) ∈ Γ := by rcases hε with rfl | rfl <;> simpa
    have hzΓ : w (0, 2) ∈ O := by
      change w (0, 2) ∈ connectedComponentIn P' z
      rw [connectedComponentIn_eq hpO]
      exact (IsPreconnected.union' (s := w '' S) (t := Γ)
        ⟨w (0, ε * 2), ⟨(0, ε * 2), hendS, rfl⟩, he⟩ (hS.image w hwc.continuousOn) hΓ
        ).subset_connectedComponentIn (.inl ⟨p, hpS, rfl⟩) (union_subset hSP hΓP') (.inr hΓ₁)
    rw [← connectedComponentIn_eq hzΓ]
    exact hzO
  have hP'pre : IsPreconnected P' :=
    (Subset.antisymm hP'conn (connectedComponentIn_subset _ _)).symm ▸
      isPreconnected_connectedComponentIn
  have h02 : w (0, 2) ∈ P' := hΓP' hΓ₁
  have hP'reg : P' ∈ C'.regions := by
    refine ⟨w (0, 2), hP'C h02, Subset.antisymm ?_
      (hP'pre.subset_connectedComponentIn h02 hP'C)⟩
    refine (isPreconnected_connectedComponentIn).subset_left_of_subset_union
      (v := (closure P')ᶜ)
      ((isOpen_region h.mem).sdiff (isCompact_core.image hwc).isClosed)
      isClosed_closure.isOpen_compl (disjoint_left.2 fun x hx hx' => hx' (subset_closure hx))
      (fun x hx => ?_) ⟨_, mem_connectedComponentIn (hP'C h02), h02⟩
    refine (em (x ∈ closure P')).imp (fun hxc => ?_) id
    have hxC' : x ∉ C'.support := connectedComponentIn_subset _ _ hx
    by_cases hxr : x ∈ range w
    · obtain ⟨p, rfl⟩ := hxr
      rcases htri p hxC' with hp | hp
      · exact (hP'mem p).2 hp
      · obtain ⟨y, ⟨q, hq, rfl⟩, hyP⟩ := mem_closure_iff.1 hxc _ (hw.isOpenMap _
          (isOpen_lt (continuous_saddleProfile.comp continuous_snd)
            (by fun_prop : Continuous fun p : ℝ × ℝ => 4 * p.1 ^ 2))) ⟨p, hp, rfl⟩
        exact absurd ((hP'mem q).1 hyP) (not_lt.2 (le_of_lt hq) : ¬ 4 * q.1 ^ 2 < _)
    · rcases closure_region_subset h.mem (closure_mono sdiff_subset hxc) with hxP | hxS
      · exact ⟨hxP, fun hc => hxr (image_subset_range _ _ hc)⟩
      · exact absurd ((hsame x fun hK => hxr (hKr hK)).2 hxS) hxC'
  have hcol' : ∀ y ∈ P', σ' y = t := fun y hy => by
    rw [hσ'.eq_of_isPreconnected hP'pre hP'C hy h02]
    exact hinside _ ((hP'mem _).1 h02)
  -- points off the new region
  have hother : ∀ y, y ∉ C'.support → y ∉ P' → ∃ z, z ∉ C.support ∧ z ∉ P ∧ σ z = σ' y ∧
      ∀ V ∈ C'.regions, z ∈ V → y ∈ V := fun y hy hyP => by
    by_cases hyr : y ∈ range w
    · obtain ⟨p, rfl⟩ := hyr
      rcases htri p hy with hp | hp
      · exact absurd ((hP'mem p).2 hp) hyP
      set q : ℝ × ℝ := (if 0 ≤ p.1 then |p.1| + 2 else -(|p.1| + 2), p.2)
      have hq2 : 4 ≤ q.1 ^ 2 := by
        simp only [q]
        split_ifs <;> nlinarith [abs_nonneg p.1]
      have hqo : q ∈ outside := show 1 < 4 * q.1 ^ 2 by linarith
      refine ⟨w q, fun hc => (show 1 < 4 * q.1 ^ 2 from hqo).ne' ((hmemC q).1 hc), (houts q hqo).2,
        by rw [(houts q hqo).1, hbetween p hp], fun V hV hqV => ?_⟩
      refine subset_region hV ((convex_segment p q).isPreconnected.image w hwc.continuousOn) ?_
        ⟨q, right_mem_segment ℝ _ _, rfl⟩ hqV ⟨p, left_mem_segment ℝ _ _, rfl⟩
      rintro _ ⟨r, ⟨a, b, ha, hb, hab, rfl⟩, rfl⟩ hc
      rw [hmemC'] at hc
      have h2 : (a • p + b • q).2 = p.2 := by
        simp only [q, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        rw [← add_mul, hab, one_mul]
      rw [h2] at hc
      have h1 : p.1 ^ 2 ≤ (a • p + b • q).1 ^ 2 := by
        simp only [q, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        split_ifs with h0
        · rw [abs_of_nonneg h0]
          exact pow_le_pow_left₀ h0 (by nlinarith) 2
        · rw [abs_of_neg (not_le.1 h0), ← neg_sq p.1, ← neg_sq (_ + _ : ℝ)]
          exact pow_le_pow_left₀ (by linarith) (by nlinarith) 2
      linarith [show saddleProfile p.2 < 4 * p.1 ^ 2 from hp]
    · have hyK : y ∉ K := fun hK => hyr (hKr hK)
      exact ⟨y, fun hc => hy ((hsame y hyK).2 hc),
        fun hP0 => hyP ⟨hP0, fun hc => hyr (image_subset_range _ _ hc)⟩,
        (heqK y (fun hc => hy ((hsame y hyK).2 hc)) hyK).symm, fun V _ hV => hV⟩
  refine ⟨P', ⟨hP'reg, hcol', h.ne, fun x hx => ?_⟩, ?_, fun χ hχ => ?_, fun c χ hχ => ?_,
    fun y hy hyP => ?_⟩
  · by_cases hxr : x ∈ range w
    · filter_upwards [eventually_nhdsWithin_of_eventually_nhds
        (hw.isOpen_range.eventually_mem hxr), self_mem_nhdsWithin] with y ⟨p, hp⟩ hy
      subst hp
      exact (htri p hy).imp (hP'mem p).2 (hbetween p)
    · have hxK : x ∉ K := fun hK => hxr (hKr hK)
      have hx' : x ∈ closure P ∩ C.support :=
        ⟨closure_mono sdiff_subset hx.1, (hsame x hxK).1 hx.2⟩
      have hev := eventually_nhdsWithin_iff.1 (h.neighbour x hx')
      refine eventually_nhdsWithin_iff.2 ?_
      filter_upwards [hev, hKc.isOpen_compl.eventually_mem hxK] with y hy hyK hyC'
      have hyC : y ∉ C.support := fun hc => hyC' ((hsame y hyK).2 hc)
      rcases hy hyC with hyP | hys
      · exact .inl ⟨hyP, fun hc => hyK (hcoreK hc)⟩
      · exact .inr ((heqK y hyC hyK).trans hys)
  · classical
    have hg : ∀ V ∈ C.regions, V ≠ P → V ⊆ C'.supportᶜ := fun V hV hne y hy hc => by
      have hyP : y ∉ P := fun hyP => hne (Subset.antisymm
        (subset_region h.mem (isConnected_region hV).1.isPreconnected (isConnected_region hV).2
          hy hyP) (subset_region hV hPc.isPreconnected hPC hyP hy))
      by_cases hyr : y ∈ range w
      · obtain ⟨p, rfl⟩ := hyr
        rcases lt_trichotomy (4 * p.1 ^ 2) 1 with h1 | h1 | h1
        · exact hyP (hmid ⟨p, h1, rfl⟩)
        · exact (isConnected_region hV).2 hy ((hmemC p).2 h1)
        · linarith [(hmemC' p).1 hc, saddleProfile_le_one p.2]
      · exact (isConnected_region hV).2 hy ((hsame y fun hK => hyr (hKr hK)).1 hc)
    let g : Set X → Set X := fun V =>
      if hV : V.Nonempty then connectedComponentIn C'.supportᶜ hV.some else ∅
    have hsub : C'.regions ⊆ insert P' (g '' (C.regions \ {P})) := by
      rintro V ⟨y, hy, rfl⟩
      by_cases hyP : y ∈ P'
      · exact .inl (Subset.antisymm (subset_region hP'reg isPreconnected_connectedComponentIn
          (connectedComponentIn_subset _ _) (mem_connectedComponentIn hy) hyP)
          (hP'pre.subset_connectedComponentIn hyP hP'C))
      obtain ⟨z, hz, hzP, -, hzV⟩ := hother y hy hyP
      set W := connectedComponentIn C.supportᶜ z
      have hW : W ∈ C.regions := ⟨z, hz, rfl⟩
      have hWne : W ≠ P := fun e => hzP (e ▸ mem_connectedComponentIn hz)
      refine .inr ⟨W, ⟨hW, hWne⟩, ?_⟩
      have hne : W.Nonempty := ⟨z, mem_connectedComponentIn hz⟩
      simp only [g, dif_pos hne]
      have hmem := hne.some_mem
      have hreg : connectedComponentIn C'.supportᶜ hne.some ∈ C'.regions :=
        ⟨_, hg W hW hWne hmem, rfl⟩
      exact connectedComponentIn_eq (hzV _ hreg (isPreconnected_connectedComponentIn
        |>.subset_connectedComponentIn hmem (hg W hW hWne) (mem_connectedComponentIn hz)))
    calc C'.regions.ncard ≤ (insert P' (g '' (C.regions \ {P}))).ncard :=
          ncard_le_ncard hsub ((hfin.sdiff.image g).insert P')
      _ ≤ (g '' (C.regions \ {P})).ncard + 1 := ncard_insert_le _ _
      _ ≤ (C.regions \ {P}).ncard + 1 := by grw [ncard_image_le (hfin.sdiff)]
      _ = C.regions.ncard := ncard_sdiff_singleton_add_one h.mem hfin
  · exact hasEulerChar_diff_core hw (isOpen_region h.mem) hPr hχ
  · have hlo := isOpen_levelSet hσ c
    have hin : ∀ p, w p ∉ C.support → σ (w p) = if p ∈ Saddle.strip then t else s := fun p hp => by
      split_ifs with h1
      · exact h.colour _ (hmid ⟨p, h1, rfl⟩)
      · exact (houts p (lt_of_le_of_ne (not_lt.1 h1) fun e => hp ((hmemC p).2 e.symm))).1
    have houtr : ∀ y, y ∉ range w → (y ∈ C'.levelSet σ' c ↔ y ∈ C.levelSet σ c) := fun y hy => by
      have hyK : y ∉ K := fun hK => hy (hKr hK)
      simp only [levelSet, mem_inter_iff, mem_compl_iff, mem_preimage, mem_singleton_iff,
        hsame y hyK]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, heqK y h1 hyK ▸ h2⟩,
        fun ⟨h1, h2⟩ => ⟨h1, (heqK y h1 hyK).trans h2⟩⟩
    rcases eq_or_ne c t with rfl | hct
    · rw [if_pos rfl, if_neg h.ne, sub_zero]
      have hAw : C.levelSet σ c ∩ range w = w '' Saddle.strip := by
        refine Subset.antisymm ?_ fun y ⟨p, hp, hy⟩ =>
          ⟨hy ▸ ⟨hPC (hmid ⟨p, hp, rfl⟩), h.colour _ (hmid ⟨p, hp, rfl⟩)⟩, p, hy⟩
        rintro _ ⟨⟨hp, hpc⟩, p, rfl⟩
        rw [mem_preimage, mem_singleton_iff, hin p hp] at hpc
        split_ifs at hpc with h1
        · exact ⟨p, h1, rfl⟩
        · exact absurd hpc.symm h.ne
      rw [show C'.levelSet σ' c = C.levelSet σ c \ w '' core from ?_]
      · exact hasEulerChar_diff_core hw hlo hAw hχ
      ext y
      by_cases hy : y ∈ range w
      · obtain ⟨p, rfl⟩ := hy
        rw [Set.mem_sdiff, hw.injective.mem_set_image]
        constructor
        · rintro ⟨hp, hpc : σ' (w p) = c⟩
          rcases htri p hp with h1 | h1
          · rw [← strip_diff_core] at h1
            exact ⟨⟨hPC (hmid ⟨p, h1.1, rfl⟩), h.colour _ (hmid ⟨p, h1.1, rfl⟩)⟩, h1.2⟩
          · exact absurd ((hbetween p h1).symm.trans hpc).symm h.ne
        · rintro ⟨hl, hcore⟩
          obtain ⟨q, hq, hqp⟩ := hAw.subset ⟨hl, p, rfl⟩
          rw [hw.injective hqp] at hq
          have hi : p ∈ insideTurns := strip_diff_core ▸ ⟨hq, hcore⟩
          exact ⟨hP'C ((hP'mem p).2 hi), hinside p hi⟩
      · rw [houtr y hy, Set.mem_sdiff, and_iff_left fun hc => hy (image_subset_range _ _ hc)]
    rcases eq_or_ne c s with rfl | hcs
    · rw [if_neg h.ne.symm, if_pos rfl, add_zero]
      have hAw : C.levelSet σ c ∩ range w = w '' outside := by
        refine Subset.antisymm ?_ fun y ⟨p, hp, hy⟩ => ⟨hy ▸ ⟨fun hc => (show 1 < 4 * p.1 ^ 2
          from hp).ne' ((hmemC p).1 hc), (houts p hp).1⟩, p, hy⟩
        rintro _ ⟨⟨hp, hpc⟩, p, rfl⟩
        rw [mem_preimage, mem_singleton_iff, hin p hp] at hpc
        split_ifs at hpc with h1
        · exact absurd hpc h.ne
        · exact ⟨p, lt_of_le_of_ne (not_lt.1 h1) fun e => hp ((hmemC p).2 e.symm), rfl⟩
      rw [show C'.levelSet σ' c = C.levelSet σ c ∪ w '' betweenTurns from ?_]
      · exact hasEulerChar_union_bridge hw hlo hAw hχ
      ext y
      by_cases hy : y ∈ range w
      · obtain ⟨p, rfl⟩ := hy
        rw [mem_union, hw.injective.mem_set_image]
        constructor
        · rintro ⟨hp, hpc : σ' (w p) = c⟩
          rcases htri p hp with h1 | h1
          · exact absurd ((hinside p h1).symm.trans hpc) h.ne
          · exact .inr h1
        · intro hl
          have hb : p ∈ betweenTurns := hl.elim (fun hl => by
            obtain ⟨q, hq, hqp⟩ := hAw.subset ⟨hl, p, rfl⟩
            rw [hw.injective hqp] at hq
            exact lt_of_le_of_lt (saddleProfile_le_one p.2) hq) id
          exact ⟨fun hc => (show saddleProfile p.2 < _ from hb).ne' ((hmemC' p).1 hc),
            hbetween p hb⟩
      · rw [houtr y hy, mem_union, or_iff_left fun hc => hy (image_subset_range _ _ hc)]
    · rw [if_neg hct, if_neg hcs, add_zero, sub_zero]
      refine hχ.of_homeomorph (Homeomorph.setCongr ?_)
      ext y
      by_cases hy : y ∈ range w
      · obtain ⟨p, rfl⟩ := hy
        refine iff_of_false (fun hl => ?_) fun hl => ?_
        · have := (hin p hl.1).symm.trans hl.2
          split_ifs at this <;> simp_all
        · rcases htri p hl.1 with h1 | h1
          · exact hct ((hinside p h1).symm.trans hl.2).symm
          · exact hcs ((hbetween p h1).symm.trans hl.2).symm
      · exact (houtr y hy).symm
  · obtain ⟨z, h1, h2, h3, -⟩ := hother y hy hyP
    exact ⟨z, h1, h2, h3⟩

/-- The ring between two concentric circles of the plane is an embedded annulus. -/
private theorem exists_embedding_ring {ρ : ℝ} (hρ : 1 < ρ) :
    ∃ d : Circle × ℝ → ℂ, IsEmbedding d ∧ range d = {z : ℂ | 1 < ‖z‖ ∧ ‖z‖ < ρ} := by
  set φ : ℝ → ℝ := fun u => Real.log ρ * (Real.arctan u / Real.pi + 1 / 2) with hφdef
  have hlog : 0 < Real.log ρ := Real.log_pos hρ
  have hmono : StrictMono φ := fun a b hab => mul_lt_mul_of_pos_left
    (by linarith [div_lt_div_of_pos_right (Real.arctan_strictMono hab) Real.pi_pos]) hlog
  have hrange : range φ = Ioo 0 (Real.log ρ) := by
    ext x
    constructor
    · rintro ⟨u, rfl⟩
      have h1 : -(1 / 2) < Real.arctan u / Real.pi := by
        rw [lt_div_iff₀ Real.pi_pos]
        linarith [Real.neg_pi_div_two_lt_arctan u]
      have h2 : Real.arctan u / Real.pi < 1 / 2 := by
        rw [div_lt_iff₀ Real.pi_pos]
        linarith [Real.arctan_lt_pi_div_two u]
      exact ⟨mul_pos hlog (by linarith), by
        calc φ u < Real.log ρ * 1 := mul_lt_mul_of_pos_left (by linarith) hlog
          _ = Real.log ρ := mul_one _⟩
    · intro hx
      refine ⟨Real.tan ((x / Real.log ρ - 1 / 2) * Real.pi), ?_⟩
      have h1 : x / Real.log ρ < 1 := (div_lt_one hlog).2 hx.2
      have h2 : 0 < x / Real.log ρ := div_pos hx.1 hlog
      simp only [hφdef]
      rw [Real.arctan_tan (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos]),
        mul_div_cancel_right₀ _ Real.pi_ne_zero, sub_add_cancel, mul_div_cancel₀ _ hlog.ne']
  have hφ : IsEmbedding φ := hmono.isEmbedding_of_ordConnected (hrange ▸ ordConnected_Ioo)
  refine ⟨fun z => (circleProdRealHomeomorph (z.1, φ z.2) : {w : ℂ // w ≠ 0}),
    IsEmbedding.subtypeVal.comp (circleProdRealHomeomorph.isEmbedding.comp
      (IsEmbedding.id.prodMap hφ)), ?_⟩
  have hnorm : ∀ p : Circle × ℝ, ‖(circleProdRealHomeomorph p : ℂ)‖ = Real.exp p.2 := fun p => by
    change ‖Real.exp p.2 • (p.1 : ℂ)‖ = _
    rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg (Real.exp_pos _).le]
  ext z
  constructor
  · rintro ⟨p, rfl⟩
    have h := hrange.subset (mem_range_self p.2)
    simp only [mem_ofPred_eq, hnorm]
    exact ⟨Real.one_lt_exp_iff.2 h.1, (Real.lt_log_iff_exp_lt (by linarith)).1 h.2⟩
  · rintro ⟨h1, h2⟩
    have hz : z ≠ 0 := by rw [← norm_pos_iff]; linarith
    obtain ⟨q, hq⟩ := circleProdRealHomeomorph.surjective ⟨z, hz⟩
    have hn : Real.exp q.2 = ‖z‖ := by rw [← hnorm, hq]
    obtain ⟨u, hu⟩ := hrange.symm.subset (show q.2 ∈ Ioo 0 (Real.log ρ) from
      ⟨Real.one_lt_exp_iff.1 (hn ▸ h1), (Real.lt_log_iff_exp_lt (by linarith)).2 (hn ▸ h2)⟩)
    refine ⟨(q.1, u), ?_⟩
    simp only [hu]
    exact congrArg Subtype.val hq

/-- An isolated disc is removed with its circle. -/
theorem IsIsolated.disc_step [T2Space X] {P : Set X} {t s : ℤ} (h : C.IsIsolated σ P t s)
    (hσ : C.IsColouring σ) (hfin : C.regions.Finite) {i : Fin C.numCurves} {f : ℂ → X} {ρ : ℝ}
    (hρ : 1 < ρ) (hf : IsOpenEmbedding ((ball (0 : ℂ) ρ).domRestrict f))
    (hcurve : f '' sphere 0 1 = (C.curve i).range) (hdisc : f '' ball 0 1 = P)
    (hothers : ∀ j ≠ i, Disjoint (C.curve j).range (f '' ball 0 ρ)) :
    ∃ (C' : CurveSystem X) (σ' : X → ℤ), C'.IsColouring σ' ∧
      C'.regions.ncard < C.regions.ncard ∧ σ (f 0) = t ∧ σ' (f 0) = s ∧
      ContinuousOn f (closedBall 0 1) ∧ InjOn f (closedBall 0 1) ∧
      C.support = C'.support ∪ f '' sphere 0 1 ∧ Disjoint C'.support (f '' closedBall 0 1) ∧
      EqOn σ σ' (C.support ∪ f '' closedBall 0 1)ᶜ ∧
      HasEulerChar P 1 ∧ IsTransfer C σ C' σ' t s (-1) ∧
      ∀ y, y ∉ C'.support → ∃ z, z ∉ C.support ∧ z ∉ P ∧ σ z = σ' y := by
  classical
  set B := ball (0 : ℂ) ρ
  have hfc : ContinuousOn f B := continuousOn_iff_continuous_domRestrict.2 hf.continuous
  have hfi : InjOn f B := injOn_iff_injective.2 hf.injective
  have hsubB : closedBall (0 : ℂ) 1 ⊆ B := closedBall_subset_ball hρ
  have himgo : ∀ S ⊆ B, IsOpen S → IsOpen (f '' S) := fun S hS hSo => by
    have := hf.isOpenMap _ (hSo.preimage continuous_subtype_val)
    rwa [Set.domRestrict_eq, image_comp, Subtype.image_preimage_coe, inter_eq_right.2 hS] at this
  set D := f '' closedBall 0 1
  have hDc : IsClosed D := ((isCompact_closedBall _ _).image_of_continuousOn
    (hfc.mono hsubB)).isClosed
  have hDeq : D = P ∪ (C.curve i).range := by
    rw [← hdisc, ← hcurve, ← image_union, ball_union_sphere]
  have hPC := (isConnected_region h.mem).2
  -- the curves
  have hn : C.numCurves ≠ 0 := fun e => (e ▸ i).elim0
  obtain ⟨n, hn'⟩ := Nat.exists_eq_succ_of_ne_zero hn
  set i' : Fin (n + 1) := Fin.cast hn' i
  let C' : CurveSystem X :=
    { numCurves := n
      curve := fun j => C.curve (Fin.cast hn'.symm (i'.succAbove j))
      disjoint := fun j k hjk => C.disjoint fun e =>
        hjk (Fin.succAbove_right_injective (Fin.cast_injective _ e)) }
  have hC' : ∀ y, y ∈ C'.support ↔ ∃ j ≠ i, y ∈ (C.curve j).range := fun y => by
    simp only [support, mem_iUnion]
    refine ⟨fun ⟨j, hj⟩ => ⟨_, fun e => Fin.succAbove_ne i' j (Fin.ext (congrArg Fin.val e :)), hj⟩,
      ?_⟩
    rintro ⟨j, hj, hy⟩
    obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq (x := Fin.cast hn' j) (y := i')
      fun e => hj (Fin.cast_injective _ e)
    refine ⟨k, ?_⟩
    change y ∈ (C.curve (Fin.cast hn'.symm (i'.succAbove k))).range
    rwa [hk]
  have hsup : C.support = C'.support ∪ f '' sphere 0 1 := by
    ext y
    simp only [mem_union, hC', hcurve]
    constructor
    · intro hy
      obtain ⟨j, hj⟩ := mem_iUnion.1 hy
      rcases eq_or_ne j i with rfl | hne
      exacts [.inr hj, .inl ⟨j, hne, hj⟩]
    · rintro (⟨j, -, hj⟩ | hj) <;> exact mem_iUnion.2 ⟨_, hj⟩
  have hdisj : Disjoint C'.support (f '' B) := disjoint_left.2 fun y hy hyB => by
    obtain ⟨j, hj, hyj⟩ := (hC' y).1 hy
    exact disjoint_left.1 (hothers j hj) hyj hyB
  have hoff : ∀ y, y ∉ D → (y ∈ C'.support ↔ y ∈ C.support) := fun y hy =>
    ⟨fun hc => hsup.superset (.inl hc), fun hc => Or.resolve_right (hsup.subset hc) fun hs =>
      hy (image_mono sphere_subset_closedBall hs)⟩
  -- the ring outside
  set R : Set ℂ := {z | 1 < ‖z‖ ∧ ‖z‖ < ρ}
  obtain ⟨d, hd, hdr⟩ := exists_embedding_ring hρ
  have hRB : R ⊆ B := fun z hz => mem_ball_zero_iff.2 hz.2
  have hringmem : ∀ z ∈ R, f z ∉ D := fun z hz hzD => by
    obtain ⟨v, hv, hvz⟩ := hzD
    obtain rfl := hfi (hsubB hv) (hRB hz) hvz
    exact (mem_closedBall_zero_iff.1 hv).not_gt hz.1
  have hRpre : IsPreconnected (f '' R) := by
    refine IsPreconnected.image ?_ f (hfc.mono hRB)
    show IsPreconnected R
    rw [show R = range d from hdr.symm]
    exact isPreconnected_range hd.continuous
  have hRC : f '' R ⊆ C.supportᶜ := by
    rintro _ ⟨z, hz, rfl⟩ hc
    exact disjoint_left.1 hdisj ((hoff _ (hringmem z hz)).2 hc) ⟨z, hRB hz, rfl⟩
  have hbound : f 1 ∈ closure P ∩ C.support := by
    refine ⟨?_, hsup ▸ .inr ⟨1, by simp, rfl⟩⟩
    rw [← hdisc]
    exact ContinuousWithinAt.mem_closure_image
      (((hfc.mono hsubB) 1 (by simp)).mono ball_subset_closedBall)
      (by rw [closure_ball _ one_ne_zero]; simp)
  have hring : ∀ z ∈ R, σ (f z) = s := by
    have hlim : Tendsto (fun u : ℝ => f (u : ℂ)) (𝓝[>] 1) (𝓝 (f 1)) := by
      have h1 : ContinuousAt f ((1 : ℝ) : ℂ) :=
        hfc.continuousAt (isOpen_ball.mem_nhds (by simpa using hρ))
      simpa [Function.comp_def] using
        (h1.comp Complex.continuous_ofReal.continuousAt).tendsto.mono_left nhdsWithin_le_nhds
    obtain ⟨u, hu, hu'⟩ := ((hlim.eventually (eventually_nhdsWithin_iff.1
      (h.neighbour _ hbound))).and (Ioo_mem_nhdsGT hρ)).exists
    have hmem : (u : ℂ) ∈ R := by
      simpa [R, abs_of_pos (zero_lt_one.trans hu'.1)] using hu'
    have hnP : f u ∉ P := fun hP => hringmem _ hmem (hDeq ▸ .inl hP)
    intro z hz
    rw [← (hu (hRC ⟨_, hmem, rfl⟩)).resolve_left hnP]
    exact hσ.eq_of_isPreconnected hRpre hRC ⟨z, hz, rfl⟩ ⟨_, hmem, rfl⟩
  let σ' : X → ℤ := fun y => if y ∈ D then s else σ y
  have hD' : ∀ y ∈ D, σ' y = s := fun y hy => if_pos hy
  have hnD : ∀ y, y ∉ D → σ' y = σ y := fun y hy => if_neg hy
  have hσB : ∀ y ∈ f '' B, σ' y = s := by
    rintro _ ⟨z, hz, rfl⟩
    rcases le_or_gt ‖z‖ 1 with hle | hgt
    · exact hD' _ ⟨z, mem_closedBall_zero_iff.2 hle, rfl⟩
    · exact (hnD _ (hringmem z ⟨hgt, mem_ball_zero_iff.1 hz⟩)).trans
        (hring z ⟨hgt, mem_ball_zero_iff.1 hz⟩)
  have hDB : D ⊆ f '' B := image_mono hsubB
  have hBo : IsOpen (f '' B) := himgo B subset_rfl isOpen_ball
  have hσ' : C'.IsColouring σ' := by
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · by_cases hxD : x ∈ D
      · filter_upwards [hBo.mem_nhds (hDB hxD)] with y hy
        rw [hσB y hy, hD' x hxD]
      · filter_upwards [hDc.isOpen_compl.mem_nhds hxD,
          hσ.eventually_eq x fun hc => hx ((hoff x hxD).2 hc)] with y hy hyx
        rw [hnD y hy, hnD x hxD, hyx]
    · have hxD : x ∉ D := fun hxD => disjoint_left.1 hdisj hx (hDB hxD)
      obtain ⟨a, h1, h2, h3⟩ := hσ.exists_step x (hsup ▸ .inl hx)
      have heq : 𝓝[C'.supportᶜ] x = 𝓝[C.supportᶜ] x :=
        nhdsWithin_eq_nhdsWithin (s := Dᶜ) hxD hDc.isOpen_compl (by
          ext y
          simp only [mem_inter_iff, mem_compl_iff]
          exact ⟨fun hy => ⟨fun hc => hy.1 ((hoff y hy.2).2 hc), hy.2⟩,
            fun hy => ⟨fun hc => hy.1 ((hoff y hy.2).1 hc), hy.2⟩⟩)
      have hev : ∀ᶠ y in 𝓝[C.supportᶜ] x, σ' y = σ y :=
        eventually_nhdsWithin_of_eventually_nhds
          (eventually_of_mem (hDc.isOpen_compl.mem_nhds hxD) hnD)
      refine ⟨a, ?_, ?_, ?_⟩ <;> rw [heq]
      · exact (h1.and hev).mono fun y hy => hy.2.symm ▸ hy.1
      · exact (h2.and_eventually hev).mono fun y hy => hy.2.trans hy.1
      · exact (h3.and_eventually hev).mono fun y hy => hy.2.trans hy.1
  have hf0 : f 0 ∈ P := hdisc ▸ ⟨0, mem_ball_self one_pos, rfl⟩
  -- every point off the remaining curves is joined to one off the disc
  have hother : ∀ y, y ∉ C'.support → ∃ z, z ∉ C.support ∧ z ∉ P ∧ σ z = σ' y ∧
      ∀ V ∈ C'.regions, z ∈ V → y ∈ V := fun y hy => by
    by_cases hyD : y ∈ D
    · obtain ⟨u, hu1, hu2⟩ := exists_between hρ
      have hmem : (u : ℂ) ∈ R := by
        simpa [R, abs_of_pos (zero_lt_one.trans hu1)] using And.intro hu1 hu2
      refine ⟨f u, hRC ⟨_, hmem, rfl⟩, fun hP => hringmem _ hmem (hDeq ▸ .inl hP),
        (hring _ hmem).trans (hD' y hyD).symm, fun V hV huV => ?_⟩
      exact subset_region hV ((convex_ball (0 : ℂ) ρ).isPreconnected.image f hfc)
        (fun z hz hc => disjoint_left.1 hdisj hc hz) ⟨_, hRB hmem, rfl⟩ huV (hDB hyD)
    · exact ⟨y, fun hc => hy ((hoff y hyD).2 hc), fun hP => hyD (hDeq ▸ .inl hP),
        (hnD y hyD).symm, fun V _ hV => hV⟩
  have hPχ : HasEulerChar P 1 := by
    rw [← hdisc]
    have : ContractibleSpace (ball (0 : ℂ) 1) :=
      (convex_ball 0 1).contractibleSpace (nonempty_ball.2 one_pos)
    have hemb : IsEmbedding (fun z : ball (0 : ℂ) 1 => f z) := hf.isEmbedding.comp
      (IsEmbedding.inclusion ((ball_subset_closedBall).trans hsubB))
    exact hasEulerChar_of_contractible.of_homeomorph (hemb.toHomeomorph.trans
      (Homeomorph.setCongr (by rw [range_comp' f Subtype.val, Subtype.range_coe])))
  refine ⟨C', σ', hσ', ?_, h.colour _ hf0,
    hD' _ (hDeq ▸ .inl hf0), hfc.mono hsubB, hfi.mono hsubB, hsup,
    hdisj.mono_right hDB, fun y hy => (hnD y fun hyD => hy (.inr hyD)).symm, ?_, ?_,
    fun y hy => ?_⟩
  · let g : Set X → Set X := fun V =>
      if hV : V.Nonempty then connectedComponentIn C'.supportᶜ hV.some else ∅
    have hg : ∀ V ∈ C.regions, V ⊆ C'.supportᶜ := fun V hV y hy hc =>
      (isConnected_region hV).2 hy (hsup ▸ .inl hc)
    have hsub : C'.regions ⊆ g '' (C.regions \ {P}) := by
      rintro V ⟨y, hy, rfl⟩
      obtain ⟨z, hz, hzP, -, hzV⟩ := hother y hy
      set W := connectedComponentIn C.supportᶜ z
      have hW : W ∈ C.regions := ⟨z, hz, rfl⟩
      refine ⟨W, ⟨hW, fun e : W = P => hzP (e ▸ mem_connectedComponentIn hz)⟩, ?_⟩
      have hne : W.Nonempty := ⟨z, mem_connectedComponentIn hz⟩
      simp only [g, dif_pos hne]
      have hreg : connectedComponentIn C'.supportᶜ hne.some ∈ C'.regions :=
        ⟨_, hg W hW hne.some_mem, rfl⟩
      exact connectedComponentIn_eq (hzV _ hreg (isPreconnected_connectedComponentIn
        |>.subset_connectedComponentIn hne.some_mem (hg W hW) (mem_connectedComponentIn hz)))
    calc C'.regions.ncard ≤ (g '' (C.regions \ {P})).ncard :=
          ncard_le_ncard hsub (hfin.sdiff.image g)
      _ ≤ (C.regions \ {P}).ncard := ncard_image_le hfin.sdiff
      _ < C.regions.ncard := ncard_sdiff_singleton_lt_of_mem h.mem hfin
  · exact hPχ
  · intro c χ hχ
    have hlo := isOpen_levelSet hσ c
    have hPo : IsOpen P := isOpen_region h.mem
    have hPcl : ∀ y ∈ C.levelSet σ c, y ∈ D → y ∈ P := fun y hy hyD =>
      (hDeq ▸ hyD : y ∈ P ∪ _).resolve_right fun hr => hy.1 (mem_iUnion.2 ⟨i, hr⟩)
    rcases eq_or_ne c t with rfl | hct
    · rw [if_pos rfl, if_neg h.ne, sub_zero]
      have heq : C'.levelSet σ' c = C.levelSet σ c ∩ Dᶜ := by
        ext y
        simp only [levelSet, mem_inter_iff, mem_compl_iff, mem_preimage, mem_singleton_iff]
        constructor
        · rintro ⟨h1, h2⟩
          have hyD : y ∉ D := fun hyD => h.ne ((hD' y hyD).symm.trans h2).symm
          exact ⟨⟨fun hc => h1 ((hoff y hyD).2 hc), hnD y hyD ▸ h2⟩, hyD⟩
        · rintro ⟨⟨h1, h2⟩, hyD⟩
          exact ⟨fun hc => h1 ((hoff y hyD).1 hc), (hnD y hyD).trans h2⟩
      have hsubl : P ⊆ C.levelSet σ c := fun y hy => ⟨hPC hy, h.colour y hy⟩
      have hemp : C.levelSet σ c ∩ (P ∩ Dᶜ) = ∅ := by
        ext y
        simp only [mem_inter_iff, mem_compl_iff, mem_empty_iff_false, iff_false]
        exact fun hy => hy.2.2 (hDeq ▸ .inl hy.2.1)
      obtain ⟨u, v, hu, hv, huv⟩ := hχ.exists_split hPo hDc.isOpen_compl
        (fun y hy => (em (y ∈ D)).imp (hPcl y hy) id)
        (c := 0) (by
          rw [hemp]
          exact hasEulerChar_of_isEmpty)
      rw [inter_eq_right.2 hsubl] at hu
      rw [← heq] at hv
      obtain rfl := hu.unique hPχ
      rwa [show χ + -1 = v by omega]
    rcases eq_or_ne c s with rfl | hcs
    · rw [if_neg h.ne.symm, if_pos rfl, add_zero]
      have heq : C'.levelSet σ' c = C.levelSet σ c ∪ f '' B := by
        ext y
        simp only [levelSet, mem_union, mem_inter_iff, mem_compl_iff, mem_preimage,
          mem_singleton_iff]
        constructor
        · rintro ⟨h1, h2⟩
          by_cases hyD : y ∈ D
          · exact .inr (hDB hyD)
          · exact .inl ⟨fun hc => h1 ((hoff y hyD).2 hc), hnD y hyD ▸ h2⟩
        · rintro (⟨h1, h2⟩ | hyB)
          · have hyD : y ∉ D := fun hyD => h.ne.symm (h2.symm.trans
              (h.colour y (hPcl y ⟨h1, h2⟩ hyD)))
            exact ⟨fun hc => h1 ((hoff y hyD).1 hc), (hnD y hyD).trans h2⟩
          · exact ⟨fun hc => disjoint_left.1 hdisj hc hyB, hσB y hyB⟩
      have hI : C.levelSet σ c ∩ f '' B = range ((B.domRestrict f) ∘ fun p =>
          (⟨d p, hRB (hdr.subset (mem_range_self p))⟩ : B)) := by
        ext y
        constructor
        · rintro ⟨hy, z, hz, rfl⟩
          rcases le_or_gt ‖z‖ 1 with hle | hgt
          · exact absurd ((h.colour _
              (hPcl _ hy ⟨z, mem_closedBall_zero_iff.2 hle, rfl⟩)).symm.trans hy.2) h.ne
          · obtain ⟨p, hp⟩ := hdr.symm.subset (show z ∈ R from ⟨hgt, mem_ball_zero_iff.1 hz⟩)
            exact ⟨p, congrArg f hp⟩
        · rintro ⟨p, rfl⟩
          have hp : d p ∈ R := hdr.subset (mem_range_self p)
          exact ⟨⟨hRC ⟨_, hp, rfl⟩, hring _ hp⟩, _, hRB hp, rfl⟩
      have hI0 : HasEulerChar ↥(C.levelSet σ c ∩ f '' B) 0 := by
        rw [hI]
        exact hasEulerChar_range_annulus (hf.isEmbedding.comp
          (hd.codRestrict B fun p => hRB (hdr.subset (mem_range_self p))))
      have hB1 : HasEulerChar ↥(f '' B) 1 := by
        have : ContractibleSpace B := (convex_ball 0 ρ).contractibleSpace
          (nonempty_ball.2 (zero_lt_one.trans hρ))
        exact hasEulerChar_of_contractible.of_homeomorph (hf.isEmbedding.toHomeomorph.trans
          (Homeomorph.setCongr (Set.range_domRestrict f B)))
      rw [heq, show χ - -1 = χ + 1 - 0 by ring]
      exact hχ.union_of_inter hlo hBo hB1 hI0
    · rw [if_neg hct, if_neg hcs, add_zero, sub_zero]
      refine hχ.of_homeomorph (Homeomorph.setCongr ?_)
      ext y
      simp only [levelSet, mem_inter_iff, mem_compl_iff, mem_preimage, mem_singleton_iff]
      by_cases hyD : y ∈ D
      · refine iff_of_false (fun hl => ?_) fun hl => ?_
        · exact hct (hl.2.symm.trans (h.colour y (hPcl y ⟨hl.1, hl.2⟩ hyD)))
        · exact hcs ((hD' y hyD).symm.trans hl.2).symm
      · rw [hoff y hyD, hnD y hyD]
  · obtain ⟨z, h1, h2, h3, -⟩ := hother y hy
    exact ⟨z, h1, h2, h3⟩

end Canon.CurveSystem

end
