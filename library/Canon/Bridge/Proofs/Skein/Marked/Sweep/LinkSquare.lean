/-
Null squares of links with an arc parallel to the boundary.
-/
import Canon.Bridge.Proofs.Skein.Marked.Axis
import Canon.Bridge.Proofs.Skein.Marked.EndShift
import Canon.Bridge.Proofs.Skein.Marked.GoodPush
import Canon.Bridge.Proofs.Skein.Marked.Lift
import Canon.Bridge.Proofs.Skein.Marked.PushFamilies
import Canon.Bridge.Proofs.Skein.Marked.Sweep.SquareSides
import Canon.Skein.MarkedSkein

/-!
# Squares between arcs and the wall

A link with an arc parallel to the boundary has a good parametrisation whose tangle carries a null
square: the part of the band between its core and the parallel edge, the trace of the edge under
the push and the given disc make up the square.

## Main results

* `Skein.MarkedBridge.exists_nullSquare_of_hasBoundaryParallelArc`.
-/

noncomputable section

open Set Filter Function Manifold Canon Canon.Skein
open scoped Manifold ContDiff Topology

namespace Skein.MarkedBridge

/-- Continuous maps which differ on a compact set of parameters at time zero differ on it at all
small times. -/
theorem eventually_forall_ne {Y M : Type*} [TopologicalSpace Y] [T2Space Y] [TopologicalSpace M]
    [T2Space M] {K : Set Y} (hK : IsCompact K) {f g : ℝ × Y → M}
    (hf : ContinuousOn f (univ ×ˢ K)) (hg : ContinuousOn g (univ ×ˢ K))
    (h : ∀ y ∈ K, f (0, y) ≠ g (0, y)) : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ y ∈ K, f (ε, y) ≠ g (ε, y) := by
  have hD : IsCompact (Icc (-1 : ℝ) 1 ×ˢ K) := isCompact_Icc.prod hK
  have hsub : Icc (-1 : ℝ) 1 ×ˢ K ⊆ (univ : Set ℝ) ×ˢ K := prod_mono_left (subset_univ _)
  set E : Set (ℝ × Y) := Icc (-1 : ℝ) 1 ×ˢ K ∩ (fun x => (f x, g x)) ⁻¹' diagonal M with hE
  have hEc : IsClosed E :=
    ((hf.mono hsub).prodMk (hg.mono hsub)).preimage_isClosed_of_isClosed hD.isClosed
      isClosed_diagonal
  have h0 : (0 : ℝ) ∉ Prod.fst '' E := by
    rintro ⟨⟨ε, y⟩, ⟨hy, he⟩, rfl : ε = 0⟩
    exact h y hy.2 he
  filter_upwards [(((hD.of_isClosed_subset hEc inter_subset_left).image
    continuous_fst).isClosed.isOpen_compl.mem_nhds h0),
    Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num) zero_lt_one] with ε hε hε1 y hy he
  exact hε ⟨(ε, y), ⟨⟨hε1, hy⟩, he⟩, rfl⟩

variable {S : Canon.MarkedSurface} {B : Set S.carrier}

/-- A link with an arc parallel to the boundary has, up to isotopy, a parametrisation in which
every point over a marked point is inside its end, with a disc on an edge of one band whose other
sides lie in the wall. -/
theorem exists_innerLevels_of_hasBoundaryParallelArc (o : ManifoldOrientation (𝓡∂ 2) S.carrier)
    (hB : B.Finite) {L : MarkedLink (𝓡∂ 2) B} (h : L.HasBoundaryParallelArc) :
    ∃ (n m : ℕ) (c : Fin n → ℝ × ℝ → S.carrier × ℝ) (a : Fin m → ℝ × ℝ → S.carrier × ℝ)
      (L' : MarkedLink (𝓡∂ 2) B),
      IsMarkedLinkParam (𝓡∂ 2) B c a ∧ L'.1 = bandSystemSet c a ∧
      MarkedLinkClass.mk L = MarkedLinkClass.mk L' ∧
      (∀ j b, endLevel B (a j) (endTime b) ∈ Ioo (-1 : ℝ) 1) ∧
      ∃ (j : Fin m) (e : ℝ) (d : ℝ × ℝ → S.carrier × ℝ), |e| = 1 ∧
        ContinuousOn d (Icc 0 1 ×ˢ Icc 0 1) ∧ InjOn d (Icc 0 1 ×ˢ Icc 0 1) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, d (t, 0) = a j (t, e)) ∧
        (∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 1 →
          (d p).1 ∈ S.boundary) ∧
        ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, d p ∈ bandSystemSet c a → p.2 = 0 := by
  obtain ⟨n, m, c, a, hp, hL, j, e, d, he, hdc, hdi, hd0, hdb, hdL⟩ := h
  obtain ⟨a', hp', hlev, -, hcl, -, -, -, R, hR, hRi, hRb, hRc, hRa⟩ :=
    exists_cornerShift_map (ι := Unit) (c := fun _ => c) (a := fun _ => a) o hB (fun _ => hp)
      isCompact_empty (fun x hx => hx.elim) fun _ _ => rfl
  have hset : bandSystemSet c (a' ()) = R '' bandSystemSet c a := by
    rw [show a' () = fun j => R ∘ a j from funext fun j => hRa () j]
    exact bandSystemSet_comp_of_fix fun y hy => hRc () y hy
  refine ⟨n, m, c, a' (), ⟨_, n, m, c, a' (), hp' (), rfl⟩, hp' (), rfl, hcl () L _ hL rfl,
    hlev (), j, e, R ∘ d, he, hR.comp_continuousOn hdc,
    fun p hp q hq h => hdi hp hq (hRi h), fun t ht => ?_, fun p hp hs => ?_, fun p hp hq => ?_⟩
  · rw [hRa, comp_apply, comp_apply, hd0 t ht]
  · exact TangleStack.mem_boundary_prod_real_iff.1 (hRb _ (hdb p hp hs))
  · rw [hset] at hq
    obtain ⟨y, hy, hye⟩ := hq
    obtain rfl := hRi hye
    obtain ⟨⟨t, r⟩, ⟨ht, hre⟩, het⟩ := hdL.subset ⟨⟨p, hp, rfl⟩, hL ▸ hy⟩
    obtain rfl : r = e := hre
    rw [← hdi (show (t, (0 : ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 from
      ⟨ht, le_rfl, zero_le_one⟩) hp ((hd0 t ht).trans het)]

/-- The height at which the trace of the edge under the push is joined to the disc. -/
def joinLevel (t : ℝ) : ℝ := t * (1 - t)

/-- The join level is below one. -/
theorem joinLevel_lt_one (t : ℝ) : joinLevel t < 1 := by
  unfold joinLevel; nlinarith [sq_nonneg (t - 1 / 2)]

/-- The trace of the edge `g` under the push, followed by the disc `d`. -/
def edgeFill (Ψ : EuclideanHalfSpace 1 × S.carrier → S.carrier) (g : ℝ → S.carrier × ℝ)
    (d : ℝ × ℝ → S.carrier × ℝ) (x : ℝ × ℝ × ℝ) : S.carrier × ℝ :=
  if x.2.2 ≤ joinLevel x.2.1 then
    (Ψ (halfLineMk (x.1 ^ 2 * (joinLevel x.2.1 - x.2.2)), (g x.2.1).1), (g x.2.1).2)
  else d (x.2.1, max 0 ((x.2.2 - joinLevel x.2.1) / (1 - joinLevel x.2.1)))

variable {Ψ : EuclideanHalfSpace 1 × S.carrier → S.carrier} {g : ℝ → S.carrier × ℝ}
  {d : ℝ × ℝ → S.carrier × ℝ}

/-- The filling is continuous. -/
theorem continuousOn_edgeFill (hΨ : Continuous Ψ) (h0 : ∀ x, Ψ (halfLineMk 0, x) = x)
    (hg : ContinuousOn g (Icc 0 1)) (hd : ContinuousOn d (Icc 0 1 ×ˢ Icc 0 1))
    (hd0 : ∀ t ∈ Icc (0 : ℝ) 1, d (t, 0) = g t) :
    ContinuousOn (edgeFill Ψ g d) (univ ×ˢ Icc 0 1 ×ˢ Icc 0 1) := by
  have hj : Continuous joinLevel := by unfold joinLevel; fun_prop
  have hgx : ContinuousOn (fun x : ℝ × ℝ × ℝ => g x.2.1) (univ ×ˢ Icc 0 1 ×ˢ Icc 0 1) :=
    hg.comp (continuous_fst.comp continuous_snd).continuousOn fun x hx => hx.2.1
  refine ContinuousOn.if (fun x ⟨hx, hfr⟩ => ?_) ?_ ?_
  · have e : x.2.2 = joinLevel x.2.1 := frontier_le_subset_eq
      (continuous_snd.comp continuous_snd) (hj.comp (continuous_fst.comp continuous_snd)) hfr
    rw [e, sub_self, mul_zero, zero_div, max_self, h0, hd0 _ hx.2.1]
  · refine ContinuousOn.mono ?_ inter_subset_left
    exact (hΨ.comp_continuousOn ((continuous_halfLineMk.comp
      (by fun_prop : Continuous fun x : ℝ × ℝ × ℝ =>
        x.1 ^ 2 * (joinLevel x.2.1 - x.2.2))).continuousOn.prodMk
      (continuous_fst.comp_continuousOn hgx))).prodMk (continuous_snd.comp_continuousOn hgx)
  · refine ContinuousOn.mono ?_ inter_subset_left
    refine hd.comp ((continuous_fst.comp continuous_snd).prodMk (continuous_const.max
      (Continuous.div ((continuous_snd.comp continuous_snd).sub
        (hj.comp (continuous_fst.comp continuous_snd)))
        (continuous_const.sub (hj.comp (continuous_fst.comp continuous_snd)))
        fun x => (sub_pos.2 (joinLevel_lt_one _)).ne'))).continuousOn fun x hx => ?_
    refine ⟨hx.2.1, le_max_left _ _, max_le zero_le_one ?_⟩
    show (x.2.2 - joinLevel x.2.1) / (1 - joinLevel x.2.1) ≤ 1
    rw [div_le_one (sub_pos.2 (joinLevel_lt_one _))]
    linarith [hx.2.2.2]

/-- On the sides the filling is the disc. -/
theorem edgeFill_side (h0 : ∀ x, Ψ (halfLineMk 0, x) = x)
    (hd0 : ∀ t ∈ Icc (0 : ℝ) 1, d (t, 0) = g t) (ε : ℝ) {t u : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hu : u ∈ Icc (0 : ℝ) 1) (h : t = 0 ∨ t = 1 ∨ u = 1) : edgeFill Ψ g d (ε, t, u) = d (t, u) := by
  have hz : t = 0 ∨ t = 1 → joinLevel t = 0 := by
    rintro (rfl | rfl) <;> simp [joinLevel]
  unfold edgeFill
  rcases or_assoc.2 h with he | rfl
  · simp only [hz he, sub_zero, div_one]
    split_ifs with hle
    · obtain rfl : u = 0 := le_antisymm hle hu.1
      simp [h0, hd0 t ht]
    · rw [max_eq_right hu.1]
  · rw [if_neg (not_le.2 (joinLevel_lt_one t)), div_self (sub_pos.2 (joinLevel_lt_one t)).ne',
      max_eq_right zero_le_one]

/-- At time zero the filling lies in the disc. -/
theorem edgeFill_zero_mem (h0 : ∀ x, Ψ (halfLineMk 0, x) = x)
    (hd0 : ∀ t ∈ Icc (0 : ℝ) 1, d (t, 0) = g t) {t u : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hu : u ∈ Icc (0 : ℝ) 1) :
    ∃ v ∈ Icc (0 : ℝ) 1, edgeFill Ψ g d (0, t, u) = d (t, v) := by
  unfold edgeFill
  split_ifs with h
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [h0, hd0 t ht]⟩
  · refine ⟨_, ⟨le_max_left _ _, max_le zero_le_one ?_⟩, rfl⟩
    show (u - joinLevel t) / (1 - joinLevel t) ≤ 1
    rw [div_le_one (sub_pos.2 (joinLevel_lt_one t))]
    linarith [hu.2]

/-- The change of parameters which makes the sides of the square the halves of the ends. -/
def halfSides (p : ℝ × ℝ) : ℝ × ℝ :=
  ((1 - p.2) * p.1 + p.2 * (sidePath (1 / 2 + 2 * (1 - p.1))).1,
    p.2 * (sidePath (1 / 2 + 2 * (1 - p.1))).2)

/-- The changed square lies in the square, above the bottom where the given one does. -/
theorem halfSides_mem {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :
    halfSides p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∧ (0 < p.2 → 0 < (halfSides p).2) := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp
  have hm : 1 / 2 + 2 * (1 - p.1) ∈ Icc (0 : ℝ) 3 := ⟨by linarith, by linarith⟩
  obtain ⟨⟨a1, a2⟩, b1, b2⟩ := sidePath_mem hm
  have hpos : (1 : ℝ) / 2 ≤ (sidePath (1 / 2 + 2 * (1 - p.1))).2 :=
    le_min (by norm_num) (le_min (by linarith) (by linarith))
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, fun h => ?_⟩ <;> simp only [halfSides]
  · nlinarith [mul_nonneg (sub_nonneg.2 h4) h1, mul_nonneg h3 a1]
  · nlinarith [mul_nonneg (sub_nonneg.2 h4) (sub_nonneg.2 h2), mul_nonneg h3 (sub_nonneg.2 a2)]
  · exact mul_nonneg h3 b1
  · exact mul_le_one₀ h4 b1 b2
  · exact mul_pos h (by linarith)

/-- The path along the sides of the changed square. -/
theorem halfSides_sidePath {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 3) :
    halfSides (sidePath s) = sidePath (s / 2 + 3 / 2 * max 0 (min (s - 1) 1)) := by
  rcases le_total s 1 with h | h
  · rw [sidePath_of_le_one ⟨hs.1, h⟩,
      max_eq_left ((min_le_left _ _).trans (by linarith : s - 1 ≤ 0)), mul_zero, add_zero,
      sidePath_of_le_one (s := s / 2) ⟨by linarith [hs.1], by linarith⟩, halfSides]
    have e := sidePath_of_le_one (s := 1 / 2) ⟨by norm_num, by norm_num⟩
    simp only [sub_self, mul_zero, add_zero, e]
    ext <;> ring
  rcases le_total s 2 with h' | h'
  · rw [sidePath_of_le_two ⟨h, h'⟩, min_eq_left (by linarith : s - 1 ≤ 1),
      max_eq_right (by linarith : 0 ≤ s - 1), halfSides]
    simp only [sub_self, zero_mul, one_mul, zero_add, Prod.mk.eta]
    congr 1
    ring
  · rw [sidePath_of_le_three ⟨h', hs.2⟩, min_eq_right (by linarith : 1 ≤ s - 1),
      max_eq_right zero_le_one, mul_one, halfSides,
      sidePath_of_le_three (s := s / 2 + 3 / 2) ⟨by linarith, by linarith [hs.2]⟩]
    have e := sidePath_of_le_three (s := 5 / 2) ⟨by norm_num, by norm_num⟩
    simp only [sub_zero, mul_one, mul_zero, zero_add,
      show (1 : ℝ) / 2 + 2 = 5 / 2 by norm_num, e]
    ext <;> ring

variable {n m : ℕ} {c : Fin n → ℝ × ℝ → S.carrier × ℝ} {a : Fin m → ℝ × ℝ → S.carrier × ℝ}
  {j : Fin m} {e : ℝ}

/-- For small pushes the filling misses the pushed bands except the edge of its own band, the
pushed core of that band and the cores of the annuli. -/
theorem eventually_edgeFill_off (hp : IsMarkedLinkParam (𝓡∂ 2) B c a) (hΨ : Continuous Ψ)
    (h0 : ∀ x, Ψ (halfLineMk 0, x) = x) (heI : e ∈ Icc (-1 : ℝ) 1)
    (hd : ContinuousOn d (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (hd0 : ∀ t ∈ Icc (0 : ℝ) 1, d (t, 0) = a j (t, e))
    (hdL : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, d p ∈ bandSystemSet c a → p.2 = 0) {σ : ℝ → ℝ}
    (hσc : Continuous σ)
    (hσ : ∀ t ∈ Icc (0 : ℝ) 1, σ t ∈ Icc (-1 : ℝ) 1 ∧ σ t ≠ e) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), (∀ k, k ≠ j → ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∀ r ∈ bandRect,
        edgeFill Ψ (fun t => a j (t, e)) d (ε, q) ≠ pushBand Ψ ε (a k) r) ∧
      (∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        edgeFill Ψ (fun t => a j (t, e)) d (ε, q) ≠ pushBand Ψ ε (a j) (t, σ t)) ∧
      ∀ l, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        edgeFill Ψ (fun t => a j (t, e)) d (ε, q) ≠ c l (t, 0) := by
  obtain ⟨hC, hsm, -, hemb, -, hdis⟩ := hp.1
  have hedge : ContinuousOn (fun t => a j (t, e)) (Icc 0 1) :=
    (hsm j).continuousOn.comp (by fun_prop) fun t ht => ⟨ht, heI⟩
  have hGc := continuousOn_edgeFill hΨ h0 hedge hd hd0
  have hG0 : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      edgeFill Ψ (fun t => a j (t, e)) d (0, q) ∈ bandSystemSet c a →
      ∃ t ∈ Icc (0 : ℝ) 1, edgeFill Ψ (fun t => a j (t, e)) d (0, q) = a j (t, e) := by
    rintro ⟨t, u⟩ ⟨ht, hu⟩ hmem
    obtain ⟨v, hv, hve⟩ := edgeFill_zero_mem h0 (g := fun t => a j (t, e)) hd0 ht hu
    refine ⟨t, ht, ?_⟩
    rw [hve] at hmem ⊢
    rw [show v = 0 from hdL (t, v) ⟨ht, hv⟩ hmem, hd0 t ht]
  have hΨc : ∀ k, ContinuousOn (fun x : ℝ × ℝ × ℝ => pushBand Ψ x.1 (a k) x.2)
      (univ ×ˢ bandRect) := fun k => by
    have hak : ContinuousOn (fun x : ℝ × ℝ × ℝ => a k x.2) (univ ×ˢ bandRect) :=
      (hsm k).continuousOn.comp continuous_snd.continuousOn fun x hx => hx.2
    exact (hΨ.comp_continuousOn ((continuous_halfLineMk.comp
      (by unfold pushTime; fun_prop : Continuous fun x : ℝ × ℝ × ℝ =>
        pushTime x.1 x.2.1)).continuousOn.prodMk
      (continuous_fst.comp_continuousOn hak))).prodMk (continuous_snd.comp_continuousOn hak)
  have hsq : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have hrect : IsCompact bandRect := isCompact_Icc.prod isCompact_Icc
  have hmem : ∀ k, ∀ r ∈ bandRect, a k r ∈ bandSystemSet c a := fun k r hr =>
    Or.inr (mem_iUnion.2 ⟨k, r, hr, rfl⟩)
  refine (eventually_all.2 fun k => eventually_imp_distrib_left.2 fun hk => ?_).and
    (Filter.Eventually.and ?_ (eventually_all.2 fun l => ?_))
  · have E := eventually_forall_ne (Y := (ℝ × ℝ) × ℝ × ℝ)
      (f := fun x => edgeFill Ψ (fun t => a j (t, e)) d (x.1, x.2.1))
      (g := fun x => pushBand Ψ x.1 (a k) x.2.2) (hsq.prod hrect)
      (hGc.comp (f := fun x : ℝ × (ℝ × ℝ) × ℝ × ℝ => (x.1, x.2.1)) (by fun_prop)
        fun x hx => ⟨trivial, hx.2.1⟩)
      ((hΨc k).comp (f := fun x : ℝ × (ℝ × ℝ) × ℝ × ℝ => (x.1, x.2.2)) (by fun_prop)
        fun x hx => ⟨trivial, hx.2.2⟩)
      fun y hy heq => by
        simp only [pushBand_zero h0] at heq
        obtain ⟨t, ht, hte⟩ := hG0 y.1 hy.1 (heq ▸ hmem k y.2 hy.2)
        exact hk (hemb k j y.2 hy.2 (t, e) ⟨ht, heI⟩ (heq.symm.trans hte)).1
    exact E.mono fun ε hε q hq r hr => hε (q, r) ⟨hq, hr⟩
  · have E := eventually_forall_ne (Y := (ℝ × ℝ) × ℝ)
      (f := fun x => edgeFill Ψ (fun t => a j (t, e)) d (x.1, x.2.1))
      (g := fun x => pushBand Ψ x.1 (a j) (x.2.2, σ x.2.2)) (hsq.prod isCompact_Icc)
      (hGc.comp (f := fun x : ℝ × (ℝ × ℝ) × ℝ => (x.1, x.2.1)) (by fun_prop)
        fun x hx => ⟨trivial, hx.2.1⟩)
      ((hΨc j).comp (f := fun x : ℝ × (ℝ × ℝ) × ℝ => (x.1, x.2.2, σ x.2.2)) (by fun_prop)
        fun x hx => ⟨trivial, hx.2.2, (hσ _ hx.2.2).1⟩)
      fun y hy heq => by
        simp only [pushBand_zero h0] at heq
        have hr : (y.2, σ y.2) ∈ bandRect := ⟨hy.2, (hσ _ hy.2).1⟩
        obtain ⟨t, ht, hte⟩ := hG0 y.1 hy.1 (heq ▸ hmem j _ hr)
        exact (hσ _ hy.2).2 (congrArg Prod.snd
          (hemb j j _ hr (t, e) ⟨ht, heI⟩ (heq.symm.trans hte)).2)
    exact E.mono fun ε hε q hq t ht => hε (q, t) ⟨hq, ht⟩
  · have E := eventually_forall_ne (Y := (ℝ × ℝ) × ℝ)
      (f := fun x => edgeFill Ψ (fun t => a j (t, e)) d (x.1, x.2.1))
      (g := fun x => c l (x.2.2, 0)) (hsq.prod (isCompact_Icc (a := (0 : ℝ)) (b := 1)))
      (hGc.comp (f := fun x : ℝ × (ℝ × ℝ) × ℝ => (x.1, x.2.1)) (by fun_prop)
        fun x hx => ⟨trivial, hx.2.1⟩)
      ((hC.1 l).continuous.comp (f := fun x : ℝ × (ℝ × ℝ) × ℝ => (x.2.2, 0))
        (by fun_prop)).continuousOn
      fun y hy heq => by
        have hy' : c l (y.2, 0) ∈ bandSet c := ⟨l, y.2, 0, by simp, rfl⟩
        obtain ⟨t, ht, hte⟩ := hG0 y.1 hy.1 (heq ▸ Or.inl hy')
        exact disjoint_left.1 hdis hy'
          (mem_iUnion.2 ⟨j, (t, e), ⟨ht, heI⟩, (heq.symm.trans hte).symm⟩)
    exact E.mono fun ε hε q hq t ht => hε (q, t) ⟨hq, ht⟩

/-- The levels of the square in the band: from the core to the edge. -/
def fillLevel (σ : ℝ → ℝ) (e : ℝ) (p : ℝ × ℝ) : ℝ := σ p.1 + min (2 * p.2) 1 * (e - σ p.1)

/-- The levels stay among those of the band. -/
theorem fillLevel_mem {σ : ℝ → ℝ} {p : ℝ × ℝ} (hp : p ∈ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (heI : e ∈ Icc (-1 : ℝ) 1) (hσ : σ p.1 ∈ Icc (-1 : ℝ) 1) :
    fillLevel σ e p ∈ Icc (-1 : ℝ) 1 := by
  have h1 : 0 ≤ min (2 * p.2) 1 := le_min (by linarith [hp.2.1]) zero_le_one
  have := convex_Icc (-1 : ℝ) 1 hσ heI (sub_nonneg.2 (min_le_right (2 * p.2) 1)) h1
    (sub_add_cancel 1 _)
  rw [smul_eq_mul, smul_eq_mul] at this
  convert this using 1
  rw [fillLevel]
  ring

/-- The band from its core to the edge, followed by the filling. -/
def bandFill (Ψ : EuclideanHalfSpace 1 × S.carrier → S.carrier) (ε : ℝ)
    (g : ℝ × ℝ → S.carrier × ℝ) (σ : ℝ → ℝ) (e : ℝ) (d : ℝ × ℝ → S.carrier × ℝ) (p : ℝ × ℝ) :
    S.carrier × ℝ :=
  if p.2 ≤ 1 / 2 then pushBand Ψ ε g (p.1, fillLevel σ e p)
  else edgeFill Ψ (fun t => g (t, e)) d (ε, p.1, max 0 (2 * p.2 - 1))

variable {ε : ℝ} {g : ℝ × ℝ → S.carrier × ℝ} {σ : ℝ → ℝ}

/-- The band with the filling is continuous. -/
theorem continuousOn_bandFill (hΨ : Continuous Ψ) (h0 : ∀ x, Ψ (halfLineMk 0, x) = x)
    (hg : ContinuousOn g bandRect) (heI : e ∈ Icc (-1 : ℝ) 1)
    (hd : ContinuousOn d (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (hd0 : ∀ t ∈ Icc (0 : ℝ) 1, d (t, 0) = g (t, e)) (hσc : Continuous σ)
    (hσ : ∀ t ∈ Icc (0 : ℝ) 1, σ t ∈ Icc (-1 : ℝ) 1) :
    ContinuousOn (bandFill Ψ ε g σ e d) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
  have hl : Continuous fun p : ℝ × ℝ => (p.1, fillLevel σ e p) := by unfold fillLevel; fun_prop
  refine ContinuousOn.if (fun p ⟨hp, hfr⟩ => ?_) ?_ ?_
  · have hm : p.2 = 1 / 2 := frontier_le_subset_eq continuous_snd continuous_const hfr
    have hj : 0 ≤ joinLevel p.1 := mul_nonneg hp.1.1 (sub_nonneg.2 hp.1.2)
    simp only [fillLevel, hm, edgeFill, show (2 : ℝ) * (1 / 2) = 1 by norm_num, min_self, one_mul,
      add_sub_cancel, sub_self, max_self, if_pos hj, sub_zero]
    rfl
  · refine ContinuousOn.mono ?_ inter_subset_left
    exact ((hΨ.comp_continuousOn ((continuous_halfLineMk.comp (by unfold pushTime; fun_prop :
      Continuous fun p : ℝ × ℝ => pushTime ε p.1)).continuousOn.prodMk
      (continuous_fst.comp_continuousOn (hg.comp hl.continuousOn fun p hp =>
        ⟨hp.1, fillLevel_mem hp heI (hσ _ hp.1)⟩)))).prodMk
      (continuous_snd.comp_continuousOn (hg.comp hl.continuousOn fun p hp =>
        ⟨hp.1, fillLevel_mem hp heI (hσ _ hp.1)⟩)))
  · refine ContinuousOn.mono ?_ inter_subset_left
    exact (continuousOn_edgeFill hΨ h0 (hg.comp (f := fun t : ℝ => (t, e)) (by fun_prop)
      fun t ht => ⟨ht, heI⟩) hd hd0).comp
      (f := fun p : ℝ × ℝ => (ε, p.1, max 0 (2 * p.2 - 1))) (by fun_prop)
      fun p hp => ⟨trivial, hp.1, le_max_left _ _, max_le zero_le_one (by linarith [hp.2.2])⟩

/-- The band with the filling lies in the pushed band below one half, in the filling above. -/
theorem bandFill_cases (heI : e ∈ Icc (-1 : ℝ) 1) (hσ : ∀ t ∈ Icc (0 : ℝ) 1, σ t ∈ Icc (-1 : ℝ) 1)
    {p : ℝ × ℝ} (hp : p ∈ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) :
    (p.2 ≤ 1 / 2 ∧ (p.1, fillLevel σ e p) ∈ bandRect ∧
        bandFill Ψ ε g σ e d p = pushBand Ψ ε g (p.1, fillLevel σ e p)) ∨
      (1 / 2 < p.2 ∧ ∃ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
        bandFill Ψ ε g σ e d p = edgeFill Ψ (fun t => g (t, e)) d (ε, q)) := by
  by_cases hle : p.2 ≤ 1 / 2
  · exact Or.inl ⟨hle, ⟨hp.1, fillLevel_mem hp heI (hσ _ hp.1)⟩, if_pos hle⟩
  · exact Or.inr ⟨not_le.1 hle, (p.1, max 0 (2 * p.2 - 1)),
      ⟨hp.1, le_max_left _ _, max_le zero_le_one (by linarith [hp.2.2])⟩, if_neg hle⟩

/-- The sides of the band with the filling lie in the wall and meet nowhere. -/
theorem bandFill_sides (hp : IsMarkedLinkParam (𝓡∂ 2) B c a)
    (h0 : ∀ x, Ψ (halfLineMk 0, x) = x) (heI : e ∈ Icc (-1 : ℝ) 1)
    (hdi : InjOn d (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (hd0 : ∀ t ∈ Icc (0 : ℝ) 1, d (t, 0) = a j (t, e))
    (hdb : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 1 → (d p).1 ∈ S.boundary)
    (hdL : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, d p ∈ bandSystemSet c a → p.2 = 0)
    (hσ : ∀ t ∈ Icc (0 : ℝ) 1, σ t ∈ Icc (-1 : ℝ) 1 ∧ σ t ≠ e) :
    (∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 1 →
      (bandFill Ψ ε (a j) σ e d p).1 ∈ S.boundary) ∧
    ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 1 →
      ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, q.1 = 0 ∨ q.1 = 1 ∨ q.2 = 1 →
      bandFill Ψ ε (a j) σ e d p = bandFill Ψ ε (a j) σ e d q → p = q := by
  obtain ⟨-, -, -, hemb, hbd, -⟩ := hp.1
  have hlev : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, (p.1, fillLevel σ e p) ∈ bandRect := fun p hp =>
    ⟨hp.1, fillLevel_mem hp heI (hσ _ hp.1).1⟩
  have hside : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 1 →
      (p.2 ≤ 1 / 2 ∧ (p.1 = 0 ∨ p.1 = 1) ∧
        bandFill Ψ ε (a j) σ e d p = a j (p.1, fillLevel σ e p)) ∨
      (1 / 2 < p.2 ∧ bandFill Ψ ε (a j) σ e d p = d (p.1, 2 * p.2 - 1)) := fun p hp hs => by
    by_cases hle : p.2 ≤ 1 / 2
    · have he' : p.1 = 0 ∨ p.1 = 1 :=
        hs.imp id fun h => h.resolve_right fun h1 => by linarith
      exact Or.inl ⟨hle, he', (if_pos hle).trans (timedPush_of_eq_zero h0 (a j)
        (pushTime_end _ he'))⟩
    · refine Or.inr ⟨not_le.1 hle, (if_neg hle).trans ?_⟩
      rw [max_eq_right (show 0 ≤ 2 * p.2 - 1 by linarith)]
      exact edgeFill_side h0 (g := fun t => a j (t, e)) hd0 ε hp.1
        ⟨by linarith, by linarith [hp.2.2]⟩ (hs.imp id fun h => h.imp id fun h1 => by linarith)
  refine ⟨fun p hp hs => ?_, fun p hp hps q hq hqs heq => ?_⟩
  · rcases hside p hp hs with ⟨-, he', e1⟩ | ⟨hlt, e1⟩ <;> rw [e1]
    · exact TangleStack.mem_boundary_prod_real_iff.1 ((hbd j _ (hlev p hp)).2 he')
    · exact hdb _ ⟨hp.1, by linarith, by linarith [hp.2.2]⟩
        (hs.imp id fun h => h.imp id fun h1 => by linarith)
  have hdL' : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, 1 / 2 < p.2 → d (p.1,
      2 * p.2 - 1) ∉ bandSystemSet c a :=
    fun p hp hlt hmem => by
      have := hdL (p.1, 2 * p.2 - 1) ⟨hp.1, by linarith, by linarith [hp.2.2]⟩ hmem
      simp only at this
      linarith
  have hmem : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, a j (p.1,
      fillLevel σ e p) ∈ bandSystemSet c a := fun p hp =>
    Or.inr (mem_iUnion.2 ⟨j, _, hlev p hp, rfl⟩)
  rcases hside p hp hps with ⟨hl, -, e1⟩ | ⟨hl, e1⟩ <;>
    rcases hside q hq hqs with ⟨hl', -, e2⟩ | ⟨hl', e2⟩ <;> rw [e1, e2] at heq
  · obtain ⟨-, he'⟩ := hemb j j _ (hlev p hp) _ (hlev q hq) heq
    simp only [Prod.mk.injEq, fillLevel] at he'
    obtain ⟨h1, h2⟩ := he'
    rw [h1, add_right_inj] at h2
    have h4 := mul_right_cancel₀ (sub_ne_zero.2 (hσ _ hq.1).2.symm) h2
    rw [min_eq_left (by linarith), min_eq_left (by linarith)] at h4
    exact Prod.ext h1 (by linarith)
  · exact absurd (heq ▸ hmem p hp) (hdL' q hq hl')
  · exact absurd (heq.symm ▸ hmem q hq) (hdL' p hp hl)
  · have := hdi (show (p.1, 2 * p.2 - 1) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 from
      ⟨hp.1, by linarith, by linarith [hp.2.2]⟩)
      (show (q.1, 2 * q.2 - 1) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 from
      ⟨hq.1, by linarith, by linarith [hq.2.2]⟩) heq
    simp only [Prod.mk.injEq] at this
    exact Prod.ext this.1 (by linarith [this.2])

/-- The halved sides on the two sides at the ends. -/
theorem halfSides_endTime (b : Bool) (u : ℝ) : halfSides (endTime b, u) = (endTime b, u / 2) := by
  cases b
  · have e1 := sidePath_of_le_three (s := 5 / 2) ⟨by norm_num, by norm_num⟩
    simp only [halfSides, endTime, cond_false, sub_zero, mul_one, mul_zero, zero_add,
      show (1 : ℝ) / 2 + 2 = 5 / 2 by norm_num, e1]
    ext <;> ring
  · have e1 := sidePath_of_le_one (s := 1 / 2) ⟨by norm_num, by norm_num⟩
    simp only [halfSides, endTime, cond_true, sub_self, mul_zero, add_zero, e1]
    ext <;> ring

/-- The band with the filling, in halved sides and squashed heights, makes a null square for a
tangle whose arcs are the pushed cores and whose loops are the cores of the annuli. -/
theorem exists_isNullSquare_bandFill (hp : IsMarkedLinkParam (𝓡∂ 2) B c a)
    (hp' : IsMarkedLinkParam (𝓡∂ 2) B c fun k => pushBand Ψ ε (a k)) (hΨ : Continuous Ψ)
    (h0 : ∀ x, Ψ (halfLineMk 0, x) = x) (heI : e ∈ Icc (-1 : ℝ) 1)
    (hd : ContinuousOn d (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (hdi : InjOn d (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (hd0 : ∀ t ∈ Icc (0 : ℝ) 1, d (t, 0) = a j (t, e))
    (hdb : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 1 → (d p).1 ∈ S.boundary)
    (hdL : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, d p ∈ bandSystemSet c a → p.2 = 0)
    {τ : Fin m → ℝ → ℝ}
    (hτc : Continuous (τ j))
    (hτ : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, τ k t ∈ Icc (-1 : ℝ) 1) (hτe : ∀ t ∈ Icc (0 : ℝ) 1, τ j t ≠ e)
    (hA : ∀ k, k ≠ j → ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∀ r ∈ bandRect,
      edgeFill Ψ (fun t => a j (t, e)) d (ε, q) ≠ pushBand Ψ ε (a k) r)
    (hK : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      edgeFill Ψ (fun t => a j (t, e)) d (ε, q) ≠ pushBand Ψ ε (a j) (t, τ j t))
    (hL : ∀ l, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      edgeFill Ψ (fun t => a j (t, e)) d (ε, q) ≠ c l (t, 0))
    {α : Canon.Skein.StatedTangle S.punctured} (en : α.numLoops = n) (em : α.numArcs = m)
    (hloop : ∀ l t, inclMap S.punctured (α.loop l t).proj = squashMap (c (l.cast en) (t, 0)))
    (harc : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1,
      arcCurve α k t = squashMap (pushBand Ψ ε (a (k.cast em)) (t, τ (k.cast em) t))) :
    ∃ (π : ℝ × ℝ → S.carrier) (x : α.End → ℝ × ℝ) (w : ℝ → ℝ × ℝ)
      (Q' : ℝ × ℝ → S.carrier × ℝ), IsBoundaryStrip S π ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ π stripDomain ∧ (∀ θ, depthVelocity π θ 0 ≠ 0) ∧
      (∀ θ : ℝ, Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) π stripDomain (θ, 0))) ∧
      (∀ p ∈ collarEnds π α, arcCurve α p.1 (endTime p.2) = wallMap π 0 (x p)) ∧
      IsNullSquare π α (j.cast em.symm) x w Q' := by
  have hσ : ∀ t ∈ Icc (0 : ℝ) 1, τ j t ∈ Icc (-1 : ℝ) 1 ∧ τ j t ≠ e :=
    fun t ht => ⟨hτ j t ht, hτe t ht⟩
  obtain ⟨hwall, hinj⟩ := bandFill_sides (Ψ := Ψ) (ε := ε) hp h0 heI hdi hd0 hdb hdL hσ
  have hR : Continuous halfSides := by unfold halfSides sidePath; fun_prop
  have hφ : StrictMono fun s : ℝ => s / 2 + 3 / 2 * max 0 (min (s - 1) 1) := fun u v huv => by
    have : max 0 (min (u - 1) 1) ≤ max 0 (min (v - 1) 1) :=
      max_le_max le_rfl (min_le_min (by linarith) le_rfl)
    simp only
    linarith
  have hφI : ∀ s ∈ Icc (0 : ℝ) 3, s / 2 + 3 / 2 * max 0 (min (s - 1) 1) ∈ Icc (0 : ℝ) 3 := by
    intro s hs
    have h1 := le_max_left 0 (min (s - 1) 1)
    have h2 : max 0 (min (s - 1) 1) ≤ 1 := max_le zero_le_one (min_le_right _ _)
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  refine exists_isNullSquare
    (Q := fun p => squashMap (bandFill Ψ ε (a j) (τ j) e d (halfSides p)))
    (contMDiff_squashMap.continuous.comp_continuousOn ((continuousOn_bandFill hΨ h0
      (hp.1.2.1 j).continuousOn heI hd hd0 hτc (hτ j)).comp hR.continuousOn
        fun p hp => (halfSides_mem hp).1))
    (fun t ht => ?_) (fun s hs => ?_) (fun u hu v hv heq => ?_) (fun b s hs => ?_)
    (fun p hpm hpos => ?_) (fun p hpm => ?_)
  · rw [harc _ t ht]
    simp [bandFill, fillLevel, halfSides]
  · simp only [halfSides_sidePath hs]
    exact hwall _ (sidePath_mem (hφI s hs)) (sidePath_side (hφI s hs))
  · simp only [halfSides_sidePath hu, halfSides_sidePath hv] at heq
    exact hφ.injective (injOn_sidePath (hφI u hu) (hφI v hv) (hinj _ (sidePath_mem (hφI u hu))
      (sidePath_side (hφI u hu)) _ (sidePath_mem (hφI v hv)) (sidePath_side (hφI v hv))
      (injective_squashMap heq)))
  · have hb : endTime b = 0 ∨ endTime b = 1 := by cases b <;> simp [endTime]
    have hbI : endTime b ∈ Icc (0 : ℝ) 1 := by cases b <;> simp [endTime]
    have key : ∀ u ∈ Icc (0 : ℝ) 1, (bandFill Ψ ε (a j) (τ j) e d (endTime b, u / 2)).2 =
        (a j (endTime b, τ j (endTime b))).2 := fun u hu => by
      rw [bandFill, if_pos (show u / 2 ≤ 1 / 2 by linarith [hu.2]), pushBand, timedPush_snd]
      exact hp.2.1 j _ ⟨hbI, fillLevel_mem ⟨hbI, by linarith [hu.1], by linarith [hu.2]⟩ heI
        (hτ j _ hbI)⟩ _ ⟨hbI, hτ j _ hbI⟩ rfl hb
    simp only [halfSides_endTime, squashMap, key s hs, key 0 (left_mem_Icc.2 zero_le_one)]
  · rintro ⟨t, ht, he'⟩
    rw [harc _ t ht] at he'
    have he'' := (injective_squashMap he').symm
    obtain ⟨hm, hpos'⟩ := halfSides_mem hpm
    rcases bandFill_cases (Ψ := Ψ) (ε := ε) (g := a j) (d := d) heI (hτ j) hm with
      ⟨hle, hr, e1⟩ | ⟨hlt, q, hq, e1⟩ <;> rw [e1] at he''
    · have h3 := (hp'.1.2.2.2.1 j j _ hr _ ⟨ht, hτ j t ht⟩ he'').2
      simp only [Prod.mk.injEq, fillLevel] at h3
      obtain ⟨h4, h5⟩ := h3
      have hjj : Fin.cast em (Fin.cast em.symm j) = j := by simp
      rw [hjj, h4, add_eq_left, mul_eq_zero] at h5
      rcases h5 with h5 | h5
      · rw [min_eq_left (by linarith)] at h5
        linarith [hpos' hpos]
      · exact hτe t ht (sub_eq_zero.1 h5).symm
    · exact hK q hq t ht he''
  · obtain ⟨hm, -⟩ := halfSides_mem hpm
    rintro ((hl | ha) | hh')
    · simp only [mem_iUnion, mem_range] at hl
      obtain ⟨l, t, he'⟩ := hl
      rw [hloop] at he'
      have he'' := injective_squashMap he'
      have hfr : c (l.cast en) (Int.fract t, 0) = c (l.cast en) (t, 0) := by
        have hper : Periodic (fun u => c (l.cast en) (u, 0)) 1 := fun u => hp.1.1.2.1 _ u 0
        have := hper.sub_int_mul_eq ⌊t⌋ (x := t)
        rwa [mul_one] at this
      rcases bandFill_cases (Ψ := Ψ) (ε := ε) (g := a j) (d := d) heI (hτ j) hm with
        ⟨hle, hr, e1⟩ | ⟨hlt, q, hq, e1⟩ <;> rw [e1] at he''
      · exact disjoint_left.1 hp'.1.2.2.2.2.2 ⟨l.cast en, t, 0, by simp, he''⟩
          (mem_iUnion.2 ⟨j, _, hr, rfl⟩)
      · exact hL _ q hq (Int.fract t) ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
          (hfr.trans he'').symm
    · simp only [mem_iUnion, mem_image] at ha
      obtain ⟨k, hk, t, ht, he'⟩ := ha
      rw [harc k t ht] at he'
      have he'' := (injective_squashMap he').symm
      have hk' : k.cast em ≠ j := fun h => hk (by subst h; rfl)
      rcases bandFill_cases (Ψ := Ψ) (ε := ε) (g := a j) (d := d) heI (hτ j) hm with
        ⟨hle, hr, e1⟩ | ⟨hlt, q, hq, e1⟩ <;> rw [e1] at he''
      · exact hk' (hp'.1.2.2.2.1 j _ _ hr _ ⟨ht, hτ _ t ht⟩ he'').1.symm
      · exact hA _ hk' q hq _ ⟨ht, hτ _ t ht⟩ he''
    · exact hh'.2 ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩

/-- **A link with an arc parallel to the boundary has a good parametrisation whose tangle carries
a null square.** -/
theorem exists_nullSquare_of_hasBoundaryParallelArc
    (o : ManifoldOrientation (𝓡∂ 2) S.carrier) (hB : IsDual S B) {L : MarkedLink (𝓡∂ 2) B}
    (h : L.HasBoundaryParallelArc) :
    ∃ (n m : ℕ) (c : Fin n → ℝ × ℝ → S.carrier × ℝ) (a : Fin m → ℝ × ℝ → S.carrier × ℝ)
      (L' : MarkedLink (𝓡∂ 2) B) (loop : Fin n → ℝ → FramedPoint S.carrier)
      (arc : Fin m → ℝ → FramedPoint S.carrier) (hT : IsAxis B c a loop arc),
      IsGoodParam B c a ∧ L'.1 = bandSystemSet c a ∧
      MarkedLinkClass.mk L = MarkedLinkClass.mk L' ∧
      ∃ (π : ℝ × ℝ → S.carrier) (i : Fin m) (w : ℝ → ℝ × ℝ) (Q : ℝ × ℝ → S.carrier × ℝ)
        (x : (MarkedCurves.toTangle hB ⟨n, m, loop, arc, hT.1⟩).End → ℝ × ℝ),
        IsBoundaryStrip S π ∧ ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ π stripDomain ∧
        (∀ θ, depthVelocity π θ 0 ≠ 0) ∧
        (∀ θ : ℝ, Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) π stripDomain (θ, 0))) ∧
        (∀ p ∈ collarEnds π (MarkedCurves.toTangle hB ⟨n, m, loop, arc, hT.1⟩),
          arcCurve (MarkedCurves.toTangle hB ⟨n, m, loop, arc, hT.1⟩) p.1 (endTime p.2) =
            wallMap π 0 (x p)) ∧
        IsNullSquare π (MarkedCurves.toTangle hB ⟨n, m, loop, arc, hT.1⟩) i x w Q := by
  obtain ⟨n, m, c, a, L₁, hp, hL₁, hcl₁, hlev, j, e, d, he, hdc, hdi, hd0, hdb, hdL⟩ :=
    exists_innerLevels_of_hasBoundaryParallelArc o hB.finite h
  obtain ⟨hC, hsm, -⟩ := hp.1
  have hdef : IsSmoothBandDeformation thickeningModel (fun _ => c) fun _ => a :=
    ⟨fun l => (hC.1 l).comp contDiff_snd.contMDiff, fun k =>
      (hsm k).comp (f := fun z : ℝ × ℝ × ℝ => z.2) contDiff_snd.contMDiff.contMDiffOn
        fun z hz => hz.2⟩
  obtain ⟨Ψ, hΨ, h0, κ, hκ, hpush⟩ := exists_pushBand_isGood hdef fun _ _ => hp
  have hτ : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, coreLevel B (a k) t ∈ Ioo (-1 : ℝ) 1 := fun k t ht =>
    (convex_Ioo (-1 : ℝ) 1) (hlev k false) (hlev k true) (sub_nonneg.2 ht.2) ht.1
      (sub_add_cancel 1 t)
  have hτe : ∀ t ∈ Icc (0 : ℝ) 1, coreLevel B (a j) t ≠ e := fun t ht hte => by
    have := abs_lt.2 (hτ j t ht)
    rw [hte, he] at this
    exact lt_irrefl _ this
  have heI : e ∈ Icc (-1 : ℝ) 1 := abs_le.1 he.le
  obtain ⟨ε, ⟨hε, hεκ⟩, hA, hK, hL⟩ := (((eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))).and
    ((eventually_le_nhds hκ).filter_mono nhdsWithin_le_nhds)).and
    ((eventually_edgeFill_off hp hΨ.continuous h0 heI hdc hd0 hdL
      (contDiff_coreLevel (a j)).continuous
      fun t ht => ⟨Ioo_subset_Icc_self (hτ j t ht), hτe t ht⟩).filter_mono
        nhdsWithin_le_nhds)).exists
  obtain ⟨hp', hgood⟩ := hpush ε (by rwa [abs_of_pos hε]) 0 (left_mem_Icc.2 zero_le_one)
  have hgp : IsGoodParam B c fun k => pushBand Ψ ε (a k) :=
    ⟨hp', fun k => hgood k (Or.inl (ne_of_gt hε))⟩
  obtain ⟨loop, arc, hT⟩ := exists_isAxis o hgp
  have hfix : ∀ k (t r : ℝ), t = 0 ∨ t = 1 → pushBand Ψ ε (a k) (t, r) = a k (t, r) :=
    fun k t r ht => timedPush_of_eq_zero h0 (a k) (pushTime_end _ ht)
  have hcore : ∀ k, coreLevel B (pushBand Ψ ε (a k)) = coreLevel B (a k) := fun k => by
    simp only [coreLevel, endLevel, hfix k _ _ (Or.inl rfl), hfix k _ _ (Or.inr rfl)]
  obtain ⟨π, x, w, Q, hπ, hπs, hπd, hπi, hx, hN⟩ := exists_isNullSquare_bandFill
    (α := MarkedCurves.toTangle hB ⟨n, m, loop, arc, hT.1⟩) hp hp' hΨ.continuous h0 heI hdc hdi
    hd0 hdb hdL (τ := fun k => coreLevel B (a k)) (contDiff_coreLevel (a j)).continuous
    (fun k t ht => Ioo_subset_Icc_self (hτ k t ht)) hτe hA hK hL rfl rfl
    (fun l t => (congrArg Bundle.TotalSpace.proj
      (MarkedCurves.inclPoint_lowerLoop hB ⟨n, m, loop, arc, hT.1⟩ l t)).trans
      (congrArg squashMap (hT.2.1 l t)))
    (fun k t ht => (congrArg Bundle.TotalSpace.proj
      (MarkedCurves.inclPoint_lowerArc hB ⟨n, m, loop, arc, hT.1⟩ k ht)).trans
      (congrArg squashMap ((hT.2.2.2.1 k t ht).trans
        (congrArg (fun f : ℝ → ℝ => pushBand Ψ ε (a k) (t, f t)) (hcore k)))))
  refine ⟨n, m, c, _, ⟨_, n, m, c, _, hp', rfl⟩, loop, arc, hT, hgp, rfl, hcl₁.trans ?_,
    π, j, w, Q, x, hπ, hπs, hπd, hπi, hx, hN⟩
  refine markedLinkClass_eq_of_family (C := fun _ => c)
    (A := fun u k => pushBand Ψ (ε * u) (a k)) ⟨hdef.1, fun k => ?_⟩ (fun u hu => ?_) ?_ ?_
  · exact contMDiffOn_pushBand (e := fun z : ℝ × ℝ × ℝ => ε * z.1) (q := fun z => z.2)
      (g := fun _ => a k) hΨ (contDiff_const.mul contDiff_fst).contDiffOn contDiff_snd.contDiffOn
      (fun z hz => hz.2) (hdef.2 k)
  · refine (hpush _ ?_ 0 (left_mem_Icc.2 zero_le_one)).1
    rw [abs_of_nonneg (mul_nonneg (le_of_lt hε) hu.1)]
    exact (mul_le_of_le_one_right (le_of_lt hε) hu.2).trans hεκ
  · simp only [mul_zero, pushBand_zero h0]
    exact hL₁
  · simp only [mul_one]

end Skein.MarkedBridge
