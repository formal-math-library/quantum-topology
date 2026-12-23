/-
Bounds on the counted curves of an admissible bordered diagram.
-/
import Canon.Lemmas.BorderedFloer.Boundedness.PositiveDomains
import Canon.Lemmas.BorderedFloer.EmbeddedCurve.Link
import Canon.Lemmas.BorderedFloer.SectorPoint

/-!
# Counted curves have few chords and non-zero domains

Every chord passes the direction just below its upper end, so the chords of a curve are at most
the multiplicities of its domain at one point in each direction between two ends.  A class of
index one with a curve is not zero: with zero domain the curve has no chords, so the index is
zero.

## Main results

* `BorderedFloer.Boundedness.length_le`: the chords are bounded by the domain.
* `BorderedFloer.Boundedness.exists_ne_zero`: a domain of index one is not zero.
* `BorderedFloer.Boundedness.exists_bound_length`: counted sequences are bounded in length.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter HeegaardFloer

noncomputable section

namespace BorderedFloer.Boundedness

variable {k : ℕ} {Z : PointedMatchedCircle k} (H : AnalyticBorderedDiagram Z)

/-- The direction half way between the ends `q` and `q + 1`. -/
def middleAngle (q : Fin (4 * k - 1)) : ℝ :=
  (H.angle ⟨q, by omega⟩ + H.angle ⟨q + 1, by omega⟩) / 2

/-- A point in that direction. -/
def middlePoint (q : Fin (4 * k - 1)) : H.Surface :=
  H.endChart.symm (((1 / 2 : ℝ) : ℂ) * Complex.exp ((middleAngle H q : ℂ) * Complex.I))

/-- The direction is that of no end, and lies in the turn after the basepoint. -/
theorem middleAngle_spec (q : Fin (4 * k - 1)) :
    middleAngle H q ∈ Ioc (-(2 * π)) 0 ∧ ∀ p, middleAngle H q ≠ H.angle p := by
  have hq : (⟨q, by omega⟩ : Fin (4 * k)) < ⟨q + 1, by omega⟩ := by simp
  have h1 := H.angle_spec.1 hq
  have h2 := H.angle_spec.2 ⟨q, by omega⟩
  have h3 := H.angle_spec.2 ⟨q + 1, by omega⟩
  unfold middleAngle
  refine ⟨⟨by linarith [h2.1, h3.1], by linarith [h2.2, h3.2]⟩, fun p hp => ?_⟩
  rcases le_or_gt (p : ℕ) q with h | h
  · have : H.angle ⟨q, by omega⟩ ≤ H.angle p := H.angle_spec.1.antitone h
    linarith
  · have : H.angle p ≤ H.angle ⟨q + 1, by omega⟩ := H.angle_spec.1.antitone h
    linarith

/-- The point is off the curves. -/
theorem middlePoint_notMem (q : Fin (4 * k - 1)) :
    middlePoint H q ∉ H.alphaSet ∪ H.betaSet := by
  obtain ⟨ht, hoff⟩ := middleAngle_spec H q
  exact (DomainFiniteness.sector_spec H (A := {middleAngle H q}) isPreconnected_singleton
    (singleton_subset_iff.2 ⟨ht.1.le, ht.2⟩)
    fun p h => hoff p (mem_singleton_iff.1 h).symm).2
      ⟨(1 / 2, middleAngle H q), ⟨⟨by norm_num, by norm_num⟩, rfl⟩, rfl⟩

variable {H} {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {J : H.StructureFamily} {x y : H.Generator} {V : Set H.Surface}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
  {v : X → ℂ} {n : H.Surface → ℤ}

/-- **Few chords.** The sets of chords of a curve are at most the multiplicities of its domain at
the middle points. -/
theorem length_le (hc : H.IsEmbeddedCurve J x y ρs Pm Pp E u v) (hV : V ∈ 𝓝 H.puncture)
    (hJ : J ∈ H.structuresSplitOver V) (hn : H.IsDomain u n) (hne : ∀ ρ ∈ ρs, ρ.Nonempty) :
    (ρs.length : ℤ) ≤ ∑ q, n (middlePoint H q) := by
  classical
  obtain ⟨τ, lab, -, hlab, hlab'⟩ := hc.chords
  have hlt : ∀ ρ ∈ ρs, ∀ c ∈ ρ, c.1 < c.2 := fun ρ hρ c hcρ => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hρ
    obtain ⟨q, -, hq⟩ := hlab.surjOn (show ((⟨i, hi⟩ : Fin ρs.length), c) ∈ _ from hcρ)
    simpa [hq] using (hlab' q).2.1
  have hcount : ∀ q, n (middlePoint H q) = EastInfinity.chordCount H ρs (middleAngle H q) :=
    fun q => EastInfinity.domain_eq_chordCount hc hV (fun s hs a ha w => (hJ.2 s hs).2 a ha w) hn
      ⟨by norm_num, by norm_num⟩ (middleAngle_spec H q).1 (middleAngle_spec H q).2
  have hkey : ∀ ρ ∈ ρs, 1 ≤ ∑ q,
      (ρ.filter fun c => H.angle c.2 ≤ middleAngle H q ∧ middleAngle H q ≤ H.angle c.1).card := by
    intro ρ hρ
    obtain ⟨c, hcρ⟩ := hne ρ hρ
    have hc' : (c.1 : ℕ) + 1 ≤ c.2 := hlt ρ hρ c hcρ
    refine le_trans (Finset.card_pos.2 ⟨c, Finset.mem_filter.2 ⟨hcρ, ?_⟩⟩)
      (Finset.single_le_sum (f := fun q : Fin (4 * k - 1) => (ρ.filter fun c =>
        H.angle c.2 ≤ middleAngle H q ∧ middleAngle H q ≤ H.angle c.1).card)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨c.1, by omega⟩ : Fin (4 * k - 1))))
    have h1 : H.angle c.2 ≤ H.angle ⟨(c.1 : ℕ) + 1, by omega⟩ := H.angle_spec.1.antitone hc'
    have h2 : H.angle ⟨(c.1 : ℕ) + 1, by omega⟩ < H.angle c.1 := H.angle_spec.1 (by
      show (c.1 : ℕ) < _
      exact Nat.lt_succ_self _)
    constructor <;> simp only [middleAngle, Fin.eta] <;> linarith
  have hsum : ∀ l : List (Finset (Fin (4 * k) × Fin (4 * k))),
      (∀ ρ ∈ l, 1 ≤ ∑ q, (ρ.filter fun c =>
        H.angle c.2 ≤ middleAngle H q ∧ middleAngle H q ≤ H.angle c.1).card) →
        l.length ≤ ∑ q, EastInfinity.chordCount H l (middleAngle H q) := fun l => by
    induction l with
    | nil => simp
    | cons ρ l ih =>
      intro h
      have h1 := h ρ List.mem_cons_self
      have h2 := ih fun σ hσ => h σ (List.mem_cons_of_mem _ hσ)
      simp only [EastInfinity.chordCount, List.map_cons, List.sum_cons, Finset.sum_add_distrib,
        List.length_cons] at h2 ⊢
      omega
  simp only [hcount]
  exact_mod_cast hsum ρs hkey

/-- **A domain of index one is not zero**, if the chord sets are not empty. -/
theorem exists_ne_zero (hc : H.IsEmbeddedCurve J x y ρs Pm Pp E u v) (hV : V ∈ 𝓝 H.puncture)
    (hJ : J ∈ H.structuresSplitOver V) (hn : H.IsDomain u n)
    (hindex : H.embeddedIndex x y n ρs = 1) (hne : ∀ ρ ∈ ρs, ρ.Nonempty) :
    ∃ a ∉ H.alphaSet ∪ H.betaSet, n a ≠ 0 := by
  by_contra! h0
  obtain rfl : ρs = [] := by
    have := length_le hc hV hJ hn hne
    rw [Finset.sum_eq_zero fun q _ => h0 _ (middlePoint_notMem H q)] at this
    exact List.eq_nil_of_length_eq_zero (by omega)
  rw [H.embeddedIndex_eq_of_eq_zero h0] at hindex
  simp [twiceIotaSequence] at hindex

omit [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X] in
/-- A non-zero count has a curve of index one. -/
theorem exists_curve_of_curveCount_ne_zero (hne : H.curveCount J x y ρs ≠ 0) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 2) X)
      (Pm Pp E : Set X) (u : X → H.Surface) (v : X → ℂ) (n : H.Surface → ℤ),
      H.IsEmbeddedCurve J x y ρs Pm Pp E u v ∧ H.IsDomain u n ∧ H.embeddedIndex x y n ρs = 1 := by
  obtain ⟨O, n, hi, C, ⟨X, iT, iC, Pm, Pp, E, u, v, hc, hn, -⟩, -⟩ :=
    Set.nonempty_of_ncard_ne_zero fun h =>
      (AnalyticBorderedDiagram.imageCount_ne_zero_of_curveCount_ne_zero hne).2
        (by rw [AnalyticBorderedDiagram.imageCount, h, Nat.cast_zero])
  exact ⟨X, iT, iC, Pm, Pp, E, u, v, n, hc, hn, hi⟩

variable (H) in
/-- **Bounded sequences.** In an admissible diagram the counted sequences of non-empty sets of
chords are bounded in length. -/
theorem exists_bound_length (hadm : H.IsAdmissible) :
    ∃ N : ℕ, ∀ V ∈ 𝓝 H.puncture, ∀ J ∈ H.structuresSplitOver V, ∀ x y ρs,
      (∀ ρ ∈ ρs, ρ.Nonempty) → H.curveCount J x y ρs ≠ 0 → ρs.length ≤ N := by
  classical
  have := finite_generators H
  have := Fintype.ofFinite H.Generator
  choose N hN using fun x y q =>
    exists_bound hadm x y (middlePoint_notMem H q)
  refine ⟨∑ x, ∑ y, (∑ q, N x y q).toNat, fun V hV J hJ x y ρs hρ hne => ?_⟩
  obtain ⟨X, _, _, Pm, Pp, E, u, v, n, hc, hn, -⟩ := exists_curve_of_curveCount_ne_zero hne
  have h1 : (ρs.length : ℤ) ≤ ∑ q, N x y q :=
    (length_le hc hV hJ hn hρ).trans
      (Finset.sum_le_sum fun q _ => hN x y q n (isPositiveDomain_of_isCurve hc hJ hn))
  have h2 : ρs.length ≤ (∑ q, N x y q).toNat := by omega
  exact h2.trans ((Finset.single_le_sum (fun y _ => Nat.zero_le _) (Finset.mem_univ y)).trans
    (Finset.single_le_sum (f := fun x => ∑ y, (∑ q, N x y q).toNat) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ x)))

end BorderedFloer.Boundedness
