/-
Bands of Morse functions on closed manifolds.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.LowPart.OneMinimum

/-!
# Bands of Morse functions

A band of a function on a manifold is a connected open set on which the values lie between two
levels, whose frontier consists of regular points at these levels, both of which occur.  The part of the closed double of a connected bordism between two levels of a Morse
function of the bordism is one; so what is proved for bands holds for connected bordisms.

## Main definitions

* `HandleCalculus.IsHeightBand n f O b c`: the band `O` between the levels `b` and `c`.

## Main results

* `HandleCalculus.IsHeightBand.mem_of_mem_closure`: the band is closed among the values between.
* `HandleCalculus.IsHeightBand.congr`: a change off the frontier keeps a band.
* `HandleCalculus.IsHeightBand.neg`: turned upside down it is a band.
* `HandleCalculus.IsHeightBand.subset_of_isPreconnected`: connected sets stay in the band.
-/

noncomputable section

open Set Function Filter Canon
open scoped Manifold ContDiff Topology

namespace HandleCalculus

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {f g : M → ℝ} {O : Set M} {b c : ℝ}

/-- A band of `f` between the levels `b` and `c`: a connected open set with values strictly
between them, its frontier made of regular points at these levels, with both levels occurring. -/
structure IsHeightBand (n : ℕ) [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (f : M → ℝ) (O : Set M)
    (b c : ℝ) : Prop where
  /-- The band is open. -/
  isOpen : IsOpen O
  /-- The band is connected. -/
  isPreconnected : IsPreconnected O
  /-- The levels are ordered. -/
  lt : b < c
  /-- The values on the band lie between the levels. -/
  mem_Ioo : ∀ x ∈ O, f x ∈ Ioo b c
  /-- On the frontier the value is one of the levels. -/
  eq_or_eq : ∀ x ∈ closure O, x ∉ O → f x = b ∨ f x = c
  /-- The frontier is regular. -/
  not_critical : ∀ x ∈ closure O, x ∉ O → ¬IsCriticalPoint (𝓡 n) f x
  /-- The band comes down to the lower level. -/
  exists_eq_low : ∃ x ∈ closure O, f x = b
  /-- The band comes up to the upper level. -/
  exists_eq_high : ∃ x ∈ closure O, f x = c

namespace IsHeightBand

/-- A point of the closure with a value between the levels lies in the band. -/
theorem mem_of_mem_closure (h : IsHeightBand n f O b c) {x : M} (hx : x ∈ closure O)
    (hv : f x ∈ Ioo b c) : x ∈ O := by
  by_contra hxO
  rcases h.eq_or_eq x hx hxO with e | e <;> simp [e] at hv

/-- The values on the closure of the band lie between the levels. -/
theorem mem_Icc (h : IsHeightBand n f O b c) {x : M} (hx : x ∈ closure O) : f x ∈ Icc b c := by
  by_cases hxO : x ∈ O
  · exact Ioo_subset_Icc_self (h.mem_Ioo x hxO)
  · rcases h.eq_or_eq x hx hxO with e | e <;> simp [e, h.lt.le]

/-- A connected set with values between the levels that meets the band lies in it. -/
theorem subset_of_isPreconnected (h : IsHeightBand n f O b c) {S : Set M} (hS : IsPreconnected S)
    (hv : ∀ x ∈ S, f x ∈ Ioo b c) (hne : (S ∩ O).Nonempty) : S ⊆ O := by
  refine hS.subset_left_of_subset_union h.isOpen (isClosed_closure (s := O)).isOpen_compl
    (disjoint_left.2 fun x hx hx' => hx' (subset_closure hx)) (fun x hx => ?_) hne
  by_cases hxc : x ∈ closure O
  · exact Or.inl (h.mem_of_mem_closure hxc (hv x hx))
  · exact Or.inr hxc

/-- A critical point of the closure lies in the band. -/
theorem mem_of_isCriticalPoint (h : IsHeightBand n f O b c) {x : M} (hx : x ∈ closure O)
    (hc : IsCriticalPoint (𝓡 n) f x) : x ∈ O :=
  by_contra fun hxO => h.not_critical x hx hxO hc

/-- A band turned upside down. -/
theorem neg (h : IsHeightBand n f O b c) : IsHeightBand n (fun x => -f x) O (-c) (-b) where
  isOpen := h.isOpen
  isPreconnected := h.isPreconnected
  lt := neg_lt_neg h.lt
  mem_Ioo x hx := ⟨neg_lt_neg (h.mem_Ioo x hx).2, neg_lt_neg (h.mem_Ioo x hx).1⟩
  eq_or_eq x hx hxO := (h.eq_or_eq x hx hxO).symm.imp (congrArg Neg.neg) (congrArg Neg.neg)
  not_critical x hx hxO hc := h.not_critical x hx hxO (isCriticalPoint_neg_iff.1 hc)
  exists_eq_low :=
    let ⟨x, hx, e⟩ := h.exists_eq_high
    ⟨x, hx, congrArg Neg.neg e⟩
  exists_eq_high :=
    let ⟨x, hx, e⟩ := h.exists_eq_low
    ⟨x, hx, congrArg Neg.neg e⟩

variable [IsManifold (𝓡 n) ∞ M] [CompactSpace M]

/-- A Morse function which agrees with `f` off a compact part of the band has the same band,
provided its critical values there lie between the levels. -/
theorem congr (h : IsHeightBand n f O b c)
    (hg : IsMorseFunction (𝓡 n) g) {K : Set M}
    (hKO : K ⊆ O) (heq : ∀ x ∉ K, g =ᶠ[𝓝 x] f)
    (hcrit : ∀ x ∈ O, IsCriticalPoint (𝓡 n) g x → g x ∈ Ioo b c) :
    IsHeightBand n g O b c := by
  have hfr : ∀ x ∈ closure O, x ∉ O → g =ᶠ[𝓝 x] f := fun x _ hxO => heq x fun hxK => hxO (hKO hxK)
  -- the extreme values on the closure are taken on the frontier or at critical points
  have hval : ∀ x ∈ O, g x ∈ Ioo b c := by
    have key : ∀ x ∈ O, IsLocalExtr g x → g x ∈ Ioo b c := fun x hx he => by
      exact hcrit x hx (isCriticalPoint_of_isLocalExtr hg.1 BoundarylessManifold.isInteriorPoint he)
    intro x hx
    have hcl : IsCompact (closure O) := isClosed_closure.isCompact
    obtain ⟨u, hu, humax⟩ :=
      hcl.exists_isMaxOn ⟨x, subset_closure hx⟩ hg.1.continuous.continuousOn
    obtain ⟨l, hl, hlmin⟩ :=
      hcl.exists_isMinOn ⟨x, subset_closure hx⟩ hg.1.continuous.continuousOn
    have hO : O ∈ 𝓝 x := h.isOpen.mem_nhds hx
    constructor
    · by_contra! hle
      by_cases hlO : l ∈ O
      · have := (key l hlO (.inl (hlmin.isLocalMin (mem_of_superset (h.isOpen.mem_nhds hlO)
          subset_closure)))).1
        linarith [hlmin (subset_closure hx) |> (id : g l ≤ g x → _)]
      · have e := (hfr l hl hlO).eq_of_nhds
        have hb := (h.mem_Icc hl).1
        have h1 : g l ≤ g x := hlmin (subset_closure hx)
        have := key x hx (.inl (mem_of_superset hO fun z hz =>
          show g x ≤ g z from le_trans (show g x ≤ g l from hle.trans (hb.trans_eq e.symm))
              (hlmin (subset_closure hz))))
        exact this.1.not_ge hle
    · by_contra! hge
      by_cases huO : u ∈ O
      · have := (key u huO (.inr (humax.isLocalMax (mem_of_superset (h.isOpen.mem_nhds huO)
          subset_closure)))).2
        linarith [humax (subset_closure hx) |> (id : g x ≤ g u → _)]
      · have e := (hfr u hu huO).eq_of_nhds
        have hb := (h.mem_Icc hu).2
        have h1 : g x ≤ g u := humax (subset_closure hx)
        have := key x hx (.inr (mem_of_superset hO fun z hz =>
          show g z ≤ g x from le_trans (humax (subset_closure hz)) (show g u ≤ g x from
              (e.trans_le hb).trans hge)))
        exact this.2.not_ge hge
  -- at the levels nothing has changed
  have hend : ∀ v ∈ ({b, c} : Set ℝ), (∃ x ∈ closure O, f x = v) → ∃ x ∈ closure O, g x = v :=
    fun v hv ⟨x, hx, e⟩ => ⟨x, hx, (hfr x hx fun hxO => by
      have := h.mem_Ioo x hxO
      rcases hv with rfl | rfl <;> simp [e] at this).eq_of_nhds.trans e⟩
  refine ⟨h.isOpen, h.isPreconnected, h.lt, hval, fun x hx hxO => ?_, fun x hx hxO hxc => ?_,
    hend b (.inl rfl) h.exists_eq_low, hend c (.inr rfl) h.exists_eq_high⟩
  · rw [(hfr x hx hxO).eq_of_nhds]
    exact h.eq_or_eq x hx hxO
  · exact h.not_critical x hx hxO
      ((isCriticalPoint_iff_of_eventuallyEq (hfr x hx hxO)).1 hxc)

end IsHeightBand

end HandleCalculus
