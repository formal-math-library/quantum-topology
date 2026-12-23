/-
Split functions across a boundary circle of a closed region.
-/
import Canon.Lemmas.FloerAnalysis.ISO.CutFunction
import Canon.Lemmas.FloerAnalysis.MOV.SplitDomain
import Mathlib.Algebra.Group.Indicator

/-!
# Trading a circle against the indicator of a region

Let a closed region have as frontier a connected cut `C` and parts of a closed set `R` disjoint
from `C`.  A function that splits along `A` and `R ∪ C` differs by an integral multiple of the
indicator of the region from a function that splits along `A` and `R`.  For the pair of pants of
a handleslide this carries periodic domains from one diagram to the other.

## Main results

* `FloerAnalysis.BP.exists_isSplit_sub_indicator`: the function split along `A` and `R`.
-/

open Set Filter Topology

namespace FloerAnalysis.BP

variable {X : Type*} [TopologicalSpace X] {A R C K : Set X} {φ : X → ℤ}

/-- The indicator of a closed set is continuous off its frontier. -/
theorem continuousAt_indicator_of_notMem_frontier (hK : IsClosed K) {x : X}
    (hx : x ∉ frontier K) : ContinuousAt (K.indicator fun _ => (1 : ℤ)) x := by
  by_cases hxK : x ∈ K
  · have hint : x ∈ interior K := by
      by_contra h
      exact hx (hK.frontier_eq ▸ ⟨hxK, h⟩)
    refine (continuousAt_const (y := (1 : ℤ))).congr ?_
    filter_upwards [isOpen_interior.mem_nhds hint] with y hy
    exact (indicator_of_mem (interior_subset hy) (fun _ => (1 : ℤ))).symm
  · refine (continuousAt_const (y := (0 : ℤ))).congr ?_
    filter_upwards [hK.isOpen_compl.mem_nhds hxK] with y hy
    exact (indicator_of_notMem hy (fun _ => (1 : ℤ))).symm

/-- Two functions continuous at a point and equal near it on a set adherent to it agree there. -/
theorem eq_of_continuousAt_of_mem_closure {f g : X → ℤ} {x : X} {s : Set X}
    (hf : ContinuousAt f x) (hg : ContinuousAt g x) (hx : x ∈ closure s)
    (h : ∀ᶠ y in 𝓝[s] x, f y = g y) : f x = g x := by
  have : (𝓝[s] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hx
  exact tendsto_nhds_unique ((hf.tendsto.mono_left nhdsWithin_le_nhds).congr' h)
    (hg.tendsto.mono_left nhdsWithin_le_nhds)

/-- Off the frontier `R ∪ C` near a point of the cut, a split function less a multiple of the
indicator is continuous off the first family. -/
theorem exists_multiple_at {c : X → ℝ} (hR : IsClosed R) (hC : Isotopy.IsCutFunction C c)
    (hRC : Disjoint R C) (hK : IsClosed K) (hfr : frontier K ⊆ R ∪ C)
    (hin : C ⊆ closure (interior K)) (hout : C ⊆ closure Kᶜ) (hφ : IsSplit A (R ∪ C) φ)
    {q : X} (hq : q ∈ C) :
    ∃ (k : ℤ) (V : Set X) (f : X → ℤ), IsOpen V ∧ q ∈ V ∧ ContinuousOn f (V \ A) ∧
      ∀ x ∈ V \ (A ∪ (R ∪ C)), φ x - k * K.indicator (fun _ => (1 : ℤ)) x = f x := by
  classical
  obtain ⟨W, hW, hqW, f, g, hf, hg, hfg⟩ := hφ q
  have hN : W ∩ Rᶜ ∈ 𝓝 q := Filter.inter_mem (hW.mem_nhds hqW)
    (hR.isOpen_compl.mem_nhds fun h => Set.disjoint_left.1 hRC h hq)
  obtain ⟨U, Up, Um, -, hU, hqU, hUN, -, -, hcp, hcm, -, hun, -⟩ := hC.sides q hq _ hN
  set χ : X → ℤ := K.indicator fun _ => (1 : ℤ) with hχ
  have hoff : ∀ x ∈ U \ C, x ∈ W \ (R ∪ C) ∧ ContinuousAt χ x := fun x hx => by
    have hxR : x ∉ R := (hUN hx.1).2
    exact ⟨⟨(hUN hx.1).1, fun h => h.elim hxR hx.2⟩,
      continuousAt_indicator_of_notMem_frontier hK fun h => (hfr h).elim hxR hx.2⟩
  have hconst : ∀ P : Set X, IsPreconnected P → P ⊆ U \ C →
      ∀ x ∈ P, ∀ y ∈ P, g x = g y ∧ χ x = χ y := fun P hP hPU x hx y hy =>
    ⟨hP.constant (hg.mono fun z hz => (hoff z (hPU hz)).1) hx hy,
      hP.constant (fun z hz => (hoff z (hPU hz)).2.continuousWithinAt) hx hy⟩
  have hUp : Up ⊆ U \ C := hun ▸ subset_union_left
  have hUm : Um ⊆ U \ C := hun ▸ subset_union_right
  -- a point inside and a point outside the region
  obtain ⟨xi, hxi, hxiχ⟩ : ∃ x ∈ U \ C, χ x = 1 := by
    obtain ⟨x, hxU, hxK⟩ := mem_closure_iff.1 (hin hq) U hU hqU
    obtain ⟨y, ⟨hyU, hyK⟩, hyC⟩ :=
      hC.dense_compl.inter_open_nonempty _ (hU.inter isOpen_interior) ⟨x, hxU, hxK⟩
    exact ⟨y, ⟨hyU, hyC⟩, indicator_of_mem (interior_subset hyK) _⟩
  obtain ⟨xo, hxo, hxoχ⟩ : ∃ x ∈ U \ C, χ x = 0 := by
    obtain ⟨x, hxU, hxK⟩ := mem_closure_iff.1 (hout hq) U hU hqU
    obtain ⟨y, ⟨hyU, hyK⟩, hyC⟩ :=
      hC.dense_compl.inter_open_nonempty _ (hU.inter hK.isOpen_compl) ⟨x, hxU, hxK⟩
    exact ⟨y, ⟨hyU, hyC⟩, indicator_of_notMem hyK _⟩
  have hval : ∀ y ∈ U \ C, g y - (g xi - g xo) * χ y = g xo := by
    intro y hy
    have hside : ∀ P Q : Set X, IsPreconnected P → P ⊆ U \ C → IsPreconnected Q → Q ⊆ U \ C →
        P ∪ Q = U \ C → xi ∈ P → g y - (g xi - g xo) * χ y = g xo := by
      intro P Q hP hPU hQ hQU hPQ hxiP
      have hxoQ : xo ∈ Q := (hPQ.symm ▸ hxo).resolve_left fun h => by
        have := (hconst P hP hPU xi hxiP xo h).2
        omega
      rcases hPQ.symm ▸ hy with h | h
      · obtain ⟨e1, e2⟩ := hconst P hP hPU y h xi hxiP
        rw [e1, e2, hxiχ]
        ring
      · obtain ⟨e1, e2⟩ := hconst Q hQ hQU y h xo hxoQ
        rw [e1, e2, hxoχ]
        ring
    rcases hun.symm ▸ hxi with h | h
    · exact hside Up Um hcp hUp hcm hUm hun h
    · exact hside Um Up hcm hUm hcp hUp (by rw [union_comm, hun]) h
  refine ⟨g xi - g xo, U, fun x => f x + g xo, hU, hqU,
    (hf.mono fun x hx => ⟨(hUN hx.1).1, hx.2⟩).add continuousOn_const, fun x hx => ?_⟩
  have hxC : x ∉ C := fun h => hx.2 (Or.inr (Or.inr h))
  linarith [hfg x ⟨(hUN hx.1).1, hx.2⟩, hval x ⟨hx.1, hxC⟩]

/-- The multiple at one point of the cut is unique. -/
theorem multiple_unique (hC : C ⊆ closure (interior K)) (hC' : C ⊆ closure Kᶜ) (hK : IsClosed K)
    (hA : IsClosed A) (hcurve : ∀ q ∈ C, ∀ N ∈ 𝓝 q, ∃ y ∈ N ∩ C, y ∉ A)
    (hD : Dense (A ∪ (R ∪ C))ᶜ) {q : X} (hq : q ∈ C) {k k' : ℤ} {V V' : Set X}
    {f f' : X → ℤ} (hV : IsOpen V) (hqV : q ∈ V) (hf : ContinuousOn f (V \ A))
    (h : ∀ x ∈ V \ (A ∪ (R ∪ C)), φ x - k * K.indicator (fun _ => (1 : ℤ)) x = f x)
    (hV' : IsOpen V') (hqV' : q ∈ V') (hf' : ContinuousOn f' (V' \ A))
    (h' : ∀ x ∈ V' \ (A ∪ (R ∪ C)), φ x - k' * K.indicator (fun _ => (1 : ℤ)) x = f' x) :
    k = k' := by
  obtain ⟨y, ⟨⟨hyV, hyV'⟩, hyC⟩, hyA⟩ :=
    hcurve q hq _ ((hV.inter hV').mem_nhds ⟨hqV, hqV'⟩)
  have hO : IsOpen ((V ∩ V') ∩ Aᶜ) := (hV.inter hV').inter hA.isOpen_compl
  have hc : ContinuousAt (fun x => f x - f' x) y :=
    (((hf.mono fun x hx => ⟨hx.1.1, hx.2⟩).sub (hf'.mono fun x hx => ⟨hx.1.2, hx.2⟩)).continuousAt
      (hO.mem_nhds ⟨⟨hyV, hyV'⟩, hyA⟩))
  have hev : ∀ᶠ x in 𝓝 y, f x - f' x = f y - f' y :=
    hc.preimage_mem_nhds ((isOpen_discrete {f y - f' y}).mem_nhds rfl)
  obtain ⟨N, hNsub, hN, hyN⟩ := _root_.mem_nhds_iff.1
    (Filter.inter_mem hev (hO.mem_nhds ⟨⟨hyV, hyV'⟩, hyA⟩))
  have key : ∀ O : Set X, IsOpen O → y ∈ closure O → ∀ e : ℤ,
      (∀ x ∈ O, K.indicator (fun _ => (1 : ℤ)) x = e) → (k' - k) * e = f y - f' y := by
    intro O hOo hyO e he
    obtain ⟨x, hxN, hxO⟩ := mem_closure_iff.1 hyO N hN hyN
    obtain ⟨x, ⟨hxN, hxO⟩, hx⟩ := hD.inter_open_nonempty _ (hN.inter hOo) ⟨x, hxN, hxO⟩
    obtain ⟨hxe, ⟨hxV, hxV'⟩, -⟩ := hNsub hxN
    have e1 := h x ⟨hxV, hx⟩
    have e2 := h' x ⟨hxV', hx⟩
    rw [he x hxO] at e1 e2
    rw [← show f x - f' x = f y - f' y from hxe, ← e1, ← e2]
    ring
  have h1 := key _ isOpen_interior (hC hyC) 1 fun x hx => indicator_of_mem (interior_subset hx) _
  have h0 := key _ hK.isOpen_compl (hC' hyC) 0 fun x hx => indicator_of_notMem hx _
  omega

/-- **Trading a cut against the indicator of a region.**  A function split along `A` and
`R ∪ C` differs off the three sets by a multiple of the indicator from one split along `A` and
`R`, when the cut `C` is a frontier part of the region and the rest of the frontier lies in
`R`. -/
theorem exists_isSplit_sub_indicator {c : X → ℝ} (hA : IsClosed A) (hR : IsClosed R)
    (hC : Isotopy.IsCutFunction C c) (hconn : IsConnected C) (hRC : Disjoint R C)
    (hK : IsClosed K) (hfr : frontier K ⊆ R ∪ C) (hin : C ⊆ closure (interior K))
    (hout : C ⊆ closure Kᶜ) (hcurve : ∀ q ∈ C, ∀ N ∈ 𝓝 q, ∃ y ∈ N ∩ C, y ∉ A)
    (hD : Dense (A ∪ (R ∪ C))ᶜ) (hφ : IsSplit A (R ∪ C) φ) :
    ∃ (k : ℤ) (ψ : X → ℤ), IsSplit A R ψ ∧
      ∀ x ∉ A ∪ (R ∪ C), ψ x = φ x - k * K.indicator (fun _ => (1 : ℤ)) x := by
  classical
  set χ : X → ℤ := K.indicator fun _ => (1 : ℤ) with hχ
  choose m V f hV hqV hf hfV using fun q : C =>
    exists_multiple_at hR hC hRC hK hfr hin hout hφ q.2
  obtain ⟨q₀, hq₀⟩ := hconn.nonempty
  have hm : ∀ q : C, m q = m ⟨q₀, hq₀⟩ := by
    have : PreconnectedSpace C := isPreconnected_iff_preconnectedSpace.1 hconn.isPreconnected
    refine fun q => PreconnectedSpace.constant inferInstance ?_
    refine continuous_iff_continuousAt.2 fun p => ?_
    refine (continuousAt_const (y := m p)).congr ?_
    filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
      ((hV p).mem_nhds (hqV p))] with p' hp'
    exact multiple_unique hin hout hK hA hcurve hD p'.2 (hV p) hp' (hf p) (hfV p) (hV p')
      (hqV p') (hf p') (hfV p')
  set k := m ⟨q₀, hq₀⟩
  let ψ : X → ℤ := fun x => if hx : x ∈ C then f ⟨x, hx⟩ x else φ x - k * χ x
  refine ⟨k, ψ, fun q => ?_, fun x hx => dif_neg fun h => hx (Or.inr (Or.inr h))⟩
  by_cases hq : q ∈ C
  · refine ⟨V ⟨q, hq⟩ ∩ Rᶜ, (hV _).inter hR.isOpen_compl,
      ⟨hqV _, fun h => Set.disjoint_left.1 hRC h hq⟩, f ⟨q, hq⟩, 0,
      (hf _).mono fun x hx => ⟨hx.1.1, hx.2⟩, continuousOn_const, fun x hx => ?_⟩
    obtain ⟨⟨hxV, hxR⟩, hx⟩ := hx
    simp only [Pi.zero_apply, add_zero, ψ]
    split_ifs with hxC
    · have hxA : x ∉ A := fun h => hx (Or.inl h)
      refine eq_of_continuousAt_of_mem_closure
        ((hf ⟨x, hxC⟩).continuousAt (((hV _).sdiff hA).mem_nhds ⟨hqV ⟨x, hxC⟩, hxA⟩))
        ((hf ⟨q, hq⟩).continuousAt (((hV _).sdiff hA).mem_nhds ⟨hxV, hxA⟩)) (hD x) ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
        (Filter.inter_mem ((hV _).mem_nhds (hqV ⟨x, hxC⟩)) ((hV _).mem_nhds hxV))] with y hy hyV
      rw [← hfV _ y ⟨hyV.1, hy⟩, ← hfV _ y ⟨hyV.2, hy⟩, hm ⟨x, hxC⟩, hm ⟨q, hq⟩]
    · rw [← hfV _ x ⟨hxV, fun h => h.elim (fun h => hx (Or.inl h))
        fun h => h.elim hxR hxC⟩, hm]
  · obtain ⟨U, hU, hqU, F, G, hF, hG, hFG⟩ := hφ q
    refine ⟨U ∩ Cᶜ, hU.inter hC.isClosed.isOpen_compl, ⟨hqU, hq⟩, F,
      fun x => G x - k * χ x, hF.mono fun x hx => ⟨hx.1.1, hx.2⟩, fun x hx => ?_, fun x hx => ?_⟩
    · have hxRC : x ∉ R ∪ C := fun h => h.elim hx.2 hx.1.2
      exact ((hG x ⟨hx.1.1, hxRC⟩).mono fun y hy =>
        ⟨hy.1.1, fun h => h.elim hy.2 hy.1.2⟩).sub (continuousWithinAt_const.mul
          (continuousAt_indicator_of_notMem_frontier hK fun h => hxRC (hfr h)).continuousWithinAt)
    · simp only [ψ, dif_neg hx.1.2]
      rw [hFG x ⟨hx.1.1, fun h => h.elim (fun h => hx.2 (Or.inl h))
        fun h => h.elim (fun h => hx.2 (Or.inr h)) hx.1.2⟩]
      ring

end FloerAnalysis.BP
