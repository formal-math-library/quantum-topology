import Canon.Lemmas.Braid.BraidedClosure
import Canon.Lemmas.Braid.ClosedBraid.Stabilisation
import Canon.Lemmas.Knot.Braided
import Canon.Lemmas.PLMarkov.Assembly

/-!
# The braid of a braided link is a closure braid

A smooth link that is braided about the vertical axis is a closure of its own holonomy
(`Braid.IsBraided.isClosure_of_isHolonomyOf`): the link is isotopic to a closed braid of some
word, the holonomy of that closed braid is the braid of the word, and by Markov's theorem for
links that wind around the axis (`Braid.IsBraided.markovEquiv_of_isotopic`) the two holonomies
are Markov equivalent, so they have the same closures.

The same holds for polygonal links. The straight deformation of a realisation of a positive
embedded polygonal link into a smooth link near it consists of winding systems of curves
(`Knot.Realises.exists_isWinding_segment`), so the braid of the polygonal link is Markov
equivalent to the holonomy of the smooth link, and every link in the isotopy class of the
realisation is a closure of the braid of the polygonal link
(`Knot.Realises.isClosure_of_nearIso`).
-/

open scoped Manifold InnerProductSpace

open PolyLink Set

namespace Braid

variable {n : ℕ}

/-- **A braided link is a closure of its holonomy.** A smooth link that is braided about the
vertical axis is a closure of the braid that is the holonomy of its strands over a full turn. -/
theorem IsBraided.isClosure_of_isHolonomyOf {k : ℕ}
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}
    (hK : IsBraided K) {g : BraidGroup (n + 1)} (hg : IsHolonomyOf (fun c => K c) g) :
    IsClosure g K := by
  obtain ⟨N, w, C, hC, hw, hiso⟩ := hK.exists_isClosedBraid_upright_isotopic
  have hcl : IsClosure (BraidGroup.mk N (FreeGroup.mk w)) K := ⟨w, C, rfl, hw, hiso.toLink.symm⟩
  -- a closed braid has at least one strand
  obtain ⟨N, rfl⟩ : ∃ N₀, N = N₀ + 1 := by
    obtain ⟨d, -, e, -, -⟩ := hg
    obtain ⟨f, -, -⟩ := hw
    exact ⟨N - 1, by have := (f (e.symm 0).1).isLt; omega⟩
  exact (MarkovEquiv.isClosure_iff
    (hK.markovEquiv_of_isotopic hC hg hw.isHolonomyOf hiso.toLink)).2 hcl

end Braid

namespace Knot.Realises

open Braid

variable {n : ℕ} {P : PolyLink n} {B : Fin n → Set ℝ} {γ : ℝ} {q : Fin n → ℝ → R3}

/-- **The straight deformation of a braided polygonal link into a smooth link near it stays
winding.** Let `q` be a realisation of an embedded polygonal link all of whose edges run
counterclockwise about the vertical axis. Then all the convex combinations of `q` and of any
smooth link close enough to `q`, moving in its directions, wind around the axis. -/
theorem exists_isWinding_segment (h : Realises P B γ q) (hP : P.Embedded)
    (hpos : ∀ e ∈ P.edges, 0 < cross2 e.1 e.2) :
    ∃ ρ, 0 < ρ ∧ ∃ ε, 0 < ε ∧ ∀ L : Link 𝓘(ℝ, R3) R3 n, IsNear q ρ ε L →
      ∀ u ∈ Icc (0 : ℝ) 1, IsWinding fun i t => (1 - u) • q i t + u • L i t := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨1, one_pos, 1, one_pos, fun L _ u _ =>
      ⟨fun c => c.elim0, fun c => c.elim0, fun c => c.elim0, fun c => c.elim0⟩⟩
  have hγ : 0 < γ := h.pos ⟨0, hn⟩
  have hinj := h.injective hP
  have hloc : ∀ i, LocDir (q i) (γ / 2) := fun i =>
    (h.pl i).locDir hγ h.lt_pi fun s t hst => (hinj i i s t hst).2
  obtain ⟨c, hc0, hfar⟩ := exists_farSep (K := Unit) (fun _ => q)
    (fun i => (h.continuous i).comp continuous_snd) (fun _ => h.periodic) (fun _ => hinj)
    (show 0 < γ / 4 by linarith)
  obtain ⟨ρ₁, hρ₁, ε₁, hε₁, HK⟩ := h.exists_monoRate_quarterTurn hpos
  refine ⟨min (ρ₁ / 2) (γ / 8), lt_min (by linarith) (by linarith), min ε₁ (c / 3),
    lt_min hε₁ (by linarith), fun L hL u hu => ?_⟩
  set ρ := min (ρ₁ / 2) (γ / 8) with hρdef
  have hρρ₁ : ρ ≤ ρ₁ / 2 := min_le_left _ _
  have hργ : ρ ≤ γ / 8 := min_le_right _ _
  have hρ0 : 0 < ρ := lt_min (by linarith) (by linarith)
  have hdiff : ∀ i, Differentiable ℝ (L i) := fun i => (L.contDiff i).differentiable (by simp)
  have hclose : ∀ i t, ‖(1 - u) • q i t + u • L i t - q i t‖ ≤ min ε₁ (c / 3) := by
    intro i t
    have e : (1 - u) • q i t + u • L i t - q i t = u • (L i t - q i t) := by module
    rw [e, norm_smul, Real.norm_of_nonneg hu.1]
    calc u * ‖L i t - q i t‖ ≤ 1 * ‖L i t - q i t‖ :=
          mul_le_mul_of_nonneg_right hu.2 (norm_nonneg _)
      _ ≤ min ε₁ (c / 3) := by rw [one_mul]; exact hL.1 i t
  -- a convex combination advances in every direction in which both curves advance
  have hadv : ∀ (i : Fin n) (w : R3) (m s t : ℝ), 0 < m → s < t →
      m * (t - s) ≤ ⟪q i t - q i s, w⟫_ℝ → (∀ τ ∈ Icc s t, 0 < ⟪deriv (L i) τ, w⟫_ℝ) →
      0 < ⟪((1 - u) • q i t + u • L i t) - ((1 - u) • q i s + u • L i s), w⟫_ℝ := by
    intro i w m s t hm hst hq hd
    have hLw : 0 < ⟪L i t - L i s, w⟫_ℝ := by
      rw [inner_sub_left]
      linarith [inner_lt_inner_of_deriv_pos (hdiff i) hst hd]
    have e : ((1 - u) • q i t + u • L i t) - ((1 - u) • q i s + u • L i s) =
        (1 - u) • (q i t - q i s) + u • (L i t - L i s) := by module
    rw [e, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have h1 : 0 < m * (t - s) := mul_pos hm (sub_pos.2 hst)
    rcases hu.1.eq_or_lt with hu0 | hu0
    · rw [← hu0]
      linarith
    · have h2 : 0 ≤ (1 - u) * ⟪q i t - q i s, w⟫_ℝ :=
        mul_nonneg (sub_nonneg.2 hu.2) (by linarith)
      have h3 : 0 < u * ⟪L i t - L i s, w⟫_ℝ := mul_pos hu0 hLw
      linarith
  refine ⟨fun i => ?_, fun i t => ?_, fun i t => ?_, ?_⟩
  · exact ((h.continuous i).const_smul (1 - u)).add ((L.contDiff i).continuous.const_smul u)
  · show (1 - u) • q i (t + 2 * Real.pi) + u • L i (t + 2 * Real.pi) = _
    rw [h.periodic i t, L.periodic i t]
  · -- chords turn counterclockwise
    set X : R3 := (1 - u) • q i t + u • L i t with hX
    obtain ⟨μ, hμ, hmono⟩ := HK i t X ((hclose i t).trans (min_le_left _ _))
    refine ⟨ρ, hρ0, fun s hts hs => ?_⟩
    have key := hadv i (quarterTurn X) μ t s hμ hts
      (hmono t s (by linarith) hts.le (by linarith))
      (fun τ hτ => hL.2 i τ (quarterTurn X) μ hμ
        (hmono.mono (by linarith [hτ.1]) (by linarith [hτ.2])))
    rw [inner_sub_left, inner_quarterTurn, inner_quarterTurn] at key
    simp only at key ⊢
    linarith [mul_comm (X 0) (X 1)]
  · -- the curves are simple and disjoint
    refine eq_of_farSep_of_close (hfar ()) (fun i t => ?_)
      (fun i t => lt_of_le_of_lt ((hclose i t).trans (min_le_right _ _)) (by linarith)) ?_
    · show (1 - u) • q i (t + 2 * Real.pi) + u • L i (t + 2 * Real.pi) = _
      rw [h.periodic i t, L.periodic i t]
    · intro i s t hst ht
      obtain ⟨w, m, hm, hmono⟩ := hloc i (s - ρ)
      have key := hadv i w m s t hm hst (hmono s t (by linarith) hst.le (by linarith))
        (fun τ hτ => hL.2 i τ w m hm
          (hmono.mono (by linarith [hτ.1]) (by linarith [hτ.2])))
      intro heq
      rw [heq, sub_self, inner_zero_left] at key
      exact lt_irrefl _ key

/-- **A link in the isotopy class of a braided polygonal link is a closure of its braid.** Let
`q` be a realisation of an embedded polygonal link `P` all of whose edges run counterclockwise
about the vertical axis, and let `x` be the braid of `P`. Then every link that is the isotopy
class of `q` is a closure of `x`. -/
theorem isClosure_of_nearIso (h : Realises P B γ q) (hP : P.Embedded)
    (hpos : ∀ e ∈ P.edges, 0 < cross2 e.1 e.2) {x : Σ N, BraidGroup N} (hx : Braids P x)
    {L : Link 𝓘(ℝ, R3) R3 n} (hL : NearIso q L) : IsClosure x.2 L := by
  have hn : 0 < n := hx.pos
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨ρ₁, hρ₁, ε₁, hε₁, hiso⟩ := hL
  obtain ⟨ρ₂, hρ₂, ε₂, hε₂, hang⟩ := h.exists_pos_angular hpos
  obtain ⟨ρ₃, hρ₃, ε₃, hε₃, hwind⟩ := h.exists_isWinding_segment hP hpos
  have hinj := h.injective hP
  have hγ : 0 < γ := h.pos ⟨0, hn⟩
  -- a smooth link near the polygonal link
  obtain ⟨L', hL'⟩ := Link.exists_isNear (fun i => h.continuous i) h.periodic (half_pos hγ)
    hinj (fun i => (h.pl i).locDir hγ h.lt_pi fun s t hst => (hinj i i s t hst).2)
    (lt_min (lt_min hρ₁ hρ₂) hρ₃) (lt_min (lt_min hε₁ hε₂) hε₃)
  have hbr : IsBraided L' := hang L'
    (hL'.mono ((min_le_left _ _).trans (min_le_right _ _))
      ((min_le_left _ _).trans (min_le_right _ _)))
  have hw := hwind L' (hL'.mono (min_le_right _ _) (min_le_right _ _))
  have hw0 : IsWinding q := by
    have := hw 0 ⟨le_rfl, zero_le_one⟩
    simpa using this
  have hw1 : IsWinding fun i => L' i := by
    have := hw 1 ⟨zero_le_one, le_rfl⟩
    simpa using this
  obtain ⟨m, g, hg⟩ := hw0.exists_isHolonomyOf
  obtain ⟨m', g', hg'⟩ := hw1.exists_isHolonomyOf
  obtain rfl : x = ⟨m + 1, g⟩ := hx.unique (hg.braids hw0 h.iUnion_range)
  have hcont : ∀ i, Continuous fun p : ℝ × ℝ => (1 - p.1) • q i p.2 + p.1 • L' i p.2 := fun i =>
    ((continuous_const.sub continuous_fst).smul ((h.continuous i).comp continuous_snd)).add
      (continuous_fst.smul ((L'.contDiff i).continuous.comp continuous_snd))
  have hME : MarkovEquiv ⟨m + 1, g⟩ ⟨m' + 1, g'⟩ :=
    IsHolonomyOf.markovEquiv_of_family (Γ := fun u i t => (1 - u) • q i t + u • L' i t) hcont hw
      (by simpa using hg) (by simpa using hg')
  exact ((MarkovEquiv.isClosure_iff hME).2 (hbr.isClosure_of_isHolonomyOf hg')).of_isotopic
    (hiso L' (hL'.mono ((min_le_left _ _).trans (min_le_left _ _))
      ((min_le_left _ _).trans (min_le_left _ _))))

end Knot.Realises
