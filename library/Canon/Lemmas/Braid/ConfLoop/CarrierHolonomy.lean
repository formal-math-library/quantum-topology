/-
Existence of the holonomy of a path of configurations and of a winding system of curves.
-/
import Canon.Lemmas.Braid.ConfLoop.AngularPath
import Canon.Lemmas.Braid.Stabilisation

/-!
# Existence of holonomies, and holonomies in families

A path of configurations of distinct points of the half-plane has a holonomy
(`Braid.Holonomy`) as soon as it is continuous. Hence a finite system of closed curves that wind
around the vertical axis has a holonomy (`Braid.IsHolonomyOf`), and the holonomies of the two
ends of a continuous family of such systems are braids on the same number of strands that are
conjugate, so Markov equivalent.

## Main results

* `Braid.Holonomy.congr`, `Braid.Holonomy.ne_or_ne`: the holonomy over an interval of angles
  depends only on the configurations at these angles, whose points are distinct.
* `Braid.exists_holonomy`, `Braid.IsWinding.exists_isHolonomyOf`: every continuous path of
  configurations of distinct points, hence every finite nonempty winding system of curves, has
  a holonomy.
* `Braid.IsAngle.winding_eq_of_family`: in a continuous family of winding systems the curves
  keep their winding numbers.
* `Braid.IsHolonomyOf.markovEquiv_of_family`: the holonomies of the two ends of a continuous
  family of winding systems are Markov equivalent.
-/

open Real Set

namespace Braid

variable {m : ℕ}

/-! ### Paths of configurations -/

/-- The holonomy of a path of configurations over an interval of angles depends only on the
configurations at the angles of the interval. -/
theorem Holonomy.congr {r z r' z' : Fin (m + 1) → ℝ → ℝ} {α β : ℝ} {g : BraidGroup (m + 1)}
    (h : Holonomy r z α β g) (hr : ∀ a, ∀ θ ∈ Icc α β, r' a θ = r a θ)
    (hz : ∀ a, ∀ θ ∈ Icc α β, z' a θ = z a θ) : Holonomy r' z' α β g := by
  induction h with
  | @piece α β hαβ hp =>
    have hfr : ∀ θ ∈ Icc α β, (fun a => r' a θ) = fun a => r a θ := fun θ hθ =>
      funext fun a => hr a θ hθ
    have hfz : ∀ θ ∈ Icc α β, (fun a => z' a θ) = fun a => z a θ := fun θ hθ =>
      funext fun a => hz a θ hθ
    have hp' : PatternOn r' z' α β := by
      intro θ hθ θ' hθ'
      rw [hfr θ hθ, hfz θ hθ, hfr θ' hθ', hfz θ' hθ']
      exact hp θ hθ θ' hθ'
    have h1 := Holonomy.piece hαβ hp'
    have hα : α ∈ Icc α β := ⟨le_rfl, hαβ⟩
    have hβ : β ∈ Icc α β := ⟨hαβ, le_rfl⟩
    have heq : transportAt r' z' α β = transportAt r z α β := by
      unfold transportAt
      rw [hfr α hα, hfz α hα, hfr β hβ, hfz β hβ]
    rwa [heq] at h1
  | @trans α β γ g g' h h' ih ih' =>
    exact (ih (fun a θ hθ => hr a θ ⟨hθ.1, hθ.2.trans h'.le⟩)
      (fun a θ hθ => hz a θ ⟨hθ.1, hθ.2.trans h'.le⟩)).trans
      (ih' (fun a θ hθ => hr a θ ⟨h.le.trans hθ.1, hθ.2⟩)
        (fun a θ hθ => hz a θ ⟨h.le.trans hθ.1, hθ.2⟩))

/-- Along a path of configurations that has a holonomy, distinct points are at distinct
places. -/
theorem Holonomy.ne_or_ne {r z : Fin (m + 1) → ℝ → ℝ} {α β : ℝ} {g : BraidGroup (m + 1)}
    (h : Holonomy r z α β g) {θ : ℝ} (hθ : θ ∈ Icc α β) {a b : Fin (m + 1)} (hab : a ≠ b) :
    r a θ ≠ r b θ ∨ z a θ ≠ z b θ := by
  induction h with
  | @piece α β hαβ hp =>
    rcases hp θ hθ θ hθ a b hab with h1 | h1
    · left
      intro h2
      simp only [h2, sub_self, mul_zero, lt_self_iff_false] at h1
    · right
      intro h2
      simp only [h2, sub_self, mul_zero, lt_self_iff_false] at h1
  | @trans α β γ g g' h h' ih ih' =>
    rcases le_total θ β with hle | hle
    · exact ih ⟨hθ.1, hle⟩
    · exact ih' ⟨hle, hθ.2⟩

/-- **Every continuous path of configurations of distinct points has a holonomy** over a full
turn: by compactness the turn can be cut into finitely many pieces with a constant pattern. -/
theorem exists_holonomy {r z : Fin (m + 1) → ℝ → ℝ} (hr : ∀ a, Continuous (r a))
    (hz : ∀ a, Continuous (z a))
    (hinj : ∀ θ ∈ Icc 0 (2 * π), ∀ a b, a ≠ b → r a θ ≠ r b θ ∨ z a θ ≠ z b θ) :
    ∃ g : BraidGroup (m + 1), Holonomy r z 0 (2 * π) g := by
  obtain ⟨δ, hδ, hpat⟩ := exists_pos_samePattern (R := fun _ => r) (Z := fun _ => z)
    (fun a => (hr a).comp continuous_snd) (fun a => (hz a).comp continuous_snd)
    (fun _ _ => hinj)
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hpat' : ∀ θ ∈ Icc 0 (2 * π), ∀ θ' ∈ Icc 0 (2 * π), |θ - θ'| < δ →
      SamePattern (fun a => r a θ) (fun a => z a θ) (fun a => r a θ') (fun a => z a θ') :=
    fun θ hθ θ' hθ' h => hpat 0 h01 0 h01 θ hθ θ' hθ' (by simpa using hδ) h
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * π / δ)
  have hn0 : (0 : ℝ) < n := lt_trans (by positivity) hn
  have hstep : 2 * π / n < δ := by
    rw [div_lt_iff₀ hn0]
    rw [div_lt_iff₀ hδ] at hn
    linarith
  have hmem : ∀ i : ℕ, i ≤ n → 2 * π * i / n ∈ Icc 0 (2 * π) := fun i hi => by
    have : (i : ℝ) ≤ n := Nat.cast_le.2 hi
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ hn0]
    nlinarith [pi_pos]
  have key : ∀ i : ℕ, i ≤ n → ∃ g : BraidGroup (m + 1), Holonomy r z 0 (2 * π * i / n) g := by
    intro i
    induction i with
    | zero =>
      intro _
      have h0 : 2 * π * ((0 : ℕ) : ℝ) / n = 0 := by simp
      rw [h0]
      refine ⟨_, Holonomy.piece le_rfl fun θ hθ θ' hθ' => ?_⟩
      obtain rfl : θ = 0 := le_antisymm hθ.2 hθ.1
      obtain rfl : θ' = 0 := le_antisymm hθ'.2 hθ'.1
      exact hpat' 0 ⟨le_rfl, by positivity⟩ 0 ⟨le_rfl, by positivity⟩ (by simpa using hδ)
    | succ i ih =>
      intro hi
      obtain ⟨g, hg⟩ := ih (Nat.le_of_succ_le hi)
      have h1 := (hmem i (Nat.le_of_succ_le hi)).1
      have h2 := (hmem (i + 1) hi).2
      have hsucc : 2 * π * ((i + 1 : ℕ) : ℝ) / n - 2 * π * (i : ℝ) / n = 2 * π / n := by
        push_cast
        ring
      have hpos : (0 : ℝ) < 2 * π / n := by positivity
      refine ⟨_, hg.trans (Holonomy.piece (by linarith) fun θ hθ θ' hθ' => ?_)⟩
      refine hpat' θ ⟨h1.trans hθ.1, hθ.2.trans h2⟩ θ' ⟨h1.trans hθ'.1, hθ'.2.trans h2⟩ ?_
      rw [abs_lt]
      constructor <;> linarith [hθ.1, hθ.2, hθ'.1, hθ'.2]
  obtain ⟨g, hg⟩ := key n le_rfl
  have hn' : 2 * π * (n : ℝ) / n = 2 * π := by field_simp
  rw [hn'] at hg
  exact ⟨g, hg⟩

/-! ### Winding systems of curves -/

variable {C : Type*}

/-- **A finite nonempty winding system of curves has a holonomy.** -/
theorem IsWinding.exists_isHolonomyOf [Finite C] [Nonempty C]
    {γ : C → ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : IsWinding γ) :
    ∃ (m : ℕ) (g : BraidGroup (m + 1)), IsHolonomyOf γ g := by
  obtain ⟨d, Θ, hΘ⟩ := hγ.exists_isAngle
  have : Nonempty (Σ c, Fin (d c)) := by
    obtain ⟨c⟩ := ‹Nonempty C›
    exact ⟨⟨c, ⟨0, hΘ.winding_pos c⟩⟩⟩
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.card_pos (α := Σ c, Fin (d c))).ne'
  have e : (Σ c, Fin (d c)) ≃ Fin (m + 1) := by
    have e0 := Finite.equivFin (Σ c, Fin (d c))
    rw [hm] at e0
    exact e0
  obtain ⟨g, hg⟩ := exists_holonomy (m := m)
    (r := fun a => strandRadius γ d Θ (e.symm a)) (z := fun a => strandHeight γ d Θ (e.symm a))
    (fun a => hΘ.continuous_strandRadius hγ.continuous _)
    (fun a => hΘ.continuous_strandHeight hγ.continuous _)
    (fun θ _ a b hab => by
      by_contra hcon
      rw [not_or, not_not, not_not] at hcon
      exact hab (e.symm.injective (hΘ.strand_injective hγ.injective θ hcon.1 hcon.2)))
  exact ⟨m, g, d, Θ, e, hΘ, hg⟩

/-- **The winding numbers are constant in a family.** In a continuous family of winding systems
every curve winds around the axis as often at the end of the family as at its beginning. -/
theorem IsAngle.winding_eq_of_family {Γ : ℝ → C → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hΓ : ∀ c, Continuous fun p : ℝ × ℝ => Γ p.1 c p.2)
    (hw : ∀ u ∈ Icc (0 : ℝ) 1, IsWinding (Γ u))
    {d d' : C → ℕ} {Θ Θ' : C → ℝ → ℝ} (hΘ : IsAngle (Γ 0) d Θ) (hΘ' : IsAngle (Γ 1) d' Θ') :
    d = d' := by
  set κ : ℝ → ℝ := fun u => max 0 (min u 1) with hκdef
  have hκ : Continuous κ := continuous_const.max (continuous_id.min continuous_const)
  have hκmem : ∀ u, κ u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have hκ0 : κ 0 = 0 := by simp [hκdef]
  have hκ1 : κ 1 = 1 := by simp [hκdef]
  obtain ⟨n, Φ, -, hΦ⟩ := exists_isAngle_family (Γ := fun u => Γ (κ u))
    (fun c => (hΓ c).comp ((hκ.comp continuous_fst).prodMk continuous_snd))
    (fun u => hw _ (hκmem u))
  have h0 : IsAngle (Γ 0) n fun c => Φ c 0 := by
    have := hΦ 0
    rwa [hκ0] at this
  have h1 : IsAngle (Γ 1) n fun c => Φ c 1 := by
    have := hΦ 1
    rwa [hκ1] at this
  exact (hΘ.winding_unique h0).trans (h1.winding_unique hΘ')

/-- **The holonomies of the two ends of a continuous family of winding systems are Markov
equivalent**: they have the same number of strands and are conjugate. -/
theorem IsHolonomyOf.markovEquiv_of_family {m m' : ℕ} {Γ : ℝ → C → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hΓ : ∀ c, Continuous fun p : ℝ × ℝ => Γ p.1 c p.2)
    (hw : ∀ u ∈ Icc (0 : ℝ) 1, IsWinding (Γ u)) {g : BraidGroup (m + 1)}
    {g' : BraidGroup (m' + 1)} (hg : IsHolonomyOf (Γ 0) g) (hg' : IsHolonomyOf (Γ 1) g') :
    MarkovEquiv ⟨m + 1, g⟩ ⟨m' + 1, g'⟩ := by
  obtain ⟨d, Θ, e, hΘ, hg⟩ := hg
  obtain ⟨d', Θ', e', hΘ', hg'⟩ := hg'
  obtain rfl : d = d' := hΘ.winding_eq_of_family hΓ hw hΘ'
  obtain rfl : m = m' := by
    have h1 := Fin.equiv_iff_eq.1 ⟨e.symm.trans e'⟩
    omega
  have hconj := isConj_of_winding_family hΓ hw hΘ hΘ' e e' hg hg'
  obtain ⟨c, hc⟩ := isConj_iff.1 hconj
  rw [← hc]
  exact MarkovEquiv.of_move (MarkovMove.conj' c g)

end Braid
