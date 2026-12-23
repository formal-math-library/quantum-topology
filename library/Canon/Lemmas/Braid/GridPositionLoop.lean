import Canon.Lemmas.Braid.GridPositionReads
import Canon.Lemmas.Braid.GridPositionCorners
import Canon.Lemmas.Braid.GridPositionUnder
import Canon.Lemmas.Braid.GridPositionOver
import Canon.Lemmas.Braid.GridLoop

/-!
# The rectilinear closed braid of a word: the loop of configurations in grid position

For a word `w` that consists of generators followed by inverses of generators, the radii
`Braid.GridPosition.radius` and the heights `Braid.GridPosition.height` form a loop of
configurations with the monodromy of `w`.  It reads the word `w` over a full turn, and it is in
grid position (`Braid.IsGridLoop`): seen from above it runs along horizontal and vertical lines
only, with the vertical parts above the horizontal ones.

## Main results

* `Braid.GridPosition.readsOn_radius_height`: the loop reads the word.
* `Braid.GridPosition.isConfLoop_radius_height`: it is a loop of configurations.
* `Braid.GridPosition.isGridLoop_radius_height`: it is in grid position.
* `Braid.exists_isGridLoop_readsOn`: for every word that consists of generators followed by
  inverses of generators there is a loop of configurations in grid position that reads it.
-/

open scoped ContDiff

namespace Braid

/-- While a loop reads a word, distinct strands are at distinct points. -/
theorem ReadsOn.pair_ne {A : Type*} {N : ℕ} {r z : A → ℝ → ℝ} :
    ∀ {w : List (Fin (N - 1) × Bool)} {e : A ≃ Fin N} {α β : ℝ}, ReadsOn r z w e α β →
      ∀ θ ∈ Set.Icc α β, ∀ a b, a ≠ b → r a θ ≠ r b θ ∨ z a θ ≠ z b θ
  | [], e, α, β, h, θ, hθ, a, b, hab => by
    rcases lt_or_gt_of_ne (e.injective.ne hab) with h1 | h1
    · exact Or.inl (h.2 θ hθ a b h1).ne'
    · exact Or.inl (h.2 θ hθ b a h1).ne
  | l :: w, e, α, β, h, θ, hθ, a, b, hab => by
    obtain ⟨t, s, hαt, hts, hsβ, hidle, hcross, hrest⟩ := h
    rcases le_or_gt θ t with h1 | h1
    · rcases lt_or_gt_of_ne (e.injective.ne hab) with h2 | h2
      · exact Or.inl (hidle θ ⟨hθ.1, h1⟩ a b h2).ne'
      · exact Or.inl (hidle θ ⟨hθ.1, h1⟩ b a h2).ne
    · rcases le_or_gt θ s with h3 | h3
      · obtain ⟨hc1, hc2⟩ := hcross θ ⟨h1.le, h3⟩
        rcases lt_or_gt_of_ne (e.injective.ne hab) with h2 | h2
        · by_cases h4 : (e a : ℕ) = l.1 ∧ (e b : ℕ) = l.1 + 1
          · have h5 := hc2 a b h4.1 h4.2
            split_ifs at h5
            · exact Or.inr h5.ne
            · exact Or.inr h5.ne'
          · exact Or.inl (hc1 a b h2 h4).ne'
        · by_cases h4 : (e b : ℕ) = l.1 ∧ (e a : ℕ) = l.1 + 1
          · have h5 := hc2 b a h4.1 h4.2
            split_ifs at h5
            · exact Or.inr h5.ne'
            · exact Or.inr h5.ne
          · exact Or.inl (hc1 b a h2 h4).ne
      · exact hrest.pair_ne θ ⟨h3.le, hθ.2⟩ a b hab

namespace GridPosition

variable {n : ℕ} (w : List (Fin (n - 1) × Bool)) {NP : ℕ} {δ : ℝ}

/-- The loop of the radii and heights of the rectilinear closed braid of a word whose first `NP`
letters are generators and whose other letters are inverses of generators reads this word over
a full turn. -/
theorem readsOn_radius_height (hNP : NP ≤ w.length)
    (hw : ∀ (k : ℕ) (hk : k < w.length), (w[k]).2 = decide (k < NP)) (hδ : IsMargin w NP δ) :
    ReadsOn (radius w NP) (height w NP δ) w (Equiv.refl (Fin n)) 0 (2 * Real.pi) := by
  refine readsOn_of_scale w hNP hw (fun θ hθ a b h => radius_lt_of_scale_lt w hNP hθ h)
    (fun k hk hkP x y hx hy θ hθ => ?_) (fun k hk hkM x y hx hy θ hθ => ?_)
  · have h1 := jlo_pos (NP := NP) w hk.le x
    have h2 := jhi_lt_two_pi (NP := NP) (k := k) w x
    have hθ' : θ ∈ Set.Icc 0 (2 * Real.pi) := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    rw [height_eq hδ x hθ', height_eq hδ y hθ']
    exact zfun_lt_of_inward hδ hk hkP hx hy hθ
  · have h1 := jlo_pos (NP := NP) w hk.le y
    have h2 := jhi_lt_two_pi (NP := NP) (k := k) w y
    have hθ' : θ ∈ Set.Icc 0 (2 * Real.pi) := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    rw [height_eq hδ x hθ', height_eq hδ y hθ']
    exact zfun_lt_of_outward hNP hδ hk hkM hx hy hθ

/-- The radii and heights of the rectilinear closed braid of a word form a loop of
configurations with the monodromy of the word. -/
theorem isConfLoop_radius_height (hNP : NP ≤ w.length)
    (hw : ∀ (k : ℕ) (hk : k < w.length), (w[k]).2 = decide (k < NP)) (hδ : IsMargin w NP δ) :
    IsConfLoop (strandPerm w) (radius w NP) (height w NP δ) where
  contDiff_r := contDiff_radius w hNP
  contDiff_z := contDiff_height hδ
  pos := radius_pos w hNP
  inj := by
    have hread := readsOn_radius_height w hNP hw hδ
    have key := forall_of_forall_Ico (π := strandPerm w)
      (P := fun a b θ => ¬(radius w NP a θ = radius w NP b θ ∧
        height w NP δ a θ = height w NP δ b θ))
      (fun a b θ => by
        rw [radius_add_two_pi, radius_add_two_pi, height_add_two_pi, height_add_two_pi])
      (fun θ hθ a b hab => by
        rcases hread.pair_ne θ ⟨hθ.1, hθ.2.le⟩ a b hab with h | h
        · exact fun h' => h h'.1
        · exact fun h' => h h'.2)
    intro θ a b h1 h2
    by_contra hab
    exact key θ a b hab ⟨h1, h2⟩
  shift_r := radius_add_two_pi w
  shift_z := height_add_two_pi w NP δ

/-- The loop of the radii and heights of the rectilinear closed braid of a word is in grid
position. -/
theorem isGridLoop_radius_height (hNP : NP ≤ w.length) (hδ : IsMargin w NP δ) :
    IsGridLoop (strandPerm w) (radius w NP) (height w NP δ) (w.length + 3) (ulo w NP)
      (uhi w NP) (row w NP) (col w NP) where
  pos := by omega
  lo_pos := ulo_zero_pos w hNP
  lo_lt_hi := fun a _ hu => ulo_lt_uhi w hNP a hu
  hi_lt_lo := fun a _ hu => uhi_lt_ulo_succ w hNP a hu
  hi_lt := uhi_last_lt w
  col_inj := fun _ _ _ _ hu hu' h => col_inj w hNP hu hu' h
  row_inj := fun _ _ _ _ hu hu' h => row_inj w hNP hu hu' h
  corner_lo := fun a _ hu => corner_lo w hNP hδ a hu
  corner_hi := fun a _ hu => corner_hi w hNP hδ a hu
  corner_last := corner_last w hNP hδ
  under := fun a _ hu _ hθ => under w hNP hδ a hu hθ
  under_last := fun a _ hθ => under_last w hNP hδ a hθ
  over := fun a _ hu _ hθ => over w hNP hδ a hu hθ
  over_first := fun a _ hθ => over_first w hNP hδ a hθ
  over_last := fun a _ hθ => over_last w hNP hδ a hθ

end GridPosition

open GridPosition in
/-- **Every word that consists of generators followed by inverses of generators is read by a
loop of configurations in grid position**, whose monodromy is the permutation of the word: the
rectilinear closed braid of the word. -/
theorem exists_isGridLoop_readsOn (n : ℕ) (ps ms : List (Fin (n - 1))) :
    ∃ (r z : Fin n → ℝ → ℝ) (M : ℕ) (lo hi row col : Fin n → ℕ → ℝ),
      IsConfLoop (strandPerm (ps.map (fun i => (i, true)) ++ ms.map (fun i => (i, false)))) r z ∧
      ReadsOn r z (ps.map (fun i => (i, true)) ++ ms.map (fun i => (i, false)))
        (Equiv.refl (Fin n)) 0 (2 * Real.pi) ∧
      IsGridLoop (strandPerm (ps.map (fun i => (i, true)) ++ ms.map (fun i => (i, false))))
        r z M lo hi row col := by
  set w : List (Fin (n - 1) × Bool) :=
    ps.map (fun i => (i, true)) ++ ms.map (fun i => (i, false)) with hw
  have hNP : ps.length ≤ w.length := by simp [hw]
  have hsign : ∀ (k : ℕ) (hk : k < w.length), (w[k]).2 = decide (k < ps.length) := by
    intro k hk
    by_cases h : k < ps.length
    · simp [hw, h]
    · simp [hw, List.getElem_append, h]
  obtain ⟨δ, hδ⟩ := exists_isMargin w hNP
  exact ⟨radius w ps.length, height w ps.length δ, w.length + 3, ulo w ps.length,
    uhi w ps.length, GridPosition.row w ps.length, GridPosition.col w ps.length,
    isConfLoop_radius_height w hNP hsign hδ, readsOn_radius_height w hNP hsign hδ,
    isGridLoop_radius_height w hNP hδ⟩

end Braid
