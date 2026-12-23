/-
Υ follows integral lines.
-/
import Canon.Analysis.PiecewiseLinearInterval
import Canon.Lemmas.Analysis.PiecewiseLinearLattice
import Canon.Lemmas.Grid.PresentationExists
import Canon.Lemmas.Grid.TauFunction
import Canon.Lemmas.Grid.UnitIteration
import Canon.Lemmas.Grid.UnitLevelClass
import Canon.Lemmas.Grid.UnitMirror

/-!
# The integral lattice of Υ

With all variables of a grid diagram equal to one the least level of a class is the level
`t / 2 A - M / 2` of one of the finitely many states.  So, given the agreement, `Υ` follows
finitely many lines with integral slopes and offsets and is an integral combination of lines and
kinks.

## Main results

* `Grid.Diagram.exists_continuous_isLeast_hasLevelClass`,
  `Grid.Diagram.exists_eq_of_isLeast_hasLevelClass`: the least weight of a class.
* `KnotFloer.mem_range_kinkSum_of_agreement`: the lattice.
-/

open scoped Manifold
open Metric Homology PiecewiseLinearLattice

namespace Grid.Diagram

/-- Level classes are classes with all variables equal to one. -/
private theorem hasLevelClass_iff_univ {m : ℕ} (G : Diagram (m + 2))
    (hG : ∀ i j, G.comp i = G.comp j) (μ : Fin (m + 2)) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 2)
    (r : ℝ) : G.HasLevelClass μ t r ↔ HasClassBelowLevel (G.unitDiff Finset.univ)
      (G.weightLevel t Finset.univ) (r + min 0 (((m : ℝ) + 1) * ((1 - t) / 2))) := by
  rw [G.hasClassBelowLevel_univ_iff ht
    (G.differential_comp_differential_of_two_eq_zero (ZMod 2) (by decide) _) hG μ,
    G.hasLevelClass_iff_hasClassBelowLevel μ t r]
  push_cast
  rw [show (m : ℝ) + 2 - 1 = (m : ℝ) + 1 by ring, add_sub_cancel_right]

/-- A cycle that does not bound has a state. -/
private theorem support_repr_nonempty {m : ℕ} (G : Diagram (m + 2))
    {v : UnitChains (m + 2) Finset.univ}
    (hn : v ∉ LinearMap.range (G.unitDiff Finset.univ)) :
    ((unitBasis (m + 2)).repr v).support.Nonempty := by
  rw [Finsupp.support_nonempty_iff]
  intro h
  rw [LinearEquiv.map_eq_zero_iff] at h
  exact hn (h ▸ zero_mem _)

/-- **The least weights of the classes exist and depend continuously on `t`**, as soon as there
is a class. -/
theorem exists_continuous_isLeast_hasLevelClass {m : ℕ} (G : Diagram (m + 2))
    (hG : ∀ i j, G.comp i = G.comp j) (μ : Fin (m + 2))
    (hne : ∃ t ∈ Set.Icc (0 : ℝ) 2, ∃ s, G.HasLevelClass μ t s) :
    ∃ ν : ℝ → ℝ, Continuous ν ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 2, IsLeast {s | G.HasLevelClass μ t s} (ν t) := by
  classical
  have : Finite (UnitChains (m + 2) Finset.univ) :=
    Finite.of_equiv _ (Finsupp.equivFunOnFinite.symm.trans (unitBasis (m + 2)).repr.toEquiv.symm)
  set C := (Set.toFinite {v | G.unitDiff Finset.univ v = 0 ∧
    v ∉ LinearMap.range (G.unitDiff Finset.univ)}).toFinset
  have hC : C.Nonempty := by
    obtain ⟨t, ht, s, hs⟩ := hne
    obtain ⟨v, -, hdv, hn⟩ := (G.hasLevelClass_iff_univ hG μ ht s).1 hs
    exact ⟨v, (Set.Finite.mem_toFinset _).2 ⟨hdv, hn⟩⟩
  -- the height of each cycle, and the least one
  set line : Equiv.Perm (Fin (m + 2)) → ℝ → ℝ :=
    fun x t => t / 2 * (G.totalAlexander x : ℝ) - (G.maslov x : ℝ) / 2
  set top : UnitChains (m + 2) Finset.univ → ℝ → ℝ := fun v t =>
    if hv : ((unitBasis (m + 2)).repr v).support.Nonempty then
      ((unitBasis (m + 2)).repr v).support.sup' hv (fun x => line x t) else 0
  have htop : ∀ v, Continuous (top v) := fun v => by
    by_cases hv : ((unitBasis (m + 2)).repr v).support.Nonempty
    · simp only [top, dif_pos hv]
      exact Continuous.finset_sup'_apply hv fun x _ => by fun_prop
    · simp only [top, dif_neg hv]
      exact continuous_const
  refine ⟨fun t => C.inf' hC (fun v => top v t) - min 0 (((m : ℝ) + 1) * ((1 - t) / 2)),
    (Continuous.finset_inf'_apply hC fun v _ => htop v).sub (by fun_prop), fun t ht => ?_⟩
  constructor
  · obtain ⟨v, hv, hmin⟩ := Finset.exists_mem_eq_inf' hC fun v => top v t
    obtain ⟨hdv, hn⟩ := (Set.Finite.mem_toFinset _).1 hv
    refine (G.hasLevelClass_iff_univ hG μ ht _).2 ⟨v, ?_, hdv, hn⟩
    rw [sub_add_cancel, hmin, mem_weightLevel_univ_iff]
    intro x hx
    simp only [top, dif_pos (G.support_repr_nonempty hn)]
    exact Finset.le_sup' (fun x => line x t) (Finsupp.mem_support_iff.2 hx)
  · intro r hr
    obtain ⟨v, hv, hdv, hn⟩ := (G.hasLevelClass_iff_univ hG μ ht r).1 hr
    rw [mem_weightLevel_univ_iff] at hv
    have h1 : top v t ≤ r + min 0 (((m : ℝ) + 1) * ((1 - t) / 2)) := by
      simp only [top, dif_pos (G.support_repr_nonempty hn)]
      exact Finset.sup'_le _ _ fun x hx => hv x (Finsupp.mem_support_iff.1 hx)
    have h2 := Finset.inf'_le (fun v => top v t)
      (show v ∈ C from (Set.Finite.mem_toFinset _).2 ⟨hdv, hn⟩)
    linarith

/-- **The least weight of a class is on the line of a state**, up to the shift between one
variable equal to one and all of them. -/
theorem exists_eq_of_isLeast_hasLevelClass {m : ℕ} (G : Diagram (m + 2))
    (hG : ∀ i j, G.comp i = G.comp j) (μ : Fin (m + 2)) {t s : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 2)
    (hs : IsLeast {s | G.HasLevelClass μ t s} s) :
    ∃ x, s = t / 2 * (G.totalAlexander x : ℝ) - (G.maslov x : ℝ) / 2 -
      min 0 (((m : ℝ) + 1) * ((1 - t) / 2)) := by
  classical
  have hiff := G.hasLevelClass_iff_univ hG μ ht
  obtain ⟨v, hv, hdv, hn⟩ := (hiff s).1 hs.1
  have hne := G.support_repr_nonempty hn
  obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image _
    (fun x => t / 2 * (G.totalAlexander x : ℝ) - (G.maslov x : ℝ) / 2) hne
  refine ⟨x, le_antisymm (hs.2 ((hiff _).2 ⟨v, ?_, hdv, hn⟩)) ?_⟩
  · rw [sub_add_cancel, mem_weightLevel_univ_iff]
    exact fun y hy => hmax y (Finsupp.mem_support_iff.2 hy)
  · have := (G.mem_weightLevel_univ_iff t _ v).1 hv x (Finsupp.mem_support_iff.1 hx)
    linarith

/-- **The least weights follow finitely many integral lines**: twice their negatives are the
values of one of them at every `t`. -/
theorem exists_lines_of_isLeast_hasLevelClass {m : ℕ} (G : Diagram (m + 2))
    (hG : ∀ i j, G.comp i = G.comp j) (μ : Fin (m + 2)) :
    ∃ L : Finset (ℤ × ℤ), ∀ t ∈ Set.Icc (0 : ℝ) 2, ∀ s, IsLeast {r | G.HasLevelClass μ t r} s →
      ∃ l ∈ L, -2 * s = (l.1 : ℝ) * t + l.2 := by
  classical
  refine ⟨(Finset.univ.image fun x => (-G.totalAlexander x, G.maslov x)) ∪
      Finset.univ.image fun x =>
        (-G.totalAlexander x - ((m : ℤ) + 1), G.maslov x + ((m : ℤ) + 1)), fun t ht s hs => ?_⟩
  obtain ⟨x, hx⟩ := G.exists_eq_of_isLeast_hasLevelClass hG μ ht hs
  rcases le_total t 1 with ht1 | ht1
  · refine ⟨_, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ x)), ?_⟩
    rw [min_eq_left (mul_nonneg (by positivity) (by linarith))] at hx
    push_cast
    linarith
  · refine ⟨_, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ x)), ?_⟩
    rw [min_eq_right (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith))] at hx
    push_cast
    linarith

end Grid.Diagram

namespace KnotFloer

/-- **`Υ` is an integral combination of lines and kinks**, given the agreement. -/
theorem mem_range_kinkSum_of_agreement
    {P : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 →
      (Set.Icc (0 : ℝ) 2 → ℝ) → Prop}
    (h : ∀ (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) {n : ℕ}
      (G : Grid.Diagram n) (μ : Fin n), G.Presents K →
        (∃ f, P K f) ∧ ∀ f, P K f →
          f ∈ piecewiseLinearFunctions 0 2 ∧ f ⟨0, Set.left_mem_Icc.2 zero_le_two⟩ = 0 ∧
            ∀ t : Set.Icc (0 : ℝ) 2, 0 < (t : ℝ) →
              IsLeast {s | G.HasLevelClass μ t s} (-(f t) / 2))
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {f : Set.Icc (0 : ℝ) 2 → ℝ} (hf : P K f) : f ∈ kinkSum.range := by
  classical
  obtain ⟨n, G, -, hG⟩ := Grid.Diagram.exists_presents_of_smooth le_rfl K
  obtain ⟨m, rfl⟩ := hG.exists_add_two
  obtain ⟨hpl, hf0, hfl⟩ := (h K G 0 hG).2 f hf
  obtain ⟨L, hL⟩ := G.exists_lines_of_isLeast_hasLevelClass hG.comp_eq 0
  refine mem_range_kinkSum hpl.1 (insert (0, 0) L) fun t => ?_
  rcases t.2.1.eq_or_lt with ht | ht
  · refine ⟨(0, 0), Finset.mem_insert_self _ _, ?_⟩
    rw [show t = ⟨0, Set.left_mem_Icc.2 zero_le_two⟩ from Subtype.ext ht.symm, hf0]
    simp
  · obtain ⟨l, hl, he⟩ := hL t t.2 _ (hfl t ht)
    exact ⟨l, Finset.mem_insert_of_mem hl, by linarith⟩

end KnotFloer
