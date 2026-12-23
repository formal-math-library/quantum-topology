/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CircleCore.Geometry.Over
import Canon.Lemmas.HigherFusion.GappedBoundary.PlanarCuts

/-!
# Sheets over a surface and over its parts

A sheet over a planar surface is also a sheet over the part of this surface between some of its
levels and some of its lines.

## Main definitions

* `AdditionalLemmas.CircleCore.plate`: a square round the bounding circle.
* `AdditionalLemmas.CircleCore.Site.ofSides`: pits between lines.

## Main results

* `AdditionalLemmas.CircleCore.Stack.exists_over`: sheets over surfaces exist.
* `AdditionalLemmas.CircleCore.Stack.isPart_over`: parts of sheets over surfaces.
-/

open CategoryTheory HigherBord HigherCat HigherCat.NUpleSimplicialSpace HigherFusion Set Simplicial
open scoped ContDiff Topology

noncomputable section

namespace AdditionalLemmas.CircleCore

/-- The square round the bounding circle with a margin. -/
def plate : Set (ℝ × ℝ) := Icc (-1 / 5) (1 / 5) ×ˢ Icc (3 / 10) (7 / 10)

theorem isCompact_plate : IsCompact plate := isCompact_Icc.prod isCompact_Icc

theorem abs_le_of_mem_plate {q : ℝ × ℝ} (hq : q ∈ plate) : |q.1| ≤ 1 / 4 :=
  abs_le.2 ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩

theorem mem_Ioo_of_mem_plate {q : ℝ × ℝ} (hq : q ∈ plate) : q.2 ∈ Ioo (1 / 4) (3 / 4) :=
  ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩

theorem mem_interior_plate {q : ℝ × ℝ} (hq : circleHeight q < 5 / 4) : q ∈ interior plate := by
  rw [plate, interior_prod_eq, interior_Icc, interior_Icc]
  unfold circleHeight at hq
  have h₁ := abs_lt_of_sq_lt_sq (show q.1 ^ 2 < (1 / 5) ^ 2 by nlinarith [sq_nonneg (q.2 - 1 / 2)])
    (by norm_num)
  have h₂ := abs_lt_of_sq_lt_sq (show (q.2 - 1 / 2) ^ 2 < (1 / 5) ^ 2 by
    nlinarith [sq_nonneg q.1]) (by norm_num)
  rw [abs_lt] at h₁ h₂
  exact ⟨⟨by linarith [h₁.1], h₁.2⟩, by linarith [h₂.1], by linarith [h₂.2]⟩

variable {a a' b b' : ℕ}

/-- **Pits between lines** on the ground `P`: a line with `side = 0` runs before a pit, one with
`side = 1` after it. -/
def Site.ofSides {ι : Type} [Finite ι] (Q : ι → Set (ℝ × ℝ)) (side : ι → Fin (a + 1) →o Fin 2)
    (hQ : ∀ i, IsCompact (Q i)) (P : Icc (⋃ i, Q i) plate) : Site a where
  pit := ⋃ i, Q i
  ground := P
  left j := ⋃ i ∈ {i | side i j = 1}, Q i
  right j := ⋃ i ∈ {i | side i j = 0}, Q i
  R := 1
  isCompact := isCompact_iUnion hQ
  subset := P.2.1
  bounded := ⟨1 / 4, by norm_num, by norm_num, fun _ hq => abs_le_of_mem_plate (P.2.2 hq)⟩
  left_or_right j q hq := by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hq
    obtain h | h : side i j = 0 ∨ side i j = 1 := by
      generalize side i j = s
      fin_cases s <;> simp
    · exact .inr (mem_biUnion (show i ∈ {i | side i j = 0} from h) hi)
    · exact .inl (mem_biUnion (show i ∈ {i | side i j = 1} from h) hi)

namespace Stack

variable {Z : Stack b} {X : Site a}

/-- The surface is above its levels outside the interior of `P`. -/
def IsInside (Z : Stack b) (P : Set (ℝ × ℝ)) : Prop :=
  ∀ q, Z.M q ≤ Z.c (Fin.last b) + 1 → q ∈ interior P

/-- **Sheets over surfaces exist**, with any large slope. -/
theorem exists_over {d : Fin (a + 1) → ℝ × ℝ} (hd : X.IsBetween d) (hZ : Z.IsInside X.pit) :
    ∃ u C, (Z.over X).IsSurface (cuts d (Fin.snoc Z.c C), u) := by
  have h : IsCompact {q | Z.M q ≤ Z.c (Fin.last b) + 1} :=
    X.isCompact.of_isClosed_subset (isClosed_le Z.contDiff.continuous continuous_const)
      fun q hq => interior_subset (hZ q hq)
  obtain ⟨K, hK, hK', hK''⟩ := exists_compact_between h isOpen_interior hZ
  obtain ⟨r, u, -, hu⟩ := (eventually_exists_over (Z := Z) hd hK.isClosed hK''
    fun q _ hq => hK' hq).exists
  exact ⟨u, _, hu⟩

variable (Z X) in
/-- The surface `Z'` with the pits `X'` is the part of `Z` with the pits `X` between some of its
lines and some of its levels: `g` selects them. Where `X'` has other pits than `X` the sheet is
plain, and the pits that are left out lie before the first line or after the last one. -/
structure IsPart (g : ∀ i, Fin (steps a' (b' + 1) i + 1) →o Fin (steps a (b + 1) i + 1))
    (β : Fin (b' + 1) → Fin (b + 1)) (Z' : Stack b') (X' : Site a') : Prop where
  castSucc : ∀ j : Fin (b' + 1), g 1 j.castSucc = (β j).castSucc
  last : g 1 (Fin.last _) = Fin.last (b + 1)
  c_eq : ∀ j, Z'.c j = Z.c (β j)
  agree : Agree (X.pit ∩ X'.pit) Z'.M (Z'.c 0) (Z'.c (Fin.last _) + 1) Z.M
  isInside : Z'.IsInside (X.pit ∩ X'.pit)
  isClosed : IsClosed (X.pit \ X'.pit)
  le : X.R ≤ X'.R
  ground : X'.ground ⊆ X.ground
  left : ∀ j, X'.left j ⊆ X.left (g 0 j)
  right : ∀ j, X'.right j ⊆ X.right (g 0 j)
  left_or_right : ∀ q ∈ X.pit, q ∉ X'.pit → q ∈ X.left (g 0 0) ∨ q ∈ X.right (g 0 (Fin.last _))

/-- **Parts of sheets over surfaces** are sheets over parts of surfaces. -/
theorem IsPart.isPart_over {Z' : Stack b'} {X' : Site a'}
    {g : ∀ i, Fin (steps a' (b' + 1) i + 1) →o Fin (steps a (b + 1) i + 1)}
    {β : Fin (b' + 1) → Fin (b + 1)} (h : Z.IsPart X g β Z' X') :
    (Z.over X).IsPart g (Z'.over X') := by
  obtain ⟨hβ, hβ', hc, hM, hin, hclosed, hR, hg, hleft, hright, -⟩ := h
  have h₁ (j : Fin (b' + 2)) : (Z'.over X').low j ⊆ (Z.over X).low (g 1 j) ∧
      (Z'.over X').high j ⊆ (Z.over X).high (g 1 j) := by
    induction j using Fin.lastCases with
    | last =>
      have e : g 1 (Fin.last (b' + 1)) = Fin.last (b + 1) := hβ'
      rw [e, over_low_last, over_low_last, over_high_last]
      exact ⟨hg, empty_subset _⟩
    | cast j =>
      have e : g 1 j.castSucc = (β j).castSucc := hβ j
      rw [e, over_low_castSucc, over_high_castSucc, over_high_castSucc]
      exact ⟨empty_subset _, hg⟩
  refine
    { isClosed := hclosed
      le := hR
      left_subset := hleft
      right_subset := hright
      low_subset := fun j => (h₁ j).1
      high_subset := fun j => (h₁ j).2
      level := fun c hc' w hw => ?_ }
  have hs := hc'.sheet_eq
  have hA : Agree X.pit Z.M (Z'.c 0) (Z'.c (Fin.last _) + 1) c.2 := by
    have h := hc'.level (Fin.castSucc (n := b + 1) 0)
    rw [over_level_castSucc] at h
    rw [hc, hc]
    exact h.2.mono (Z.mono (Fin.zero_le _)) (by
      rw [← hc, ← hc]
      linarith [Z'.mono (Fin.zero_le (Fin.last b'))]) (add_le_add_left (Z.mono (Fin.le_last _)) 1)
  have hp {q : ℝ × ℝ} (hq : q ∈ X'.pit) (hq' : q ∉ X.pit) :
      w q = (Z.over X).position c.2 - (Z.over X).slope c.2 * q.1 :=
    (hw q hq).trans (hs.2.2.2.1 q hq')
  have hj (j : Fin (b' + 1)) : (c.1 1 (β j).castSucc).1 = Z'.c j := by
    have h := hc'.level (β j).castSucc
    rw [over_level_castSucc] at h
    exact h.1.trans (hc j).symm
  have hin (q) (hq : Z'.M q ≤ Z'.c (Fin.last _) + 1) : q ∈ X.pit ∧ q ∈ interior X'.pit := by
    have h := hin q hq
    rw [interior_inter] at h
    exact ⟨interior_subset h.1, h.2⟩
  have key (j : Fin (b' + 2)) : ((c.1 1 (g 1 j)).1, w) ∈ ((Z'.over X').level j).carrier := by
    induction j using Fin.lastCases with
    | last =>
      have e : g 1 (Fin.last (b' + 1)) = Fin.last (b + 1) := hβ'
      rw [e, over_level_last]
      intro q hq
      by_cases hq' : q ∈ X.pit
      · have h := hc'.level (Fin.last (b + 1))
        rw [over_level_last] at h
        exact (hw q hq).trans_lt (h q hq')
      · refine (hp hq hq').trans_lt ((hs.2.2.2.2 (Fin.last (b + 1))).1 q ?_)
        rw [over_low_last]
        exact hg (X'.subset hq)
    | cast j =>
      have e : g 1 j.castSucc = (β j).castSucc := hβ j
      rw [e, over_level_castSucc]
      refine ⟨hj j, fun q hq hq' => ?_, fun q hq hq' => ?_, fun q hq hq' => ?_,
        fun q hq hq' => ?_⟩
      · have h1 := (hin q hq'.2).1
        have h3 := hM.eq q ⟨h1, hq⟩ hq'
        exact (hw q hq).trans ((hA.eq q h1 (h3 ▸ hq')).trans h3)
      · obtain ⟨h1, h2⟩ := hin q hq'.2
        have h3 := hM.eq q ⟨h1, hq⟩ hq'
        have h4 := (hM.hasFDerivAt q ⟨h1, hq⟩ hq').fderiv
        exact (h4 ▸ hA.hasFDerivAt q h1 (h3 ▸ hq')).congr_of_eventuallyEq
          (Filter.eventually_of_mem (mem_interior_iff_mem_nhds.1 h2) hw)
      · have h1 := hin q (hq'.le.trans ((Z'.mono (Fin.zero_le _)).trans (lt_add_one _).le))
        exact (hw q hq).trans_lt (hA.lt q h1.1 (hM.lt q ⟨h1.1, hq⟩ hq'))
      · by_cases h1 : q ∈ X.pit
        · exact (hA.gt q h1 (hM.gt q ⟨h1, hq⟩ hq')).trans_eq (hw q hq).symm
        · have h2 := (hs.2.2.2.2 (β (Fin.last b')).castSucc).2 q (by
            rw [over_high_castSucc]
            exact hg (X'.subset hq))
          exact ((congrArg (· + 1) (hj _)).symm.trans (hc'.one _).symm).trans_lt
            (h2.trans_eq (hp hq h1).symm)
  exact key

end Stack

end AdditionalLemmas.CircleCore
