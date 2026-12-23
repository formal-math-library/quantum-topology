/-
Pairs of planar surfaces with a line between them.
-/
import Canon.Lemmas.CircleCore.States.PairColours
import Canon.Lemmas.CircleCore.States.RaisedSurfaces
import Canon.Lemmas.CircleCore.States.SheetFaces

/-!
# Pairs of surfaces with a line between them

States in two colours are multiplied in a sheet with a line between the colours. Such a line exists
if the discs of the first colour lie above those of the second one. If this is so above a pair of
surfaces, then the line runs between the surfaces, too.

## Main definitions and results

* `AdditionalLemmas.CircleCore.pairSides`: the lines beside two colours.
* `AdditionalLemmas.CircleCore.IsSeparated`: a line runs between the two colours of a chain of surfaces.
* `AdditionalLemmas.CircleCore.isSeparated_of_pair`: pairs of states on discs above each other.
* `AdditionalLemmas.CircleCore.isSeparated_of_raised`: the lower parts of a pair of surfaces.
-/

open CategoryTheory Simplicial HigherBord HigherCat HigherCat.NUpleSimplicialSpace HigherFusion Set
open SimplexCategory (δ σ)
open scoped Prod

noncomputable section

namespace AdditionalLemmas.CircleCore

open Discs

/-- Lines of the plate between two families of discs. -/
theorem exists_lines {D D' : Set ((ℝ × ℝ) × ℝ × ℝ)} (h : IsAbove D D') :
    ∃ c c' : ℝ, 1 / 4 < c ∧ c < c' ∧ c' < 3 / 4 ∧ (∀ q ∈ plate, q ∈ region D → c' < q.2) ∧
      ∀ q ∈ plate, q ∈ region D' → q.2 < c := by
  obtain ⟨c, c', hc, h₁, h₂⟩ := h
  obtain ⟨A, hA₁, hA₂⟩ := exists_between
    (show max (1 / 4) (min c (7 / 10)) < min (3 / 4) (max c' (3 / 10)) by
      rw [max_lt_iff, lt_min_iff, lt_min_iff, lt_max_iff, lt_max_iff, min_lt_iff, min_lt_iff]
      norm_num
      exact .inl (.inl hc))
  obtain ⟨B, hB₁, hB₂⟩ := exists_between hA₂
  refine ⟨A, B, (le_max_left _ _).trans_lt hA₁, hB₁, hB₂.trans_le (min_le_left _ _),
    fun q hq h => ?_, fun q hq h => ?_⟩
  · exact hB₂.trans_le ((min_le_right _ _).trans (max_le (h₁ q h) hq.2.1))
  · exact ((le_min (h₂ q h) hq.2.2).trans (le_max_right _ _)).trans_lt hA₁

/-- The lines beside the colours of a pair: the first colour lies after the middle line, the second
one before it. -/
def pairSides : Fin 2 → (⦋2⦌ ⟶ ⦋1⦌) := ![σ 0, σ 1]

/-- A line runs between the two colours of a chain of surfaces. -/
def IsSeparated {b : ℕ} (N : (Bord 2 b).Obj) : Prop :=
  ∃ (S : Stack b) (Y : Colouring S 2) (d : Fin 3 → ℝ × ℝ), Y.bordism 0 = N ∧
    ∀ G, (Y.site pairSides G).IsBetween d

/-- **A pair of colours with a line between them.** -/
theorem exists_pairColouring {b : ℕ} {N : (Bord 2 b).Obj} {S₁ S₂ S : Stack b}
    (h₁ : S₁.IsColour (m := 1) (objMap (gridsMap (SegalGamma.ofFun ![1, 0]) (𝟙 _) (𝟙 _)) N) 0)
    (h₂ : S₂.IsColour (m := 1) (objMap (gridsMap (SegalGamma.ofFun ![0, 1]) (𝟙 _) (𝟙 _)) N) 0)
    (h : S.IsColour (m := 1) (objMap (gridsMap (SegalGamma.ofFun ![1, 1]) (𝟙 _) (𝟙 _)) N) 0)
    (i₁ : S₁.IsInside plate) (i₂ : S₂.IsInside plate) (i : S.IsInside plate)
    {D₁ D₂ : Set ((ℝ × ℝ) × ℝ × ℝ)} (hD : IsAbove D₁ D₂)
    (r₁ : ∀ q, S₁.M q ≤ S₁.c (Fin.last b) + 1 → q ∈ region D₁)
    (r₂ : ∀ q, S₂.M q ≤ S₂.c (Fin.last b) + 1 → q ∈ region D₂) :
    ∃ (Y : Colouring S 2) (d : Fin 3 → ℝ × ℝ), Y.stack = ![S₁, S₂] ∧ Y.bordism 0 = N ∧
      ∀ G, (Y.site pairSides G).IsBetween d := by
  obtain ⟨c, c', hc₀, hc, hc₁, hd₁, hd₂⟩ := exists_lines hD
  rw [objMap_fold] at h₁ h₂ h
  have hH : ∀ β, (![S₁, S₂] β).IsColour N β := Fin.forall_fin_two.2
    ⟨(Stack.isColour_gamma_iff (by decide)).1 h₁, (Stack.isColour_gamma_iff (by decide)).1 h₂⟩
  have hb {q : ℝ × ℝ} (hq : q ∈ interior plate) := mem_Ioo_of_mem_plate (interior_subset hq)
  refine Colouring.exists_of_lines i hH (by decide) h (s := pairSides) (by decide)
    (d := ![(0, 1 / 4), (c, c'), (3 / 4, 1)]) (fun j => ?_) (Fin.monotone_iff_le_succ.2 fun j => ?_)
    (Fin.forall_fin_two.2 ⟨fun q hq => ⟨i₁ q hq, fun j => ?_⟩, fun q hq => ⟨i₂ q hq, fun j => ?_⟩⟩)
  · fin_cases j
    exacts [(by norm_num : (0 : ℝ) < 1 / 4), hc, (by norm_num : (3 / 4 : ℝ) < 1)]
  · fin_cases j
    · exact ⟨show 0 ≤ c by linarith, show 1 / 4 ≤ c' by linarith⟩
    · exact ⟨show c ≤ 3 / 4 by linarith, show c' ≤ 1 by linarith⟩
  · fin_cases j
    · exact ⟨fun _ => (hb (i₁ q hq)).1, fun h => absurd h (by decide)⟩
    · exact ⟨fun _ => hd₁ q (interior_subset (i₁ q hq)) (r₁ q hq), fun h => absurd h (by decide)⟩
    · exact ⟨fun h => absurd h (by decide), fun _ => (hb (i₁ q hq)).2⟩
  · fin_cases j
    · exact ⟨fun _ => (hb (i₂ q hq)).1, fun h => absurd h (by decide)⟩
    · exact ⟨fun h => absurd h (by decide), fun _ => hd₂ q (interior_subset (i₂ q hq)) (r₂ q hq)⟩
    · exact ⟨fun h => absurd h (by decide), fun _ => (hb (i₂ q hq)).2⟩

/-- The lower end of a surface. -/
theorem exists_lower_end (Z : SurfaceFamily 0) : ∃ S : Stack 0,
    S.IsColour (m := 1) (objMap (gridsMap (𝟙 _) (𝟙 _) (δ 1)) Z.bordism) 0 ∧ S.IsInside plate ∧
      ∀ q, S.M q ≤ S.c (Fin.last 0) + 1 → q ∈ region Z.discs := by
  refine ⟨(Z.stack 0).select (δ 1).toOrderHom,
    (objMap_level (δ 1) Z.bordism).symm ▸ (isColour_stack Z).select (δ 1),
    fun q hq => isInside_stack Z q (hq.trans (add_le_add_left Z.level_nonpos 1)), fun q hq => ?_⟩
  by_contra H
  refine ((Z.isCut 0).above fun d => ?_).not_ge hq
  by_contra! H'
  exact H ⟨d.1, d.2, H'⟩

/-- **A line runs between pairs of states** on discs above each other. -/
theorem isSeparated_of_pair {N : (Bord 2 0).Obj} {Z₁ Z₂ Z : SurfaceFamily 0}
    (h₁ : objMap (gridsMap (𝟙 _) (𝟙 _) (δ 1)) Z₁.bordism =
      objMap (gridsMap (SegalGamma.ofFun ![1, 0]) (𝟙 _) (𝟙 _)) N)
    (h₂ : objMap (gridsMap (𝟙 _) (𝟙 _) (δ 1)) Z₂.bordism =
      objMap (gridsMap (SegalGamma.ofFun ![0, 1]) (𝟙 _) (𝟙 _)) N)
    (h : objMap (gridsMap (𝟙 _) (𝟙 _) (δ 1)) Z.bordism =
      objMap (gridsMap (SegalGamma.ofFun ![1, 1]) (𝟙 _) (𝟙 _)) N)
    (hA : IsAbove Z₁.discs Z₂.discs) : IsSeparated N := by
  obtain ⟨S₁, c₁, i₁, r₁⟩ := exists_lower_end Z₁
  obtain ⟨S₂, c₂, i₂, r₂⟩ := exists_lower_end Z₂
  obtain ⟨S, c, i, -⟩ := exists_lower_end Z
  obtain ⟨Y, d, -, hY, hd⟩ := exists_pairColouring (h₁ ▸ c₁) (h₂ ▸ c₂) (h ▸ c) i₁ i₂ i hA r₁ r₂
  exact ⟨S, Y, d, hY, hd⟩

/-- The lower part of a surface that is cut at a middle level. -/
theorem exists_lower_stack {K : (Bord 1 2).Obj} {Z Z' : SurfaceFamily 0}
    (h₁ : objMap (gridsMap (𝟙 _) (𝟙 _) (δ 1)) K = Z.bordism)
    (h₀ : objMap (gridsMap (𝟙 _) (𝟙 _) (δ 0)) K = Z'.bordism) :
    ∃ S : Stack 1, S.IsColour (m := 1) (objMap (gridsMap (𝟙 _) (𝟙 _) (δ 2)) K) 0 ∧
      S.IsInside plate ∧ ∀ q, S.M q ≤ S.c (Fin.last 1) + 1 → q ∈ region Z'.discs := by
  obtain ⟨S, hM, hc, hS⟩ := exists_stack_of_raised h₁ h₀
  have hl : S.c 1 = Z'.level := by rw [hc]; rfl
  refine ⟨S.select (δ 2).toOrderHom, (objMap_level (δ 2) K).symm ▸ hS.select (δ 2), fun q hq => ?_,
    fun q hq => ?_⟩
  · have hq : S.M q ≤ S.c 1 + 1 := hq
    rw [hl, hM] at hq
    exact isInside_stack Z q (hq.trans (add_le_add_left Z'.level_nonpos 1))
  · have hq : S.M q ≤ S.c 1 + 1 := hq
    rw [hl, hM] at hq
    exact mem_region_of_le h₁ h₀ hq

/-- **A line runs between the lower parts of a pair of surfaces** if the discs above them lie above
each other. -/
theorem isSeparated_of_raised {N : (Bord 2 1).Obj} {K₁ K₂ K : (Bord 1 2).Obj}
    {Z₁ Z₂ Z Z₁' Z₂' Z' : SurfaceFamily 0}
    (h₁ : objMap (gridsMap (𝟙 _) (𝟙 _) (δ 1)) K₁ = Z₁.bordism)
    (h₁' : objMap (gridsMap (𝟙 _) (𝟙 _) (δ 0)) K₁ = Z₁'.bordism)
    (h₂ : objMap (gridsMap (𝟙 _) (𝟙 _) (δ 1)) K₂ = Z₂.bordism)
    (h₂' : objMap (gridsMap (𝟙 _) (𝟙 _) (δ 0)) K₂ = Z₂'.bordism)
    (h : objMap (gridsMap (𝟙 _) (𝟙 _) (δ 1)) K = Z.bordism)
    (h' : objMap (gridsMap (𝟙 _) (𝟙 _) (δ 0)) K = Z'.bordism)
    (e₁ : objMap (gridsMap (𝟙 _) (𝟙 _) (δ 2)) K₁ =
      objMap (gridsMap (SegalGamma.ofFun ![1, 0]) (𝟙 _) (𝟙 _)) N)
    (e₂ : objMap (gridsMap (𝟙 _) (𝟙 _) (δ 2)) K₂ =
      objMap (gridsMap (SegalGamma.ofFun ![0, 1]) (𝟙 _) (𝟙 _)) N)
    (e : objMap (gridsMap (𝟙 _) (𝟙 _) (δ 2)) K =
      objMap (gridsMap (SegalGamma.ofFun ![1, 1]) (𝟙 _) (𝟙 _)) N)
    (hA : IsAbove Z₁'.discs Z₂'.discs) : IsSeparated N := by
  obtain ⟨S₁, c₁, i₁, r₁⟩ := exists_lower_stack h₁ h₁'
  obtain ⟨S₂, c₂, i₂, r₂⟩ := exists_lower_stack h₂ h₂'
  obtain ⟨S, c, i, -⟩ := exists_lower_stack h h'
  obtain ⟨Y, d, -, hY, hd⟩ := exists_pairColouring (e₁ ▸ c₁) (e₂ ▸ c₂) (e ▸ c) i₁ i₂ i hA r₁ r₂
  exact ⟨_, Y, d, hY, hd⟩

end AdditionalLemmas.CircleCore

end
