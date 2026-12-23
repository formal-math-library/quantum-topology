/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CircleCore.States.PairLines

/-!
# Three planar surfaces in a row

Three families of discs in a row are separated by two lines: one of them runs after the first
family, the other one before the last family.

## Main definitions and results

* `AdditionalLemmas.CircleCore.tripleSides`: the lines beside three colours.
* `AdditionalLemmas.CircleCore.exists_colouring_of_triple`: the colours of a triple of states.
-/

open CategoryTheory Simplicial HigherBord HigherCat HigherCat.NUpleSimplicialSpace HigherFusion Set
open SimplexCategory (δ σ)
open scoped Prod

noncomputable section

namespace AdditionalLemmas.CircleCore

open Discs

variable {b m m' m'' : ℕ}

/-- Where the surface of a colour is low, the whole surface is low. -/
theorem Colouring.le_of_stack_le {S : Stack b} (Y : Colouring S m) {β : Fin m} {q : ℝ × ℝ}
    (hq : (Y.stack β).M q ≤ (Y.stack β).c (Fin.last b) + 1) : S.M q ≤ S.c (Fin.last b) + 1 := by
  have h := interior_subset (Y.isInside β q hq)
  rw [Y.c_eq] at hq
  obtain h₁ | h₁ := lt_or_ge ((Y.stack β).M q) (S.c 0)
  · exact ((Y.agree β).lt q h h₁).le.trans S.c_lt.le
  · exact ((Y.agree β).eq q h ⟨h₁, hq⟩).trans_le hq

/-- Colours may be changed twice. -/
theorem gridsMap_fold_comp {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {γ : Fin m → Fin (m' + 1)}
    {γ' : Fin m' → Fin (m'' + 1)} {γ'' : Fin m → Fin (m'' + 1)}
    (h : ∀ β, (Fin.cases 0 γ' (γ β) : Fin (m'' + 1)) = γ'' β) (b : ℕ) :
    gridsMap (R := A) (SegalGamma.ofFun γ) (𝟙 ⦋1⦌) (𝟙 ⦋b⦌) ≫
        gridsMap (SegalGamma.ofFun γ') (𝟙 _) (𝟙 _) =
      gridsMap (SegalGamma.ofFun γ'') (𝟙 _) (𝟙 _) := by
  have e : SegalGamma.ofFun γ ≫ SegalGamma.ofFun γ' = SegalGamma.ofFun γ'' :=
    SegalGamma.hom_ext fun i => by
      induction i using Fin.cases with
      | zero => rfl
      | succ β => exact h β
  exact ((grids A).map_comp _ _).symm.trans (congrArg (fun γ => gridsMap γ (𝟙 _) (𝟙 _)) e)

theorem objMap_fold_fold {γ : Fin m → Fin (m' + 1)} {γ' : Fin m' → Fin (m'' + 1)}
    {γ'' : Fin m → Fin (m'' + 1)} (h : ∀ β, (Fin.cases 0 γ' (γ β) : Fin (m'' + 1)) = γ'' β)
    (N : (Bord m b).Obj) : objMap (gridsMap (SegalGamma.ofFun γ') (𝟙 _) (𝟙 _))
        (objMap (gridsMap (SegalGamma.ofFun γ) (𝟙 _) (𝟙 _)) N) =
      objMap (gridsMap (SegalGamma.ofFun γ'') (𝟙 _) (𝟙 _)) N :=
  congrArg (fun t => objMap t N) (gridsMap_fold_comp h b)

/-- The lines beside the colours of a triple: the first colour lies after the last inner line, the
last one before the first inner line, and the middle one between them. -/
def tripleSides : Fin 3 → (⦋3⦌ ⟶ ⦋1⦌) := ![σ 0 ≫ σ 0, σ 0 ≫ σ 1, σ 1 ≫ σ 1]

/-- **Three colours with lines between them.** -/
theorem exists_tripleColouring {N : (Bord 3 b).Obj} {S₁ S₂ S₃ S : Stack b}
    (h₁ : S₁.IsColour N 0) (h₂ : S₂.IsColour N 1) (h₃ : S₃.IsColour N 2)
    (h : S.IsColour (m := 1) (objMap (gridsMap (SegalGamma.ofFun ![1, 1, 1]) (𝟙 _) (𝟙 _)) N) 0)
    (i₁ : S₁.IsInside plate) (i₂ : S₂.IsInside plate) (i₃ : S₃.IsInside plate)
    (i : S.IsInside plate) {D₁ D₃ D₁₂ D₂₃ : Set ((ℝ × ℝ) × ℝ × ℝ)} (hD : IsAbove D₁ D₂₃)
    (hD' : IsAbove D₁₂ D₃)
    (r₁ : ∀ q, S₁.M q ≤ S₁.c (Fin.last b) + 1 → q ∈ region D₁ ∩ region D₁₂)
    (r₂ : ∀ q, S₂.M q ≤ S₂.c (Fin.last b) + 1 → q ∈ region D₁₂ ∩ region D₂₃)
    (r₃ : ∀ q, S₃.M q ≤ S₃.c (Fin.last b) + 1 → q ∈ region D₃ ∩ region D₂₃) :
    ∃ (Y : Colouring S 3) (d : Fin 4 → ℝ × ℝ), Y.stack = ![S₁, S₂, S₃] ∧ Y.bordism 0 = N ∧
      ∀ G, (Y.site tripleSides G).IsBetween d := by
  obtain ⟨s, s', hs₀, hs, hs₁, hd₁, hd₂₃⟩ := exists_lines hD
  obtain ⟨t, t', ht₀, ht, ht₁, hd₁₂, hd₃⟩ := exists_lines hD'
  rw [objMap_fold] at h
  have hH : ∀ β, (![S₁, S₂, S₃] β).IsColour N β := by
    intro β
    fin_cases β
    exacts [h₁, h₂, h₃]
  have hb {q : ℝ × ℝ} (hq : q ∈ interior plate) := mem_Ioo_of_mem_plate (interior_subset hq)
  have before {p p' u u' : Prop} (h : u) (h' : ¬p') : (p → u) ∧ (p' → u') :=
    ⟨fun _ => h, fun k => absurd k h'⟩
  have after {p p' u u' : Prop} (h : u') (h' : ¬p) : (p → u) ∧ (p' → u') :=
    ⟨fun k => absurd k h', fun _ => h⟩
  refine Colouring.exists_of_lines i hH (by decide) h (s := tripleSides) (by decide)
    (d := ![(0, 1 / 4), (min t s, min t' s'), (max t s, max t' s'), (3 / 4, 1)]) (fun j => ?_)
    (Fin.monotone_iff_le_succ.2 fun j => ?_) fun β q hq => ?_
  · fin_cases j
    exacts [(by norm_num : (0 : ℝ) < 1 / 4), min_lt_min ht hs, max_lt_max ht hs,
      (by norm_num : (3 / 4 : ℝ) < 1)]
  · fin_cases j
    · exact ⟨show 0 ≤ min t s from le_min (by linarith) (by linarith),
        show 1 / 4 ≤ min t' s' from le_min (by linarith) (by linarith)⟩
    · exact ⟨min_le_max, min_le_max⟩
    · exact ⟨show max t s ≤ 3 / 4 from max_le (by linarith) (by linarith),
        show max t' s' ≤ 1 from max_le (by linarith) (by linarith)⟩
  · fin_cases β
    · have hq' := i₁ q hq
      have h₁' := hd₁ q (interior_subset hq') (r₁ q hq).1
      have h₂' := hd₁₂ q (interior_subset hq') (r₁ q hq).2
      refine ⟨hq', fun j => ?_⟩
      fin_cases j
      exacts [before (hb hq').1 (by decide), before (min_lt_of_left_lt h₂') (by decide),
        before (max_lt h₂' h₁') (by decide), after (hb hq').2 (by decide)]
    · have hq' := i₂ q hq
      have h₁' := hd₁₂ q (interior_subset hq') (r₂ q hq).1
      have h₂' := hd₂₃ q (interior_subset hq') (r₂ q hq).2
      refine ⟨hq', fun j => ?_⟩
      fin_cases j
      exacts [before (hb hq').1 (by decide), before (min_lt_of_left_lt h₁') (by decide),
        after (lt_max_of_lt_right h₂') (by decide), after (hb hq').2 (by decide)]
    · have hq' := i₃ q hq
      have h₁' := hd₃ q (interior_subset hq') (r₃ q hq).1
      have h₂' := hd₂₃ q (interior_subset hq') (r₃ q hq).2
      refine ⟨hq', fun j => ?_⟩
      fin_cases j
      exacts [before (hb hq').1 (by decide), after (lt_min h₁' h₂') (by decide),
        after (lt_max_of_lt_left h₁') (by decide), after (hb hq').2 (by decide)]

/-- **The colours of a triple of states**, with lines between them. -/
theorem exists_colouring_of_triple {N : (Bord 3 0).Obj} {Z₁ Z₂ Z₃ Z₁₂ Z₂₃ Z : SurfaceFamily 0}
    (h₁ : objMap (gridsMap (𝟙 _) (𝟙 _) (δ 1)) Z₁.bordism =
      objMap (gridsMap (SegalGamma.ofFun ![1, 0, 0]) (𝟙 _) (𝟙 _)) N)
    (h₂ : objMap (gridsMap (𝟙 _) (𝟙 _) (δ 1)) Z₂.bordism =
      objMap (gridsMap (SegalGamma.ofFun ![0, 1, 0]) (𝟙 _) (𝟙 _)) N)
    (h₃ : objMap (gridsMap (𝟙 _) (𝟙 _) (δ 1)) Z₃.bordism =
      objMap (gridsMap (SegalGamma.ofFun ![0, 0, 1]) (𝟙 _) (𝟙 _)) N)
    (h₁₂ : objMap (gridsMap (𝟙 _) (𝟙 _) (δ 1)) Z₁₂.bordism =
      objMap (gridsMap (SegalGamma.ofFun ![1, 1, 0]) (𝟙 _) (𝟙 _)) N)
    (h₂₃ : objMap (gridsMap (𝟙 _) (𝟙 _) (δ 1)) Z₂₃.bordism =
      objMap (gridsMap (SegalGamma.ofFun ![0, 1, 1]) (𝟙 _) (𝟙 _)) N)
    (h : objMap (gridsMap (𝟙 _) (𝟙 _) (δ 1)) Z.bordism =
      objMap (gridsMap (SegalGamma.ofFun ![1, 1, 1]) (𝟙 _) (𝟙 _)) N)
    (hA₁ : IsAbove Z₁.discs Z₂.discs) (hA₂ : IsAbove Z₂.discs Z₃.discs)
    (hA₃ : IsAbove Z₁.discs Z₂₃.discs) (hA₄ : IsAbove Z₁₂.discs Z₃.discs) :
    ∃ (S : Stack 0) (Y : Colouring S 3) (d : Fin 4 → ℝ × ℝ),
      Y.bordism 0 = N ∧ ∀ G, (Y.site tripleSides G).IsBetween d := by
  obtain ⟨S₁, c₁, i₁, r₁⟩ := exists_lower_end Z₁
  obtain ⟨S₂, c₂, i₂, r₂⟩ := exists_lower_end Z₂
  obtain ⟨S₃, c₃, i₃, r₃⟩ := exists_lower_end Z₃
  obtain ⟨S₁₂, c₁₂, i₁₂, r₁₂⟩ := exists_lower_end Z₁₂
  obtain ⟨S₂₃, c₂₃, i₂₃, r₂₃⟩ := exists_lower_end Z₂₃
  obtain ⟨S, c, i, -⟩ := exists_lower_end Z
  rw [h₁] at c₁
  rw [h₂] at c₂
  rw [h₃] at c₃
  rw [h₁₂] at c₁₂
  rw [h₂₃] at c₂₃
  rw [h] at c
  have key {T : Stack 0} {γ : Fin 3 → Fin 3} {γ' : Fin 2 → Fin 2} {γ'' : Fin 3 → Fin 2}
      (hγ : ∀ β, (Fin.cases 0 γ' (γ β) : Fin 2) = γ'' β)
      (hT : T.IsColour (m := 1) (objMap (gridsMap (SegalGamma.ofFun γ'') (𝟙 _) (𝟙 _)) N) 0) :
      T.IsColour (m := 1) (objMap (gridsMap (SegalGamma.ofFun γ') (𝟙 _) (𝟙 _))
        (objMap (gridsMap (SegalGamma.ofFun γ) (𝟙 _) (𝟙 _)) N)) 0 :=
    (objMap_fold_fold hγ N).symm ▸ hT
  obtain ⟨Y₁₂, -, e₁₂, -⟩ := exists_pairColouring (key (γ := ![1, 2, 0]) (by decide) c₁)
    (key (by decide) c₂) (key (by decide) c₁₂) i₁ i₂ i₁₂ hA₁ r₁ r₂
  obtain ⟨Y₂₃, -, e₂₃, -⟩ := exists_pairColouring (key (γ := ![0, 1, 2]) (by decide) c₂)
    (key (by decide) c₃) (key (by decide) c₂₃) i₂ i₃ i₂₃ hA₂ r₂ r₃
  have k {T T' : Stack 0} {Y : Colouring T 2} {β} (e : Y.stack β = T') {q}
      (hq : T'.M q ≤ T'.c (Fin.last 0) + 1) : T.M q ≤ T.c (Fin.last 0) + 1 :=
    Y.le_of_stack_le (e ▸ hq)
  rw [objMap_fold] at c₁ c₂ c₃
  obtain ⟨Y, d, -, hY, hd⟩ := exists_tripleColouring ((Stack.isColour_gamma_iff (by decide)).1 c₁)
    ((Stack.isColour_gamma_iff (by decide)).1 c₂) ((Stack.isColour_gamma_iff (by decide)).1 c₃) c
    i₁ i₂ i₃ i hA₃ hA₄ (fun q hq => ⟨r₁ q hq, r₁₂ q (k (congrFun e₁₂ 0) hq)⟩)
    (fun q hq => ⟨r₁₂ q (k (congrFun e₁₂ 1) hq), r₂₃ q (k (congrFun e₂₃ 0) hq)⟩)
    fun q hq => ⟨r₃ q hq, r₂₃ q (k (congrFun e₂₃ 1) hq)⟩
  exact ⟨S, Y, d, hY, hd⟩

end AdditionalLemmas.CircleCore

end
