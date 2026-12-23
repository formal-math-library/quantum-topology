import Canon.Lemmas.DefectTQFT.Gray.Drawing.StackReading
import Canon.Lemmas.DefectTQFT.Gray.Drawing.Regular
import Canon.Lemmas.DefectTQFT.Gray.Drawing.Margins
import Canon.Lemmas.DefectTQFT.Gray.Drawing.Strips
import Mathlib.Order.Hom.Set

/-!
# Lines with finitely many surfaces

Along a line across a diagram the mark changes only at the finitely many points of surfaces and
lines. So an increasing map of such a line that keeps all marks fixes these points, and every
point between a point and its image has the same mark: heights that show the same marks can be
blended.

## Main definitions and results

* `DefectTQFT.IsBulkSteady`, `DefectTQFT.IsBulkSteady.eq_of_between`.
* `DefectTQFT.StepSequence.isBulkSteady_drawingAt`, `DefectTQFT.IsBulkSteady.ite`.
-/

noncomputable section

open Set Function

namespace DefectTQFT

universe u

variable {L : Fin 4 → Type u}

/-- Finitely many points of the line show no bulk, and an interval without them shows one mark. -/
structure IsBulkSteady (G : ℝ → Mark L) : Prop where
  finite : {p | (G p).stratum.1 ≠ 3}.Finite
  const : ∀ p q, p ≤ q → (∀ x ∈ Icc p q, (G x).stratum.1 = 3) → G p = G q

namespace IsBulkSteady

variable {G : ℝ → Mark L}

/-- Between the values of two increasing maps of the line that show the same marks the mark is
the same. -/
theorem eq_of_between (hG : IsBulkSteady G) {f g : ℝ → ℝ} (hf : StrictMono f) (hfs : Surjective f)
    (hg : StrictMono g) (e : ∀ x, G (f x) = G (g x)) {x r : ℝ}
    (hr : r ∈ uIcc (f x) (g x)) : G r = G (f x) := by
  set eq := hf.orderIsoOfSurjective f hfs
  set φ : ℝ → ℝ := fun p => g (eq.symm p) with hφdef
  have hφ : StrictMono φ := hg.comp eq.symm.strictMono
  have hφG : ∀ p, G (φ p) = G p := fun p => by
    rw [hφdef, ← e]
    exact congrArg G (eq.apply_symm_apply p)
  set K := {p | (G p).stratum.1 ≠ 3} with hK
  have hmaps : ∀ k ∈ K, φ k ∈ K := fun k hk => by rwa [hK, mem_ofPred_eq, hφG]
  have hfix : ∀ k ∈ K, φ k = k := fun k hk => by
    by_contra hne
    have hit : ∀ n, φ^[n] k ∈ K := fun n => by
      induction n with
      | zero => exact hk
      | succ n ih => rw [iterate_succ_apply']; exact hmaps _ ih
    have hinj : Injective fun n => φ^[n] k := by
      rcases lt_or_gt_of_ne hne with h | h
      · exact (strictAnti_nat_of_succ_lt fun n => by
          rw [iterate_succ_apply]; exact hφ.iterate n h).injective
      · exact (strictMono_nat_of_lt_succ fun n => by
          rw [iterate_succ_apply]; exact hφ.iterate n h).injective
    exact (infinite_of_injective_forall_mem hinj hit) hG.finite
  have hgx : φ (f x) = g x := congrArg g (eq.symm_apply_apply x)
  by_cases hx : f x ∈ K
  · rw [← hgx, hfix _ hx, uIcc_self] at hr
    rw [mem_singleton_iff.1 hr]
  have hfree : ∀ y ∈ uIcc (f x) (g x), (G y).stratum.1 = 3 := fun y hy => by
    by_contra hyK
    have hy' := hfix y hyK
    rw [← hgx] at hy
    rcases le_total (f x) (φ (f x)) with h | h
    · rw [uIcc_of_le h] at hy
      rcases hy.1.eq_or_lt with h' | h'
      · exact hx (h' ▸ hyK)
      · linarith [hφ h', hy.2, hy']
    · rw [uIcc_of_ge h] at hy
      rcases hy.2.eq_or_lt with h' | h'
      · exact hx (h' ▸ hyK)
      · linarith [hφ h', hy.1, hy']
  have hsub : uIcc r (f x) ⊆ uIcc (f x) (g x) := uIcc_subset_uIcc hr left_mem_uIcc
  rcases le_total r (f x) with h | h
  · exact hG.const r (f x) h fun y hy => hfree y (hsub (by rwa [uIcc_of_le h]))
  · exact (hG.const (f x) r h fun y hy => hfree y (hsub (by rwa [uIcc_of_ge h]))).symm

/-- A stack of surfaces is steady in bulks. -/
theorem stack {s t : L 2 → L 3} (a : L 3) (l : List ((L 2 × ℤˣ) × ℝ)) :
    IsBulkSteady (stackMark s t a l) := by
  have hlev : ∀ p ∈ l, (stackMark s t a l p.2).stratum.1 ≠ 3 := fun p hp => by
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1
      (List.find?_isSome.2 ⟨p, hp, by simp⟩ : (l.find? fun r => decide (r.2 = p.2)).isSome)
    simp only [stackMark, hq]
    exact (by decide : (2 : Fin 4) ≠ 3)
  refine ⟨((l.map Prod.snd).finite_toSet).subset fun x hx => ?_, fun p q hpq h => ?_⟩
  · rcases stackMark_cases (s := s) (t := t) a l x with ⟨r, hr, rfl, -⟩ | ⟨u, e⟩
    · exact List.mem_map_of_mem hr
    · exact absurd (by rw [e]; rfl) hx
  · refine stackMark_congr_compare a l fun r hr => ?_
    have : r.2 ∉ Icc p q := fun hm => hlev r hr (h _ hm)
    simp only [mem_Icc, not_and_or, not_le] at this
    rcases this with h' | h' <;> constructor <;> constructor <;> intro <;> linarith

/-- Two lines joined in a bulk that both show there make one. -/
theorem ite {H : ℝ → Mark L} (hH : IsBulkSteady H) (hG : IsBulkSteady G) (θ c : ℝ) {v : L 3}
    (hbelow : ∀ x, θ ≤ x → G x = .bulk v) (habove : ∀ x ≤ θ - c, H x = .bulk v) :
    IsBulkSteady fun x => if θ ≤ x then H (x - c) else G x := by
  refine ⟨(hG.finite.union (hH.finite.image (· + c))).subset fun x hx => ?_, fun p q hpq h => ?_⟩
  · simp only [mem_ofPred_eq] at hx
    split_ifs at hx
    · exact .inr ⟨x - c, hx, by ring⟩
    · exact .inl hx
  · have hGfree : ∀ x ∈ Icc p q, x < θ → (G x).stratum.1 = 3 := fun x hx hlt => by
      simpa [not_le.2 hlt] using h x hx
    have hHfree : ∀ x ∈ Icc p q, θ ≤ x → (H (x - c)).stratum.1 = 3 := fun x hx hle => by
      simpa [hle] using h x hx
    split_ifs with hp hq hq
    · refine hH.const _ _ (by linarith) fun x hx => ?_
      have := hHfree (x + c) ⟨by linarith [hx.1], by linarith [hx.2]⟩ (by linarith [hx.1])
      simpa using this
    · linarith
    · have h₁ : G p = G θ := hG.const p θ (le_of_not_ge hp) fun x hx => by
        rcases hx.2.lt_or_eq with hlt | rfl
        · exact hGfree x ⟨hx.1, by linarith⟩ hlt
        · rw [hbelow x le_rfl]; rfl
      have h₂ : H (θ - c) = H (q - c) := hH.const _ _ (by linarith) fun x hx => by
        simpa using hHfree (x + c) ⟨by linarith [hx.1], by linarith [hx.2]⟩ (by linarith [hx.1])
      rw [h₁, hbelow θ le_rfl, ← h₂, habove _ le_rfl]
    · exact hG.const p q hpq fun x hx => hGfree x hx (by linarith [hx.2, not_le.1 hq])

end IsBulkSteady

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b : D.Label 3}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  (glyph : Glyph A G)
  (hglyph : glyph.IsLineOrTurn)
  {f g : SurfaceWord A.data a b}

include hglyph in
/-- A step at a time is steady in bulks. -/
theorem Step.isBulkSteady_drawing (s : Step G f g) (t : ℝ) :
    IsBulkSteady fun x => s.drawing glyph t x := by
  by_cases ht : t = 1 / 2
  · subst ht
    set x₀ := slot (s.left.letters.length + 1 + s.right.letters.length) s.left.letters.length
    set S := fun x => stackMark A.source A.target a (converging (max 0 (1 - |4 * (1 / 2 : ℝ) - 2|))
      s.left.letters.length s.src.letters.length f.letters) x with hS
    have hx₀ : (s.drawing glyph (1 / 2) x₀).stratum.1 ≠ 3 := by
      simp only [Step.drawing, x₀, and_self, if_true]
      rcases hglyph s.gen with e | ⟨x, e, -⟩
      · rw [e]; decide
      · rw [e]; exact (by decide : (2 : Fin 4) ≠ 3)
    have hoff : ∀ x, x ≠ x₀ → s.drawing glyph (1 / 2) x = S x := fun x hx => by
      simp [Step.drawing, hS, x₀, hx]
    have hst : IsBulkSteady S := IsBulkSteady.stack _ _
    refine ⟨(hst.finite.insert x₀).subset fun x hx => ?_, fun p q hpq h => ?_⟩
    · rcases eq_or_ne x x₀ with rfl | hne
      · exact mem_insert _ _
      · exact mem_insert_of_mem _ (show (S x).stratum.1 ≠ 3 from hoff x hne ▸ hx)
    · have hne : ∀ x ∈ Icc p q, x ≠ x₀ := fun x hx e => by
        exact hx₀ (e ▸ h x hx)
      show s.drawing glyph _ p = s.drawing glyph _ q
      rw [hoff p (hne p ⟨le_rfl, hpq⟩), hoff q (hne q ⟨hpq, le_rfl⟩)]
      exact hst.const p q hpq fun x hx => hoff x (hne x hx) ▸ h x hx
  · by_cases h : t ≤ 1 / 2 <;> simp only [Step.drawing, ht, h, false_and, if_false, if_true] <;>
      exact IsBulkSteady.stack _ _

include hglyph in
/-- A diagram at a time is steady in bulks. -/
theorem StepSequence.isBulkSteady_drawingAt : ∀ {g : SurfaceWord A.data a b}
    (X : StepSequence G f g) (τ : ℝ), IsBulkSteady fun x => X.drawingAt glyph τ x
  | _, .nil, _ => IsBulkSteady.stack _ _
  | _, .cons p s, τ => by
    by_cases h : τ ≤ p.gens.length <;> simp only [StepSequence.drawingAt, h, if_true, if_false]
    exacts [StepSequence.isBulkSteady_drawingAt p τ, s.isBulkSteady_drawing glyph hglyph _]

end DefectTQFT

end
