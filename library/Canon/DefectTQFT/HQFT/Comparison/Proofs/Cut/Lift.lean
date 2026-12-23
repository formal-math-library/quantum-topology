/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.Quotient
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.System

/-!
# The book cut along a larger set inside the book cut along a smaller one

Where a book is cut along an open set `R` it also holds the book cut along a larger set `K` with
the same points of the boundary: the time is squeezed away from both ends by a function that
vanishes exactly off `K`.  With the isotopy of a layering whose triangles over `K` are known this
is a map onto the book cut along these triangles.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.timeLift`, `isotopyMap`: the squeeze of the time and the
  moving of the page.
* `DefectTQFT.SurgeryHQFT.OpenBook.cutBookMap`: the squeezed book in the cut book.

## Main results

* `DefectTQFT.SurgeryHQFT.OpenBook.eqvGen_glueOff_timeLift_iff`: its fibres are those of `K`.
* `DefectTQFT.SurgeryHQFT.OpenBook.isCutMap_cutBookMap`: it is a map onto the cut book of a
  layering.
-/

open Set Function Topology

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook

variable {n : ℕ} (w : List (Fin (n - 1) × Bool))

/-- The time squeezed away from the start by `d` and from the end by `d` of the image under the
monodromy. -/
def timeLift (d : C(page n, ℝ)) : C(page n × Icc (0 : ℝ) 1, page n × Icc (0 : ℝ) 1) :=
  ⟨fun x => (x.1, projIcc 0 1 zero_le_one
      (d x.1 + (1 - d x.1 - d (pageMonodromy w x.1)) * x.2)),
    continuous_fst.prodMk (continuous_projIcc.comp (by
      have := continuous_pageMonodromy w
      fun_prop))⟩

/-- An isotopy of the page as a map of the page times the interval. -/
def isotopyMap (H : C(Icc (0 : ℝ) 1 × page n, page n)) :
    C(page n × Icc (0 : ℝ) 1, page n × Icc (0 : ℝ) 1) :=
  ⟨fun x => (H (x.2, x.1), x.2), by fun_prop⟩

/-- The squeeze of the time keeps the point of the page. -/
theorem timeLift_fst (d : C(page n, ℝ)) (x : page n × Icc (0 : ℝ) 1) :
    (timeLift w d x).1 = x.1 :=
  rfl

variable {R K : Set (page n)} {d : C(page n, ℝ)} (hd : ∀ p, 0 ≤ d p ∧ d p ≤ 1 / 4)

include hd in
/-- The squeezed time. -/
theorem timeLift_snd (x : page n × Icc (0 : ℝ) 1) :
    ((timeLift w d x).2 : ℝ) = d x.1 + (1 - d x.1 - d (pageMonodromy w x.1)) * x.2 := by
  refine congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨?_, ?_⟩) <;>
    nlinarith [hd x.1, hd (pageMonodromy w x.1), x.2.2.1, x.2.2.2]

variable (hd₀ : ∀ p, d p = 0 ↔ p ∉ K)

include hd hd₀ in
/-- The squeezed time is at the start only from the start and off the set. -/
theorem timeLift_eq_zero_iff (x : page n × Icc (0 : ℝ) 1) :
    ((timeLift w d x).2 : ℝ) = 0 ↔ (x.2 : ℝ) = 0 ∧ x.1 ∉ K := by
  obtain ⟨h₁, h₂⟩ := hd x.1
  obtain ⟨h₃, h₄⟩ := hd (pageMonodromy w x.1)
  rw [timeLift_snd w hd, ← hd₀]
  refine ⟨fun h => ?_, fun h => by rw [h.1, h.2]; ring⟩
  have := mul_nonneg (show 0 ≤ 1 - d x.1 - d (pageMonodromy w x.1) by linarith) x.2.2.1
  refine ⟨(mul_eq_zero.1 (show (1 - d x.1 - d (pageMonodromy w x.1)) * (x.2 : ℝ) = 0 by
    linarith)).resolve_left (by linarith), by linarith⟩

include hd hd₀ in
/-- The squeezed time is at the end only from the end and with image off the set. -/
theorem timeLift_eq_one_iff (x : page n × Icc (0 : ℝ) 1) :
    ((timeLift w d x).2 : ℝ) = 1 ↔ (x.2 : ℝ) = 1 ∧ pageMonodromy w x.1 ∉ K := by
  obtain ⟨h₁, h₂⟩ := hd x.1
  obtain ⟨h₃, h₄⟩ := hd (pageMonodromy w x.1)
  rw [timeLift_snd w hd, ← hd₀]
  refine ⟨fun h => ?_, fun h => by rw [h.1, h.2]; ring⟩
  have := mul_nonneg (show 0 ≤ 1 - d x.1 - d (pageMonodromy w x.1) by linarith)
    (sub_nonneg.2 x.2.2.2)
  have e : (1 - d x.1 - d (pageMonodromy w x.1)) * (1 - (x.2 : ℝ)) = 0 := by nlinarith
  exact ⟨by linarith [(mul_eq_zero.1 e).resolve_left (by linarith)], by nlinarith⟩

include hd in
/-- The squeeze of the time is injective. -/
theorem timeLift_injective : Injective (timeLift w d) := fun x y e => by
  have e₁ : x.1 = y.1 := (congrArg Prod.fst e :)
  refine Prod.ext e₁ (Subtype.ext ?_)
  have e₂ := congrArg (fun z : page n × Icc (0 : ℝ) 1 => (z.2 : ℝ)) e
  simp only [timeLift_snd w hd, e₁] at e₂
  refine mul_left_cancel₀ (a := 1 - d y.1 - d (pageMonodromy w y.1)) ?_ (by linarith)
  linarith [(hd y.1).2, (hd (pageMonodromy w y.1)).2]

variable (hRK : R ⊆ K) (hKR : ∀ p ∈ K, p ∉ innerPage n → p ∈ R)

include hd hd₀ hRK hKR in
/-- **The squeezed points are glued outside `R` exactly when the points are glued outside
`K`.** -/
theorem eqvGen_glueOff_timeLift_iff {x y : page n × Icc (0 : ℝ) 1} :
    Relation.EqvGen (GlueOff w R) (timeLift w d x) (timeLift w d y) ↔
      Relation.EqvGen (GlueOff w K) x y := by
  have reach : ∀ {p q : page n}, p ∉ innerPage n → (Reach w R p q ↔ Reach w K p q) :=
    fun {p q} hp => exists_congr fun j => and_congr Iff.rfl (forall₂_congr fun i _ =>
      not_congr ⟨fun h => hRK h, fun h => hKR _ h (iterate_notMem_innerPage w hp (i + 1))⟩)
  have step : ∀ a b : page n × Icc (0 : ℝ) 1,
      (((timeLift w d a).2 : ℝ) = 1 ∧ ((timeLift w d b).2 : ℝ) = 0 ∧
        pageMonodromy w a.1 = b.1 ∧ b.1 ∉ R) ↔
      ((a.2 : ℝ) = 1 ∧ (b.2 : ℝ) = 0 ∧ pageMonodromy w a.1 = b.1 ∧ b.1 ∉ K) := fun a b => by
    rw [timeLift_eq_one_iff w hd hd₀, timeLift_eq_zero_iff w hd hd₀]
    exact ⟨fun h => ⟨h.1.1, h.2.1.1, h.2.2.1, h.2.1.2⟩,
      fun h => ⟨⟨h.1, h.2.2.1 ▸ h.2.2.2⟩, ⟨h.2.1, h.2.2.2⟩, h.2.2.1, fun hR => h.2.2.2 (hRK hR)⟩⟩
  rw [eqvGen_glueOff_iff, eqvGen_glueOff_iff, (timeLift_injective w hd).eq_iff]
  simp only [timeLift_fst, step]
  refine or_congr Iff.rfl (or_congr Iff.rfl (or_congr Iff.rfl ?_))
  exact and_congr_right fun hx => and_congr_right fun hy => or_congr (reach hx) (reach hy)

variable (R) in
/-- **The book squeezed into the book cut along `R`**, after an isotopy `H` of the page, onto its
image. -/
def cutBookMap (d : C(page n, ℝ)) (H : C(Icc (0 : ℝ) 1 × page n, page n)) :
    C(page n × Icc (0 : ℝ) 1,
      range ((cutQuot w R).comp ((timeLift w d).comp (isotopyMap H)))) :=
  ⟨fun x => ⟨_, mem_range_self x⟩, (map_continuous _).subtype_mk _⟩

include hd hd₀ hRK hKR in
/-- **The squeezed book is the book cut along the triangles over `K`**, for a layering of the book
with the isotopy `H`. -/
theorem isCutMap_cutBookMap (H : C(Icc (0 : ℝ) 1 × page n, page n)) (hH₀ : ∀ p, H (0, p) = p)
    (hfix : ∀ t, ∀ p ∉ innerPage n, H (t, p) = p)
    (L : Layering (page n) (innerPage n) fun p => pageMonodromy w (H (1, p)))
    {S : Set (Fin L.size)} (hS : ∀ i (q : stdSimplex ℝ (Fin 3)), (∀ l, 0 < q l) →
      (L.tri 0 (L.closing i) q ∈ K ↔ i ∈ S)) :
    L.IsCutMap S ((cutQuot w ∅).comp (isotopyMap H))
      (cutBookMap w R d H) := by
  have fib : ∀ x y, cutBookMap w R d H x = cutBookMap w R d H y ↔
      Relation.EqvGen (GlueOff w K) (H (x.2, x.1), x.2) (H (y.2, y.1), y.2) := fun x y =>
    Subtype.ext_iff.trans ((cutQuot_eq_iff w R).trans
      (eqvGen_glueOff_timeLift_iff w hd hd₀ hRK hKR))
  refine ⟨fun x y e => ?_, ?_, fun p hp t t' => ?_, fun i hi q hq => ?_, fun i hi q hq e => ?_⟩
  · exact (cutQuot_eq_iff w ∅).2 (eqvGen_glueOff_mono w (empty_subset K) ((fib x y).1 e))
  · rintro ⟨_, x, rfl⟩
    exact ⟨x, rfl⟩
  · refine (fib _ _).2 (.rel _ _ (Or.inr ⟨?_, ?_⟩))
    · dsimp only
      rw [hfix t p hp, hfix t' p hp]
    · dsimp only
      rwa [hfix t p hp]
  · refine (fib _ _).2 (.rel _ _ (Or.inl ⟨rfl, rfl, ?_, ?_⟩))
    · dsimp only
      rw [hH₀]
      exact L.tri_closing i q
    · dsimp only
      rw [hH₀]
      exact mt (hS i q hq).1 hi
  · have hin : L.tri 0 (L.closing i) q ∈ innerPage n := L.tri_mem 0 (Nat.zero_le _) _ q hq
    rcases (eqvGen_glueOff_iff w K).1 ((fib _ _).1 e) with e' | h | h | h
    · exact one_ne_zero (congrArg (fun z : page n × Icc (0 : ℝ) 1 => (z.2 : ℝ)) e')
    · refine h.2.2.2 ?_
      dsimp only
      rw [hH₀]
      exact (hS i q hq).2 hi
    · exact zero_ne_one h.1
    · refine h.2.1 ?_
      dsimp only
      rwa [hH₀]

end DefectTQFT.SurgeryHQFT.OpenBook

end
