/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Analysis.Seeley.HalfSpace
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Seeley's extension theorem: strips and rectangles

Seeley's theorem extends a smooth map across the boundary of a half-space
(`SeeleyExtension.exists_contDiffOn_extension_halfSpace`, with parameters in a closed convex set
with nonempty interior). Here it is carried, by smooth cut-offs in the last variable, shifts and
reflections, to maps that are smooth on the product of the parameter set with a compact interval
and, applying this twice, to families of maps that are smooth on a closed rectangle.

## Main results

* `SeeleyExtension.exists_contDiffOn_extension_Iic`,
  `SeeleyExtension.exists_contDiffOn_extension_Ici`: extension across `t = c` from below and
  from above.
* `SeeleyExtension.exists_contDiffOn_extension_strip_of_convex`: a smooth map on `S × [a, b]`
  extends to a smooth map on `S × ℝ`.
* `SeeleyExtension.exists_contDiff_extension_rect`: a map `P × ℝ × ℝ → V` that is smooth on
  `P × [0, 1] × [-1, 1]` agrees there with a smooth map; without parameters this is
  `SeeleyExtension.exists_contDiff_extension_rect_of_contDiffOn`.
* `SeeleyExtension.exists_contDiff_extension_strip`: a map `P × ℝ → V` that is smooth on
  `P × [-1, 1]` agrees there with a smooth map.
-/

open Set
open scoped ContDiff

universe u

namespace SeeleyExtension

variable {P V : Type u} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- Seeley's extension theorem across `t = c`, from below: a smooth map on `S × (-∞, c]`, for a
closed convex set `S` with nonempty interior, extends to a smooth map on `S × ℝ`. -/
theorem exists_contDiffOn_extension_Iic {S : Set P} (hS : Convex ℝ S)
    (hSi : (interior S).Nonempty) (hSc : IsClosed S) (c : ℝ) {f : P × ℝ → V}
    (hf : ContDiffOn ℝ ∞ f (S ×ˢ Iic c)) :
    ∃ g : P × ℝ → V, ContDiffOn ℝ ∞ g (S ×ˢ univ) ∧ ∀ p ∈ S, ∀ t ≤ c, g (p, t) = f (p, t) := by
  have hshift : ContDiff ℝ ∞ (fun x : P × ℝ => (x.1, x.2 + c)) := by fun_prop
  have hback : ContDiff ℝ ∞ (fun x : P × ℝ => (x.1, x.2 - c)) := by fun_prop
  obtain ⟨G, hG, hGf⟩ := exists_contDiffOn_extension_halfSpace hS hSi hSc
    (f := fun x : P × ℝ => f (x.1, x.2 + c))
    (hf.comp hshift.contDiffOn fun x hx => ⟨hx.1, by simpa using hx.2⟩)
  refine ⟨fun x => G (x.1, x.2 - c),
    hG.comp hback.contDiffOn fun x hx => ⟨hx.1, mem_univ _⟩, fun p hp t ht => ?_⟩
  simpa using hGf p hp (t - c) (by linarith)

/-- Seeley's extension theorem across `t = c`, from above: a smooth map on `S × [c, ∞)`, for a
closed convex set `S` with nonempty interior, extends to a smooth map on `S × ℝ`. -/
theorem exists_contDiffOn_extension_Ici {S : Set P} (hS : Convex ℝ S)
    (hSi : (interior S).Nonempty) (hSc : IsClosed S) (c : ℝ) {f : P × ℝ → V}
    (hf : ContDiffOn ℝ ∞ f (S ×ˢ Ici c)) :
    ∃ g : P × ℝ → V, ContDiffOn ℝ ∞ g (S ×ˢ univ) ∧ ∀ p ∈ S, ∀ t, c ≤ t → g (p, t) = f (p, t) := by
  have hflip : ContDiff ℝ ∞ (fun x : P × ℝ => (x.1, c - x.2)) := by fun_prop
  obtain ⟨G, hG, hGf⟩ := exists_contDiffOn_extension_halfSpace hS hSi hSc
    (f := fun x : P × ℝ => f (x.1, c - x.2))
    (hf.comp hflip.contDiffOn fun x hx => ⟨hx.1, by simpa using hx.2⟩)
  refine ⟨fun x => G (x.1, c - x.2),
    hG.comp hflip.contDiffOn fun x hx => ⟨hx.1, mem_univ _⟩, fun p hp t ht => ?_⟩
  simpa using hGf p hp (c - t) (by linarith)

/-- **Seeley's extension theorem** for a strip with parameters: a smooth map on `S × [a, b]`,
for a closed convex set `S` with nonempty interior, extends to a smooth map on `S × ℝ`. -/
theorem exists_contDiffOn_extension_strip_of_convex {S : Set P} (hS : Convex ℝ S)
    (hSi : (interior S).Nonempty) (hSc : IsClosed S) {a b : ℝ} (hab : a < b) {f : P × ℝ → V}
    (hf : ContDiffOn ℝ ∞ f (S ×ˢ Icc a b)) :
    ∃ g : P × ℝ → V, ContDiffOn ℝ ∞ g (S ×ˢ univ) ∧
      ∀ p ∈ S, ∀ t ∈ Icc a b, g (p, t) = f (p, t) := by
  -- a cut-off in `t`: `1` up to `m₁`, `0` from `m₂` on, where `a < m₁ < m₂ < b`
  obtain ⟨m₁, m₂, ham₁, h12, hm₂b⟩ : ∃ m₁ m₂ : ℝ, a < m₁ ∧ m₁ < m₂ ∧ m₂ < b :=
    ⟨a + (b - a) / 3, a + 2 * (b - a) / 3, by linarith, by linarith, by linarith⟩
  set ψ : ℝ → ℝ := fun t => Real.smoothTransition ((m₂ - t) / (m₂ - m₁)) with hψ
  have hψP : ContDiff ℝ ∞ (fun x : P × ℝ => ψ x.2) :=
    Real.smoothTransition.contDiff.comp (by fun_prop)
  have hψ0 : ∀ t, m₂ ≤ t → ψ t = 0 := fun t ht =>
    Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  have hψ1 : ∀ t, t ≤ m₁ → ψ t = 1 := fun t ht =>
    Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))
  -- the piece near `a`, extended by zero above `b`, is smooth on `S × [a, ∞)`
  have h₁ : ContDiffOn ℝ ∞ (fun x : P × ℝ => if x.2 < b then ψ x.2 • f x else 0)
      (S ×ˢ Ici a) := by
    refine contDiffOn_of_locally_contDiffOn fun x hx => ?_
    by_cases hxb : x.2 < b
    · refine ⟨{y | y.2 < b}, isOpen_lt continuous_snd continuous_const, hxb, ?_⟩
      refine ((hψP.contDiffOn.smul hf).mono fun y hy => ⟨hy.1.1, hy.1.2, hy.2.le⟩).congr
        fun y hy => if_pos hy.2
    · refine ⟨{y | m₂ < y.2}, isOpen_lt continuous_const continuous_snd,
        hm₂b.trans_le (not_lt.1 hxb), ?_⟩
      refine (contDiffOn_const (c := (0 : V))).congr fun y hy => ?_
      simp only [hψ0 y.2 (le_of_lt hy.2), zero_smul, ite_self]
  -- the piece near `b`, extended by zero below `a`, is smooth on `S × (-∞, b]`
  have h₂ : ContDiffOn ℝ ∞ (fun x : P × ℝ => if a < x.2 then (1 - ψ x.2) • f x else 0)
      (S ×ˢ Iic b) := by
    refine contDiffOn_of_locally_contDiffOn fun x hx => ?_
    by_cases hxa : a < x.2
    · refine ⟨{y | a < y.2}, isOpen_lt continuous_const continuous_snd, hxa, ?_⟩
      refine (((contDiff_const.sub hψP).contDiffOn.smul hf).mono
        fun y hy => ⟨hy.1.1, hy.2.le, hy.1.2⟩).congr fun y hy => if_pos hy.2
    · refine ⟨{y | y.2 < m₁}, isOpen_lt continuous_snd continuous_const,
        (not_lt.1 hxa).trans_lt ham₁, ?_⟩
      refine (contDiffOn_const (c := (0 : V))).congr fun y hy => ?_
      simp only [hψ1 y.2 (le_of_lt hy.2), sub_self, zero_smul, ite_self]
  obtain ⟨g₁, hg₁, hg₁f⟩ := exists_contDiffOn_extension_Ici hS hSi hSc a h₁
  obtain ⟨g₂, hg₂, hg₂f⟩ := exists_contDiffOn_extension_Iic hS hSi hSc b h₂
  refine ⟨fun x => g₁ x + g₂ x, hg₁.add hg₂, fun p hp t ht => ?_⟩
  simp only [hg₁f p hp t ht.1, hg₂f p hp t ht.2]
  rcases ht.2.eq_or_lt with rfl | htb
  · simp [hab, hψ0 t hm₂b.le]
  rcases ht.1.eq_or_lt with rfl | hta
  · simp [hab, hψ1 a ham₁.le]
  · simp only [if_pos htb, if_pos hta, ← add_smul, add_sub_cancel, one_smul]

/-- **Seeley's extension theorem** for a family of maps on a rectangle: a map on `P × ℝ × ℝ`
that is smooth on `P × [0, 1] × [-1, 1]` agrees there with a smooth map. -/
theorem exists_contDiff_extension_rect (f : P × ℝ × ℝ → V)
    (hf : ContDiffOn ℝ ∞ f (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))) :
    ∃ g : P × ℝ × ℝ → V, ContDiff ℝ ∞ g ∧
      ∀ p, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, g (p, q) = f (p, q) := by
  -- first across `t = ±1`, with parameters `(p, s)` in `P × [0, 1]`
  have hS : Convex ℝ ((univ : Set P) ×ˢ Icc (0 : ℝ) 1) := convex_univ.prod (convex_Icc 0 1)
  have hSi : (interior ((univ : Set P) ×ˢ Icc (0 : ℝ) 1)).Nonempty := by
    rw [interior_prod_eq, interior_univ, interior_Icc]
    exact ⟨(0, 1 / 2), mem_univ _, by norm_num, by norm_num⟩
  have hSc : IsClosed ((univ : Set P) ×ˢ Icc (0 : ℝ) 1) := isClosed_univ.prod isClosed_Icc
  have hassoc : ContDiff ℝ ∞ (fun x : (P × ℝ) × ℝ => (x.1.1, x.1.2, x.2)) := by fun_prop
  obtain ⟨g₁, hg₁, hg₁f⟩ := exists_contDiffOn_extension_strip_of_convex hS hSi hSc
    (a := -1) (b := 1) (by norm_num) (f := fun x : (P × ℝ) × ℝ => f (x.1.1, x.1.2, x.2))
    (hf.comp hassoc.contDiffOn fun x hx => ⟨mem_univ _, hx.1.2, hx.2⟩)
  -- then across `s = 0, 1`, with parameters `(p, t)` in `P × ℝ`
  have hswap : ContDiff ℝ ∞ (fun x : (P × ℝ) × ℝ => ((x.1.1, x.2), x.1.2)) := by fun_prop
  obtain ⟨g₂, hg₂, hg₂f⟩ := exists_contDiffOn_extension_strip_of_convex (P := P × ℝ)
    convex_univ (by rw [interior_univ]; exact univ_nonempty) isClosed_univ
    (a := 0) (b := 1) one_pos (f := fun x : (P × ℝ) × ℝ => g₁ ((x.1.1, x.2), x.1.2))
    (hg₁.comp hswap.contDiffOn fun x hx => ⟨⟨mem_univ _, hx.2⟩, mem_univ _⟩)
  rw [univ_prod_univ, contDiffOn_univ] at hg₂
  have hback : ContDiff ℝ ∞ (fun x : P × ℝ × ℝ => ((x.1, x.2.2), x.2.1)) := by fun_prop
  refine ⟨fun x => g₂ ((x.1, x.2.2), x.2.1), hg₂.comp hback, ?_⟩
  rintro p ⟨s, t⟩ ⟨hs, ht⟩
  exact (hg₂f (p, t) (mem_univ _) s hs).trans (hg₁f (p, s) ⟨mem_univ _, hs⟩ t ht)

/-- **Seeley's extension theorem** for a rectangle: a map on the plane that is smooth on the
closed rectangle `[0, 1] × [-1, 1]` agrees there with a smooth map. -/
theorem exists_contDiff_extension_rect_of_contDiffOn (f : ℝ × ℝ → V)
    (hf : ContDiffOn ℝ ∞ f (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) :
    ∃ g : ℝ × ℝ → V, ContDiff ℝ ∞ g ∧ ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, g q = f q := by
  obtain ⟨g, hg, hgf⟩ := exists_contDiff_extension_rect (P := PUnit.{u + 1})
    (fun x => f x.2) (hf.comp contDiff_snd.contDiffOn fun x hx => hx.2)
  exact ⟨fun q => g (PUnit.unit, q), hg.comp (by fun_prop), fun q hq => hgf PUnit.unit q hq⟩

/-- **Seeley's extension theorem** for a family of maps on an interval: a map on `P × ℝ` that
is smooth on `P × [-1, 1]` agrees there with a smooth map. -/
theorem exists_contDiff_extension_strip (f : P × ℝ → V)
    (hf : ContDiffOn ℝ ∞ f (univ ×ˢ Icc (-1 : ℝ) 1)) :
    ∃ g : P × ℝ → V, ContDiff ℝ ∞ g ∧ ∀ p t, |t| ≤ 1 → g (p, t) = f (p, t) := by
  obtain ⟨g, hg, hgf⟩ := exists_contDiffOn_extension_strip_of_convex convex_univ
    (by rw [interior_univ]; exact univ_nonempty) isClosed_univ (a := -1) (b := 1)
    (by norm_num) hf
  rw [univ_prod_univ, contDiffOn_univ] at hg
  exact ⟨g, hg, fun p t ht => hgf p (mem_univ _) t (abs_le.1 ht)⟩

end SeeleyExtension
