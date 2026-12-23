/-
Lines of a labelled complex, and piecewise linearity at a point of a set.
-/
import Canon.Lemmas.DefectTQFT.Bord.TopIso

/-!
# Maps that are piecewise linear on a set near a point

A homeomorphism is made piecewise linear on the strata of one index after the other, near more and
more points.  These are the notions for the steps.

## Main definitions

* `DefectTQFT.StratifiedComplex.IsPLOnAt g A x`: the map `g` is piecewise linear on `A` near `x`.
* `DefectTQFT.StratifiedComplex.lines P`: the points of index at most one.
-/

open Set Topology Filter

universe u

namespace DefectTQFT.StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {P Q : StratifiedComplex L c}
  {g g' : P.Space → Q.Space} {A B : Set P.Space} {x : P.Space}

/-- The map `g` is piecewise linear on the set `A` near its point `x`. -/
def IsPLOnAt (g : P.Space → Q.Space) (A : Set P.Space) (x : P.Space) : Prop :=
  ∀ hx : x ∈ A, PL.IsAffineSelectionAt (fun y : A => y.1.1) (fun y : A => (g y).1) ⟨x, hx⟩

/-- The points of index at most one. -/
def lines (P : StratifiedComplex L c) : Set P.Space :=
  {x | ∃ y, P.labelAt x = some y ∧ (y.1 : ℕ) ≤ 1}

/-- Piecewise linearity on a set near a point, in terms of the points of the set. -/
theorem isPLOnAt_iff (hx : x ∈ A) : IsPLOnAt g A x ↔
    ∃ G : Finset ((ℕ → ℝ) →ᵃ[ℝ] ℕ → ℝ), ∀ᶠ y in 𝓝 x, y ∈ A → ∃ f ∈ G, (g y).1 = f y.1 := by
  constructor
  · intro h
    obtain ⟨u, hu, G, hG⟩ := h hx
    rw [nhds_subtype_eq_comap, mem_comap] at hu
    obtain ⟨v, hv, hvu⟩ := hu
    exact ⟨G, mem_of_superset hv fun y hy hyA => hG ⟨y, hyA⟩ (hvu hy)⟩
  · rintro ⟨G, hG⟩ _
    exact ⟨_, continuous_subtype_val.continuousAt.preimage_mem_nhds hG, G, fun y hy => hy y.2⟩

/-- Maps that agree on the set near the point are piecewise linear there together. -/
theorem IsPLOnAt.congr (h : IsPLOnAt g A x) (hg : ∀ᶠ y in 𝓝 x, y ∈ A → g' y = g y) :
    IsPLOnAt g' A x := fun hx => by
  obtain ⟨G, hG⟩ := (isPLOnAt_iff hx).1 h
  refine (isPLOnAt_iff hx).2 ⟨G, ?_⟩ hx
  filter_upwards [hG, hg] with y h1 h2 hy
  rw [h2 hy]
  exact h1 hy

/-- Piecewise linearity on a set gives that on the sets which are smaller near the point. -/
theorem IsPLOnAt.mono (h : IsPLOnAt g A x) (hx : x ∈ A) (hAB : ∀ᶠ y in 𝓝 x, y ∈ B → y ∈ A) :
    IsPLOnAt g B x := fun hxB => by
  obtain ⟨G, hG⟩ := (isPLOnAt_iff hx).1 h
  refine (isPLOnAt_iff hxB).2 ⟨G, ?_⟩ hxB
  filter_upwards [hG, hAB] with y h1 h2 hy
  exact h1 (h2 hy)

/-- Near a point, piecewise linearity on finitely many sets is that on sets which they cover. -/
theorem isPLOnAt_of_cover {ι : Type*} (s : Finset ι) {A : ι → Set P.Space}
    (h : ∀ i ∈ s, x ∈ A i ∧ IsPLOnAt g (A i) x) (hB : ∀ᶠ y in 𝓝 x, y ∈ B → ∃ i ∈ s, y ∈ A i) :
    IsPLOnAt g B x := fun hx => by
  classical
  choose! G hG using fun i hi => (isPLOnAt_iff (h i hi).1).1 (h i hi).2
  refine (isPLOnAt_iff hx).2 ⟨s.biUnion G, ?_⟩ hx
  filter_upwards [hB, (Finset.eventually_all s).2 hG] with y h1 h2 hy
  obtain ⟨i, hi, hyi⟩ := h1 hy
  obtain ⟨f, hf, hyf⟩ := h2 i hi hyi
  exact ⟨f, Finset.mem_biUnion.2 ⟨i, hi, hf⟩, hyf⟩

end DefectTQFT.StratifiedComplex
