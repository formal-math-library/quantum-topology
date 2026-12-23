/-
Every system of curves of a plane diagram carries overcrossings that make it a diagram of the
trivial link.
-/
import Canon.Diagram.Projection
import Canon.Lemmas.Diagram.OfLink
import Canon.Lemmas.Diagram.PlaneLift
import Canon.Lemmas.Knot.CosineHeight
import Mathlib.Analysis.Real.Cardinality

/-!
# Unknotting a plane diagram by crossing changes

Let `D` be a plane diagram with `n` components.  Give the point of parameter `s` of the `i`-th
component the height `3 i + cos (s - b i)`.  For base parameters `b i` in general position the two
branches through every crossing have different heights, the curves of `D` at these heights form a
link in `ℝ³`, and this link is trivial (`Knot.isotopic_unlink_of_height_eq`).  So the curves of
`D`, with the higher branch chosen at every crossing, are a diagram of the trivial link: every
plane diagram becomes a diagram of the trivial link after some of its crossings are changed.

## Main results

* `Diagram.PlaneDiagram.exists_cosHeight_base`: base parameters in general position exist.
* `Diagram.PlaneDiagram.exists_isDiagramOf_unlink_of_base`: the diagram of the trivial link on the
  curves of `D` that belongs to given base parameters.
* `Diagram.PlaneDiagram.exists_isDiagramOf_unlink`: the curves of every plane diagram underlie a
  diagram of the trivial link.
-/

open scoped Manifold ContDiff Real

namespace Diagram

namespace PlaneDiagram

variable {n : ℕ}

/-- The parameters at which a component of a plane diagram passes through a crossing form a
countable set. -/
theorem countable_crossingParams (D : PlaneDiagram n) (i : Fin n) :
    {s : ℝ | ∃ j t, D i s = D j t ∧ ¬ SameParam i j s t}.Countable := by
  have hp : (0 : ℝ) < 2 * π := by positivity
  have hfin : {s : ℝ | s ∈ Set.Ico 0 (2 * π) ∧
      ∃ j t, D i s = D j t ∧ ¬ SameParam i j s t}.Finite :=
    D.finite_crossingParams.preimage (f := fun s : ℝ => (i, s))
      (fun s _ s' _ hss => (Prod.mk.inj hss).2)
  refine Set.Countable.mono ?_ (Set.countable_iUnion fun m : ℤ =>
    (hfin.countable.image fun x : ℝ => x + m • (2 * π)))
  rintro s ⟨j, t, hst, hne⟩
  rw [Set.mem_iUnion]
  refine ⟨toIcoDiv hp 0 s, s - toIcoDiv hp 0 s • (2 * π), ⟨?_, j, t, ?_, ?_⟩, by ring⟩
  · have hmem := sub_toIcoDiv_zsmul_mem_Ico hp 0 s
    rwa [zero_add] at hmem
  · rw [(D.periodic i).sub_zsmul_eq]
    exact hst
  · rwa [sameParam_sub_zsmul_left]

/-- **Base parameters in general position.**  For every plane diagram there are base parameters
`b i` on its components such that the two parameters `s`, `t` of a crossing of a component with
itself never have the same height `cos (s - b i) = cos (t - b i)`. -/
theorem exists_cosHeight_base (D : PlaneDiagram n) :
    ∃ b : Fin n → ℝ, ∀ i s t, D i s = D i t → ¬ SameParam i i s t →
      Real.cos (s - b i) ≠ Real.cos (t - b i) := by
  have key : ∀ i : Fin n, ∃ b : ℝ, ∀ s t, D i s = D i t → ¬ SameParam i i s t →
      Real.cos (s - b) ≠ Real.cos (t - b) := by
    intro i
    set C : Set ℝ := {s : ℝ | ∃ j t, D i s = D j t ∧ ¬ SameParam i j s t} with hC
    have hcount : ((fun x : (ℝ × ℝ) × ℤ => (x.1.1 + x.1.2) / 2 - x.2 * π) ''
        ((C ×ˢ C) ×ˢ Set.univ)).Countable :=
      (((D.countable_crossingParams i).prod (D.countable_crossingParams i)).prod
        Set.countable_univ).image _
    obtain ⟨b, hb⟩ : ∃ b : ℝ, b ∉ (fun x : (ℝ × ℝ) × ℤ => (x.1.1 + x.1.2) / 2 - x.2 * π) ''
        ((C ×ˢ C) ×ˢ Set.univ) := by
      by_contra h
      push Not at h
      exact Set.not_countable_univ ((Set.eq_univ_of_forall h) ▸ hcount)
    refine ⟨b, fun s t hst hne hcos => hb ?_⟩
    obtain ⟨k, hk | hk⟩ := Real.cos_eq_cos_iff.1 hcos
    · exact absurd ⟨rfl, -k, by push_cast; linarith⟩ hne
    · refine ⟨((s, t), k), ⟨⟨⟨i, t, hst, hne⟩, ⟨i, s, hst.symm, fun h => hne h.symm⟩⟩,
        Set.mem_univ _⟩, ?_⟩
      show (s + t) / 2 - k * π = b
      linarith
  choose b hb using key
  exact ⟨b, hb⟩

/-- **The diagram of the trivial link on given curves.**  Let `b i` be base parameters on the
components of a plane diagram `D` such that the two branches through a crossing of a component
with itself have different heights `cos (s - b i)`.  Then the curves of `D`, with the branch of
larger height `3 i + cos (s - b i)` chosen at every crossing, form a diagram of the trivial
link. -/
theorem exists_isDiagramOf_unlink_of_base (D : PlaneDiagram n) (b : Fin n → ℝ)
    (hb : ∀ i s t, D i s = D i t → ¬ SameParam i i s t →
      Real.cos (s - b i) ≠ Real.cos (t - b i)) :
    ∃ D' : PlaneDiagram n, (∀ i t, D' i t = D i t) ∧
      (∀ i s, D'.IsOver i s ↔ ∃ j t, D i s = D j t ∧ ¬ SameParam i j s t ∧
        3 * ((j : ℕ) : ℝ) + Real.cos (t - b j) < 3 * ((i : ℕ) : ℝ) + Real.cos (s - b i)) ∧
      D'.IsDiagramOf (Knot.unlink n) := by
  -- the curves of `D` at the heights `3 i + cos (s - b i)`
  set γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3) := fun i s =>
    !₂[D i s 0, D i s 1, 3 * ((i : ℕ) : ℝ) + Real.cos (s - b i)] with hγ
  have hv : ∀ i s, vertProj (γ i s) = D i s := by
    intro i s
    ext k
    fin_cases k <;> simp [vertProj, hγ]
  have hz : ∀ i s, γ i s 2 = 3 * ((i : ℕ) : ℝ) + Real.cos (s - b i) := fun i s => by simp [hγ]
  have hsmooth : ∀ i, ContDiff ℝ ∞ (γ i) := by
    intro i
    rw [contDiff_euclidean]
    intro k
    fin_cases k
    · simpa [hγ] using contDiff_euclidean.1 (D.contDiff i) 0
    · simpa [hγ] using contDiff_euclidean.1 (D.contDiff i) 1
    · have : ContDiff ℝ ∞ fun s : ℝ => 3 * ((i : ℕ) : ℝ) + Real.cos (s - b i) :=
        contDiff_const.add (Real.contDiff_cos.comp (contDiff_id.sub contDiff_const))
      simpa [hγ] using this
  have hvderiv : ∀ i t, vertProj (deriv (γ i) t) = deriv (D i) t := by
    intro i t
    rw [← deriv_vertProj_comp ((hsmooth i).differentiable (by simp) t)]
    congr 1
    exact funext (hv i)
  have hper : ∀ i, Function.Periodic (γ i) (2 * π) := by
    intro i s
    simp only [hγ]
    rw [D.periodic i s, show s + 2 * π - b i = s - b i + 2 * π by ring, Real.cos_add_two_pi]
  have hderiv : ∀ i t, deriv (γ i) t ≠ 0 := by
    intro i t h
    apply D.deriv_ne_zero i t
    rw [← hvderiv, h]
    ext k
    fin_cases k <;> simp [vertProj]
  have hinj : ∀ i j s t, γ i s = γ j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * π) := by
    intro i j s t h
    have h1 : D i s = D j t := by rw [← hv, ← hv, h]
    have h2 : 3 * ((i : ℕ) : ℝ) + Real.cos (s - b i) = 3 * ((j : ℕ) : ℝ) + Real.cos (t - b j) := by
      rw [← hz, ← hz, h]
    obtain ⟨hij, hcos⟩ := Knot.eq_of_cosHeight_eq h2
    have hij' : i = j := Fin.ext hij
    subst hij'
    by_contra hne
    exact hb i s t h1 hne hcos
  set L := Knot.Link.ofContDiff γ hsmooth hper hderiv hinj with hL
  have hLv : ∀ i s, vertProj (L i s) = D i s := hv
  have himm : ∀ i t, vertProj (deriv (L i) t) ≠ 0 := by
    intro i t
    show vertProj (deriv (γ i) t) ≠ 0
    rw [hvderiv]
    exact D.deriv_ne_zero i t
  have htrans : ∀ i j s t, vertProj (L i s) = vertProj (L j t) → ¬ SameParam i j s t →
      LinearIndependent ℝ ![vertProj (deriv (L i) s), vertProj (deriv (L j) t)] := by
    intro i j s t h hne
    show LinearIndependent ℝ ![vertProj (deriv (γ i) s), vertProj (deriv (γ j) t)]
    rw [hvderiv, hvderiv]
    rw [hLv, hLv] at h
    exact D.transversal h hne
  have htriple : ∀ i j k s t u, vertProj (L i s) = vertProj (L j t) →
      vertProj (L j t) = vertProj (L k u) →
      SameParam i j s t ∨ SameParam j k t u ∨ SameParam i k s u := by
    intro i j k s t u h h'
    rw [hLv, hLv] at h h'
    exact D.no_triple h h'
  refine ⟨ofLink L himm htrans htriple, fun i t => hLv i t, fun i s => ?_,
    ⟨L, (Knot.isotopic_unlink_of_height_eq L b hz).symm,
      isProjectionOf_ofLink L himm htrans htriple⟩⟩
  rw [isOver_ofLink_iff]
  refine exists_congr fun j => exists_congr fun t => ?_
  rw [hLv, hLv]
  show _ ∧ _ ∧ γ j t 2 < γ i s 2 ↔ _
  rw [hz, hz]

/-- **Unknotting by crossing changes.**  The curves of every plane diagram with `n` components
carry a choice of overcrossings that makes them a diagram of the trivial link with `n`
components. -/
theorem exists_isDiagramOf_unlink (D : PlaneDiagram n) :
    ∃ D' : PlaneDiagram n, (∀ i t, D' i t = D i t) ∧ D'.IsDiagramOf (Knot.unlink n) := by
  obtain ⟨b, hb⟩ := D.exists_cosHeight_base
  obtain ⟨D', h1, -, h2⟩ := D.exists_isDiagramOf_unlink_of_base b hb
  exact ⟨D', h1, h2⟩

end PlaneDiagram

end Diagram
