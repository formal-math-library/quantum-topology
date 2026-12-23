import Canon.AlgebraicTopology.Spectrum.RingSpectrum.Ek
import Canon.Lemmas.ComplementaryLemmas.LittleCubesTower.ExchangedProduct
import Canon.Lemmas.ComplementaryLemmas.LittleCubesTower.HomotopicEdges
import Canon.Lemmas.ComplementaryLemmas.LittleCubesTower.Inclusions
import Canon.Lemmas.ComplementaryLemmas.LittleCubesTower.PairsOfCubes
import Canon.Lemmas.InfinityCat.FinPointedQuasicategory

/-!
# The products of a tower of little cubes are commutative

In a tower of operads of little cubes any two operations with two inputs on one object are
homotopic, from the level two on.  In particular the product is homotopic to the product with its
factors exchanged.  In the associative operad, the level one, these two are different.

## Main results

* `ComplementaryLemmas.LittleCubesTower.exists_two_simplex`: the homotopy.
* `ComplementaryLemmas.LittleCubesTower.exists_not_two_simplex`: in the level one there is none.
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat

noncomputable section

namespace ComplementaryLemmas.LittleCubesTower

variable (T : SSet.LittleCubesTower.{u}) {k : ℕ}

/-- An operation with two inputs goes to an operation with two inputs of the little cubes. -/
theorem exists_hom_of_isMultimorphism {e : (T.operad k) _⦋1⦌} (he : IsMultimorphism (T.proj k) e)
    (h : (T.proj k).app _ ((T.operad k).δ 1 e) = finStarVertex 2) :
    ∃ f : CubeFam.Hom k 2 1, (∀ i, f.index i ≠ none) ∧
      (T.toCubes k).app _ e = ULift.up (LittleCubesOperad.edge f) := by
  obtain ⟨m, n, f, hf⟩ := exists_hom_of_edge ((T.toCubes k).app _ e)
  have hp := T.toCubes_proj k e f hf
  have h₁ : (T.proj k).app _ ((T.operad k).δ 1 e) = finStarVertex m := by
    rw [δ_naturality_apply, hp]
    exact congrArg ULift.up (ComposableArrows.ext₀ rfl)
  have h₀ : (T.proj k).app _ ((T.operad k).δ 0 e) = finStarVertex n := by
    rw [δ_naturality_apply, hp]
    exact congrArg ULift.up (ComposableArrows.ext₀ rfl)
  obtain rfl := finStarVertex_injective (h₁.symm.trans h)
  obtain rfl := finStarVertex_injective (h₀.symm.trans he.2)
  have ha : FinPointed.IsActive (FinPointed.ofPartial f.index) :=
    (congrArg (fun x : finPointedNerve.{u} _⦋1⦌ => FinPointed.IsActive x.down.hom) hp).mp he.1
  exact ⟨f, fun i hi => Option.some_ne_none i (ha (some i) hi), hf⟩

/-- **The products are commutative**: from the level two on, any two operations with two inputs on
one object are homotopic. -/
theorem exists_two_simplex {e e' : (T.operad (k + 2)) _⦋1⦌}
    (he : IsMultimorphism (T.proj (k + 2)) e) (he' : IsMultimorphism (T.proj (k + 2)) e')
    (h : (T.proj (k + 2)).app _ ((T.operad (k + 2)).δ 1 e) = finStarVertex 2)
    (hee' : (T.operad (k + 2)).δ 1 e = (T.operad (k + 2)).δ 1 e') :
    ∃ s : (T.operad (k + 2)) _⦋2⦌, (T.operad (k + 2)).δ 2 s = e ∧ (T.operad (k + 2)).δ 1 s = e' ∧
      (T.operad (k + 2)).δ 0 s = (T.operad (k + 2)).σ 0 (T.colour (k + 2)) := by
  have := quasicategory_of_innerFibrations_finPointedNerve _ (T.isInfinityOperad (k + 2)).1
  obtain ⟨f, hf, hf'⟩ := exists_hom_of_isMultimorphism T he h
  obtain ⟨g, hg, hg'⟩ := exists_hom_of_isMultimorphism T he' (hee' ▸ h)
  obtain ⟨s, h₀, h₁, h₂⟩ :=
    (LittleCubesOperad.exists_two_simplex_iff_joined g f).2 (joined_of_active hg hf)
  let a : SSet.Edge ((T.operad (k + 2)).δ 1 e) (T.colour (k + 2)) :=
    .mk e rfl (T.colour_unique _ _ he.2)
  let b : SSet.Edge ((T.operad (k + 2)).δ 1 e) (T.colour (k + 2)) :=
    .mk e' hee'.symm (T.colour_unique _ _ he'.2)
  have hc : (T.toCubes (k + 2)).app _ (T.colour (k + 2)) = vertex (k + 2) 1 := by
    rw [← a.tgt_eq, δ_naturality_apply]
    exact (congrArg _ hf').trans (congrArg ULift.up (LittleCubesOperad.δ_zero_edge f))
  obtain ⟨t⟩ := nonempty_compStruct_of_map (T.isCategoricalEquivalence_toCubes (k + 2))
    (e := a) (e' := b) (.mk (ULift.up s) ((congrArg ULift.up h₂).trans hf'.symm)
      ((congrArg ULift.up (h₀.trans (LittleCubesOperad.σ_zero_vertex 1).symm)).trans
        (congrArg ((LittleCubesOperad.lift.{u} (k + 2)).σ 0) hc.symm))
      ((congrArg ULift.up h₁).trans hg'.symm))
  exact ⟨t.simplex, t.d₂, t.d₁, t.d₀⟩

/-- In the level one the product and the product with its factors exchanged are not homotopic. -/
theorem exists_not_two_simplex : ∃ e e' : (T.operad 1) _⦋1⦌, IsMultimorphism (T.proj 1) e ∧
    IsMultimorphism (T.proj 1) e' ∧ (T.proj 1).app _ ((T.operad 1).δ 1 e) = finStarVertex 2 ∧
      (T.operad 1).δ 1 e = (T.operad 1).δ 1 e' ∧ ∀ s, (T.operad 1).δ 2 s = e →
        (T.operad 1).δ 1 s = e' → (T.operad 1).δ 0 s ≠ (T.operad 1).σ 0 (T.colour 1) :=
  exists_not_homotopic T.assSection_toAss T.assSection_proj _

end ComplementaryLemmas.LittleCubesTower

end
