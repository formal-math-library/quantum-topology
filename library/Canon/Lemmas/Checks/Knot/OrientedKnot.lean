/-
Ambient isotopy of oriented knots refines ambient isotopy of knots as subsets of space.
-/
import Canon.Lemmas.Knot.LinkAmbientCircle
import Canon.Lemmas.Knot.LinkAmbientOrient

/-!
# Knots with and without a direction

For Hass, Lagarias and Pippenger a knot is an embedded circle, identified with its image, and two
knots are equivalent if a homotopy `h t` of space, each `h t` a homeomorphism and `h 0` the
identity, ends with a map that carries the first image onto the second.  The library compares
parametrised knots and respects their directions.  The two relations differ by the choice of a
direction and by nothing else.

## Main result

* `Checks.OrientedKnot.exists_homotopy_image_eq_iff`
-/

open Knot

namespace Checks.OrientedKnot

variable {M : Type*} [TopologicalSpace M] [T2Space M]

/-- **Equivalence of knots without a direction.**  Let `γ` and `γ'` be embedded circles in a
Hausdorff space, such as `ℝ³`.  There is a homotopy `h` from the identity through homeomorphisms
at whose end the image of `γ` lies on the image of `γ'` exactly when `γ` is ambient isotopic to
`γ'` as an oriented knot after it is run forwards or backwards. -/
theorem exists_homotopy_image_eq_iff {γ γ' : Circle → M} (hγ : Continuous γ)
    (hi : Function.Injective γ) (hγ' : Continuous γ') (hi' : Function.Injective γ') :
    (∃ h : unitInterval × M → M, Continuous h ∧ (∀ x, h (0, x) = x) ∧
        (∀ t, IsHomeomorph fun x => h (t, x)) ∧
        (fun x => h (1, x)) '' Set.range γ = Set.range γ') ↔
      OrientedAmbientIsotopic γ γ' ∨ OrientedAmbientIsotopic (fun z => γ z⁻¹) γ' := by
  have hperiod (δ : Circle → M) :
      Function.Periodic (fun t : ℝ => δ (Circle.exp t)) (2 * Real.pi) := fun t => by simp
  have hdouble {δ : Circle → M} (hδ : Function.Injective δ) (i j : Fin 1) (s t : ℝ)
      (h : δ (Circle.exp s) = δ (Circle.exp t)) :
      i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (hδ h)
    exact ⟨Subsingleton.elim i j, k, by linarith⟩
  have hrange (δ : Circle → M) :
      ⋃ _ : Fin 1, Set.range (fun t : ℝ => δ (Circle.exp t)) = Set.range δ := by
    rw [Set.iUnion_const]
    exact Circle.exp_surjective.range_comp δ
  have key := ambientIsotopic_iUnion_range_iff_exists_flip
    (γ := fun (_ : Fin 1) t => γ (Circle.exp t)) (γ' := fun (_ : Fin 1) t => γ' (Circle.exp t))
    (fun _ => by fun_prop) (fun _ => hperiod γ) (hdouble hi) (fun _ => by fun_prop)
    (fun _ => hperiod γ') (hdouble hi')
  rw [hrange, hrange] at key
  have hpage : (∃ h : unitInterval × M → M, Continuous h ∧ (∀ x, h (0, x) = x) ∧
      (∀ t, IsHomeomorph fun x => h (t, x)) ∧
      (fun x => h (1, x)) '' Set.range γ = Set.range γ') ↔
      AmbientIsotopic (Set.range γ) (Set.range γ') := by
    constructor
    · rintro ⟨h, hc, h0, hh, h1⟩
      exact ⟨fun t => (hh t).homeomorph _, hc, Homeomorph.ext h0, h1⟩
    · rintro ⟨h, hc, h0, h1⟩
      exact ⟨fun p => h p.1 p.2, hc, fun x => congrArg (· x) h0, fun t => (h t).isHomeomorph, h1⟩
  rw [hpage, key, ← orientedLinkAmbientIsotopic_circle_iff,
    ← orientedLinkAmbientIsotopic_circle_iff]
  constructor
  · rintro ⟨ε, h⟩
    rw [show ε = fun _ => ε 0 from funext fun i => congrArg ε (Subsingleton.elim i 0)] at h
    cases hε : ε 0
    · exact .inl (by simpa [hε, Link.flip] using h)
    · exact .inr (by simpa [hε, Link.flip] using h)
  · rintro (h | h)
    · exact ⟨fun _ => false, by simpa [Link.flip] using h⟩
    · exact ⟨fun _ => true, by simpa [Link.flip] using h⟩

end Checks.OrientedKnot
