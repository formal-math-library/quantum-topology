import Canon.Knot.Arf
import Canon.Lemmas.Checks.ArfLink.Homology
import Canon.Lemmas.Links2.Knot.SeifertForm

/-!
# The quadratic form of a Seifert matrix, by closed curves

The quadratic form modulo two of a Seifert matrix lives on the first homology of the surface with
coefficients in `ZMod 2`.  At the class of a smooth closed curve it is the linking number of the
curve with its push-off.

## Main results

* `Checks.ArfLink.exists_quadraticForm`: the values of the form.
* `Checks.ArfLink.arfInvariant_eq_of_equiv`: forms with the same values have the same Arf invariant.
-/

open FundamentalGroup SeifertArf Set Metric Knot Filter
open scoped TensorProduct Manifold ContDiff Topology

noncomputable section

namespace Checks.ArfLink

/-- Forms with the same values have the same Arf invariant. -/
theorem arfInvariant_eq_of_equiv {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    [AddCommGroup W] [Module (ZMod 2) W] [Fintype W] {Q : QuadraticForm (ZMod 2) V}
    {Q' : QuadraticForm (ZMod 2) W} (e : V ≃ W) (h : ∀ v, Q' (e v) = Q v) :
    QuadraticForm.arfInvariant Q = QuadraticForm.arfInvariant Q' := by
  have key : ∀ a : ZMod 2, (Finset.univ.filter fun v => Q v = a).card =
      (Finset.univ.filter fun w => Q' w = a).card := fun a =>
    Finset.card_equiv e fun v => by simp [h]
  simp only [QuadraticForm.arfInvariant, key]

/-- Over the field with two elements a vector is determined by its span. -/
theorem eq_of_span_eq {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] {x y : V}
    (h : Submodule.span (ZMod 2) {x} = Submodule.span (ZMod 2) {y}) : x = y := by
  obtain ⟨u, hu⟩ := Submodule.span_singleton_eq_span_singleton.1 h
  rwa [Subsingleton.elim u 1, one_smul] at hu

variable {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {F : Set (EuclideanSpace ℝ (Fin 3))}
  {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- **The form of a Seifert matrix, by closed curves.**  Its value at the class of a smooth closed
curve is the linking number of the curve with its push-off. -/
theorem exists_quadraticForm (hF : IsSeifertMatrix.IsOrientedSurface L F ν) {r : ℕ}
    {S : Matrix (Fin r) (Fin r) ℤ} (hS : IsSeifertMatrix.OnSurface F ν S) :
    ∃ (e : AlgebraicTopology.singularHomology (ZMod 2) 1 F ≃ₗ[ZMod 2] (Fin r → ZMod 2)),
      ∀ (C : C(Circle, F)) (x : AlgebraicTopology.singularHomology (ZMod 2) 1 F),
        ContDiff ℝ ∞ (fun t : ℝ => (C (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) →
        LinearMap.range (homologyMap C) = Submodule.span (ZMod 2) {x} →
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), Matrix.toQuadraticForm' (S.map (Int.cast : ℤ → ZMod 2)) (e x) =
          (curveLinkingNumber (fun t => C (Circle.exp t))
            (IsSeifertMatrix.pushOff ν ε fun t => C (Circle.exp t)) : ZMod 2) := by
  obtain ⟨x₀, a, b, ha, hb, hS⟩ := hS
  have : ConnectedSpace F := by
    obtain ⟨⟨g, hg⟩, -⟩ := hF
    exact hg.connectedSpace
  have := pathConnectedSpace_of_surface hF.2.1 hF.2.2.1
  obtain ⟨V, hV⟩ := Published2.SeifertForm.exists_bilinForm hF a b ha hb
  obtain ⟨Φ, hΦ⟩ := exists_equiv_range_homologyMap x₀
  refine ⟨Φ.symm.trans (b.baseChange (ZMod 2)).equivFun, fun C x hC hx => ?_⟩
  obtain ⟨g, hg⟩ := exists_representsLoop x₀ C
  obtain rfl : x = Φ (1 ⊗ₜ Additive.ofMul (Abelianization.of g)) :=
    eq_of_span_eq (hx.symm.trans (hΦ C g hg))
  have hVS : V = Matrix.toBilin b S := LinearMap.BilinForm.ext_basis b fun i j => by
    obtain ⟨gi, hgi, hbi⟩ := hb i
    obtain ⟨gj, hgj, hbj⟩ := hb j
    obtain ⟨ε, h1, h2⟩ := ((hV (a i) (a j) gi gj (ha i) (ha j) hgi hgj).and hS).exists
    rw [hbi, hbj, h1, ← h2 i j, ← hbi, ← hbj, Matrix.toBilin_apply]
    simp [Finsupp.single_apply]
  filter_upwards [hV C C g g hC hC hg hg] with ε hε
  rw [← hε, hVS, Matrix.toBilin_apply]
  simp [Matrix.toQuadraticForm', Matrix.toLinearMap₂'_apply]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

end Checks.ArfLink
