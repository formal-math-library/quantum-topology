import Canon.AlgebraicTopology.TQFT.ModularFunctor.StandardSurface.Construction.Existence

/-!
# The charted punctured spheres and their rotation

The charted surface of `exists_chart` is the realisation of a triangulation with a rotational
symmetry, which moves each boundary circle to the next one. The simplicial map of that symmetry
is a homeomorphism of extended surfaces (`exists_chart_rotation`): a homeomorphism that permutes
the parametrised boundary circles cyclically. As in `Existence`, nothing here refers to the
structure `ModularFunctor.StandardSurface`.
-/

noncomputable section
open Set Topology Complex ComplexConjugate ExtendedSurface ModularFunctor
open scoped Real unitInterval Classical

namespace StandardSurfaceConstruction

/-- For every `n ≥ 1` the data of `exists_chart` can be chosen together with a homeomorphism `ρ`
of the extended surface `Y` onto itself that takes the `j`-th boundary circle, with its
parametrisation, to the next one, numbered `finRotate n j`. -/
theorem exists_chart_rotation (n : ℕ) (hn : 0 < n) : ∃ (Y : ExtendedSurface)
    (κ : stdPLCircle ≃ Circle) (e : Y.carrier ≃ₜ Raw.modelSurface n) (ν : Fin n ≃ Y.boundaryIndex),
    (∀ (x : stdPLCircle) (k : Fin (2 + 1)), (x : Fin (2 + 1) →₀ ℝ) = Finsupp.single k 1 →
      κ x = Circle.exp (2 * π * (k : ℕ) / 3)) ∧
    (∀ t : stdPLCircle, (κ (stdPLCircle.reflect t) : ℂ) = conj (κ t : ℂ)) ∧
    (∀ j t, (e (Y.param (ν j) t) : ℂ) = Raw.modelParam n j (κ t)) ∧
    Y.form = 0 ∧
    ∃ ρ : Homeo Y Y, ∀ j t,
      ρ.toHomeomorph (Y.param (ν j) t) = Y.param (ν (finRotate n j)) t := by
  obtain ⟨Y, R, e, hf, -, hp, -, -⟩ := Raw.ChartEx_h n hn
  obtain ⟨κ₀, hκ⟩ := CircLaws_h.1
  obtain ⟨hK, -, hpos⟩ := KnGood_h n hn
  obtain ⟨ρ, -, hpar⟩ := simpPos RealFacts_h (Vx n) (Fin n) (Vx n) (Fin n) (Kn n) (Kn n) Y Y R R
    (rotV n) (finRotate n) hK hK hpos (fun _ _ => rfl) hf hf
  refine ⟨Y, κ₀, e, R.idx, fun x k hx => ?_, fun t => ?_, fun j t => ?_, hf, ρ, hpar⟩
  · rw [hκ, circ, CircLaws_h.2.2.1 x k hx]
  · rw [hκ, hκ, CircLaws_h.2.2.2 t, Circle.coe_inv_eq_conj]
  · rw [hκ]; exact hp j t

end StandardSurfaceConstruction

end
