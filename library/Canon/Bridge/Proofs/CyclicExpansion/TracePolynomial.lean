import Canon.Bridge.Proofs.CyclicExpansion.Values
import Canon.Bridge.Proofs.WRT.LinkTraceValue
import Canon.CyclicExpansion.LinkPolynomial
import Canon.Other.Proofs.QuantumInvariant.WRT.TracePolynomial

/-!
# The polynomial of a banded link read from a presentation

The polynomial of a cyclic expansion of the normalised traces of a banded link with one colour is
the trace polynomial of every diagram that presents the banded link.

## Main results

* `CyclicExpansion.HasCyclicExpansionWith.isTracePolynomial`: the comparison.
-/

noncomputable section

open scoped Manifold ContDiff

namespace CyclicExpansion

open Polynomial

/-- The polynomial of a cyclic expansion of the traces of a banded link with one colour `c ≥ 1` is
the trace polynomial at the colour `c` of every diagram presenting the banded link. -/
theorem HasCyclicExpansionWith.isTracePolynomial {M : Canon.ClosedOrientedManifold 3}
    [ConnectedSpace M.carrier] {k : ℕ} {K : Knot.Link (𝓡 3) M.carrier k} {TK : Knot.Tube K}
    {c : ℕ} (hc : 1 ≤ c) {P : LaurentPolynomial ℤ}
    {tr : (p : ℕ) → AdjoinRoot (cyclotomic (2 * p) ℚ)} (hwith : HasCyclicExpansionWith tr P)
    (htr : ∀ r : ℕ, 3 ≤ r → ∀ A : (AdjoinRoot (cyclotomic (2 * (2 * r)) ℚ))ˣ,
      (A : AdjoinRoot (cyclotomic (2 * (2 * r)) ℚ)) = AdjoinRoot.root _ →
      WRT.IsColouredLinkTrace A r (Manifold.Orientation.ofOther M.orientation) TK (fun _ => c)
        (tr (2 * r)))
    {D₀ : Canon.LinkDiagram} {S₀ : Finset D₀.Component}
    (hD₀ : M.IsLinkPresentedBy TK.radiusLink D₀ S₀) :
    D₀.IsTracePolynomial S₀ c P := by
  classical
  let t : ℕ → ℂˣ → ℂ := fun p a =>
    if ha : (cyclotomic (2 * p) ℚ).eval₂ (algebraMap ℚ ℂ) (a : ℂ) = 0 then
      AdjoinRoot.lift _ _ ha (tr p) else 0
  have hroot : ∀ p, p ≠ 0 → ∀ a : ℂˣ, IsPrimitiveRoot a (2 * p) →
      (cyclotomic (2 * p) ℚ).eval₂ (algebraMap ℚ ℂ) (a : ℂ) = 0 := fun p hp a ha => by
    have h' := (ha.map_of_injective Units.coeHom_injective).isRoot_cyclotomic (by omega : 0 < 2 * p)
    rw [← map_cyclotomic (2 * p) (algebraMap ℚ ℂ), IsRoot, eval_map] at h'
    exact h'
  refine ⟨t, fun p hp hev a ha => ?_, ?_⟩
  · obtain ⟨r, rfl⟩ := even_iff_exists_two_mul.mp hev
    have hp0 : 2 * r ≠ 0 := by omega
    obtain ⟨A, hA⟩ : IsUnit (AdjoinRoot.root (cyclotomic (2 * (2 * r)) ℚ)) :=
      (isPrimitiveRoot_root_rat (2 * r) hp0).isUnit (by omega)
    have hval := (htr r (by omega) A hA).isNormalisedTrace hc hD₀
      (AdjoinRoot.lift (algebraMap ℚ ℂ) _ (hroot (2 * r) hp0 a ha))
    have hAa : Units.map
        ((AdjoinRoot.lift (algebraMap ℚ ℂ) _ (hroot (2 * r) hp0 a ha) :
          AdjoinRoot (cyclotomic (2 * (2 * r)) ℚ) →+* ℂ) : _ →* ℂ) A = a :=
      Units.ext (by simp [hA])
    rw [hAa] at hval
    simpa only [t, dif_pos (hroot (2 * r) hp0 a ha)] using hval
  · refine isCyclicExpansion_of_hasCyclicExpansionWith hwith fun p hp a ha ψ hψ => ?_
    simp only [t, dif_pos (hroot p hp a ha)]
    obtain ⟨q, hq⟩ := AdjoinRoot.mk_surjective (tr p)
    rw [← hq]
    have hψ' : ψ.comp (AdjoinRoot.mk _) = eval₂RingHom (algebraMap ℚ ℂ) (a : ℂ) :=
      Polynomial.ringHom_ext' (Subsingleton.elim _ _) (by simp [hψ])
    rw [AdjoinRoot.lift_mk]
    exact (RingHom.congr_fun hψ' q).symm

end CyclicExpansion
