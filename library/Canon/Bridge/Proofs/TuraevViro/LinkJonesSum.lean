/-
The sum of the squared coloured Jones values of a framed link as one of coloured brackets.
-/
import Canon.Bridge.Proofs.KnotPolynomial.FramedLinkFunction
import Canon.Knot.Sphere
import Canon.Lemmas.Braid.Braided
import Canon.Lemmas.ColoredJones.LinkUniqueness
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KirbyMirror
import Canon.Other.Proofs.Lemmas.QuantumInvariant.PairMirror
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.SpectatorFraming

/-!
# Squared coloured Jones values of links

Every link of the 3-sphere comes from a framed link of space with a coloured Jones function.
At a root of unity the absolute values of that function are those of the coloured brackets of
each diagram of the framed link, the colour `i` of a component being the colour `i - 1` of the
bracket.

## Main results

* `Knot.Link.exists_isColoredJonesFunction_toSphere`
* `Knot.FramedLink.sum_sq_norm_eval₂_eq`
-/

noncomputable section

open LaurentPolynomial
open scoped Manifold ComplexConjugate

namespace Knot

/-- Every link of the 3-sphere is isotopic to the link of a framed link of space with a coloured
Jones function. -/
theorem Link.exists_isColoredJonesFunction_toSphere {n : ℕ}
    (L : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    ∃ (L₀ : FramedLink (EuclideanSpace ℝ (Fin 3)) n) (J : (Fin n → ℕ) → ℤ[T;T⁻¹]),
      L₀.toLink.toSphere.IsotopicB L ∧ ColoredJones.IsColoredJonesFunction L₀ J := by
  obtain ⟨k, hk⟩ := L.exists_isotopic_toSphere
  obtain ⟨L₁, h01, hbr⟩ := k.exists_isotopic_braided
  obtain ⟨J, hJ, -⟩ := ColoredJones.IsColoredJonesFunction.existsUnique (Braid.upright L₁ hbr)
  refine ⟨Braid.upright L₁ hbr, J, ?_, hJ⟩
  rw [Braid.upright_toLink L₁ hbr]
  exact (Link.isotopic_toSphere_iff.2 h01.symm).trans hk.symm

namespace FramedLink

open Canon Canon.Skein.SpaceBracket

variable {p : ℕ} {K : FramedLink (EuclideanSpace ℝ (Fin 3)) p} {J : (Fin p → ℕ) → ℤ[T;T⁻¹]}

/-- At a root of unity the squared absolute values of the coloured Jones function in the colours
`1, …, m` add up to those of the coloured brackets of a diagram in the colours `0, …, m - 1`. -/
theorem sum_sq_norm_eval₂_eq (hJ : ColoredJones.IsColoredJonesFunction K J) {D : LinkDiagram}
    (hD : D.RepresentsFramed K.toPeriodOneFramed) (a : ℂˣ) {N : ℕ}
    (ha : IsPrimitiveRoot (a : ℂ) N) (hN : N ≠ 0) (m : ℕ) :
    ∑ i ∈ Fintype.piFinset fun _ : Fin p => Finset.Icc 1 m,
        ‖eval₂ (Int.castRingHom ℂ) a (J i)‖ ^ 2 =
      ∑ c : D.Component → Fin m,
        ‖bracketEval a (D.coloredBracket fun x => ((c x : ℕ) : ℤ))‖ ^ 2 := by
  classical
  obtain ⟨(κ : D.Component ≃ Fin p), -, hκ⟩ := hD.exists_evalAt_coloredBracket_eq a
  obtain rfl : J = ColoredJones.linkFunction K :=
    (ColoredJones.IsColoredJonesFunction.existsUnique K).choose_spec.2 J hJ
  have key : ∀ n : Fin p → ℕ, ‖bracketEval a (ColoredJones.linkFunction K fun i => n i + 1)‖ =
      ‖bracketEval a (D.coloredBracket fun x => (n (κ x) : ℤ))‖ := by
    intro n
    set V : ℤ[T;T⁻¹]ˣ := (isUnit_T (R := ℤ) 1).unit with hV
    have hA : Units.map (evalAt a : ℤ[T;T⁻¹] →* ℂ) V = a := Units.ext (by simp [evalAt, hV])
    have hmap := threadValue_map V (evalAt a) K.toPeriodOneFramed.toFramedLink
      fun i : Fin p => Polynomial.Chebyshev.S ℤ[T;T⁻¹] (n i : ℤ)
    simp only [Polynomial.Chebyshev.map_S, hA] at hmap
    have h := congrArg (bracketEval a) (invert_linkFunction_eq_threadValue K n)
    rw [bracketEval_invert, ← conj_bracketEval ha hN, map_mul,
      show bracketEval a (threadValue V _ _) = _ from hmap.symm] at h
    have hb : bracketEval a (D.coloredBracket fun x => (n (κ x) : ℤ)) = _ :=
      hκ fun i => (n i : ℤ)
    rw [← Complex.norm_conj, h, hb, norm_mul, bracketEval, LaurentPolynomial.eval₂_C]
    convert one_mul _
    rcases Int.units_eq_one_or
      (∏ i, ((n i : ℤ) * (K.toPeriodOneFramed.framingNumber i + 1)).negOnePow) with hs | hs <;>
      simp [← Units.coe_prod, hs]
  refine (Finset.sum_bij (fun (c : D.Component → Fin m) _ => fun j : Fin p => (c (κ.symm j) : ℕ) + 1)
    (fun c _ => Fintype.mem_piFinset.2 fun j => Finset.mem_Icc.2 ⟨Nat.le_add_left _ _, (c _).2⟩)
    (fun c _ c' _ h => funext fun x => Fin.ext (by simpa using congrFun h (κ x)))
    (fun i hi => ?_) fun c _ => ?_).symm
  · have h := fun j => Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hi j)
    refine ⟨fun x => ⟨i (κ x) - 1, by have := h (κ x); omega⟩, Finset.mem_univ _, funext fun j => ?_⟩
    have := h j
    simp only [Equiv.apply_symm_apply]
    omega
  · have h := key fun j => (c (κ.symm j) : ℕ)
    simp only [Equiv.symm_apply_apply] at h
    exact congrArg (· ^ 2) h.symm

end FramedLink

end Knot

end
