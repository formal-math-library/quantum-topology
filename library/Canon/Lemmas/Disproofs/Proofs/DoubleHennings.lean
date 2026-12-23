/-
Kuperberg's invariant of a Hopf algebra is not the Hennings invariant of its double for every
ribbon element of the double.
-/
import Canon.Kuperberg.Hennings.Proofs.RibbonParity
import Canon.Lemmas.Manifold.FramingHomotopy
import Canon.Lemmas.Manifold.ModelTopology
import Canon.Lemmas.Manifold3.LensSpace.Oriented
import Canon.Manifold.ModelChangeEuclidean

/-!
# Kuperberg's invariant and the Hennings invariant of the double, for every ribbon element

Our formalisation of the assertion that, for every finite-dimensional Hopf algebra `H` and every ribbon element of its
double, some framing of each closed 3-manifold has the Hennings invariant of the double as its
Kuperberg value, fails in Lean. The counterexample is the group algebra of the group of order two
over the rational numbers: its double has a ribbon element `v` whose balancing element is the
product of the sign character and the generator, and then the Hennings invariant of real projective
space is `-2`, whereas Kuperberg's invariant is `2` for every framing.

The computation is `FieldTheoryResults.Kuperberg.exists_isRibbonElement_isFramedValue_iff_isValue_iff`.
Here the quantifiers of the assertion are put in front of it: the choice between the two
conventions for the crossings, the choice of the integral, and the choice of the framing.

## Main results

* `Disproofs.not_forall_isRibbonElement_exists_isFramedValue_isValue`
-/

open scoped Manifold ContDiff TensorProduct
open Manifold3

namespace Disproofs

/-- **Kuperberg's invariant is not the Hennings invariant of the double for every ribbon
element.** There is no convention for the crossings, the same for all Hopf algebras and all
manifolds, with the following property: for every finite-dimensional Hopf algebra `H` over a
field and every ribbon element `v` of its double `D(H)` with the canonical R-matrix, if some right
integral `λ` on `D(H)` has `λ(v) λ(v⁻¹) = 1`, then there is such a `λ` for which every closed
connected oriented 3-manifold `M` has a framing `F` such that the Hennings invariant of `M`, built
from `D(H)` and `λ`, is a value of Kuperberg's invariant of `(M, F)`, built from `H`.

The Boolean `rev` is the convention: the Hennings invariant is that of `M` with its own orientation
`o` for `false`, and with the opposite orientation for `true`. For the group algebra of the group
of order two and one of its ribbon elements no framing of real projective space will do, for either
convention and either of the two normalised integrals. -/
theorem not_forall_isRibbonElement_exists_isFramedValue_isValue :
    ¬ ∃ rev : Bool, ∀ (k : Type) [Field k] (H : Type) [Ring H] [HopfAlgebra k H]
      [Module.Finite k H] (v : Hopf.DrinfeldDouble k H),
      Hopf.IsRibbonElement k (Hopf.DrinfeldDouble.rMatrix k H) v →
      (∃ lam : Hopf.DrinfeldDouble k H →ₗ[k] k,
        Hopf.IsRightIntegralOn k lam ∧ lam v * lam (Ring.inverse v) = 1) →
      ∃ lam : Hopf.DrinfeldDouble k H →ₗ[k] k,
        Hopf.IsRightIntegralOn k lam ∧ lam v * lam (Ring.inverse v) = 1 ∧
        ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
          [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
          [BoundarylessManifold (𝓡∂ 3) M] [ConnectedSpace M]
          (o o' : Manifold.Orientation (𝓡∂ 3) M),
          (bif rev then o.Reverses o' id else o.Preserves o' id) →
          ∃ (F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡∂ 3) p)
            (Q : Kuperberg.Integrals (Hopf.fgObject k H).X) (z : k),
            Q.IsFramedValue k o F z ∧
              ∃ (G : (Hopf.DrinfeldDouble k H)ˣ) (m : ℕ) (s t : Fin m → Hopf.DrinfeldDouble k H),
                Hopf.DrinfeldDouble.rMatrix k H = ∑ j, s j ⊗ₜ[k] t j ∧
                  Hennings.IsValue lam G s t v M o' z := by
  rintro ⟨rev, h⟩
  obtain ⟨v, -, -, hv, -, -, -, -, -, hlam, hval⟩ :=
    FieldTheoryResults.Kuperberg.exists_isRibbonElement_isFramedValue_iff_isValue_iff (k := ℚ) two_ne_zero
  obtain ⟨lam, hint, hnorm, hall⟩ := h ℚ (MonoidAlgebra ℚ ℤˣ) v hv hlam
  obtain ⟨cs, _, hloc⟩ :=
    LensSpace.exists_chartedSpace_isManifold_smooth 2 two_pos 1 isCoprime_one_right
  let e := Manifold.OverHalfSpace.diffeomorph 3 (LensSpace 2 1) ∞
  have hP := IsLensSpaceProjection.comp_diffeomorph (I := 𝓡 3) (p := 2) (q := 1)
    ⟨hloc, Quotient.mk_surjective, fun _ _ => Iff.rfl⟩ e
  have := hP.t2Space two_pos
  have := hP.compactSpace
  have := hP.connectedSpace
  have := ChartedSpace.secondCountableTopology_of_compactSpace (𝓡∂ 3)
    (Manifold.OverHalfSpace 3 (LensSpace 2 1))
  obtain ⟨o, -⟩ := hP.exists_orientation
  obtain ⟨F, Q, z, hK, G, m, s, t, hR, hH⟩ := hall (Manifold.OverHalfSpace 3 (LensSpace 2 1))
    (bif rev then -o else o) o (by
      cases rev
      · exact o.preservesAt_id
      · exact Manifold.Orientation.neg_reverses_iff.2 o.preservesAt_id)
  obtain ⟨F', -, -, -, -, -, -, hF, -⟩ := id hK
  have hG : (G : Hopf.DrinfeldDouble ℚ (MonoidAlgebra ℚ ℤˣ)) =
      Hopf.balancingElement ℚ (Hopf.DrinfeldDouble.rMatrix ℚ (MonoidAlgebra ℚ ℤˣ)) v := by
    obtain ⟨n, L, -, -, -, h, -⟩ := hH
    rw [hR, h]
  have h₁ := ((hval _ ⟨e.symm.toHomeomorph⟩ _).1 F hF.isFraming_left Q z).1 hK
  have h₂ := ((hval _ ⟨e.symm.toHomeomorph⟩ o).2 lam hint hnorm G hG (Fin m) s t hR z).1 hH
  norm_num [h₁] at h₂

end Disproofs

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
