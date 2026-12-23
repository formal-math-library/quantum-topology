/-
Infinite order of twist words in the quantum representations of this library.
-/
import Canon.Bridge.Proofs.QuantumRep.SurfaceGroupImage
import Canon.Other.Proofs.Lemmas.QuantumInvariant.FourPuncturedSphere.Existence
import Canon.Other.Proofs.Lemmas.QuantumInvariant.FourPuncturedSphere.Reduction
import Canon.QuantumRep.Colour

/-!
# Twist words act with infinite order on the operator spaces

A mapping class of the four-marked sphere, one of whose powers reads in a plane chart as a twist
word that is not parabolic, has an image of infinite order in the quantum representation of every
large level at a constant colouring by a colour that acts as the colour one does. In the earlier
development this holds on the operator algebra of the coloured surface, onto which the operator
space maps equivariantly.

## Main results

* `Export.SphereFour.exists_forall_not_isOfFinOrder_rep`
-/

noncomputable section

open Canon Canon.FourPuncturedSphere
open scoped Manifold ContDiff

namespace Export.SphereFour

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]

/-- At every large level and every colour that acts as the colour one does, a class with a power
reading as a twist word that is not parabolic has infinite order in the quantum representation. -/
theorem exists_forall_not_isOfFinOrder_rep (o : Manifold.Orientation (𝓡 2) M) {P : Finset M}
    {ψ : ℂ → M} (hψ : IsPlaneChart ψ P)
    (hor : Canon.IsOrientationPreserving Canon.Manifold.planeOrientation o.toOther ψ)
    (f : _root_.Surface.diffeoGroup o (P : Set M)) {N : ℕ}
    {g : Canon.markedDiffeomorphismGroup o.toOther (P : Set M)}
    (hg : ∀ p ∈ P, (g : M ≃ₜ M) p = p)
    (hgf : Canon.MappingClassGroup.mk o.toOther _ g =
      Canon.MappingClassGroup.mk o.toOther _
        (_root_.Surface.diffeoGroupEquivOther o (P : Set M) f) ^ N)
    {w : FreeGroup Bool}
    (hw : twistHom Canon.Manifold.planeOrientation w =
      Canon.MappingClassGroup.mk _ _ (hψ.readMarked hor g hg))
    (hpar : ¬ Canon.TwistMonodromy.IsParabolic w) :
    ∃ r₀ : ℕ, ∀ r ≥ r₀, ∀ A : ℂˣ, IsPrimitiveRoot (A ^ 4) r →
      ∀ c ∈ _root_.QuantumRep.colours r,
        _root_.QuantumRep.peripheralValue (A : ℂ) c = _root_.QuantumRep.peripheralValue (A : ℂ) 1 →
          ∀ h, ¬ IsOfFinOrder
            (_root_.QuantumRep.rep o (P : Set M) A 0 (fun _ => c) (QuotientGroup.mk f) h) := by
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) M
  obtain ⟨r₀, hr₀⟩ := exists_forall_hasInfiniteOrderColouring_of_word hψ hor hg hgf hw hpar
  refine ⟨max r₀ 4, fun r hr A hA c hc hev h hfin => ?_⟩
  simp only [max_le_iff, ge_iff_le] at hr
  have hc' : c ∈ Canon.QuantumRep.suTwoColours r := hc
  obtain ⟨d, hd, hmem, hinf⟩ := hr₀ r hr.1 A {c} c hA (Finset.mem_singleton_self c) hc'
    (by rwa [_root_.QuantumRep.meridianEigenvalue_eq_peripheralValue,
      _root_.QuantumRep.meridianEigenvalue_eq_peripheralValue])
    (exists_isTwistFunctional hA hr.2 hψ hor)
  obtain rfl : d = fun _ => ⟨c, hA.eq_orderOf ▸ hc'⟩ :=
    funext fun p => Subtype.ext (Finset.mem_singleton.1 (hd p))
  obtain ⟨k, hk, hk1⟩ := hfin.exists_pow_eq_one
  exact hinf (isOfFinOrder_iff_pow_eq_one.2 ⟨k, hk,
    _root_.QuantumRep.colouredQuantumRepresentation_pow_eq_one_of_rep o A rfl 0
      ⟨c, hA.eq_orderOf ▸ hc'⟩ f k hk1 _ (fun _ => rfl) hmem⟩)

end Export.SphereFour
