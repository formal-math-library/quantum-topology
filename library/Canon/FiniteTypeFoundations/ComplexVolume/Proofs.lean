/-
Proof of the complex volume formula.
-/
import Canon.FiniteTypeFoundations.ComplexVolume.Proofs.ChernSimonsValue
import Canon.FiniteTypeFoundations.ComplexVolume.Proofs.Rigidity
import Canon.FiniteTypeFoundations.ComplexVolume.Proofs.Unordered.BranchingValue
import Canon.FiniteTypeFoundations.ComplexVolume.Statements
import Canon.Hyperbolic.BlochInvariant.Proofs.Cusps
import Canon.Lemmas.FiniteTypeFoundations.ComplexVolume.ExtendedRogers
import Canon.Lemmas.FiniteTypeFoundations.ComplexVolume.GaugeExistence
import Canon.Lemmas.FiniteTypeFoundations.RefinedBlochInvariant.Existence
import Canon.Lemmas.FiniteTypeFoundations.RefinedBlochInvariant.Independence
import Canon.Lemmas.FiniteTypeFoundations.SpinLift.Lift
import Canon.Lemmas.FurtherNotions.OrderSign

/-!
# The complex volume formula: proof

The corrected frame of a gauge turns the Rogers sum of an ordered triangulation into the integral of
the gauge; its imaginary part is the volume and minus its real part is the Chern–Simons invariant.
The sum of any other ideal triangulation is that of its barycentric subdivision, up to a multiple of
a sixth of the square of `π`.
-/

noncomputable section

open Filter MeasureTheory
open scoped Manifold ContDiff Real Topology MatrixGroups

-- so that `ℂ` and `ℝ` get the normed rings that they have in the statement
attribute [local instance high] NormedField.toNormedCommRing Real.normedCommRing

namespace FiniteTypeFoundations

open Hyperbolic

universe u v

/-- The formula for triangulations with vertex orders that agree on faces. -/
theorem complexVolume_formula_ordered {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [ConnectedSpace M]
    [NoncompactSpace M] (o : Manifold.Orientation (𝓡 3) M) (S : Hyperbolic.CompleteStructure M)
    (hS : IsOrientedUniformisation o S) (hvol : S.volume < ⊤) :
    (∀ F : FlattenedBloch.Flattening, F.z.1.im = 0 →
      IsLimitFromNonreal extendedRogers F (extendedRogers F)) ∧
    (∃ (T : Hyperbolic.DegreeOneTriangulation S.Γ) (F : Fin T.gluing.numTet →
        FlattenedBloch.Flattening), (∀ t, (F t).z = T.idealization.shape t) ∧
      FlattenedBloch.IsStrongFlattening T.gluing T.sign F) ∧
    (∃ c : ℝ, Hyperbolic.IsChernSimonsInvariant o c) ∧
    ∀ c : ℝ, Hyperbolic.IsChernSimonsInvariant o c →
      ∀ (T : Hyperbolic.DegreeOneTriangulation S.Γ) (F : Fin T.gluing.numTet →
          FlattenedBloch.Flattening), (∀ t, (F t).z = T.idealization.shape t) →
        FlattenedBloch.IsStrongFlattening T.gluing T.sign F →
        ∑ t, T.sign t • extendedRogers (F t) =
          QuotientAddGroup.mk (Complex.I * ((S.volume.toReal : ℂ) + Complex.I * c)) := by
  have hP : S.IsPositive o := hS
  have hΓ := hP.isOriented
  obtain ⟨k, m, l, g, a, b, h⟩ := CompleteStructure.exists_isCuspCoordinates hΓ hvol
  obtain ⟨D, Ω, Λ, hD⟩ := CompleteStructure.exists_smoothData hΓ h
  obtain ⟨ρ, hρ⟩ := SpinLift.exists_lift_SL2 hΓ h
  obtain ⟨f, hf⟩ := exists_isGauge hΓ h hρ
  have hF := hD.isFundamentalDomain
  refine ⟨fun F hF' => ⟨nonReal_neBot F hF',
      (continuousAt_extendedRogers F).mono_left inf_le_left⟩,
    ⟨D.toDegreeOne hΓ h hvol,
      (D.hasDegreeOne hΓ h).exists_isStrongFlattening hΓ h hvol D.idealization⟩,
    ⟨-(chernSimonsIntegral f (⋃ t, D.cell t)).re, ⟨S, f, _, hP, hvol.ne, hf, hF⟩,
      fun S' f' F' hP' hvol' hf' hF' => ?_⟩,
    fun c hc T Fl hz hFl => by
      obtain ⟨φ, I, hφ, hI⟩ := DegreeOneTriangulation.exists_hasDegreeOne hΓ h hvol hz hFl
      exact CompleteStructure.sum_extendedRogers_eq_mk hΓ h hvol.ne hf hF
        (hc.2 S f _ hP hvol.ne hf hF) hφ I hI hFl⟩
  obtain ⟨k', m', l', g', a', b', h'⟩ :=
    CompleteStructure.exists_isCuspCoordinates hP'.isOriented hvol'.lt_top
  exact CompleteStructure.chernSimonsClass_eq_of_isConjugate hΓ h hvol.ne hP'.isOriented hvol' h'
    (hP.isConjugate hP' hvol hvol'.lt_top) hf hF hf' hF'

/-- The complex volume formula for a cusped hyperbolic 3-manifold.

Route: Neumann's dilogarithm on the extended pre-Bloch group is
`FurtherTheory.ChernSimons.rogersHom`, by the lifted five-term relation
(`FiniteTypeFoundations.extendedRogers_fiveTerm`). His existence of strong flattenings is
`FurtherNotions.ShapedTriangulation.exists_isStrongFlattening`, and his relations between the orders of
one tetrahedron are `FurtherNotions.UnorderedGluing.isAlternatingCocycle_rogersSixth`. Departures: that
the class is the same for all triangulations is not used, as the sum of one ordered triangulation,
given by a continuous map of degree one (`Hyperbolic.DegreeOneTriangulation.exists_hasDegreeOne`),
is compared with one gauge (`Hyperbolic.CompleteStructure.sum_extendedRogers_eq_mk`); his comparison
with the Cheeger–Chern–Simons class through group homology, for which he cites Dupont (the formula
modulo `π²/6`) and Dupont and Sah (`H₃(PSL(2, ℂ))` is divisible), is replaced by a comparison on
chains, where four times the Rogers sum is the cocycle of an `SL(3, ℂ)`-valued frame on binary
quadratic forms
(`Hyperbolic.CompleteStructure.IsCuspCoordinates.exists_scaleFour_sum_eq_chainCocycle`) and this
cocycle is four times the integral of a gauge over smooth straight cells
(`FiniteTypeFoundations.chainCocycle_push_eq_sum_integral`,
`FurtherTheory.ChernSimons.sum_extendedRogers_eq_chernSimonsIntegral`); that the imaginary part is
the volume is by Stokes (`FiniteTypeFoundations.im_chernSimonsIntegral_eq_volume`); his passage from
closed manifolds to cusped ones, by Meyerhoff's limit over hyperbolic Dehn fillings, is not needed,
as the gauge is triangular near the cusps and its integral converges
(`FiniteTypeFoundations.integrableOn_cubicDensity_of_isGauge`); a gauge exists
(`FiniteTypeFoundations.exists_isGauge`) as the group lifts to `SL(2, ℂ)`
(`FiniteTypeFoundations.SpinLift.exists_lift_SL2`), shown on a cell decomposition; the value is one
for all structures by Mostow–Prasad rigidity
(`Hyperbolic.CompleteStructure.IsPositive.isConjugate`). An ideal triangulation whose vertex orders
agree on the faces is compared with the ordered one as a cycle
(`FurtherNotions.ShapedTriangulation.sum_eq_of_isBranching`); any other one is subdivided first
(`FurtherNotions.UnorderedGluing.sum_flags`, `FurtherNotions.UnorderedGluing.IsLifted.sum_eq`). -/
theorem complexVolume_formula_proved {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [ConnectedSpace M]
    [NoncompactSpace M] (o : Manifold.Orientation (𝓡 3) M) (S : Hyperbolic.CompleteStructure M)
    (hS : IsOrientedUniformisation o S) (hvol : S.volume < ⊤) :
    (∀ F : FlattenedBloch.Flattening, F.z.1.im = 0 →
      IsLimitFromNonreal extendedRogers F (extendedRogers F)) ∧
    (∃ c : ℝ, Hyperbolic.IsChernSimonsInvariant o c) ∧
    ∀ (x : M) (ρ : FundamentalGroup M x →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ),
      S.IsHolonomy ρ → ∀ K : FurtherNotions.ShapedTriangulation.{u, v} o ρ,
        K.tri.IsCompleteShape K.shape →
        (∃ F, FurtherNotions.IsStrongFlattening K.tri K.shape F) ∧
        ∀ F, FurtherNotions.IsStrongFlattening K.tri K.shape F →
          ∀ c : ℝ, Hyperbolic.IsChernSimonsInvariant o c →
            (∀ (b : K.tri.Tet → Equiv.Perm (Fin 4)) (G : K.tri.Tet → FlattenedBloch.Flattening),
              QuantumHyperbolic.IsBranching K.tri b →
              (∀ t, FurtherNotions.IsReordering (b t * Equiv.swap 2 3) (F t) (G t)) →
                ∑ t, K.orderSign b t • extendedRogers (G t) =
                  QuotientAddGroup.mk (Complex.I * ((S.volume.toReal : ℂ) + Complex.I * c))) ∧
            ∃ k : ℤ, ∑ t, extendedRogers (F t) =
              QuotientAddGroup.mk (Complex.I * ((S.volume.toReal : ℂ) + Complex.I * c) +
                k * ((π : ℂ) ^ 2 / 6)) := by
  have hP : S.IsPositive o := hS
  obtain ⟨h₁, ⟨T, F₀, hz₀, hF₀⟩, h₃, h₄⟩ := complexVolume_formula_ordered o S hS hvol
  refine ⟨h₁, h₃, fun x ρ hρ K _ => ⟨K.exists_isStrongFlattening hρ hP hvol, fun F hF c hc =>
    ⟨fun b G hb hG => ?_, ?_⟩⟩⟩
  · simp_rw [K.orderSign_eq]
    rw [← h₄ c hc T F₀ hz₀ hF₀]
    exact K.sum_eq_of_isBranching hρ hP hvol (σ := fun t => b t * Equiv.swap 2 3)
      (by simpa [mul_assoc] using hb) hF hG hz₀ hF₀
  · exact FurtherNotions.UnorderedGluing.exists_eq_of_toSixths_eq
      ((K.sum_eq hρ hP hvol hF hz₀ hF₀).trans (congrArg _ (h₄ c hc T F₀ hz₀ hF₀)))

end FiniteTypeFoundations

end
