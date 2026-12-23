/-
Lemmas only: signed ends in all classes at regular paths and a regular family.
-/
import Canon.Lemmas.FloerApplications.Signs.Degeneration.Proofs.TriangleBreakings
import Canon.Lemmas.FloerApplications.Signs.Degeneration.SignedTriangle
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.Proofs.RegularInputs

/-!
# Signed ends in all classes

In a diagram with one basepoint take regular paths and a regular family of triangles where bounded
energy gives bounded charts.  The configurations over a class of index one are then finitely many
and are glued with their signs at all three vertices, so their signs add up to zero, whatever the
multiplicities (Ozsváth and Szabó, Theorem 8.12, with signs).

## Main results

* `FarFloer.Signs.Degeneration.hasSignedClassBreakings_of_charts`: the signed ends.
-/

open Set Metric Filter HeegaardFloer Manifold3 FloerAnalysis
open FarFloer.ContactIndependence (TriangleOrientation)
open scoped Manifold ContDiff Topology ENNReal NNReal

noncomputable section

namespace FarFloer.Signs.Degeneration

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) (hp : 2 < p) (hp' : p ≠ ⊤)
  {J : Fin N → Fin N → D.PathOn} (hJij : Δ.IsRegularPath p i j hij (J i j))
  (hJjl : Δ.IsRegularPath p j l hjl (J j l)) (hJil : Δ.IsRegularPath p i l hil (J i l))
  {K : D.FamilyOn} (hK : Δ.IsRegularFamily p J i j l K)
include hij hjl hil hp hp' hJij hJjl hJil hK

/-- **Signed ends in all classes.**  At regular paths and a regular family of a diagram with one
basepoint, where bounded energy gives bounded charts for classes of index at most one, the signs
of the configurations over every class of index one add up to zero. -/
theorem hasSignedClassBreakings_of_charts (hk : D.k = 1)
    (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin D.d → ℂ) ∞ (Fin D.d → ℂ)
      fun q : SymmetricProductSpace D.Surface D.d => TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {e : SymmetricProductSpace D.Surface D.d → W}
    (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
      (torus (range ∘ D.curve a)) e)
    (hcharts : D.HasBoundedCharts i j l G e (J i j) (J j l) (J i l) K 1)
    {oab : CoherentOrientation {P | (Δ.pairData i j hij).IsPath P}
      (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))}
    {obc : CoherentOrientation {P | (Δ.pairData j l hjl).IsPath P}
      (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))}
    {oac : CoherentOrientation {P | (Δ.pairData i l hil).IsPath P}
      (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l))}
    {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
    {G' : Set (D.Generator i j)}
    (o : TriangleOrientation oab obc oac (J i j) (J j l) (J i l) 𝒦 G') (hK𝒦 : K ∈ 𝒦) :
    HasSignedClassBreakings o K := by
  classical
  intro x y v ψ hψ
  obtain ⟨-, T, -, hfam⟩ := id hK
  have hfred := fun T (_ : (1 : ℝ) ≤ T) =>
    Δ.hasTriangleFredholm hij hjl hil hJij.path hJjl.path hJil.path hp hp' T
  have hindex := fun T (_ : (1 : ℝ) ≤ T) =>
    Δ.hasTriangleFredholmIndex hij hjl hil hJij.path hJjl.path hJil.path hp hp' T
  obtain ⟨m, w, -, hw⟩ := Δ.marked_finite_and_off.1.fin_param
  have hT := Δ.triangleInputs_of_charts hij hjl hil hp hp' hJij hJjl hJil hfred hindex hK hk hw G
    he hcharts
  have : Finite (D.Generator i j) := (D.pair i j hij).finite_generator
  have : Finite (D.Generator j l) := (D.pair j l hjl).finite_generator
  have : Finite (D.Generator i l) := (D.pair i l hil).finite_generator
  have := finite_glue_fibre
    ((Δ.pairData i j hij).squareInputs hp hp' hJij.path hJij.isMinusRegular hk hw)
    ((Δ.pairData j l hjl).squareInputs hp hp' hJjl.path hJjl.isMinusRegular hk hw)
    ((Δ.pairData i l hil).squareInputs hp hp' hJil.path hJil.isMinusRegular hk hw) hT ψ
  obtain ⟨A, hA⟩ := Δ.exists_energy_bound_class hij hjl hil hJij.path hJjl.path hJil.path hfam G ψ
  obtain ⟨f, -, -, hf⟩ := D.exists_triangleDomain_of_class hij hjl hil ψ
  refine finsum_classConfigurationSign_eq_zero Δ hij hjl hil hp hp' hJij hJjl hJil hK o hK𝒦 he hψ
    (fun u hu => hcharts x y v (fun _ => ψ) u (∑ m', (f (D.w m')).toNat) A hu
      (fun _ => ⟨1, le_rfl, hψ⟩) (fun _ m' k' hk' => ?_) fun a => hA (u a) (hu a))
  rw [(hf _ (Δ.marked_finite_and_off.2 _ (Δ.w_mem m')) k').1 hk']
  exact (Int.self_le_toNat _).trans (Int.ofNat_le.2 (Finset.single_le_sum
    (f := fun q => (f (D.w q)).toNat) (fun _ _ => Nat.zero_le _) (Finset.mem_univ m')))

end FarFloer.Signs.Degeneration

end
