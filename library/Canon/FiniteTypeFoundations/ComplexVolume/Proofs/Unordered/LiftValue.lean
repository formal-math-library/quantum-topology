/-
The dilogarithm sum of a strong flattening and that of an ordered triangulation.
-/
import Canon.FiniteTypeFoundations.ComplexVolume.Proofs.Unordered.Alternation
import Canon.FiniteTypeFoundations.ComplexVolume.Proofs.Unordered.Lengths
import Canon.Lemmas.FurtherNotions.UnorderedGluing.Comparison

/-!
# Comparison with ordered triangulations

The flags of the lifts of an ideal triangulation and the lifts of an ordered triangulation are
decorated cycles of opposite classes.  So the sums of dilogarithms of their strong flattenings agree
up to a multiple of a sixth of the square of `π`.

## Main results

* `FurtherNotions.UnorderedGluing.IsLifted.exists_isStrongFlattening`
* `FurtherNotions.UnorderedGluing.IsLifted.sum_eq`
-/

noncomputable section

open Set Topology TopManifold AlgebraicTopology FiniteTypeFoundations
  FiniteTypeFoundations.LocalDegree CuspChains SingularSubdivision Finsupp Hyperbolic
  Hyperbolic.CompleteStructure DecoratedSimplex
  TuraevViro TuraevViro.GluedTetrahedra TuraevViro.IdealDeveloping
open scoped MatrixGroups OnePoint

namespace FurtherNotions.UnorderedGluing

variable {N : Type*} [TopologicalSpace N] {T : GluedTetrahedra N}
  {S : CompleteStructure (InteriorSpace T)}
  {str : T.Tet → OpenTruncated → Hyperbolic.UpperHalfSpace} {q : T.Tet → Fin 4 → OnePoint ℂ}
  {k : ℕ} {m l : Fin k → S.Γ} {g : Fin k → SL(2, ℂ)} {a b : Fin k → ℂ}

/-- **The shapes of developed tetrahedra have a strong flattening.** -/
theorem IsLifted.exists_isStrongFlattening (hT : T.IsOrientedIdeal) (hL : IsLifted hT.1 S str q)
    (hq : ∀ t, Function.Injective (q t)) (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b)
    {z : T.Tet → ℂ} (hz : ∀ t, z t = PreBloch.crossRatio (q t 0) (q t 1) (q t 3) (q t 2)) :
    ∃ F, FurtherNotions.IsStrongFlattening T z F := by
  obtain ⟨v, p, -, hvp, hp, hne, hside⟩ := hL.exists_vectors hq hΓ h
  exact FurtherNotions.UnorderedGluing.exists_isStrongFlattening hT (fun t a => v (p t a)) hne
    (fun t => by rw [hz, ratio_eq_of_point (fun a => (hvp _).trans (hp t a)) (hne t)]) hside

/-- **The dilogarithm sums of the two kinds of triangulations agree** up to a multiple of `π²/6`. -/
theorem IsLifted.sum_eq (hT : T.IsOrientedIdeal) (hL : IsLifted hT.1 S str q)
    (hq : ∀ t, Function.Injective (q t)) (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b)
    {z : T.Tet → ℂ} (hz : ∀ t, z t = PreBloch.crossRatio (q t 0) (q t 1) (q t 3) (q t 2))
    (hdeg : ∀ t, ∀ u ∈ Hyperbolic.openSimplex,
      Carries stdClass (-stdClass) (liftCoord (str t)) u)
    {F : T.Tet → FlattenedBloch.Flattening} (hF : FurtherNotions.IsStrongFlattening T z F)
    {K : OrderedGluing} {ε : Fin K.numTet → ℤ} {φ : C(K.Space, CuspCompactification S.Γ)}
    (hφ : HasDegreeOne K ε φ) (I : IdealizationData S.Γ K φ)
    {F₀ : Fin K.numTet → FlattenedBloch.Flattening} (hF₀ : ∀ t, (F₀ t).z = I.shape t)
    (hs₀ : FlattenedBloch.IsStrongFlattening K ε F₀) :
    ∑ t, toSixths (extendedRogers (F t)) = ∑ t, ε t • toSixths (extendedRogers (F₀ t)) := by
  obtain ⟨v, p, hv, hvp, hp, hne, hside⟩ := hL.exists_vectors hq hΓ h
  obtain ⟨D, hDv, hDl, hDF⟩ := exists_lengths hF (fun t a => v (p t a)) hne
    (fun t => by rw [hz, ratio_eq_of_point (fun a => (hvp _).trans (hp t a)) (hne t)]) hside
  have e := hL.sum_tetValue isAlternatingCocycle_rogersSixth hT hq hΓ h hdeg hv hvp hp
    (fun t a => congrFun (hDv t) a) hDl hφ I hF₀ hs₀
  simp only [rogersSixth_flattening] at e
  rw [e, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← hDF, ← rogersValue_eq]
  refine (isAlternatingCocycle_rogersSixth.permute _ _).trans ?_
  rw [Equiv.Perm.sign_swap (by decide)]
  simp

end FurtherNotions.UnorderedGluing
