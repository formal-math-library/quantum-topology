/-
The dilogarithm sum of an ideal triangulation whose vertex orders agree on the faces.
-/
import Canon.FiniteTypeFoundations.ComplexVolume.Proofs.Unordered.ShapedValue
import Canon.Lemmas.FurtherNotions.UnorderedGluing.Branching
import Canon.Lemmas.FurtherNotions.UnorderedGluing.Reordering

/-!
# The dilogarithm sum for agreeing vertex orders

If the vertices of the tetrahedra of an ideal triangulation have orders that agree on the faces,
then the sum of dilogarithms of a strong flattening, taken in these orders, is that of an ordered
triangulation, without any correction.

## Main results

* `FurtherNotions.ShapedTriangulation.sum_eq_of_isBranching`
-/

noncomputable section

open Hyperbolic FiniteTypeFoundations FurtherNotions.UnorderedGluing FlattenedBloch
open scoped Manifold

namespace FurtherNotions.ShapedTriangulation

universe u v

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {o : Manifold.Orientation (𝓡 3) M} {S : CompleteStructure M} {x : M}
  {ρ : FundamentalGroup M x →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}

/-- **The dilogarithm sum in orders that agree on the faces** is that of an ordered
triangulation. -/
theorem sum_eq_of_isBranching (K : ShapedTriangulation.{u, v} o ρ) (hρ : S.IsHolonomy ρ)
    (hS : S.IsPositive o) (hvol : S.volume < ⊤) {σ : K.tri.Tet → Equiv.Perm (Fin 4)}
    (hσ : QuantumHyperbolic.IsBranching K.tri fun t => σ t * Equiv.swap 2 3)
    {F G : K.tri.Tet → Flattening} (hF : FurtherNotions.IsStrongFlattening K.tri K.shape F)
    (hG : ∀ t, IsReordering (σ t) (F t) (G t)) {R : DegreeOneTriangulation S.Γ}
    {F₀ : Fin R.gluing.numTet → Flattening} (hz₀ : ∀ t, (F₀ t).z = R.idealization.shape t)
    (hF₀ : FlattenedBloch.IsStrongFlattening R.gluing R.sign F₀) :
    ∑ t, (Equiv.Perm.sign (σ t) : ℤ) • extendedRogers (G t) =
      ∑ t, R.sign t • extendedRogers (F₀ t) := by
  obtain ⟨str, q, hL, hq, hz, hdeg⟩ := K.exists_isLifted hρ hS
  have hΓ : (S.transport K.homeo).IsOriented := hS.isOriented
  obtain ⟨k, m, l, g, a, b, h⟩ := CompleteStructure.exists_isCuspCoordinates hΓ hvol
  obtain ⟨φ, I, hφ, hI⟩ :=
    DegreeOneTriangulation.exists_hasDegreeOne (S := S.transport K.homeo) hΓ h hvol hz₀ hF₀
  obtain ⟨v, p, hv, hvp, hp, hne, hside⟩ := hL.exists_vectors hq hΓ h
  obtain ⟨D, hDv, hDl, hDF⟩ := exists_lengths hF (fun t a => v (p t a)) hne
    (fun t => by rw [hz, ratio_eq_of_point (fun a => (hvp _).trans (hp t a)) (hne t)]) hside
  have e := hL.sum_order (Φ := fun z p q => rogersHom (symbolOrZero z p q)) (fun x p q h => by
    simp only [← map_zsmul, ← map_sum, symbolOrZero_fiveTerm x p q h, map_zero]) hσ
    K.isOrientedIdeal hΓ h hdeg hv hvp hp (fun t a => congrFun (hDv t) a) hDl hφ I hI hF₀
  have hR : ∀ F : Flattening, rogersHom (symbolOrZero F.z.1 F.p F.q) = extendedRogers F :=
    fun F => by rw [symbolOrZero_flattening, rogersHom_symbol]
  simp only [hR] at e
  rw [e, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hr := isReordering_permute (σ t).symm (permute (Equiv.swap 2 3) (D t))
  rw [hDF, Equiv.symm_symm] at hr
  rw [(existsUnique_isReordering (σ t) (F t)).unique (hG t) hr, Equiv.Perm.sign_mul,
    Equiv.Perm.sign_swap (by decide), mul_neg_one, Units.val_neg, neg_smul, neg_neg, ← hR]
  rfl

end FurtherNotions.ShapedTriangulation

end
