import Canon.ClassicalLanglands.GrassmannianOrbit.Statements
import Canon.Lemmas.ClassicalLanglands.Convolution.Order.Fields
import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.Model
import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.OrbitClauses
import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.SchubertClauses

/-!
# Proof of the theorem on Schubert cells and semi-infinite orbits

The statement is in `Canon.ClassicalLanglands.GrassmannianOrbit.Statements`. The geometry is done
on lattices in `k((t))ⁿ` for a faithful representation with a weight basis, where bands of lattices
are closed in projective space by their Plücker points, and is carried to the `k`-points of
`LG/L⁺G` through the projective band schemes of admissible lattices.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace HopfAlgebra.BorelTorus

/-- A proof of `schubertCells_semiInfiniteOrbits`.

Route: the Cartan and Iwasawa decompositions are `CellDatum.exists_cartan`,
`CellDatum.cartan_unique` and `CellDatum.exists_loopUnipotent_mul`, from the big cell. For Zhu,
Propositions 2.1.4 and 2.1.5: `WeightRep.exists_closure_points_unipotentCell` and
`WeightRep.exists_topologicalKrullDim_arcCell` give closure and dimension on Plücker points,
`exists_schubertVariety` the projective scheme and the smooth open cell; for Rapoport's Lemma 2.3,
cited there, `RootPairing.Base.exists_isPos_add_coroot_isDominant`. For Proposition 5.3.6:
`closure_semiInfiniteOrbit`, `isLocallyClosed_semiInfiniteOrbit`, with the curves
`CellDatum.exists_curve`. For Lemma 5.3.7: `WeightRep.tpow_mem_schubertUnion`, by contraction
along a regular dominant cocharacter. For Theorem 5.3.9 (Mirković–Vilonen, Theorem 3.2):
`WeightRep.exists_topologicalKrullDim_component`. Departures: no z-extension and no highest
weight theory, as one faithful representation bounds orbits rationally and classes modulo coroots
are closed and open in every band (`WeightRep.isClosed_image_classSet`); the boundary of a
semi-infinite orbit is cut out by one Plücker coordinate in place of a theta divisor. -/
theorem schubertCells_semiInfiniteOrbits_proved {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {H : Type u} [CommRing H] [HopfAlgebra k H] (hG : IsReductive k H)
    [ConnectedSpace (PrimeSpectrum H)]
    {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
    (P : BorelTorus k H X) :
    letI := zariskiTopologyPoints (loopQuotient k H)
    (∀ x : (loopQuotient k H).obj (CommAlgCat.of k k),
      ∃! m : X →+ ℤ, P.IsDominant m ∧ x ∈ P.arcOrbit m) ∧
    (∀ m : X →+ ℤ, P.IsDominant m →
      (∃ (Y : Over (Spec (CommRingCat.of k)))
          (e : (Scheme.schemePoints (CommRingCat.of k)).obj Y ⋙ uliftFunctor.{u + 1} ≅
            (pointsClosure (loopQuotient k H) (P.arcOrbit m)).toFunctor)
          (U : Y.left.Opens) (d : ℕ),
        IsProjectiveOver (Over.homMk Y.hom : Y ⟶ Over.mk (𝟙 _)) ∧
        (∀ z : ((Scheme.schemePoints (CommRingCat.of k)).obj Y).obj (CommAlgCat.of k k),
          Set.range z.left ⊆ U ↔
            (e.hom.app (CommAlgCat.of k k) (ULift.up z)).1 ∈ P.arcOrbit m) ∧
        (d : ℤ) = m P.twoRho ∧ SmoothOfRelativeDimension d (U.ι ≫ Y.hom)) ∧
      closure (P.arcOrbit m) = ⋃ n ∈ {n | P.IsDominant n ∧ P.DominanceLE n m}, P.arcOrbit n) ∧
    (∀ l : X →+ ℤ, IsLocallyClosed (P.semiInfiniteOrbit l) ∧
      closure (P.semiInfiniteOrbit l) = ⋃ n ∈ {n | P.DominanceLE n l}, P.semiInfiniteOrbit n) ∧
    (∀ l m : X →+ ℤ, P.IsDominant m →
      ((P.semiInfiniteOrbit l ∩ closure (P.arcOrbit m)).Nonempty ↔
        P.grassmannianPoint l ∈ closure (P.arcOrbit m)) ∧
      (P.grassmannianPoint l ∈ closure (P.arcOrbit m) →
        ∃ d : ℕ, (2 * d : ℤ) = (l + m) P.twoRho ∧
          ∀ C ∈ irreducibleComponents ↥(P.semiInfiniteOrbit l ∩ closure (P.arcOrbit m)),
            pointsDimension (loopQuotient k H) (Subtype.val '' C) = d)) := by
  let := zariskiTopologyPoints (loopQuotient k H)
  have := hG.1
  obtain ⟨ι, _, D, b, F, n, _, V, μ, htor, -, hsurj, _, hev, hlpos, -, hrad, hbrd, hpos, hgen,
    hμ⟩ := P.exists_latticeModel hG
  have := hG.2
  have : NeZero (2 : k) := ⟨two_ne_zero⟩
  exact ⟨P.existsUnique_mem_arcOrbit hG,
    fun m hm => ⟨exists_schubertVariety_arcOrbit hev htor hsurj hpos V hgen hμ hm,
      P.closure_arcOrbit_eq hG hm⟩,
    fun l => ⟨P.isLocallyClosed_semiInfiniteOrbit_of_isReductive hG l,
      closure_semiInfiniteOrbit hev htor hlpos hrad hsurj hbrd hpos V hgen hμ l⟩,
    fun l m hm => P.semiInfiniteOrbit_inter_closure_arcOrbit hG l hm⟩

end HopfAlgebra.BorelTorus
