/-
The based complex of the exterior of a closed braid as a piece of a gluing.
-/
import Canon.Lemmas.Alexander.BraidExteriorTorsion
import Canon.Lemmas.Burau.Conway
import Canon.Lemmas.CWComplex.SingularComparison
import Canon.Lemmas.Torsion.ExtendScalarsComp

/-!
# The exterior of a closed braid as a piece of a gluing

Let `A` be homeomorphic to the exterior of the closure of a braid, as a piece of a manifold
obtained by surgery, and `π : F → A` a covering with group `G` and path connected total space,
such as the part over `A` of a covering of the manifold.  The cellular chains of `F` for a cell
structure of the exterior form a based free complex over `ℤ[G]` with a map to the singular chains
of `F` bijective on homology, and along a homomorphism `ψ : G → ℤ` that is `a i` on the meridians
of the component `i`, with `a i = 1` for the component of a slot `q`, its torsion is the cofactor
at `q` of the Fox matrix over `t - 1`, up to units.  This is the input of
`Topology.CWComplex.IsMilnorTorsion.exists_eq_mul_div_of_union` for the exterior.

* `Alexander.exists_exteriorPiece_of_colours`: the based complex of the piece.
* `Burau.exists_unit_mapDomain_alexander_eq_aeval_conwayPolynomial`: for `t = T²` the Burau
  polynomial is the Conway polynomial at `T - T⁻¹` up to a unit.
-/

open scoped Manifold LaurentPolynomial
open LaurentPolynomial Topology CategoryTheory

namespace Burau

/-- In the variable `T` with `t = T²` the Alexander polynomial of a braid is its Conway polynomial
at `T - T⁻¹` up to a unit. -/
theorem exists_unit_mapDomain_alexander_eq_aeval_conwayPolynomial {m : ℕ} [NeZero m]
    (β : Braid.BraidGroup m) :
    ∃ v : ℤ[T;T⁻¹]ˣ, AddMonoidAlgebra.mapDomain (fun k : ℤ => 2 * k) (alexander β) =
      v * Polynomial.aeval (T 1 - T (-1) : ℤ[T;T⁻¹]) (conwayPolynomial β) := by
  rw [aeval_conwayPolynomial]
  split_ifs with h
  · exact ⟨1, by rw [one_mul, Units.val_one, one_mul]⟩
  · refine ⟨((isUnit_T (R := ℤ) (-1)).neg).unit, ?_⟩
    rw [IsUnit.unit_spec, ← mul_assoc, neg_mul_neg, ← T_add, neg_add_cancel, T_zero, one_mul]

end Burau

namespace Alexander

variable {n m : ℕ} {w : List (Fin (n - 1) × Bool)} {f : Fin m → Fin n}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}

/-- **The exterior piece.**  For a covering `π : F → A` with group `G` and path connected total
space of a space `A` homeomorphic to the exterior of a closed braid, and a homomorphism `ψ` that
is `t ^ a i` on every translation to which a meridian of the component `i` lifts, with
`a (lab q) = 1`, there is a based free complex over `ℤ[G]`, zero above some degree, mapping
bijectively on homology to the singular chains of `F`, whose torsion in every field `K` containing
`ℤ[t, t⁻¹]` is `ι u * ι Δ / (ι t - 1)` for a unit `u` of `ℤ[t, t⁻¹]` and the cofactor `Δ` at `q`
of the free differentials of the Artin relators. -/
theorem exists_exteriorPiece_of_colours (hw : w ≠ [])
    (hL : Braid.IsClosedBraidFrom w f L) (N : Knot.Tube L.toSphere)
    [CWComplex (Set.univ : Set ↥N.exterior)] [CWComplex.Finite (Set.univ : Set ↥N.exterior)]
    {A F G : Type} [TopologicalSpace A] [TopologicalSpace F] [PathConnectedSpace F] [Group G]
    [MulAction G F] [ContinuousConstSMul G F] {π : F → A} (hπ : IsQuotientCoveringMap π G)
    (h : A ≃ₜ ↥N.exterior) (ψ : G →* Multiplicative ℤ) (a : Fin m → ℤ) {lab : Fin n → Fin m}
    (hlab : ∀ k, (Braid.strandPerm w).SameCycle (f (lab k)) k) (q : Fin n) (hq₁ : a (lab q) = 1)
    (hψ : ∀ (e : F) (g : G) (γ : Path (h (π e)) (h (π e))) (c : Path e (g • e)),
      (∀ t, h (π (c t)) = γ t) → ∀ i, L.toSphere.IsMeridian i
        (FundamentalGroup.map N.exteriorInclusion (h (π e))
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) →
      ψ g = Multiplicative.ofAdd (a i)) :
    ∃ (k : ℕ → ℕ) (M : ℕ) (P : ChainComplex (ModuleCat.{0} (MonoidAlgebra ℤ G)) ℕ)
      (b : ∀ i, Module.Basis (Fin (k i)) (MonoidAlgebra ℤ G) (P.X i))
      (g : P ⟶ RelCWComplex.equivariantSingularComplex ℤ F G),
      ChainComplex.InjectiveOnHomology g ∧ ChainComplex.SurjectiveOnHomology g ∧
      (∀ i, M < i → k i = 0) ∧
      ∀ {K : Type} [Field K] (ι : ℤ[T;T⁻¹] →+* K), Function.Injective ι →
        ∃ u : ℤ[T;T⁻¹]ˣ, Torsion.acyclicTorsion
            (ExtendScalars.complex (ι.comp (groupRingHom ψ)) P)
            (fun i => ExtendScalars.basis (ι.comp (groupRingHom ψ)) (b i)) =
          ι u * ι ((multiMatrix (Braid.artinRelator w)
            (FreeGroup.lift fun s => Multiplicative.ofAdd (a (lab s)))).adjugate q q) /
            (ι (T 1) - 1) := by
  have hp : IsQuotientCoveringMap (h ∘ π) G := hπ.homeomorph_comp h
  obtain ⟨fam⟩ := CWComplex.FundamentalFamily.nonempty_iff.2 ⟨hp.isCoveringMap, hp.surjective⟩
  obtain ⟨g, hgi, hgs⟩ := RelCWComplex.exists_chainMap_equivariantSingularComplex ℤ hp fam
  choose B _ using fun i => RelCWComplex.exists_basis_equivariantCellularComplex ℤ hp fam i
  have hfin : ∀ i, _root_.Finite (RelCWComplex.cell (Set.univ : Set ↥N.exterior) i) :=
    fun i => RelCWComplex.FiniteType.finite_cell i
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1
    (RelCWComplex.FiniteDimensional.eventually_isEmpty_cell
      (C := (Set.univ : Set ↥N.exterior)) (D := ∅))
  let b := fun i => (B i).reindex (Finite.equivFin _)
  have hk : ∀ i, M < i → Nat.card (RelCWComplex.cell (Set.univ : Set ↥N.exterior) i) = 0 :=
    fun i hi => by
      have := hM i hi.le
      exact Nat.card_of_isEmpty
  refine ⟨_, M, _, b, g, hgi, hgs, hk, fun {K} _ ι hι => ?_⟩
  obtain ⟨u, hu⟩ := exists_unit_acyclicTorsion_exterior_of_colours hw hL N hp ψ a hlab q hq₁ hψ
    (fun _ => rfl) (fun i => ExtendScalars.basis (groupRingHom ψ) (b i)) ι hι
  refine ⟨u, ?_⟩
  rw [← map_one ι, ← map_sub, ← hu]
  exact ExtendScalars.acyclicTorsion_complex_comp (groupRingHom ψ) ι _
    (fun i => ExtendScalars.basis _ (b i)) (fun i => ExtendScalars.basis _ (b i))
    (fun i j => b i j) (fun i j => ExtendScalars.basis_apply _ (b i) j)
    (fun i j => ExtendScalars.basis_apply _ (b i) j) M hk

end Alexander
