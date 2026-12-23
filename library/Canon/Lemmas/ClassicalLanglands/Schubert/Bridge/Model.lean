/-
The data of the lattice model of the affine Grassmannian of `(G, B, T)`.
-/
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Semisimple.Integral
import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.RootDatum
import Canon.Lemmas.ClassicalLanglands.Schubert.Lattice.WeightRep

/-!
# The lattice model of `(G, B, T)`

For a connected reductive group with a Borel subgroup and a maximal torus the lattice model of
the affine Grassmannian needs a cell datum with the root decomposition and the base of the Borel
subgroup, a weight representation whose coefficients generate and a normalised integral.

## Main results

* `HopfAlgebra.BorelTorus.exists_latticeModel`: these data exist.
-/

noncomputable section

open RootPairing

universe u

namespace HopfAlgebra.BorelTorus

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X]

/-- A connected reductive group with a Borel subgroup and a maximal torus has the data of the
lattice model. -/
theorem exists_latticeModel (P : BorelTorus k H X) (hH : IsReductive k H) :
    ∃ (ι : Type u) (_ : Finite ι) (D : CellDatum k H ι X (X →+ ℤ)) (b : D.P.Base)
      (F : RootDecomposition P.torus D.P) (n : ℕ) (_ : NeZero n) (V : WeightRep D.torus n)
      (μ : H →ₗ[k] k),
      D.torus = P.torus ∧ D.root = F.rootCurve ∧ Function.Surjective D.torus ∧ D.P.IsReduced ∧
      (∀ x l, D.P.toLinearMap x l = l x) ∧ (∀ i, i ∈ D.lpos ↔ b.IsPos i) ∧
      P.borel = F.borelIdeal b ∧ P.radical = F.radicalIdeal b ∧
      P.HasBasedRootDatum D.P b ∧ P.positiveRoots = D.P.root '' {i | b.IsPos i} ∧
      Algebra.adjoin k (Set.range fun p : Fin n × Fin n => V.c p.1 p.2) = ⊤ ∧
      RightComodule.IsNormalizedIntegral μ := by
  have := hH.1
  obtain ⟨ι, hι, D, b, F, htor, hroot, hsurj, hred, hev, hlpos, hB, hN, hbrd, hpos⟩ :=
    P.exists_cellDatum hH
  obtain ⟨n, hn, V, hgen⟩ := exists_weightRep D.torus
  obtain ⟨μ, hμ⟩ := hH.exists_isNormalizedIntegral
  exact ⟨ι, hι, D, b, F, n, ⟨hn.ne'⟩, V, μ, htor, hroot, hsurj, hred, hev, hlpos, hB, hN, hbrd,
    hpos, hgen, hμ⟩

end HopfAlgebra.BorelTorus
