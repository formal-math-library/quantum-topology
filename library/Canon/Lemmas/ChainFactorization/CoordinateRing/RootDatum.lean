/-
The coordinate ring of a connected reductive group, recognised by its root datum.
-/
import Canon.Lemmas.LanglandsSatake.ReductiveIso
import Canon.Lemmas.MainEquivalence.Groups.PinningsAlongIsomorphisms
import Canon.Lemmas.StatementNotions.GenusOne.ClassicalCell
import Canon.Lemmas.StatementNotions.GenusOne.GenericPairs

/-!
# The coordinate ring of the connected reductive group with a given root datum

A connected reductive group over the complex numbers is determined by its root datum, and every root
datum occurs.  `ChainFactorization.ClassicalFunctions D`, which is made of matrix coefficients of
representations of the Lie algebra, is the coordinate ring of the group with the root datum `D`.

## Main result

* `ChainFactorization.ClassicalFunctions.nonempty_bialgEquiv_iff_isReductive`: the Hopf algebras
  isomorphic to `ClassicalFunctions D` are the coordinate rings of the connected reductive groups
  with the root datum `D`.
-/

noncomputable section

open HopfAlgebra FurtherNotions.QuantumGroup.ReductiveDatum QuantumGroup ShortProofs.GoodLocus
open StatementNotions.CommutingPairs StatementNotions.GenusOne

namespace ChainFactorization.ClassicalFunctions

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]

/-- The roots of the base are the simple roots. -/
private theorem image_support_base [DecidableEq I] (D : ReductiveDatum I Λ) :
    (rootDatum D).root '' (base D).support = Set.range D.root := by
  ext x
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨(simpleEquiv D).symm ⟨j, hj⟩, by rw [← root_simpleEquiv, Equiv.apply_symm_apply]⟩
  · rintro ⟨i, rfl⟩
    exact ⟨simpleEquiv D i, (simpleEquiv D i).2, root_simpleEquiv D i⟩

/-- **`ClassicalFunctions D` is the coordinate ring of the connected reductive group with the root
datum `D`.**  A commutative Hopf algebra `H` over `ℂ` is isomorphic to it exactly when the affine
group scheme `G = Spec H` is reductive and connected and has the root datum `D`: there is a Borel
subgroup of `G` with a maximal torus whose character lattice is the weight lattice `Λ` of `D`, such
that the simple roots are the `D.root i` and the coroot of `D.root i` is `D.coroot i`. -/
theorem nonempty_bialgEquiv_iff_isReductive (D : ReductiveDatum I Λ) (H : Type) [CommRing H]
    [HopfAlgebra ℂ H] :
    Nonempty (ClassicalFunctions D ≃ₐc[ℂ] H) ↔
      IsReductive ℂ H ∧ ConnectedSpace (PrimeSpectrum H) ∧ ∃ P : BorelTorus ℂ H Λ,
        P.simpleRoots = Set.range D.root ∧ ∀ i, P.IsCoroot (D.root i) (D.coroot i) := by
  classical
  have := finiteType_classicalFunctions D
  have := isDomain_classicalFunctions D
  have hD := isReductive_classicalFunctions D
  have : Finite D.cartan.roots := D.isFiniteType.finite_roots
  have := Fintype.ofFinite D.cartan.roots
  constructor
  · rintro ⟨e⟩
    obtain ⟨φ₀, -, ⟨F⟩⟩ := exists_classicalRootDecomposition D
    have : Algebra.FiniteType ℂ H := .equiv inferInstance (e : ClassicalFunctions D ≃ₐ[ℂ] H)
    let e' := PrimeSpectrum.homeomorphOfRingEquiv (e : ClassicalFunctions D ≃+* H)
    have hc : ConnectedSpace (PrimeSpectrum H) := e'.surjective.connectedSpace e'.continuous
    let F' := MainEquivalence.mapDecomposition F e.symm
    have hb := F'.hasBasedRootDatum_toPinning F'.minimal_isTorus_ker (base D)
    refine ⟨LanglandsSatake.isReductive_of_bialgEquiv e hD, hc,
      (F'.toPinning F'.minimal_isTorus_ker (base D)).toBorelTorus, ?_, fun i => ?_⟩
    · rw [← hb.image_support, image_support_base]
    · have h := hb.isCoroot (simpleEquiv D i)
      rwa [root_simpleEquiv, coroot_simpleEquiv] at h
  · rintro ⟨hH, hc, P, hP, hcor⟩
    have := hH.1
    obtain ⟨ι, _, R, -, _, ⟨F⟩⟩ := hH.exists_rootDecomposition P.torus_surjective fun ξ hξ =>
      IsReductive.mem_range_torusLieHom_of_forall_lie_eq_zero P.torus_surjective P.isMaximalTorus
        hH hξ
    have := Fintype.ofFinite ι
    obtain ⟨b, -, hb⟩ := F.exists_hasBasedRootDatum (P := P)
    obtain ⟨T, -⟩ := (F.toPinning F.minimal_isTorus_ker b).exists_triangularFrame_borel F
      (F.hasBasedRootDatum_toPinning _ b)
    obtain ⟨φ₀, -, ⟨T₀⟩⟩ := exists_triangularFrame D
    -- the simple roots of `D` and of `G` have the same indices
    have hex : ∀ i, ∃ j : b.support, R.root j = D.root i := fun i => by
      obtain ⟨j, hj, h⟩ : D.root i ∈ R.root '' b.support := by
        rw [hb.image_support, hP]
        exact ⟨i, rfl⟩
      exact ⟨⟨j, hj⟩, h⟩
    choose j hj using hex
    have hjb : Function.Bijective j := by
      refine ⟨fun i i' h => (simpleEquiv D).injective <| Subtype.ext <|
        (rootDatum D).root.injective ?_, fun s => ?_⟩
      · rw [root_simpleEquiv, root_simpleEquiv, ← hj, ← hj, h]
      · obtain ⟨i, hi⟩ : R.root s ∈ Set.range D.root := by
          rw [← hP, ← hb.image_support]
          exact ⟨s, s.2, rfl⟩
        exact ⟨i, Subtype.ext (R.root.injective ((hj i).trans hi))⟩
    let σ := (simpleEquiv D).symm.trans (Equiv.ofBijective j hjb)
    have hσ : ∀ i, σ (simpleEquiv D i) = j i := fun i =>
      congrArg j ((simpleEquiv D).symm_apply_apply i)
    obtain ⟨Φ, -⟩ := T.existsUnique_bialgEquiv T₀ (AddEquiv.refl Λ) σ (fun i => by
      obtain ⟨i, rfl⟩ := (simpleEquiv D).surjective i
      rw [hσ, hj, root_simpleEquiv, AddEquiv.refl_apply]) (fun i x => by
      obtain ⟨i, rfl⟩ := (simpleEquiv D).surjective i
      rw [hσ]
      exact (DFunLike.congr_fun ((hb.isCoroot (j i)).unique P ((hj i).symm ▸ hcor i)) x).trans
        (congrArg (· x) (coroot_simpleEquiv D i)).symm) hH hD
    exact ⟨Φ⟩

end ChainFactorization.ClassicalFunctions

end
