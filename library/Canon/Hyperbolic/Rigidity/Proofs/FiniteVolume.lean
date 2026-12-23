/-
Mostow–Prasad rigidity: the proofs for manifolds of finite volume.
-/
import Canon.Hyperbolic.Rigidity.Statements
import Canon.Lemmas.Hyperbolic.Rigidity.CoverIsometry
import Canon.Lemmas.Hyperbolic.Rigidity.FiniteVolume.ModelRigidity
import Canon.Lemmas.Hyperbolic.Rigidity.FiniteVolume.Volume
import Canon.Lemmas.Hyperbolic.Rigidity.InvariantsReduction
import Canon.Lemmas.Hyperbolic.Rigidity.TopologicalRigidity

/-!
# Proofs of Mostow–Prasad rigidity for hyperbolic manifolds of finite volume
-/

open scoped Manifold ContDiff ContinuousMap
open Bundle Riemannian

universe u v w

namespace Hyperbolic

variable {n : ℕ} {M : Type u} {N : Type v}
  [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [TopologicalSpace N] [T2Space N] [SecondCountableTopology N] [ConnectedSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]

/-- The deck groups are torsion-free lattices of the upper half-space; the isomorphism is the
conjugation by an isometry of the upper half-space, which descends.

Route: the source refers to Mostow and Prasad for the proof.  This is Prasad's extension of Mostow's
proof (`Hyperbolic.HalfSpaceModel.exists_conj_isometry_of_lattice`).  The lemma of Margulis
(`Hyperbolic.HalfSpaceModel.exists_margulis`), from the commutator estimate near the identity, gives
finitely many cusps outside whose horoballs the action is cocompact
(`Hyperbolic.HalfSpaceModel.IsTorsionFreeLattice.exists_cuspSystem`).  The isomorphism matches the
cusp stabilisers, recognised inside the abstract group
(`Hyperbolic.HalfSpaceModel.exists_peripheral_equiv`), so there is an equivariant quasi-isometry of
hyperbolic space, radial inside the horoballs
(`Hyperbolic.HalfSpaceModel.exists_equivariant_coarseBilipschitz_of_cusps`).  Its boundary map
(`Hyperbolic.HalfSpaceModel.exists_boundaryData`) is differentiable with injective derivative at
some point that is no cusp (`Quasisymmetric.exists_hasFDerivAt_injective_notMem`), and zooming in
there shows that it is the boundary map of an isometry
(`Hyperbolic.HalfSpaceModel.BoundaryData.exists_isometry`).  The theorem of Killing and Hopf
(`Hyperbolic.exists_isDevelopingCover`) carries this to the manifolds.  Departure: no ergodic
theorem and no Bieberbach theorem is used. -/
theorem exists_isometry_isRealizedBy_proved (hn : 3 ≤ n)
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x))
    (h : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : N => TangentSpace (𝓡 n) x))
    (hgc : IsComplete g) (hg : HasConstantCurvature g (-1)) (hgv : Riemannian.volume g < ⊤)
    (hhc : IsComplete h) (hh : HasConstantCurvature h (-1)) (hhv : Riemannian.volume h < ⊤)
    (x : M) (y : N) (φ : FundamentalGroup M x ≃* FundamentalGroup N y) :
    ∃ f : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ N, IsIsometry g h f ∧
      FundamentalGroup.IsRealizedBy φ.toMonoidHom ⟨f, f.continuous⟩ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let hm : HyperboloidCoord.IsModel (HalfSpaceModel.coord (n := m)) :=
    ⟨HalfSpaceModel.cosh_dist_coord, HalfSpaceModel.coord_surjective⟩
  obtain ⟨P, hP⟩ := exists_isDevelopingCover hm g hgc hg
  obtain ⟨Q, hQ⟩ := exists_isDevelopingCover hm h hhc hh
  have hp := hP.isCoveringMap.comp_homeomorph hm.toHomeomorph
  have hps := hP.surjective.comp hm.toHomeomorph.surjective
  have hq := hQ.isCoveringMap.comp_homeomorph hm.toHomeomorph
  have hqs := hQ.surjective.comp hm.toHomeomorph.surjective
  obtain ⟨x₀, hx₀⟩ := hps x
  obtain ⟨y₀, hy₀⟩ := hqs y
  obtain ⟨r, hrp, hrfree, hrtrans, hre⟩ := hp.exists_deckHom hP.exists_deck ⟨x₀, hx₀⟩
  obtain ⟨s, hsq, hsfree, hstrans, hse⟩ := hq.exists_deckHom hQ.exists_deck ⟨y₀, hy₀⟩
  have hr : Function.Injective r := fun α β hαβ => by
    refine (inv_mul_eq_one.1 (hrfree (β⁻¹ * α) x₀ ?_)).symm
    rw [map_mul, map_inv, hαβ, inv_mul_cancel]
    rfl
  have hs : Function.Injective s := fun α β hαβ => by
    refine (inv_mul_eq_one.1 (hsfree (β⁻¹ * α) y₀ ?_)).symm
    rw [map_mul, map_inv, hαβ, inv_mul_cancel]
    rfl
  have hΓ : HalfSpaceModel.IsTorsionFreeLattice r.range :=
    HalfSpaceModel.isTorsionFreeLattice_of_volume_lt_top hP hgv r.range
      (by rintro _ ⟨α, rfl⟩ z; exact hrp α z)
      fun a b hab => (hrtrans a b hab).elim fun α hα => ⟨r α, ⟨α, rfl⟩, hα⟩
  have hΓ' : HalfSpaceModel.IsTorsionFreeLattice (s.comp φ.toMonoidHom).range :=
    HalfSpaceModel.isTorsionFreeLattice_of_volume_lt_top hQ hhv _
      (by rintro _ ⟨α, rfl⟩ z; exact hsq (φ α) z)
      fun a b hab => (hstrans a b hab).elim fun β hβ =>
        ⟨s β, ⟨φ.symm β, by simp⟩, hβ⟩
  obtain ⟨G, hG⟩ := HalfSpaceModel.exists_conj_isometry_of_lattice (by omega) r
    (s.comp φ.toMonoidHom) hr (hs.comp φ.injective) hΓ hΓ'
  obtain ⟨f, hf, hreal⟩ := HalfSpaceModel.exists_homeomorph_isRealizedBy_of_conj hp hps hq hqs φ
    hrp hrtrans hsq hstrans hx₀ hy₀ hre hse (Φ := G) hG
  obtain ⟨F, hF, hFf⟩ := hP.exists_diffeomorph_isIsometry hQ G f hf
  refine ⟨F, hF, ?_⟩
  rwa [show (⟨F, F.continuous⟩ : C(M, N)) = ⟨f, f.continuous⟩ from ContinuousMap.ext hFf]

/-- An isomorphism of the fundamental groups is realised by an isometry, which preserves volume
and every isometry invariant.

Route: the source deduces this from the rigidity theorem.  Homotopy equivalent manifolds have
isomorphic fundamental groups (`Hyperbolic.nonempty_fundamentalGroup_mulEquiv`), and Mostow–Prasad
rigidity (`Hyperbolic.exists_isometry_isRealizedBy_proved`) gives an isometry, which preserves the
volume and the invariants (`Hyperbolic.isometric_and_invariants_eq_of_isIsometry`). -/
theorem isometric_and_invariants_eq_proved {M N : Type u}
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    [TopologicalSpace N] [T2Space N] [SecondCountableTopology N] [ConnectedSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x))
    (h : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : N => TangentSpace (𝓡 3) x))
    (hgc : IsComplete g) (hg : HasConstantCurvature g (-1)) (hgv : Riemannian.volume g < ⊤)
    (hhc : IsComplete h) (hh : HasConstantCurvature h (-1)) (hhv : Riemannian.volume h < ⊤)
    (x : M) (y : N)
    (hMN : Nonempty (FundamentalGroup M x ≃* FundamentalGroup N y) ∨ Nonempty (M ≃ₜ N) ∨
      Nonempty (M ≃ₕ N)) :
    (∃ f : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ N, IsIsometry g h f) ∧
    Riemannian.volume g = Riemannian.volume h ∧
    ∀ (V : Type w)
      (I : ∀ (X : Type u) [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
        [IsManifold (𝓡 3) ∞ X],
        ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
          (fun x : X => TangentSpace (𝓡 3) x) → V),
      (∀ (X Y : Type u) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
          [ConnectedSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] [IsManifold (𝓡 3) ∞ X]
          [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y] [ConnectedSpace Y]
          [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
          (a : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
            (fun x : X => TangentSpace (𝓡 3) x))
          (b : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
            (fun x : Y => TangentSpace (𝓡 3) x)),
          IsComplete a → HasConstantCurvature a (-1) → IsComplete b →
          HasConstantCurvature b (-1) → (∃ f : X ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y, IsIsometry a b f) →
          I X a = I Y b) →
      I M g = I N h := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) N
  have := PathConnectedSpace.of_locallyPathConnectedSpace (X := N)
  obtain ⟨φ⟩ := nonempty_fundamentalGroup_mulEquiv x y hMN
  obtain ⟨f, hf, -⟩ := exists_isometry_isRealizedBy_proved le_rfl g h hgc hg hgv hhc hh hhv x y φ
  exact isometric_and_invariants_eq_of_isIsometry g h hgc hg hhc hh hf

end Hyperbolic
