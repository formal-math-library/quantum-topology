import Canon.AlgebraicTopology.FundamentalGroupoid.Realized
import Canon.Riemannian.Complete
import Canon.Riemannian.ConstantCurvature
import Canon.Riemannian.Isometry
import Canon.Riemannian.Volume
import Mathlib.Topology.Homotopy.Equiv

/-!
# Mostow–Prasad rigidity

Statements of the rigidity of finite-volume hyperbolic manifolds of dimension at least three.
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

/-- **Mostow rigidity for closed manifolds.** Closed hyperbolic manifolds are complete, and an
isomorphism of the fundamental groups of two of them, of dimension `n ≥ 3`, is realised by an
isometry.

Catalogue: qt-thm-w-mostow-rigidity-for-closed-hyperbolic-manifolds
First proved or stated (we believe): Mostow (1968), Quasi-conformal mappings in n-space and the rigidity of hyperbolic space forms [diffeomorphic closed manifolds]; Margulis (1970), The isometry of closed manifolds of constant negative curvature with the same fundamental group [isomorphic fundamental groups]. -/
theorem exists_isometry_isRealizedBy_of_compactSpace [CompactSpace M] [CompactSpace N] (hn : 3 ≤ n)
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x))
    (h : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : N => TangentSpace (𝓡 n) x))
    (hg : HasConstantCurvature g (-1)) (hh : HasConstantCurvature h (-1))
    (x : M) (y : N) (φ : FundamentalGroup M x ≃* FundamentalGroup N y) :
    IsComplete g ∧ IsComplete h ∧ ∃ f : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ N, IsIsometry g h f ∧
      FundamentalGroup.IsRealizedBy φ.toMonoidHom ⟨f, f.continuous⟩ := sorry

/-- **Mostow–Prasad rigidity, existence.** An isomorphism of the fundamental groups of two
complete hyperbolic manifolds of finite volume and dimension `n ≥ 3` is realised by an isometry.

Catalogue: qt-thm-w-mostowprasad-rigidity-for-finite-volume-hyperbol
First proved or stated (we believe): Mostow (1968), Quasi-conformal mappings in n-space and the rigidity of hyperbolic space forms (closed case); Prasad (1973), Strong rigidity of Q-rank 1 lattices (finite volume). -/
theorem exists_isometry_isRealizedBy (hn : 3 ≤ n)
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x))
    (h : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : N => TangentSpace (𝓡 n) x))
    (hgc : IsComplete g) (hg : HasConstantCurvature g (-1)) (hgv : Riemannian.volume g < ⊤)
    (hhc : IsComplete h) (hh : HasConstantCurvature h (-1)) (hhv : Riemannian.volume h < ⊤)
    (x : M) (y : N) (φ : FundamentalGroup M x ≃* FundamentalGroup N y) :
    ∃ f : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ N, IsIsometry g h f ∧
      FundamentalGroup.IsRealizedBy φ.toMonoidHom ⟨f, f.continuous⟩ := sorry

/-- **Mostow–Prasad rigidity, uniqueness.** At most one isometry of complete hyperbolic manifolds
of finite volume and dimension `n ≥ 3` realises a given isomorphism of fundamental groups.

Catalogue: qt-thm-w-uniqueness-of-the-isometry-realizing-a-fundament
First proved or stated (we believe): Mostow (1968), Quasi-conformal mappings in n-space and the rigidity of hyperbolic space forms [Corollary 12.2, finite volume]. -/
theorem isometry_eq_of_isRealizedBy (hn : 3 ≤ n)
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x))
    (h : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : N => TangentSpace (𝓡 n) x))
    (hgc : IsComplete g) (hg : HasConstantCurvature g (-1)) (hgv : Riemannian.volume g < ⊤)
    (hhc : IsComplete h) (hh : HasConstantCurvature h (-1)) (hhv : Riemannian.volume h < ⊤)
    (x : M) (y : N) (φ : FundamentalGroup M x ≃* FundamentalGroup N y)
    (f f' : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ N) (hf : IsIsometry g h f) (hf' : IsIsometry g h f')
    (hr : FundamentalGroup.IsRealizedBy φ.toMonoidHom ⟨f, f.continuous⟩)
    (hr' : FundamentalGroup.IsRealizedBy φ.toMonoidHom ⟨f', f'.continuous⟩) :
    f = f' := sorry

/-- **Geometric invariants are topological.** Two complete hyperbolic 3-manifolds of finite
volume with isomorphic fundamental groups, in particular two that are homeomorphic or merely
homotopy equivalent, are isometric, have the same volume, and have the same value of every
quantity that takes equal values on isometric hyperbolic 3-manifolds.

Catalogue: qt-thm-w-geometric-invariants-of-finite-volume-hyperbolic
First proved or stated (we believe): Mostow (1968), Quasi-conformal mappings in n-space and the rigidity of hyperbolic space forms [closed case]; Prasad (1973), Strong rigidity of Q-rank 1 lattices [finite-volume case]; Marden (1974), The geometry of finitely generated Kleinian groups [finite-volume case, dimension three, independently]. -/
theorem isometric_and_invariants_eq {M N : Type u}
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
      I M g = I N h := sorry

end Hyperbolic
