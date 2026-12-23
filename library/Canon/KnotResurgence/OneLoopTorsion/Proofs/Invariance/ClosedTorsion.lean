/-
The torsion of the comparison of two triangulations of a closed 3-manifold.
-/
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Invariance.Closed
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Invariance.Coefficients
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Invariance.SubdivisionComparison

/-!
# Comparisons in a closed 3-manifold

For unimodular coefficients the torsion of the comparison of two triangulations of a closed
3-manifold is that of the trivial coefficients.  Two triangulations have linear subdivisions that
a homeomorphism homotopic to the identity identifies; a linear subdivision has the torsion of the
trivial coefficients, and along the homotopy the comparison is a change of bases of determinant
one.

## Main results

* `SpineCalculus.Singular.exists_coneTorsion_ofHomeomorph`: the comparison with the image under
  a map homotopic to the identity.
* `SpineCalculus.coneTorsion_eq_trivial_of_subdivision`: the comparison with a subdivision.
* `SpineCalculus.coneTorsion_eq_trivial_of_closed`: two triangulations of a closed 3-manifold.
-/

noncomputable section

open Matrix Filter

namespace SpineCalculus

open SpineCalculus.Torsion

section Isomorphism

variable {F : Type} [Field F] {ι : ℕ → Type} [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)]

/-- The cone of a unimodular isomorphism of complexes has torsion a sign that only depends on the
index types. -/
theorem exists_matTorsion_coneMat_of_det_eq_one {m : ℕ} (hι : ∀ i, m < i → IsEmpty (ι i)) :
    ∃ s : ℤˣ, ∀ (M M' : ∀ n, Matrix (ι n) (ι (n + 1)) F) (f : ∀ n, Matrix (ι n) (ι n) F),
      (∀ n, M' n * M' (n + 1) = 0) → (∀ n, M n * f (n + 1) = f n * M' n) →
      (∀ n, (f n).det = 1) → matTorsion (coneMat M M' f) = ((s : ℤ) : F) := by
  obtain ⟨s, hs⟩ := exists_matTorsion_coneMat_one (F := F) hι
  refine ⟨s, fun M M' f hM' hf hdet => ?_⟩
  have h := matTorsion_coneMat_conj (M := M) (M₂ := M') (M' := M') (M'₂ := M') (f := f)
    (f₂ := fun _ => 1) (D := f) (D' := fun _ => 1)
    (fun n => by rw [hdet]; exact isUnit_one) (fun n => by rw [det_one]; exact isUnit_one)
    (fun n => (hf n).symm) (fun n => by rw [Matrix.one_mul, Matrix.mul_one])
    (fun n => rfl) hι hι
  simp only [hdet, det_one, _root_.one_zpow, Finset.prod_const_one, one_mul] at h
  rw [← h, hs M' hM']

end Isomorphism

namespace Singular

variable {X : Type*} [TopologicalSpace X] {F : Type} [Field F] {r : ℕ}

/-- A map that is homotopic to a chain map is a chain map, in matrices. -/
theorem LocalSystem.IsHomotopic.boundaryMatrix_mul_chainMatrix
    {ℒ : LocalSystem F (Fin r → F) X} {T T' : TriangulationB X}
    {f g : ∀ k, (T.Simplex k →₀ (Fin r → F)) →ₗ[F] (T'.Simplex k →₀ (Fin r → F))}
    (H : ℒ.IsHomotopic T T' f g)
    (hf : ∀ n, ℒ.boundaryMatrix T' n * chainMatrix (f (n + 1)) =
      chainMatrix (f n) * ℒ.boundaryMatrix T n) (n : ℕ) :
    ℒ.boundaryMatrix T' n * chainMatrix (g (n + 1)) =
      chainMatrix (g n) * ℒ.boundaryMatrix T n := by
  obtain ⟨h, h0, hs⟩ := H.exists_matrix
  cases n with
  | zero =>
    rw [hs 0, h0, Matrix.mul_add, Matrix.mul_add, ← Matrix.mul_assoc (ℒ.boundaryMatrix T' 0),
      ℒ.boundaryMatrix_mul_boundaryMatrix T', Matrix.zero_mul, add_zero, Matrix.add_mul, hf,
      Matrix.mul_assoc]
  | succ n =>
    rw [hs (n + 1), hs n, Matrix.mul_add, Matrix.mul_add,
      ← Matrix.mul_assoc (ℒ.boundaryMatrix T' (n + 1)),
      ℒ.boundaryMatrix_mul_boundaryMatrix T', Matrix.zero_mul, add_zero, Matrix.add_mul,
      Matrix.add_mul, hf, Matrix.mul_assoc (h n), ℒ.boundaryMatrix_mul_boundaryMatrix T,
      Matrix.mul_zero, add_zero, Matrix.mul_assoc]

/-- **Homotopic maps.** For unimodular local systems the comparison of a triangulation with its
image under a map homotopic to the identity has torsion a sign that does not depend on the local
system. -/
theorem exists_coneTorsion_ofHomeomorph (T : TriangulationB X) (h : X ≃ₜ X)
    (hh : (h : C(X, X)).Homotopic (ContinuousMap.id X)) :
    ∃ s : ℤˣ, ∀ ℒ : LocalSystem F (Fin r → F) X, (∀ σ, LinearMap.det (ℒ.val σ).toLinearMap = 1) →
      ℒ.coneTorsion T (.ofHomeomorph T.complex (T.toHomeomorph.trans h)) = ((s : ℤ) : F) := by
  classical
  obtain ⟨H⟩ := hh.symm
  obtain ⟨s, hs⟩ := exists_matTorsion_coneMat_of_det_eq_one (F := F)
    (ι := fun n => T.Simplex n × Fin r) (m := T.numVertices)
    fun i hi => isEmpty_simplex_prod T r hi.le
  refine ⟨s, fun ℒ hdet => ?_⟩
  set T' : TriangulationB X := .ofHomeomorph T.complex (T.toHomeomorph.trans h)
  obtain ⟨M, hM, hg⟩ :=
    ((ℒ.eventually_isFineFor T T').and (ℒ.eventually_isHomotopic_gauge T h H)).exists
  rw [← ℒ.coneTorsion_eq_of_isHomotopic T T' hM hg]
  refine hs _ _ _ (ℒ.boundaryMatrix_mul_boundaryMatrix T)
    (hg.boundaryMatrix_mul_chainMatrix fun n => ℒ.boundaryMatrix_mul_comparisonMatrix hM n)
    fun n => ?_
  -- the simplices of the two triangulations are the same
  exact (det_chainMatrix_gauge (k := n) (fun k T s => ℒ.segment (convex_prismSet k)
    (LocalSystem.moveHomotopy H k s.toSingular) (level k 0 (SingularSubdivision.vertices k 0))
    (level k 1 (SingularSubdivision.vertices k 0))) T).trans
    (Finset.prod_eq_one fun t _ => hdet _)

end Singular

open Singular Singular.LocalSystem

variable {X : Type*} [TopologicalSpace X] {x₀ : X} {F : Type} [Field F] {r : ℕ}
  (γ : ∀ x, Path.Homotopic.Quotient x₀ x)
  (ρ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin r) F)

/-- A unimodular representation gives unimodular transports. -/
theorem det_ofRepresentation (hdet : ∀ g, (ρ g : Matrix (Fin r) (Fin r) F).det = 1)
    (σ : C(SingularSubdivision.Splx 1, X)) :
    LinearMap.det ((ofRepresentation γ ρ).val σ).toLinearMap = 1 :=
  (LinearMap.det_toLin' _).trans (hdet _)

/-- **The comparison with a linear subdivision has the torsion of the trivial coefficients.** -/
theorem coneTorsion_eq_trivial_of_subdivision {T A : TriangulationB X}
    (h : IsLinearSubdivision T A) (hdet : ∀ g, (ρ g : Matrix (Fin r) (Fin r) F).det = 1) :
    (ofRepresentation γ ρ).coneTorsion T A =
      (ofRepresentation γ (1 : _ →* Matrix.GeneralLinearGroup (Fin r) F)).coneTorsion T A := by
  obtain ⟨N, hN, h1, h2⟩ := (((ofRepresentation γ ρ).eventually_isFineFor T A).and
    (((ofRepresentation γ (1 : _ →* Matrix.GeneralLinearGroup (Fin r) F)).eventually_isFineFor
      T A).and (eventually_matTorsion_comparison_eq_trivial γ ρ h hdet))).exists
  rw [← coneTorsion_eq _ T A hN, ← coneTorsion_eq _ T A h1]
  rw [show (ofRepresentation γ ρ).boundaryMatrix A = A.twistedBoundary ρ γ from
      funext (boundaryMatrix_ofRepresentation A γ ρ),
    show (ofRepresentation γ ρ).boundaryMatrix T = T.twistedBoundary ρ γ from
      funext (boundaryMatrix_ofRepresentation T γ ρ)]
  rw [show (ofRepresentation γ 1).boundaryMatrix A =
      A.twistedBoundary (1 : _ →* Matrix.GeneralLinearGroup (Fin r) F) γ from
      funext (boundaryMatrix_ofRepresentation A γ 1),
    show (ofRepresentation γ 1).boundaryMatrix T =
      T.twistedBoundary (1 : _ →* Matrix.GeneralLinearGroup (Fin r) F) γ from
      funext (boundaryMatrix_ofRepresentation T γ 1)]
  exact h2

/-- **Closed 3-manifolds.** For unimodular coefficients the torsion of the comparison of two
triangulations is that of the trivial coefficients. -/
theorem coneTorsion_eq_trivial_of_closed [T2Space X] [CompactSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] (T T' : TriangulationB X)
    (hdet : ∀ g, (ρ g : Matrix (Fin r) (Fin r) F).det = 1) :
    (ofRepresentation γ ρ).coneTorsion T T' =
      (ofRepresentation γ (1 : _ →* Matrix.GeneralLinearGroup (Fin r) F)).coneTorsion T T' := by
  obtain ⟨A, h, hh, hA, hB⟩ := exists_common_subdivision_homotopic T T'
  set B : TriangulationB X := .ofHomeomorph A.complex (A.toHomeomorph.trans h)
  obtain ⟨s, hs⟩ := exists_coneTorsion_ofHomeomorph (F := F) (r := r) A h hh
  obtain ⟨s₁, hs₁⟩ := exists_coneTorsion_trans F r T A B
  obtain ⟨s₂, hs₂⟩ := exists_coneTorsion_trans F r T T' B
  -- both systems have `s₁ ℓ(A, B) ℓ(T, A) = s₂ ℓ(T', B) ℓ(T, T')`
  have key : ∀ ℒ : LocalSystem F (Fin r → F) X, (∀ σ, LinearMap.det (ℒ.val σ).toLinearMap = 1) →
      ℒ.coneTorsion T' B * ℒ.coneTorsion T T' =
        ((s₂ : ℤ) : F) * (((s₁ : ℤ) : F) * (((s : ℤ) : F) * ℒ.coneTorsion T A)) := fun ℒ hℒ => by
    rw [← hs ℒ hℒ, ← hs₁ ℒ]
    exact eq_intUnit_cast_mul (hs₂ ℒ)
  have hρ := key _ (det_ofRepresentation γ ρ hdet)
  rw [coneTorsion_eq_trivial_of_subdivision γ ρ hB hdet,
    coneTorsion_eq_trivial_of_subdivision γ ρ hA hdet,
    ← key _ (det_ofRepresentation γ 1 fun _ => by simp)] at hρ
  exact mul_left_cancel₀ (coneTorsion_ne_zero _ T' B) hρ

end SpineCalculus

end
