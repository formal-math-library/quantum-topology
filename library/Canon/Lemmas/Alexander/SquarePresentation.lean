/-
A square presentation matrix of the Alexander module of a group of deficiency one.
-/
import Canon.Lemmas.Alexander.CyclicCover
import Canon.Lemmas.Alexander.FoxCrowell
import Canon.Lemmas.Knot.KnotGroupPresentation
import Canon.Lemmas.RingTheory.ModuleOrder

/-!
# A square presentation matrix of the Alexander module

Let `G` be a group with a presentation with `n + 1` generators and `n` relators, and `ψ` a
homomorphism from `G` onto the infinite cyclic group.  By the Fox–Crowell presentation, the
Alexander module of `(G, ψ)` is the quotient of `ℤ[t, t⁻¹]^(n + 1)` by the `n` rows of the
Alexander matrix together with one more row, the abelianised Fox differential of a word that `ψ`
sends to `t`.  So the Alexander module is the cokernel of a square matrix, and the determinant of
this matrix is an order of the module (`Alexander.Module.exists_square_presentation`).

Knot groups have presentations of this kind.  Hence the Alexander module of a knot in the
3-sphere is the cokernel of a square matrix
(`Alexander.Module.exists_square_presentation_of_knot`), and its orders, computed from any group
isomorphic to the knot group, are the Alexander polynomials of the knot complement
(`Alexander.isAlexanderPolynomial_complement_of_isOrder_of_mulEquiv`).
-/

open scoped LaurentPolynomial Manifold

namespace Alexander

/-- **A group with a presentation of deficiency one has an Alexander module with a square
presentation matrix**, whose determinant is an order of the module. -/
theorem Module.exists_square_presentation {G : Type*} [Group G] {n : ℕ}
    (r : Fin n → FreeGroup (Fin (n + 1))) (e : PresentedGroup (Set.range r) ≃* G)
    (ψ : G →* Multiplicative ℤ) (hψ : Function.Surjective ψ) :
    ∃ P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ[T;T⁻¹],
      Nonempty (Alexander.Module ψ hψ ≃ₗ[ℤ[T;T⁻¹]]
        (Fin (n + 1) → ℤ[T;T⁻¹]) ⧸ LinearMap.range P.mulVecLin) ∧
      _root_.Module.IsOrderB ℤ[T;T⁻¹] (Alexander.Module ψ hψ) P.det := by
  have hπ := surjective_comp_presentedGroup_mk (Set.range r) e
  have hker := ker_comp_presentedGroup_mk (Set.range r) e
  obtain ⟨g₀, hg₀⟩ := hψ (Multiplicative.ofAdd 1)
  obtain ⟨w₀, rfl⟩ := hπ g₀
  -- the rows of the Alexander matrix and the differential of `w₀`, numbered from `0` to `n`
  let A : Matrix (Option (Fin n)) (Fin (n + 1)) ℤ[T;T⁻¹] :=
    Matrix.withRow
      (laurentRow (ψ.comp (e.toMonoidHom.comp (PresentedGroup.mk (Set.range r)))) w₀)
      (laurentMatrix r (ψ.comp (e.toMonoidHom.comp (PresentedGroup.mk (Set.range r)))))
  let P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ[T;T⁻¹] :=
    (A.submatrix (finSuccEquiv n) id).transpose
  have hrange : LinearMap.range P.mulVecLin =
      relSubmodule r (e.toMonoidHom.comp (PresentedGroup.mk (Set.range r))) ψ w₀ := by
    rw [Matrix.range_mulVecLin]
    refine congrArg (Submodule.span ℤ[T;T⁻¹]) ?_
    exact (finSuccEquiv n).surjective.range_comp A
  let E : Alexander.Module ψ hψ ≃ₗ[ℤ[T;T⁻¹]]
      (Fin (n + 1) → ℤ[T;T⁻¹]) ⧸ LinearMap.range P.mulVecLin :=
    (Module.presentationEquiv r _ ψ w₀ hπ hker hψ hg₀).trans
      (Submodule.quotEquivOfEq _ _ hrange.symm)
  refine ⟨P, ⟨E⟩, _root_.Module.isOrder_det_of_isPresentationMatrix P
    ⟨E.symm.toLinearMap ∘ₗ Submodule.mkQ _,
      E.symm.surjective.comp (Submodule.mkQ_surjective _), ?_⟩⟩
  rw [LinearEquiv.ker_comp, Submodule.ker_mkQ]

section Knot

variable (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)

/-- **The Alexander module of a knot has a square presentation matrix**: for a group `G`
isomorphic to the group of a knot in the 3-sphere and a homomorphism `ψ` from `G` onto the
infinite cyclic group, the Alexander module of `(G, ψ)` is the cokernel of a square matrix over
the Laurent polynomials, whose determinant is an order of the module. -/
theorem Module.exists_square_presentation_of_knot {G : Type*} [Group G] (x : ↥K.complement)
    (e : G ≃* FundamentalGroup ↥K.complement x) (ψ : G →* Multiplicative ℤ)
    (hψ : Function.Surjective ψ) :
    ∃ (n : ℕ) (P : Matrix (Fin n) (Fin n) ℤ[T;T⁻¹]),
      Nonempty (Alexander.Module ψ hψ ≃ₗ[ℤ[T;T⁻¹]]
        (Fin n → ℤ[T;T⁻¹]) ⧸ LinearMap.range P.mulVecLin) ∧
      _root_.Module.IsOrderB ℤ[T;T⁻¹] (Alexander.Module ψ hψ) P.det := by
  obtain ⟨n, r, ⟨e'⟩⟩ := K.exists_deficiency_one_presentation x
  obtain ⟨P, hP, hdet⟩ := Module.exists_square_presentation r (e'.trans e.symm) ψ hψ
  exact ⟨n + 1, P, hP, hdet⟩

/-- For a group `G` isomorphic to the group of a knot in the 3-sphere, the orders of the
Alexander module of any homomorphism from `G` onto the infinite cyclic group are Alexander
polynomials of the knot complement. -/
theorem isAlexanderPolynomial_complement_of_isOrder_of_mulEquiv {G : Type*} [Group G]
    (x : ↥K.complement) (e : G ≃* FundamentalGroup ↥K.complement x) (ψ : G →* Multiplicative ℤ)
    (hψ : Function.Surjective ψ) {Δ : ℤ[T;T⁻¹]}
    (hΔ : _root_.Module.IsOrderB ℤ[T;T⁻¹] (Alexander.Module ψ hψ) Δ) :
    IsAlexanderPolynomial ↥K.complement Δ := by
  have hφ : Function.Surjective (ψ.comp e.symm.toMonoidHom) := hψ.comp e.symm.surjective
  have he : (ψ.comp e.symm.toMonoidHom).comp e.toMonoidHom = ψ := by
    ext g
    simp
  exact isAlexanderPolynomial_complement_of_isOrder K x _ hφ
    ((isOrder_congr ψ hψ _ hφ e he Δ).1 hΔ)

end Knot

end Alexander
