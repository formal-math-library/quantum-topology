/-
A basis of the fusion space of one tetrahedron in the Crane–Yetter–Kauffman sum over states.
-/
import Canon.Lemmas.CraneYetter.Colouring
import Canon.Lemmas.CraneYetter.SymbolHom
import Canon.Lemmas.CraneYetter.TracePairing
import Canon.Lemmas.LinearAlgebra.DualContraction

/-!
# The basis of one tetrahedron

In a ribbon fusion category whose simple objects have the scalars as endomorphisms the trace
pairs the fusion space of a tetrahedron perfectly with the space of the morphisms in the
opposite direction.  In an oriented triangulation in which no tetrahedron lies on more than
two 4-simplices, a tetrahedron that lies on two of them carries the basis vector of a state
in one network and the dual vector in the other, so that the sum over the basis is the
contraction of a bilinear form along a basis and its dual basis: it does not depend on the
basis.

* `CraneYetter.tracePairing`: the trace pairing as a bilinear map.
* `CraneYetter.eq_zero_of_forall_trace_comp_eq_zero_of_isPremodular`: it is not degenerate.
* `CraneYetter.IsInvariantValue.trace_comp_dualVector_of_isPremodular`: the dual vectors
  form the dual family of a basis.
* `CraneYetter.IsInvariantValue.sum_finprod_symbolHom_update_eq`: the sum over a basis of
  the fusion space of one tetrahedron, the coupons of the others held fixed, does not depend
  on the basis.
-/

namespace CraneYetter

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex

universe w v u w'

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

/-- The pairing `(f, g) ↦ tr (f ≫ g)` of the morphisms `X ⟶ Y` with the morphisms `Y ⟶ X`
by the scalar of the trace of `θ`, in a category whose unit object has the scalars as
endomorphisms. -/
noncomputable def tracePairing [MonoidalPreadditive C] [MonoidalLinear k C]
    (hunit : Function.Bijective (algebraMap k (End (𝟙_ C)))) (θ : 𝟭 C ≅ 𝟭 C) (X Y : C) :
    (X ⟶ Y) →ₗ[k] (Y ⟶ X) →ₗ[k] k :=
  LinearMap.mk₂ k (fun f g => endScalar k (ribbonTrace θ (f ≫ g)))
    (fun f f' g => by rw [Preadditive.add_comp, endScalar_ribbonTrace_add hunit])
    (fun c f g => by rw [Linear.smul_comp, endScalar_ribbonTrace_smul hunit]; rfl)
    (fun f g g' => by rw [Preadditive.comp_add, endScalar_ribbonTrace_add hunit])
    (fun c f g => by rw [Linear.comp_smul, endScalar_ribbonTrace_smul hunit]; rfl)

/-- In a ribbon fusion category whose simple objects have the scalars as endomorphisms, only
the zero morphism `Y ⟶ X` pairs to zero with all morphisms `X ⟶ Y` under the trace. -/
theorem eq_zero_of_forall_trace_comp_eq_zero_of_isPremodular {θ : 𝟭 C ≅ 𝟭 C}
    (hθ : IsPremodular k θ) (hend : ∀ (X : C) [Simple X], Module.finrank k (X ⟶ X) = 1)
    {X Y : C} (w : Y ⟶ X) (hw : ∀ v : X ⟶ Y, endScalar k (ribbonTrace θ (v ≫ w)) = 0) :
    w = 0 := by
  classical
  have hF : IsFusion k C := hθ.1
  have := hF.monoidalPreadditiveB
  have := hF.monoidalLinear
  have hunit := hF.unit_end
  have : Module.Finite k (Y ⟶ X) := hF.finite_hom Y X
  let b' := Module.finBasis k (Y ⟶ X)
  refine b'.ext_elem fun i => ?_
  obtain ⟨g, hg, -⟩ := existsUnique_trace_comp_eq hθ hend b' i
  have h1 : endScalar k (ribbonTrace θ (w ≫ g)) = b'.repr w i := by
    conv_lhs => rw [← b'.sum_repr w]
    rw [Preadditive.sum_comp, endScalar_ribbonTrace_sum hunit]
    simp only [Linear.smul_comp, endScalar_ribbonTrace_smul hunit, hg, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [ribbonTrace_comm, hw g] at h1
  rw [← h1, map_zero, Finsupp.zero_apply]

namespace IsInvariantValue

open Classical in
/-- In a ribbon fusion category whose simple objects have the scalars as endomorphisms the
dual vectors of a basis form its dual family for the trace pairing. -/
theorem trace_comp_dualVector_of_isPremodular {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsPremodular k θ)
    (hend : ∀ (X : C) [Simple X], Module.finrank k (X ⟶ X) = 1) {X Y : C} {ι : Type*}
    (b : Module.Basis ι k (X ⟶ Y)) (i j : ι) :
    endScalar k (ribbonTrace θ (b j ≫ dualVector k θ b i)) = if j = i then 1 else 0 := by
  have h := existsUnique_trace_comp_eq hθ hend b i
  unfold dualVector
  rw [dif_pos h]
  exact h.choose_spec.1 j

variable {X : Type w'} [TopologicalSpace X] {T : TriangulationB X}

open Classical in
/-- The sum, over a basis of the fusion space of one tetrahedron, of the products of the
symbols of all 4-simplices with the basis vector and its dual vector on the coupons of that
tetrahedron and arbitrary morphisms on the others, does not depend on the basis. -/
theorem sum_finprod_symbolHom_update_eq {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsPremodular k θ)
    (hend : ∀ (X : C) [Simple X], Module.finrank k (X ⟶ X) = 1) {I : Type*} (S : I → C)
    (l : T.complex.toPreAbstractSimplicialComplex.OrdTriangle → I) (oT : T.Orientation 4)
    (h2 : ∀ t : T.Simplex 3, Nat.card {s : T.Simplex 4 // t.1 ⊆ s.1} ≤ 2)
    (τ₀ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron) {n : Type*} [Fintype n]
    (c c' : Module.Basis n k (FusionSpace S l τ₀)) (u : ∀ τ, FusionSpace S l τ)
    (g : ∀ τ, CoFusionSpace S l τ) :
    ∑ i, ∏ᶠ ξ : T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex,
        symbolHom k θ S l ξ (∃ t : T.Simplex 4, (∀ i, t.vertex i = ξ.toFun i) ∧ oT.sign t = 1)
          (Function.update u τ₀ (c i)) (Function.update g τ₀ (dualVector k θ c i)) =
      ∑ i, ∏ᶠ ξ : T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex,
        symbolHom k θ S l ξ (∃ t : T.Simplex 4, (∀ i, t.vertex i = ξ.toFun i) ∧ oT.sign t = 1)
          (Function.update u τ₀ (c' i)) (Function.update g τ₀ (dualVector k θ c' i)) := by
  have hF : IsFusion k C := hθ.1
  have := hF.monoidalPreadditiveB
  have := hF.monoidalLinear
  have hunit := hF.unit_end
  rcases forall_not_isFaceOf_or_exists_isBasisFace_isDualFace oT h2 τ₀ with
    hnone | ⟨ξ₁, ξ₂, hne, hb, hd, hothers⟩
  · have key : ∀ (x : FusionSpace S l τ₀) (y : CoFusionSpace S l τ₀),
        ∏ᶠ ξ : T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex,
          symbolHom k θ S l ξ
            (∃ t : T.Simplex 4, (∀ i, t.vertex i = ξ.toFun i) ∧ oT.sign t = 1)
            (Function.update u τ₀ x) (Function.update g τ₀ y) =
        ∏ᶠ ξ : T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex,
          symbolHom k θ S l ξ
            (∃ t : T.Simplex 4, (∀ i, t.vertex i = ξ.toFun i) ∧ oT.sign t = 1) u g :=
      fun x y => finprod_congr fun ξ =>
        symbolHom_update_of_not_isFaceOf θ S l ξ _ (hnone ξ) u g x y
    simp only [key]
  · obtain ⟨L₁, hL₁⟩ := exists_linearMap_symbolHom_update_of_isBasisFace hunit hθ.2 S l ξ₁ _
      hb u g
    obtain ⟨L₂, hL₂⟩ := exists_linearMap_symbolHom_update_of_isDualFace hunit hθ.2 S l ξ₂ _
      hd u g
    have := Fintype.ofFinite T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex
    set r : k := ∏ ξ ∈ (Finset.univ.erase ξ₁).erase ξ₂,
      symbolHom k θ S l ξ
        (∃ t : T.Simplex 4, (∀ i, t.vertex i = ξ.toFun i) ∧ oT.sign t = 1) u g with hr
    have key : ∀ (x : FusionSpace S l τ₀) (y : CoFusionSpace S l τ₀),
        ∏ᶠ ξ : T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex,
          symbolHom k θ S l ξ
            (∃ t : T.Simplex 4, (∀ i, t.vertex i = ξ.toFun i) ∧ oT.sign t = 1)
            (Function.update u τ₀ x) (Function.update g τ₀ y) = L₁ x * (L₂ y * r) := by
      intro x y
      rw [finprod_eq_prod_of_fintype, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ξ₁),
        ← Finset.mul_prod_erase (Finset.univ.erase ξ₁) _
          (Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ ξ₂⟩), hL₁, hL₂, hr]
      congr 2
      refine Finset.prod_congr rfl fun ξ hξ => ?_
      have hξ₂ := (Finset.mem_erase.1 hξ).1
      have hξ₁ := (Finset.mem_erase.1 (Finset.mem_erase.1 hξ).2).1
      exact symbolHom_update_of_not_isFaceOf θ S l ξ _ (hothers ξ hξ₁ hξ₂) u g x y
    simp only [key]
    let β : FusionSpace S l τ₀ →ₗ[k] CoFusionSpace S l τ₀ →ₗ[k] k :=
      LinearMap.mk₂ k (fun x y => L₁ x * (L₂ y * r))
        (fun x x' y => by rw [map_add, add_mul])
        (fun a x y => by rw [map_smul, smul_eq_mul, smul_eq_mul, mul_assoc])
        (fun x y y' => by rw [map_add, add_mul, mul_add])
        (fun a x y => by rw [map_smul, smul_eq_mul, smul_eq_mul]; ring)
    exact LinearMap.sum_basis_dual_eq (tracePairing hunit θ _ _) β
      (fun w hw => eq_zero_of_forall_trace_comp_eq_zero_of_isPremodular hθ hend w hw)
      c (dualVector k θ c) (fun i j => trace_comp_dualVector_of_isPremodular hθ hend c i j)
      c' (dualVector k θ c') (fun i j => trace_comp_dualVector_of_isPremodular hθ hend c' i j)

end IsInvariantValue

end CraneYetter
