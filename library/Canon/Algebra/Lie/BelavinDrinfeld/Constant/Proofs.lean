import Canon.Algebra.Lie.BelavinDrinfeld.Constant.Statements
import Canon.Lemmas.Lie.SimpleInvariantForm
import Canon.Lemmas.Lie.ClassicalRMatrix.Adapted
import Canon.Lemmas.Lie.ClassicalRMatrix.ConstantOperator
import Canon.Lemmas.Lie.ClassicalRMatrix.Extraction

/-!
# The classification of constant r-matrices: the proof

The proof of the theorem of Belavin and Drinfeld on the solutions of the classical Yang-Baxter
equation whose symmetric part is the Casimir tensor.
-/

noncomputable section

open TensorProduct Module LieModule
open LieAlgebra.IsKilling

namespace LieAlgebra.BelavinDrinfeld

/-- The classification by Belavin and Drinfeld of constant r-matrices with symmetric part the
Casimir tensor.

Route: a tensor `r` becomes the operator `f : x ↦ B r' x • r''`, and the solutions become the
operators satisfying the Cayley equations (`isClassicalYangBaxter_and_iff`); `B` is a multiple of
the Killing form (`IsSimple.exists_eq_mul_killingForm`). The generalised eigenspaces of such an `f`
give a pair of opposite Borel subalgebras whose nilradicals it keeps (`IsCayley.exists_frame`) and
whose intersection is a Cartan subalgebra (`OppositePair.isCartanSubalgebra`). The conjugacy of
Cartan subalgebras (`exists_lieEquiv_map_cartan_eq`) and the reflections
(`IsKilling.exists_lieEquiv_reflection`) bring the pair to the given Cartan subalgebra and base
(`IsCayley.exists_isStandard`). The isomorphism theorem for the subalgebras of a triple is
`BelavinDrinfeldTriple.exists_isTransport`; it gives the adapted root vectors
(`BelavinDrinfeldTriple.IsTransport.exists_isNormalisedRootVectors`).

Departures: the published proof takes the Cayley transform of `f` as an isomorphism between
quotients of two subalgebras, which are parabolic by a criterion for orthogonals, and the triple is
nilpotent because an automorphism of a semisimple Lie algebra has a fixed vector. Neither is used:
the triple is read off the pairs `(f y, f y - y)` on root vectors
(`IsStandard.exists_isTripleOperator`), it is nilpotent because `f` is unipotent on the positive
part (`IsUnipotentOn.exists_root`), and the converse is checked on the same pairs
(`IsTripleOperator.isCayley`). -/
theorem constant_classification_proved {g : Type*} [LieRing g] [LieAlgebra ℂ g]
    [FiniteDimensional ℂ g] [IsSimple ℂ g] (B : LinearMap.BilinForm ℂ g) (hB : B.Nondegenerate)
    (hB_symm : B.IsSymm) (hB_inv : B.lieInvariant g) (H : LieSubalgebra ℂ g)
    [H.IsCartanSubalgebra] (b : (IsKilling.rootSystem H).Base) :
    (∀ e : Dual ℂ H → g, IsNormalisedRootVectors B H e →
      open Classical in
      casimirTensor B =
        TensorProduct.map (H.incl : H →ₗ[ℂ] g) (H.incl : H →ₗ[ℂ] g) (cartanCasimir B H) +
          ∑ β : H.root, if b.IsPos β then
            e ((IsKilling.rootSystem H).root β) ⊗ₜ[ℂ] e (-(IsKilling.rootSystem H).root β) +
              e (-(IsKilling.rootSystem H).root β) ⊗ₜ[ℂ] e ((IsKilling.rootSystem H).root β)
            else 0) ∧
    (∀ T : BelavinDrinfeldTriple (H.dualForm B) (simpleRoot b), ∃ e, IsAdapted b T e) ∧
    (∀ (T : BelavinDrinfeldTriple (H.dualForm B) (simpleRoot b)) (e : Dual ℂ H → g)
        (r₀ : H ⊗[ℂ] H), IsAdapted b T e → IsCompatibleCartanPart T r₀ →
      IsClassicalYangBaxter ℂ (constantRMatrix b T e r₀) ∧
        constantRMatrix b T e r₀ + TensorProduct.comm ℂ g g (constantRMatrix b T e r₀) =
          casimirTensor B) ∧
    ∀ r : g ⊗[ℂ] g, IsClassicalYangBaxter ℂ r →
      r + TensorProduct.comm ℂ g g r = casimirTensor B →
      ∃ (φ : g ≃ₗ⁅ℂ⁆ g) (T : BelavinDrinfeldTriple (H.dualForm B) (simpleRoot b))
        (e : Dual ℂ H → g) (r₀ : H ⊗[ℂ] H), IsAdapted b T e ∧ IsCompatibleCartanPart T r₀ ∧
          TensorProduct.map (φ : g →ₗ[ℂ] g) (φ : g →ₗ[ℂ] g) r = constantRMatrix b T e r₀ := by
  obtain ⟨c, hc, hBκ⟩ := IsSimple.exists_eq_mul_killingForm hB hB_inv
  have hbij : Function.Bijective B := (B.toDual hB).bijective
  have hiso : ∀ T : BelavinDrinfeldTriple (H.dualForm B) (simpleRoot b), T.IsIsometric :=
    fun T i j ↦ by
      have := T.form_map i j
      rw [dualForm_eq_mul hc hBκ, dualForm_eq_mul hc hBκ] at this
      exact mul_left_cancel₀ (inv_ne_zero hc) this
  refine ⟨fun e he ↦ casimirTensor_eq_rootVectors b hc hBκ he, fun T ↦ ?_,
    fun T e r₀ he hr₀ ↦ ?_, fun r hr hsym ↦ ?_⟩
  · choose x hx hx0 using fun i : T.source ↦ i.1.1.1.exists_ne_zero
    choose x' hx' hx'0 using fun i : T.source ↦ (T.map i).1.1.1.exists_ne_zero
    obtain ⟨θ, hθ, -⟩ :=
      BelavinDrinfeldTriple.exists_isTransport (hiso T) x x' hx hx0 hx' hx'0
    obtain ⟨e, he, hadapt⟩ := hθ.exists_isNormalisedRootVectors hc hBκ
    exact ⟨e, he, θ, hadapt⟩
  · obtain ⟨hn, θ, hadapt⟩ := he
    have hθ := isTransport_of_adapted (hiso T) hc hBκ hn hadapt
    have hF := isTripleOperator_constantRMatrix hc hBκ hn hθ hr₀
    have hsum := constantRMatrix_add_comm (T := T) hc hBκ hn hr₀.1
    have hform := (LinearMap.BilinForm.add_comm_eq_casimirTensor_iff hbij hB_symm _).mp hsum
    have hf := hF.isCayley hθ hn.mem_and_ne_zero hadapt fun x y ↦ by
      refine mul_left_cancel₀ hc ?_
      rw [mul_add, ← hBκ, ← hBκ, ← hBκ, hform]
    refine (isClassicalYangBaxter_and_iff hB hB_symm hB_inv _).mpr
      ⟨hf.lie_map, fun x y ↦ ?_⟩
    simp only [hBκ, ← mul_add, hf.form_map]
  · have hfB := (isClassicalYangBaxter_and_iff hB hB_symm hB_inv r).mp ⟨hr, hsym⟩
    have hf : IsCayley (killingForm ℂ g) (B.tensorOperator r) := ⟨hfB.lie_map, fun x y ↦ by
      refine mul_left_cancel₀ hc ?_
      rw [mul_add, ← hBκ, ← hBκ, ← hBκ, hfB.form_map]⟩
    obtain ⟨φ, hstd⟩ := hf.exists_isStandard b
    have hfφ := hf.conj φ
    have hmap := tensorOperator_map (B := B) φ
      (fun x y ↦ by rw [hBκ, hBκ, killingForm_of_equiv_apply]) r
    rw [← hmap] at hstd hfφ
    obtain ⟨T, θ, e, hθ, he, hadapt, hF⟩ :=
      hstd.exists_isTripleOperator hfφ (dualForm_eq_mul hc hBκ) hc hBκ
    set r' := TensorProduct.map (φ : g →ₗ[ℂ] g) (φ : g →ₗ[ℂ] g) r
    set B₀ := B.compl₁₂ (H.incl : H →ₗ[ℂ] g) (H.incl : H →ₗ[ℂ] g) with hB₀
    have hb₀ : Function.Bijective B₀ := bijective_restrict hc hBκ
    obtain ⟨r₀, hr₀⟩ := (LinearMap.BilinForm.tensorOperator_bijective hb₀).2
      ((B.tensorOperator r').restrict hstd.map_cartan)
    have hcoe : ∀ x : H,
        (LinearMap.BilinForm.tensorOperator B₀ r₀ x : g) = B.tensorOperator r' x := fun x ↦ by
      rw [hr₀]; rfl
    have hs₀ : LinearMap.BilinForm.IsSymm B₀ := ⟨fun x y ↦ hB_symm.eq _ _⟩
    have hsum : r₀ + TensorProduct.comm ℂ H H r₀ = cartanCasimir B H := by
      refine (LinearMap.BilinForm.add_comm_eq_casimirTensor_iff hb₀ hs₀ r₀).mpr fun x y ↦ ?_
      change B (LinearMap.BilinForm.tensorOperator B₀ r₀ x : g) y +
        B (x : g) (LinearMap.BilinForm.tensorOperator B₀ r₀ y : g) = B (x : g) y
      rw [hcoe, hcoe, hBκ, hBκ, hBκ, ← mul_add, hfφ.form_map]
    have hcompat : IsCompatibleCartanPart T r₀ := by
      refine ⟨hsum, fun γ ↦ (restrict_tensorOperator_pair_iff hc hBκ hsum _ _).mp ?_⟩
      obtain ⟨y, hy, hy'⟩ := hF.pair_cartan γ
      refine Subtype.ext ((hcoe _).trans ?_)
      rw [← hy]
      congr 1
      push_cast
      rw [← hy, ← hy']
      abel
    refine ⟨φ, T, e, r₀, ⟨he, θ, hadapt⟩, hcompat,
      (LinearMap.BilinForm.tensorOperator_bijective hbij).1 ?_⟩
    refine IsTripleOperator.eq_of_eq_on_cartan hθ he.mem_and_ne_zero hF
      (isTripleOperator_constantRMatrix hc hBκ he hθ hcompat) fun x hx ↦ ?_
    exact ((tensorOperator_constantRMatrix_cartan hBκ he hθ ⟨x, hx⟩).trans (hcoe ⟨x, hx⟩)).symm

end LieAlgebra.BelavinDrinfeld
