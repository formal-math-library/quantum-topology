/-
Stable spaces of equations of a closed subgroup of `GL_n`.
-/
import Canon.Lemmas.AffineGroup.Cohomological.Localization
import Canon.Lemmas.AffineGroup.Cohomological.Translation

/-!
# Stable spaces of equations

The substitution `x ↦ x c` makes the polynomials in matrix entries a comodule.  The equations of
the group cut out by a matrix of coefficients `c` are spanned, as an ideal, by a
finite-dimensional stable space; a basis of it has a matrix of coefficients of its own.

## Main results

* `AffineGroup.polyComodule`: the comodule of polynomials.
* `AffineGroup.exists_stable_equations`: the stable space of equations.
-/

noncomputable section

open TensorProduct Coalgebra MvPolynomial

namespace AffineGroup

variable {d : ℕ} {k : Type*} [Field k] {H : Type*} [CommRing H] [HopfAlgebra k H]
  {c : Fin d → Fin d → H} (hc : FDComod.IsComatrix (k := k) c)

/-- The substitution `x ↦ x c` is a coaction on polynomials. -/
def polyComodule : RightComodule k H (MvPolynomial (Fin d × Fin d) k) :=
  RightComodule.ofAlgHom (polyCoact k c)
    (by
      have : (Algebra.TensorProduct.assoc k k k (MvPolynomial (Fin d × Fin d) k) H H).toAlgHom.comp
          ((Algebra.TensorProduct.map (polyCoact k c) (AlgHom.id k H)).comp (polyCoact k c)) =
          (Algebra.TensorProduct.map (AlgHom.id k _) (Bialgebra.comulAlgHom k H)).comp
            (polyCoact k c) := by
        refine MvPolynomial.algHom_ext fun p ↦ ?_
        simp only [AlgHom.comp_apply, polyCoact, aeval_X, map_sum, Algebra.TensorProduct.map_tmul,
          AlgHom.id_apply, TensorProduct.sum_tmul, AlgEquiv.coe_toAlgHom,
          Algebra.TensorProduct.assoc_tmul, Bialgebra.comulAlgHom_apply, hc.1,
          TensorProduct.tmul_sum]
        exact Finset.sum_comm
      exact congrArg AlgHom.toLinearMap this)
    (by
      have : (Algebra.TensorProduct.rid k k (MvPolynomial (Fin d × Fin d) k)).toAlgHom.comp
          ((Algebra.TensorProduct.map (AlgHom.id k _) (Bialgebra.counitAlgHom k H)).comp
            (polyCoact k c)) = AlgHom.id k _ := by
        refine MvPolynomial.algHom_ext fun p ↦ ?_
        simp [polyCoact, hc.2]
      exact congrArg AlgHom.toLinearMap this)

include hc in
/-- A finitely generated ideal of equations is spanned by a basis of a stable space of
equations. -/
theorem exists_stable_equations :
    ∃ (m : ℕ) (b : Fin m → MvPolynomial (Fin d × Fin d) k) (γ : Fin m → Fin m → H),
      LinearIndependent k b ∧ FDComod.IsComatrix (k := k) γ ∧
      (∀ j, polyCoact k c (b j) = ∑ i, b i ⊗ₜ[k] γ i j) ∧
      Ideal.span (Set.range b) = RingHom.ker (aeval fun p : Fin d × Fin d ↦ c p.1 p.2) := by
  classical
  set ev := aeval (R := k) fun p : Fin d × Fin d ↦ c p.1 p.2
  set P := polyComodule hc
  have hK : P.IsStable ((RingHom.ker ev).restrictScalars k) := by
    intro a ha
    have hex := rTensor_exact H (LinearMap.exact_subtype_ker_map ev.toLinearMap)
    have hsurj : ev.toLinearMap.rTensor H (P.coact a) = 0 := by
      have h : (Algebra.TensorProduct.map ev (AlgHom.id k H)).comp (polyCoact k c) =
          (Bialgebra.comulAlgHom k H).comp ev :=
        MvPolynomial.algHom_ext fun p ↦ by simp [ev, polyCoact, hc.1]
      exact (AlgHom.congr_fun h a).trans (by
        rw [AlgHom.comp_apply, show ev a = 0 from ha, map_zero])
    refine (RightComodule.mem_range_rTensor_iff_contract _ _).mpr fun φ ↦ ?_
    change ev (TensorProduct.rid k _ (φ.lTensor _ (P.coact a))) = 0
    rw [← AlgHom.toLinearMap_apply, ← RightComodule.rid_lTensor_rTensor, hsurj, map_zero,
      map_zero]
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian (RingHom.ker ev)
  obtain ⟨V, hsV, hfin, hst⟩ : ∃ V : Submodule k (MvPolynomial (Fin d × Fin d) k),
      (↑s : Set (MvPolynomial (Fin d × Fin d) k)) ⊆ ↑V ∧ Module.Finite k V ∧ P.IsStable V := by
    clear hs
    induction s using Finset.induction with
    | empty => exact ⟨⊥, by simp, inferInstance, fun x hx ↦ by simp [(Submodule.mem_bot k).mp hx]⟩
    | insert a s _ ih =>
      obtain ⟨V, hV, hVf, hVs⟩ := ih
      obtain ⟨W, haW, hWf, hWs⟩ := P.exists_finite_stable a
      refine ⟨W ⊔ V, ?_, inferInstance, hWs.sup hVs⟩
      rw [Finset.coe_insert, Set.insert_subset_iff]
      exact ⟨Submodule.mem_sup_left haW, fun x hx ↦ Submodule.mem_sup_right (hV hx)⟩
  set W := V ⊓ (RingHom.ker ev).restrictScalars k
  have hWst : P.IsStable W := hst.inf hK
  have : Module.Finite k W := Submodule.finiteDimensional_of_le inf_le_left
  let β := Module.finBasis k W
  have hli : LinearIndependent k (fun j ↦ (β j : MvPolynomial (Fin d × Fin d) k)) :=
    β.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  have hW : ∀ w : W, (w : MvPolynomial (Fin d × Fin d) k) = ∑ i, β.repr w i • (β i : MvPolynomial (Fin d × Fin d) k) := by
    intro w
    conv_lhs => rw [← β.sum_repr w]
    rw [Submodule.coe_sum]
    rfl
  choose L hL using fun i ↦ LinearMap.exists_extend (p := W) (β.coord i)
  let γ : Fin (Module.finrank k W) → Fin (Module.finrank k W) → H := fun i j ↦
    TensorProduct.lid k H ((L i).rTensor H (polyCoact k c (β j)))
  have hγ : ∀ j, polyCoact k c (β j) = ∑ i, (β i : MvPolynomial (Fin d × Fin d) k) ⊗ₜ[k] γ i j := by
    intro j
    obtain ⟨y, hy⟩ := hWst _ (β j).2
    have key : ∀ y : W ⊗[k] H, W.subtype.rTensor H y =
        ∑ i, (β i : MvPolynomial (Fin d × Fin d) k) ⊗ₜ[k]
          TensorProduct.lid k H ((L i).rTensor H (W.subtype.rTensor H y)) := fun y ↦ by
      induction y using TensorProduct.induction_on with
      | zero => simp
      | tmul w h =>
        have hLw : ∀ i, L i w = β.repr w i := fun i ↦ LinearMap.congr_fun (hL i) w
        simp only [LinearMap.rTensor_tmul, Submodule.subtype_apply, TensorProduct.lid_tmul, hLw,
          TensorProduct.tmul_smul, TensorProduct.smul_tmul']
        rw [← TensorProduct.sum_tmul, ← hW w]
      | add a a' ha ha' =>
        conv_lhs => rw [map_add, ha, ha']
        simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib]
    have hy' : W.subtype.rTensor H y = polyCoact k c (β j) := hy
    simp only [γ, ← hy']
    exact key y
  have hLb : ∀ i j, L i (β j) = if j = i then 1 else 0 := fun i j ↦ by
    rw [← Submodule.subtype_apply, ← LinearMap.comp_apply, hL i, Module.Basis.coord_apply,
      β.repr_self, Finsupp.single_apply]
  have hγc : FDComod.IsComatrix (k := k) γ := by
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
    · let Lr : MvPolynomial (Fin d × Fin d) k ⊗[k] (H ⊗[k] H) →ₗ[k] H ⊗[k] H :=
        (TensorProduct.lid k (H ⊗[k] H)).toLinearMap ∘ₗ (L i).rTensor (H ⊗[k] H)
      have h := congrArg Lr (P.assoc_rTensor_coact (β j))
      rw [show P.coact (β j : MvPolynomial (Fin d × Fin d) k) = _ from hγ j] at h
      simp only [map_sum, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul] at h
      simp only [show ∀ l, P.coact (β l : MvPolynomial (Fin d × Fin d) k) = _ from hγ,
        TensorProduct.sum_tmul, map_sum, TensorProduct.assoc_tmul, Lr, LinearMap.comp_apply,
        LinearMap.rTensor_tmul, LinearEquiv.coe_coe, TensorProduct.lid_tmul, hLb, ite_smul,
        one_smul, zero_smul] at h
      simpa using h.symm
    · have h := congrArg (L i) (P.rid_lTensor_counit_coact (β j))
      rw [show P.coact (β j : MvPolynomial (Fin d × Fin d) k) = _ from hγ j] at h
      simp only [map_sum, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_smul, hLb] at h
      simpa [eq_comm] using h
  refine ⟨_, fun j ↦ (β j : MvPolynomial (Fin d × Fin d) k), γ, hli, hγc, hγ, le_antisymm ?_ ?_⟩
  · exact Ideal.span_le.mpr fun _ ⟨j, hj⟩ ↦ hj ▸ (β j).2.2
  · rw [← hs, Ideal.span_le]
    intro x hx
    have hxW : x ∈ W := ⟨hsV hx, by rw [← hs]; exact Ideal.subset_span hx⟩
    rw [SetLike.mem_coe, show x = ((⟨x, hxW⟩ : W) : MvPolynomial (Fin d × Fin d) k) from rfl, hW]
    exact sum_mem fun i _ ↦ Submodule.smul_of_tower_mem _ _
      (Ideal.subset_span ⟨i, rfl⟩)

end AffineGroup
