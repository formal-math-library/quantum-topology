import Canon.Braid.Stabilisation
import Canon.Lemmas.YangBaxter.Stabilisation
import Mathlib.LinearAlgebra.PiTensorProduct.Finite
import Mathlib.LinearAlgebra.PiTensorProduct.Basis

/-!
# Braid actions by one crossing and the trace of a stabilised braid

Over a commutative ring `k`, an invertible solution `c` of the braid relation on a finite free
module `V` gives an action of each braid group on the tensor powers of `V`. If the partial trace of
`T`, twisted by the map on the last place, is `θ` on the map of the place before it, then a trace
against maps on the places is multiplied by `θ` when `T` is inserted on a new last place.

## Main results

* `Export.exists_braidHom_adjacentSite`: the action of the braid group.
* `Export.braidHom_inclSucc`: actions by one crossing agree with the inclusion of a last strand.
* `Export.trace_mul_twoSite_last_mul_map`: the trace of a stabilisation.
-/

noncomputable section

open TensorProduct YangBaxter

namespace Export

variable {k : Type*} [CommRing k] {V : Type*} [AddCommGroup V] [Module k V] [Module.Free k V]
  [Module.Finite k V]

omit [Module.Finite k V] in
/-- The tensor powers of a finite free module are free. -/
theorem free_tensorPower (n : ℕ) : Module.Free k (⨂[k]^n V) :=
  Module.Free.of_basis (Basis.piTensorProduct fun _ => Module.Free.chooseBasis k V)

/-- An invertible operator on `V ⊗ V` with the braid relation acts on every tensor power. -/
theorem exists_braidHom_adjacentSite (c : (Module.End k (V ⊗[k] V))ˣ)
    (hc : LinearMap.rTensor V c.val ∘ₗ lTensorAssoc k V c.val ∘ₗ LinearMap.rTensor V c.val =
      lTensorAssoc k V c.val ∘ₗ LinearMap.rTensor V c.val ∘ₗ lTensorAssoc k V c.val) (n : ℕ) :
    ∃ ρ : Braid.BraidGroup n →* (Module.End k (⨂[k]^n V))ˣ,
      ∀ i, (ρ (Braid.BraidGroup.σ i) : Module.End k (⨂[k]^n V)) = adjacentSite k V n i c.val :=
  ⟨Braid.BraidGroup.lift (fun i => Units.map (adjacentSite k V n i).toMonoidHom c)
    (fun _ _ h => Units.ext (adjacentSite_commute h _ _).eq)
    (fun _ _ h => Units.ext (adjacentSite_braid h.symm _ hc)),
    fun i => by rw [Braid.BraidGroup.lift_σ]; rfl⟩

/-- Actions by one crossing on `n` and on `n + 1` places agree with the inclusion of a last
strand. -/
theorem braidHom_inclSucc {n : ℕ} {c : Module.End k (V ⊗[k] V)}
    {ρ : Braid.BraidGroup n →* (Module.End k (⨂[k]^n V))ˣ}
    {ρ' : Braid.BraidGroup (n + 1) →* (Module.End k (⨂[k]^(n + 1) V))ˣ}
    (hρ : ∀ i, (ρ (Braid.BraidGroup.σ i) : Module.End k (⨂[k]^n V)) = adjacentSite k V n i c)
    (hρ' : ∀ i, (ρ' (Braid.BraidGroup.σ i) : Module.End k (⨂[k]^(n + 1) V)) =
      adjacentSite k V (n + 1) i c) (β : Braid.BraidGroup n) :
    (ρ' (Braid.BraidGroup.inclSucc n β) : Module.End k (⨂[k]^(n + 1) V)) =
      (joinLast k V n).conj (LinearMap.rTensor V (ρ β).val) := by
  let j : Module.End k (⨂[k]^n V) →* Module.End k (⨂[k]^(n + 1) V) :=
    (((joinLast k V n).conjAlgEquiv k).toAlgHom.comp
      (Module.End.rTensorAlgHom k (⨂[k]^n V) V)).toMonoidHom
  have h : ρ'.comp (Braid.BraidGroup.inclSucc n) = (Units.map j).comp ρ := by
    refine Braid.BraidGroup.hom_ext fun i => Units.ext ?_
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, Units.coe_map,
      Braid.BraidGroup.inclSucc, Braid.BraidGroup.lift_σ, hρ']
    show _ = (joinLast k V n).conj (LinearMap.rTensor V (ρ (Braid.BraidGroup.σ i)).val)
    rw [hρ]
    unfold adjacentSite
    rw [joinLast_conj_rTensor_twoSite]
  exact congrArg Units.val (DFunLike.congr_fun h β)

omit [Module.Free k V] [Module.Finite k V] in
/-- The tensor product of maps on `n + 1` places is the map of the last place after the product
of the others. -/
theorem map_eq_oneSite_last_mul (n : ℕ) (f : Fin (n + 1) → Module.End k V) :
    PiTensorProduct.map f = oneSite k V (Fin.last n) (f (Fin.last n)) *
      (joinLast k V n).conj
        (LinearMap.rTensor V (PiTensorProduct.map fun i : Fin n => f i.castSucc)) := by
  rw [← joinLast_conj_lTensor, Module.End.mul_eq_comp, ← LinearEquiv.conj_comp,
    LinearMap.lTensor_comp_rTensor]
  symm
  apply conj_eq_of_comp_eq
  apply hom_ext_tprod_tmul
  intro a x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_tmul,
    PiTensorProduct.map_tprod, joinLast_tprod_tmul]
  congr 1
  funext j
  cases j using Fin.lastCases with
  | last => simp
  | cast j => simp

omit [Module.Free k V] [Module.Finite k V] in
/-- A map on one place after a tensor product of maps. -/
theorem oneSite_mul_tensorMap {n : ℕ} (p : Fin n) (P : Module.End k V)
    (g : Fin n → Module.End k V) :
    oneSite k V p P * PiTensorProduct.map g =
      PiTensorProduct.map (Function.update g p (P ∘ₗ g p)) := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)
  simp only [LinearMap.compMultilinearMap_apply, Module.End.mul_apply, oneSite_tprod,
    PiTensorProduct.map_tprod]
  congr 1
  funext j
  by_cases hj : j = p
  · subst hj; simp
  · simp [hj]

/-- The partial trace of an operator on the place `p` and the last place, read on the first `n`
places. -/
theorem partialTraceRight_twoSite_last (n : ℕ) (p : Fin n) (X : Module.End k (V ⊗[k] V)) :
    haveI := free_tensorPower (k := k) (V := V) n
    partialTraceRight k (⨂[k]^n V) V
        ((joinLast k V n).symm.conj
          (twoSite k V (i := p.castSucc) (j := Fin.last n) (Fin.castSucc_lt_last p).ne X)) =
      oneSite k V p (partialTraceRight k V V X) := by
  induction X using end_tensor_induction with
  | hmap A B =>
    have := free_tensorPower (k := k) (V := V) n
    rw [twoSite_map, ← joinLast_conj_rTensor_oneSite, ← joinLast_conj_lTensor,
      Module.End.mul_eq_comp, ← LinearEquiv.conj_comp, LinearEquiv.conj_symm_conj,
      LinearMap.rTensor_comp_lTensor, partialTraceRight_map, partialTraceRight_map, map_smul]
  | hadd X Y hX hY =>
    have := free_tensorPower (k := k) (V := V) n
    rw [map_add, map_add, map_add, hX, hY, map_add, map_add]

/-- Inserting `T` on the new last place multiplies the trace by `θ`, when the partial trace of
`T` against the map of that place is `θ` on the map of the place `p`. -/
theorem trace_mul_twoSite_last_mul_map (n : ℕ) (p : Fin n) (F : Module.End k (⨂[k]^n V))
    (T : Module.End k (V ⊗[k] V)) (f : Fin (n + 1) → Module.End k V) (θ : k)
    (hT : partialTraceRight k V V (T ∘ₗ LinearMap.lTensor V (f (Fin.last n))) * f p.castSucc =
      θ • f p.castSucc) :
    LinearMap.trace k (⨂[k]^(n + 1) V)
        ((joinLast k V n).conj (LinearMap.rTensor V F) *
          twoSite k V (i := p.castSucc) (j := Fin.last n) (Fin.castSucc_lt_last p).ne T *
          PiTensorProduct.map f) =
      θ * LinearMap.trace k (⨂[k]^n V) (F * PiTensorProduct.map fun i => f i.castSucc) := by
  have := free_tensorPower (k := k) (V := V) n
  have hlast : oneSite k V (Fin.last n) (f (Fin.last n)) =
      twoSite k V (i := p.castSucc) (j := Fin.last n) (Fin.castSucc_lt_last p).ne
        (LinearMap.lTensor V (f (Fin.last n))) := by
    rw [LinearMap.lTensor, twoSite_map, ← Module.End.one_eq_id, map_one, one_mul]
  rw [map_eq_oneSite_last_mul, hlast, ← mul_assoc, mul_assoc _ (twoSite k V _ T), ← map_mul,
    Module.End.mul_eq_comp T]
  generalize hX : T ∘ₗ LinearMap.lTensor V (f (Fin.last n)) = X at hT ⊢
  set G := PiTensorProduct.map fun i : Fin n => f i.castSucc with hG
  rw [← LinearEquiv.conj_conj_symm (joinLast k V n)
      (twoSite k V (i := p.castSucc) (j := Fin.last n) (Fin.castSucc_lt_last p).ne X),
    Module.End.mul_eq_comp, Module.End.mul_eq_comp, ← LinearEquiv.conj_comp,
    ← LinearEquiv.conj_comp, LinearMap.trace_conj', ← trace_partialTraceRight,
    ← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp, partialTraceRight_mul_rTensor,
    partialTraceRight_rTensor_mul, partialTraceRight_twoSite_last, mul_assoc, hG,
    oneSite_mul_tensorMap, ← Module.End.mul_eq_comp, hT, PiTensorProduct.map_update_smul,
    Function.update_eq_self, mul_smul_comm, map_smul, smul_eq_mul]

end Export
