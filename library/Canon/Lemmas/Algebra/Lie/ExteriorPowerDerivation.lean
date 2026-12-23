import Mathlib.Algebra.Lie.Classical
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The derivation of an exterior power induced by an endomorphism

For an endomorphism `f` of a module `M`, `exteriorPower.derivation k i f` is the endomorphism of
`⋀[k]^i M` with `v₁ ∧ … ∧ vᵢ ↦ Σⱼ v₁ ∧ … ∧ f vⱼ ∧ … ∧ vᵢ`. It is additive and homogeneous in
`f` and sends commutators to commutators, so a Lie algebra acting on `M` acts on `⋀[k]^i M`.
For the Lie algebra `sl_n` of traceless matrices acting on column vectors this gives
`LieAlgebra.SpecialLinear.existsUnique_lieHom_forall_apply_ιMulti`: exactly one Lie algebra
homomorphism into the endomorphisms of `⋀[k]^i kⁿ` has the derivation formula on pure wedges.
The same holds for the contragredient action `X ↦ -Xᵀ`
(`LieAlgebra.SpecialLinear.existsUnique_lieHom_forall_apply_ιMulti_neg_transpose`). The wedges of
distinct standard basis vectors of `kⁿ` are not zero (`exteriorPower.ιMulti_single_ne_zero`).
-/

universe u

open exteriorPower

namespace exteriorPower

variable (k : Type u) [CommRing k] (i : ℕ) {M : Type u} [AddCommGroup M] [Module k M]

noncomputable def derivationAlt (f : M →ₗ[k] M) : M [⋀^Fin i]→ₗ[k] ⋀[k]^i M :=
  { (∑ j : Fin i, (ιMulti k i).toMultilinearMap.compLinearMap
      (Function.update (fun _ => LinearMap.id) j f) :
      MultilinearMap k (fun _ : Fin i => M) (⋀[k]^i M)) with
    map_eq_zero_of_eq' := fun v a b hv hab => by
      have happ : ∀ j : Fin i, (fun l => Function.update (fun _ => LinearMap.id) j f l (v l)) =
          Function.update v j (f (v j)) := fun j => funext fun l => by
        by_cases h : l = j
        · subst h; simp only [Function.update_self]
        · simp only [Function.update_of_ne h, LinearMap.id_coe, id_eq]
      change (∑ j : Fin i, (ιMulti k i).toMultilinearMap.compLinearMap
          (Function.update (fun _ => LinearMap.id) j f) :
          MultilinearMap k (fun _ : Fin i => M) (⋀[k]^i M)) v = 0
      simp only [_root_.sum_apply, MultilinearMap.compLinearMap_apply, happ,
        AlternatingMap.coe_multilinearMap]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨Ne.symm hab, Finset.mem_univ b⟩)]
      have hba : Function.update v b (f (v b)) =
          Function.update v a (f (v a)) ∘ Equiv.swap a b := by
        funext l
        by_cases hla : l = a
        · subst hla
          simp only [Function.update_of_ne hab, hv, Function.comp_apply, Equiv.swap_apply_left,
            Function.update_of_ne (Ne.symm hab)]
        · by_cases hlb : l = b
          · subst hlb
            simp only [Function.update_self, hv, Function.comp_apply, Equiv.swap_apply_right]
          · simp only [Function.update_of_ne hlb, Function.comp_apply,
              Equiv.swap_apply_of_ne_of_ne hla hlb, Function.update_of_ne hla]
      rw [hba, AlternatingMap.map_swap _ _ hab, Finset.sum_eq_zero]
      · rw [add_zero, add_neg_cancel]
      intro j hj
      have hja : j ≠ a := (Finset.mem_erase.1 (Finset.mem_erase.1 hj).2).1
      have hjb : j ≠ b := (Finset.mem_erase.1 hj).1
      exact (ιMulti k i).map_eq_zero_of_eq _ (i := a) (j := b)
        (by simp only [Function.update_of_ne hja.symm, hv, Function.update_of_ne hjb.symm]) hab }

theorem derivationAlt_apply (f : M →ₗ[k] M) (v : Fin i → M) :
    derivationAlt k i f v = ∑ j, ιMulti k i (Function.update v j (f (v j))) := by
  change (∑ j : Fin i, (ιMulti k i).toMultilinearMap.compLinearMap
      (Function.update (fun _ => LinearMap.id) j f) :
      MultilinearMap k (fun _ : Fin i => M) (⋀[k]^i M)) v = _
  simp only [_root_.sum_apply, MultilinearMap.compLinearMap_apply,
    AlternatingMap.coe_multilinearMap]
  refine Finset.sum_congr rfl fun j _ => congrArg (ιMulti k i) (funext fun l => ?_)
  by_cases h : l = j
  · subst h; simp only [Function.update_self]
  · simp only [Function.update_of_ne h, LinearMap.id_coe, id_eq]

noncomputable def derivation (f : M →ₗ[k] M) : Module.End k (⋀[k]^i M) :=
  alternatingMapLinearEquiv (derivationAlt k i f)

theorem derivation_ιMulti (f : M →ₗ[k] M) (v : Fin i → M) :
    derivation k i f (ιMulti k i v) = ∑ j, ιMulti k i (Function.update v j (f (v j))) := by
  rw [derivation, alternatingMapLinearEquiv_apply_ιMulti, derivationAlt_apply]

theorem derivation_add (f g : M →ₗ[k] M) :
    derivation k i (f + g) = derivation k i f + derivation k i g := by
  ext v
  simp only [LinearMap.compAlternatingMap_apply, LinearMap.add_apply, derivation_ιMulti,
    AlternatingMap.map_update_add, Finset.sum_add_distrib]

theorem derivation_smul (c : k) (f : M →ₗ[k] M) :
    derivation k i (c • f) = c • derivation k i f := by
  ext v
  simp only [LinearMap.compAlternatingMap_apply, LinearMap.smul_apply, derivation_ιMulti,
    AlternatingMap.map_update_smul, Finset.smul_sum]

theorem derivation_lie (f g : M →ₗ[k] M) :
    derivation k i (f * g - g * f) = derivation k i f * derivation k i g -
      derivation k i g * derivation k i f := by
  classical
  ext v
  simp only [LinearMap.compAlternatingMap_apply, LinearMap.sub_apply, Module.End.mul_apply,
    derivation_ιMulti, map_sum]
  have key : ∀ (p q : M →ₗ[k] M) (j l : Fin i),
      ιMulti k i (Function.update (Function.update v j (q (v j))) l
        (p (Function.update v j (q (v j)) l))) =
      (if j = l then ιMulti k i (Function.update v j (p (q (v j)))) else 0) +
      (if j = l then 0 else
        ιMulti k i (Function.update (Function.update v j (q (v j))) l (p (v l)))) := by
    intro p q j l
    by_cases h : j = l
    · subst h
      simp only [Function.update_self, Function.update_idem, ↓reduceIte, add_zero]
    · simp only [Function.update_of_ne (Ne.symm h), h, ↓reduceIte, zero_add]
  simp only [key, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have swap : ∑ j : Fin i, ∑ l : Fin i, (if j = l then (0 : ⋀[k]^i M) else
      ιMulti k i (Function.update (Function.update v j (f (v j))) l (g (v l)))) =
      ∑ j : Fin i, ∑ l : Fin i, (if j = l then (0 : ⋀[k]^i M) else
      ιMulti k i (Function.update (Function.update v j (g (v j))) l (f (v l)))) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    by_cases h : l = j
    · simp only [h, ↓reduceIte]
    · simp only [h, ↓reduceIte, Function.update_comm h, Ne.symm h]
  rw [swap, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [AlternatingMap.map_update_sub]

/-- The wedge of distinct standard basis vectors of `kⁿ` is not zero: the minor of the
coordinates with the same indices takes the value `1` on it. -/
theorem ιMulti_single_ne_zero (k : Type u) [CommRing k] [Nontrivial k] {n i : ℕ}
    (σ : Fin i → Fin n) (hσ : Function.Injective σ) :
    ιMulti k i (fun j => (Pi.single (σ j) 1 : Fin n → k)) ≠ 0 := by
  classical
  intro h
  have key := congrArg (alternatingMapLinearEquiv
    ((Matrix.detRowAlternating (R := k) (n := Fin i)).compLinearMap (LinearMap.funLeft k k σ))) h
  rw [alternatingMapLinearEquiv_apply_ιMulti, map_zero, AlternatingMap.compLinearMap_apply] at key
  have h1 : (fun j : Fin i => LinearMap.funLeft k k σ (Pi.single (σ j) 1 : Fin n → k)) =
      (1 : Matrix (Fin i) (Fin i) k) := by
    funext a b
    simp only [LinearMap.funLeft_apply, Pi.single_apply, Matrix.one_apply, hσ.eq_iff]
    exact if_congr eq_comm rfl rfl
  have h2 : Matrix.detRowAlternating (1 : Matrix (Fin i) (Fin i) k) = 1 := Matrix.det_one
  rw [h1, h2] at key
  exact one_ne_zero key

end exteriorPower

namespace LieAlgebra.SpecialLinear

attribute [local instance 100] LieRing.ofAssociativeRing

/-- There is a Lie algebra homomorphism from `sl_n` to the endomorphisms of `⋀[k]^i kⁿ` with
`X · (v₁ ∧ … ∧ vᵢ) = Σⱼ v₁ ∧ … ∧ X vⱼ ∧ … ∧ vᵢ`. -/
theorem exists_lieHom_forall_apply_ιMulti (k : Type u) [CommRing k] (n i : ℕ) :
    ∃ ρ : sl (Fin n) k →ₗ⁅k⁆ Module.End k (⋀[k]^i (Fin n → k)),
      ∀ (X : sl (Fin n) k) (v : Fin i → Fin n → k), ρ X (ιMulti k i v) =
        ∑ j, ιMulti k i (Function.update v j ((X : Matrix (Fin n) (Fin n) k).mulVec (v j))) := by
  refine ⟨{ toFun := fun X => derivation k i (Matrix.toLin' (X : Matrix (Fin n) (Fin n) k))
            map_add' := fun X Y => ?_
            map_smul' := fun c X => ?_
            map_lie' := fun {X Y} => ?_ }, fun X v => ?_⟩
  · simp only [AddMemClass.coe_add, map_add, derivation_add]
  · simp only [SetLike.val_smul, map_smul, derivation_smul, RingHom.id_apply]
  · simp only [LieSubalgebra.coe_bracket, Ring.lie_def, Matrix.toLin'_mul, map_sub,
      Module.End.mul_eq_comp]
    exact derivation_lie k i _ _
  · change derivation k i (Matrix.toLin' (X : Matrix (Fin n) (Fin n) k)) (ιMulti k i v) = _
    rw [derivation_ιMulti]
    simp only [Matrix.toLin'_apply]

/-- Two Lie algebra homomorphisms from `sl_n` to the endomorphisms of `⋀[k]^i kⁿ` that agree on
the pure wedges are equal. -/
theorem lieHom_ext_ιMulti {k : Type u} [CommRing k] {n i : ℕ}
    {ρ ρ' : sl (Fin n) k →ₗ⁅k⁆ Module.End k (⋀[k]^i (Fin n → k))}
    (h : ∀ (X : sl (Fin n) k) (v : Fin i → Fin n → k),
      ρ X (ιMulti k i v) = ρ' X (ιMulti k i v)) : ρ = ρ' :=
  LieHom.ext fun X => exteriorPower.linearMap_ext (AlternatingMap.ext fun v => by
    simp only [LinearMap.compAlternatingMap_apply]
    exact h X v)

/-- Exactly one Lie algebra homomorphism from `sl_n` to the endomorphisms of `⋀[k]^i kⁿ` has
`X · (v₁ ∧ … ∧ vᵢ) = Σⱼ v₁ ∧ … ∧ X vⱼ ∧ … ∧ vᵢ`: one exists, and the pure wedges span. -/
theorem existsUnique_lieHom_forall_apply_ιMulti (k : Type u) [CommRing k] (n i : ℕ) :
    ∃! ρ : sl (Fin n) k →ₗ⁅k⁆ Module.End k (⋀[k]^i (Fin n → k)),
      ∀ (X : sl (Fin n) k) (v : Fin i → Fin n → k), ρ X (ιMulti k i v) =
        ∑ j, ιMulti k i (Function.update v j ((X : Matrix (Fin n) (Fin n) k).mulVec (v j))) := by
  obtain ⟨ρ, hρ⟩ := exists_lieHom_forall_apply_ιMulti k n i
  exact ⟨ρ, hρ, fun ρ' hρ' => lieHom_ext_ιMulti fun X v => (hρ' X v).trans (hρ X v).symm⟩

/-- Exactly one Lie algebra homomorphism from `sl_n` to the endomorphisms of `⋀[k]^i kⁿ` has
`X · (v₁ ∧ … ∧ vᵢ) = Σⱼ v₁ ∧ … ∧ (-Xᵀ) vⱼ ∧ … ∧ vᵢ`: the contragredient action, since
`X ↦ -Xᵀ` preserves commutators. -/
theorem existsUnique_lieHom_forall_apply_ιMulti_neg_transpose (k : Type u) [CommRing k]
    (n i : ℕ) :
    ∃! ρ : sl (Fin n) k →ₗ⁅k⁆ Module.End k (⋀[k]^i (Fin n → k)),
      ∀ (X : sl (Fin n) k) (v : Fin i → Fin n → k), ρ X (ιMulti k i v) =
        ∑ j, ιMulti k i (Function.update v j
          ((-(X : Matrix (Fin n) (Fin n) k).transpose).mulVec (v j))) := by
  have hex : ∃ ρ : sl (Fin n) k →ₗ⁅k⁆ Module.End k (⋀[k]^i (Fin n → k)),
      ∀ (X : sl (Fin n) k) (v : Fin i → Fin n → k), ρ X (ιMulti k i v) =
        ∑ j, ιMulti k i (Function.update v j
          ((-(X : Matrix (Fin n) (Fin n) k).transpose).mulVec (v j))) := by
    refine ⟨{ toFun := fun X =>
                derivation k i (Matrix.toLin' (-(X : Matrix (Fin n) (Fin n) k).transpose))
              map_add' := fun X Y => ?_
              map_smul' := fun c X => ?_
              map_lie' := fun {X Y} => ?_ }, fun X v => ?_⟩
    · simp only [AddMemClass.coe_add, Matrix.transpose_add, neg_add, map_add, derivation_add]
    · simp only [SetLike.val_smul, Matrix.transpose_smul, ← smul_neg, map_smul, derivation_smul,
        RingHom.id_apply]
    · have hbr : -((X : Matrix (Fin n) (Fin n) k) * (Y : Matrix (Fin n) (Fin n) k) -
            (Y : Matrix (Fin n) (Fin n) k) * (X : Matrix (Fin n) (Fin n) k)).transpose =
          (-(X : Matrix (Fin n) (Fin n) k).transpose) * (-(Y : Matrix (Fin n) (Fin n) k).transpose) -
            (-(Y : Matrix (Fin n) (Fin n) k).transpose) *
              (-(X : Matrix (Fin n) (Fin n) k).transpose) := by
        rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, neg_mul_neg,
          neg_mul_neg, neg_sub]
      simp only [LieSubalgebra.coe_bracket, Ring.lie_def]
      rw [hbr, map_sub, Matrix.toLin'_mul, Matrix.toLin'_mul]
      exact derivation_lie k i _ _
    · change derivation k i (Matrix.toLin' (-(X : Matrix (Fin n) (Fin n) k).transpose))
        (ιMulti k i v) = _
      rw [derivation_ιMulti]
      simp only [Matrix.toLin'_apply]
  obtain ⟨ρ, hρ⟩ := hex
  exact ⟨ρ, hρ, fun ρ' hρ' => lieHom_ext_ιMulti fun X v => (hρ' X v).trans (hρ X v).symm⟩

end LieAlgebra.SpecialLinear
