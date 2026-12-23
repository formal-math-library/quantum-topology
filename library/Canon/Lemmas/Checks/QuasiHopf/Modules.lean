/-
The laws of a quasi-bialgebra in terms of its modules.
-/
import Canon.Lemmas.QuasiHopf.Action

/-!
# Quasi-bialgebras and their modules

Let `Δ : H → H ⊗ H` and `ε : H → k` be algebra maps and `Φ` an invertible element of `H ⊗ H ⊗ H`.
With them `H` acts on the tensor products of its modules and on `k`, and `Φ` gives maps
`(V ⊗ W) ⊗ X → V ⊗ (W ⊗ X)`.  These data are a quasi-bialgebra exactly when the maps and the usual
unit maps are homomorphisms of modules that satisfy the pentagon and the triangle identity, that is
when the modules form a monoidal category.

## Main results

* `Checks.QuasiHopf.exists_quasiBialgebra_iff`: the laws of a quasi-bialgebra say that its modules
  form a monoidal category.
-/

open TensorProduct Hopf

noncomputable section

namespace Checks.QuasiHopf

universe u v

variable {k : Type u} {H : Type v} [CommRing k] [Ring H] [Algebra k H]

section Data

variable {V W X : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [AddCommGroup X] [Module k X]

/-- The action of `H` on a tensor product of two modules through a map `Δ : H → H ⊗ H`. -/
def tensorAction (Δ : H →ₐ[k] H ⊗[k] H) (ρ : H →ₐ[k] Module.End k V)
    (σ : H →ₐ[k] Module.End k W) : H →ₐ[k] Module.End k (V ⊗[k] W) :=
  (extTensorRep ρ σ).comp Δ

/-- The action of `H` on the ground ring through a map `ε : H → k`. -/
def unitAction (ε : H →ₐ[k] k) : H →ₐ[k] Module.End k k :=
  (Algebra.lmul k k).comp ε

/-- The map `(V ⊗ W) ⊗ X → V ⊗ (W ⊗ X)`, `v ⊗ w ⊗ x ↦ Φ (v ⊗ w ⊗ x)`, of three modules. -/
def constraint (Φ : (H ⊗[k] H) ⊗[k] H) (ρ : H →ₐ[k] Module.End k V)
    (σ : H →ₐ[k] Module.End k W) (τ : H →ₐ[k] Module.End k X) :
    (V ⊗[k] W) ⊗[k] X →ₗ[k] V ⊗[k] (W ⊗[k] X) :=
  (TensorProduct.assoc k V W X).toLinearMap ∘ₗ extTensorRep (extTensorRep ρ σ) τ Φ

end Data

section Regular

/-- The tensor product of two regular representations is the regular representation. -/
theorem extTensorRep_lmul (A B : Type*) [Ring A] [Algebra k A] [Ring B] [Algebra k B] :
    extTensorRep (Algebra.lmul k A) (Algebra.lmul k B) = Algebra.lmul k (A ⊗[k] B) := by
  refine Algebra.TensorProduct.ext' fun a b => ?_
  ext x y
  simp

variable (Δ : H →ₐ[k] H ⊗[k] H) (Φ : (H ⊗[k] H) ⊗[k] H)

/-- `Δ` applied in the first factor of a tensor product of regular representations. -/
theorem extTensorRep_tensorAction_left (A : Type*) [Ring A] [Algebra k A] :
    extTensorRep (tensorAction Δ (Algebra.lmul k H) (Algebra.lmul k H)) (Algebra.lmul k A) =
      (Algebra.lmul k ((H ⊗[k] H) ⊗[k] A)).comp
        (Algebra.TensorProduct.map Δ (AlgHom.id k A)) := by
  refine AlgHom.ext fun t => ?_
  rw [← extTensorRep_lmul, ← extTensorRep_lmul]
  exact extTensorRep_comp _ (Algebra.lmul k A) Δ (AlgHom.id k A) t

/-- `Δ` applied in the last factor of a tensor product of regular representations. -/
theorem extTensorRep_tensorAction_right (A : Type*) [Ring A] [Algebra k A] :
    extTensorRep (Algebra.lmul k A) (tensorAction Δ (Algebra.lmul k H) (Algebra.lmul k H)) =
      (Algebra.lmul k (A ⊗[k] (H ⊗[k] H))).comp
        (Algebra.TensorProduct.map (AlgHom.id k A) Δ) := by
  refine AlgHom.ext fun t => ?_
  rw [← extTensorRep_lmul, ← extTensorRep_lmul]
  exact extTensorRep_comp (Algebra.lmul k A) _ (AlgHom.id k A) Δ t

/-- The action on the threefold tensor power of the regular representation, bracketed to the
left. -/
theorem tensorAction_left_apply (a : H) (x : (H ⊗[k] H) ⊗[k] H) :
    tensorAction Δ (tensorAction Δ (Algebra.lmul k H) (Algebra.lmul k H)) (Algebra.lmul k H) a x =
      Algebra.TensorProduct.map Δ (AlgHom.id k H) (Δ a) * x := by
  rw [tensorAction, extTensorRep_tensorAction_left]
  rfl

/-- The action on the threefold tensor power of the regular representation, bracketed to the
right. -/
theorem tensorAction_right_apply (a : H) (x : H ⊗[k] (H ⊗[k] H)) :
    tensorAction Δ (Algebra.lmul k H) (tensorAction Δ (Algebra.lmul k H) (Algebra.lmul k H)) a x =
      Algebra.TensorProduct.map (AlgHom.id k H) Δ (Δ a) * x := by
  rw [tensorAction, extTensorRep_tensorAction_right]
  rfl

/-- The constraint of three regular representations. -/
theorem constraint_lmul (x : (H ⊗[k] H) ⊗[k] H) :
    constraint Φ (Algebra.lmul k H) (Algebra.lmul k H) (Algebra.lmul k H) x =
      Algebra.TensorProduct.assoc k k k H H H (Φ * x) := by
  rw [constraint, extTensorRep_lmul, extTensorRep_lmul]
  rfl

/-- The constraint of regular representations, with a tensor product in the first place. -/
theorem constraint_first (x : ((H ⊗[k] H) ⊗[k] H) ⊗[k] H) :
    constraint Φ (tensorAction Δ (Algebra.lmul k H) (Algebra.lmul k H)) (Algebra.lmul k H)
        (Algebra.lmul k H) x =
      Algebra.TensorProduct.assoc k k k (H ⊗[k] H) H H
        (Algebra.TensorProduct.map (Algebra.TensorProduct.map Δ (AlgHom.id k H)) (AlgHom.id k H) Φ *
          x) := by
  have h := extTensorRep_comp (Algebra.lmul k ((H ⊗[k] H) ⊗[k] H)) (Algebra.lmul k H)
    (Algebra.TensorProduct.map Δ (AlgHom.id k H)) (AlgHom.id k H) Φ
  rw [extTensorRep_lmul, AlgHom.comp_id, ← extTensorRep_tensorAction_left] at h
  rw [constraint, h]
  rfl

/-- The constraint of regular representations, with a tensor product in the middle. -/
theorem constraint_middle (x : (H ⊗[k] (H ⊗[k] H)) ⊗[k] H) :
    constraint Φ (Algebra.lmul k H) (tensorAction Δ (Algebra.lmul k H) (Algebra.lmul k H))
        (Algebra.lmul k H) x =
      Algebra.TensorProduct.assoc k k k H (H ⊗[k] H) H
        (Algebra.TensorProduct.map (Algebra.TensorProduct.map (AlgHom.id k H) Δ) (AlgHom.id k H) Φ *
          x) := by
  have h := extTensorRep_comp (Algebra.lmul k (H ⊗[k] (H ⊗[k] H))) (Algebra.lmul k H)
    (Algebra.TensorProduct.map (AlgHom.id k H) Δ) (AlgHom.id k H) Φ
  rw [extTensorRep_lmul, AlgHom.comp_id, ← extTensorRep_tensorAction_right] at h
  rw [constraint, h]
  rfl

/-- The constraint of regular representations, with a tensor product in the last place. -/
theorem constraint_last (x : (H ⊗[k] H) ⊗[k] (H ⊗[k] H)) :
    constraint Φ (Algebra.lmul k H) (Algebra.lmul k H)
        (tensorAction Δ (Algebra.lmul k H) (Algebra.lmul k H)) x =
      Algebra.TensorProduct.assoc k k k H H (H ⊗[k] H)
        (Algebra.TensorProduct.map (AlgHom.id k (H ⊗[k] H)) Δ Φ * x) := by
  rw [constraint, extTensorRep_lmul, extTensorRep_tensorAction_right]
  rfl

/-- Mac Lane's pentagon for the reassociations of a fourfold tensor power. -/
theorem assoc_assoc (t : ((H ⊗[k] H) ⊗[k] H) ⊗[k] H) :
    Algebra.TensorProduct.assoc k k k H H (H ⊗[k] H)
        (Algebra.TensorProduct.assoc k k k (H ⊗[k] H) H H t) =
      Algebra.TensorProduct.map (AlgHom.id k H)
        (Algebra.TensorProduct.assoc k k k H H H).toAlgHom
        (Algebra.TensorProduct.assoc k k k H (H ⊗[k] H) H
          (Algebra.TensorProduct.map (Algebra.TensorProduct.assoc k k k H H H).toAlgHom
            (AlgHom.id k H) t)) :=
  LinearMap.congr_fun (f := (TensorProduct.assoc k H H (H ⊗[k] H)).toLinearMap ∘ₗ
      (TensorProduct.assoc k (H ⊗[k] H) H H).toLinearMap)
    (g := TensorProduct.map LinearMap.id (TensorProduct.assoc k H H H).toLinearMap ∘ₗ
      (TensorProduct.assoc k H (H ⊗[k] H) H).toLinearMap ∘ₗ
        TensorProduct.map (TensorProduct.assoc k H H H).toLinearMap LinearMap.id)
    (TensorProduct.ext_fourfold fun _ _ _ _ => rfl) t

/-- The constraint of regular representations in the last three of four factors. -/
theorem map_id_constraint_lmul (z : H ⊗[k] ((H ⊗[k] H) ⊗[k] H)) :
    TensorProduct.map LinearMap.id
        (constraint Φ (Algebra.lmul k H) (Algebra.lmul k H) (Algebra.lmul k H)) z =
      Algebra.TensorProduct.map (AlgHom.id k H)
        (Algebra.TensorProduct.assoc k k k H H H).toAlgHom (((1 : H) ⊗ₜ[k] Φ) * z) :=
  LinearMap.congr_fun (g := (Algebra.TensorProduct.map (AlgHom.id k H)
      (Algebra.TensorProduct.assoc k k k H H H).toAlgHom).toLinearMap ∘ₗ
        LinearMap.mulLeft k ((1 : H) ⊗ₜ[k] Φ))
    (TensorProduct.ext' fun a t => by
      rw [TensorProduct.map_tmul, constraint_lmul, LinearMap.comp_apply, LinearMap.mulLeft_apply,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      rfl) z

/-- The element `1 ⊗ t` of a fourfold tensor power, in two bracketings. -/
theorem assoc_map_includeRight (t : (H ⊗[k] H) ⊗[k] H) :
    Algebra.TensorProduct.assoc k k k H (H ⊗[k] H) H
        (Algebra.TensorProduct.map (Algebra.TensorProduct.assoc k k k H H H).toAlgHom
          (AlgHom.id k H) (Algebra.TensorProduct.map (Algebra.TensorProduct.map
            (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H))
            (AlgHom.id k H) t)) = (1 : H) ⊗ₜ[k] t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul s c =>
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp
    | add s t hs ht =>
      rw [TensorProduct.add_tmul, map_add, map_add, map_add, hs, ht, TensorProduct.tmul_add]
  | add s t hs ht => rw [map_add, map_add, map_add, hs, ht, TensorProduct.tmul_add]

/-- The map `id ⊗ Δ ⊗ id`, in two bracketings. -/
theorem map_assoc_comulLast (t : (H ⊗[k] H) ⊗[k] H) :
    Algebra.TensorProduct.map (Algebra.TensorProduct.assoc k k k H H H).toAlgHom (AlgHom.id k H)
        (Algebra.TensorProduct.map (comulLast H Δ) (AlgHom.id k H) t) =
      Algebra.TensorProduct.map (Algebra.TensorProduct.map (AlgHom.id k H) Δ) (AlgHom.id k H)
        t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul s c =>
    rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.map_tmul]
    exact congrArg (· ⊗ₜ[k] c) ((Algebra.TensorProduct.assoc k k k H H H).apply_symm_apply _)
  | add s t hs ht => rw [map_add, map_add, map_add, hs, ht]

variable (ε : H →ₐ[k] k)

/-- The value at `1` of the action on a tensor product with the trivial module on the left. -/
theorem lid_extTensorRep_unitAction (s : H ⊗[k] H) :
    TensorProduct.lid k H (extTensorRep (unitAction ε) (Algebra.lmul k H) s (1 ⊗ₜ[k] 1)) =
      Algebra.TensorProduct.lid k H (Algebra.TensorProduct.map ε (AlgHom.id k H) s) := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [unitAction]
  | add s t hs ht => rw [map_add, map_add, map_add, LinearMap.add_apply, map_add, hs, ht]

/-- The value at `1` of the action on a tensor product with the trivial module on the right. -/
theorem rid_extTensorRep_unitAction (s : H ⊗[k] H) :
    TensorProduct.rid k H (extTensorRep (Algebra.lmul k H) (unitAction ε) s (1 ⊗ₜ[k] 1)) =
      Algebra.TensorProduct.rid k k H (Algebra.TensorProduct.map (AlgHom.id k H) ε s) := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [unitAction]
  | add s t hs ht => rw [map_add, map_add, map_add, LinearMap.add_apply, map_add, hs, ht]

/-- The value at `1` of the constraint with the trivial module in the middle. -/
theorem map_lid_constraint (t : (H ⊗[k] H) ⊗[k] H) :
    TensorProduct.map LinearMap.id (TensorProduct.lid k H).toLinearMap
        (constraint t (Algebra.lmul k H) (unitAction ε) (Algebra.lmul k H)
          ((1 ⊗ₜ[k] 1) ⊗ₜ[k] 1)) =
      Algebra.TensorProduct.map ((Algebra.TensorProduct.rid k k H).toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id k H) ε)) (AlgHom.id k H) t := by
  induction t using TensorProduct.induction_on with
  | zero => simp [constraint]
  | tmul s c =>
    induction s using TensorProduct.induction_on with
    | zero => simp [constraint]
    | tmul a b => simp [constraint, unitAction, TensorProduct.smul_tmul]
    | add s t hs ht =>
      rw [TensorProduct.add_tmul, map_add, ← hs, ← ht, ← map_add]
      simp [constraint]
  | add s t hs ht =>
    rw [map_add, ← hs, ← ht, ← map_add]
    simp [constraint]

end Regular

/-- **The laws of a quasi-bialgebra say that its modules form a monoidal category**: the data `Δ`,
`ε`, `Φ` are a quasi-bialgebra exactly when `v ⊗ w ⊗ x ↦ Φ (v ⊗ w ⊗ x)` and the unit maps are
homomorphisms of modules, with the pentagon and the triangle identity. -/
theorem exists_quasiBialgebra_iff (Δ : H →ₐ[k] H ⊗[k] H) (ε : H →ₐ[k] k)
    (Φ : ((H ⊗[k] H) ⊗[k] H)ˣ) :
    (∃ Q : QuasiBialgebra k H, Q.comul = Δ ∧ Q.counit = ε ∧ Q.associator = Φ) ↔
      ∀ (V W X Y : Type v) [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
        [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y] (ρ : H →ₐ[k] Module.End k V)
        (σ : H →ₐ[k] Module.End k W) (τ : H →ₐ[k] Module.End k X) (υ : H →ₐ[k] Module.End k Y),
        IsRepHom (tensorAction Δ (tensorAction Δ ρ σ) τ) (tensorAction Δ ρ (tensorAction Δ σ τ))
            (constraint Φ.val ρ σ τ) ∧
          IsRepHom (tensorAction Δ (unitAction ε) ρ) ρ (TensorProduct.lid k V).toLinearMap ∧
          IsRepHom (tensorAction Δ ρ (unitAction ε)) ρ (TensorProduct.rid k V).toLinearMap ∧
          TensorProduct.map LinearMap.id (constraint Φ.val σ τ υ) ∘ₗ
              constraint Φ.val ρ (tensorAction Δ σ τ) υ ∘ₗ
                TensorProduct.map (constraint Φ.val ρ σ τ) LinearMap.id =
            constraint Φ.val ρ σ (tensorAction Δ τ υ) ∘ₗ
              constraint Φ.val (tensorAction Δ ρ σ) τ υ ∧
          TensorProduct.map LinearMap.id (TensorProduct.lid k W).toLinearMap ∘ₗ
              constraint Φ.val ρ (unitAction ε) σ =
            TensorProduct.map (TensorProduct.rid k V).toLinearMap LinearMap.id := by
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨Q, rfl, rfl, rfl⟩ V W X Y _ _ _ _ _ _ _ _ ρ σ τ υ
    exact ⟨Q.isRepHom_assocMap ρ σ τ, Q.isRepHom_lid ρ, Q.isRepHom_rid ρ,
      Q.assocMap_pentagon ρ σ τ υ, Q.assocMap_triangle ρ σ⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := h H H H H (Algebra.lmul k H) (Algebra.lmul k H)
      (Algebra.lmul k H) (Algebra.lmul k H)
    refine ⟨⟨Δ, ε, Φ, fun a => ?_, ?_, fun a => ?_, fun a => ?_, ?_⟩, rfl, rfl, rfl⟩
    · have e := LinearMap.congr_fun (h1 a) 1
      rw [LinearMap.comp_apply, LinearMap.comp_apply, constraint_lmul, constraint_lmul, mul_one,
        tensorAction_left_apply, tensorAction_right_apply, mul_one] at e
      refine (Algebra.TensorProduct.assoc k k k H H H).injective ?_
      rw [e, map_mul]
      exact congrArg (· * _) ((Algebra.TensorProduct.assoc k k k H H H).apply_symm_apply _)
    · have e := LinearMap.congr_fun h4 1
      have h0 : TensorProduct.map (constraint Φ.val (Algebra.lmul k H) (Algebra.lmul k H)
          (Algebra.lmul k H)) (LinearMap.id : H →ₗ[k] H) 1 =
          Algebra.TensorProduct.assoc k k k H H H Φ.val ⊗ₜ[k] (1 : H) := by
        rw [Algebra.TensorProduct.one_def, TensorProduct.map_tmul, constraint_lmul, mul_one]
        rfl
      simp only [LinearMap.comp_apply] at e
      rw [h0, constraint_first, constraint_last, constraint_middle, map_id_constraint_lmul,
        mul_one] at e
      refine (Algebra.TensorProduct.assoc k k k (H ⊗[k] H) H H).injective
        ((Algebra.TensorProduct.assoc k k k H H (H ⊗[k] H)).injective ?_)
      have h1 : Algebra.TensorProduct.assoc k k k (H ⊗[k] H) H H
          (comulLast (H ⊗[k] H) Δ Φ.val) =
          Algebra.TensorProduct.map (AlgHom.id k (H ⊗[k] H)) Δ Φ.val :=
        (Algebra.TensorProduct.assoc k k k (H ⊗[k] H) H H).apply_symm_apply _
      rw [map_mul, h1, ← e, assoc_assoc]
      simp only [map_mul, map_assoc_comulLast, assoc_map_includeRight, mul_assoc]
      rfl
    · have e := LinearMap.congr_fun (h2 a) (1 ⊗ₜ[k] 1)
      refine (lid_extTensorRep_unitAction ε (Δ a)).symm.trans (e.trans ?_)
      simp
    · have e := LinearMap.congr_fun (h3 a) (1 ⊗ₜ[k] 1)
      refine (rid_extTensorRep_unitAction ε (Δ a)).symm.trans (e.trans ?_)
      simp
    · refine (map_lid_constraint ε Φ.val).symm.trans
        ((LinearMap.congr_fun h5 ((1 ⊗ₜ[k] 1) ⊗ₜ[k] 1)).trans ?_)
      simp [Algebra.TensorProduct.one_def]

end Checks.QuasiHopf

end
