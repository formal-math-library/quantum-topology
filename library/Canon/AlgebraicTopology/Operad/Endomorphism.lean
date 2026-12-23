import Canon.AlgebraicTopology.Operad.Monad
import Mathlib.Topology.Homotopy.Contractible


universe u v

open scoped BigOperators

structure UnreducedOperad :
    Type (u + 1) where
  ops : ℕ → Type u
  [top : ∀ arity, TopologicalSpace (ops arity)]
  one : ops 1
  relabel {s t : ℕ} (e : Fin s ≃ Fin t) (x : ops s) : ops t
  comp {r : ℕ} (arity : Fin r → ℕ) (x : ops r) (y : ∀ i, ops (arity i)) :
    ops (∑ i, arity i)
  continuous_relabel : ∀ {m n : ℕ} (σ : Fin m ≃ Fin n), Continuous (relabel σ)
  continuous_comp : ∀ {k : ℕ} (a : Fin k → ℕ),
    Continuous fun z : ops k × (∀ i, ops (a i)) ↦ comp a z.1 z.2
  relabel_refl : ∀ {n : ℕ} (p : ops n), relabel (.refl _) p = p
  relabel_trans : ∀ {l m n : ℕ} (σ : Fin l ≃ Fin m) (ρ : Fin m ≃ Fin n) (p : ops l),
    relabel (σ.trans ρ) p = relabel ρ (relabel σ p)
  one_comp : ∀ {j : ℕ} (p : ops j),
    comp (fun _ : Fin 1 ↦ j) one (fun _ ↦ p) =
      relabel ((Equiv.uniqueSigma fun _ : Fin 1 ↦ Fin j).symm.trans finSigmaFinEquiv) p
  comp_one : ∀ {k : ℕ} (p : ops k),
    comp (fun _ ↦ 1) p (fun _ ↦ one) =
      relabel ((Equiv.sigmaUnique (Fin k) fun _ ↦ Fin 1).symm.trans finSigmaFinEquiv) p
  comp_assoc : ∀ {k : ℕ} (a : Fin k → ℕ) (b : Fin (∑ i, a i) → ℕ) (p : ops k)
      (q : ∀ i, ops (a i)) (r : ∀ s, ops (b s)),
    comp b (comp a p q) r =
      relabel
        ((finSigmaFinEquiv (n := fun i ↦ ∑ t, b (finSigmaFinEquiv ⟨i, t⟩))).symm.trans
          ((Equiv.sigmaCongrRight fun i ↦
              (finSigmaFinEquiv (n := fun t ↦ b (finSigmaFinEquiv ⟨i, t⟩))).symm).trans
            ((Equiv.sigmaAssoc fun i t ↦ Fin (b (finSigmaFinEquiv ⟨i, t⟩))).symm.trans
              ((Equiv.sigmaCongrLeft (β := fun s ↦ Fin (b s)) finSigmaFinEquiv).trans
                finSigmaFinEquiv))))
        (comp (fun i ↦ ∑ t, b (finSigmaFinEquiv ⟨i, t⟩)) p fun i ↦
          comp (fun t ↦ b (finSigmaFinEquiv ⟨i, t⟩)) (q i) fun t ↦
            r (finSigmaFinEquiv ⟨i, t⟩))
  comp_relabel_left : ∀ {k k' : ℕ} (σ : Fin k ≃ Fin k') (a : Fin k' → ℕ) (p : ops k)
      (q : ∀ i, ops (a i)),
    comp a (relabel σ p) q =
      relabel
        (finSigmaFinEquiv.symm.trans
          ((Equiv.sigmaCongrLeft (β := fun i ↦ Fin (a i)) σ).trans finSigmaFinEquiv))
        (comp (fun i ↦ a (σ i)) p fun i ↦ q (σ i))
  comp_relabel_right : ∀ {k : ℕ} (a a' : Fin k → ℕ) (σ : ∀ i, Fin (a i) ≃ Fin (a' i))
      (p : ops k) (q : ∀ i, ops (a i)),
    comp a' p (fun i ↦ relabel (σ i) (q i)) =
      relabel
        (finSigmaFinEquiv.symm.trans ((Equiv.sigmaCongrRight σ).trans finSigmaFinEquiv))
        (comp a p q)

namespace UnreducedOperad

attribute [instance] top

structure Hom (S : UnreducedOperad.{u}) (T : UnreducedOperad.{v}) where
  app : ∀ n, C(S.ops n, T.ops n)
  map_one : app 1 S.one = T.one
  map_relabel : ∀ {m n : ℕ} (σ : Fin m ≃ Fin n) (p : S.ops m),
    app n (S.relabel σ p) = T.relabel σ (app m p)
  map_comp : ∀ {k : ℕ} (a : Fin k → ℕ) (p : S.ops k) (q : ∀ i, S.ops (a i)),
    app _ (S.comp a p q) = T.comp a (app k p) fun i ↦ app (a i) (q i)

end UnreducedOperad

def Operad.toUnreducedOperad (S : Operad.{u}) : UnreducedOperad.{u} where
  ops := S.ops
  one := S.one
  relabel := S.relabel
  comp := S.comp
  continuous_relabel := S.continuous_relabel
  continuous_comp := S.continuous_comp
  relabel_refl := S.relabel_refl
  relabel_trans := S.relabel_trans
  one_comp := S.one_comp
  comp_one := by
    intros
    refine S.comp_one _
  comp_assoc := S.comp_assoc
  comp_relabel_left := S.comp_relabel_left
  comp_relabel_right := S.comp_relabel_right

namespace UnreducedOperad

open ContinuousMap

def End (Y : Type u) [TopologicalSpace Y] [LocallyCompactSpace Y] : UnreducedOperad.{u} where
  ops n := C(Fin n → Y, Y)
  one := ⟨fun x ↦ x 0, continuous_apply 0⟩
  relabel σ p := ⟨fun x ↦ p (x ∘ σ), by fun_prop⟩
  comp a p q := ⟨fun x ↦ p fun i ↦ q i fun t ↦ x (finSigmaFinEquiv ⟨i, t⟩), by fun_prop⟩
  continuous_relabel σ := by
    refine continuous_of_continuous_uncurry _ ?_
    change Continuous fun z : C(Fin _ → Y, Y) × _ ↦ z.1 (z.2 ∘ σ)
    fun_prop
  continuous_comp a := by
    refine continuous_of_continuous_uncurry _ ?_
    change Continuous fun z : (C(Fin _ → Y, Y) × ∀ i, C(Fin (a i) → Y, Y)) ×
        (Fin (∑ i, a i) → Y) ↦
      z.1.1 fun i ↦ (z.1.2 i) fun t ↦ z.2 (finSigmaFinEquiv ⟨i, t⟩)
    fun_prop
  relabel_refl _ := rfl
  relabel_trans _ _ _ := rfl
  one_comp _ := rfl
  comp_one := by
    intros
    ext x
    simp only [coe_mk]
    congr 2
  comp_assoc _ _ _ _ _ := by
    refine ContinuousMap.ext fun x ↦ ?_
    simp only [Function.comp_apply, Equiv.coe_trans, Equiv.symm_apply_apply,
      Equiv.sigmaCongrLeft_apply, Equiv.sigmaCongrRight_apply, coe_mk]
    rfl
  comp_relabel_left _ _ _ _ := by
    refine ContinuousMap.ext fun x ↦ ?_
    simp only [Function.comp_apply, Equiv.coe_trans, Equiv.symm_apply_apply,
      Equiv.sigmaCongrLeft_apply, coe_mk]
    rfl
  comp_relabel_right _ _ _ _ _ := by
    refine ContinuousMap.ext fun x ↦ ?_
    simp only [Function.comp_apply, Equiv.coe_trans, Equiv.symm_apply_apply,
      Equiv.sigmaCongrRight_apply, coe_mk]
    rfl

def IsAInfinity (S : UnreducedOperad.{u}) : Prop :=
  (∃ θ : ∀ n, ZerothHomotopy (S.ops n) ≃ Operad.associative.ops n,
    θ 1 (.mk S.one) = Operad.associative.one ∧
    (∀ {m n : ℕ} (σ : Fin m ≃ Fin n) (p : S.ops m),
      θ n (.mk (S.relabel σ p)) = Operad.associative.relabel σ (θ m (.mk p))) ∧
    ∀ {k : ℕ} (a : Fin k → ℕ) (p : S.ops k) (q : ∀ i, S.ops (a i)),
      θ _ (.mk (S.comp a p q)) =
        Operad.associative.comp a (θ k (.mk p)) fun i ↦ θ (a i) (.mk (q i))) ∧
  ∀ n (p : S.ops n), ContractibleSpace (pathComponent p)

end UnreducedOperad
