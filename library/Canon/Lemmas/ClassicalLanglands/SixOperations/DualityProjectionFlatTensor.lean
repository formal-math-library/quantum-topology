import Canon.Lemmas.ClassicalLanglands.SixOperations.TransferTor
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Flat right modules over rings that need not commute

A right module keeps injections if tensoring with it keeps injective maps of left modules. A
module induced from a flat module over the functions of a frame does, and so does the tensor
product over `k` of two such modules, as a module over the tensor product of the two rings.

## Main results

* `BalancedTensorProduct.KeepsInjective.of_equiv`: transport along an isomorphism.
* `BalancedTensorProduct.KeepsInjective.tensor`: tensor products over `k`.
* `DifferentialFrame.IsInducedRight.keepsInjective`.
-/

noncomputable section

open MulOpposite
open scoped TensorProduct

universe u

namespace BalancedTensorProduct

/-- Tensoring with the right module keeps injective maps of left modules in the universe `u`. -/
def KeepsInjective (D : Type*) [Ring D] (M : Type*) [AddCommGroup M] [Module Dᵐᵒᵖ M] : Prop :=
  ∀ ⦃N N' : Type u⦄ [AddCommGroup N] [Module D N] [AddCommGroup N'] [Module D N']
    (g : N →ₗ[D] N'), Function.Injective g →
      Function.Injective (map (LinearMap.id : M →ₗ[Dᵐᵒᵖ] M) g)

section Transport

variable {D E : Type*} [Ring D] [Ring E] {M M' : Type*} [AddCommGroup M] [Module Dᵐᵒᵖ M]
  [AddCommGroup M'] [Module Eᵐᵒᵖ M']

/-- Keeping injective maps is invariant under isomorphisms of rings and modules. -/
theorem KeepsInjective.of_equiv (hM : KeepsInjective.{u} D M) (e : D ≃+* E) (ε : M ≃+ M')
    (hε : ∀ P m, ε (op P • m) = op (e P) • ε m) : KeepsInjective.{u} E M' := by
  intro N N' _ _ _ _ g hg
  let _ := Module.compHom N (e : D →+* E)
  let _ := Module.compHom N' (e : D →+* E)
  let g' : N →ₗ[D] N' :=
    { g.toAddMonoidHom with map_smul' := fun P n => g.map_smul (e P) n }
  let toE : BalancedTensorProduct E M' N →+ BalancedTensorProduct D M N :=
    lift ((tmulHom D M N).comp ε.symm.toAddMonoidHom) fun m r n => by
      show tmulHom D M N (ε.symm (op r • m)) n = tmulHom D M N (ε.symm m) (r • n)
      have h : ε.symm (op r • m) = op (e.symm r) • ε.symm m := by
        rw [AddEquiv.symm_apply_eq, hε]
        simp
      rw [h, tmulHom_balanced]
      exact congrArg _ (by show e (e.symm r) • n = r • n; simp)
  let toE' : BalancedTensorProduct E M' N' →+ BalancedTensorProduct D M N' :=
    lift ((tmulHom D M N').comp ε.symm.toAddMonoidHom) fun m r n => by
      show tmulHom D M N' (ε.symm (op r • m)) n = tmulHom D M N' (ε.symm m) (r • n)
      have h : ε.symm (op r • m) = op (e.symm r) • ε.symm m := by
        rw [AddEquiv.symm_apply_eq, hε]
        simp
      rw [h, tmulHom_balanced]
      exact congrArg _ (by show e (e.symm r) • n = r • n; simp)
  let back : BalancedTensorProduct D M N →+ BalancedTensorProduct E M' N :=
    lift ((tmulHom E M' N).comp ε.toAddMonoidHom) fun m r n => by
      show tmulHom E M' N (ε (op r • m)) n = tmulHom E M' N (ε m) (e r • n)
      rw [hε, tmulHom_balanced]
  have hinv : Function.Injective toE := Function.LeftInverse.injective (g := back) fun z =>
    DFunLike.congr_fun (addHom_ext (φ := back.comp toE) (ψ := AddMonoidHom.id _) fun m n => by
      simp [toE, back]) z
  refine Function.Injective.of_comp (f := toE') ?_
  convert (hM g' hg).comp hinv using 1
  exact funext fun z => DFunLike.congr_fun (addHom_ext
    (φ := toE'.comp (map LinearMap.id g)) (ψ := (map LinearMap.id g').comp toE) fun m n => by
      simp [toE, toE', g']) z

end Transport

section Tensor

open Algebra.TensorProduct (includeLeft includeRight)

variable {k : Type*} [CommRing k] {D D' : Type*} [Ring D] [Algebra k D] [Ring D'] [Algebra k D']
  {L : Type u} [AddCommGroup L] [Module (D ⊗[k] D') L] [Module D' L]
  (hL : ∀ Q (n : L), Q • n = (1 ⊗ₜ[k] Q : D ⊗[k] D') • n)

/-- An operator of the first factor, acting linearly over the second. -/
def firstAct (P : D) : L →ₗ[D'] L where
  toFun n := (P ⊗ₜ[k] 1 : D ⊗[k] D') • n
  map_add' := smul_add _
  map_smul' Q n := by simp [hL, ← mul_smul]

@[simp]
theorem firstAct_apply (P : D) (n : L) : firstAct hL P n = (P ⊗ₜ[k] 1 : D ⊗[k] D') • n :=
  rfl

variable (T' : Type u) [AddCommGroup T'] [Module D'ᵐᵒᵖ T']

/-- The first factor acts on the tensor product over the second. -/
abbrev firstModule : Module D (BalancedTensorProduct D' T' L) :=
  Module.compHom _
    ({ toFun := fun P => map LinearMap.id (firstAct hL P)
       map_zero' := addHom_ext fun m n => by simp; rfl
       map_one' := addHom_ext fun m n => by simp [← Algebra.TensorProduct.one_def]; rfl
       map_add' := fun P Q => addHom_ext fun m n => by
        simp [add_smul, TensorProduct.add_tmul]
        rfl
       map_mul' := fun P Q => addHom_ext fun m n => by
        show tmulHom D' T' L m (((P * Q) ⊗ₜ[k] 1 : D ⊗[k] D') • n) =
          tmulHom D' T' L m ((P ⊗ₜ[k] 1 : D ⊗[k] D') • (Q ⊗ₜ[k] 1 : D ⊗[k] D') • n)
        rw [← mul_smul, Algebra.TensorProduct.tmul_mul_tmul, mul_one] } : D →+* AddMonoid.End (BalancedTensorProduct D' T' L))

variable {T'} [Module k T'] {T : Type u} [AddCommGroup T] [Module k T] [Module Dᵐᵒᵖ T]
  [Module (D ⊗[k] D')ᵐᵒᵖ (T ⊗[k] T')]
  (hk : ∀ (c : k) (t : T), op (algebraMap k D c) • t = c • t)
  (hk' : ∀ (c : k) (t : T'), op (algebraMap k D' c) • t = c • t)
  (hact : ∀ P Q (t : T) (t' : T'),
    op (P ⊗ₜ[k] Q : D ⊗[k] D') • (t ⊗ₜ[k] t') = (op P • t) ⊗ₜ[k] (op Q • t'))

include hk hk' hact in
/-- The tensor product over `D ⊗ D'` with a tensor product embeds in the iterated one. -/
theorem exists_injective_regroup :
    let _ := firstModule hL T'
    ∃ φ : BalancedTensorProduct (D ⊗[k] D') (T ⊗[k] T') L →+
        BalancedTensorProduct D T (BalancedTensorProduct D' T' L),
      Function.Injective φ ∧ ∀ t u n,
        φ (tmulHom _ _ L (t ⊗ₜ[k] u) n) = tmulHom D T _ t (tmulHom D' T' L u n) := by
  intro inst
  let S := BalancedTensorProduct D' T' L
  have hS : ∀ P u (n : L),
      P • tmulHom D' T' L u n = tmulHom D' T' L u ((P ⊗ₜ[k] 1 : D ⊗[k] D') • n) := fun _ _ _ => rfl
  let b : T →+ T' →+ L →+ BalancedTensorProduct D T S := AddMonoidHom.mk'
    (fun t => AddMonoidHom.mk' (fun u => (tmulHom D T S t).comp (tmulHom D' T' L u))
      fun u u' => AddMonoidHom.ext fun n => by simp)
    fun t t' => AddMonoidHom.ext fun u => AddMonoidHom.ext fun n => by simp
  let φ := lift (TensorProduct.liftAddHom b fun c t u => AddMonoidHom.ext fun n => by
      show tmulHom D T S (c • t) (tmulHom D' T' L u n) =
        tmulHom D T S t (tmulHom D' T' L (c • u) n)
      rw [← hk, ← hk', tmulHom_balanced, tmulHom_balanced, hS, hL]
      simp [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul'])
    fun (m : T ⊗[k] T') (r : D ⊗[k] D') n => by
      induction r using TensorProduct.induction_on with
      | zero => simp
      | add r r' hr hr' => simp [add_smul, hr, hr']
      | tmul P Q =>
        induction m using TensorProduct.induction_on with
        | zero => simp
        | add a c ha hc => simp [smul_add, ha, hc]
        | tmul t u =>
          rw [hact]
          show tmulHom D T S (op P • t) (tmulHom D' T' L (op Q • u) n) =
            tmulHom D T S t (tmulHom D' T' L u ((P ⊗ₜ[k] Q : D ⊗[k] D') • n))
          rw [tmulHom_balanced, tmulHom_balanced, hS, hL, ← mul_smul]
          simp
  let ψ₀ : T →+ S →+ BalancedTensorProduct (D ⊗[k] D') (T ⊗[k] T') L := AddMonoidHom.mk'
    (fun t => lift ((tmulHom (D ⊗[k] D') (T ⊗[k] T') L).comp
        (TensorProduct.mk k T T' t).toAddMonoidHom) fun u Q n => by
      show tmulHom (D ⊗[k] D') _ L (t ⊗ₜ[k] (op Q • u)) n =
        tmulHom _ _ L (t ⊗ₜ[k] u) (Q • n)
      rw [hL, ← tmulHom_balanced]
      simp [hact])
    fun t t' => addHom_ext fun u n => by simp
  let ψ := lift ψ₀ fun t (P : D) z => by
    induction z using tmul_induction with
    | zero => simp
    | add a c ha hc => simp [smul_add, ha, hc]
    | tmul u n =>
      show tmulHom (D ⊗[k] D') _ L ((op P • t) ⊗ₜ[k] u) n = _
      rw [hS]
      show _ = tmulHom (D ⊗[k] D') _ L (t ⊗ₜ[k] u) ((P ⊗ₜ[k] 1 : D ⊗[k] D') • n)
      rw [← tmulHom_balanced]
      simp [hact]
  refine ⟨φ, Function.LeftInverse.injective (g := ψ) fun z => ?_, fun _ _ _ => rfl⟩
  refine DFunLike.congr_fun (addHom_ext (φ := ψ.comp φ) (ψ := AddMonoidHom.id _) fun m n => ?_) z
  induction m using TensorProduct.induction_on with
  | zero => simp
  | add a c ha hc => simp_all
  | tmul t u => rfl

include hk hk' hact in
/-- Two right modules that keep injective maps have a tensor product over `k` that does, over
the tensor product of the rings acting factor by factor. -/
theorem KeepsInjective.tensor (hT : KeepsInjective.{u} D T) (hT' : KeepsInjective.{u} D' T') :
    KeepsInjective.{u} (D ⊗[k] D') (T ⊗[k] T') := by
  intro N N' _ _ _ _ g hg
  let i : D' →+* D ⊗[k] D' := (includeRight : D' →ₐ[k] D ⊗[k] D').toRingHom
  let _ : Module D' N := Module.compHom N i
  let _ : Module D' N' := Module.compHom N' i
  let g₂ : N →ₗ[D'] N' :=
    { g.toAddMonoidHom with map_smul' := fun Q n => g.map_smul (i Q) n }
  have hN : ∀ Q (n : N), Q • n = (1 ⊗ₜ[k] Q : D ⊗[k] D') • n := fun _ _ => rfl
  have hN' : ∀ Q (n : N'), Q • n = (1 ⊗ₜ[k] Q : D ⊗[k] D') • n := fun _ _ => rfl
  let _ := firstModule hN T'
  let _ := firstModule hN' T'
  let g₁ : BalancedTensorProduct D' T' N →ₗ[D] BalancedTensorProduct D' T' N' :=
    { map LinearMap.id g₂ with
      map_smul' := fun P z => DFunLike.congr_fun (addHom_ext
        (φ := (map LinearMap.id g₂).comp (map LinearMap.id (firstAct hN P)))
        (ψ := (map LinearMap.id (firstAct hN' P)).comp (map LinearMap.id g₂)) fun u n => by
          simp [g₂]) z }
  obtain ⟨φ, hφ, hφt⟩ := exists_injective_regroup hN hk hk' hact
  obtain ⟨φ', -, hφt'⟩ := exists_injective_regroup hN' hk hk' hact
  refine Function.Injective.of_comp (f := φ') ?_
  convert (hT g₁ (hT' g₂ hg)).comp hφ using 1
  refine funext fun z => DFunLike.congr_fun (addHom_ext
    (φ := φ'.comp (map LinearMap.id g)) (ψ := (map LinearMap.id g₁).comp φ) fun m n => ?_) z
  induction m using TensorProduct.induction_on with
  | zero => simp
  | add a c ha hc => simp_all
  | tmul t u => simp [hφt, hφt', g₁, g₂]

end Tensor

end BalancedTensorProduct

namespace DifferentialFrame

variable {R D : Type u} [CommRing R] [Ring D] {n : ℕ} {Φ : DifferentialFrame R D n}
  {C T : Type u} [AddCommGroup C] [Module R C] [Module.Flat R C] [AddCommGroup T] [Module Dᵐᵒᵖ T]

/-- A right module induced from a flat module over the functions keeps injective maps. -/
theorem IsInducedRight.keepsInjective {ι : C →+ T} (hT : Φ.IsInducedRight ι) :
    BalancedTensorProduct.KeepsInjective.{u} D T := by
  intro N N' _ _ _ _ g hg
  let _ : Module R N := Module.compHom N Φ.coeff
  let _ : Module R N' := Module.compHom N' Φ.coeff
  let g' : N →ₗ[R] N' :=
    { g.toAddMonoidHom with map_smul' := fun r x => g.map_smul (Φ.coeff r) x }
  refine Function.Injective.of_comp (f := hT.tensorEquiv (N := N') fun _ _ => rfl) ?_
  convert (Module.Flat.lTensor_preserves_injective_linearMap g' hg).comp
    (hT.tensorEquiv (N := N) fun _ _ => rfl).injective using 1
  exact funext fun z => hT.tensorEquiv_map (fun _ _ => rfl) (fun _ _ => rfl) g g' (fun _ => rfl) z

end DifferentialFrame
