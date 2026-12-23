import Canon.ClassicalLanglands.AffineDModule.Connection
import Canon.RingTheory.WeylAlgebra.Bernstein
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Left D-modules on affine spaces

In characteristic zero a left `D`-module on `𝔸^σ = Spec k[X_i : i ∈ σ]`, quasi-coherent over `O`,
is a left module over the Weyl algebra `WeylAlgebra k σ`. This file gives the underlying module
over the functions with its operators `∂_i`, the module attached to a module with an integrable
connection, the structure sheaf, the pullback along a polynomial map and the external product.
-/

noncomputable section

open CategoryTheory TensorProduct

universe u

namespace WeylAlgebra

variable {R : Type u} [CommRing R] {σ : Type}

theorem X_mul_comm (i j : σ) : (X i * X j : WeylAlgebra R σ) = X j * X i := by
  simpa only [map_mul, X] using RingQuot.mkAlgHom_rel R (Rel.XX (R := R) i j)

theorem D_mul_comm (i j : σ) : (D i * D j : WeylAlgebra R σ) = D j * D i := by
  simpa only [map_mul, D] using RingQuot.mkAlgHom_rel R (Rel.DD (R := R) i j)

theorem D_mul_X_of_ne {i j : σ} (h : i ≠ j) : (D i * X j : WeylAlgebra R σ) = X j * D i := by
  simpa only [map_mul, X, D] using RingQuot.mkAlgHom_rel R (Rel.DX (R := R) i j h)

theorem D_mul_X_self_eq (i : σ) : (D i * X i : WeylAlgebra R σ) = X i * D i + 1 := by
  simpa only [map_mul, map_add, map_one, X, D] using
    RingQuot.mkAlgHom_rel R (Rel.DXSelf (R := R) i)

open scoped IsMulCommutative in
/-- The inclusion of the functions `R[X_i]` in the Weyl algebra. -/
def ofPolynomial : MvPolynomial σ R →ₐ[R] WeylAlgebra R σ :=
  haveI : IsMulCommutative (Algebra.adjoin R (Set.range (X : σ → WeylAlgebra R σ))) :=
    Algebra.isMulCommutative_adjoin R (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; exact X_mul_comm i j)
  (Algebra.adjoin R (Set.range (X : σ → WeylAlgebra R σ))).val.comp
    (MvPolynomial.aeval fun i => ⟨X i, Algebra.subset_adjoin ⟨i, rfl⟩⟩)

@[simp] theorem ofPolynomial_X (i : σ) :
    ofPolynomial (MvPolynomial.X i : MvPolynomial σ R) = X i := by
  simp [ofPolynomial]

/-- The commutator of `∂_i` with a function is its partial derivative. -/
theorem D_mul_ofPolynomial (i : σ) (p : MvPolynomial σ R) :
    D i * ofPolynomial p = ofPolynomial p * D i + ofPolynomial (MvPolynomial.pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq,
      MvPolynomial.pderiv_C, map_zero, add_zero, Algebra.commutes]
  | add p q hp hq => simp only [map_add, mul_add, add_mul, hp, hq]; abel
  | mul_X p j hp =>
    classical
    rw [map_mul, ofPolynomial_X, ← mul_assoc, hp, add_mul, mul_assoc, MvPolynomial.pderiv_mul,
      map_add, map_mul, ofPolynomial_X]
    by_cases h : i = j
    · subst h
      rw [D_mul_X_self_eq, MvPolynomial.pderiv_X_self, mul_one, mul_add, mul_one, ← mul_assoc]
      abel
    · rw [D_mul_X_of_ne h, MvPolynomial.pderiv_X_of_ne (Ne.symm h), mul_zero, map_zero, add_zero,
        ← mul_assoc]

end WeylAlgebra

namespace AffineDModule

open MvPolynomial (pderiv)

variable {k : Type u} [CommRing k] {σ τ : Type}

/-- The module over the functions `k[X_i]` underlying a left D-module on `𝔸^σ`: the O-module
beneath it.
See more: standard textbooks -/
abbrev functions (M : ModuleCat.{u} (WeylAlgebra k σ)) : ModuleCat.{u} (MvPolynomial σ k) :=
  (ModuleCat.restrictScalars (WeylAlgebra.ofPolynomial (R := k) (σ := σ)).toRingHom).obj M

theorem functions_smul (M : ModuleCat.{u} (WeylAlgebra k σ)) (p : MvPolynomial σ k)
    (m : functions M) : p • m = (show functions M from WeylAlgebra.ofPolynomial p • (show M from m)) :=
  rfl

/-- The action of the vector field `∂_i` on a left D-module. -/
def del (M : ModuleCat.{u} (WeylAlgebra k σ)) (i : σ) : functions M →+ functions M where
  toFun m := (WeylAlgebra.D i : WeylAlgebra k σ) • (show M from m)
  map_zero' := smul_zero (A := M) _
  map_add' x y := smul_add (A := M) _ x y

theorem del_smul (M : ModuleCat.{u} (WeylAlgebra k σ)) (i : σ) (p : MvPolynomial σ k)
    (m : functions M) : del M i (p • m) = pderiv i p • m + p • del M i m := by
  show (WeylAlgebra.D i : WeylAlgebra k σ) • WeylAlgebra.ofPolynomial p • (show M from m) =
    WeylAlgebra.ofPolynomial (pderiv i p) • (show M from m) +
      WeylAlgebra.ofPolynomial p • (WeylAlgebra.D i : WeylAlgebra k σ) • (show M from m)
  rw [← mul_smul, ← mul_smul, WeylAlgebra.D_mul_ofPolynomial, add_smul, add_comm]

theorem del_comm (M : ModuleCat.{u} (WeylAlgebra k σ)) (i j : σ) (m : functions M) :
    del M i (del M j m) = del M j (del M i m) := by
  show (WeylAlgebra.D i : WeylAlgebra k σ) • (WeylAlgebra.D j : WeylAlgebra k σ) • (show M from m) =
    (WeylAlgebra.D j : WeylAlgebra k σ) • (WeylAlgebra.D i : WeylAlgebra k σ) • (show M from m)
  rw [← mul_smul, ← mul_smul, WeylAlgebra.D_mul_comm]

namespace Connection

variable {N : ModuleCat.{u} (MvPolynomial σ k)} (c : Connection N)

/-- The covariant derivative is linear over the constants. -/
def delLinear [Module k N] [IsScalarTower k (MvPolynomial σ k) N] (i : σ) : Module.End k N where
  toFun := c.del i
  map_add' := map_add _
  map_smul' a m := by
    rw [RingHom.id_apply, ← algebraMap_smul (MvPolynomial σ k) a m, c.leibniz,
      MvPolynomial.algebraMap_eq, MvPolynomial.pderiv_C, zero_smul, zero_add,
      ← MvPolynomial.algebraMap_eq, algebraMap_smul]

/-- The action of the Weyl algebra attached to an integrable connection. -/
def action [Module k N] [IsScalarTower k (MvPolynomial σ k) N] :
    WeylAlgebra k σ →ₐ[k] Module.End k N :=
  WeylAlgebra.lift (fun i => Algebra.lsmul k k N (MvPolynomial.X i : MvPolynomial σ k))
    c.delLinear
    (fun i j => by rw [← map_mul, ← map_mul, mul_comm])
    (fun i j => LinearMap.ext fun m => c.comm i j m)
    (fun i j h => LinearMap.ext fun m => by
      classical
      show c.del i ((MvPolynomial.X j : MvPolynomial σ k) • m) =
        (MvPolynomial.X j : MvPolynomial σ k) • c.del i m
      rw [c.leibniz, MvPolynomial.pderiv_X_of_ne (Ne.symm h), zero_smul, zero_add])
    (fun i => LinearMap.ext fun m => by
      show c.del i ((MvPolynomial.X i : MvPolynomial σ k) • m) =
        (MvPolynomial.X i : MvPolynomial σ k) • c.del i m + m
      rw [c.leibniz, MvPolynomial.pderiv_X_self, one_smul, add_comm])

/-- The left D-module on `𝔸^σ` of a module with integrable connection. -/
def toDModule : ModuleCat.{u} (WeylAlgebra k σ) :=
  letI : Module k N := Module.compHom N (algebraMap k (MvPolynomial σ k))
  haveI : IsScalarTower k (MvPolynomial σ k) N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  letI : Module (WeylAlgebra k σ) N := Module.compHom N c.action.toRingHom
  ModuleCat.of (WeylAlgebra k σ) N

end Connection

variable (k σ) in
/-- The structure sheaf of `𝔸^σ` as a left D-module: `k[X_i]`, on which `∂_i` acts by the partial
derivative.
See more: standard textbooks -/
def structureSheaf : ModuleCat.{u} (WeylAlgebra k σ) :=
  Connection.toDModule (N := ModuleCat.of (MvPolynomial σ k) (MvPolynomial σ k))
    { del := fun i => (pderiv i).toLinearMap.toAddMonoidHom
      leibniz := fun i p m => by
        show pderiv i (p * m) = pderiv i p * m + p * pderiv i m
        rw [MvPolynomial.pderiv_mul]
      comm := pderiv_comm }

/-- The chain rule for a polynomial map. -/
theorem pderiv_aeval [Fintype τ] (F : τ → MvPolynomial σ k) (i : σ) (q : MvPolynomial τ k) :
    pderiv i (MvPolynomial.aeval F q) =
      ∑ j, MvPolynomial.aeval F (pderiv j q) * pderiv i (F j) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.algebraMap_eq]
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p a hp =>
    classical
    simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.pderiv_mul, hp, MvPolynomial.pderiv_X,
      map_add, add_mul, Finset.sum_add_distrib, Finset.sum_mul, Pi.single_apply, apply_ite
      (MvPolynomial.aeval F), map_zero, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring

section Pullback

variable (F : τ → MvPolynomial σ k) (M : ModuleCat.{u} (WeylAlgebra k τ))

/-- The module of functions of a pullback: `k[X_i] ⊗ M` over `k[Y_j]`, by `Y_j ↦ F j`. -/
def pullbackFunctions : ModuleCat.{u} (MvPolynomial σ k) :=
  letI := (MvPolynomial.aeval (R := k) F).toRingHom.toAlgebra
  ModuleCat.of (MvPolynomial σ k) (MvPolynomial σ k ⊗[MvPolynomial τ k] functions M)

/-- The element `p ⊗ m` of a pullback. -/
def pullbackTmul (p : MvPolynomial σ k) (m : functions M) : pullbackFunctions F M :=
  letI := (MvPolynomial.aeval (R := k) F).toRingHom.toAlgebra
  p ⊗ₜ[MvPolynomial τ k] m

@[simp] theorem pullbackTmul_add (p : MvPolynomial σ k) (m m' : functions M) :
    pullbackTmul F M p (m + m') = pullbackTmul F M p m + pullbackTmul F M p m' :=
  letI := (MvPolynomial.aeval (R := k) F).toRingHom.toAlgebra
  TensorProduct.tmul_add p m m'

@[simp] theorem add_pullbackTmul (p p' : MvPolynomial σ k) (m : functions M) :
    pullbackTmul F M (p + p') m = pullbackTmul F M p m + pullbackTmul F M p' m :=
  letI := (MvPolynomial.aeval (R := k) F).toRingHom.toAlgebra
  TensorProduct.add_tmul p p' m

@[simp] theorem pullbackTmul_zero (p : MvPolynomial σ k) : pullbackTmul F M p 0 = 0 :=
  letI := (MvPolynomial.aeval (R := k) F).toRingHom.toAlgebra
  TensorProduct.tmul_zero _ p

@[simp] theorem zero_pullbackTmul (m : functions M) : pullbackTmul F M 0 m = 0 :=
  letI := (MvPolynomial.aeval (R := k) F).toRingHom.toAlgebra
  TensorProduct.zero_tmul _ m

@[simp] theorem smul_pullbackTmul (q p : MvPolynomial σ k) (m : functions M) :
    q • pullbackTmul F M p m = pullbackTmul F M (q * p) m :=
  rfl

theorem pullbackTmul_smul (p : MvPolynomial σ k) (q : MvPolynomial τ k) (m : functions M) :
    pullbackTmul F M p (q • m) = pullbackTmul F M (MvPolynomial.aeval F q * p) m :=
  letI := (MvPolynomial.aeval (R := k) F).toRingHom.toAlgebra
  (TensorProduct.smul_tmul q p m).symm

theorem sum_pullbackTmul {ι : Type} (s : Finset ι) (p : ι → MvPolynomial σ k) (m : functions M) :
    pullbackTmul F M (∑ a ∈ s, p a) m = ∑ a ∈ s, pullbackTmul F M (p a) m :=
  letI := (MvPolynomial.aeval (R := k) F).toRingHom.toAlgebra
  TensorProduct.sum_tmul s p m

theorem pullback_induction {P : pullbackFunctions F M → Prop} (x : pullbackFunctions F M)
    (zero : P 0) (tmul : ∀ p m, P (pullbackTmul F M p m))
    (add : ∀ x y, P x → P y → P (x + y)) : P x :=
  letI := (MvPolynomial.aeval (R := k) F).toRingHom.toAlgebra
  TensorProduct.induction_on x zero tmul fun x y hx hy => add x y hx hy

variable [Fintype τ]

/-- The value of a pulled-back derivative on `p ⊗ m`. -/
def pullbackDelAux (i : σ) : MvPolynomial σ k →+ functions M →+ pullbackFunctions F M where
  toFun p :=
    { toFun := fun m => pullbackTmul F M (pderiv i p) m +
        ∑ j, pullbackTmul F M (p * pderiv i (F j)) (del M j m)
      map_zero' := by simp
      map_add' := fun m m' => by
        simp only [map_add, pullbackTmul_add, Finset.sum_add_distrib]; abel }
  map_zero' := by ext m; simp
  map_add' p p' := by
    ext m
    simp only [map_add, add_mul, add_pullbackTmul, Finset.sum_add_distrib, AddMonoidHom.coe_mk,
      ZeroHom.coe_mk, AddMonoidHom.add_apply]
    abel

theorem pullbackDelAux_balanced (i : σ) (q : MvPolynomial τ k) (p : MvPolynomial σ k)
    (m : functions M) :
    pullbackDelAux F M i (MvPolynomial.aeval F q * p) m = pullbackDelAux F M i p (q • m) := by
  show pullbackTmul F M (pderiv i (MvPolynomial.aeval F q * p)) m +
      ∑ j, pullbackTmul F M (MvPolynomial.aeval F q * p * pderiv i (F j)) (del M j m) =
    pullbackTmul F M (pderiv i p) (q • m) +
      ∑ j, pullbackTmul F M (p * pderiv i (F j)) (del M j (q • m))
  simp only [del_smul, pullbackTmul_add, Finset.sum_add_distrib, pullbackTmul_smul,
    MvPolynomial.pderiv_mul, pderiv_aeval, Finset.sum_mul, add_pullbackTmul, sum_pullbackTmul,
    mul_comm p, mul_assoc]
  abel

/-- The pullback of the connection:
`∂_i (p ⊗ m) = ∂_i p ⊗ m + ∑_j p ∂_i F_j ⊗ ∂_j m`. -/
def pullbackDel (i : σ) : pullbackFunctions F M →+ pullbackFunctions F M :=
  letI := (MvPolynomial.aeval (R := k) F).toRingHom.toAlgebra
  TensorProduct.liftAddHom (pullbackDelAux F M i) (pullbackDelAux_balanced F M i)

@[simp] theorem pullbackDel_tmul (i : σ) (p : MvPolynomial σ k) (m : functions M) :
    pullbackDel F M i (pullbackTmul F M p m) = pullbackTmul F M (pderiv i p) m +
      ∑ j, pullbackTmul F M (p * pderiv i (F j)) (del M j m) :=
  rfl

/-- The pullback of a left D-module along the polynomial map `𝔸^σ → 𝔸^τ` with components `F`:
the module `k[X_i] ⊗ M` over `k[Y_j]` with its pulled-back connection, in degree `0` and not
shifted.
See more: standard textbooks -/
def pullback : ModuleCat.{u} (WeylAlgebra k σ) :=
  Connection.toDModule (N := pullbackFunctions F M)
    { del := pullbackDel F M
      leibniz := fun i q x => by
        induction x using pullback_induction with
        | zero => simp
        | add x y hx hy => simp only [smul_add, map_add, hx, hy]; abel
        | tmul p m =>
          simp only [smul_pullbackTmul, pullbackDel_tmul, smul_add, Finset.smul_sum,
            MvPolynomial.pderiv_mul, add_pullbackTmul, mul_assoc]
          abel
      comm := fun i l x => by
        induction x using pullback_induction with
        | zero => simp
        | add x y hx hy => simp only [map_add, hx, hy]
        | tmul p m =>
          simp only [pullbackDel_tmul, map_add, map_sum, MvPolynomial.pderiv_mul,
            add_pullbackTmul, Finset.sum_add_distrib, pderiv_comm i l, del_comm M _ _ m]
          rw [Finset.sum_comm (γ := τ)]
          simp only [mul_assoc, mul_comm (pderiv i (F _)), del_comm M]
          abel }

/-- The inverse image `1 ⊗ m` of a section in the pullback.
See more: standard textbooks -/
def pullbackSection (m : M) : pullback F M :=
  pullbackTmul F M 1 m

end Pullback

section ExternalProduct

variable (M : ModuleCat.{u} (WeylAlgebra k σ)) (N : ModuleCat.{u} (WeylAlgebra k τ))

/-- The product of two actions of Weyl algebras on a tensor product over the constants. -/
def externalAction [Module k M] [IsScalarTower k (WeylAlgebra k σ) M]
    [Module k N] [IsScalarTower k (WeylAlgebra k τ) N] :
    WeylAlgebra k (σ ⊕ τ) →ₐ[k] Module.End k (M ⊗[k] N) :=
  let left (a : WeylAlgebra k σ) : Module.End k (M ⊗[k] N) :=
    TensorProduct.map (Algebra.lsmul k k M a) LinearMap.id
  let right (b : WeylAlgebra k τ) : Module.End k (M ⊗[k] N) :=
    TensorProduct.map LinearMap.id (Algebra.lsmul k k N b)
  have hl : ∀ a a', left a * left a' = left (a * a') := fun a a' =>
    TensorProduct.ext' fun m n => by simp [left]
  have hr : ∀ b b', right b * right b' = right (b * b') := fun b b' =>
    TensorProduct.ext' fun m n => by simp [right]
  have hlr : ∀ a b, left a * right b = right b * left a := fun a b =>
    TensorProduct.ext' fun m n => by simp [left, right]
  WeylAlgebra.lift
    (Sum.elim (fun i => left (WeylAlgebra.X i)) fun j => right (WeylAlgebra.X j))
    (Sum.elim (fun i => left (WeylAlgebra.D i)) fun j => right (WeylAlgebra.D j))
    (by
      rintro (i | i) (j | j) <;> simp only [Sum.elim_inl, Sum.elim_inr]
      exacts [by rw [hl, hl, WeylAlgebra.X_mul_comm], hlr _ _, (hlr _ _).symm,
        by rw [hr, hr, WeylAlgebra.X_mul_comm]])
    (by
      rintro (i | i) (j | j) <;> simp only [Sum.elim_inl, Sum.elim_inr]
      exacts [by rw [hl, hl, WeylAlgebra.D_mul_comm], hlr _ _, (hlr _ _).symm,
        by rw [hr, hr, WeylAlgebra.D_mul_comm]])
    (by
      rintro (i | i) (j | j) h <;> simp only [Sum.elim_inl, Sum.elim_inr]
      exacts [by rw [hl, hl, WeylAlgebra.D_mul_X_of_ne fun e => h (congrArg Sum.inl e)], hlr _ _,
        (hlr _ _).symm, by rw [hr, hr, WeylAlgebra.D_mul_X_of_ne fun e => h (congrArg Sum.inr e)]])
    (by
      rintro (i | i) <;> simp only [Sum.elim_inl, Sum.elim_inr]
      · rw [hl, hl, WeylAlgebra.D_mul_X_self_eq]
        exact TensorProduct.ext' fun m n => by simp [left, TensorProduct.add_tmul]
      · rw [hr, hr, WeylAlgebra.D_mul_X_self_eq]
        exact TensorProduct.ext' fun m n => by simp [right, TensorProduct.tmul_add])

/-- The external product `M ⊠ N` on `𝔸^σ × 𝔸^τ = 𝔸^(σ ⊕ τ)`: `M ⊗ N` over the constants, the
coordinates and derivations of each factor acting on that factor.
See more: standard textbooks -/
def externalProduct : ModuleCat.{u} (WeylAlgebra k (σ ⊕ τ)) :=
  letI : Module k M := Module.compHom M (algebraMap k (WeylAlgebra k σ))
  letI : Module k N := Module.compHom N (algebraMap k (WeylAlgebra k τ))
  haveI : IsScalarTower k (WeylAlgebra k σ) M := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  haveI : IsScalarTower k (WeylAlgebra k τ) N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  letI : Module (WeylAlgebra k (σ ⊕ τ)) (M ⊗[k] N) :=
    Module.compHom _ (externalAction M N).toRingHom
  ModuleCat.of (WeylAlgebra k (σ ⊕ τ)) (M ⊗[k] N)

/-- The section `m ⊠ n` of an external product.
See more: standard textbooks -/
def externalProductSection (m : M) (n : N) : externalProduct M N :=
  letI : Module k M := Module.compHom M (algebraMap k (WeylAlgebra k σ))
  letI : Module k N := Module.compHom N (algebraMap k (WeylAlgebra k τ))
  m ⊗ₜ[k] n

end ExternalProduct

/-- The sections of a D-module on `𝔸^σ` that vanish at the point with coordinates `x`, namely
`𝔪_x M`: two sections have the same image in the fibre at `x` when their difference lies in it.
See more: standard textbooks -/
def vanishingAt (x : σ → k) (M : ModuleCat.{u} (WeylAlgebra k σ)) :
    Submodule (MvPolynomial σ k) (functions M) :=
  RingHom.ker (MvPolynomial.eval x) • (⊤ : Submodule (MvPolynomial σ k) (functions M))

end AffineDModule
