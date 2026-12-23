import Canon.ClassicalLanglands.AffineDModule
import Canon.Lemmas.FurtherNotions.LanglandsTests.ProjectionPullback
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-!
# Tests for left D-modules on affine spaces
-/

noncomputable section

open CategoryTheory TensorProduct

universe u

namespace AffineDModule

open MvPolynomial (pderiv)

section Aux

variable {R : Type u} [CommRing R] {ι : Type} {A : Type u} [Ring A] [Algebra R A]
  (x d : ι → A) (hx : ∀ i j, x i * x j = x j * x i) (hd : ∀ i j, d i * d j = d j * d i)
  (hdx : ∀ i j, i ≠ j → d i * x j = x j * d i) (hdxs : ∀ i, d i * x i = x i * d i + 1)

theorem lift_apply_X (i : ι) :
    WeylAlgebra.lift x d hx hd hdx hdxs (WeylAlgebra.X (R := R) i) = x i := by
  simp [WeylAlgebra.lift, WeylAlgebra.X]

theorem lift_apply_D (i : ι) :
    WeylAlgebra.lift x d hx hd hdx hdxs (WeylAlgebra.D (R := R) i) = d i := by
  simp [WeylAlgebra.lift, WeylAlgebra.D]

end Aux

variable {k : Type u} [CommRing k] {σ τ : Type}

/-- An element of a module with connection as a section of its D-module. -/
def toSection {N : ModuleCat.{u} (MvPolynomial σ k)} (c : Connection N) (m : N) : c.toDModule := m

/-- A section of a D-module as an element of the module over functions beneath it. -/
def toFunctions {M : ModuleCat.{u} (WeylAlgebra k σ)} (m : M) : functions M := m

/-- A polynomial as a section of the structure sheaf. -/
def toStructureSheaf (p : MvPolynomial σ k) : structureSheaf k σ := p

theorem toDModule_D {N : ModuleCat.{u} (MvPolynomial σ k)} (c : Connection N) (i : σ) (m : N) :
    (WeylAlgebra.D i : WeylAlgebra k σ) • (toSection c (m)) =
      (toSection c (c.del i m)) := by
  let : Module k N := Module.compHom N (algebraMap k (MvPolynomial σ k))
  have : IsScalarTower k (MvPolynomial σ k) N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  show c.action (WeylAlgebra.D i) m = c.del i m
  rw [Connection.action, lift_apply_D]
  rfl

theorem toDModule_X {N : ModuleCat.{u} (MvPolynomial σ k)} (c : Connection N) (i : σ) (m : N) :
    (WeylAlgebra.X i : WeylAlgebra k σ) • (toSection c (m)) =
      (toSection c ((MvPolynomial.X i : MvPolynomial σ k) • m)) := by
  let : Module k N := Module.compHom N (algebraMap k (MvPolynomial σ k))
  have : IsScalarTower k (MvPolynomial σ k) N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  show c.action (WeylAlgebra.X i) m = _
  rw [Connection.action, lift_apply_X]
  rfl

/-- The functions act on the module of an integrable connection as before. -/
theorem toDModule_ofPolynomial {N : ModuleCat.{u} (MvPolynomial σ k)} (c : Connection N)
    (p : MvPolynomial σ k) (m : N) :
    WeylAlgebra.ofPolynomial p • (toSection c (m)) = (toSection c (p • m)) := by
  induction p using MvPolynomial.induction_on generalizing m with
  | C a =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
    let : Module k N := Module.compHom N (algebraMap k (MvPolynomial σ k))
    have : IsScalarTower k (MvPolynomial σ k) N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    show c.action (algebraMap k _ a) m = _
    rw [AlgHom.commutes]
    rfl
  | add p q hp hq =>
    rw [map_add, add_smul, hp, hq]
    exact (add_smul p q m).symm
  | mul_X p j hp =>
    rw [map_mul, WeylAlgebra.ofPolynomial_X, mul_smul, toDModule_X, hp]
    exact (mul_smul p _ m).symm

theorem structureSheaf_D_smul (i : σ) (p : MvPolynomial σ k) :
    (WeylAlgebra.D i : WeylAlgebra k σ) • toStructureSheaf p = toStructureSheaf (pderiv i p) :=
  toDModule_D (N := ModuleCat.of (MvPolynomial σ k) (MvPolynomial σ k)) _ i p

theorem structureSheaf_X_smul (i : σ) (p : MvPolynomial σ k) :
    (WeylAlgebra.X i : WeylAlgebra k σ) • toStructureSheaf p =
      toStructureSheaf (MvPolynomial.X i * p) :=
  toDModule_X (N := ModuleCat.of (MvPolynomial σ k) (MvPolynomial σ k)) _ i p

theorem structureSheaf_ofPolynomial_smul (q p : MvPolynomial σ k) :
    WeylAlgebra.ofPolynomial q • toStructureSheaf p = toStructureSheaf (q * p) :=
  toDModule_ofPolynomial (N := ModuleCat.of (MvPolynomial σ k) (MvPolynomial σ k)) _ q p

/-- The module structure of the structure sheaf is the tautological action of differential
operators on polynomials. -/
theorem structureSheaf_smul (a : WeylAlgebra k σ) (p : MvPolynomial σ k) :
    a • (toStructureSheaf p) = (toStructureSheaf (WeylAlgebra.polynomialAction k σ a p)) := by
  obtain ⟨b, rfl⟩ := RingQuot.mkAlgHom_surjective k (WeylAlgebra.Rel k σ) a
  induction b using FreeAlgebra.induction generalizing p with
  | grade0 r =>
    rw [AlgHom.commutes, AlgHom.commutes, ← AlgHom.commutes (WeylAlgebra.ofPolynomial (σ := σ))]
    exact (structureSheaf_ofPolynomial_smul _ p).trans
      (congrArg toStructureSheaf (Algebra.smul_def r p).symm)
  | grade1 x =>
    rcases x with i | i
    · show (WeylAlgebra.X i : WeylAlgebra k σ) • toStructureSheaf p =
        toStructureSheaf (WeylAlgebra.polynomialAction k σ (WeylAlgebra.X i) p)
      rw [WeylAlgebra.polynomialAction, lift_apply_X]
      exact structureSheaf_X_smul i p
    · show (WeylAlgebra.D i : WeylAlgebra k σ) • toStructureSheaf p =
        toStructureSheaf (WeylAlgebra.polynomialAction k σ (WeylAlgebra.D i) p)
      rw [WeylAlgebra.polynomialAction, lift_apply_D]
      exact structureSheaf_D_smul i p
  | mul x y hx hy =>
    rw [map_mul, mul_smul, hy, hx, map_mul]
    rfl
  | add x y hx hy =>
    rw [map_add, add_smul, hx, hy, map_add]
    rfl

/-- In the structure sheaf `∂_i X_i = 1` and the constant `1` is horizontal. -/
theorem structureSheaf_D (i : σ) :
    (WeylAlgebra.D i : WeylAlgebra k σ) • (toStructureSheaf (MvPolynomial.X i : MvPolynomial σ k)) =
        (toStructureSheaf (1 : MvPolynomial σ k)) ∧
      (WeylAlgebra.D i : WeylAlgebra k σ) • (toStructureSheaf (1 : MvPolynomial σ k)) =
        (toStructureSheaf (0 : MvPolynomial σ k)) :=
  ⟨(structureSheaf_D_smul i _).trans (congrArg toStructureSheaf (MvPolynomial.pderiv_X_self i)),
    (structureSheaf_D_smul i _).trans (congrArg toStructureSheaf (pderiv i).map_one_eq_zero)⟩

section Pullback

variable [Fintype τ] (F : τ → MvPolynomial σ k) (M : ModuleCat.{u} (WeylAlgebra k τ))

/-- The pullback of sections is additive and turns functions into their composites with the map. -/
theorem pullbackSection_smul (q : MvPolynomial τ k) (m n : M) :
    pullbackSection F M (WeylAlgebra.ofPolynomial q • m + n) =
      WeylAlgebra.ofPolynomial (MvPolynomial.aeval F q) • pullbackSection F M m +
        pullbackSection F M n := by
  refine Eq.trans ?_ (congrArg (· + pullbackSection F M n)
    (toDModule_ofPolynomial _ (MvPolynomial.aeval F q) (pullbackTmul F M 1 m)).symm)
  show pullbackTmul F M 1 (q • toFunctions m + toFunctions n) =
    MvPolynomial.aeval F q • pullbackTmul F M 1 (toFunctions m) + pullbackTmul F M 1 (toFunctions n)
  rw [pullbackTmul_add, pullbackTmul_smul, smul_pullbackTmul]

/-- The chain rule: `∂_i (F^* m) = ∑_j (∂_i F_j) F^* (∂_j m)`. -/
theorem D_pullbackSection (i : σ) (m : M) :
    (WeylAlgebra.D i : WeylAlgebra k σ) • pullbackSection F M m =
      ∑ j, WeylAlgebra.ofPolynomial (pderiv i (F j)) •
        pullbackSection F M ((WeylAlgebra.D j : WeylAlgebra k τ) • m) := by
  refine (toDModule_D _ i (pullbackTmul F M 1 (toFunctions m))).trans ?_
  refine Eq.trans ?_ (Finset.sum_congr rfl fun j _ => (toDModule_ofPolynomial _ (pderiv i (F j))
    (pullbackTmul F M 1 (del M j (toFunctions m)))).symm)
  show pullbackDel F M i (pullbackTmul F M 1 (toFunctions m)) =
    (∑ j, pderiv i (F j) • pullbackTmul F M 1 (del M j (toFunctions m)) : pullbackFunctions F M)
  simp only [pullbackDel_tmul, Derivation.map_one_eq_zero, zero_pullbackTmul, zero_add,
    smul_pullbackTmul, one_mul, mul_one]

theorem pullback_ofPolynomial_tmul (p q : MvPolynomial σ k) (m : functions M) :
    WeylAlgebra.ofPolynomial p • (id (pullbackTmul F M q m) : pullback F M) =
      (id (pullbackTmul F M (p * q) m) : pullback F M) :=
  toDModule_ofPolynomial (N := pullbackFunctions F M) _ p (pullbackTmul F M q m)

/-- Pullback along the squaring map: `∂ (F^* m) = 2x F^* (∂ m)`. -/
theorem D_pullbackSection_square (F : Fin 1 → MvPolynomial (Fin 1) k)
    (hF : F 0 = MvPolynomial.X 0 ^ 2) (M : ModuleCat.{u} (WeylAlgebra k (Fin 1))) (m : M) :
    (WeylAlgebra.D 0 : WeylAlgebra k (Fin 1)) • pullbackSection F M m =
      WeylAlgebra.ofPolynomial ((2 : MvPolynomial (Fin 1) k) * MvPolynomial.X 0) •
        pullbackSection F M ((WeylAlgebra.D 0 : WeylAlgebra k (Fin 1)) • m) := by
  rw [D_pullbackSection, Fin.sum_univ_one, hF, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self]
  norm_num

/-- The pullback of the structure sheaf is the structure sheaf: every section of it is a unique
multiple of the inverse image of `1`, and that section is horizontal. -/
theorem pullback_structureSheaf :
    Function.Bijective (fun p : MvPolynomial σ k => WeylAlgebra.ofPolynomial p •
        pullbackSection F (structureSheaf k τ) (toStructureSheaf (1 : MvPolynomial τ k))) ∧
      ∀ i, (WeylAlgebra.D i : WeylAlgebra k σ) •
        pullbackSection F (structureSheaf k τ) (toStructureSheaf (1 : MvPolynomial τ k)) = 0 := by
  let M := structureSheaf k τ
  let one : functions M := toFunctions (toStructureSheaf (1 : MvPolynomial τ k))
  refine ⟨?_, fun i => ?_⟩
  · have e : ∀ p, WeylAlgebra.ofPolynomial p • pullbackSection F M (toStructureSheaf 1) =
        (id (pullbackTmul F M p one) : pullback F M) := fun p =>
      (pullback_ofPolynomial_tmul F M p 1 one).trans (by rw [mul_one])
    let := (MvPolynomial.aeval (R := k) F).toRingHom.toAlgebra
    let lin : functions M →ₗ[MvPolynomial τ k] MvPolynomial τ k :=
      { toFun := fun m => m
        map_add' := fun _ _ => rfl
        map_smul' := fun q m => structureSheaf_ofPolynomial_smul q m }
    let f : pullbackFunctions F M →+ MvPolynomial σ k :=
      (((TensorProduct.rid (MvPolynomial τ k) (MvPolynomial σ k)).toLinearMap.comp
        (TensorProduct.map LinearMap.id lin)) :
          MvPolynomial σ k ⊗[MvPolynomial τ k] functions M →ₗ[MvPolynomial τ k]
            MvPolynomial σ k).toAddMonoidHom
    have hf : ∀ p (q : MvPolynomial τ k),
        f (pullbackTmul F M p (toFunctions (toStructureSheaf q))) =
        MvPolynomial.aeval F q * p := fun _ _ => rfl
    refine ⟨fun p p' h => ?_, fun x => ?_⟩
    · have h' : f (pullbackTmul F M p one) = f (pullbackTmul F M p' one) :=
        congrArg f ((e p).symm.trans (h.trans (e p')))
      rwa [hf, hf, map_one, one_mul, one_mul] at h'
    · suffices h : ∀ x : pullbackFunctions F M, ∃ p, pullbackTmul F M p one = x by
        obtain ⟨p, hp⟩ := h x
        exact ⟨p, (e p).trans hp⟩
      intro x
      induction x using pullback_induction with
      | zero => exact ⟨0, zero_pullbackTmul F M one⟩
      | tmul p m =>
        refine ⟨MvPolynomial.aeval F (lin m) * p, ?_⟩
        rw [← pullbackTmul_smul]
        refine congrArg (pullbackTmul F M p) ?_
        exact (structureSheaf_ofPolynomial_smul _ 1).trans (congrArg toStructureSheaf (mul_one _))
      | add x y hx hy =>
        obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy
        exact ⟨a + b, add_pullbackTmul F M a b one⟩
  · rw [D_pullbackSection]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [(structureSheaf_D j).2]
    exact ((pullback_ofPolynomial_tmul F M _ 1 _).trans (pullbackTmul_zero F M _) : _)

end Pullback

section ExternalProduct

variable (M : ModuleCat.{u} (WeylAlgebra k σ)) (N : ModuleCat.{u} (WeylAlgebra k τ))

/-- The external product is biadditive and balanced over the constants. -/
theorem externalProductSection_bilinear (c : k) (m m' : M) (n n' : N) :
    externalProductSection M N (m + m') n =
        externalProductSection M N m n + externalProductSection M N m' n ∧
      externalProductSection M N m (n + n') =
        externalProductSection M N m n + externalProductSection M N m n' ∧
      externalProductSection M N (algebraMap k (WeylAlgebra k σ) c • m) n =
        externalProductSection M N m (algebraMap k (WeylAlgebra k τ) c • n) := by
  let : Module k M := Module.compHom M (algebraMap k (WeylAlgebra k σ))
  let : Module k N := Module.compHom N (algebraMap k (WeylAlgebra k τ))
  exact ⟨TensorProduct.add_tmul m m' n, TensorProduct.tmul_add m n n',
    TensorProduct.smul_tmul c m n⟩

/-- The derivations and coordinates of each factor act on that factor. -/
theorem externalProduct_generators (m : M) (n : N) (i : σ) (j : τ) :
    (WeylAlgebra.D (.inl i) : WeylAlgebra k (σ ⊕ τ)) • externalProductSection M N m n =
        externalProductSection M N ((WeylAlgebra.D i : WeylAlgebra k σ) • m) n ∧
      (WeylAlgebra.D (.inr j) : WeylAlgebra k (σ ⊕ τ)) • externalProductSection M N m n =
        externalProductSection M N m ((WeylAlgebra.D j : WeylAlgebra k τ) • n) ∧
      (WeylAlgebra.X (.inl i) : WeylAlgebra k (σ ⊕ τ)) • externalProductSection M N m n =
        externalProductSection M N ((WeylAlgebra.X i : WeylAlgebra k σ) • m) n ∧
      (WeylAlgebra.X (.inr j) : WeylAlgebra k (σ ⊕ τ)) • externalProductSection M N m n =
        externalProductSection M N m ((WeylAlgebra.X j : WeylAlgebra k τ) • n) := by
  let : Module k M := Module.compHom M (algebraMap k (WeylAlgebra k σ))
  let : Module k N := Module.compHom N (algebraMap k (WeylAlgebra k τ))
  have : IsScalarTower k (WeylAlgebra k σ) M := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : IsScalarTower k (WeylAlgebra k τ) N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    show externalAction M N _ (m ⊗ₜ[k] n) = _ <;>
    simp only [externalAction, lift_apply_D, lift_apply_X, Sum.elim_inl, Sum.elim_inr] <;> rfl

/-- The external square of the structure sheaf is not zero. -/
theorem externalProduct_structureSheaf_ne_zero [Nontrivial k] :
    externalProductSection (structureSheaf k σ) (structureSheaf k τ)
      (toStructureSheaf (1 : MvPolynomial σ k))
      (toStructureSheaf (1 : MvPolynomial τ k)) ≠ 0 := by
  intro h
  let : Module k (structureSheaf k σ) := Module.compHom _ (algebraMap k (WeylAlgebra k σ))
  let : Module k (structureSheaf k τ) := Module.compHom _ (algebraMap k (WeylAlgebra k τ))
  have key : ∀ {ι : Type} (c : k) (p : MvPolynomial ι k),
      algebraMap k (WeylAlgebra k ι) c • (toStructureSheaf (p)) =
        (toStructureSheaf (c • p)) := fun c p => by
    rw [structureSheaf_smul, AlgHom.commutes]; rfl
  let a : structureSheaf k σ →ₗ[k] k :=
    { toFun := fun p => MvPolynomial.eval 0 (show MvPolynomial σ k from p)
      map_add' := map_add _
      map_smul' := fun c p => (congrArg (MvPolynomial.eval 0) (key c _)).trans
        (MvPolynomial.smul_eval _ _ _) }
  let b : structureSheaf k τ →ₗ[k] k :=
    { toFun := fun p => MvPolynomial.eval 0 (show MvPolynomial τ k from p)
      map_add' := map_add _
      map_smul' := fun c p => (congrArg (MvPolynomial.eval 0) (key c _)).trans
        (MvPolynomial.smul_eval _ _ _) }
  have h' : MvPolynomial.eval (0 : σ → k) 1 * MvPolynomial.eval (0 : τ → k) 1 = 0 :=
    (congrArg ((TensorProduct.lid k k).toLinearMap.comp (TensorProduct.map a b)) h).trans
      (map_zero _)
  simp at h'

end ExternalProduct

/-- The functions vanishing at a point are those with value `0` there. -/
theorem mem_vanishingAt_structureSheaf (x : σ → k) (p : MvPolynomial σ k) :
    toFunctions (toStructureSheaf p) ∈ vanishingAt x (structureSheaf k σ) ↔
      MvPolynomial.eval x p = 0 := by
  constructor
  · intro h
    let e : functions (structureSheaf k σ) →ₗ[MvPolynomial σ k] MvPolynomial σ k :=
      { toFun := fun m => m
        map_add' := fun _ _ => rfl
        map_smul' := fun q m => structureSheaf_ofPolynomial_smul q m }
    have hle : vanishingAt x (structureSheaf k σ) ≤
        Submodule.comap e (RingHom.ker (MvPolynomial.eval x)) := by
      rw [vanishingAt, Submodule.smul_le]
      intro r hr m _
      rw [Submodule.mem_comap, map_smul, smul_eq_mul]
      exact Ideal.mul_mem_right _ _ hr
    exact RingHom.mem_ker.1 (hle h)
  · intro h
    have e : toFunctions (toStructureSheaf p) =
        p • toFunctions (toStructureSheaf (1 : MvPolynomial σ k)) :=
      ((structureSheaf_ofPolynomial_smul p 1).trans (congrArg toStructureSheaf (mul_one p))).symm
    rw [e]
    exact Submodule.smul_mem_smul (RingHom.mem_ker.2 h) Submodule.mem_top

/-- Evaluation at a point: the section `1` does not vanish there. -/
theorem one_notMem_vanishingAt [Nontrivial k] (x : σ → k) :
    toFunctions (toStructureSheaf (1 : MvPolynomial σ k)) ∉
      vanishingAt x (structureSheaf k σ) := fun h => by
  simpa using (mem_vanishingAt_structureSheaf x 1).1 h

/-- The functions act on the module beneath a D-module through the coordinates of the Weyl
algebra, and the vector fields satisfy the Leibniz rule there. -/
theorem functions_smul_X (M : ModuleCat.{u} (WeylAlgebra k σ)) (i : σ) (p : MvPolynomial σ k)
    (m : M) :
    (MvPolynomial.X i : MvPolynomial σ k) • toFunctions m =
        toFunctions ((WeylAlgebra.X i : WeylAlgebra k σ) • m) ∧
      del M i (p • toFunctions m) = pderiv i p • toFunctions m + p • del M i (toFunctions m) :=
  ⟨congrArg (fun a : WeylAlgebra k σ => toFunctions (a • m)) (WeylAlgebra.ofPolynomial_X i),
    del_smul M i p (toFunctions m)⟩

/-- The module beneath the structure sheaf is free of rank one on `1`. -/
theorem functions_structureSheaf :
    Function.Bijective fun p : MvPolynomial σ k =>
      p • toFunctions (toStructureSheaf (1 : MvPolynomial σ k)) := by
  have e : ∀ p : MvPolynomial σ k, p • toFunctions (toStructureSheaf (1 : MvPolynomial σ k)) =
      toFunctions (toStructureSheaf p) := fun p =>
    (structureSheaf_ofPolynomial_smul p 1).trans (congrArg toStructureSheaf (mul_one p))
  exact ⟨fun p q h => (e p).symm.trans (h.trans (e q)), fun x => ⟨x, e x⟩⟩

/-- Every left D-module carries an integrable connection, and is the D-module of that
connection. -/
theorem connection_of_dModule (M : ModuleCat.{u} (WeylAlgebra k σ)) :
    ∃ c : Connection (functions M), ∀ (i : σ) (m : M),
      (WeylAlgebra.D i : WeylAlgebra k σ) • toSection c (toFunctions m) =
          toSection c (toFunctions ((WeylAlgebra.D i : WeylAlgebra k σ) • m)) ∧
        (WeylAlgebra.X i : WeylAlgebra k σ) • toSection c (toFunctions m) =
          toSection c (toFunctions ((WeylAlgebra.X i : WeylAlgebra k σ) • m)) :=
  ⟨⟨del M, del_smul M, del_comm M⟩, fun i m => ⟨toDModule_D _ i _,
    (toDModule_X _ i _).trans (congrArg (toSection _)
      (functions_smul_X M i 1 m).1)⟩⟩

/-- The external product is generated by the sections `m ⊠ n`. -/
theorem externalProduct_span (M : ModuleCat.{u} (WeylAlgebra k σ))
    (N : ModuleCat.{u} (WeylAlgebra k τ)) (x : externalProduct M N) :
    x ∈ AddSubmonoid.closure
      (Set.range fun mn : M × N => externalProductSection M N mn.1 mn.2) := by
  let : Module k M := Module.compHom M (algebraMap k (WeylAlgebra k σ))
  let : Module k N := Module.compHom N (algebraMap k (WeylAlgebra k τ))
  induction (show M ⊗[k] N from x) using TensorProduct.induction_on with
  | zero => exact zero_mem _
  | tmul m n => exact AddSubmonoid.subset_closure ⟨(m, n), rfl⟩
  | add a b ha hb => exact add_mem ha hb

/-- Along a map with a retraction the inverse image of sections is injective. -/
theorem pullbackSection_injective_of_retraction [Fintype τ] (F : τ → MvPolynomial σ k)
    (G : σ → MvPolynomial τ k) (M : ModuleCat.{u} (WeylAlgebra k τ))
    (hGF : ∀ q, MvPolynomial.aeval G (MvPolynomial.aeval F q) = q) :
    Function.Injective (pullbackSection F M) := by
  intro m m' h
  let := (MvPolynomial.aeval (R := k) F).toRingHom.toAlgebra
  let f : MvPolynomial σ k →+ functions M →+ functions M :=
    { toFun := fun p => DistribSMul.toAddMonoidHom (functions M) (MvPolynomial.aeval G p)
      map_zero' := by ext m; simp
      map_add' := fun p q => by ext m; simp [add_smul] }
  let g : pullbackFunctions F M →+ functions M :=
    TensorProduct.liftAddHom f fun q p m => by
      show MvPolynomial.aeval G (MvPolynomial.aeval F q * p) • m = MvPolynomial.aeval G p • q • m
      rw [map_mul, hGF, mul_comm, mul_smul]
  have hg : ∀ m : M, g (pullbackTmul F M 1 (toFunctions m)) = toFunctions m := fun m => by
    show MvPolynomial.aeval G (1 : MvPolynomial σ k) • toFunctions m = _
    rw [map_one, one_smul]
  exact (hg m).symm.trans ((congrArg g h).trans (hg m'))

/-- Pullback along the identity gives the D-module back: the inverse image of sections is a
bijection commuting with the vector fields. -/
theorem pullback_id [Fintype σ] (M : ModuleCat.{u} (WeylAlgebra k σ)) :
    Function.Bijective (pullbackSection (MvPolynomial.X : σ → MvPolynomial σ k) M) ∧
      ∀ i m, (WeylAlgebra.D i : WeylAlgebra k σ) • pullbackSection MvPolynomial.X M m =
        pullbackSection MvPolynomial.X M ((WeylAlgebra.D i : WeylAlgebra k σ) • m) := by
  classical
  refine ⟨⟨fun m m' h => ?_, fun x => ?_⟩, fun i m => ?_⟩
  · exact pullbackSection_injective_of_retraction MvPolynomial.X MvPolynomial.X M
      (fun q => by rw [MvPolynomial.aeval_X_left_apply, MvPolynomial.aeval_X_left_apply]) h
  · suffices h : ∀ x : pullbackFunctions MvPolynomial.X M,
        ∃ m : functions M, pullbackTmul MvPolynomial.X M 1 m = x from h x
    intro x
    induction x using pullback_induction with
    | zero => exact ⟨0, pullbackTmul_zero _ M 1⟩
    | tmul p m =>
      exact ⟨p • m, by rw [pullbackTmul_smul, MvPolynomial.aeval_X_left_apply, mul_one]⟩
    | add a b ha hb =>
      obtain ⟨m, rfl⟩ := ha; obtain ⟨m', rfl⟩ := hb
      exact ⟨m + m', pullbackTmul_add _ M 1 m m'⟩
  · rw [D_pullbackSection, Finset.sum_eq_single i]
    · rw [MvPolynomial.pderiv_X_self, map_one, one_smul]
    · intro j _ hj
      rw [MvPolynomial.pderiv_X_of_ne hj, map_zero, zero_smul]
    · simp

/-- The section `1` of the structure sheaf is killed by every vector field. -/
theorem structureSheaf_one_horizontal {k : Type u} [CommRing k] {σ : Type}
    (m : structureSheaf k σ) (hm : m = (1 : MvPolynomial σ k)) (i : σ) :
    (WeylAlgebra.D i : WeylAlgebra k σ) • m = 0 := by
  subst hm
  exact (structureSheaf_D i).2

/-- The external product of the sections `1` of the structure sheaves is not zero. -/
theorem externalProductSection_one_ne_zero {k : Type u} [CommRing k] [Nontrivial k] {σ τ : Type}
    (m : structureSheaf k σ) (n : structureSheaf k τ) (hm : m = (1 : MvPolynomial σ k))
    (hn : n = (1 : MvPolynomial τ k)) :
    externalProductSection (structureSheaf k σ) (structureSheaf k τ) m n ≠ 0 := by
  subst hm hn
  exact externalProduct_structureSheaf_ne_zero

/-- A function vanishing at a point has value `0` there. -/
theorem eval_eq_zero_of_mem_vanishingAt {k : Type u} [CommRing k] {σ : Type} (x : σ → k)
    (p : MvPolynomial σ k) (m : functions (structureSheaf k σ)) (hm : m = p)
    (h : m ∈ vanishingAt x (structureSheaf k σ)) : MvPolynomial.eval x p = 0 := by
  subst hm
  exact (mem_vanishingAt_structureSheaf x _).1 h

section Rational

/-- Value: the inverse image of `Y` under the identity `Y = X` of the line is `X` times that of
`1`. -/
theorem pullbackSection_coordinate :
    pullbackSection (fun _ : Unit => (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℚ))
        (structureSheaf ℚ Unit)
        (id (MvPolynomial.X () : MvPolynomial Unit ℚ) : structureSheaf ℚ Unit) =
      WeylAlgebra.ofPolynomial (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℚ) •
        pullbackSection (fun _ : Unit => (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℚ))
          (structureSheaf ℚ Unit)
          (id (1 : MvPolynomial Unit ℚ) : structureSheaf ℚ Unit) := by
  have h := pullbackSection_smul (fun _ : Unit => (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℚ))
    (structureSheaf ℚ Unit) (MvPolynomial.X ()) (toStructureSheaf 1) 0
  have e : pullbackSection (fun _ : Unit => (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℚ))
      (structureSheaf ℚ Unit) 0 = 0 := pullbackTmul_zero _ _ 1
  rw [add_zero, e, add_zero, MvPolynomial.aeval_X, structureSheaf_ofPolynomial_smul, mul_one] at h
  exact h

/-- Value: on the plane `𝔸¹ × 𝔸¹` the second coordinate times `1 ⊠ 1` is `1 ⊠ Y`. -/
theorem externalProduct_coordinate :
    (WeylAlgebra.X (.inr 0) : WeylAlgebra ℚ (Fin 1 ⊕ Fin 1)) •
        externalProductSection (structureSheaf ℚ (Fin 1)) (structureSheaf ℚ (Fin 1))
          (id (1 : MvPolynomial (Fin 1) ℚ) : structureSheaf ℚ (Fin 1))
          (id (1 : MvPolynomial (Fin 1) ℚ) : structureSheaf ℚ (Fin 1)) =
      externalProductSection (structureSheaf ℚ (Fin 1)) (structureSheaf ℚ (Fin 1))
        (id (1 : MvPolynomial (Fin 1) ℚ) : structureSheaf ℚ (Fin 1))
        (id (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℚ) : structureSheaf ℚ (Fin 1)) := by
  refine ((externalProduct_generators (structureSheaf ℚ (Fin 1)) (structureSheaf ℚ (Fin 1))
    (toStructureSheaf 1) (toStructureSheaf 1) 0 0).2.2.2).trans ?_
  rw [structureSheaf_X_smul, mul_one]
  rfl

/-- Value: `X - 1` vanishes at the point `1` of the line. -/
theorem vanishingAt_one :
    (id (MvPolynomial.X 0 - 1 : MvPolynomial (Fin 1) ℚ) :
        functions (structureSheaf ℚ (Fin 1))) ∈
      vanishingAt (fun _ => 1) (structureSheaf ℚ (Fin 1)) :=
  (mem_vanishingAt_structureSheaf (fun _ => (1 : ℚ))
    (MvPolynomial.X 0 - 1 : MvPolynomial (Fin 1) ℚ)).2 (by simp)

end Rational

/-- A coordinate acts on the module beneath as that coordinate of the Weyl algebra. -/
theorem functions_coordinate_smul {k : Type u} [CommRing k] {σ : Type}
    (M : ModuleCat.{u} (WeylAlgebra k σ)) (i : σ) (m : functions M) :
    (MvPolynomial.X i : MvPolynomial σ k) • m =
      (show functions M from (WeylAlgebra.X i : WeylAlgebra k σ) • (show M from m)) :=
  (functions_smul_X M i 1 m).1

section Product

open MvPolynomial (rename)

/-- A polynomial in either group of variables, times one in the other, is their tensor product. -/
theorem tensorEquivSum_tmul (p : MvPolynomial σ k) (q : MvPolynomial τ k) :
    MvPolynomial.tensorEquivSum k σ τ k (p ⊗ₜ q) = rename Sum.inl p * rename Sum.inr q := by
  let E := (MvPolynomial.tensorEquivSum k σ τ k).toAlgHom
  have hl : E.comp (Algebra.TensorProduct.includeLeft (S := k)) = rename Sum.inl :=
    MvPolynomial.algHom_ext fun i => by simp [E]
  have hr : E.comp (Algebra.TensorProduct.includeRight) = rename Sum.inr :=
    MvPolynomial.algHom_ext fun i => by simp [E]
  rw [← hl, ← hr]
  show E (p ⊗ₜ q) = E (p ⊗ₜ 1) * E (1 ⊗ₜ q)
  rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

/-- An additive map commuting with the coordinates, the vector fields and the constants commutes
with every differential operator. -/
theorem map_smul_of_X_D {ι : Type} {M N : ModuleCat.{u} (WeylAlgebra k ι)} (f : M →+ N)
    (hC : ∀ (r : k) (m : M), f (algebraMap k (WeylAlgebra k ι) r • m) =
      algebraMap k (WeylAlgebra k ι) r • f m)
    (hX : ∀ i (m : M), f ((WeylAlgebra.X i : WeylAlgebra k ι) • m) =
      (WeylAlgebra.X i : WeylAlgebra k ι) • f m)
    (hD : ∀ i (m : M), f ((WeylAlgebra.D i : WeylAlgebra k ι) • m) =
      (WeylAlgebra.D i : WeylAlgebra k ι) • f m)
    (a : WeylAlgebra k ι) (m : M) : f (a • m) = a • f m := by
  obtain ⟨b, rfl⟩ := RingQuot.mkAlgHom_surjective k (WeylAlgebra.Rel k ι) a
  induction b using FreeAlgebra.induction generalizing m with
  | grade0 r => rw [AlgHom.commutes]; exact hC r m
  | grade1 x =>
    rcases x with i | i
    · exact hX i m
    · exact hD i m
  | mul x y hx hy => rw [map_mul, mul_smul, mul_smul, hx, hy]
  | add x y hx hy => rw [map_add, add_smul, add_smul, map_add, hx, hy]

/-- The constants act on the structure sheaf by scalar multiplication. -/
theorem structureSheaf_algebraMap_smul (r : k) (p : MvPolynomial σ k) :
    algebraMap k (WeylAlgebra k σ) r • toStructureSheaf p = toStructureSheaf (r • p) := by
  rw [structureSheaf_smul, AlgHom.commutes]
  rfl

/-- The external product of the structure sheaves of two affine spaces is the structure sheaf of
their product, `p ⊠ q` going to `p q`. -/
theorem externalProduct_structureSheaf :
    ∃ φ : externalProduct (structureSheaf k σ) (structureSheaf k τ) ≅ structureSheaf k (σ ⊕ τ),
      ∀ (p : MvPolynomial σ k) (q : MvPolynomial τ k),
        φ.hom (externalProductSection (structureSheaf k σ) (structureSheaf k τ)
          (toStructureSheaf p) (toStructureSheaf q)) =
            toStructureSheaf (rename Sum.inl p * rename Sum.inr q) := by
  let : Module k (structureSheaf k σ) := Module.compHom _ (algebraMap k (WeylAlgebra k σ))
  let : Module k (structureSheaf k τ) := Module.compHom _ (algebraMap k (WeylAlgebra k τ))
  have : IsScalarTower k (WeylAlgebra k σ) (structureSheaf k σ) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : IsScalarTower k (WeylAlgebra k τ) (structureSheaf k τ) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let el : structureSheaf k σ ≃ₗ[k] MvPolynomial σ k :=
    { toFun := fun p => p
      invFun := fun p => p
      map_add' := fun _ _ => rfl
      map_smul' := fun r p => structureSheaf_algebraMap_smul r p
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let er : structureSheaf k τ ≃ₗ[k] MvPolynomial τ k :=
    { toFun := fun p => p
      invFun := fun p => p
      map_add' := fun _ _ => rfl
      map_smul' := fun r p => structureSheaf_algebraMap_smul r p
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e : (structureSheaf k σ ⊗[k] structureSheaf k τ) ≃ₗ[k] MvPolynomial (σ ⊕ τ) k :=
    (TensorProduct.congr el er).trans (MvPolynomial.tensorEquivSum k σ τ k).toLinearEquiv
  let f : externalProduct (structureSheaf k σ) (structureSheaf k τ) →+ structureSheaf k (σ ⊕ τ) :=
    { toFun := fun x => toStructureSheaf (e x)
      map_zero' := e.map_zero
      map_add' := e.map_add }
  let s (p : MvPolynomial σ k) (q : MvPolynomial τ k) :=
    externalProductSection (structureSheaf k σ) (structureSheaf k τ)
      (toStructureSheaf p) (toStructureSheaf q)
  have hf : ∀ p q, f (s p q) = toStructureSheaf (rename Sum.inl p * rename Sum.inr q) :=
    fun p q => congrArg toStructureSheaf (tensorEquivSum_tmul p q)
  have key : ∀ a : WeylAlgebra k (σ ⊕ τ), (∀ p q, f (a • s p q) = a • f (s p q)) →
      ∀ x, f (a • x) = a • f x := by
    intro a ha x
    refine DFunLike.congr_fun (?_ : f.comp (DistribSMul.toAddMonoidHom _ a) =
      (DistribSMul.toAddMonoidHom _ a).comp f) x
    refine AddMonoidHom.ext fun y => ?_
    induction (show structureSheaf k σ ⊗[k] structureSheaf k τ from y) using
      TensorProduct.induction_on with
    | zero => exact (map_zero _).trans (map_zero _).symm
    | tmul p q => exact ha p q
    | add u v hu hv =>
      exact (map_add _ _ _).trans ((congrArg₂ (· + ·) hu hv).trans (map_add _ _ _).symm)
  have inl_ne : ∀ (i : σ) (q : MvPolynomial τ k),
      pderiv (Sum.inl i) (rename (Sum.inr : τ → σ ⊕ τ) q) = 0 := fun i q => by
    induction q using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p j hp => simp [hp]
  have inr_ne : ∀ (j : τ) (p : MvPolynomial σ k),
      pderiv (Sum.inr j) (rename (Sum.inl : σ → σ ⊕ τ) p) = 0 := fun j p => by
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => simp [hp]
  have hC : ∀ (r : k) x, f (algebraMap k (WeylAlgebra k (σ ⊕ τ)) r • x) =
      algebraMap k (WeylAlgebra k (σ ⊕ τ)) r • f x := fun r x => by
    rw [show f x = toStructureSheaf (e x) from rfl, structureSheaf_algebraMap_smul]
    refine (congrArg f ?_).trans (congrArg toStructureSheaf (e.map_smul r x))
    show externalAction (structureSheaf k σ) (structureSheaf k τ) (algebraMap k _ r) x =
      r • (show structureSheaf k σ ⊗[k] structureSheaf k τ from x)
    rw [AlgHom.commutes]
    rfl
  have gens : ∀ (p : MvPolynomial σ k) (q : MvPolynomial τ k),
      (∀ i, (WeylAlgebra.X (.inl i) : WeylAlgebra k (σ ⊕ τ)) • s p q =
        s (MvPolynomial.X i * p) q) ∧
      (∀ j, (WeylAlgebra.X (.inr j) : WeylAlgebra k (σ ⊕ τ)) • s p q =
        s p (MvPolynomial.X j * q)) ∧
      (∀ i, (WeylAlgebra.D (.inl i) : WeylAlgebra k (σ ⊕ τ)) • s p q = s (pderiv i p) q) ∧
      ∀ j, (WeylAlgebra.D (.inr j) : WeylAlgebra k (σ ⊕ τ)) • s p q = s p (pderiv j q) := by
    intro p q
    refine ⟨fun i => ?_, fun j => ?_, fun i => ?_, fun j => ?_⟩ <;>
      refine (show externalAction (structureSheaf k σ) (structureSheaf k τ) _
        (toStructureSheaf p ⊗ₜ[k] toStructureSheaf q) = _ from ?_)
    all_goals simp only [externalAction, lift_apply_D, lift_apply_X, Sum.elim_inl, Sum.elim_inr]
    · exact congrArg (· ⊗ₜ[k] toStructureSheaf q) (structureSheaf_X_smul i p)
    · exact congrArg (toStructureSheaf p ⊗ₜ[k] ·) (structureSheaf_X_smul j q)
    · exact congrArg (· ⊗ₜ[k] toStructureSheaf q) (structureSheaf_D_smul i p)
    · exact congrArg (toStructureSheaf p ⊗ₜ[k] ·) (structureSheaf_D_smul j q)
  have hX : ∀ i x, f ((WeylAlgebra.X i : WeylAlgebra k (σ ⊕ τ)) • x) =
      (WeylAlgebra.X i : WeylAlgebra k (σ ⊕ τ)) • f x := fun i => key _ fun p q => by
    rw [hf, structureSheaf_X_smul]
    rcases i with i | j
    · rw [(gens p q).1 i, hf, map_mul, MvPolynomial.rename_X, mul_assoc]
    · rw [(gens p q).2.1 j, hf, map_mul, MvPolynomial.rename_X, mul_left_comm]
  have hD : ∀ i x, f ((WeylAlgebra.D i : WeylAlgebra k (σ ⊕ τ)) • x) =
      (WeylAlgebra.D i : WeylAlgebra k (σ ⊕ τ)) • f x := fun i => key _ fun p q => by
    rw [hf, structureSheaf_D_smul, MvPolynomial.pderiv_mul]
    rcases i with i | j
    · rw [(gens p q).2.2.1 i, hf, inl_ne, mul_zero, add_zero,
        MvPolynomial.pderiv_rename Sum.inl_injective]
    · rw [(gens p q).2.2.2 j, hf, inr_ne, zero_mul, zero_add,
        MvPolynomial.pderiv_rename Sum.inr_injective]
  let g : externalProduct (structureSheaf k σ) (structureSheaf k τ) ⟶ structureSheaf k (σ ⊕ τ) :=
    ModuleCat.ofHom (X := externalProduct (structureSheaf k σ) (structureSheaf k τ))
      (Y := structureSheaf k (σ ⊕ τ))
      { toFun := f
        map_add' := f.map_add
        map_smul' := map_smul_of_X_D f hC hX hD }
  have : IsIso g := (ConcreteCategory.isIso_iff_bijective g).2 e.bijective
  exact ⟨asIso g, hf⟩

end Product

section Vanishing

/-- The ideal of a point is generated by the `X_i - x_i`. -/
theorem ker_eval_eq_span (x : σ → k) :
    RingHom.ker (MvPolynomial.eval x) =
      Ideal.span (Set.range fun i =>
        (MvPolynomial.X i - MvPolynomial.C (x i) : MvPolynomial σ k)) := by
  refine le_antisymm (fun p hp => ?_) (Ideal.span_le.2 ?_)
  · suffices h : ∀ p : MvPolynomial σ k, p - MvPolynomial.C (MvPolynomial.eval x p) ∈
        Ideal.span (Set.range fun i =>
          (MvPolynomial.X i - MvPolynomial.C (x i) : MvPolynomial σ k)) by
      simpa [RingHom.mem_ker.1 hp] using h p
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq =>
      convert Ideal.add_mem _ hp hq using 1
      simp only [map_add]; ring
    | mul_X p i hp =>
      convert Ideal.add_mem _ (Ideal.mul_mem_left _ p
        (Ideal.subset_span (Set.mem_range_self i)))
        (Ideal.mul_mem_left _ (MvPolynomial.C (x i)) hp) using 1
      simp only [map_mul, MvPolynomial.eval_X]; ring
  · rintro _ ⟨i, rfl⟩
    simp

/-- In every D-module the sections vanishing at a point are the sums of multiples of the
`X_i - x_i`. -/
theorem vanishingAt_eq_span (x : σ → k) (M : ModuleCat.{u} (WeylAlgebra k σ)) :
    vanishingAt x M = Submodule.span (MvPolynomial σ k) (Set.range fun z : σ × functions M =>
      (MvPolynomial.X z.1 - MvPolynomial.C (x z.1) : MvPolynomial σ k) • z.2) := by
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · rw [vanishingAt, ker_eval_eq_span, Submodule.smul_le]
    intro r hr m _
    induction hr using Submodule.span_induction with
    | mem r hr => obtain ⟨i, rfl⟩ := hr; exact Submodule.subset_span ⟨(i, m), rfl⟩
    | zero => rw [zero_smul]; exact zero_mem _
    | add a b _ _ ha hb => rw [add_smul]; exact add_mem ha hb
    | smul a b _ hb => rw [smul_assoc]; exact Submodule.smul_mem _ a hb
  · rintro _ ⟨⟨i, m⟩, rfl⟩
    exact Submodule.smul_mem_smul (RingHom.mem_ker.2 (by simp)) Submodule.mem_top

/-- The fibre of the structure sheaf at a point is the ground ring, by evaluation. -/
theorem fibre_structureSheaf (x : σ → k) :
    ∃ e : (functions (structureSheaf k σ) ⧸ vanishingAt x (structureSheaf k σ)) ≃+ k,
      ∀ p, e (Submodule.Quotient.mk (toFunctions (toStructureSheaf p))) =
        MvPolynomial.eval x p := by
  let ev : functions (structureSheaf k σ) →+ k := (MvPolynomial.eval x).toAddMonoidHom
  have hker : ev.ker = (vanishingAt x (structureSheaf k σ)).toAddSubgroup :=
    AddSubgroup.ext fun m => (mem_vanishingAt_structureSheaf x m).symm
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective ev
      fun r => ⟨(MvPolynomial.C r : MvPolynomial σ k), MvPolynomial.eval_C r⟩), fun _ => rfl⟩

/-- A map of D-modules carries sections vanishing at a point to sections vanishing there. -/
theorem vanishingAt_map (x : σ → k) {M N : ModuleCat.{u} (WeylAlgebra k σ)} (f : M ⟶ N)
    (m : functions M) (hm : m ∈ vanishingAt x M) :
    ((ModuleCat.restrictScalars
      (WeylAlgebra.ofPolynomial (R := k) (σ := σ)).toRingHom).map f).hom m ∈ vanishingAt x N := by
  refine Submodule.smul_induction_on hm (fun r hr m _ => ?_) fun a b ha hb => ?_
  · rw [map_smul]
    exact Submodule.smul_mem_smul hr Submodule.mem_top
  · rw [map_add]
    exact add_mem ha hb

/-- On a product of affine spaces `p ⊠ q` vanishes at `(x, y)` exactly when `p(x) q(y) = 0`. -/
theorem mem_vanishingAt_externalProduct_structureSheaf (x : σ ⊕ τ → k) (p : MvPolynomial σ k)
    (q : MvPolynomial τ k) :
    toFunctions (externalProductSection (structureSheaf k σ) (structureSheaf k τ)
        (toStructureSheaf p) (toStructureSheaf q)) ∈
        vanishingAt x (externalProduct (structureSheaf k σ) (structureSheaf k τ)) ↔
      MvPolynomial.eval (x ∘ Sum.inl) p * MvPolynomial.eval (x ∘ Sum.inr) q = 0 := by
  obtain ⟨φ, hφ⟩ := externalProduct_structureSheaf (k := k) (σ := σ) (τ := τ)
  have e : MvPolynomial.eval x (MvPolynomial.rename Sum.inl p * MvPolynomial.rename Sum.inr q) =
      MvPolynomial.eval (x ∘ Sum.inl) p * MvPolynomial.eval (x ∘ Sum.inr) q := by
    rw [map_mul, MvPolynomial.eval_rename, MvPolynomial.eval_rename]
  rw [← e, ← mem_vanishingAt_structureSheaf x]
  constructor <;> intro h
  · rw [← hφ]
    exact vanishingAt_map x φ.hom _ h
  · have h' := vanishingAt_map x φ.inv _ h
    rw [← hφ] at h'
    exact Eq.mp (congrArg (· ∈ vanishingAt x _)
      (congrArg (fun g : externalProduct (structureSheaf k σ) (structureSheaf k τ) ⟶ _ =>
        toFunctions (g.hom _)) φ.hom_inv_id)) h'

end Vanishing

section TransferBimodule

variable [Fintype τ] (F : τ → MvPolynomial σ k)

/-- The map of pullbacks induced by a map of D-modules. -/
def pullbackHomFun {M N : ModuleCat.{u} (WeylAlgebra k τ)} (f : M ⟶ N) :
    pullbackFunctions F M →+ pullbackFunctions F N :=
  letI := (MvPolynomial.aeval (R := k) F).toRingHom.toAlgebra
  (((ModuleCat.restrictScalars
    (WeylAlgebra.ofPolynomial (R := k) (σ := τ)).toRingHom).map f).hom.lTensor
      (MvPolynomial σ k)).toAddMonoidHom

omit [Fintype τ] in
theorem pullbackHomFun_tmul {M N : ModuleCat.{u} (WeylAlgebra k τ)} (f : M ⟶ N)
    (p : MvPolynomial σ k) (m : functions M) :
    pullbackHomFun F f (pullbackTmul F M p m) =
      pullbackTmul F N p (toFunctions (f.hom (show M from m))) :=
  rfl

/-- The map of pullbacks induced by a map of D-modules. -/
def mapPullback {M N : ModuleCat.{u} (WeylAlgebra k τ)} (f : M ⟶ N) :
    pullback F M ⟶ pullback F N :=
  let h : pullback F M →+ pullback F N := pullbackHomFun F f
  have hp : ∀ (q : MvPolynomial σ k) x,
      h (WeylAlgebra.ofPolynomial q • x) = WeylAlgebra.ofPolynomial q • h x := by
    intro q x
    refine (congrArg h (toDModule_ofPolynomial _ q x)).trans
      (Eq.trans ?_ (toDModule_ofPolynomial _ q (h x)).symm)
    suffices e : ∀ z : pullbackFunctions F M,
        pullbackHomFun F f (q • z) = q • pullbackHomFun F f z from e x
    intro z
    induction z using pullback_induction with
    | zero => simp
    | tmul p m => rfl
    | add a b ha hb => simp only [smul_add, map_add, ha, hb]
  have hD : ∀ (i : σ) x, h ((WeylAlgebra.D i : WeylAlgebra k σ) • x) =
      (WeylAlgebra.D i : WeylAlgebra k σ) • h x := by
    intro i x
    refine (congrArg h (toDModule_D _ i x)).trans (Eq.trans ?_ (toDModule_D _ i (h x)).symm)
    suffices e : ∀ z : pullbackFunctions F M, pullbackHomFun F f (pullbackDel F M i z) =
        pullbackDel F N i (pullbackHomFun F f z) from e x
    intro z
    induction z using pullback_induction with
    | zero => simp
    | tmul p m =>
      have hd : ∀ j, toFunctions (f.hom (show M from del M j m)) =
          del N j (toFunctions (f.hom (show M from m))) :=
        fun j => f.hom.map_smul (WeylAlgebra.D j : WeylAlgebra k τ) (show M from m)
      simp only [pullbackDel_tmul, map_add, map_sum, pullbackHomFun_tmul, hd]
    | add a b ha hb => simp only [map_add, ha, hb]
  ModuleCat.ofHom (X := pullback F M) (Y := pullback F N)
    { toFun := h
      map_add' := h.map_add
      map_smul' := map_smul_of_X_D h
        (fun r x => by
          rw [← AlgHom.commutes (WeylAlgebra.ofPolynomial (R := k) (σ := σ))]
          exact hp _ x)
        (fun i x => by
          rw [← WeylAlgebra.ofPolynomial_X]
          exact hp _ x) hD }

/-- Pullback is a functor: a map of D-modules induces one of the pullbacks, `F^* m` going to
`F^* (f m)`. -/
theorem exists_pullback_map {M N : ModuleCat.{u} (WeylAlgebra k τ)} (f : M ⟶ N) :
    ∃ g : pullback F M ⟶ pullback F N,
      (∀ m : M, g.hom (pullbackSection F M m) = pullbackSection F N (f.hom m)) ∧
      ∀ x : pullbackFunctions F M, g.hom (id x : pullback F M) = pullbackHomFun F f x :=
  ⟨mapPullback F f, fun _ => rfl, fun _ => rfl⟩

/-- Pullback is right exact. -/
theorem pullback_right_exact {M N P : ModuleCat.{u} (WeylAlgebra k τ)} (f : M ⟶ N) (g : N ⟶ P)
    (hfg : Function.Exact f.hom g.hom) (hg : Function.Surjective g.hom) :
    Function.Exact (mapPullback F f).hom (mapPullback F g).hom ∧
      Function.Surjective (mapPullback F g).hom := by
  let := (MvPolynomial.aeval (R := k) F).toRingHom.toAlgebra
  exact ⟨lTensor_exact (MvPolynomial σ k) (f := ((ModuleCat.restrictScalars
      (WeylAlgebra.ofPolynomial (R := k) (σ := τ)).toRingHom).map f).hom)
      (g := ((ModuleCat.restrictScalars
      (WeylAlgebra.ofPolynomial (R := k) (σ := τ)).toRingHom).map g).hom) hfg hg,
    LinearMap.lTensor_surjective _ (g := ((ModuleCat.restrictScalars
      (WeylAlgebra.ofPolynomial (R := k) (σ := τ)).toRingHom).map g).hom) hg⟩

/-- The Weyl algebra as a left module over itself. -/
abbrev weylSelf : ModuleCat.{u} (WeylAlgebra k τ) :=
  ModuleCat.of (WeylAlgebra k τ) (WeylAlgebra k τ)

/-- The left linear map `v ↦ v • m` from the Weyl algebra. -/
abbrev smulSection {M : ModuleCat.{u} (WeylAlgebra k τ)} (m : M) : weylSelf (k := k) (τ := τ) ⟶ M :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton _ M m)

/-- The pullback is the tensor product over `D_Y` with the transfer bimodule `F^* D_Y`: a biadditive
map on `F^* D_Y` and `M`, balanced for the right action, comes from exactly one map on `F^* M`. -/
theorem pullback_transferBimodule (M : ModuleCat.{u} (WeylAlgebra k τ)) {A : Type u}
    [AddCommGroup A] (β : pullback F (weylSelf (k := k) (τ := τ)) →+ M →+ A)
    (hβ : ∀ (w : WeylAlgebra k τ) x (m : M),
      β ((mapPullback F (smulSection (M := weylSelf (k := k) (τ := τ)) w)).hom x) m =
        β x (w • m)) :
    ∃! h : pullback F M →+ A, ∀ x (m : M), h ((mapPullback F (smulSection m)).hom x) = β x m := by
  suffices key : ∀ β : pullbackFunctions F (weylSelf (k := k) (τ := τ)) →+ M →+ A,
      (∀ (w : WeylAlgebra k τ) x (m : M),
        β (pullbackHomFun F (smulSection (M := weylSelf (k := k) (τ := τ)) w) x) m = β x (w • m)) →
      ∃! h : pullbackFunctions F M →+ A,
        ∀ x (m : M), h (pullbackHomFun F (smulSection m) x) = β x m from key β hβ
  clear hβ β
  intro β hβ
  let := (MvPolynomial.aeval (R := k) F).toRingHom.toAlgebra
  let unit : functions (weylSelf (k := k) (τ := τ)) := (1 : WeylAlgebra k τ)
  let b : MvPolynomial σ k →+ functions M →+ A :=
    { toFun := fun p => β (pullbackTmul F _ p unit)
      map_zero' := by rw [zero_pullbackTmul, map_zero]; rfl
      map_add' := fun p q => by rw [add_pullbackTmul, map_add]; rfl }
  have hb : ∀ (q : MvPolynomial τ k) (p : MvPolynomial σ k) (m : functions M),
      b (MvPolynomial.aeval F q * p) m = b p (q • m) := fun q p m => by
    refine Eq.trans ?_ (hβ (WeylAlgebra.ofPolynomial q) (pullbackTmul F _ p unit) (show M from m))
    show β _ (show M from m) = _
    rw [pullbackHomFun_tmul]
    refine congrArg (fun t => β t (show M from m)) ((pullbackTmul_smul F _ p q unit).symm.trans ?_)
    exact congrArg (pullbackTmul F _ p)
      ((mul_one (WeylAlgebra.ofPolynomial q)).trans (one_mul _).symm)
  let h : pullbackFunctions F M →+ A := TensorProduct.liftAddHom b hb
  have hh : ∀ p m, h (pullbackTmul F M p m) = β (pullbackTmul F _ p unit) (show M from m) :=
    fun _ _ => rfl
  refine ⟨h, fun x m => ?_, fun h' hh' => AddMonoidHom.ext fun y => ?_⟩
  · induction x using pullback_induction with
    | zero => simp
    | tmul p w =>
      rw [pullbackHomFun_tmul, hh]
      refine (hβ (show WeylAlgebra k τ from w) (pullbackTmul F _ p unit) m).symm.trans ?_
      rw [pullbackHomFun_tmul]
      exact congrArg (fun t => β (pullbackTmul F _ p t) m)
        (show (1 : WeylAlgebra k τ) * (show WeylAlgebra k τ from w) = w from one_mul _)
    | add a c ha hc => rw [map_add, map_add, ha, hc, map_add]; rfl
  · induction y using pullback_induction with
    | zero => simp
    | tmul p m =>
      rw [hh, ← hh' (pullbackTmul F _ p unit) (show M from m), pullbackHomFun_tmul]
      exact congrArg (fun t => h' (pullbackTmul F M p t))
        (one_smul (WeylAlgebra k τ) (show M from m)).symm
    | add a c ha hc => rw [map_add, map_add, ha, hc]

end TransferBimodule

section Universal

open FurtherNotions.LanglandsTests

variable [Fintype τ] (F : τ → MvPolynomial σ k)

/-- The universal property of the pullback: an additive map `f` from `M` to a D-module on the source
that turns functions into their composites with `F` and satisfies the chain rule
`∂_i (f m) = ∑_j (∂_i F_j) f (∂_j m)` comes from exactly one map of D-modules on `F^* M`. -/
theorem pullback_universal {M : ModuleCat.{u} (WeylAlgebra k τ)}
    {N : ModuleCat.{u} (WeylAlgebra k σ)} (f : M →+ N)
    (hO : ∀ (q : MvPolynomial τ k) (m : M), f (WeylAlgebra.ofPolynomial q • m) =
      WeylAlgebra.ofPolynomial (MvPolynomial.aeval F q) • f m)
    (hD : ∀ (i : σ) (m : M), (WeylAlgebra.D i : WeylAlgebra k σ) • f m =
      ∑ j, WeylAlgebra.ofPolynomial (pderiv i (F j)) •
        f ((WeylAlgebra.D j : WeylAlgebra k τ) • m)) :
    ∃! g : pullback F M ⟶ N, ∀ m : M, g.hom (pullbackSection F M m) = f m :=
  existsUnique_pullback_hom F f hO hD

/-- The pullback along a composite of polynomial maps is the composite of the pullbacks. -/
theorem pullback_comp {υ : Type} [Fintype υ] (G : υ → MvPolynomial τ k)
    (M : ModuleCat.{u} (WeylAlgebra k υ)) :
    ∃ e : pullback (fun l => MvPolynomial.aeval F (G l)) M ≅ pullback F (pullback G M),
      ∀ m : M, e.hom.hom (pullbackSection _ M m) =
        pullbackSection F (pullback G M) (pullbackSection G M m) :=
  exists_pullback_comp_iso F G M

/-- The pullback to a point is the fibre there. -/
theorem pullback_point [IsEmpty σ] (y : τ → k) (M : ModuleCat.{u} (WeylAlgebra k τ)) :
    Function.Surjective (pullbackSection (fun j => (MvPolynomial.C (y j) : MvPolynomial σ k)) M) ∧
      ∀ m : M, pullbackSection (fun j => (MvPolynomial.C (y j) : MvPolynomial σ k)) M m = 0 ↔
        toFunctions m ∈ vanishingAt y M :=
  pullbackSection_point M y

omit [Fintype τ] in
/-- The pullback along the projection of a product to the first factor is the external product with
the structure sheaf of the second: the inverse image of `m` is `m ⊠ 1`. -/
theorem pullback_projection [Fintype σ] (M : ModuleCat.{u} (WeylAlgebra k σ)) :
    ∃ e : pullback (fun i : σ => (MvPolynomial.X (.inl i) : MvPolynomial (σ ⊕ τ) k)) M ≅
        externalProduct M (structureSheaf k τ),
      ∀ m : M, e.hom.hom (pullbackSection _ M m) =
        externalProductSection M (structureSheaf k τ) m (toStructureSheaf 1) :=
  exists_pullback_projection_iso M

omit [Fintype τ] in
/-- The universal property of the external product: a biadditive map `f` from `M` and `N` to a
D-module on the product, which commutes with the constants and with the coordinates and derivations
of each factor, comes from exactly one map of D-modules on `M ⊠ N`. -/
theorem externalProduct_universal {M : ModuleCat.{u} (WeylAlgebra k σ)}
    {N : ModuleCat.{u} (WeylAlgebra k τ)} {Q : ModuleCat.{u} (WeylAlgebra k (σ ⊕ τ))}
    (f : M →+ N →+ Q)
    (hk : ∀ (c : k) m n, f (algebraMap k (WeylAlgebra k σ) c • m) n =
        algebraMap k (WeylAlgebra k (σ ⊕ τ)) c • f m n ∧
      f m (algebraMap k (WeylAlgebra k τ) c • n) =
        algebraMap k (WeylAlgebra k (σ ⊕ τ)) c • f m n)
    (hM : ∀ i m n, f ((WeylAlgebra.X i : WeylAlgebra k σ) • m) n =
        (WeylAlgebra.X (.inl i) : WeylAlgebra k (σ ⊕ τ)) • f m n ∧
      f ((WeylAlgebra.D i : WeylAlgebra k σ) • m) n =
        (WeylAlgebra.D (.inl i) : WeylAlgebra k (σ ⊕ τ)) • f m n)
    (hN : ∀ j m n, f m ((WeylAlgebra.X j : WeylAlgebra k τ) • n) =
        (WeylAlgebra.X (.inr j) : WeylAlgebra k (σ ⊕ τ)) • f m n ∧
      f m ((WeylAlgebra.D j : WeylAlgebra k τ) • n) =
        (WeylAlgebra.D (.inr j) : WeylAlgebra k (σ ⊕ τ)) • f m n) :
    ∃! g : externalProduct M N ⟶ Q, ∀ m n, g.hom (externalProductSection M N m n) = f m n := by
  refine existsUnique_externalProduct_hom f (fun a => ?_) fun b => ?_
  · induction a using operator_induction with
    | const c => exact fun m n => by rw [AlgHom.commutes, (hk c m n).1]
    | X i => exact fun m n => by rw [operatorInclusion_X]; exact (hM i m n).1
    | D i => exact fun m n => by rw [operatorInclusion_D]; exact (hM i m n).2
    | mul a b ha hb => exact fun m n => by rw [mul_smul, ha, hb, map_mul, mul_smul]
    | add a b ha hb =>
      exact fun m n => by rw [add_smul, map_add, AddMonoidHom.add_apply, ha, hb, map_add, add_smul]
  · induction b using operator_induction with
    | const c => exact fun m n => by rw [AlgHom.commutes, (hk c m n).2]
    | X j => exact fun m n => by rw [operatorInclusion_X]; exact (hN j m n).1
    | D j => exact fun m n => by rw [operatorInclusion_D]; exact (hN j m n).2
    | mul a b ha hb => exact fun m n => by rw [mul_smul, ha, hb, map_mul, mul_smul]
    | add a b ha hb => exact fun m n => by rw [add_smul, map_add, ha, hb, map_add, add_smul]

omit [Fintype τ] in
/-- The external product of the rings of differential operators of two affine spaces is that of
their product, free on `1 ⊠ 1`. -/
theorem externalProduct_weylAlgebra :
    Function.Bijective fun a : WeylAlgebra k (σ ⊕ τ) =>
      a • externalProductSection (weylSelf (k := k) (τ := σ)) (weylSelf (k := k) (τ := τ))
        (1 : WeylAlgebra k σ) (1 : WeylAlgebra k τ) :=
  bijective_smul_one_externalProduct

end Universal

end AffineDModule

end
