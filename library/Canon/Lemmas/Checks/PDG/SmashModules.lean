/-
p-DG modules are the graded modules over the smash product.
-/
import Canon.Lemmas.Checks.PDG.SmashProduct
import Canon.Lemmas.PDG.Derived.Split
import Mathlib.CategoryTheory.Equivalence

/-!
# p-DG modules as graded modules over the smash product

The category `PDG.Mod A` of p-DG modules over a p-DG algebra `A` is equivalent to the category of
graded left modules over the smash product `A_∂`: the element `a ⊗ ∂ⁱ` acts as `m ↦ a ∂ⁱ m`.
-/

noncomputable section

open CategoryTheory TensorProduct PDG

namespace Checks.PComplexHopf

universe u

variable {k : Type u} [CommRing k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ}

/-- A graded left module over the smash product `A_∂`. -/
structure SmashMod (A : Alg k p δ) where
  /-- The underlying type. -/
  carrier : Type u
  /-- The addition. -/
  [isAddCommGroup : AddCommGroup carrier]
  /-- The action of the smash product. -/
  [isModule : Module (Smash A) carrier]
  /-- The action of the ground ring. -/
  [isModuleBase : Module k carrier]
  [isScalarTower : IsScalarTower k (Smash A) carrier]
  /-- The pieces of the grading. -/
  grading : ℤ → Submodule k carrier
  /-- The module is the direct sum of its pieces. -/
  isInternal : DirectSum.IsInternal grading
  /-- Degrees add under the action. -/
  smul_mem : ∀ ⦃i j : ℤ⦄ ⦃x : Smash A⦄ ⦃m : carrier⦄,
    x ∈ Smash.grading A i → m ∈ grading j → x • m ∈ grading (i + j)

variable {A : Alg k p δ}

instance (M : SmashMod A) : AddCommGroup M.carrier := M.isAddCommGroup

instance (M : SmashMod A) : Module (Smash A) M.carrier := M.isModule

instance (M : SmashMod A) : Module k M.carrier := M.isModuleBase

instance (M : SmashMod A) : IsScalarTower k (Smash A) M.carrier := M.isScalarTower

/-- A morphism of graded modules: a linear map of degree zero. -/
@[ext]
structure SmashMod.Hom (M N : SmashMod A) where
  /-- The linear map. -/
  toLinearMap : M.carrier →ₗ[Smash A] N.carrier
  /-- It has degree zero. -/
  map_mem : ∀ i, ∀ m ∈ M.grading i, toLinearMap m ∈ N.grading i

instance : Category (SmashMod A) where
  Hom := SmashMod.Hom
  id M := ⟨LinearMap.id, fun _ _ h => h⟩
  comp f g := ⟨g.toLinearMap.comp f.toLinearMap, fun i m h => g.map_mem i _ (f.map_mem i m h)⟩

/-- The action of `A_∂` on a p-DG module. -/
def action (M : Mod A) : Smash A →ₐ[k] Module.End k M.carrier :=
  AlgHom.ofLinearMap (joint (Algebra.lsmul k k M.carrier) (lift M.d M.pow_eq_zero))
    (by
      change joint (Algebra.lsmul k k M.carrier) (lift M.d M.pow_eq_zero) (1 ⊗ₜ 1) = 1
      rw [joint_tmul, map_one, map_one, one_mul])
    fun x y => Smash.joint_mul (fun a => LinearMap.ext fun m => by
      rw [lift_del]
      exact M.leibniz a m) x y

/-- The element `a ⊗ ∂ⁱ` acts as `a ∂ⁱ`. -/
theorem action_mk_pow (M : Mod A) (a : A.carrier) (i : ℕ) (m : M.carrier) :
    action M (Smash.mk a (del k p ^ i)) m = a • (M.d ^ i) m := by
  change joint (Algebra.lsmul k k M.carrier) (lift M.d M.pow_eq_zero) (a ⊗ₜ _) m = _
  rw [joint_tmul, map_pow, lift_del]
  rfl

/-- A p-DG module as a graded module over `A_∂`. -/
def toSmash (M : Mod A) : SmashMod A :=
  letI : Module (Smash A) M.carrier := Module.compHom _ (action M).toRingHom
  haveI : IsScalarTower k (Smash A) M.carrier := ⟨fun r x m => by
    show action M (r • x) m = r • action M x m
    rw [map_smul]; rfl⟩
  { carrier := M.carrier
    grading := M.grading
    isInternal := M.isInternal
    smul_mem := fun i j x m hx hm => Smash.grading_le
      (W := (M.grading (i + j)).comap ((LinearMap.applyₗ m).comp (action M).toLinearMap))
      (fun l a ha s hs => by
        change action M (Smash.mk a (del k p ^ s)) m ∈ M.grading (i + j)
        rw [action_mk_pow]
        have := M.smul_mem ha (M.pow_mem s hm)
        rwa [add_comm j, ← add_assoc, hs] at this) hx }

/-- Morphisms of p-DG modules are linear over `A_∂`. -/
theorem map_action {M N : Mod A} (f : M ⟶ N) (x : Smash A) (m : M.carrier) :
    f.toLinearMap (action M x m) = action N x (f.toLinearMap m) := by
  induction x using Smash.induction_on with
  | hmk a i => rw [action_mk_pow, action_mk_pow, map_smul, Mod.Hom.map_pow]
  | hadd x y hx hy =>
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, hx, hy]

/-- p-DG modules as graded modules over `A_∂`, as a functor. -/
def smashFunctor (A : Alg k p δ) : Mod A ⥤ SmashMod A where
  obj := toSmash
  map f :=
    { toLinearMap :=
        { toFun := f.toLinearMap
          map_add' := f.toLinearMap.map_add
          map_smul' := map_action f }
      map_mem := f.map_mem }

instance : (smashFunctor A).Faithful where
  map_injective {M N _ _} h := Mod.hom_ext fun m =>
    congrArg (fun u : toSmash M ⟶ toSmash N => u.toLinearMap m) h

instance : (smashFunctor A).Full where
  map_surjective {M N} g := by
    let u : M.carrier → N.carrier := g.toLinearMap
    have hu : ∀ x (m : M.carrier), u (action M x m) = action N x (u m) := g.toLinearMap.map_smul
    have hA : ∀ (a : A.carrier) (m : M.carrier), u (a • m) = a • u m := fun a m => by
      have := hu (Smash.mk a (del k p ^ 0)) m
      rwa [action_mk_pow, action_mk_pow] at this
    have hd : ∀ m : M.carrier, u (M.d m) = N.d (u m) := fun m => by
      have := hu (Smash.mk 1 (del k p ^ 1)) m
      rwa [action_mk_pow, action_mk_pow, one_smul, one_smul, pow_one, pow_one] at this
    exact ⟨{ toLinearMap := { toFun := u, map_add' := g.toLinearMap.map_add, map_smul' := hA }
             map_mem := g.map_mem
             map_d := hd }, rfl⟩

/-- The p-DG module on a graded module over `A_∂`. -/
def ofSmash (W : SmashMod A) : Mod A :=
  letI : Module A.carrier W.carrier := Module.compHom _ (Smash.ofAlg (A := A)).toRingHom
  haveI : IsScalarTower k A.carrier W.carrier := ⟨fun r a w => by
    show Smash.ofAlg (A := A) (r • a) • w = r • Smash.ofAlg (A := A) a • w
    rw [map_smul, smul_assoc]⟩
  { carrier := W.carrier
    grading := W.grading
    d := Algebra.lsmul k k W.carrier (Smash.ofHopf (del k p))
    isInternal := W.isInternal
    smul_mem := fun i j a w ha hw => by
      have := W.smul_mem (Smash.mk_pow_mem (k := k) (p := p) ha 0) hw
      rwa [Smash.mk_pow, pow_zero, mul_one, Nat.cast_zero, zero_mul, add_zero] at this
    map_mem := fun i w hw => by
      have := W.smul_mem (Smash.mk_pow_mem (k := k) (p := p) A.isPDGAlgebra.graded.one_mem 1) hw
      rwa [Smash.mk_pow, map_one, one_mul, pow_one, Nat.cast_one, one_mul, zero_add,
        add_comm] at this
    leibniz := fun a w => by
      show Smash.ofHopf (A := A) (del k p) • Smash.ofAlg a • w =
        Smash.ofAlg (A.d a) • w + Smash.ofAlg a • Smash.ofHopf (A := A) (del k p) • w
      rw [smul_smul, smul_smul, ← add_smul, add_comm]
      exact congrArg (· • w) (Smash.rules.2.2.2.2 a)
    pow_eq_zero := by
      rw [← map_pow, ← map_pow, del_pow_self, map_zero, map_zero] }

/-- The action of `A_∂` on the p-DG module of a graded module is the given one. -/
theorem action_ofSmash (W : SmashMod A) (x : Smash A) (w : W.carrier) :
    action (ofSmash W) x w = (x • w : W.carrier) := by
  induction x using Smash.induction_on with
  | hmk a i =>
    refine (action_mk_pow (ofSmash W) a i w).trans ?_
    rw [Smash.mk_pow, mul_smul]
    refine congrArg (fun v : W.carrier => Smash.ofAlg a • v) ?_
    change (Algebra.lsmul k k W.carrier (Smash.ofHopf (A := A) (del k p)) ^ i) w = _
    rw [← map_pow]
    rfl
  | hadd x y hx hy =>
    rw [map_add, add_smul, ← hx, ← hy]
    rfl

instance : (smashFunctor A).EssSurj where
  mem_essImage W := ⟨ofSmash W, ⟨
    { hom := ⟨⟨⟨fun w => w, fun _ _ => rfl⟩, action_ofSmash W⟩, fun _ _ hw => hw⟩
      inv := ⟨⟨⟨fun w => w, fun _ _ => rfl⟩, fun x w => (action_ofSmash W x w).symm⟩,
        fun _ _ hw => hw⟩
      hom_inv_id := rfl
      inv_hom_id := rfl }⟩⟩

/-- **The category of p-DG modules over `A` is equivalent to that of graded left modules over the
smash product `A_∂`.** -/
theorem isEquivalence_smashFunctor : (smashFunctor A).IsEquivalence where

end Checks.PComplexHopf
