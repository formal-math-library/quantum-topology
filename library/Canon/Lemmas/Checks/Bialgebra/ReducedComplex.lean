import Canon.Lemmas.SharedLemmasB.ShortComplexHomology
import Canon.RingTheory.Bialgebra.ExtAlgebra
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.RingTheory.SimpleModule.InjectiveProjective

/-!
# The reduced complex computes the cohomology of an augmented algebra

Let `A` be an algebra over a field `κ` with an augmentation `ε`, and `A⁺` its augmentation ideal.
In every degree `n` the space `Ext^n_A(κ, κ)` is the cohomology of the reduced complex
`Hom_κ((A⁺)^n, κ)`, whose differential multiplies neighbouring variables with alternating signs.
For a bialgebra with its counit these are the parts of the cohomology algebra.

An `A`-module `N` embeds in the injective module `Hom_κ(A, N)`, and the quotient is
`Hom_κ(A⁺, N)` with a twisted action, the shift of `N`.  The elements of the `n`-th shift of the
trivial module are the cochains of degree `n`, and `A⁺` acts on them through the differential, so
the cocycles are the invariant elements.

## Main results

* `Checks.ReducedComplex.nonempty_homology_equiv`: the cohomology of the reduced complex is
  `Ext^n_A(κ, κ)`.
* `Checks.ReducedComplex.exists_cohomologyAlgebra_equiv`: the cohomology algebra of a bialgebra is
  the cohomology of the reduced complex, degree by degree.
-/

open CategoryTheory Abelian

open scoped ModuleCat

universe u

noncomputable section

namespace Checks.ReducedComplex

variable {κ : Type u} [Field κ] {A : Type u} [Ring A] [Algebra κ A] (ε : A →ₐ[κ] κ)
  (N : ModuleCat.{u} A)

variable (κ) in
/-- The linear maps from `A` to `N`, on which `A` acts by right multiplication of the argument. -/
def Coinduced : Type u := A →ₗ[κ] N

instance : AddCommGroup (Coinduced κ N) := inferInstanceAs (AddCommGroup (A →ₗ[κ] N))

instance : Module A (Coinduced κ N) where
  smul a f := (show A →ₗ[κ] N from f) ∘ₗ LinearMap.mulRight κ a
  one_smul f := LinearMap.ext fun x => congrArg (show A →ₗ[κ] N from f) (mul_one x)
  mul_smul a b f := LinearMap.ext fun x =>
    congrArg (show A →ₗ[κ] N from f) (mul_assoc x a b).symm
  smul_zero a := rfl
  smul_add a f g := rfl
  add_smul a b f := LinearMap.ext fun x => by
    change (show A →ₗ[κ] N from f) (x * (a + b)) = (show A →ₗ[κ] N from f) (x * a) +
      (show A →ₗ[κ] N from f) (x * b)
    rw [mul_add, map_add]
  zero_smul f := LinearMap.ext fun x => by
    change (show A →ₗ[κ] N from f) (x * 0) = 0
    rw [mul_zero, map_zero]

/-- Right multiplication on the augmentation ideal. -/
def mulR (a : A) : ε.augmentationIdeal →ₗ[κ] ε.augmentationIdeal :=
  (LinearMap.mulRight κ a).restrict fun x hx => by
    rw [AlgHom.mem_augmentationIdeal] at hx ⊢
    rw [LinearMap.mulRight_apply, map_mul, hx, zero_mul]

/-- The linear maps from the augmentation ideal to `N`, as a module over `A`: the quotient of the
coinduced module by `N`. -/
def Shift : Type u := ε.augmentationIdeal →ₗ[κ] N

instance : AddCommGroup (Shift ε N) :=
  inferInstanceAs (AddCommGroup (ε.augmentationIdeal →ₗ[κ] N))

/-- The action of `A`. -/
def shiftSMul (a : A) (φ : ε.augmentationIdeal →ₗ[κ] N) : ε.augmentationIdeal →ₗ[κ] N :=
  φ ∘ₗ mulR ε a -
    ((LinearMap.toSpanSingleton A N (φ (ε.augmentationProj a))).restrictScalars κ) ∘ₗ
      ε.augmentationIdeal.subtype

/-- The value at `x` of the twisted action of `a` on `φ` is `φ (x a) - x φ (a - ε a)`. -/
theorem shiftSMul_apply (a : A) (φ : ε.augmentationIdeal →ₗ[κ] N) (x : ε.augmentationIdeal) :
    shiftSMul ε N a φ x = φ (mulR ε a x) - (x : A) • φ (ε.augmentationProj a) := rfl

/-- Right multiplication by a product is the multiplication by its first factor, then by its second.
-/
theorem mulR_mul (a b : A) (x : ε.augmentationIdeal) :
    mulR ε (a * b) x = mulR ε b (mulR ε a x) := Subtype.ext (mul_assoc (x : A) a b).symm

/-- The projection onto the augmentation ideal takes `a` to `a - ε a`. -/
theorem coe_augmentationProj (a : A) : (ε.augmentationProj a : A) = a - algebraMap κ A (ε a) := rfl

/-- The projection of a product `a b` is the projection of `a` times `b`, plus `ε a` times the
projection of `b`. -/
theorem augmentationProj_mul (a b : A) : ε.augmentationProj (a * b) =
    mulR ε b (ε.augmentationProj a) + ε a • ε.augmentationProj b := by
  refine Subtype.ext ?_
  change a * b - algebraMap κ A (ε (a * b)) = (a - algebraMap κ A (ε a)) * b +
    ε a • (b - algebraMap κ A (ε b))
  rw [Algebra.smul_def, map_mul, map_mul, sub_mul, mul_sub, sub_add_sub_cancel]

/-- The projection onto the augmentation ideal fixes the elements of the ideal. -/
theorem augmentationProj_of_mem (x : ε.augmentationIdeal) : ε.augmentationProj (x : A) = x := by
  refine Subtype.ext ?_
  rw [coe_augmentationProj, (ε.mem_augmentationIdeal).1 x.2, map_zero, sub_zero]

section Action

variable (a b : A) (φ ψ : ε.augmentationIdeal →ₗ[κ] N)

/-- The unit acts on the shift as the identity. -/
theorem one_shiftSMul : shiftSMul ε N 1 φ = φ := LinearMap.ext fun x => by
  have h1 : ε.augmentationProj 1 = 0 := Subtype.ext (by
    rw [coe_augmentationProj, map_one, map_one, sub_self]; rfl)
  have h2 : mulR ε 1 x = x := Subtype.ext (mul_one (x : A))
  rw [shiftSMul_apply, h1, h2, map_zero, smul_zero, sub_zero]

/-- A product acts on the shift as its second factor followed by its first. -/
theorem mul_shiftSMul : shiftSMul ε N (a * b) φ = shiftSMul ε N a (shiftSMul ε N b φ) :=
  LinearMap.ext fun x => by
    have h (n : N) : (x : A) • ε a • n = ((x : A) * algebraMap κ A (ε a)) • n := by
      rw [mul_smul, algebraMap_smul]
    have h' : ((mulR ε a x : ε.augmentationIdeal) : A) = x * a := rfl
    simp only [shiftSMul_apply, mulR_mul, augmentationProj_mul, map_add, map_smul, smul_add,
      smul_sub, coe_augmentationProj, smul_smul, h, h', sub_smul]
    abel

/-- Zero acts on the shift as zero. -/
theorem zero_shiftSMul : shiftSMul ε N 0 φ = 0 := LinearMap.ext fun x => by
  have h : mulR ε 0 x = 0 := Subtype.ext (mul_zero (x : A))
  rw [shiftSMul_apply, h, map_zero, map_zero, map_zero, smul_zero, sub_zero]
  rfl

/-- The twisted action is additive in the element of the algebra. -/
theorem add_shiftSMul : shiftSMul ε N (a + b) φ = shiftSMul ε N a φ + shiftSMul ε N b φ :=
  LinearMap.ext fun x => by
    have h : mulR ε (a + b) x = mulR ε a x + mulR ε b x := Subtype.ext (mul_add (x : A) a b)
    simp only [shiftSMul_apply, h, map_add, smul_add, LinearMap.add_apply]
    abel

/-- The twisted action takes the zero map to itself. -/
theorem shiftSMul_zero : shiftSMul ε N a 0 = 0 := LinearMap.ext fun x => by
  simp [shiftSMul_apply]

/-- The twisted action is additive in the linear map. -/
theorem shiftSMul_add : shiftSMul ε N a (φ + ψ) = shiftSMul ε N a φ + shiftSMul ε N a ψ :=
  LinearMap.ext fun x => by
    simp only [shiftSMul_apply, smul_add, LinearMap.add_apply]
    abel

end Action

instance : Module A (Shift ε N) where
  smul := shiftSMul ε N
  one_smul := one_shiftSMul ε N
  mul_smul := mul_shiftSMul ε N
  smul_zero := shiftSMul_zero ε N
  smul_add := shiftSMul_add ε N
  add_smul := add_shiftSMul ε N
  zero_smul := zero_shiftSMul ε N

/-- The embedding of `N` in the coinduced module. -/
def toCoinduced : N →ₗ[A] Coinduced κ N where
  toFun n := (LinearMap.toSpanSingleton A N n).restrictScalars κ
  map_add' m n := LinearMap.ext fun a => smul_add a m n
  map_smul' b n := LinearMap.ext fun a => smul_smul a b n

/-- The projection on the underlying linear maps. -/
def toShiftFun (f : A →ₗ[κ] N) : ε.augmentationIdeal →ₗ[κ] N :=
  f ∘ₗ ε.augmentationIdeal.subtype -
    ((LinearMap.toSpanSingleton A N (f 1)).restrictScalars κ) ∘ₗ ε.augmentationIdeal.subtype

/-- The projection takes `f` to the map with value `f x - x f 1` at `x`. -/
theorem toShiftFun_apply (f : A →ₗ[κ] N) (x : ε.augmentationIdeal) :
    toShiftFun ε N f x = f x - (x : A) • f 1 := rfl

/-- The projection on the underlying linear maps is additive. -/
theorem toShiftFun_add (f g : A →ₗ[κ] N) :
    toShiftFun ε N (f + g) = toShiftFun ε N f + toShiftFun ε N g := LinearMap.ext fun x => by
  simp only [toShiftFun_apply, LinearMap.add_apply, smul_add]
  abel

/-- The projection takes the action on the coinduced module to the twisted action. -/
theorem toShiftFun_comp_mulRight (b : A) (f : A →ₗ[κ] N) :
    toShiftFun ε N (f ∘ₗ LinearMap.mulRight κ b) = shiftSMul ε N b (toShiftFun ε N f) :=
  LinearMap.ext fun x => by
    have h (n : N) : (x : A) • ε b • n = ((x : A) * algebraMap κ A (ε b)) • n := by
      rw [mul_smul, algebraMap_smul]
    have h' : ((mulR ε b x : ε.augmentationIdeal) : A) = x * b := rfl
    have h'' : f (algebraMap κ A (ε b)) = ε b • f 1 := by
      rw [Algebra.algebraMap_eq_smul_one, map_smul]
    simp only [shiftSMul_apply, toShiftFun_apply, h', LinearMap.comp_apply,
      LinearMap.mulRight_apply, coe_augmentationProj, map_sub, h'', smul_sub, one_mul, sub_smul,
      smul_smul, h]
    abel

/-- The projection of the coinduced module, with kernel `N`. -/
def toShift : Coinduced κ N →ₗ[A] Shift ε N where
  toFun := toShiftFun ε N
  map_add' := toShiftFun_add ε N
  map_smul' := toShiftFun_comp_mulRight ε N

/-- The elements of the coinduced module with projection zero are those that come from `N`. -/
theorem exact_toShift : Function.Exact (toCoinduced (κ := κ) N) (toShift ε N) := fun f => by
  refine ⟨fun h => ?_, ?_⟩
  · have key (g : A →ₗ[κ] N) (hg : toShiftFun ε N g = 0) :
        (LinearMap.toSpanSingleton A N (g 1)).restrictScalars κ = g := LinearMap.ext fun a => by
      have h1 := LinearMap.congr_fun hg (ε.augmentationProj a)
      have h2 : g (algebraMap κ A (ε a)) = algebraMap κ A (ε a) • g 1 := by
        rw [Algebra.algebraMap_eq_smul_one, map_smul, smul_assoc, one_smul]
      rw [toShiftFun_apply, coe_augmentationProj, map_sub, h2, sub_smul, sub_sub_sub_cancel_right,
        LinearMap.zero_apply, sub_eq_zero] at h1
      exact h1.symm
    exact ⟨(show A →ₗ[κ] N from f) 1, key f h⟩
  · rintro ⟨n, rfl⟩
    refine LinearMap.ext fun x => ?_
    change (x : A) • n - (x : A) • (1 : A) • n = 0
    rw [one_smul, sub_self]

/-- The coinduced module projects onto the shift. -/
theorem toShift_surjective : Function.Surjective (toShift ε N) := by
  have key (φ : ε.augmentationIdeal →ₗ[κ] N) : toShiftFun ε N (φ ∘ₗ ε.augmentationProj) = φ :=
    LinearMap.ext fun x => by
      have h1 : ε.augmentationProj 1 = 0 := Subtype.ext (by
        rw [coe_augmentationProj, map_one, map_one, sub_self]; rfl)
      rw [toShiftFun_apply, LinearMap.comp_apply, LinearMap.comp_apply, h1, map_zero, smul_zero,
        sub_zero, augmentationProj_of_mem]
  exact fun φ => ⟨_, key φ⟩

/-- The module `N` embeds in the coinduced module. -/
theorem toCoinduced_injective : Function.Injective (toCoinduced (κ := κ) N) := fun m n h => by
  have h1 : (1 : A) • m = (1 : A) • n := LinearMap.congr_fun (show
    (LinearMap.toSpanSingleton A N m).restrictScalars κ =
      (LinearMap.toSpanSingleton A N n).restrictScalars κ from h) 1
  rwa [one_smul, one_smul] at h1

/-- The coinduced module is Mathlib's coextension of scalars of the vector space `N`. -/
def coinducedIso : (ModuleCat.coextendScalars (algebraMap κ A)).obj
    ((ModuleCat.restrictScalars (algebraMap κ A)).obj N) ≅ ModuleCat.of A (Coinduced κ N) :=
  LinearEquiv.toModuleIso
  { toFun g := (show A →ₗ[κ] N from
      { toFun a := ModuleCat.CoextendScalars.equiv _ _ g a
        map_add' := (ModuleCat.CoextendScalars.equiv _ _ g).map_add
        map_smul' c a := (congrArg (ModuleCat.CoextendScalars.equiv _ _ g)
          (Algebra.smul_def c a)).trans ((ModuleCat.CoextendScalars.equiv _ _ g).map_smul c a) })
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
    invFun f := (ModuleCat.CoextendScalars.equiv _ _).symm
      { toFun a := (show A →ₗ[κ] N from f) a
        map_add' := (show A →ₗ[κ] N from f).map_add
        map_smul' c a := (congrArg (show A →ₗ[κ] N from f)
          (Algebra.smul_def c (show A from a)).symm).trans
            ((show A →ₗ[κ] N from f).map_smul c a) } }

/-- The coinduced module is injective: coextension of scalars preserves injective modules. -/
instance : Injective (ModuleCat.of A (Coinduced κ N)) :=
  let V := (ModuleCat.restrictScalars (algebraMap κ A)).obj N
  have := Module.injective_of_isSemisimpleRing κ V
  have : Injective V := Module.injective_object_of_injective_module κ V
  Injective.of_iso (coinducedIso N) ((ModuleCat.restrictCoextendScalarsAdj _).map_injective _ this)

section Extensions

/-- The shift of a module, as an object. -/
def shift : ModuleCat.{u} A :=
  ModuleCat.of A (Shift ε N)

/-- The sequence `N → Hom(A, N) → Hom(A⁺, N)`. -/
def coinducedSequence : ShortComplex (ModuleCat.{u} A) :=
  .mk (X₁ := N) (X₂ := ModuleCat.of A (Coinduced κ N)) (X₃ := shift ε N)
    (ModuleCat.ofHom (toCoinduced N)) (ModuleCat.ofHom (toShift ε N))
    (ModuleCat.hom_ext (LinearMap.ext fun n => (exact_toShift ε N _).2 ⟨n, rfl⟩))

/-- The sequence `N → Hom(A, N) → Hom(A⁺, N)` is short exact. -/
theorem shortExact_coinducedSequence : (coinducedSequence ε N).ShortExact :=
  ModuleCat.shortComplex_shortExact _ (exact_toShift ε N) (toCoinduced_injective N)
    (toShift_surjective ε N)

instance : Injective (coinducedSequence ε N).X₂ :=
  inferInstanceAs (Injective (ModuleCat.of A (Coinduced κ N)))

variable (X : ModuleCat.{u} A) (j : ℕ)

/-- The connecting map. -/
def connecting : Ext.{u} X (shift ε N) j →ₗ[κ] Ext.{u} X N (j + 1) :=
  (shortExact_coinducedSequence ε N).extClass.postcompOfLinear κ X rfl

/-- The connecting map is surjective in all degrees. -/
theorem connecting_surjective : Function.Surjective (connecting ε N X j) := fun y =>
  Ext.covariant_sequence_exact₁ X (shortExact_coinducedSequence ε N) y
    (Ext.eq_zero_of_injective _) rfl

/-- The connecting map is injective in positive degrees. -/
theorem connecting_injective : Function.Injective (connecting ε N X (j + 1)) :=
  (injective_iff_map_eq_zero _).2 fun x hx => by
    obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₃ X (shortExact_coinducedSequence ε N) x rfl hx
    rw [Ext.eq_zero_of_injective y, Ext.zero_comp]
    rfl

end Extensions

/-- A cochain as a map of its last variable. -/
abbrev lastVar (n : ℕ) :
    ε.CobarCochain (n + 1) ≃ₗ[κ] (ε.augmentationIdeal →ₗ[κ] ε.CobarCochain n) :=
  MultilinearMap.curryMidLinearEquiv κ (fun _ : Fin (n + 1) => ε.augmentationIdeal) κ (Fin.last n)

variable {n : ℕ}

/-- The map of the last variable at `x` is the cochain with `x` in the last place. -/
theorem lastVar_apply (f : ε.CobarCochain (n + 1)) (x : ε.augmentationIdeal)
    (v : Fin n → ε.augmentationIdeal) : lastVar ε n f x v = f (Fin.snoc v x) := by
  rw [← Fin.insertNth_last']
  rfl

/-- The `k`-th face of a cochain multiplies the variables `k` and `k + 1`. -/
theorem cobarFace_apply (k : Fin n) (f : ε.CobarCochain n) (a : Fin (n + 1) → ε.augmentationIdeal) :
    ε.cobarFace k f a = f (Function.update (k.castSucc.removeNth a) k
      (ε.augmentationIdealMul (a k.castSucc) (a k.succ))) := by
  change f (fun j => Function.update (fun _ => LinearMap.id) k
    (ε.augmentationIdealMul (a k.castSucc)) j (k.castSucc.removeNth a j)) = _
  congr 1
  funext j
  rcases eq_or_ne j k with rfl | h
  · simp [Fin.removeNth_apply]
  · simp [h]

/-- The last face of a cochain multiplies the last two variables. -/
theorem cobarFace_last (f : ε.CobarCochain (n + 1)) (v : Fin n → ε.augmentationIdeal)
    (x b : ε.augmentationIdeal) :
    ε.cobarFace (Fin.last n) f (Fin.snoc (Fin.snoc v x) b : Fin (n + 2) → ε.augmentationIdeal) =
      f (Fin.snoc v (ε.augmentationIdealMul x b)) := by
  rw [cobarFace_apply]
  congr 1
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · rw [Function.update_self, Fin.snoc_castSucc, Fin.snoc_last, Fin.succ_last, Fin.snoc_last,
      Fin.snoc_last]
  · rw [Function.update_of_ne (Fin.castSucc_lt_last i).ne, Fin.removeNth_apply,
      Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.2 (Fin.castSucc_lt_last i)),
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]

/-- The other faces of a cochain are the faces of the cochain with its last variable fixed. -/
theorem cobarFace_castSucc (k : Fin n) (f : ε.CobarCochain (n + 1))
    (a : Fin (n + 1) → ε.augmentationIdeal) (b : ε.augmentationIdeal) :
    ε.cobarFace k.castSucc f (Fin.snoc a b : Fin (n + 2) → ε.augmentationIdeal) =
      ε.cobarFace k (lastVar ε n f b) a := by
  rw [cobarFace_apply, cobarFace_apply, lastVar_apply]
  congr 1
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · rw [Function.update_of_ne (Fin.castSucc_lt_last k).ne', Fin.removeNth_apply,
      Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.2 (Fin.le_last _)),
      Fin.succ_last, Fin.snoc_last, Fin.snoc_last]
  · rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
    rcases eq_or_ne i k with rfl | h
    · rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne h, Function.update_of_ne ((Fin.castSucc_injective _).ne h),
        Fin.removeNth_apply, Fin.removeNth_apply, Fin.castSucc_succAbove_castSucc,
        Fin.snoc_castSucc]

/-- The differential of a cochain with its last variable fixed is the differential of the cochain
with that variable fixed, plus the term that multiplies the last two variables. -/
theorem lastVar_cobarDifferential (f : ε.CobarCochain (n + 1)) (b x : ε.augmentationIdeal) :
    lastVar ε n (lastVar ε (n + 1) (ε.cobarDifferential (n + 1) f) b) x =
      (-1 : κ) ^ n • lastVar ε n f (ε.augmentationIdealMul x b) +
        lastVar ε n (ε.cobarDifferential n (lastVar ε n f b)) x := by
  refine MultilinearMap.ext fun v => ?_
  rw [lastVar_apply, lastVar_apply, AlgHom.cobarDifferential, Fin.sum_univ_castSucc]
  simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    add_apply, sum_apply, smul_apply, cobarFace_castSucc, cobarFace_last, lastVar_apply,
    AlgHom.cobarDifferential, Fin.val_castSucc, Fin.val_last]
  rw [add_comm]

/-- The trivial module is the field as a vector space. -/
def augmentationModuleEquiv : ε.augmentationModule ≃ₗ[κ] κ where
  toFun c := c
  invFun c := c
  map_add' _ _ := rfl
  map_smul' r c := congrArg (fun t : κ => t * (show κ from c)) (ε.commutes r)

/-- The augmentation ideal acts on the trivial module as zero. -/
theorem augmentationIdeal_smul (b : ε.augmentationIdeal) (c : ε.augmentationModule) :
    (b : A) • c = 0 := by
  refine (show (b : A) • c = (ε b * (show κ from c) : κ) from rfl).trans ?_
  rw [(ε.mem_augmentationIdeal).1 b.2, zero_mul]
  rfl

/-- The scalars of the field act on the shift as on linear maps. -/
theorem algebraMap_shiftSMul (r : κ) (φ : ε.augmentationIdeal →ₗ[κ] N) :
    shiftSMul ε N (algebraMap κ A r) φ = r • φ := LinearMap.ext fun x => by
  have h1 : mulR ε (algebraMap κ A r) x = r • x :=
    Subtype.ext ((Algebra.commutes r (x : A)).symm.trans (Algebra.smul_def r (x : A)).symm)
  have h2 : ε.augmentationProj (algebraMap κ A r) = 0 := Subtype.ext (by
    rw [coe_augmentationProj, ε.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
    rfl)
  rw [shiftSMul_apply, h1, h2, map_zero, smul_zero, sub_zero, map_smul, LinearMap.smul_apply]

/-- The shift of a module consists of linear maps, with their structure of a vector space. -/
def shiftEquiv : shift ε N ≃ₗ[κ] (ε.augmentationIdeal →ₗ[κ] N) where
  toFun φ := φ
  invFun φ := φ
  map_add' _ _ := rfl
  map_smul' r φ := algebraMap_shiftSMul ε N r φ

section Invariants

variable (M : ModuleCat.{u} A)

/-- The elements of a module killed by the augmentation ideal. -/
def invariants : Submodule κ M where
  carrier := {m | ∀ b : ε.augmentationIdeal, (b : A) • m = 0}
  zero_mem' b := smul_zero _
  add_mem' hm hn b := by rw [smul_add, hm b, hn b, add_zero]
  smul_mem' r m hm b := by rw [smul_comm, hm b, smul_zero]

/-- The algebra acts through its augmentation on the elements killed by the augmentation ideal. -/
theorem smul_of_mem_invariants {m : M} (hm : m ∈ invariants ε M) (a : A) : a • m = ε a • m := by
  have h := hm (ε.augmentationProj a)
  rwa [coe_augmentationProj, sub_smul, sub_eq_zero, algebraMap_smul] at h

/-- The map of the trivial module with a given value at `1`. -/
def ofInvariant (m : invariants ε M) : ε.augmentationModule →ₗ[A] M where
  toFun c := augmentationModuleEquiv ε c • (m : M)
  map_add' c d := by rw [map_add, add_smul]
  map_smul' a c := by
    rw [RingHom.id_apply, smul_comm, smul_of_mem_invariants ε M m.2, smul_smul, mul_comm]
    rfl

/-- The map of the trivial module with a given value at `1`, as a morphism. -/
def homOfInvariant : invariants ε M →ₗ[κ] (ε.augmentationModule ⟶ M) where
  toFun m := ConcreteCategory.ofHom (C := ModuleCat.{u} A) (ofInvariant ε M m)
  map_add' _ _ := ModuleCat.hom_ext (LinearMap.ext fun _ => smul_add _ _ _)
  map_smul' _ _ := ModuleCat.hom_ext (LinearMap.ext fun _ => smul_comm _ _ _)

/-- The map with value `m` at `1` takes a scalar to this multiple of `m`. -/
theorem homOfInvariant_apply (m : invariants ε M) (c : ε.augmentationModule) :
    (homOfInvariant ε M m).hom c = augmentationModuleEquiv ε c • (m : M) := rfl

/-- The values of a map of the trivial module are killed by the augmentation ideal. -/
theorem apply_mem_invariants (f : ε.augmentationModule ⟶ M) (c : ε.augmentationModule) :
    f.hom c ∈ invariants ε M := fun b => by
  rw [← map_smul, augmentationIdeal_smul, map_zero]

/-- The maps of the trivial module to `M` are the elements of `M` killed by the augmentation ideal.
-/
theorem homOfInvariant_bijective : Function.Bijective (homOfInvariant ε M) := by
  refine ⟨fun m m' h => Subtype.ext ?_, fun f => ?_⟩
  · have h1 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h)
      ((augmentationModuleEquiv ε).symm 1)
    rwa [homOfInvariant_apply, homOfInvariant_apply, LinearEquiv.apply_symm_apply, one_smul,
      one_smul] at h1
  refine ⟨⟨f.hom ((augmentationModuleEquiv ε).symm 1), apply_mem_invariants ε M f _⟩,
    ModuleCat.hom_ext (LinearMap.ext fun c => ?_)⟩
  rw [homOfInvariant_apply, ← algebraMap_smul A, ← map_smul, algebraMap_smul, ← map_smul,
    smul_eq_mul, mul_one, LinearEquiv.symm_apply_apply]

end Invariants

section Compatible

variable {N}

/-- Under the identification of the elements of a module with the cochains of degree `n`, the
augmentation ideal acts through the differential. -/
def IsCompatible (e : N ≃ₗ[κ] ε.CobarCochain n) : Prop :=
  ∀ (b : ε.augmentationIdeal) (y : N),
    e ((b : A) • y) = (-1 : κ) ^ (n + 1) • lastVar ε n (ε.cobarDifferential n (e y)) b

/-- The trivial module is the space of cochains of degree zero, with the action given by the
differential. -/
theorem exists_isCompatible_zero :
    ∃ e : ε.augmentationModule ≃ₗ[κ] ε.CobarCochain 0, IsCompatible ε e := by
  refine ⟨(augmentationModuleEquiv ε).trans (MultilinearMap.constLinearEquivOfIsEmpty
      (R := κ) (S := κ) (M₁ := fun _ : Fin 0 => ε.augmentationIdeal) (M₂ := κ)), fun b y => ?_⟩
  rw [augmentationIdeal_smul, map_zero, AlgHom.cobarDifferential, Fin.sum_univ_zero,
    LinearMap.zero_apply, map_zero, LinearMap.zero_apply, smul_zero]

/-- The elements of the shift, as cochains. -/
def shiftCochainEquiv (e : N ≃ₗ[κ] ε.CobarCochain n) : shift ε N ≃ₗ[κ] ε.CobarCochain (n + 1) :=
  (shiftEquiv ε N).trans (e.congrRight.trans (lastVar ε n).symm)

variable {ε} {e : N ≃ₗ[κ] ε.CobarCochain n}

/-- If the augmentation ideal acts on a module through the differential, it does so on its shift. -/
theorem IsCompatible.shift (he : IsCompatible ε e) : IsCompatible ε (shiftCochainEquiv ε e) := by
  have key (b : ε.augmentationIdeal) (φ : ε.augmentationIdeal →ₗ[κ] N) :
      e.toLinearMap ∘ₗ shiftSMul ε N b φ =
        lastVar ε n ((-1 : κ) ^ (n + 2) • lastVar ε (n + 1) (ε.cobarDifferential (n + 1)
          ((lastVar ε n).symm (e.toLinearMap ∘ₗ φ))) b) := LinearMap.ext fun x => by
    have h1 : mulR ε b x = ε.augmentationIdealMul x b := rfl
    have h2 : (-1 : κ) ^ (n + 2) * (-1) ^ n = 1 := by
      rw [← pow_add, show n + 2 + n = 2 * (n + 1) by ring, pow_mul, neg_one_sq, one_pow]
    rw [map_smul, LinearMap.smul_apply, lastVar_cobarDifferential, LinearEquiv.apply_symm_apply,
      LinearMap.comp_apply, LinearMap.comp_apply, shiftSMul_apply, augmentationProj_of_mem,
      smul_add, smul_smul, h2, one_smul, LinearEquiv.coe_coe, map_sub, he, h1, sub_eq_add_neg,
      pow_succ (-1 : κ) (n + 1), mul_neg_one, neg_smul]
    rfl
  exact fun b y => (lastVar ε n).injective
    (((lastVar ε n).apply_symm_apply _).trans (key b (shiftEquiv ε N y)))

/-- An element is killed by the augmentation ideal exactly if its cochain is a cocycle. -/
theorem IsCompatible.mem_invariants_iff (he : IsCompatible ε e) {y : N} :
    y ∈ invariants ε N ↔ ε.cobarDifferential n (e y) = 0 := by
  refine ⟨fun h => (lastVar ε n).injective (LinearMap.ext fun b => ?_), fun h b => ?_⟩
  · have h1 := he b y
    rw [h b, map_zero, eq_comm,
      smul_eq_zero_iff_right (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))] at h1
    rw [h1, map_zero, LinearMap.zero_apply]
  · refine e.injective ?_
    rw [he, h, map_zero, LinearMap.zero_apply, smul_zero, map_zero]

/-- The image in the shift of a linear map that vanishes on the augmentation ideal is a
coboundary. -/
theorem IsCompatible.apply_toShiftFun (he : IsCompatible ε e) (f : A →ₗ[κ] N)
    (hf : ∀ x : ε.augmentationIdeal, f x = 0) :
    (lastVar ε n).symm (e.toLinearMap ∘ₗ toShiftFun ε N f) =
      (-1 : κ) ^ n • ε.cobarDifferential n (e (f 1)) := by
  have h (z : ε.CobarCochain n) : -((-1 : κ) ^ (n + 1) • z) = (-1 : κ) ^ n • z := by
    refine MultilinearMap.ext fun v => ?_
    simp [pow_succ]
  refine (lastVar ε n).injective (LinearMap.ext fun x => ?_)
  rw [LinearEquiv.apply_symm_apply, LinearMap.comp_apply, toShiftFun_apply, hf, zero_sub,
    LinearEquiv.coe_coe, map_neg, he, map_smul, LinearMap.smul_apply]
  exact h _

/-- The invariant elements of the shift that lift to invariant elements of the coinduced module
are the coboundaries. -/
theorem IsCompatible.exists_toShift_eq_iff (he : IsCompatible ε e) (φ : Shift ε N) :
    (∃ f : A →ₗ[κ] N, (∀ x : ε.augmentationIdeal, f x = 0) ∧ toShiftFun ε N f = φ) ↔
      shiftCochainEquiv ε e φ ∈ LinearMap.range (ε.cobarDifferential n) := by
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨(-1 : κ) ^ n • e (f 1), (map_smul _ _ _).trans (he.apply_toShiftFun f hf).symm⟩
  · rintro ⟨c, hc⟩
    let f : A →ₗ[κ] N := LinearMap.toSpanSingleton κ N ((-1 : κ) ^ n • e.symm c) ∘ₗ ε.toLinearMap
    have hf (x : ε.augmentationIdeal) : f x = 0 := by
      change ε x • ((-1 : κ) ^ n • e.symm c) = 0
      rw [(ε.mem_augmentationIdeal).1 x.2, zero_smul]
    have hf1 : f 1 = (-1 : κ) ^ n • e.symm c := by
      change ε 1 • ((-1 : κ) ^ n • e.symm c) = _
      rw [map_one, one_smul]
    refine ⟨f, hf, (shiftCochainEquiv ε e).injective ?_⟩
    refine (he.apply_toShiftFun f hf).trans (Eq.trans ?_ hc)
    rw [hf1, map_smul, map_smul, smul_smul, ← pow_add, LinearEquiv.apply_symm_apply,
      Even.neg_one_pow ⟨n, rfl⟩, one_smul]

/-- The square of the differential is zero. -/
theorem IsCompatible.cobarDifferential_comp (he : IsCompatible ε e) (c : ε.CobarCochain n) :
    ε.cobarDifferential (n + 1) (ε.cobarDifferential n c) = 0 := by
  obtain ⟨f, hf, hfc⟩ := (he.exists_toShift_eq_iff
    (shiftEquiv ε N ((shiftCochainEquiv ε e).symm (ε.cobarDifferential n c)))).2
      ⟨c, ((shiftCochainEquiv ε e).apply_symm_apply _).symm⟩
  have hf' (b : ε.augmentationIdeal) : (b : A) • (show Coinduced κ N from f) = 0 :=
    LinearMap.ext fun a => hf ⟨a * b, (RingHom.ker ε).mul_mem_left a b.2⟩
  have h : (shiftCochainEquiv ε e).symm (ε.cobarDifferential n c) ∈
      invariants ε (Checks.ReducedComplex.shift ε N) := fun b => by
    refine (congrArg (fun φ : Shift ε N => (b : A) • φ) hfc.symm).trans ?_
    exact ((toShift ε N).map_smul b f).symm.trans ((congrArg _ (hf' b)).trans (map_zero _))
  rw [he.shift.mem_invariants_iff, LinearEquiv.apply_symm_apply] at h
  exact h

/-- The extension of the trivial module given by an invariant element of the shift is zero exactly
if the cochain of this element is a coboundary. -/
theorem IsCompatible.connecting_eq_zero_iff (he : IsCompatible ε e)
    (y : invariants ε (Checks.ReducedComplex.shift ε N)) :
    connecting ε N ε.augmentationModule 0 (Ext.mk₀ (homOfInvariant ε _ y)) = 0 ↔
      shiftCochainEquiv ε e y ∈ LinearMap.range (ε.cobarDifferential n) := by
  refine Iff.trans ?_ (he.exists_toShift_eq_iff (shiftEquiv ε N y))
  let c := (augmentationModuleEquiv ε).symm 1
  have hy : (homOfInvariant ε _ y).hom c = y := by
    rw [homOfInvariant_apply, LinearEquiv.apply_symm_apply, one_smul]
  constructor
  · intro h
    obtain ⟨x, hx⟩ := Ext.covariant_sequence_exact₃ _ (shortExact_coinducedSequence ε N) _ rfl h
    obtain ⟨ψ, rfl⟩ := (Ext.mk₀_bijective _ _).2 x
    rw [Ext.mk₀_comp_mk₀] at hx
    have h1 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom ((Ext.mk₀_bijective _ _).1 hx)) c
    refine ⟨ψ.hom c, fun x => ?_, h1.trans hy⟩
    have h2 := apply_mem_invariants ε (ModuleCat.of A (Coinduced κ N)) ψ c x
    refine Eq.trans (congrArg (show A →ₗ[κ] N from ψ.hom c) (one_mul (x : A)).symm) ?_
    exact LinearMap.congr_fun (show (show A →ₗ[κ] N from ψ.hom c) ∘ₗ LinearMap.mulRight κ x = 0
      from h2) 1
  · rintro ⟨f, hf, hfy⟩
    have hf' (b : ε.augmentationIdeal) (a : A) : f (a * b) = 0 :=
      hf ⟨a * b, (RingHom.ker ε).mul_mem_left a b.2⟩
    obtain ⟨g, hg⟩ : ∃ g : ε.augmentationModule ⟶ (coinducedSequence ε N).X₂,
        g ≫ (coinducedSequence ε N).g = homOfInvariant ε _ y := by
      let m : invariants ε (ModuleCat.of A (Coinduced κ N)) :=
        ⟨(show Coinduced κ N from f), fun b => LinearMap.ext (hf' b)⟩
      refine ⟨homOfInvariant ε _ m, ModuleCat.hom_ext (LinearMap.ext fun c => ?_)⟩
      refine (map_smul (toShift ε N) (algebraMap κ A (augmentationModuleEquiv ε c)) m.1).trans ?_
      exact congrArg (algebraMap κ A (augmentationModuleEquiv ε c) • ·) hfy
    rw [← hg]
    change (Ext.mk₀ (g ≫ (coinducedSequence ε N).g)).comp
      (shortExact_coinducedSequence ε N).extClass rfl = 0
    rw [← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero,
      ShortComplex.ShortExact.comp_extClass, Ext.comp_zero]

end Compatible

/-- In each degree `n` there is a module whose elements are the cochains of degree `n` and whose
extensions by the trivial module are those of the trivial module, `n` degrees higher. -/
theorem exists_isCompatible (n : ℕ) :
    ∃ (N : ModuleCat.{u} A) (e : N ≃ₗ[κ] ε.CobarCochain n), IsCompatible ε e ∧
      ∀ j m : ℕ, m = n + j + 1 →
        Nonempty (Ext.{u} ε.augmentationModule N (j + 1) ≃ₗ[κ] ε.AugmentedExt m) := by
  induction n with
  | zero =>
    obtain ⟨e, he⟩ := exists_isCompatible_zero ε
    refine ⟨_, e, he, ?_⟩
    rintro j m rfl
    rw [Nat.zero_add]
    exact ⟨.refl _ _⟩
  | succ n ih =>
    obtain ⟨N, e, he, h⟩ := ih
    refine ⟨_, _, he.shift, ?_⟩
    rintro j m rfl
    obtain ⟨E⟩ := h (j + 1) (n + 1 + j + 1) (by omega)
    exact ⟨(LinearEquiv.ofBijective (connecting ε N ε.augmentationModule (j + 1))
      ⟨connecting_injective ε N _ j, connecting_surjective ε N _ (j + 1)⟩).trans E⟩

/-- Cocycles of degree `n + 1` give classes of degree `n + 1`, all of them, and the coboundaries
give zero. -/
theorem exists_classOfCocycle (n : ℕ) :
    ∃ F : LinearMap.ker (ε.cobarDifferential (n + 1)) →ₗ[κ] ε.AugmentedExt (n + 1),
      Function.Surjective F ∧
        ∀ c, F c = 0 ↔ (c : ε.CobarCochain (n + 1)) ∈ LinearMap.range (ε.cobarDifferential n) := by
  obtain ⟨N, e, he, h⟩ := exists_isCompatible ε n
  obtain ⟨E⟩ := h 0 (n + 1) rfl
  let e' := shiftCochainEquiv ε e
  let inv : LinearMap.ker (ε.cobarDifferential (n + 1)) →ₗ[κ] invariants ε (shift ε N) :=
    e'.symm.toLinearMap.restrict fun c hc => he.shift.mem_invariants_iff.2 (by
      rw [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
      exact hc)
  refine ⟨E.toLinearMap ∘ₗ connecting ε N ε.augmentationModule 0 ∘ₗ
    (Ext.linearEquiv₀ (R := κ)).symm.toLinearMap ∘ₗ homOfInvariant ε (shift ε N) ∘ₗ inv, ?_, ?_⟩
  · have hinv : Function.Surjective inv := fun y => by
      refine ⟨⟨e' y, he.shift.mem_invariants_iff.1 y.2⟩, Subtype.ext (e'.symm_apply_apply _)⟩
    exact E.surjective.comp ((connecting_surjective ε N _ 0).comp
      ((Ext.linearEquiv₀ (R := κ)).symm.surjective.comp
        ((homOfInvariant_bijective ε (shift ε N)).2.comp hinv)))
  · intro c
    refine (map_eq_zero_iff E E.injective).trans ((he.connecting_eq_zero_iff (inv c)).trans ?_)
    rw [show shiftCochainEquiv ε e (inv c : shift ε N) = c from e'.apply_symm_apply _]

/-- The square of the differential of the reduced complex is zero. -/
theorem cobarDifferential_comp_cobarDifferential (n : ℕ) :
    ε.cobarDifferential (n + 1) ∘ₗ ε.cobarDifferential n = 0 := by
  obtain ⟨N, e, he, -⟩ := exists_isCompatible ε n
  exact LinearMap.ext he.cobarDifferential_comp

/-- The reduced complex `Hom((A⁺)^n, κ)`. -/
def reducedComplex : CochainComplex (ModuleCat.{u} κ) ℕ :=
  CochainComplex.of (fun n => ModuleCat.of κ (ε.CobarCochain n))
    (fun n => ModuleCat.ofHom (ε.cobarDifferential n))
    fun n => ModuleCat.hom_ext (cobarDifferential_comp_cobarDifferential ε n)

/-- The differential of the reduced complex is that of the cochains. -/
theorem reducedComplex_d (n : ℕ) :
    (reducedComplex ε).d n (n + 1) = ModuleCat.ofHom (ε.cobarDifferential n) :=
  CochainComplex.of_d (fun n => ModuleCat.of κ (ε.CobarCochain n))
    (fun n => ModuleCat.ofHom (ε.cobarDifferential n)) n

/-- In degree zero all classes come from the constant cochains. -/
theorem exists_classOfCocycle_zero :
    ∃ F : LinearMap.ker (ε.cobarDifferential 0) →ₗ[κ] ε.AugmentedExt 0, Function.Bijective F := by
  obtain ⟨e, -⟩ := exists_isCompatible_zero ε
  let inv : LinearMap.ker (ε.cobarDifferential 0) →ₗ[κ] invariants ε ε.augmentationModule :=
    e.symm.toLinearMap.restrict fun c _ b => augmentationIdeal_smul ε b _
  have hinv : Function.Bijective inv := by
    refine ⟨fun c d h => Subtype.ext (e.symm.injective (congrArg Subtype.val h)), fun y => ?_⟩
    refine ⟨⟨e y, ?_⟩, Subtype.ext (e.symm_apply_apply _)⟩
    rw [LinearMap.mem_ker, AlgHom.cobarDifferential, Fin.sum_univ_zero, LinearMap.zero_apply]
  exact ⟨(Ext.linearEquiv₀ (R := κ)).symm.toLinearMap ∘ₗ
    homOfInvariant ε ε.augmentationModule ∘ₗ inv,
    (Ext.linearEquiv₀ (R := κ)).symm.bijective.comp ((homOfInvariant_bijective ε _).comp hinv)⟩

/-- **`Ext^n(κ, κ)` is the cohomology of the reduced complex** in every degree `n`. -/
theorem nonempty_homology_equiv (n : ℕ) :
    Nonempty ((reducedComplex ε).homology n ≃ₗ[κ] ε.AugmentedExt n) := by
  have hd (m : ℕ) : ((reducedComplex ε).d m (m + 1)).hom = ε.cobarDifferential m :=
    congrArg ModuleCat.Hom.hom (reducedComplex_d ε m)
  obtain - | n := n
  · have key (f : ε.CobarCochain 0 →ₗ[κ] ε.CobarCochain 0)
        (g : ε.CobarCochain 0 →ₗ[κ] ε.CobarCochain 1) (hf : f = 0)
        (hg : g = ε.cobarDifferential 0) :
        ∃ F : LinearMap.ker g →ₗ[κ] ε.AugmentedExt 0, Function.Surjective F ∧
          ∀ c, F c = 0 ↔ (c : ε.CobarCochain 0) ∈ LinearMap.range f := by
      subst hf hg
      obtain ⟨F, hF⟩ := exists_classOfCocycle_zero ε
      refine ⟨F, hF.2, fun c => ?_⟩
      rw [map_eq_zero_iff F hF.1, LinearMap.range_zero, Submodule.mem_bot, Submodule.coe_eq_zero]
    obtain ⟨F, hF, h⟩ := key ((reducedComplex ε).d 0 0).hom _
      (congrArg ModuleCat.Hom.hom ((reducedComplex ε).shape 0 0 (by simp))) (hd 0)
    obtain ⟨E⟩ := SharedLemmasB.ShortComplexHomology.nonempty_linearEquiv
      ((reducedComplex ε).sc' 0 0 1) F hF h
    exact ⟨(ShortComplex.homologyMapIso ((reducedComplex ε).isoSc' 0 0 1
      CochainComplex.prev_nat_zero (CochainComplex.next ℕ 0))).toLinearEquiv.trans E⟩
  · have key (f : ε.CobarCochain n →ₗ[κ] ε.CobarCochain (n + 1))
        (g : ε.CobarCochain (n + 1) →ₗ[κ] ε.CobarCochain (n + 2))
        (hf : f = ε.cobarDifferential n) (hg : g = ε.cobarDifferential (n + 1)) :
        ∃ F : LinearMap.ker g →ₗ[κ] ε.AugmentedExt (n + 1), Function.Surjective F ∧
          ∀ c, F c = 0 ↔ (c : ε.CobarCochain (n + 1)) ∈ LinearMap.range f := by
      subst hf hg
      exact exists_classOfCocycle ε n
    obtain ⟨F, hF, h⟩ := key _ _ (hd n) (hd (n + 1))
    obtain ⟨E⟩ := SharedLemmasB.ShortComplexHomology.nonempty_linearEquiv
      ((reducedComplex ε).sc' n (n + 1) (n + 2)) F hF h
    exact ⟨(ShortComplex.homologyMapIso ((reducedComplex ε).isoSc' n (n + 1) (n + 2)
      (CochainComplex.prev_nat_succ n) (CochainComplex.next ℕ (n + 1)))).toLinearEquiv.trans E⟩

open DirectSum in
/-- **The cohomology algebra of a bialgebra is the cohomology of the reduced complex**, degree by
degree. -/
theorem exists_cohomologyAlgebra_equiv (k H : Type u) [Field k] [Ring H] [Bialgebra k H] :
    ∃ E : Bialgebra.CohomologyAlgebra k H ≃ₗ[k]
        ⨁ n : ℕ, (reducedComplex (Bialgebra.counitAlgHom k H)).homology n,
      ∀ (n : ℕ) (a : (Bialgebra.counitAlgHom k H).AugmentedExt n), ∃ b,
        E (ExtAlgebra.of n a) = DirectSum.of
          (fun n => ((reducedComplex (Bialgebra.counitAlgHom k H)).homology n : Type u)) n b := by
  let e (n : ℕ) := (nonempty_homology_equiv (Bialgebra.counitAlgHom k H) n).some
  refine ⟨DFinsupp.mapRange.linearEquiv fun n => (e n).symm, fun n a => ⟨(e n).symm a, ?_⟩⟩
  exact DFinsupp.mapRange_single (hf := fun i => map_zero (e i).symm)

end Checks.ReducedComplex
