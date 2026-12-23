import Canon.Lemmas.CategoryTheory.Monoidal.LatticeFunctor.Family
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-!
# Integer powers of an invertible object

An object `L` of a monoidal category with a two-sided tensor inverse has coherent integer powers.
We build them from a tower `x n ⊗ L ≅ x (n + 1)`: multiplication `x a ⊗ x b ≅ x (a + b)` is the
only family of isomorphisms compatible with the tower, and associativity follows because tensoring
with `L` is faithful.

* `CategoryTheory.InvertibleTower.ofInverse`: the tower of a two-sided inverse.
* `CategoryTheory.InvertibleTower.mulFamily`: the powers, with `L` in degree one (`InvertibleTower.oneIso`).
-/

open CategoryTheory MonoidalCategory

universe v u

namespace CategoryTheory

/-- A family over the integers defined from its value at zero by invertible steps. -/
def intRecEquiv {P : ℤ → Sort*} (z : P 0) (e : ∀ n, P n ≃ P (n + 1)) : ∀ n, P n
  | Int.ofNat 0 => z
  | Int.ofNat (n + 1) => e (Int.ofNat n) (intRecEquiv z e (Int.ofNat n))
  | Int.negSucc 0 => (e (Int.negSucc 0)).symm z
  | Int.negSucc (n + 1) => (e (Int.negSucc (n + 1))).symm (intRecEquiv z e (Int.negSucc n))
termination_by n => n.natAbs
decreasing_by all_goals simp [Int.natAbs]

@[simp]
theorem intRecEquiv_zero {P : ℤ → Sort*} (z : P 0) (e : ∀ n, P n ≃ P (n + 1)) :
    intRecEquiv z e 0 = z := by
  show intRecEquiv z e (Int.ofNat 0) = z
  rw [intRecEquiv]

theorem intRecEquiv_succ {P : ℤ → Sort*} (z : P 0) (e : ∀ n, P n ≃ P (n + 1)) :
    ∀ n, intRecEquiv z e (n + 1) = e n (intRecEquiv z e n)
  | Int.ofNat n => by
    show intRecEquiv z e (Int.ofNat (n + 1)) = _
    rw [intRecEquiv]
  | Int.negSucc 0 => by
    show intRecEquiv z e (Int.ofNat 0) = _
    rw [intRecEquiv, intRecEquiv, Equiv.apply_symm_apply]
  | Int.negSucc (n + 1) => by
    show intRecEquiv z e (Int.negSucc n) = _
    conv_rhs => rw [intRecEquiv]
    rw [Equiv.apply_symm_apply]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {L : C}

/-- Objects indexed by the integers, each obtained from the previous one by tensoring with `L`. -/
structure InvertibleTower (L : C) where
  /-- The object at an integer. -/
  obj : ℤ → C
  /-- The object at zero is the unit. -/
  zeroIso : 𝟙_ C ≅ obj 0
  /-- The step. -/
  succIso : ∀ n, obj n ⊗ L ≅ obj (n + 1)

namespace InvertibleTower

/-- A two-sided inverse gives a tower with unit in degree zero. -/
def ofInverse (L' : C) (e : L' ⊗ L ≅ 𝟙_ C) : InvertibleTower L :=
  let pos : ℕ → C := Nat.rec (𝟙_ C) fun _ X => X ⊗ L
  let neg : ℕ → C := Nat.rec L' fun _ X => X ⊗ L'
  { obj := fun n => match n with
      | Int.ofNat n => pos n
      | Int.negSucc n => neg n
    zeroIso := Iso.refl _
    succIso := fun n => match n with
      | Int.ofNat _ => Iso.refl _
      | Int.negSucc 0 => e
      | Int.negSucc (_ + 1) => α_ _ _ _ ≪≫ whiskerLeftIso _ e ≪≫ ρ_ _ }

variable (T : InvertibleTower L)

/-- The step commutes with equalities of degrees. -/
@[reassoc]
theorem eqToHom_whiskerRight_succIso {p q : ℤ} (h : p = q) :
    eqToHom (congrArg T.obj h) ▷ L ≫ (T.succIso q).hom =
      (T.succIso p).hom ≫ eqToHom (congrArg (fun x => T.obj (x + 1)) h) := by
  subst h; simp

variable [(tensorRight L).IsEquivalence]

/-- Maps are determined by their image under tensoring with `L`. -/
theorem whiskerRight_injective {X Y : C} {f g : X ⟶ Y} (h : f ▷ L = g ▷ L) : f = g :=
  (tensorRight L).map_injective h

/-- Passing from `x a ⊗ x b ≅ x (a + b)` to the same in the next degree. -/
noncomputable def stepEquiv (a b : ℤ) :
    (T.obj a ⊗ T.obj b ≅ T.obj (a + b)) ≃ (T.obj a ⊗ T.obj (b + 1) ≅ T.obj (a + (b + 1))) :=
  (((Functor.FullyFaithful.ofFullyFaithful (tensorRight L)).isoEquiv).trans
    { toFun := fun i => whiskerLeftIso (T.obj a) (T.succIso b).symm ≪≫ (α_ _ _ _).symm ≪≫ i ≪≫
        T.succIso (a + b) ≪≫ eqToIso (congrArg T.obj (add_assoc a b 1))
      invFun := fun j => α_ _ _ _ ≪≫ whiskerLeftIso (T.obj a) (T.succIso b) ≪≫ j ≪≫
        eqToIso (congrArg T.obj (add_assoc a b 1).symm) ≪≫ (T.succIso (a + b)).symm
      left_inv := fun i => by ext; simp
      right_inv := fun j => by ext; simp })

/-- The multiplication of a tower. -/
noncomputable def mul (a b : ℤ) : T.obj a ⊗ T.obj b ≅ T.obj (a + b) :=
  intRecEquiv (P := fun b => T.obj a ⊗ T.obj b ≅ T.obj (a + b))
    (whiskerLeftIso _ T.zeroIso.symm ≪≫ ρ_ _ ≪≫ eqToIso (congrArg T.obj (add_zero a).symm))
    (T.stepEquiv a) b

theorem mul_zero_hom (a : ℤ) : (T.mul a 0).hom =
    T.obj a ◁ T.zeroIso.inv ≫ (ρ_ _).hom ≫ eqToHom (congrArg T.obj (add_zero a).symm) := by
  simp [mul]

@[reassoc]
theorem mul_succ_hom (a b : ℤ) : T.obj a ◁ (T.succIso b).hom ≫ (T.mul a (b + 1)).hom =
    (α_ _ _ _).inv ≫ (T.mul a b).hom ▷ L ≫ (T.succIso (a + b)).hom ≫
      eqToHom (congrArg T.obj (add_assoc a b 1)) := by
  rw [mul, intRecEquiv_succ]
  simp [stepEquiv, mul, Functor.FullyFaithful.isoEquiv]

/-- Multiplication commutes with equalities of the second degree. -/
@[reassoc]
theorem whiskerLeft_eqToHom_mul (a : ℤ) {p q : ℤ} (h : p = q) :
    T.obj a ◁ eqToHom (congrArg T.obj h) ≫ (T.mul a q).hom =
      (T.mul a p).hom ≫ eqToHom (congrArg (fun x => T.obj (a + x)) h) := by
  subst h; simp

/-- The multiplication of a tower is associative. -/
theorem mul_assoc' (a b c : ℤ) : (T.mul a b).hom ▷ T.obj c ≫ (T.mul (a + b) c).hom ≫
    eqToHom (congrArg T.obj (add_assoc a b c)) =
      (α_ _ _ _).hom ≫ T.obj a ◁ (T.mul b c).hom ≫ (T.mul a (b + c)).hom := by
  let l : ∀ c, (T.obj a ⊗ T.obj b) ⊗ T.obj c ⟶ T.obj (a + (b + c)) := fun c =>
    (T.mul a b).hom ▷ T.obj c ≫ (T.mul (a + b) c).hom ≫
      eqToHom (congrArg T.obj (add_assoc a b c))
  let r : ∀ c, (T.obj a ⊗ T.obj b) ⊗ T.obj c ⟶ T.obj (a + (b + c)) := fun c =>
      (α_ _ _ _).hom ≫ T.obj a ◁ (T.mul b c).hom ≫ (T.mul a (b + c)).hom
  show l c = r c
  let Φ : ∀ c, ((T.obj a ⊗ T.obj b) ⊗ T.obj c ⟶ T.obj (a + (b + c))) →
      (((T.obj a ⊗ T.obj b) ⊗ T.obj c) ⊗ L ⟶ T.obj (a + (b + (c + 1)))) := fun c f =>
    f ▷ L ≫ (T.succIso _).hom ≫ eqToHom (congrArg T.obj (by omega))
  have hl : ∀ c, (α_ _ _ _).hom ≫ (T.obj a ⊗ T.obj b) ◁ (T.succIso c).hom ≫ l (c + 1) =
      Φ c (l c) := fun c => by
    simp only [l, Φ, comp_whiskerRight, Category.assoc]
    rw [whisker_exchange_assoc, T.mul_succ_hom_assoc,
      T.eqToHom_whiskerRight_succIso_assoc (add_assoc a b c)]
    simp
  have hr : ∀ c, (α_ _ _ _).hom ≫ (T.obj a ⊗ T.obj b) ◁ (T.succIso c).hom ≫ r (c + 1) =
      Φ c (r c) := fun c => by
    simp only [r, Φ, comp_whiskerRight, Category.assoc]
    rw [associator_naturality_right_assoc, ← whiskerLeft_comp_assoc, T.mul_succ_hom,
      whiskerLeft_comp_assoc, whiskerLeft_comp_assoc, whiskerLeft_comp_assoc]
    rw [T.whiskerLeft_eqToHom_mul a (add_assoc b c 1), T.mul_succ_hom_assoc]
    simp
  induction c using Int.induction_on with
  | zero =>
    simp only [l, r, mul_zero_hom, whiskerLeft_comp, Category.assoc]
    rw [T.whiskerLeft_eqToHom_mul a (add_zero b).symm, ← whisker_exchange_assoc,
      rightUnitor_naturality_assoc]
    simp
  | succ n ih =>
    refine (cancel_epi ((α_ _ _ _).hom ≫ (T.obj a ⊗ T.obj b) ◁ (T.succIso (n : ℤ)).hom)).1 ?_
    rw [Category.assoc, Category.assoc, hl, hr, ih]
  | pred n ih =>
    have h : Φ (-(n : ℤ) - 1) (l _) = Φ _ (r _) := by
      rw [← hl, ← hr]
      have hn : -(n : ℤ) - 1 + 1 = -n := sub_add_cancel _ _
      have : l (-(n : ℤ) - 1 + 1) = r (-(n : ℤ) - 1 + 1) :=
        Eq.ndrec (motive := fun x => l x = r x) ih hn.symm
      rw [this]
    exact whiskerRight_injective ((cancel_mono _).1 h)

/-- Multiplication by the member at zero on the left is the left unitor. -/
theorem zero_mul' (a : ℤ) : (λ_ (T.obj a)).hom = T.zeroIso.hom ▷ T.obj a ≫
    (T.mul 0 a).hom ≫ eqToHom (congrArg T.obj (zero_add a)) := by
  let r : ∀ a, 𝟙_ C ⊗ T.obj a ⟶ T.obj a := fun a =>
    T.zeroIso.hom ▷ T.obj a ≫ (T.mul 0 a).hom ≫ eqToHom (congrArg T.obj (zero_add a))
  have hr : ∀ a, 𝟙_ C ◁ (T.succIso a).hom ≫ r (a + 1) =
      (α_ _ _ _).inv ≫ r a ▷ L ≫ (T.succIso a).hom := fun a => by
    simp only [r, comp_whiskerRight, Category.assoc]
    rw [whisker_exchange_assoc, T.mul_succ_hom_assoc,
      T.eqToHom_whiskerRight_succIso (zero_add a)]
    simp
  show _ = r a
  induction a using Int.induction_on with
  | zero =>
    simp only [r, mul_zero_hom, Category.assoc]
    rw [← whisker_exchange_assoc]
    simp [← unitors_equal]
  | succ n ih =>
    rw [← cancel_epi (𝟙_ C ◁ (T.succIso (n : ℤ)).hom), hr, ← ih]
    simp
  | pred n ih =>
    have h := hr (-(n : ℤ) - 1)
    have hn : -(n : ℤ) - 1 + 1 = -n := sub_add_cancel _ _
    have ih' := Eq.ndrec (motive := fun x => (λ_ (T.obj x)).hom = r x) ih hn.symm
    rw [← ih', leftUnitor_naturality, ← Category.assoc, cancel_mono,
      leftUnitor_tensor_hom, cancel_epi] at h
    exact whiskerRight_injective h

/-- The powers formed by a tower. -/
noncomputable def mulFamily : MulFamily ℤ C where
  obj := T.obj
  unitIso := T.zeroIso
  mulIso := T.mul
  assoc := T.mul_assoc'
  left_unit := T.zero_mul'
  right_unit a := by simp [mul_zero_hom, ← whiskerLeft_comp_assoc]

/-- The member in degree one is `L`. -/
def oneIso : L ≅ T.obj 1 :=
  (λ_ L).symm ≪≫ whiskerRightIso T.zeroIso L ≪≫ T.succIso 0 ≪≫
    eqToIso (congrArg T.obj (zero_add 1))

end InvertibleTower

end CategoryTheory
