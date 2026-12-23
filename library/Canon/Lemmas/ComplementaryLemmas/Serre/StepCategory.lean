import Mathlib.Algebra.DualNumber
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.Tactic.Ring

/-!
# The category of steps of a self-map

A self-map `σ` of a set and a field `k` give a small `k`-linear category with the elements of
the set as objects. A morphism from `m` to `n` is a dual number `a + b ε` over `k`, where `a`
is zero unless `n = m` and `b` is zero unless `n = σ m`; morphisms compose by the product, so
two steps `ε` in a row compose to zero.

If `σ` is injective, the maps from `X` to `σ Y` are dual to the maps from `Y` to `X` by the
pairing that takes the coefficient of `ε` in the product (`ComplementaryLemmas.stepDuality`), and the
functor `ComplementaryLemmas.stepShift` that acts by `σ` on objects is an equivalence exactly when `σ`
is surjective.
-/

universe u v

namespace ComplementaryLemmas

open CategoryTheory

/-- The objects of the category of steps of a self-map `σ`: the elements of its domain. -/
@[ext]
structure Steps (k : Type u) {ι : Type v} (σ : ι → ι) where
  /-- The element. -/
  as : ι

variable {k : Type u} [Field k] {ι : Type v} {σ : ι → ι}

/-- The morphisms from `m` to `n` in the category of steps of `σ`: the dual numbers `a + b ε`
with `a = 0` unless `n = m` and `b = 0` unless `n = σ m`. -/
def stepHom (m n : Steps k σ) : Submodule k (DualNumber k) where
  carrier := {x | (n.as ≠ m.as → x.fst = 0) ∧ (n.as ≠ σ m.as → x.snd = 0)}
  add_mem' hx hy := ⟨fun h => by simp [hx.1 h, hy.1 h], fun h => by simp [hx.2 h, hy.2 h]⟩
  zero_mem' := ⟨fun _ => rfl, fun _ => rfl⟩
  smul_mem' c x hx := ⟨fun h => by simp [hx.1 h], fun h => by simp [hx.2 h]⟩

/-- The category of steps of `σ`: composition is the product of dual numbers. -/
instance : Category (Steps k σ) where
  Hom m n := stepHom m n
  id m := ⟨1, fun h => absurd rfl h, fun _ => rfl⟩
  comp {m n p} f g := ⟨f.1 * g.1, by
    constructor
    · intro h
      by_cases hn : n.as = m.as
      · simp [g.2.1 fun e => h (e.trans hn)]
      · simp [f.2.1 hn]
    · intro h
      have h₁ : f.1.fst * g.1.snd = 0 := by
        by_cases hn : n.as = m.as
        · rw [g.2.2 fun e => h (e.trans (congrArg σ hn)), mul_zero]
        · rw [f.2.1 hn, zero_mul]
      have h₂ : g.1.fst * f.1.snd = 0 := by
        by_cases hn : n.as = σ m.as
        · rw [g.2.1 fun e => h (e.trans hn), zero_mul]
        · rw [f.2.2 hn, mul_zero]
      simp [h₁, h₂, mul_comm f.1.snd]⟩
  id_comp f := Subtype.ext (one_mul f.1)
  comp_id f := Subtype.ext (mul_one f.1)
  assoc f g h := Subtype.ext (mul_assoc f.1 g.1 h.1)

/-- Morphisms of steps add as dual numbers. -/
instance : Preadditive (Steps k σ) where
  homGroup m n := inferInstanceAs (AddCommGroup (stepHom m n))
  add_comp _ _ _ f f' g := Subtype.ext (add_mul f.1 f'.1 g.1)
  comp_add _ _ _ f g g' := Subtype.ext (mul_add f.1 g.1 g'.1)

/-- Scalars multiply the morphisms of steps as dual numbers. -/
instance : Linear k (Steps k σ) where
  homModule m n := inferInstanceAs (Module k (stepHom m n))
  smul_comp _ _ _ c f g := Subtype.ext (smul_mul_assoc c f.1 g.1)
  comp_smul _ _ _ f c g := Subtype.ext (mul_smul_comm c f.1 g.1)

/-- The functor that acts by `σ` on the objects of the category of steps of `σ` and keeps the
dual number of a morphism. -/
def stepShift (k : Type u) [Field k] {ι : Type v} (σ : ι → ι) : Steps k σ ⥤ Steps k σ where
  obj m := ⟨σ m.as⟩
  map f := ⟨f.1, fun h => f.2.1 fun e => h (congrArg σ e),
    fun h => f.2.2 fun e => h (congrArg σ e)⟩

/-- Isomorphic objects of the category of steps of a map are equal. -/
theorem steps_eq_of_iso {m n : Steps k σ} (e : m ≅ n) : m = n := by
  by_contra h
  have h' : n.as ≠ m.as := fun e => h (Steps.ext e.symm)
  have h₁ : e.hom.1 * e.inv.1 = 1 := congrArg Subtype.val e.hom_inv_id
  have h₂ := congrArg TrivSqZeroExt.fst h₁
  rw [TrivSqZeroExt.fst_mul, e.hom.2.1 h', zero_mul, TrivSqZeroExt.fst_one] at h₂
  exact zero_ne_one h₂

/-- For an injective map `σ`, the functor `stepShift k σ` is an equivalence exactly when `σ` is
surjective. -/
theorem isEquivalence_stepShift_iff (hσ : Function.Injective σ) :
    (stepShift k σ).IsEquivalence ↔ Function.Surjective σ where
  mp _ n := ⟨_, congrArg Steps.as (steps_eq_of_iso ((stepShift k σ).objObjPreimageIso ⟨n⟩))⟩
  mpr h :=
    { faithful := ⟨fun {m n _ _} e => Subtype.ext
        (congrArg (fun u : (stepShift k σ).obj m ⟶ (stepShift k σ).obj n => u.1) e)⟩
      full := ⟨fun f => ⟨⟨f.1, fun e => f.2.1 fun e' => e (hσ e'),
        fun e => f.2.2 fun e' => e (hσ e')⟩, rfl⟩⟩
      essSurj := ⟨fun n => (h n.as).elim fun m hm =>
        ⟨⟨m⟩, ⟨eqToIso (Steps.ext hm)⟩⟩⟩ }

open Classical in
/-- The part of a dual number `a + b ε` that is a morphism from `m` to `n`: the constant term `a`
if `n = m`, and the term `b ε` if `n = σ m`. -/
noncomputable def stepPart (m n : Steps k σ) : DualNumber k →ₗ[k] (m ⟶ n) where
  toFun x := ⟨(if n.as = m.as then x.fst else 0, if n.as = σ m.as then x.snd else 0),
    fun h => if_neg h, fun h => if_neg h⟩
  map_add' x y := Subtype.ext <| by
    refine TrivSqZeroExt.ext ?_ ?_
    · show (if _ then x.fst + y.fst else 0) = (if _ then x.fst else 0) + if _ then y.fst else 0
      split_ifs <;> simp
    · show (if _ then x.snd + y.snd else 0) = (if _ then x.snd else 0) + if _ then y.snd else 0
      split_ifs <;> simp
  map_smul' c x := Subtype.ext <| by
    refine TrivSqZeroExt.ext ?_ ?_
    · show (if _ then c * x.fst else 0) = c * if _ then x.fst else 0
      split_ifs <;> simp
    · show (if _ then c * x.snd else 0) = c * if _ then x.snd else 0
      split_ifs <;> simp

/-- The constant `1` has no part from `m` to `n` unless `n = m`. -/
theorem stepPart_one {m n : Steps k σ} (h : n.as ≠ m.as) : stepPart m n 1 = 0 :=
  Subtype.ext (TrivSqZeroExt.ext (if_neg h) (ite_self _))

/-- The dual number `ε` has no part from `m` to `n` unless `n = σ m`. -/
theorem stepPart_eps {m n : Steps k σ} (h : n.as ≠ σ m.as) :
    stepPart m n DualNumber.eps = 0 :=
  Subtype.ext (TrivSqZeroExt.ext (ite_self _) (if_neg h))

open Classical in
/-- The part from `m` to `n` of a morphism from `m` to `n` is that morphism. -/
theorem stepPart_val {m n : Steps k σ} (u : m ⟶ n) : stepPart m n u.1 = u :=
  Subtype.ext <| TrivSqZeroExt.ext
    (if h : n.as = m.as then if_pos h else (if_neg h).trans (u.2.1 h).symm)
    (if h : n.as = σ m.as then if_pos h else (if_neg h).trans (u.2.2 h).symm)

/-- Duality of the category of steps of an injective map `σ`: a map `h` from `X` to `σ Y` is the
functional on the maps `u` from `Y` to `X` whose value is the coefficient of `ε` in `u h`. -/
noncomputable def stepDuality (hσ : Function.Injective σ) (X Y : Steps k σ) :
    (X ⟶ (stepShift k σ).obj Y) ≃ₗ[k] Module.Dual k (Y ⟶ X) where
  toFun h :=
    { toFun := fun u => (u ≫ h).1.snd
      map_add' := fun u u' => by rw [Preadditive.add_comp]; rfl
      map_smul' := fun c u => by rw [Linear.smul_comp]; rfl }
  map_add' h h' := LinearMap.ext fun u => by
    show (u ≫ (h + h')).1.snd = _
    rw [Preadditive.comp_add]; rfl
  map_smul' c h := LinearMap.ext fun u => by
    show (u ≫ (c • h)).1.snd = _
    rw [Linear.comp_smul]; rfl
  invFun φ := ⟨(φ (stepPart Y X DualNumber.eps), φ (stepPart Y X 1)),
    fun h => (congrArg φ (stepPart_eps (Ne.symm h))).trans (map_zero φ),
    fun h => (congrArg φ (stepPart_one fun e => h (congrArg σ e.symm))).trans (map_zero φ)⟩
  left_inv h := Subtype.ext <| by
    refine TrivSqZeroExt.ext ?_ ?_
    · show (stepPart Y X DualNumber.eps ≫ h).1.snd = h.1.fst
      by_cases e : X.as = σ Y.as
      · have : (stepPart Y X DualNumber.eps).1 = (DualNumber.eps : DualNumber k) :=
          TrivSqZeroExt.ext (ite_self _) (if_pos e)
        show ((stepPart Y X DualNumber.eps).1 * h.1).snd = _
        rw [this]
        simp
      · rw [stepPart_eps e, Limits.zero_comp]
        exact (h.2.1 (Ne.symm e)).symm
    · show (stepPart Y X 1 ≫ h).1.snd = h.1.snd
      by_cases e : X.as = Y.as
      · have : (stepPart Y X 1).1 = (1 : DualNumber k) :=
          TrivSqZeroExt.ext (if_pos e) (ite_self _)
        show ((stepPart Y X 1).1 * h.1).snd = _
        rw [this, one_mul]
      · rw [stepPart_one e, Limits.zero_comp]
        exact (h.2.2 fun e' => e (hσ e').symm).symm
  right_inv φ := LinearMap.ext fun u => by
    have hu : u = u.1.fst • stepPart Y X 1 + u.1.snd • stepPart Y X DualNumber.eps := by
      rw [← map_smul, ← map_smul, ← map_add, ← stepPart_val u]
      congr 1
      refine TrivSqZeroExt.ext ?_ ?_ <;> simp [stepPart_val]
    conv_rhs => rw [hu, map_add, map_smul, map_smul]
    exact TrivSqZeroExt.snd_mul _ _

/-- The duality of the category of steps is natural in both objects. -/
theorem stepDuality_naturality (hσ : Function.Injective σ) {X X' Y Y' : Steps k σ} (f : X' ⟶ X)
    (g : Y ⟶ Y') (h : X ⟶ (stepShift k σ).obj Y) (u : Y' ⟶ X') :
    stepDuality hσ X' Y' (f ≫ h ≫ (stepShift k σ).map g) u =
      stepDuality hσ X Y h (g ≫ u ≫ f) := by
  show (u.1 * (f.1 * (h.1 * g.1))).snd = ((g.1 * (u.1 * f.1)) * h.1).snd
  congr 1
  ring

end ComplementaryLemmas
