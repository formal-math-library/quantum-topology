/-
Contravariant dg functors are dg functors on the opposite dg category.
-/
import Canon.ChainFactorization.DGModule
import Canon.Lemmas.CategoryTheory.Twisted.Basic

/-!
# The opposite of a dg category

The opposite of a dg category `A` has the same complexes of morphisms in the other direction, and
the composite of `f` and `g` is that of `g` and `f` in `A` times `(-1) ^ (|f| |g|)`.  A dg functor
from it to complexes is a contravariant dg functor on `A`: the morphism `φ` acts on `x` by `x φ`
times `(-1) ^ (|φ| |x|)`.

## Main definitions

* `Checks.DGOpposite`: the opposite of a dg category, a dg category.
* `Checks.ComplexFunctor`: the dg functors from a dg category to complexes.

## Main results

* `Checks.ComplexFunctor.contravariantEquiv`: the contravariant dg functors on `A` are the dg
  functors on its opposite.
* `Checks.ComplexFunctor.natural_iff`: they have the same natural transformations.
-/

universe w v v' u

noncomputable section

namespace Checks

open CategoryTheory ChainDGCategory ChainFactorization

section Signed

variable {R : Type*} [CommRing R] {U V W : Type*} [AddCommGroup U] [Module R U] [AddCommGroup V]
  [Module R V] [AddCommGroup W] [Module R W] (𝒰 : ℤ → Submodule R U) [DirectSum.Decomposition 𝒰]
  (𝒱 : ℤ → Submodule R V) [DirectSum.Decomposition 𝒱]

/-- The linear map that multiplies the elements of degree `n` by `(-1) ^ (p n)`. -/
def scale (p : ℤ) : V →ₗ[R] V :=
  DirectSum.toModule R ℤ V (fun n => (((p * n).negOnePow : ℤ) : R) • (𝒱 n).subtype) ∘ₗ
    (DirectSum.decomposeLinearEquiv 𝒱).toLinearMap

variable {𝒱} in
theorem scale_of_mem (p : ℤ) {n : ℤ} {y : V} (hy : y ∈ 𝒱 n) :
    scale 𝒱 p y = (p * n).negOnePow • y := by
  lift y to 𝒱 n using hy
  simp only [scale, LinearMap.comp_apply, LinearEquiv.coe_coe,
    DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_coe, ← DirectSum.lof_eq_of R,
    DirectSum.toModule_lof, LinearMap.smul_apply, Submodule.subtype_apply, Units.smul_def,
    Int.cast_smul_eq_zsmul]

/-- The bilinear map `(x, y) ↦ (-1) ^ (|x| |y|) B (x, y)`. -/
def signed (B : U →ₗ[R] V →ₗ[R] W) : U →ₗ[R] V →ₗ[R] W :=
  DirectSum.toModule R ℤ (V →ₗ[R] W) (fun p => B.compl₂ (scale 𝒱 p) ∘ₗ (𝒰 p).subtype) ∘ₗ
    (DirectSum.decomposeLinearEquiv 𝒰).toLinearMap

variable {𝒰 𝒱}

theorem signed_of_mem (B : U →ₗ[R] V →ₗ[R] W) {p q : ℤ} {x : U} {y : V} (hx : x ∈ 𝒰 p)
    (hy : y ∈ 𝒱 q) : signed 𝒰 𝒱 B x y = (p * q).negOnePow • B x y := by
  lift x to 𝒰 p using hx
  simp only [signed, LinearMap.comp_apply, LinearEquiv.coe_coe,
    DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_coe, ← DirectSum.lof_eq_of R,
    DirectSum.toModule_lof, LinearMap.compl₂_apply, Submodule.subtype_apply, scale_of_mem p hy,
    map_negOnePow_smul]

/-- Bilinear maps are equal when they agree on the elements that have a degree. -/
theorem bilinear_ext {B B' : U →ₗ[R] V →ₗ[R] W}
    (h : ∀ p q, ∀ x ∈ 𝒰 p, ∀ y ∈ 𝒱 q, B x y = B' x y) : B = B' := by
  refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
  induction x using DirectSum.Decomposition.inductionOn 𝒰 with
  | zero => simp
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | homogeneous x =>
    induction y using DirectSum.Decomposition.inductionOn 𝒱 with
    | zero => simp
    | add y y' hy hy' => simp only [map_add, hy, hy']
    | homogeneous y => exact h _ _ x x.2 y y.2

/-- The sign taken twice is none. -/
theorem signed_signed (B : U →ₗ[R] V →ₗ[R] W) : signed 𝒰 𝒱 (signed 𝒰 𝒱 B) = B :=
  bilinear_ext fun p q x hx y hy => by
    rw [signed_of_mem _ hx hy, signed_of_mem _ hx hy, smul_smul, Int.units_mul_self, one_smul]

end Signed

variable {R : Type w} [CommRing R]

/-- The **opposite** of a dg category: the same objects. -/
structure DGOpposite (A : Type u) where
  /-- The object of `A`. -/
  unop : A

namespace DGOpposite

variable {A : Type u} [Category.{v} A] [Preadditive A] [Linear R A] [ChainDGCategory R A]

/-- The composition of the opposite: `(-1) ^ (|f| |g|) g ≫ f`. -/
def comp (X Y Z : A) : (Y ⟶ X) →ₗ[R] (Z ⟶ Y) →ₗ[R] (Z ⟶ X) :=
  signed (homDeg Y X) (homDeg Z Y) (Linear.comp Z Y X).flip

theorem comp_of_mem {X Y Z : A} {p q : ℤ} {f : Y ⟶ X} {g : Z ⟶ Y} (hf : f ∈ homDeg Y X p)
    (hg : g ∈ homDeg Z Y q) : comp X Y Z f g = (p * q).negOnePow • (g ≫ f) :=
  signed_of_mem _ hf hg

theorem comp_id (X Y : A) (f : Y ⟶ X) : comp X Y Y f (𝟙 Y) = f := by
  induction f using hom_induction with
  | zero => simp
  | add f f' hf hf' => rw [map_add, LinearMap.add_apply, hf, hf']
  | homogeneous n f hf =>
    rw [comp_of_mem hf (id_mem Y), mul_zero, Int.negOnePow_zero, one_smul, Category.id_comp]

theorem id_comp (X Y : A) (f : Y ⟶ X) : comp X X Y (𝟙 X) f = f := by
  induction f using hom_induction with
  | zero => simp
  | add f f' hf hf' => rw [map_add, hf, hf']
  | homogeneous n f hf =>
    rw [comp_of_mem (id_mem X) hf, zero_mul, Int.negOnePow_zero, one_smul, Category.comp_id]

theorem comp_assoc {W X Y Z : A} (f : X ⟶ W) (g : Y ⟶ X) (h : Z ⟶ Y) :
    comp W Y Z (comp W X Y f g) h = comp W X Z f (comp X Y Z g h) := by
  induction f using hom_induction with
  | zero => simp
  | add f f' hf hf' => simp only [map_add, LinearMap.add_apply, hf, hf']
  | homogeneous p f hf =>
    induction g using hom_induction with
    | zero => simp
    | add g g' hg hg' => simp only [map_add, LinearMap.add_apply, hg, hg']
    | homogeneous q g hg =>
      induction h using hom_induction with
      | zero => simp
      | add h h' hh hh' => simp only [map_add, hh, hh']
      | homogeneous r h hh =>
        rw [comp_of_mem hf hg, comp_of_mem hg hh, Units.smul_def, Units.smul_def, map_zsmul,
          map_zsmul, LinearMap.smul_apply, comp_of_mem (ChainDGCategory.comp_mem hg hf) hh,
          comp_of_mem hf (ChainDGCategory.comp_mem hh hg), Category.assoc, Units.smul_def,
          Units.smul_def, smul_smul, smul_smul, ← Units.val_mul, ← Units.val_mul,
          ← Int.negOnePow_add, ← Int.negOnePow_add]
        congr 3
        ring

instance : Category.{v} (DGOpposite A) where
  Hom X Y := Y.unop ⟶ X.unop
  id X := 𝟙 X.unop
  comp f g := comp _ _ _ f g
  id_comp f := id_comp _ _ f
  comp_id f := comp_id _ _ f
  assoc f g h := comp_assoc f g h

instance : Preadditive (DGOpposite A) where
  homGroup X Y := inferInstanceAs (AddCommGroup (Y.unop ⟶ X.unop))
  add_comp X Y Z f f' g := LinearMap.map_add₂ (comp X.unop Y.unop Z.unop) f f' g
  comp_add X Y Z f g g' := (comp X.unop Y.unop Z.unop f).map_add g g'

instance : Linear R (DGOpposite A) where
  homModule X Y := inferInstanceAs (Module R (Y.unop ⟶ X.unop))
  smul_comp X Y Z r f g := LinearMap.map_smul₂ (comp X.unop Y.unop Z.unop) r f g
  comp_smul X Y Z f r g := (comp X.unop Y.unop Z.unop f).map_smul r g

theorem diff_comp {X Y Z : A} {q : ℤ} (f : Y ⟶ X) {g : Z ⟶ Y} (hg : g ∈ homDeg Z Y q) :
    d Z X (comp X Y Z f g) = comp X Y Z f (d Z Y g) + q.negOnePow • comp X Y Z (d Y X f) g := by
  induction f using hom_induction with
  | zero => simp
  | add f f' hf hf' =>
    simp only [map_add, LinearMap.add_apply, hf, hf', smul_add]
    abel
  | homogeneous p f hf =>
    rw [comp_of_mem hf hg, comp_of_mem hf (d_mem hg), comp_of_mem (d_mem hf) hg,
      map_negOnePow_smul, ChainDGCategory.d_comp g hf, smul_add, smul_smul, smul_smul,
      ← Int.negOnePow_add, ← Int.negOnePow_add, add_comm]
    congr 2
    · exact (Int.negOnePow_eq_iff _ _).2 ⟨p, by ring⟩
    · congr 1
      ring

instance : ChainDGCategory R (DGOpposite A) where
  homDeg X Y := homDeg Y.unop X.unop
  decomposition X Y := decomposition Y.unop X.unop
  d X Y := d Y.unop X.unop
  d_mem := d_mem
  d_d {X Y} f := ChainDGCategory.d_d (X := Y.unop) (Y := X.unop) f
  id_mem X := id_mem X.unop
  comp_mem := fun {X Y Z p q f g} hf hg => by
    change comp X.unop Y.unop Z.unop f g ∈ _
    rw [comp_of_mem hf hg, add_comm, Units.smul_def]
    exact zsmul_mem (ChainDGCategory.comp_mem hg hf) _
  d_comp f _ hg := diff_comp (A := A) f hg

end DGOpposite

variable (R) in
/-- A dg functor from a dg category `B` to complexes: a complex at each object, on which the
morphisms act compatibly with degrees, differentials and composition. -/
structure ComplexFunctor (B : Type u) [Category.{v} B] [Preadditive B] [Linear R B]
    [ChainDGCategory R B] extends ComplexFamily.{w, v', u} R B where
  /-- The action of a morphism. -/
  act : ∀ {b b' : B}, (b ⟶ b') →ₗ[R] obj b →ₗ[R] obj b'
  act_mem : ∀ {b b' : B} {p q : ℤ} {φ : b ⟶ b'} {x : obj b},
    φ ∈ homDeg b b' p → x ∈ deg b q → act φ x ∈ deg b' (p + q)
  d_act : ∀ {b b' : B} {p : ℤ} {φ : b ⟶ b'} (x : obj b), φ ∈ homDeg b b' p →
    d b' (act φ x) = act (ChainDGCategory.d b b' φ) x + p.negOnePow • act φ (d b x)
  act_id : ∀ {b : B} (x : obj b), act (𝟙 b) x = x
  act_comp : ∀ {b b' b'' : B} (φ : b ⟶ b') (ψ : b' ⟶ b'') (x : obj b),
    act (φ ≫ ψ) x = act ψ (act φ x)

namespace ComplexFunctor

variable {A : Type u} [Category.{v} A] [Preadditive A] [Linear R A] [ChainDGCategory R A]

section Rules

variable (M : ComplexFamily.{w, v', u} R A)

/-- The action `(φ, x) ↦ (-1) ^ (|φ| |x|) x φ`. -/
def signedAct {a a' : A} (B : (a ⟶ a') →ₗ[R] M.obj a' →ₗ[R] M.obj a) :
    (a ⟶ a') →ₗ[R] M.obj a' →ₗ[R] M.obj a :=
  letI := M.decomposition a'
  signed (homDeg a a') (M.deg a') B

variable {M}

theorem signedAct_of_mem {a a' : A} (B : (a ⟶ a') →ₗ[R] M.obj a' →ₗ[R] M.obj a) {p q : ℤ}
    {φ : a ⟶ a'} {x : M.obj a'} (hφ : φ ∈ homDeg a a' p) (hx : x ∈ M.deg a' q) :
    signedAct M B φ x = (p * q).negOnePow • B φ x :=
  letI := M.decomposition a'
  signed_of_mem B hφ hx

theorem signedAct_signedAct {a a' : A} (B : (a ⟶ a') →ₗ[R] M.obj a' →ₗ[R] M.obj a) :
    signedAct M (signedAct M B) = B :=
  letI := M.decomposition a'
  signed_signed B

omit [Category.{v} A] [Preadditive A] [Linear R A] [ChainDGCategory R A] in
/-- What is true of homogeneous elements and of sums is true of all elements. -/
theorem obj_induction {a : A} {P : M.obj a → Prop} (x : M.obj a) (zero : P 0)
    (add : ∀ x y, P x → P y → P (x + y)) (homogeneous : ∀ n, ∀ x ∈ M.deg a n, P x) : P x :=
  letI := M.decomposition a
  DirectSum.Decomposition.inductionOn (M.deg a) zero (fun m => homogeneous _ _ m.2) add x

/-- The rule for differentials, with the element or with the morphism on the left. -/
theorem d_act_iff {a a' : A} (B : (a ⟶ a') →ₗ[R] M.obj a' →ₗ[R] M.obj a) {p q : ℤ}
    {φ : a ⟶ a'} {x : M.obj a'} (hφ : φ ∈ homDeg a a' p) (hx : x ∈ M.deg a' q) :
    M.d a (signedAct M B φ x) =
        signedAct M B (d a a' φ) x + p.negOnePow • signedAct M B φ (M.d a' x) ↔
      M.d a (B φ x) = B φ (M.d a' x) + q.negOnePow • B (d a a' φ) x := by
  have h₁ : ((p - 1) * q).negOnePow = (p * q).negOnePow * q.negOnePow := by
    rw [← Int.negOnePow_add]
    exact (Int.negOnePow_eq_iff _ _).2 ⟨-q, by ring⟩
  have h₂ : p.negOnePow * (p * (q - 1)).negOnePow = (p * q).negOnePow := by
    rw [← Int.negOnePow_add]
    congr 1
    ring
  rw [signedAct_of_mem B hφ hx, signedAct_of_mem B (d_mem hφ) hx,
    signedAct_of_mem B hφ (M.d_mem hx), map_negOnePow_smul, smul_smul, h₁, h₂, mul_smul,
    ← smul_add, smul_left_cancel_iff, add_comm]

/-- The rule for composites, for the composition of `A` or that of its opposite. -/
theorem act_comp_iff {a a' a'' : A} (B : ∀ {a a' : A}, (a ⟶ a') →ₗ[R] M.obj a' →ₗ[R] M.obj a)
    (hB : ∀ {a a' : A} {p q : ℤ} {φ : a ⟶ a'} {x : M.obj a'}, φ ∈ homDeg a a' p → x ∈ M.deg a' q →
      B φ x ∈ M.deg a (p + q)) {p q r : ℤ} {φ : a ⟶ a'} {ψ : a' ⟶ a''} {x : M.obj a''}
    (hφ : φ ∈ homDeg a a' p) (hψ : ψ ∈ homDeg a' a'' q) (hx : x ∈ M.deg a'' r) :
    signedAct M B (DGOpposite.comp a'' a' a ψ φ) x = signedAct M B φ (signedAct M B ψ x) ↔
      B (φ ≫ ψ) x = B φ (B ψ x) := by
  have h : (q * p).negOnePow * ((p + q) * r).negOnePow =
      (q * r).negOnePow * (p * (q + r)).negOnePow := by
    rw [← Int.negOnePow_add, ← Int.negOnePow_add]
    congr 1
    ring
  rw [DGOpposite.comp_of_mem hψ hφ, signedAct_of_mem B hψ hx, map_negOnePow_smul,
    LinearMap.map_smul_of_tower, LinearMap.smul_apply,
    signedAct_of_mem B (ChainDGCategory.comp_mem hφ hψ) hx, signedAct_of_mem B hφ (hB hψ hx),
    smul_smul, smul_smul, h, smul_left_cancel_iff]

end Rules

/-- A contravariant dg functor on `A` as a dg functor on the opposite of `A`. -/
def ofContravariant (P : ContravariantFunctor.{w, u, v, v'} R A) :
    ComplexFunctor.{w, v, v', u} R (DGOpposite A) where
  obj X := P.obj X.unop
  deg X := P.deg X.unop
  decomposition X := P.decomposition X.unop
  d X := P.d X.unop
  d_mem := P.d_mem
  d_d := P.d_d
  act {X Y} := signedAct P.toComplexFamily (P.act (a := Y.unop) (a' := X.unop))
  act_mem {X Y p q φ x} hφ hx := by
    rw [signedAct_of_mem (M := P.toComplexFamily) (a := Y.unop) (a' := X.unop) P.act hφ hx,
      Units.smul_def]
    exact zsmul_mem (P.act_mem hφ hx) _
  d_act {X Y p φ} x hφ := by
    induction x using obj_induction (M := P.toComplexFamily) (a := X.unop) with
    | zero => simp
    | add x y hx hy =>
      simp only [map_add, hx, hy, smul_add]
      abel
    | homogeneous q x hx => exact (d_act_iff P.act hφ hx).2 (P.d_act φ hx)
  act_id {X} x := by
    induction x using obj_induction (M := P.toComplexFamily) (a := X.unop) with
    | zero => simp
    | add x y hx hy => rw [map_add, hx, hy]
    | homogeneous q x hx =>
      refine (signedAct_of_mem (M := P.toComplexFamily) P.act (id_mem X.unop) hx).trans ?_
      rw [zero_mul, Int.negOnePow_zero, one_smul, P.act_id]
  act_comp {X Y Z} φ ψ x := by
    change signedAct _ P.act (DGOpposite.comp X.unop Y.unop Z.unop φ ψ) x = _
    induction φ using hom_induction with
    | zero => simp
    | add φ φ' h h' => simp only [map_add, LinearMap.add_apply, h, h']
    | homogeneous p φ hφ =>
      induction ψ using hom_induction with
      | zero => simp
      | add φ φ' h h' => simp only [map_add, LinearMap.add_apply, h, h']
      | homogeneous q ψ hψ =>
        induction x using obj_induction (M := P.toComplexFamily) (a := X.unop) with
        | zero => simp
        | add x y hx hy => simp only [map_add, hx, hy]
        | homogeneous r x hx => exact (act_comp_iff P.act P.act_mem hψ hφ hx).2 (P.act_comp ψ φ x)

/-- A dg functor on the opposite of `A` as a contravariant dg functor on `A`. -/
def toContravariant (F : ComplexFunctor.{w, v, v', u} R (DGOpposite A)) :
    ContravariantFunctor.{w, u, v, v'} R A :=
  let M : ComplexFamily.{w, v', u} R A :=
    { obj := fun a => F.obj ⟨a⟩
      deg := fun a => F.deg ⟨a⟩
      decomposition := fun a => F.decomposition ⟨a⟩
      d := fun a => F.d ⟨a⟩
      d_mem := F.d_mem
      d_d := F.d_d }
  let B {a a' : A} : (a ⟶ a') →ₗ[R] M.obj a' →ₗ[R] M.obj a :=
    signedAct M (F.act (b := ⟨a'⟩) (b' := ⟨a⟩))
  have hB {a a' : A} {p q : ℤ} {φ : a ⟶ a'} {x : M.obj a'} (hφ : φ ∈ homDeg a a' p)
      (hx : x ∈ M.deg a' q) : B φ x ∈ M.deg a (p + q) := by
    rw [signedAct_of_mem _ hφ hx, Units.smul_def]
    exact zsmul_mem (F.act_mem (b := ⟨a'⟩) (b' := ⟨a⟩) hφ hx) _
  { M with
    act := B
    act_mem := hB
    d_act := fun {a a' q} φ {x} hx => by
      induction φ using hom_induction with
      | zero => simp
      | add φ φ' h h' =>
        simp only [map_add, LinearMap.add_apply, h, h', smul_add]
        abel
      | homogeneous p φ hφ =>
        refine (d_act_iff B hφ hx).1 ?_
        rw [signedAct_signedAct]
        exact F.d_act (b := ⟨a'⟩) (b' := ⟨a⟩) x hφ
    act_id := fun {a} x => by
      induction x using obj_induction (M := M) with
      | zero => simp
      | add x y hx hy => rw [map_add, hx, hy]
      | homogeneous q x hx =>
        refine (signedAct_of_mem _ (id_mem a) hx).trans ?_
        rw [zero_mul, Int.negOnePow_zero, one_smul]
        exact F.act_id (b := ⟨a⟩) x
    act_comp := fun {a a' a''} φ ψ x => by
      induction φ using hom_induction with
      | zero => simp
      | add φ φ' h h' => simp only [Preadditive.add_comp, map_add, LinearMap.add_apply, h, h']
      | homogeneous p φ hφ =>
        induction ψ using hom_induction with
        | zero => simp
        | add φ φ' h h' => simp only [Preadditive.comp_add, map_add, LinearMap.add_apply, h, h']
        | homogeneous q ψ hψ =>
          induction x using obj_induction (M := M) with
          | zero => simp
          | add x y hx hy => simp only [map_add, hx, hy]
          | homogeneous r x hx =>
            refine (act_comp_iff B hB hφ hψ hx).1 ?_
            simp only [B, signedAct_signedAct]
            exact F.act_comp (b := ⟨a''⟩) (b' := ⟨a'⟩) (b'' := ⟨a⟩) ψ φ x }

/-- **Contravariant dg functors are dg functors on the opposite dg category**: the complexes are the
same, and `φ` acts on `x` by `x φ` times `(-1) ^ (|φ| |x|)`. -/
def contravariantEquiv : ContravariantFunctor.{w, u, v, v'} R A ≃
    ComplexFunctor.{w, v, v', u} R (DGOpposite A) where
  toFun := ofContravariant
  invFun := toContravariant
  left_inv P := by
    simp only [toContravariant, ofContravariant, signedAct_signedAct]
  right_inv F := by
    simp only [toContravariant, ofContravariant, signedAct_signedAct]

/-- Contravariant dg functors on `A` have the same natural transformations as the dg functors on the
opposite of `A` that they are. -/
theorem natural_iff {P Q : ContravariantFunctor.{w, u, v, v'} R A} (η : ∀ a, P.obj a →ₗ[R] Q.obj a)
    (hη : ∀ {a : A} {p : ℤ} {x : P.obj a}, x ∈ P.deg a p → η a x ∈ Q.deg a p) :
    (∀ {X Y : DGOpposite A} (φ : X ⟶ Y) (x : P.obj X.unop),
        η Y.unop ((contravariantEquiv P).act φ x) = (contravariantEquiv Q).act φ (η X.unop x)) ↔
      ∀ {a a' : A} (φ : a ⟶ a') (x : P.obj a'), η a (P.act φ x) = Q.act φ (η a' x) := by
  have key {a a' : A} {p q : ℤ} {φ : a ⟶ a'} {x : P.obj a'} (hφ : φ ∈ homDeg a a' p)
      (hx : x ∈ P.deg a' q) : η a (signedAct P.toComplexFamily P.act φ x) =
        signedAct Q.toComplexFamily Q.act φ (η a' x) ↔ η a (P.act φ x) = Q.act φ (η a' x) := by
    rw [signedAct_of_mem (M := P.toComplexFamily) P.act hφ hx,
      signedAct_of_mem (M := Q.toComplexFamily) Q.act hφ (hη hx), map_negOnePow_smul,
      smul_left_cancel_iff]
  constructor
  · intro h a a' φ x
    induction φ using hom_induction with
    | zero => simp
    | add φ φ' h h' => simp only [map_add, LinearMap.add_apply, h, h']
    | homogeneous p φ hφ =>
      induction x using obj_induction (M := P.toComplexFamily) with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | homogeneous q x hx => exact (key hφ hx).1 (h (X := ⟨a'⟩) (Y := ⟨a⟩) φ x)
  · intro h X Y φ x
    change η Y.unop (signedAct P.toComplexFamily P.act φ x) =
      signedAct Q.toComplexFamily Q.act φ (η X.unop x)
    induction φ using hom_induction with
    | zero => simp
    | add φ φ' h h' => simp only [map_add, LinearMap.add_apply, h, h']
    | homogeneous p φ hφ =>
      induction x using obj_induction (M := P.toComplexFamily) with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | homogeneous q x hx => exact (key hφ hx).2 (h φ x)

end ComplexFunctor

end Checks
