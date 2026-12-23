/-
A differential graded category quasi-isomorphic to an A∞ category.
-/
import Canon.Lemmas.ChainFactorization.Rectification.Pieces

/-!
# A differential graded category from an A∞ category

The morphisms of degree `n` from `X` to `Y` are the pairs of an operator `φ` of degree `n` that
vanishes on the empty path and an operator `ω` of degree `n - 1`.  The differential sends such a
pair to `(δφ, δω ± φ)`, and the product of `(φ, ω)` and `(ψ, χ)` consists of the composites of `φ`
and of `ω` with `ψ`.  Without the condition on `φ` the morphisms would form the cone of an identity;
so their cohomology is that of the values of `ω` on the empty path, the morphisms of the A∞
category.

* `ChainFactorization.pairs`: the pairs.
* `ChainFactorization.rectification`: the differential graded category.
-/

universe w u

open CategoryTheory GradedLinearQuiver Quiver

namespace ChainFactorization

noncomputable section

variable {K : Type w} [CommRing K] {Q : GradedLinearQuiver.{w, u} K} {X Y Z W : Q.Obj}
  {l m n : ℤ}

theorem opComp_nil (φ : operators Q X Y m) (ψ : operators Q Y Z n) (hφ : φ.1 X .nil = 0) :
    (opComp φ ψ).1 X .nil = 0 := by
  have h : ψ.1 X (Path.nil.cons (opArrow φ .nil)) = 0 := (ψ.2 X).1.eq_zero .nil _ hφ .nil
  change pull φ (ψ.1 X) .nil = 0
  rw [pull_apply, splitSum_nil, h, smul_zero]

variable (A : AInfinityCategory Q)

/-- The differential of an operator, on the empty path. -/
theorem opDiff_apply_nil (φ : operators Q X Y m) :
    (opDiff A φ).1 X .nil = A.μ (Path.nil.cons (opArrow φ .nil)) := by
  have h : φ.1 X (Path.nil.cons (muArrow A (.nil : Path X X))) = 0 :=
    (φ.2 X).1.eq_zero .nil _ (A.μ_nil X) .nil
  have h' : m * shiftedSign (.nil : Path X X) = 0 := by
    rw [shiftedSign, pathDeg, Path.length_nil, Nat.cast_zero, sub_zero, mul_zero]
  change pull φ A.μ .nil - (m.negOnePow : ℤ) • muSum A (φ.1 X) .nil = _
  rw [pull_apply, splitSum_nil, muSum_apply, splitSum_nil, splitSum_nil, Path.comp_nil, h,
    smul_zero, smul_zero, sub_zero, h', Int.negOnePow_zero, Units.val_one, one_smul]

theorem opDiff_nil (φ : operators Q X Y m) (hφ : φ.1 X .nil = 0) :
    (opDiff A φ).1 X .nil = 0 :=
  (opDiff_apply_nil A φ).trans ((isArrowLinear_mu A).eq_zero .nil _ hφ .nil)

theorem mem_operators_of_eq {f : ∀ Z, Path Z X → Q.Hom Z Y} (h : m = n)
    (hf : f ∈ operators Q X Y m) : f ∈ operators Q X Y n := h ▸ hf

theorem opDiff_congr {φ : operators Q X Y m} {ψ : operators Q X Y n} (h : m = n)
    (h' : φ.1 = ψ.1) : (opDiff A φ).1 = (opDiff A ψ).1 := by
  subst h
  rw [Subtype.ext h']

theorem opComp_congr {φ : operators Q X Y m} {φ' : operators Q X Y n} (ψ : operators Q Y Z l)
    (h : m = n) (h' : φ.1 = φ'.1) : (opComp φ ψ).1 = (opComp φ' ψ).1 := by
  subst h
  rw [Subtype.ext h']

variable (Q) in
/-- The functions of the paths that end in `X` with values in the morphisms to `Y`. -/
abbrev PathFun (X Y : Q.Obj) := ∀ Z : Q.Obj, Path Z X → Q.Hom Z Y

variable (Q) in
/-- The pairs of an operator of degree `n` that vanishes on the empty path and an operator of degree
`n - 1`. -/
def pairs (X Y : Q.Obj) (n : ℤ) : Submodule K (PathFun Q X Y × PathFun Q X Y) :=
  (operators Q X Y n ⊓ LinearMap.ker ((LinearMap.proj .nil : (Path X X → Q.Hom X Y) →ₗ[K] _) ∘ₗ
    LinearMap.proj X)).prod (operators Q X Y (n - 1))

/-- The first operator of a pair. -/
def pairs.fst : pairs Q X Y n →ₗ[K] operators Q X Y n :=
  ((LinearMap.fst K _ _).domRestrict _).codRestrict _ fun x => x.2.1.1

/-- The second operator of a pair. -/
def pairs.snd : pairs Q X Y n →ₗ[K] operators Q X Y (n - 1) :=
  ((LinearMap.snd K _ _).domRestrict _).codRestrict _ fun x => x.2.2

theorem pairs.fst_nil (x : pairs Q X Y n) : (fst x).1 X .nil = 0 := x.2.1.2

/-- The differential of pairs. -/
def pairDiff : pairs Q X Y n →ₗ[K] pairs Q X Y (n + 1) :=
  LinearMap.codRestrict _ (LinearMap.prod ((Submodule.subtype _) ∘ₗ opDiff A ∘ₗ pairs.fst)
    ((Submodule.subtype _) ∘ₗ opDiff A ∘ₗ pairs.snd +
      (n.negOnePow : ℤ) • (Submodule.subtype _) ∘ₗ pairs.fst)) fun x =>
    ⟨⟨(opDiff A (pairs.fst x)).2, opDiff_nil A _ (pairs.fst_nil x)⟩, by
      exact add_mem (mem_operators_of_eq (by ring) (opDiff A (pairs.snd x)).2)
        (zsmul_mem (mem_operators_of_eq (by ring) (pairs.fst x).2) _)⟩

/-- The product of pairs. -/
def pairProd : pairs Q X Y n →ₗ[K] pairs Q Y Z m →ₗ[K] pairs Q X Z (n + m) :=
  LinearMap.mk₂ K (fun x y => ⟨((opComp (pairs.fst x) (pairs.fst y)).1,
      (opComp (pairs.snd x) (pairs.fst y)).1),
    ⟨(opComp (pairs.fst x) (pairs.fst y)).2, opComp_nil _ _ (pairs.fst_nil x)⟩,
      mem_operators_of_eq (by ring) (opComp (pairs.snd x) (pairs.fst y)).2⟩)
    (fun x x' y => by
      refine Subtype.ext (Prod.ext ?_ ?_) <;> simp only [map_add, LinearMap.add_apply] <;> rfl)
    (fun c x y => by
      refine Subtype.ext (Prod.ext ?_ ?_) <;> simp only [map_smul, LinearMap.smul_apply] <;> rfl)
    (fun x y y' => by
      refine Subtype.ext (Prod.ext ?_ ?_) <;> simp only [map_add] <;> rfl)
    fun c x y => by
      refine Subtype.ext (Prod.ext ?_ ?_) <;> simp only [map_smul] <;> rfl

theorem pairDiff_pairDiff (x : pairs Q X Y n) : (pairDiff A (pairDiff A x)).1 = 0 := by
  refine Prod.ext (opDiff_opDiff A (pairs.fst x)) ?_
  let ω : operators Q X Y n := ⟨_, mem_operators_of_eq (by ring) (opDiff A (pairs.snd x)).2⟩
  have h₁ : (opDiff A (pairs.snd (pairDiff A x))).1 =
      (opDiff A (ω + (n.negOnePow : ℤ) • pairs.fst x)).1 := opDiff_congr A (by ring) rfl
  have h₂ : (opDiff A ω).1 = (opDiff A (opDiff A (pairs.snd x))).1 := opDiff_congr A (by ring) rfl
  change (opDiff A (pairs.snd (pairDiff A x))).1 +
    ((n + 1).negOnePow : ℤ) • (opDiff A (pairs.fst x)).1 = 0
  rw [h₁, map_add, map_zsmul, Submodule.coe_add, h₂, opDiff_opDiff, negOnePow_succ, neg_smul,
    zero_add]
  exact add_neg_cancel _

theorem pairDiff_pairProd (x : pairs Q X Y n) (y : pairs Q Y Z m) :
    (pairDiff A (pairProd x y)).1 = (pairProd x (pairDiff A y)).1 +
      (m.negOnePow : ℤ) • (pairProd (pairDiff A x) y).1 := by
  refine Prod.ext (opDiff_opComp A (pairs.fst x) (pairs.fst y) (pairs.fst_nil y)) ?_
  let ω : operators Q X Y n := ⟨_, mem_operators_of_eq (by ring) (opDiff A (pairs.snd x)).2⟩
  have h₁ : (opDiff A (pairs.snd (pairProd x y))).1 =
      (opDiff A (opComp (pairs.snd x) (pairs.fst y))).1 := opDiff_congr A (by ring) rfl
  have h₂ : (opComp (pairs.snd (pairDiff A x)) (pairs.fst y)).1 =
      (opComp (ω + (n.negOnePow : ℤ) • pairs.fst x) (pairs.fst y)).1 :=
    opComp_congr _ (by ring) rfl
  have h₃ : (opComp ω (pairs.fst y)).1 = (opComp (opDiff A (pairs.snd x)) (pairs.fst y)).1 :=
    opComp_congr _ (by ring) rfl
  change (opDiff A (pairs.snd (pairProd x y))).1 +
    ((n + m).negOnePow : ℤ) • (opComp (pairs.fst x) (pairs.fst y)).1 =
      (opComp (pairs.snd x) (opDiff A (pairs.fst y))).1 +
        (m.negOnePow : ℤ) • (opComp (pairs.snd (pairDiff A x)) (pairs.fst y)).1
  rw [h₁, opDiff_opComp A _ _ (pairs.fst_nil y), h₂, map_add, map_zsmul, LinearMap.add_apply,
    Submodule.coe_add, h₃, smul_add, add_assoc]
  refine congrArg _ (congrArg _ ?_)
  exact ((negOnePow_smul_smul m n _).trans
    (congrArg (· • _) (negOnePow_eq_of_even ⟨0, by ring⟩))).symm

theorem pairProd_pairProd (x : pairs Q X Y n) (y : pairs Q Y Z m) (z : pairs Q Z W l) :
    (pairProd (pairProd x y) z).1 = (pairProd x (pairProd y z)).1 := by
  have h : (opComp (pairs.snd (pairProd x y)) (pairs.fst z)).1 =
      (opComp (opComp (pairs.snd x) (pairs.fst y)) (pairs.fst z)).1 :=
    opComp_congr _ (by ring) rfl
  exact Prod.ext (opComp_assoc _ _ _ (pairs.fst_nil y)).symm
    (h.trans (opComp_assoc _ _ _ (pairs.fst_nil y)).symm)

theorem iSupIndep_pairs (X Y : Q.Obj) : iSupIndep (pairs Q X Y) := by
  refine fun n => Submodule.disjoint_def.2 fun x hx hx' => ?_
  have h : ∀ (Z : Q.Obj) (f : PathFun Q X Y × PathFun Q X Y →ₗ[K] Q.Hom Z Y) (k : ℤ),
      (∀ j, ∀ y ∈ pairs Q X Y j, f y ∈ Q.homDeg Z Y (j + k)) → f x = 0 := fun Z f k hf => by
    have h' : ⨆ (j) (_ : j ≠ n), pairs Q X Y j ≤
        (⨆ (j) (_ : j ≠ n), Q.homDeg Z Y (j + k)).comap f := iSup₂_le fun j hj y hy =>
      Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem hj (hf j y hy))
    exact Submodule.disjoint_def.1 (((Q.isInternal Z Y).submodule_iSupIndep.comp
      (add_left_injective k)) n) (f x) (hf n x hx) (h' hx')
  refine Prod.ext (funext fun Z => funext fun t => ?_) (funext fun Z => funext fun t => ?_)
  · refine h Z (LinearMap.proj t ∘ₗ LinearMap.proj Z ∘ₗ LinearMap.fst K _ _) (shiftedSign t + 1)
      fun j y hy => ?_
    have h' := (hy.1.1 Z).2 t
    rwa [add_comm (shiftedSign t), add_assoc] at h'
  · refine h Z (LinearMap.proj t ∘ₗ LinearMap.proj Z ∘ₗ LinearMap.snd K _ _) (shiftedSign t)
      fun j y hy => ?_
    have h' := (hy.2 Z).2 t
    rwa [add_assoc, sub_add_cancel, add_comm] at h'

/-- **The differential graded category of pairs of operators.** -/
abbrev rectification : Pieces.{w, u} K where
  Obj := Q.Obj
  E X Y := PathFun Q X Y × PathFun Q X Y
  C := pairs Q
  indep := iSupIndep_pairs
  d := pairDiff A
  prod := pairProd
  d_d := pairDiff_pairDiff A
  d_prod := pairDiff_pairProd A
  prod_prod := pairProd_pairProd

end

end ChainFactorization
