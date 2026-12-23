/-
Evaluation of the 2-morphisms of the Kac–Moody 2-categories in an action on a category.
-/
import Canon.Bridge.Proofs.KacMoody.RouquierTranslate
import Canon.Lemmas.Bicategory.PresentedEval
import Canon.Lemmas.KacMoody.FixedPoint.Torsion
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Action.Evaluation

/-!
# Actions of the generators and the relations of `KacMoody.A`

An action of the dots, crossings, units and counits by natural transformations gives a functor
model of the generators of `KacMoody.A`: the further generators act by the chosen inverses of
the comparisons. If the action satisfies the quiver Hecke relations, the zigzags and the
invertibility of the comparisons on objects with weights in an arbitrary group `X`, then all the
relations of `KacMoody.A` act by zero.

## Main definitions

* `KacMoody.ActionBridge.model`: the functor model of an action.
* `KacMoody.ActionBridge.IsRepresentation`: the hypotheses, for weights in `X`.

## Main statements

* `KacMoody.ActionBridge.IsRepresentation.eval_eq_zero`: the relations of `A` act by zero.
-/

noncomputable section

open CategoryTheory

namespace KacMoody.ActionBridge

open PresentedBicategory RouquierBridge
open Canon (SignedIndex)
open Canon.TwoKacMoody (Action)

universe u v w v' w'

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k]
  {C : Type v'} [Category.{w'} C] [Preadditive C] [Linear k C] (A : Action k C I)
  (α : I → X) (h : I → X →+ ℤ)

open scoped Classical in
/-- The morphism of a generator of `A` at an object. -/
def app : ∀ (g : Gen I X (InvGen h)) (M : C),
    wordObj (fun l => A.G (toSigned l)) (Gen.dom (invDom h) g) M ⟶
      wordObj (fun l => A.G (toSigned l)) (Gen.cod (invCod h) g) M
  | Sum.inl (i, _), M => (A.dot i).app M
  | Sum.inr (Sum.inl (i, j, _)), M => (A.cross i j).app M
  | Sum.inr (Sum.inr (Sum.inl (i, _))), M => (A.unit i).app M
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, _)))), M => (A.counit i).app M
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, j, lam))))), M =>
      if e : i = j then e ▸ (A.entries (h i lam) i M).crossInv else A.sigmaInv i j M
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨(i, lam), n⟩))))), M =>
      (A.entries (h i lam) i M).cupInv n
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨(i, lam), n⟩))))), M =>
      (A.entries (h i lam) i M).capInv n

/-- The functor model of an action. -/
def model : FunctorModel k (Gen.dom (invDom h) : Gen I X (InvGen h) → List (Letter I))
    (Gen.cod (invCod h)) C where
  map l := A.G (toSigned l)
  app := app A h

/-- The quiver Hecke relations with parameters `Q`, the zigzags and the invertibility of the
comparisons hold at every object with a weight in `X`, and the functors move weights by the
roots. -/
structure IsRepresentation (Q : I → I → MvPolynomial (Fin 2) k)
    (HasWeight : C → X → Prop) : Prop where
  map_weight : ∀ l {M x}, HasWeight M x → HasWeight ((A.G (toSigned l)).obj M) (act α l x)
  zigzag_pos : ∀ i {M x}, HasWeight M x →
    (A.G (.pos i)).map (A.unitApp i M) ≫ A.counitApp i ((A.G (.pos i)).obj M) = 𝟙 _
  zigzag_neg : ∀ i {M x}, HasWeight M x →
    A.unitApp i ((A.G (.neg i)).obj M) ≫ (A.G (.neg i)).map (A.counitApp i M) = 𝟙 _
  nilHecke_left : ∀ i {M x}, HasWeight M x →
    (A.dot i).app ((A.G (.pos i)).obj M) ≫ A.crossApp i i M -
      A.crossApp i i M ≫ (A.G (.pos i)).map ((A.dot i).app M) = 𝟙 _
  nilHecke_right : ∀ i {M x}, HasWeight M x →
    A.crossApp i i M ≫ (A.dot i).app ((A.G (.pos i)).obj M) -
      (A.G (.pos i)).map ((A.dot i).app M) ≫ A.crossApp i i M = 𝟙 _
  dotSlide_left : ∀ i j, i ≠ j → ∀ {M x}, HasWeight M x →
    (A.dot i).app ((A.G (.pos j)).obj M) ≫ A.crossApp i j M =
      A.crossApp i j M ≫ (A.G (.pos j)).map ((A.dot i).app M)
  dotSlide_right : ∀ i j, i ≠ j → ∀ {M x}, HasWeight M x →
    (A.G (.pos i)).map ((A.dot j).app M) ≫ A.crossApp i j M =
      A.crossApp i j M ≫ (A.dot j).app ((A.G (.pos i)).obj M)
  cross_square : ∀ i j {M x}, HasWeight M x →
    A.crossApp i j M ≫ A.crossApp j i M = A.evalTwo (Q i j) i j M
  braid : ∀ i j l, (i = l → i = j) → ∀ {M x}, HasWeight M x →
    A.crossApp i j ((A.G (.pos l)).obj M) ≫ (A.G (.pos j)).map (A.crossApp i l M) ≫
        A.crossApp j l ((A.G (.pos i)).obj M) =
      (A.G (.pos i)).map (A.crossApp j l M) ≫ A.crossApp i l ((A.G (.pos j)).obj M) ≫
        (A.G (.pos l)).map (A.crossApp i j M)
  braid_difference : ∀ i j, i ≠ j → ∀ {M x}, HasWeight M x →
    A.crossApp i j ((A.G (.pos i)).obj M) ≫ (A.G (.pos j)).map (A.crossApp i i M) ≫
        A.crossApp j i ((A.G (.pos i)).obj M) -
      (A.G (.pos i)).map (A.crossApp j i M) ≫ A.crossApp i i ((A.G (.pos j)).obj M) ≫
        (A.G (.pos i)).map (A.crossApp i j M) = A.evalDiff (Q i j) i j M
  isIso_sigma : ∀ i j, i ≠ j → ∀ {M x}, HasWeight M x → IsIso (A.sigma i j M)
  exists_inverse : ∀ i {M x}, HasWeight M x →
    ∃ e : A.Entries i M, Action.IsInverse (h i x) e

variable {A α h}

/-- The value of the inverse generator of equal colours. -/
theorem app_psi_self (i : I) (lam : X) (M : C) :
    app A h (Gen.extra (Sum.inl (i, i, lam))) M = (A.entries (h i lam) i M).crossInv := by
  simp [app, Gen.extra]; rfl

/-- The value of the inverse generator of distinct colours. -/
theorem app_psi_of_ne {i j : I} (hij : i ≠ j) (lam : X) (M : C) :
    app A h (Gen.extra (Sum.inl (i, j, lam))) M = A.sigmaInv i j M := by
  simp [app, Gen.extra, hij]; rfl

namespace IsRepresentation

variable {Q : I → I → MvPolynomial (Fin 2) k} {HasWeight : C → X → Prop}
  (hA : IsRepresentation A α h Q HasWeight)
include hA

/-- The model of a representation is weighted. -/
theorem isWeighted : (model A h).IsWeighted (act α) (Gen.reg (invReg h)) HasWeight where
  map_weight := hA.map_weight
  natural g {M N} hM hN f := by
    rcases g with ⟨i, lam⟩ | ⟨i, j, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩ | e
    · exact (A.dot i).naturality f
    · exact (A.cross i j).naturality f
    · exact (A.unit i).naturality f
    · exact (A.counit i).naturality f
    rcases e with ⟨i, j, lam⟩ | ⟨⟨i, lam⟩, n⟩ | ⟨⟨i, lam⟩, n⟩
    · show (A.G (.neg j)).map ((A.G (.pos i)).map f) ≫ app A h (Gen.extra (Sum.inl (i, j, lam))) N =
        app A h (Gen.extra (Sum.inl (i, j, lam))) M ≫ (A.G (.pos i)).map ((A.G (.neg j)).map f)
      by_cases e : i = j
      · subst e
        rw [app_psi_self, app_psi_self]
        exact (Action.entries_spec (hA.exists_inverse i hM)).crossInv_natural
          (Action.entries_spec (hA.exists_inverse i hN)) f
      · rw [app_psi_of_ne e, app_psi_of_ne e]
        have := hA.isIso_sigma i j e hM
        have := hA.isIso_sigma i j e hN
        have key : (A.G (.neg j)).map ((A.G (.pos i)).map f) ≫ A.sigmaInv i j N =
            A.sigmaInv i j M ≫ (A.G (.pos i)).map ((A.G (.neg j)).map f) := by
          rw [Action.sigmaInv, dif_pos ‹_›, Action.sigmaInv, dif_pos ‹_›, IsIso.comp_inv_eq,
            Category.assoc, IsIso.eq_inv_comp]
          exact (A.sigma_naturality i j f).symm
        exact key
    · exact (Action.entries_spec (hA.exists_inverse i hM)).cupInv_natural
        (Action.entries_spec (hA.exists_inverse i hN)) f n
    · exact (Action.entries_spec (hA.exists_inverse i hM)).capInv_natural
        (Action.entries_spec (hA.exists_inverse i hN)) f n

end IsRepresentation

section layers

variable (lam : X)

/-- A dot on the left is a diagram. -/
theorem mem_dot (i : I) (v : List (Letter I)) :
    gen k α lam [] (Gen.dot i) v ∈
        (cells k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))) lam
        ((1, i) :: v) ((1, i) :: v) :=
  gen_dot_mem_cells lam [] i v

/-- A dot on the right of one strand is a diagram. -/
theorem mem_dot_right (l : Letter I) (i : I) (v : List (Letter I)) :
    gen k α lam [l] (Gen.dot i) v ∈
        (cells k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))) lam
        (l :: (1, i) :: v) (l :: (1, i) :: v) :=
  gen_dot_mem_cells lam [l] i v

/-- A dot on the right of two strands is a diagram. -/
theorem mem_dot_right_right (l l' : Letter I) (i : I) (v : List (Letter I)) :
    gen k α lam [l, l'] (Gen.dot i) v ∈
      (cells k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))) lam
      (l :: l' :: (1, i) :: v) (l :: l' :: (1, i) :: v) :=
  gen_dot_mem_cells lam [l, l'] i v

/-- A crossing on the left is a diagram. -/
theorem mem_cross (i j : I) (v : List (Letter I)) :
    gen k α lam [] (Gen.cross i j) v ∈
      (cells k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))) lam
      ((1, i) :: (1, j) :: v) ((1, j) :: (1, i) :: v) :=
  gen_cross_mem_cells lam [] i j v

/-- A crossing on the right of one strand is a diagram. -/
theorem mem_cross_right (l : Letter I) (i j : I) (v : List (Letter I)) :
    gen k α lam [l] (Gen.cross i j) v ∈
      (cells k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))) lam
      (l :: (1, i) :: (1, j) :: v) (l :: (1, j) :: (1, i) :: v) :=
  gen_cross_mem_cells lam [l] i j v

/-- A unit on the left is a diagram. -/
theorem mem_unit (i : I) (v : List (Letter I)) :
    gen k α lam [] (Gen.unit i) v ∈
        (cells k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))) lam v
        ((-1, i) :: (1, i) :: v) :=
  gen_unit_mem_cells lam [] i v

/-- A unit on the right of one strand is a diagram. -/
theorem mem_unit_right (l : Letter I) (i : I) (v : List (Letter I)) :
    gen k α lam [l] (Gen.unit i) v ∈
        (cells k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))) lam
        (l :: v) (l :: (-1, i) :: (1, i) :: v) :=
  gen_unit_mem_cells lam [l] i v

/-- A counit on the left is a diagram. -/
theorem mem_counit (i : I) (v : List (Letter I)) :
    gen k α lam [] (Gen.counit i) v ∈
        (cells k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))) lam
        ((1, i) :: (-1, i) :: v) v :=
  gen_counit_mem_cells lam [] i v

/-- A counit on the right of one strand is a diagram. -/
theorem mem_counit_right (l : Letter I) (i : I) (v : List (Letter I)) :
    gen k α lam [l] (Gen.counit i) v ∈
        (cells k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))) lam
        (l :: (1, i) :: (-1, i) :: v) (l :: v) :=
  gen_counit_mem_cells lam [l] i v

/-- A counit on the right of two strands is a diagram. -/
theorem mem_counit_right_right (l l' : Letter I) (i : I) (v : List (Letter I)) :
    gen k α lam [l, l'] (Gen.counit i) v ∈
      (cells k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))) lam
      (l :: l' :: (1, i) :: (-1, i) :: v) (l :: l' :: v) :=
  gen_counit_mem_cells lam [l, l'] i v

end layers

section values

variable (M : C) (lam : X)

/-- The value of a stack of combinations of diagrams with known values. -/
theorem eval_mul_eq {x y z : List (Letter I)} {m n : PreCell k (Letter I) (Gen I X (InvGen h))}
    (hm : m ∈ cells k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))
      lam x y)
    (hn : n ∈ cells k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))
      lam y z)
    {f : wordObj (model A h).map x M ⟶ wordObj (model A h).map y M}
    {g : wordObj (model A h).map y M ⟶ wordObj (model A h).map z M}
    (hf : (FunctorModel.eval (model A h)) M x y m = f)
    (hg : (FunctorModel.eval (model A h)) M y z n = g) : (FunctorModel.eval (model A h)) M x z
    (m * n) = f ≫ g := by
  rw [FunctorModel.eval_mul _ M hm hn, hf, hg]

/-- The value of a dot on the left of some strands. -/
theorem eval_dot (i : I) (v : List (Letter I)) :
    (FunctorModel.eval (model A h)) M ((1, i) :: v) ((1, i) :: v) (gen k α lam [] (Gen.dot i) v) =
      (A.dot i).app (wordObj (model A h).map v M) :=
  eq_of_heq ((model A h).eval_ι_heq M [] _ v rfl rfl)

/-- The value of a dot on the right of one strand. -/
theorem eval_dot_right (l : Letter I) (i : I) (v : List (Letter I)) :
    (FunctorModel.eval (model A h)) M (l :: (1, i) :: v) (l :: (1, i) :: v)
    (gen k α lam [l] (Gen.dot i) v) =
      (A.G (toSigned l)).map ((A.dot i).app (wordObj (model A h).map v M)) :=
  eq_of_heq ((model A h).eval_ι_heq M [l] _ v rfl rfl)

/-- The value of a dot on the right of two strands. -/
theorem eval_dot_right_right (l l' : Letter I) (i : I) :
    (FunctorModel.eval (model A h)) M [l, l', (1, i)] [l, l', (1, i)]
    (gen k α lam [l, l'] (Gen.dot i) []) =
      (A.G (toSigned l)).map ((A.G (toSigned l')).map ((A.dot i).app M)) :=
  eq_of_heq ((model A h).eval_ι_heq M [l, l'] _ [] rfl rfl)

/-- The value of a power of a dot on the left. -/
theorem eval_dot_pow (i : I) (v : List (Letter I)) (n : ℕ) :
    (FunctorModel.eval (model A h)) M ((1, i) :: v) ((1, i) :: v)
    (gen k α lam [] (Gen.dot i) v ^ n) =
      (A.dotPow i n).app (wordObj (model A h).map v M) := by
  induction n with
  | zero => rw [pow_zero, FunctorModel.eval_one, Action.dotPow_zero]; rfl
  | succ n ih =>
    rw [pow_succ, Action.dotPow_succ_app]
    exact eval_mul_eq M lam (pow_mem_cells (mem_dot lam i v) n)
      (mem_dot lam i v) ih (eval_dot M lam i v)

/-- The value of a power of a dot on the right of one strand. -/
theorem eval_dot_right_pow (l : Letter I) (i : I) (v : List (Letter I)) (n : ℕ) :
    (FunctorModel.eval (model A h)) M (l :: (1, i) :: v) (l :: (1, i) :: v)
    (gen k α lam [l] (Gen.dot i) v ^ n) =
      (A.G (toSigned l)).map ((A.dotPow i n).app (wordObj (model A h).map v M)) := by
  induction n with
  | zero =>
    rw [pow_zero, FunctorModel.eval_one, Action.dotPow_zero, NatTrans.id_app,
      CategoryTheory.Functor.map_id]
    rfl
  | succ n ih =>
    rw [pow_succ, Action.dotPow_succ_app, Functor.map_comp]
    exact eval_mul_eq M lam (pow_mem_cells (mem_dot_right lam l i v) n)
      (mem_dot_right lam l i v) ih (eval_dot_right M lam l i v)

/-- The value of a power of a dot on the right of two strands. -/
theorem eval_dot_right_right_pow (l l' : Letter I) (i : I) (n : ℕ) :
    (FunctorModel.eval (model A h)) M [l, l', (1, i)] [l, l', (1, i)]
    (gen k α lam [l, l'] (Gen.dot i) [] ^ n) =
      (A.G (toSigned l)).map ((A.G (toSigned l')).map ((A.dotPow i n).app M)) := by
  induction n with
  | zero =>
    rw [pow_zero, FunctorModel.eval_one, Action.dotPow_zero, NatTrans.id_app,
      CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
    rfl
  | succ n ih =>
    rw [pow_succ, Action.dotPow_succ_app, Functor.map_comp, Functor.map_comp]
    exact eval_mul_eq M lam (pow_mem_cells (mem_dot_right_right lam l l' i []) n)
      (mem_dot_right_right lam l l' i []) ih (eval_dot_right_right M lam l l' i)

/-- The value of a crossing on the left of some strands. -/
theorem eval_cross (i j : I) (v : List (Letter I)) :
    (FunctorModel.eval (model A h)) M ((1, i) :: (1, j) :: v) ((1, j) :: (1, i) :: v)
    (gen k α lam [] (Gen.cross i j) v) =
      A.crossApp i j (wordObj (model A h).map v M) :=
  eq_of_heq ((model A h).eval_ι_heq M [] _ v rfl rfl)

/-- The value of a crossing on the right of one strand. -/
theorem eval_cross_right (l : Letter I) (i j : I) (v : List (Letter I)) :
    (FunctorModel.eval (model A h)) M (l :: (1, i) :: (1, j) :: v) (l :: (1, j) :: (1, i) :: v)
        (gen k α lam [l] (Gen.cross i j) v) =
      (A.G (toSigned l)).map (A.crossApp i j (wordObj (model A h).map v M)) :=
  eq_of_heq ((model A h).eval_ι_heq M [l] _ v rfl rfl)

/-- The value of a unit with words on its sides. -/
theorem eval_unit (i : I) (v : List (Letter I)) :
    (FunctorModel.eval (model A h)) M v ((-1, i) :: (1, i) :: v) (gen k α lam [] (Gen.unit i) v) =
      A.unitApp i (wordObj (model A h).map v M) :=
  eq_of_heq ((model A h).eval_ι_heq M [] _ v rfl rfl)

/-- The value of a unit on the right of one strand. -/
theorem eval_unit_right (l : Letter I) (i : I) :
    (FunctorModel.eval (model A h)) M [l] [l, (-1, i), (1, i)] (gen k α lam [l] (Gen.unit i) []) =
      (A.G (toSigned l)).map (A.unitApp i M) :=
  eq_of_heq ((model A h).eval_ι_heq M [l] _ [] rfl rfl)

/-- The value of a counit on the left of some strands. -/
theorem eval_counit (i : I) (v : List (Letter I)) :
    (FunctorModel.eval (model A h)) M ((1, i) :: (-1, i) :: v) v (gen k α lam [] (Gen.counit i) v) =
      A.counitApp i (wordObj (model A h).map v M) :=
  eq_of_heq ((model A h).eval_ι_heq M [] _ v rfl rfl)

/-- The value of a counit on the right of one strand. -/
theorem eval_counit_right (l : Letter I) (i : I) :
    (FunctorModel.eval (model A h)) M [l, (1, i), (-1, i)] [l] (gen k α lam [l] (Gen.counit i) []) =
      (A.G (toSigned l)).map (A.counitApp i M) :=
  eq_of_heq ((model A h).eval_ι_heq M [l] _ [] rfl rfl)

/-- The value of a counit on the right of two strands. -/
theorem eval_counit_right_right (l l' : Letter I) (i : I) :
    (FunctorModel.eval (model A h)) M [l, l', (1, i), (-1, i)] [l, l']
    (gen k α lam [l, l'] (Gen.counit i) []) =
      (A.G (toSigned l)).map ((A.G (toSigned l')).map (A.counitApp i M)) :=
  eq_of_heq ((model A h).eval_ι_heq M [l, l'] _ [] rfl rfl)

/-- The value of a sideways crossing. -/
theorem eval_sigma (i j : I) :
    (FunctorModel.eval (model A h)) M [(1, i), (-1, j)] [(-1, j), (1, i)] (sigma k α lam i j) =
    A.sigma i j M := by
  exact (eval_mul_eq M lam (mul_mem_cells (mem_unit lam j [(1, i), (-1, j)])
      (mem_cross_right lam (-1, j) j i [(-1, j)]))
    (mem_counit_right_right lam (-1, j) (1, i) j [])
    (eval_mul_eq M lam (mem_unit lam j [(1, i), (-1, j)])
      (mem_cross_right lam (-1, j) j i [(-1, j)]) (eval_unit M lam j _)
      (eval_cross_right M lam _ j i _))
    (eval_counit_right_right M lam _ _ j)).trans (Category.assoc _ _ _)

/-- The value of `ψ` for equal colours. -/
theorem eval_psi_self (i : I) :
    (FunctorModel.eval (model A h)) M [(-1, i), (1, i)] [(1, i), (-1, i)] (psi k h lam i i) =
      (A.entries (h i lam) i M).crossInv := by
  rw [← app_psi_self, psi]
  exact eq_of_heq ((model A h).eval_ι_heq M [] (Gen.extra (Sum.inl (i, i, lam))) [] rfl rfl)

/-- The value of `ψ` for distinct colours. -/
theorem eval_psi_of_ne {i j : I} (hij : i ≠ j) :
    (FunctorModel.eval (model A h)) M [(-1, j), (1, i)] [(1, i), (-1, j)] (psi k h lam i j) =
    A.sigmaInv i j M := by
  rw [← app_psi_of_ne hij lam M, psi]
  exact eq_of_heq ((model A h).eval_ι_heq M [] (Gen.extra (Sum.inl (i, j, lam))) [] rfl rfl)

/-- The value of `φ`. -/
theorem eval_phi (i : I) (n : Fin (h i lam).toNat) :
    (FunctorModel.eval (model A h)) M [] [(1, i), (-1, i)] (phi k h lam i n) =
    (A.entries (h i lam) i M).cupInv n :=
  eq_of_heq ((model A h).eval_ι_heq M [] _ [] rfl rfl)

/-- The value of `χ`. -/
theorem eval_chi (i : I) (n : Fin (-h i lam).toNat) :
    (FunctorModel.eval (model A h)) M [(-1, i), (1, i)] [] (chi k h lam i n) =
    (A.entries (h i lam) i M).capInv n :=
  eq_of_heq ((model A h).eval_ι_heq M [] _ [] rfl rfl)

/-- The value of a counit after dots. -/
theorem eval_dot_pow_counit (i : I) (n : ℕ) :
    (FunctorModel.eval (model A h)) M [(1, i), (-1, i)] []
        (gen k α lam [] (Gen.dot i) [(-1, i)] ^ n * gen k α lam [] (Gen.counit i) []) =
      A.dottedCounit i n M := by
  exact eval_mul_eq M lam (pow_mem_cells (mem_dot lam i [(-1, i)]) n)
    (mem_counit lam i []) (eval_dot_pow M lam i _ n) (eval_counit M lam i [])

/-- The value of a unit before dots. -/
theorem eval_unit_dot_pow (i : I) (n : ℕ) :
    (FunctorModel.eval (model A h)) M [] [(-1, i), (1, i)]
        (gen k α lam [] (Gen.unit i) [] * gen k α lam [(-1, i)] (Gen.dot i) [] ^ n) =
      A.dottedUnit i n M := by
  exact eval_mul_eq M lam (mem_unit lam i [])
    (pow_mem_cells (mem_dot_right lam (-1, i) i []) n) (eval_unit M lam i [])
    (eval_dot_right_pow M lam _ i [] n)

end values

namespace IsRepresentation

variable {Q : I → I → MvPolynomial (Fin 2) k} {HasWeight : C → X → Prop}
  (hA : IsRepresentation A α h Q HasWeight) {lam : X} {M : C} {x y : List (Letter I)}
  {ρ : PreCell k (Letter I) (Gen I X (InvGen h))}
include hA

/-- The common relations act by zero. -/
theorem eval_coreRel (hQ₀ : ∀ i, Q i i = 0)
    (hQs : ∀ i j, MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q i j) = Q j i)
    (hM : HasWeight M lam) (hρ : ρ ∈ coreRel k α Q lam x y) :
    (model A h).eval M x y ρ = 0 := by
  rcases hρ with ⟨i, j, rfl, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl, rfl⟩ |
    ⟨i, j, hij, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ |
    ⟨i, j, l, hil, rfl, rfl, rfl⟩ | ⟨i, j, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ |
    ⟨i, rfl, rfl, rfl⟩
  · rw [map_sub, sub_eq_zero]
    refine (eval_mul_eq M lam (mem_cross lam i j []) (mem_cross lam j i [])
      (eval_cross M lam i j []) (eval_cross M lam j i [])).trans ((hA.cross_square i j hM).trans ?_)
    have hswap : ∀ m : Fin 2 →₀ ℕ, (m.mapDomain (Equiv.swap (0 : Fin 2) 1)) 0 = m 1 ∧
        (m.mapDomain (Equiv.swap (0 : Fin 2) 1)) 1 = m 0 := fun m => by
      constructor
      · conv_lhs => rw [show (0 : Fin 2) = Equiv.swap (0 : Fin 2) 1 1 by simp]
        exact Finsupp.mapDomain_apply (Equiv.injective _) m 1
      · conv_lhs => rw [show (1 : Fin 2) = Equiv.swap (0 : Fin 2) 1 0 by simp]
        exact Finsupp.mapDomain_apply (Equiv.injective _) m 0
    rw [Action.evalTwo, KLRAlgebra.evalTwo, map_sum, ← hQs i j,
      MvPolynomial.support_rename_of_injective (Equiv.injective _),
      Finset.sum_image fun a _ b _ e => Finsupp.mapDomain_injective (Equiv.injective _) e]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [MvPolynomial.coeff_rename_mapDomain _ (Equiv.injective _), map_smul, one_mul,
      (hswap m).1, (hswap m).2]
    refine congrArg _ (Eq.trans ?_
      (eval_mul_eq M lam (pow_mem_cells (mem_dot_right lam (1, i) j []) _)
        (pow_mem_cells (mem_dot lam i [(1, j)]) _)
        (eval_dot_right_pow M lam _ j [] _) (eval_dot_pow M lam i _ _)).symm)
    exact ((A.dotPow i (m 0)).naturality ((A.dotPow j (m 1)).app M)).symm
  · rw [map_sub, sub_eq_zero]
    exact (eval_mul_eq M lam (mem_dot lam i [(1, j)]) (mem_cross lam i j [])
      (eval_dot M lam i _) (eval_cross M lam i j [])).trans ((hA.dotSlide_left i j hij hM).trans
      (eval_mul_eq M lam (mem_cross lam i j []) (mem_dot_right lam (1, j) i [])
        (eval_cross M lam i j []) (eval_dot_right M lam _ i [])).symm)
  · rw [map_sub, sub_eq_zero]
    exact (eval_mul_eq M lam (mem_dot_right lam (1, i) j []) (mem_cross lam i j [])
      (eval_dot_right M lam _ j []) (eval_cross M lam i j [])).trans
      ((hA.dotSlide_right i j hij hM).trans
        (eval_mul_eq M lam (mem_cross lam i j []) (mem_dot lam j [(1, i)])
          (eval_cross M lam i j []) (eval_dot M lam j _)).symm)
  · rw [map_sub, map_sub, sub_eq_zero]
    exact (congrArg₂ (· - ·)
      (eval_mul_eq M lam (mem_dot lam i [(1, i)]) (mem_cross lam i i [])
        (eval_dot M lam i _) (eval_cross M lam i i []))
      (eval_mul_eq M lam (mem_cross lam i i []) (mem_dot_right lam (1, i) i [])
        (eval_cross M lam i i []) (eval_dot_right M lam _ i []))).trans
      ((hA.nilHecke_left i hM).trans ((model A h).eval_one M [(1, i), (1, i)]).symm)
  · rw [map_add, map_sub, FunctorModel.eval_one, ← eq_neg_iff_add_eq_zero, ← neg_sub, neg_inj]
    exact (congrArg₂ (· - ·)
      (eval_mul_eq M lam (mem_cross lam i i []) (mem_dot lam i [(1, i)])
        (eval_cross M lam i i []) (eval_dot M lam i _))
      (eval_mul_eq M lam (mem_dot_right lam (1, i) i []) (mem_cross lam i i [])
        (eval_dot_right M lam _ i []) (eval_cross M lam i i []))).trans (hA.nilHecke_right i hM)
  · rw [map_sub, sub_eq_zero]
    exact (eval_mul_eq M lam (mul_mem_cells (mem_cross lam i j [(1, l)])
        (mem_cross_right lam (1, j) i l [])) (mem_cross lam j l [(1, i)])
      (eval_mul_eq M lam (mem_cross lam i j [(1, l)])
        (mem_cross_right lam (1, j) i l []) (eval_cross M lam i j _)
        (eval_cross_right M lam _ i l [])) (eval_cross M lam j l _)).trans
      ((Category.assoc _ _ _).trans ((hA.braid i j l (fun e => absurd e hil) hM).trans
        ((Category.assoc _ _ _).symm.trans
          (eval_mul_eq M lam (mul_mem_cells (mem_cross_right lam (1, i) j l [])
              (mem_cross lam i l [(1, j)])) (mem_cross_right lam (1, l) i j [])
            (eval_mul_eq M lam (mem_cross_right lam (1, i) j l [])
              (mem_cross lam i l [(1, j)]) (eval_cross_right M lam _ j l [])
              (eval_cross M lam i l _)) (eval_cross_right M lam _ i j [])).symm)))
  · rw [map_sub, map_sub, sub_eq_zero]
    refine (congrArg₂ (· - ·)
      ((eval_mul_eq M lam (mul_mem_cells (mem_cross lam i j [(1, i)])
          (mem_cross_right lam (1, j) i i [])) (mem_cross lam j i [(1, i)])
        (eval_mul_eq M lam (mem_cross lam i j [(1, i)])
          (mem_cross_right lam (1, j) i i []) (eval_cross M lam i j _)
          (eval_cross_right M lam _ i i [])) (eval_cross M lam j i _)).trans (Category.assoc _ _ _))
      ((eval_mul_eq M lam (mul_mem_cells (mem_cross_right lam (1, i) j i [])
          (mem_cross lam i i [(1, j)])) (mem_cross_right lam (1, i) i j [])
        (eval_mul_eq M lam (mem_cross_right lam (1, i) j i [])
          (mem_cross lam i i [(1, j)]) (eval_cross_right M lam _ j i [])
          (eval_cross M lam i i _)) (eval_cross_right M lam _ i j [])).trans
            (Category.assoc _ _ _))).trans ?_
    by_cases hij : i = j
    · subst hij
      rw [hQ₀ i]
      simp only [KLRAlgebra.divDiff, MvPolynomial.support_zero, Finset.sum_empty, map_zero]
      exact sub_eq_zero.2 (hA.braid i i i (fun e => e) hM)
    refine (hA.braid_difference i j hij hM).trans ?_
    rw [Action.evalDiff, KLRAlgebra.divDiff, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_smul, map_sum]
    refine congrArg _ (Finset.sum_congr rfl fun n _ => ?_)
    rw [one_mul]
    exact (eval_mul_eq M lam (mul_mem_cells
        (pow_mem_cells (mem_dot lam i [(1, j), (1, i)]) _)
        (pow_mem_cells (mem_dot_right_right lam (1, i) (1, j) i []) _))
      (pow_mem_cells (mem_dot_right lam (1, i) j [(1, i)]) _)
      (eval_mul_eq M lam (pow_mem_cells (mem_dot lam i [(1, j), (1, i)]) _)
        (pow_mem_cells (mem_dot_right_right lam (1, i) (1, j) i []) _)
        (eval_dot_pow M lam i _ n) (eval_dot_right_right_pow M lam _ _ i _))
      (eval_dot_right_pow M lam _ j _ _)).symm
  · rw [map_sub, sub_eq_zero]
    exact (eval_mul_eq M lam (mem_unit_right lam (1, i) i [])
      (mem_counit lam i [(1, i)]) (eval_unit_right M lam _ i)
      (eval_counit M lam i _)).trans ((hA.zigzag_pos i hM).trans
          ((model A h).eval_one M [(1, i)]).symm)
  · rw [map_sub, sub_eq_zero]
    refine (eval_mul_eq M lam (mem_unit lam i [(-1, i)])
      (mem_counit_right lam (-1, i) i []) (eval_unit M lam i _)
      (eval_counit_right M lam _ i)).trans ?_
    rw [FunctorModel.eval_one]
    exact hA.zigzag_neg i hM

/-- The inversion relations act by zero. -/
theorem eval_invRel (hM : HasWeight M lam) (hρ : ρ ∈ invRel k α h lam x y) :
    (model A h).eval M x y ρ = 0 := by
  have hi := fun i => Action.entries_spec (hA.exists_inverse i hM)
  have hlt (d : ℤ) (n : Fin d.toNat) : ((n : ℕ) : ℤ) < d := by have := n.isLt; omega
  rcases hρ with ⟨i, j, hij, rfl, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ |
    ⟨i, rfl, rfl, rfl⟩ | ⟨i, n, rfl, rfl, rfl⟩ | ⟨i, n, rfl, rfl, rfl⟩ |
    ⟨i, m, n, hmn, rfl, rfl, rfl⟩ | ⟨i, n, rfl, rfl, rfl⟩ | ⟨i, n, rfl, rfl, rfl⟩ |
    ⟨i, n, rfl, rfl, rfl⟩ | ⟨i, m, n, hmn, rfl, rfl, rfl⟩ | ⟨i, n, rfl, rfl, rfl⟩
  · have := hA.isIso_sigma i j hij hM
    rw [map_sub, FunctorModel.eval_mul _ M (sigma_mem_cells lam i j) (psi_mem_cells h lam i j),
      eval_sigma, eval_psi_of_ne M lam hij, FunctorModel.eval_one, sub_eq_zero, Action.sigmaInv,
      dif_pos this]
    exact IsIso.hom_inv_id (A.sigma i j M)
  · have := hA.isIso_sigma i j hij hM
    rw [map_sub, FunctorModel.eval_mul _ M (psi_mem_cells h lam i j) (sigma_mem_cells lam i j),
      eval_sigma, eval_psi_of_ne M lam hij, FunctorModel.eval_one, sub_eq_zero, Action.sigmaInv,
      dif_pos this]
    exact IsIso.inv_hom_id (A.sigma i j M)
  · rw [map_sub, map_add, map_sum,
      FunctorModel.eval_mul _ M (sigma_mem_cells lam i i) (psi_mem_cells h lam i i), eval_sigma,
      eval_psi_self, FunctorModel.eval_one, sub_eq_zero]
    refine Eq.trans ?_ (hi i).hom_inv
    rw [Finset.sum_range]
    refine congrArg _ (Finset.sum_congr rfl fun n _ => ?_)
    rw [FunctorModel.eval_mul _ M (mul_mem_cells
        (pow_mem_cells (mem_dot lam i [(-1, i)]) _)
        (mem_counit lam i [])) (phi_mem_cells h lam i n), eval_dot_pow_counit,
      eval_phi]
    rfl
  · rw [map_sub, map_add, map_sum,
      FunctorModel.eval_mul _ M (psi_mem_cells h lam i i) (sigma_mem_cells lam i i), eval_sigma,
      eval_psi_self, FunctorModel.eval_one, sub_eq_zero]
    refine Eq.trans ?_ (hi i).inv_hom
    rw [Finset.sum_range]
    refine congrArg _ (Finset.sum_congr rfl fun n _ => ?_)
    rw [mul_assoc, FunctorModel.eval_mul _ M (chi_mem_cells h lam i n)
      (mul_mem_cells (mem_unit lam i [])
        (pow_mem_cells (mem_dot_right lam (-1, i) i []) _)), eval_unit_dot_pow, eval_chi]
    rfl
  · rw [mul_assoc, FunctorModel.eval_mul _ M (psi_mem_cells h lam i i)
      (mul_mem_cells (pow_mem_cells (mem_dot lam i [(-1, i)]) _)
        (mem_counit lam i [])), eval_dot_pow_counit, eval_psi_self]
    exact (hi i).crossInv_counit n (hlt _ n)
  · rw [FunctorModel.eval_mul _ M (phi_mem_cells h lam i n) (sigma_mem_cells lam i i), eval_sigma,
      eval_phi]
    exact (hi i).cupInv_sigma n (hlt _ n)
  · rw [mul_assoc, FunctorModel.eval_mul _ M (phi_mem_cells h lam i n)
      (mul_mem_cells (pow_mem_cells (mem_dot lam i [(-1, i)]) _)
        (mem_counit lam i [])), eval_dot_pow_counit, eval_phi]
    exact ((hi i).cupInv_counit n m (hlt _ n) (hlt _ m)).trans
      (if_neg fun e => hmn (Fin.ext e.symm))
  · rw [map_sub, mul_assoc, FunctorModel.eval_mul _ M (phi_mem_cells h lam i n)
      (mul_mem_cells (pow_mem_cells (mem_dot lam i [(-1, i)]) _)
        (mem_counit lam i [])), eval_dot_pow_counit, eval_phi,
      FunctorModel.eval_one, sub_eq_zero]
    exact ((hi i).cupInv_counit n n (hlt _ n) (hlt _ n)).trans (if_pos rfl)
  · rw [FunctorModel.eval_mul _ M (sigma_mem_cells lam i i) (chi_mem_cells h lam i n), eval_sigma,
      eval_chi]
    exact (hi i).sigma_capInv n (hlt _ n)
  · rw [FunctorModel.eval_mul _ M (mul_mem_cells (mem_unit lam i [])
      (pow_mem_cells (mem_dot_right lam (-1, i) i []) _)) (psi_mem_cells h lam i i),
      eval_unit_dot_pow, eval_psi_self]
    exact (hi i).unit_crossInv n (hlt _ n)
  · rw [FunctorModel.eval_mul _ M (mul_mem_cells (mem_unit lam i [])
      (pow_mem_cells (mem_dot_right lam (-1, i) i []) _)) (chi_mem_cells h lam i n),
      eval_unit_dot_pow, eval_chi]
    exact ((hi i).unit_capInv m n (hlt _ m) (hlt _ n)).trans
      (if_neg fun e => hmn (Fin.ext e))
  · rw [map_sub, FunctorModel.eval_mul _ M (mul_mem_cells (mem_unit lam i [])
      (pow_mem_cells (mem_dot_right lam (-1, i) i []) _)) (chi_mem_cells h lam i n),
      eval_unit_dot_pow, eval_chi, FunctorModel.eval_one, sub_eq_zero]
    exact ((hi i).unit_capInv n n (hlt _ n) (hlt _ n)).trans (if_pos rfl)

/-- The relations of `A` act by zero. -/
theorem eval_eq_zero (hQ₀ : ∀ i, Q i i = 0)
    (hQs : ∀ i j, MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q i j) = Q j i)
    (hM : HasWeight M lam) (hρ : ρ ∈ KacMoody.A.rel α h k Q lam x y) :
    (model A h).eval M x y ρ = 0 :=
  hA.isWeighted.eval_eq_zero_of_mem_ideal
    (fun hr _ hN => hr.elim (hA.eval_coreRel hQ₀ hQs hN) (hA.eval_invRel hN)) hM hρ

/-- The relations of `U`, read in `A` through the images of its generators, act by zero. -/
theorem eval_subst_eq_zero (D : QuantumGroup.CartanDatum I)
    (hα : ∀ i j, h i (α j) = D.cartan i j) (hQ₀ : ∀ i, Q i i = 0)
    (hQs : ∀ i j, MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q i j) = Q j i)
    (hQ : ∀ i j, i ≠ j →
      MvPolynomial.IsWeightedHomogeneous ![D.pairing i i, D.pairing j j] (Q i j)
        (-(2 * D.pairing i j)))
    (t : I → I → kˣ)
    (ht : ∀ i j, i ≠ j →
      MvPolynomial.coeff (Finsupp.single (0 : Fin 2) (-D.cartan i j).toNat) (Q i j) = (t i j : k))
    (ht₁ : ∀ i, t i i = 1)
    (c : X → I → kˣ) (hc : ∀ lam i j, c (lam + α j) i = t i j * c lam i)
    (hM : HasWeight M lam) {σ : PreCell k (Letter I) (Gen I X (LeftGen I X))}
    (hσ : σ ∈ KacMoody.U.rel α h k Q c lam x y) :
    (model A h).eval M x y (subst (imgUA k α h c) σ) = 0 :=
  hA.eval_eq_zero hQ₀ hQs hM (subst_mem_ideal (imgUA_mem_cells k α h c)
    (subst_imgUA_mem_rel_of_cartanDatum D α h hα k Q hQ₀ (fun i j => (hQs j i).symm) hQ t ht ht₁
      c hc) hσ)

end IsRepresentation

end KacMoody.ActionBridge
