/-
Signed words carry projectives of one weight to projectives of another.
-/
import Canon.Bridge.Proofs.KacMoody.ActionEval
import Canon.Bridge.Proofs.KacMoody.GradedRepresentation
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.Preadditive.Projective.Basic

/-!
# Words of an action and the projectives of the weights

When an action satisfies the relations of `KacMoody.A` on the objects with weights and those of
`KacMoody.U`, read in `A`, act by zero there, the functor of a letter and that of the opposite
letter are adjoint on both sides between the categories of two weights. So both preserve
epimorphisms and projectives, and so do all words.

## Main definitions

* `KacMoody.ActionBridge.letterFunctor`: the functor of a letter between two weights.

## Main statements

* `KacMoody.ActionBridge.IsRepresentation.projective_wordObj`: words keep projectives.
-/

noncomputable section

open CategoryTheory

namespace KacMoody.ActionBridge

open PresentedBicategory RouquierBridge
open Canon (SignedIndex)
open Canon.TwoKacMoody (Action)

universe u v w v' w'

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k]
  {C : Type v'} [Category.{w'} C] [Preadditive C] [Linear k C] {A : Action k C I}
  {α : I → X} {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}
  {W : C → X → Prop}

/-- The objects of a weight. -/
abbrev weightProperty (W : C → X → Prop) (x : X) : ObjectProperty C := fun M => W M x

/-- The relations of `U`, read in `A`, act by zero on the objects with weights. -/
def KillsOn (A : Action k C I) (α : I → X) (h : I → X →+ ℤ)
    (Q : I → I → MvPolynomial (Fin 2) k) (c : X → I → kˣ) (W : C → X → Prop) : Prop :=
  ∀ {x : X} {M : C}, W M x → ∀ {a b : List (Letter I)}
    {σ : PreCell k (Letter I) (Gen I X (LeftGen I X))},
    σ ∈ KacMoody.U.rel α h k Q c x a b →
      (model A h).eval M a b (subst (imgUA k α h c) σ) = 0

variable (hA : IsRepresentation A α h Q W) (hkill : KillsOn A α h Q c W) {x y : X}

/-- The functor of a letter between the objects of two weights. -/
def letterFunctor (l : Letter I) (e : act α l x = y) :
    (weightProperty W x).FullSubcategory ⥤ (weightProperty W y).FullSubcategory :=
  ObjectProperty.lift _ ((weightProperty W x).ι ⋙ (model A h).map l)
    fun M => e ▸ hA.isWeighted.map_weight l M.property

/-- The map of a combination of diagrams of `U`, read in `A`, at an object. -/
abbrev substEval (c : X → I → kˣ) (a b : List (Letter I))
    (σ : PreCell k (Letter I) (Gen I X (LeftGen I X))) (M : C) :
    wordObj (model A h).map a M ⟶ wordObj (model A h).map b M :=
  (model A h).eval M a b (subst (imgUA k α h c) σ)

include hA in
/-- The maps of diagrams of `U` are natural on the objects of a weight. -/
theorem substEval_natural {a b : List (Letter I)}
    {σ : PreCell k (Letter I) (Gen I X (LeftGen I X))}
    (hσ : σ ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) x a b)
    {M N : C} (hM : W M x) (hN : W N x) (f : M ⟶ N) :
    (model A h).wordMap a f ≫ substEval (A := A) (α := α) (h := h) c a b σ N =
      substEval (A := A) (α := α) (h := h) c a b σ M ≫ (model A h).wordMap b f :=
  hA.isWeighted.eval_natural hM hN f (subst_mem hσ)

variable {i : I}

/-- The functor of `E i` is left adjoint to that of `F i`. -/
def raiseWeightAdjunction (hE : act α (1, i) x = y) (hF : act α (-1, i) y = x) :
    letterFunctor hA (1, i) hE ⊣ letterFunctor hA (-1, i) hF where
  unit := { app := fun M => ObjectProperty.homMk (A.unitApp i M.obj)
            naturality := fun _ _ f => ObjectProperty.hom_ext _ ((A.unit i).naturality f.hom) }
  counit := { app := fun N => ObjectProperty.homMk (A.counitApp i N.obj)
              naturality := fun _ _ f =>
                ObjectProperty.hom_ext _ ((A.counit i).naturality f.hom) }
  left_triangle_components M := ObjectProperty.hom_ext _ (hA.zigzag_pos i M.property)
  right_triangle_components N := ObjectProperty.hom_ext _ (hA.zigzag_neg i N.property)

include hkill in
/-- The zigzag of the second duality on `F i`. -/
theorem lower_zigzag_neg {M : C} (hM : W M x) (hF : act α (-1, i) x = y) :
    (A.G (toSigned (-1, i))).map
        (substEval (A := A) (α := α) (h := h) c [] [(1, i), (-1, i)]
          (gen k α x [] (Gen.lunit i) []) M) ≫
      substEval (A := A) (α := α) (h := h) c [(-1, i), (1, i)] []
        (gen k α y [] (Gen.lcounit i) []) ((A.G (toSigned (-1, i))).obj M) = 𝟙 _ := by
  subst hF
  have e₁ : whisk k [(-1, i)] [] (gen k α x [] (Gen.lunit i) []) =
      gen k α x [(-1, i)] (Gen.lunit i) [] := whisk_ι _ _ _
  have e₂ : whisk k [] [(-1, i)] (gen k α (act α (-1, i) x) [] (Gen.lcounit i) []) =
      gen k α x [] (Gen.lcounit i) [(-1, i)] := whisk_ι _ _ _
  have hmem : gen k α x [(-1, i)] (Gen.lunit i) [] * gen k α x [] (Gen.lcounit i) [(-1, i)] - 1 ∈
      KacMoody.U.rel α h k Q c x [(-1, i)] [(-1, i)] :=
    mem_ideal_of_mem (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩)))
      (sub_mem (mul_mem_cells (gen_lunit_mem_cells x [(-1, i)] i [])
        (gen_lcounit_mem_cells x [] i [(-1, i)])) (one_mem_cells _ _))
  have key := hkill hM hmem
  rw [← e₁, ← e₂, map_sub, map_mul, map_one, map_sub, sub_eq_zero, FunctorModel.eval_one,
    subst_whisk, subst_whisk] at key
  let σ₁ := subst (imgUA k α h c) (gen k α x [] (Gen.lunit i) [])
  let σ₂ := subst (imgUA k α h c) (gen k α (act α (-1, i) x) [] (Gen.lcounit i) [])
  have m₁ : σ₁ ∈ cells k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))
      (wordAct (act α) [] x) [] [(1, i), (-1, i)] := subst_mem (gen_lunit_mem_cells x [] i [])
  have m₂ : σ₂ ∈ cells k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))
      (wordAct (act α) [(-1, i)] x) [(-1, i), (1, i)] [] :=
    subst_mem (gen_lcounit_mem_cells _ [] i [])
  have n₁ : whisk k [(-1, i)] [] σ₁ ∈ cells k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h))
      (Gen.cod (invCod h)) x [(-1, i)] [(-1, i), (1, i), (-1, i)] :=
    Hom₂.whisk_mem_cells_of_eq [(-1, i)] [] (b := wordAct (act α) [] x) rfl (by rfl) (by rfl) m₁
  have n₂ : whisk k [] [(-1, i)] σ₂ ∈ cells k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h))
      (Gen.cod (invCod h)) x [(-1, i), (1, i), (-1, i)] [(-1, i)] :=
    Hom₂.whisk_mem_cells_of_eq [] [(-1, i)] (b := wordAct (act α) [(-1, i)] x) rfl (by rfl) (by rfl)
      m₂
  have w₁ : (model A h).eval M [(-1, i)] [(-1, i), (1, i), (-1, i)] (whisk k [(-1, i)] [] σ₁) =
      (A.G (toSigned (-1, i))).map ((model A h).eval M [] [(1, i), (-1, i)] σ₁) :=
    (FunctorModel.eval_whisk _ M [(-1, i)] [] m₁).trans
      ((Category.id_comp _).trans (Category.comp_id _))
  have w₂ : (model A h).eval M [(-1, i), (1, i), (-1, i)] [(-1, i)] (whisk k [] [(-1, i)] σ₂) =
      (model A h).eval ((A.G (toSigned (-1, i))).obj M) [(-1, i), (1, i)] [] σ₂ :=
    (FunctorModel.eval_whisk _ M [] [(-1, i)] m₂).trans
      ((Category.id_comp _).trans (Category.comp_id _))
  rw [FunctorModel.eval_mul _ M n₁ n₂, w₁, w₂] at key
  exact key

include hkill in
/-- The zigzag of the second duality on `E i`. -/
theorem lower_zigzag_pos {N : C} (hN : W N y) (hE : act α (1, i) y = x) :
    substEval (A := A) (α := α) (h := h) c [] [(1, i), (-1, i)]
        (gen k α x [] (Gen.lunit i) []) ((A.G (toSigned (1, i))).obj N) ≫
      (A.G (toSigned (1, i))).map
        (substEval (A := A) (α := α) (h := h) c [(-1, i), (1, i)] []
          (gen k α y [] (Gen.lcounit i) []) N) = 𝟙 _ := by
  subst hE
  have e₁ : whisk k [] [(1, i)] (gen k α (act α (1, i) y) [] (Gen.lunit i) []) =
      gen k α y [] (Gen.lunit i) [(1, i)] := whisk_ι _ _ _
  have e₂ : whisk k [(1, i)] [] (gen k α y [] (Gen.lcounit i) []) =
      gen k α y [(1, i)] (Gen.lcounit i) [] := whisk_ι _ _ _
  have hmem : gen k α y [] (Gen.lunit i) [(1, i)] * gen k α y [(1, i)] (Gen.lcounit i) [] - 1 ∈
      KacMoody.U.rel α h k Q c y [(1, i)] [(1, i)] :=
    mem_ideal_of_mem (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩))
      (sub_mem (mul_mem_cells (gen_lunit_mem_cells y [] i [(1, i)])
        (gen_lcounit_mem_cells y [(1, i)] i [])) (one_mem_cells _ _))
  have key := hkill hN hmem
  rw [← e₁, ← e₂, map_sub, map_mul, map_one, map_sub, sub_eq_zero, FunctorModel.eval_one,
    subst_whisk, subst_whisk] at key
  let σ₁ := subst (imgUA k α h c) (gen k α (act α (1, i) y) [] (Gen.lunit i) [])
  let σ₂ := subst (imgUA k α h c) (gen k α y [] (Gen.lcounit i) [])
  have m₁ : σ₁ ∈ cells k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))
      (wordAct (act α) [(1, i)] y) [] [(1, i), (-1, i)] :=
    subst_mem (gen_lunit_mem_cells _ [] i [])
  have m₂ : σ₂ ∈ cells k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))
      (wordAct (act α) [] y) [(-1, i), (1, i)] [] := subst_mem (gen_lcounit_mem_cells y [] i [])
  have n₁ : whisk k [] [(1, i)] σ₁ ∈ cells k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h))
      (Gen.cod (invCod h)) y [(1, i)] [(1, i), (-1, i), (1, i)] :=
    Hom₂.whisk_mem_cells_of_eq [] [(1, i)] (b := wordAct (act α) [(1, i)] y) rfl (by rfl) (by rfl)
      m₁
  have n₂ : whisk k [(1, i)] [] σ₂ ∈ cells k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h))
      (Gen.cod (invCod h)) y [(1, i), (-1, i), (1, i)] [(1, i)] :=
    Hom₂.whisk_mem_cells_of_eq [(1, i)] [] (b := wordAct (act α) [] y) rfl (by rfl) (by rfl) m₂
  have w₁ : (model A h).eval N [(1, i)] [(1, i), (-1, i), (1, i)] (whisk k [] [(1, i)] σ₁) =
      (model A h).eval ((A.G (toSigned (1, i))).obj N) [] [(1, i), (-1, i)] σ₁ :=
    (FunctorModel.eval_whisk _ N [] [(1, i)] m₁).trans
      ((Category.id_comp _).trans (Category.comp_id _))
  have w₂ : (model A h).eval N [(1, i), (-1, i), (1, i)] [(1, i)] (whisk k [(1, i)] [] σ₂) =
      (A.G (toSigned (1, i))).map ((model A h).eval N [(-1, i), (1, i)] [] σ₂) :=
    (FunctorModel.eval_whisk _ N [(1, i)] [] m₂).trans
      ((Category.id_comp _).trans (Category.comp_id _))
  rw [FunctorModel.eval_mul _ N n₁ n₂, w₁, w₂] at key
  exact key

/-- The functor of `F i` is left adjoint to that of `E i`. -/
def lowerWeightAdjunction (hkill : KillsOn A α h Q c W) (hF : act α (-1, i) x = y)
    (hE : act α (1, i) y = x) :
    letterFunctor hA (-1, i) hF ⊣ letterFunctor hA (1, i) hE where
  unit :=
    { app := fun M => ObjectProperty.homMk (substEval (A := A) (α := α) (h := h) c []
        [(1, i), (-1, i)] (gen k α x [] (Gen.lunit i) []) M.obj)
      naturality := fun M N f => ObjectProperty.hom_ext _
        (substEval_natural hA (gen_lunit_mem_cells x [] i []) M.property N.property f.hom) }
  counit :=
    { app := fun N => ObjectProperty.homMk (substEval (A := A) (α := α) (h := h) c
        [(-1, i), (1, i)] [] (gen k α y [] (Gen.lcounit i) []) N.obj)
      naturality := fun M N f => ObjectProperty.hom_ext _
        (substEval_natural hA (gen_lcounit_mem_cells y [] i []) M.property N.property f.hom) }
  left_triangle_components M :=
    ObjectProperty.hom_ext _ (lower_zigzag_neg hkill M.property hF)
  right_triangle_components N :=
    ObjectProperty.hom_ext _ (lower_zigzag_pos hkill N.property hE)

variable (W) in
/-- An object with a weight that is projective among those of this weight. -/
def IsProjectiveOfWeight (M : C) (x : X) : Prop :=
  ∃ hM : W M x, Projective (⟨M, hM⟩ : (weightProperty W x).FullSubcategory)

include hA hkill in
/-- The functor of a letter keeps projectives of weights. -/
theorem IsRepresentation.projective_letter {M : C} (hM : IsProjectiveOfWeight W M x)
    (l : Letter I) : IsProjectiveOfWeight W ((model A h).map l |>.obj M) (act α l x) := by
  obtain ⟨hx, hP⟩ := hM
  refine ⟨hA.isWeighted.map_weight l hx, ?_⟩
  obtain ⟨s, i⟩ := l
  rcases Int.units_eq_one_or s with rfl | rfl
  · have hF : act α (-1, i) (act α (1, i) x) = x := by
      rw [act_one, act_neg_one]; abel
    have := (lowerWeightAdjunction hA hkill hF rfl).isLeftAdjoint
    exact (raiseWeightAdjunction hA rfl hF).map_projective _ hP
  · have hE : act α (1, i) (act α (-1, i) x) = x := by
      rw [act_one, act_neg_one]; abel
    have := (raiseWeightAdjunction hA hE rfl).isLeftAdjoint
    exact (lowerWeightAdjunction hA hkill rfl hE).map_projective _ hP

include hA hkill in
/-- Words keep projectives of weights. -/
theorem IsRepresentation.projective_wordObj {M : C} (hM : IsProjectiveOfWeight W M x) :
    ∀ a : List (Letter I),
      IsProjectiveOfWeight W (wordObj (model A h).map a M) (wordAct (act α) a x)
  | [] => hM
  | l :: a => IsRepresentation.projective_letter hA hkill
      (IsRepresentation.projective_wordObj hM a) l

end KacMoody.ActionBridge
