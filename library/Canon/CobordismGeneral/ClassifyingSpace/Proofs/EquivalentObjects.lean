import Canon.CobordismGeneral.ClassifyingSpace
import Canon.HigherCat.DwyerKan
import Canon.Lemmas.HigherCat.PathSpace
import Mathlib.AlgebraicTopology.SimplicialSet.PiZero

/-!
# Equivalent objects lie in one component of the classifying diagonal

In the classifying diagonal every morphism is inverted: an arrow between two objects gives an
edge, and a path in the space of objects gives a path. So equivalent objects lie in one
component.

## Main results

* `CobordismGeneral.π₀_mk_eq_of_isEquivalentObj`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace

namespace CobordismGeneral

variable {n : ℕ}

/-- The space of objects maps to the classifying diagonal by the degenerate images. -/
def objectsToDiagonal (X : NUpleSimplicialSpace.{u} n) :
    X.obj (op (zeroIndex n)) ⟶ classifyingDiagonal X where
  app l := TypeCat.ofHom fun y => (X.map (toZero fun _ => l.unop).op).app l y
  naturality l l' g := by
    ext y
    show (X.map (toZero fun _ => l'.unop).op).app l' ((X.obj (op (zeroIndex n))).map g y) =
      (X.obj (op fun _ => l'.unop)).map g ((X.map (Quiver.Hom.op
        (show (fun _ => l'.unop : Fin n → SimplexCategory) ⟶ fun _ => l.unop from
          fun _ => g.unop))).app l
        ((X.map (toZero fun _ => l.unop).op).app l y))
    rw [NatTrans.naturality_apply]
    refine congrArg ((X.obj _).map g) ?_
    rw [← NatTrans.comp_app_apply, ← X.map_comp, ← op_comp]
    exact congrArg (fun φ => (X.map (Quiver.Hom.op φ)).app l y) (hom_zeroIndex_ext _ _)

/-- Two objects in one component of the space of objects lie in one component of the classifying
diagonal. -/
theorem π₀_mk_diagonal_eq {X : NUpleSimplicialSpace.{u} n} {x y : X.Obj}
    (h : SSet.π₀.mk x = SSet.π₀.mk y) :
    SSet.π₀.mk (X := classifyingDiagonal X) x = SSet.π₀.mk (X := classifyingDiagonal X) y := by
  have e : ∀ z : X.Obj, (objectsToDiagonal X).app (op ⦋0⦌) z = z := fun z => by
    show (X.map (toZero fun _ => ⦋0⦌).op).app (op ⦋0⦌) z = z
    rw [show (toZero fun _ : Fin n => ⦋0⦌) = 𝟙 (zeroIndex n) from hom_zeroIndex_ext _ _, op_id,
      X.map_id]
    rfl
  have h' := congrArg (SSet.mapπ₀ (objectsToDiagonal X)) h
  rwa [SSet.mapπ₀_mk, SSet.mapπ₀_mk, e, e] at h'

/-- The two ends of a path lie in one component. -/
theorem π₀_mk_ev_eq {Z : SSet.{u}} (p : (pathSpace Z) _⦋0⦌) :
    SSet.π₀.mk ((pathSpace.ev Z 0).app (op ⦋0⦌) p) =
      SSet.π₀.mk ((pathSpace.ev Z 1).app (op ⦋0⦌) p) := by
  have he : ∀ i, SSet.yonedaEquiv.symm p ≫ pathSpace.ev Z i =
      SSet.const ((pathSpace.ev Z i).app (op ⦋0⦌) p) := fun i =>
    (SSet.yonedaEquiv_symm_comp p _).trans (SSet.yonedaEquiv_symm_zero _)
  obtain ⟨e⟩ := (pathSpace.exists_hom_iff_nonempty_edge _ _).1 ⟨_, he 0, he 1⟩
  exact SSet.π₀.sound e

/-- An arrow between two objects puts them in one component of the classifying diagonal. -/
theorem π₀_mk_eq_of_arrow {X : NUpleSimplicialSpace.{u} (n + 1)} {x y : X.Obj}
    (f : (X.homSpace x y).Obj) :
    SSet.π₀.mk (X := classifyingDiagonal X) x = SSet.π₀.mk (X := classifyingDiagonal X) y := by
  let K₀ := (consFunctor n).obj (⦋0⦌, zeroIndex n)
  let K₁ := (consFunctor n).obj (⦋1⦌, zeroIndex n)
  let e : zeroIndex (n + 1) ⟶ K₀ := fun j => SimplexCategory.const ⦋0⦌ _ 0
  let c : Fin 2 → (K₀ ⟶ K₁) := fun j => (consFunctor n).map
    (Prod.mkHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ j) (𝟙 (zeroIndex n)))
  let Z := X.curry _⦋0⦌
  let S := lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
    (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)
  let T := lift (X.objPoint x) (X.objPoint y)
  let g : (X.obj (op K₁)) _⦋0⦌ :=
    (hoPullback.fst (S.app (op (zeroIndex n))) (T.app (op (zeroIndex n)))).app (op ⦋0⦌) f
  have hsq := congrArg (fun φ => φ.app (op ⦋0⦌) f) (Limits.pullback.condition
    (f := lift (fst _ _ ≫ S.app (op (zeroIndex n))) (snd _ _ ≫ T.app (op (zeroIndex n))))
    (g := lift (pathSpace.ev _ 0) (pathSpace.ev _ 1)))
  let p := (hoPullback.path (S.app (op (zeroIndex n))) (T.app (op (zeroIndex n)))).app (op ⦋0⦌) f
  have hp₀ : (pathSpace.ev _ 0).app (op ⦋0⦌) p =
      ((X.map (c 0).op).app (op ⦋0⦌) g, (X.map (c 1).op).app (op ⦋0⦌) g) :=
    (congrArg Prod.fst hsq).symm
  have hp₁ : (pathSpace.ev _ 1).app (op ⦋0⦌) p =
      ((X.map (toZero K₀).op).app (op ⦋0⦌) x, (X.map (toZero K₀).op).app (op ⦋0⦌) y) :=
    (congrArg Prod.snd hsq).symm.trans
      (Prod.ext (const_app_vertex (K := Δ[0]) _ _) (const_app_vertex (K := Δ[0]) _ _))
  have hπ := π₀_mk_ev_eq p
  rw [hp₀, hp₁] at hπ
  have back : ∀ (z : X.Obj), (X.map e.op).app (op ⦋0⦌) ((X.map (toZero K₀).op).app (op ⦋0⦌) z) =
      z := fun z => by
    rw [← NatTrans.comp_app_apply, ← X.map_comp, ← op_comp,
      show e ≫ toZero K₀ = 𝟙 (zeroIndex (n + 1)) from hom_zeroIndex_ext _ _, op_id, X.map_id]
    rfl
  have hend : ∀ (z : X.Obj) (j : Fin 2), SSet.π₀.mk ((X.map (c j).op).app (op ⦋0⦌) g) =
      SSet.π₀.mk ((X.map (toZero K₀).op).app (op ⦋0⦌) z) →
      SSet.π₀.mk (X := classifyingDiagonal X) z =
        SSet.π₀.mk (X := classifyingDiagonal X) ((X.map (e ≫ c j).op).app (op ⦋0⦌) g) := by
    intro z j h
    have h' := congrArg (SSet.mapπ₀ (X.map e.op)) h
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, back, ← NatTrans.comp_app_apply, ← X.map_comp,
      ← op_comp] at h'
    exact (π₀_mk_diagonal_eq h').symm
  have hx := hend x 0 (congrArg (SSet.mapπ₀ (fst (Z.obj (op (zeroIndex n)))
    (Z.obj (op (zeroIndex n))))) hπ)
  have hy := hend y 1 (congrArg (SSet.mapπ₀ (snd (Z.obj (op (zeroIndex n)))
    (Z.obj (op (zeroIndex n))))) hπ)
  let ψ : (fun _ => ⦋1⦌ : Fin (n + 1) → SimplexCategory) ⟶ K₁ :=
    fun j => Fin.cases (motive := fun j => ⦋1⦌ ⟶ K₁ j) (𝟙 _)
      (fun _ => SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) j
  let z : (classifyingDiagonal X) _⦋1⦌ :=
    (X.obj (op fun _ => ⦋1⦌)).σ 0 ((X.map ψ.op).app (op ⦋0⦌) g)
  have hz : ∀ i j : Fin 2, SimplexCategory.δ i = SimplexCategory.const ⦋0⦌ ⦋1⦌ j →
      (classifyingDiagonal X).δ i z = (X.map (e ≫ c j).op).app (op ⦋0⦌) g := by
    intro i j hij
    show (X.obj (op fun _ => ⦋0⦌)).δ i ((X.map (Quiver.Hom.op
      (show (fun _ => ⦋0⦌ : Fin (n + 1) → SimplexCategory) ⟶ fun _ => ⦋1⦌ from
        fun _ => SimplexCategory.δ i))).app (op ⦋1⦌) z) = _
    rw [show (X.map (Quiver.Hom.op
        (show (fun _ => ⦋0⦌ : Fin (n + 1) → SimplexCategory) ⟶ fun _ => ⦋1⦌ from
          fun _ => SimplexCategory.δ i))).app (op ⦋1⦌) z =
      (X.obj (op fun _ => ⦋0⦌)).σ 0 ((X.map (Quiver.Hom.op
        (show (fun _ => ⦋0⦌ : Fin (n + 1) → SimplexCategory) ⟶ fun _ => ⦋1⦌ from
          fun _ => SimplexCategory.δ i))).app (op ⦋0⦌) ((X.map ψ.op).app (op ⦋0⦌) g)) from
      NatTrans.naturality_apply _ _ _]
    have hd : ∀ (W : SSet.{u}) (w : W _⦋0⦌), W.δ i (W.σ 0 w) = w := fun W w => by
      show (W.σ 0 ≫ W.δ i) w = w
      fin_cases i
      · exact congrArg (fun φ => φ w) (SimplicialObject.δ_comp_σ_self (X := W) (i := (0 : Fin 1)))
      · exact congrArg (fun φ => φ w) (SimplicialObject.δ_comp_σ_succ (X := W) (i := (0 : Fin 1)))
    rw [hd, ← NatTrans.comp_app_apply, ← X.map_comp, ← op_comp]
    refine congrArg (fun φ => (X.map (Quiver.Hom.op φ)).app (op ⦋0⦌) g) (funext fun k => ?_)
    cases k using Fin.cases with
    | zero =>
      show SimplexCategory.δ i ≫ 𝟙 _ = SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 ≫
        SimplexCategory.const ⦋0⦌ ⦋1⦌ j
      rw [Category.comp_id, hij, SimplexCategory.const_comp]
      rfl
    | succ k => exact Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _
  exact hx.trans ((SSet.π₀.sound (SSet.Edge.mk z
    (hz 1 0 SimplexCategory.δ_one_eq_const) (hz 0 1 SimplexCategory.δ_zero_eq_const))).trans
      hy.symm)

/-- Equivalent objects lie in one component of the classifying diagonal. -/
theorem π₀_mk_eq_of_isEquivalentObj {X : NUpleSimplicialSpace.{u} n} {x y : X.Obj}
    (h : IsEquivalentObj X x y) :
    SSet.π₀.mk (X := classifyingDiagonal X) x = SSet.π₀.mk (X := classifyingDiagonal X) y := by
  obtain _ | n := n
  · exact π₀_mk_diagonal_eq h
  · obtain ⟨u, -⟩ := h
    induction u using Quot.ind with
    | mk f => exact π₀_mk_eq_of_arrow f

end CobordismGeneral
