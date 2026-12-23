import Canon.CategoryTheory.Monoidal.Symmetric.Lax.Sanity
import Canon.CategoryTheory.Presentable.DGCategory.Monadic
import Canon.Lemmas.ComplementaryLemmas.TwoCategory.GridSquares
import Canon.Lemmas.ComplementaryLemmas.TwoCategory.SquareSides

/-!
# Squares in the universal adjointable (∞,2)-category

A commutative square in `S` whose vertical 1-morphisms lie in `C` gives a square in `S^R_C`, with
the vertical arrows reversed. These squares are natural, and constant ones have identities as sides.
-/

namespace ComplementaryLemmas.UniversalAdjointableTests

universe u

open CategoryTheory Opposite Simplicial SimplicialObject TwoCategory

variable {P : TwoCatPair.{u}} {hP : P.S.obj.IsJoyalReedyFibrant}

section

variable (P) {m n k : SimplexCategory}

open RT.Witnesses.CategoryTheory.Monoidal.Symmetric.Lax in
/-- Identities are in the given class. -/
theorem adm_map_of_eq (θ : ⦋1⦌ ⟶ k) (h : θ.toOrderHom 0 = θ.toOrderHom 1)
    (x : (P.S.obj.obj (op k)) _⦋0⦌) : P.adm ((P.S.obj.map θ.op).app (op ⦋0⦌) x) := by
  have hθ : θ = SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.const ⦋0⦌ k (θ.toOrderHom 0) := by
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun a => ?_))
    rcases Fin.exists_fin_two.1 ⟨a, rfl⟩ with rfl | rfl
    · rfl
    · exact h.symm
  rw [hθ, op_comp, P.S.obj.map_comp]
  exact P.adm_of_isInvertiblePoint _ (isInvertiblePoint_σ P.S.obj _)

theorem adm_map {c : (P.S.obj _⦋1⦌) _⦋0⦌} (hc : P.adm c) (θ : ⦋1⦌ ⟶ ⦋1⦌) :
    P.adm ((P.S.obj.map θ.op).app (op ⦋0⦌) c) := by
  by_cases h : θ.toOrderHom 0 = θ.toOrderHom 1
  · exact adm_map_of_eq P θ h c
  · obtain rfl : θ = 𝟙 _ := by
      have h' := lt_of_le_of_ne (θ.toOrderHom.monotone (Fin.zero_le 1)) h
      refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun a => ?_))
      rcases Fin.exists_fin_two.1 ⟨a, rfl⟩ with rfl | rfl
      · exact (Fin.exists_fin_two.1 ⟨θ.toOrderHom 0, rfl⟩).resolve_right
          fun h₁ => absurd (h₁ ▸ h') (Fin.le_last _).not_gt
      · exact (Fin.exists_fin_two.1 ⟨θ.toOrderHom 1, rfl⟩).resolve_left
          fun h₁ => absurd (h₁ ▸ h') (Fin.zero_le _).not_gt
    rw [op_id, P.S.obj.map_id]
    exact hc

variable (f : Fin (m.len + 1) × Fin (n.len + 1) →o Fin (k.len + 1))
  (x : (P.S.obj.obj (op k)) _⦋0⦌)
  (hv : ∀ (r : ⦋1⦌ ⟶ m) (c : ⦋1⦌ ⟶ n), c.toOrderHom 0 = c.toOrderHom 1 →
    P.adm ((P.S.obj.map (gridIndex f r c).op).app (op ⦋0⦌) x))

/-- A commutative square in `S^{2-op}` with vertical 1-morphisms in the given class. -/
noncomputable def pairVertex : ((pairSquares (twoOpFunctor.obj P.S.obj) P.adm).obj
    (op m, op n)) _⦋0⦌ :=
  ⟨gridSquare (twoOpFunctor.obj P.S.obj) f x, fun i s hs => by
    obtain rfl : i = 𝟙 _ := SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun _ => Subsingleton.elim (α := Fin 1) _ _))
    have h := ConcreteCategory.congr_hom (((squares.obj (twoOpFunctor.obj P.S.obj)).obj
      (op m, op n)).map_id (op ⦋0⦌)) (gridSquare (twoOpFunctor.obj P.S.obj) f x)
    have h' := (congrArg ((squareValue (twoOpFunctor.obj P.S.obj) s).app (op ⦋0⦌)) h).trans
      (squareValue_gridSquare (twoOpFunctor.obj P.S.obj) f x s)
    exact (congrArg P.adm h').mpr (hv s.row s.col hs)⟩

variable {m' n' : SimplexCategory} (α : m' ⟶ m) (β : n' ⟶ n)

theorem map_pairVertex {g : Fin (m'.len + 1) × Fin (n'.len + 1) →o Fin (k.len + 1)}
    (hg : f.comp ((SimplexCategory.rev.map α).toOrderHom.prodMap β.toOrderHom) = g)
    (hv' : ∀ (r : ⦋1⦌ ⟶ m') (c : ⦋1⦌ ⟶ n'), c.toOrderHom 0 = c.toOrderHom 1 →
      P.adm ((P.S.obj.map (gridIndex g r c).op).app (op ⦋0⦌) x)) :
    (((vertOpFunctor SSet.{u}).obj (pairSquares (twoOpFunctor.obj P.S.obj) P.adm)).map
      (X := (op m, op n)) (Y := (op m', op n')) (α.op, β.op)).app (op ⦋0⦌)
        (pairVertex P f x hv) = pairVertex P g x hv' := by
  subst hg
  exact Subtype.ext (map_gridSquare (twoOpFunctor.obj P.S.obj) f x (SimplexCategory.rev.map α) β)

variable {P} (U : UniversalAdjointable P hP)

/-- The square in `S^R_C` of a commutative square in `S`, with its vertical arrows reversed. -/
noncomputable def imageSquare : ((squares.obj U.obj.obj).obj (op m, op n)) _⦋0⦌ :=
  (U.unit.app (op m, op n)).app (op ⦋0⦌) (pairVertex P f x hv)

theorem subsquare_imageSquare {g : Fin (m'.len + 1) × Fin (n'.len + 1) →o Fin (k.len + 1)}
    (hg : f.comp ((SimplexCategory.rev.map α).toOrderHom.prodMap β.toOrderHom) = g)
    (hv' : ∀ (r : ⦋1⦌ ⟶ m') (c : ⦋1⦌ ⟶ n'), c.toOrderHom 0 = c.toOrderHom 1 →
      P.adm ((P.S.obj.map (gridIndex g r c).op).app (op ⦋0⦌) x)) :
    subsquare (imageSquare f x hv U) α β = imageSquare g x hv' U := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app
    (U.unit.naturality (X := (op m, op n)) (Y := (op m', op n')) (α.op, β.op)) (op ⦋0⦌))
      (pairVertex P f x hv)
  exact h.symm.trans (congrArg ((U.unit.app (op m', op n')).app (op ⦋0⦌))
    (map_pairVertex P f x hv α β hg hv'))

theorem squareValue_map_imageSquare {p : SimplexCategory} (s : GraySimplex m' n' p ⦋0⦌)
    {g : Fin (m'.len + 1) × Fin (n'.len + 1) →o Fin (k.len + 1)}
    (hg : f.comp ((SimplexCategory.rev.map α).toOrderHom.prodMap β.toOrderHom) = g)
    (hv' : ∀ (r : ⦋1⦌ ⟶ m') (c : ⦋1⦌ ⟶ n'), c.toOrderHom 0 = c.toOrderHom 1 →
      P.adm ((P.S.obj.map (gridIndex g r c).op).app (op ⦋0⦌) x)) :
    (squareValue U.obj.obj (s.map α β)).app (op ⦋0⦌) (imageSquare f x hv U) =
      (squareValue U.obj.obj s).app (op ⦋0⦌) (imageSquare g x hv' U) := by
  rw [← squareValue_subsquare, subsquare_imageSquare f x hv α β U hg hv']

end

variable (U : UniversalAdjointable P hP) (c : (P.S.obj _⦋1⦌) _⦋0⦌)

/-- The object of `S^R_C` of the source (`i = 0`) or the target (`i = 1`) of a 1-morphism of `S`. -/
noncomputable def imageObj (i : Fin 2) : (U.obj.obj _⦋0⦌) _⦋0⦌ :=
  (squareValue U.obj.obj (GraySimplex.chain ⦋0⦌ ⦋0⦌)).app (op ⦋0⦌)
    (imageSquare (m := ⦋0⦌) (n := ⦋0⦌) (k := ⦋1⦌) (OrderHom.const _ i) c
      (fun r s _ => adm_map_of_eq P (gridIndex (OrderHom.const _ i) r s) rfl c) U)

/-- A 1-morphism of `S` as a square without vertical 1-morphisms. -/
noncomputable def horizontalSquare : ((squares.obj U.obj.obj).obj (op ⦋0⦌, op ⦋1⦌)) _⦋0⦌ :=
  imageSquare (k := ⦋1⦌) OrderHom.snd c
    (fun r s h => adm_map_of_eq P (gridIndex OrderHom.snd r s) h c) U

/-- The 1-morphism of `S^R_C` of a 1-morphism of `S`. -/
noncomputable def image : (U.obj.obj _⦋1⦌) _⦋0⦌ :=
  (squareValue U.obj.obj (GraySimplex.chain ⦋0⦌ ⦋1⦌)).app (op ⦋0⦌) (horizontalSquare U c)

/-- The value of a constant square on a 1-morphism is an identity. -/
theorem squareValue_const {m n : SimplexCategory} (s : GraySimplex m n ⦋1⦌ ⦋0⦌) (i : Fin 2) :
    (squareValue U.obj.obj s).app (op ⦋0⦌) (imageSquare (k := ⦋1⦌) (OrderHom.const _ i) c
      (fun r s _ => adm_map_of_eq P (gridIndex (OrderHom.const _ i) r s) rfl c) U) =
        (U.obj.obj.σ 0).app (op ⦋0⦌) (imageObj U c i) := by
  refine (squareValue_map_imageSquare (m := ⦋0⦌) (n := ⦋0⦌) (OrderHom.const _ i) c
    (fun r s _ => adm_map_of_eq P (gridIndex (OrderHom.const _ i) r s) rfl c)
    (SimplexCategory.const m ⦋0⦌ 0) (SimplexCategory.const n ⦋0⦌ 0) U s rfl _).symm.trans ?_
  rw [show s.map (SimplexCategory.const m ⦋0⦌ 0) (SimplexCategory.const n ⦋0⦌ 0) =
    (GraySimplex.chain ⦋0⦌ ⦋0⦌).restrict (SimplexCategory.σ 0) from GraySimplex.ext_zero
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ =>
        Subsingleton.elim (α := Fin 1) _ _)))]
  exact (map_squareValue_apply _ _ _).symm

variable {c}

/-- A 1-morphism in the given class as a square without horizontal 1-morphisms. -/
noncomputable def verticalSquare (hc : P.adm c) :
    ((squares.obj U.obj.obj).obj (op ⦋1⦌, op ⦋0⦌)) _⦋0⦌ :=
  imageSquare (k := ⦋1⦌) OrderHom.fst c (fun r s _ => adm_map P hc (gridIndex OrderHom.fst r s)) U

/-- The reversed arrow in `S^R_C` of a 1-morphism in the given class. -/
noncomputable def reversed (hc : P.adm c) : (U.obj.obj _⦋1⦌) _⦋0⦌ :=
  (squareValue U.obj.obj (GraySimplex.vertical ⦋1⦌ ⦋0⦌ 1 0)).app (op ⦋0⦌) (verticalSquare U hc)

end ComplementaryLemmas.UniversalAdjointableTests
