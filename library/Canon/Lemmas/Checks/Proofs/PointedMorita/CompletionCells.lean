import Canon.HigherCat.DwyerKan.Witnesses.DwyerKanComplete
import Canon.Lemmas.Checks.PointedMorita.FlagConstructible
import Canon.Lemmas.HigherCat.HomSpaceFst
import Canon.Lemmas.HigherCat.LevelPoints

/-!
# The cells of a completion

A completion `i : X ⟶ Y` is essentially surjective on the cells whose indices are `0` or `1`, among
them the `k`-morphisms: every such cell of `Y` is joined by a path to the image of a cell of `X`.

## Main results

* `HigherCat.IsCompletion.exists_mk_eq`
* `HigherCat.IsCompletion.exists_mk_eq_flagIndex`: the case of `k`-morphisms.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

open NUpleSimplicialSpace

/-- Every vertex of a level `(0, k)` of a completion is joined by a path to the degenerate image of
an object of the source. -/
theorem IsCompletion.exists_mk_eq_map_toZero {n : ℕ} {X Y : NUpleSimplicialSpace.{u} (n + 1)}
    {i : X ⟶ Y} (hi : IsCompletion i) (k : Fin n → SimplexCategory)
    (a : ((Y.curry _⦋0⦌).obj (op k)) _⦋0⦌) :
    ∃ x : X.Obj, SSet.π₀.mk a = SSet.π₀.mk
      ((Y.map (toZero ((consFunctor n).obj (⦋0⦌, k))).op).app (op ⦋0⦌) (objMap i x)) := by
  obtain ⟨q, hq⟩ := (hi.2.1.1.isEssentiallyConstant_curry_zero k).bijective_mapπ₀.2 (SSet.π₀.mk a)
  obtain ⟨a₀, rfl⟩ := SSet.π₀.mk_surjective q
  obtain ⟨y, rfl⟩ := objZero_surjective Y a₀
  obtain ⟨x, hx⟩ := hi.2.2.1 y
  refine ⟨x, hq.symm.trans ?_⟩
  have h := congrArg (SSet.mapπ₀ (Y.map (toZero ((consFunctor n).obj (⦋0⦌, k))).op))
    ((isEquivalentObj_iff_of_isCompleteNFoldSegal hi.2.1 _ _).1 hx)
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h
  have e : Y.map (toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))).op ≫
      (Y.curry _⦋0⦌).map (toZero k).op = Y.map (toZero ((consFunctor n).obj (⦋0⦌, k))).op :=
    (Y.map_comp _ _).symm.trans (congrArg Y.map (Quiver.Hom.unop_inj (hom_zeroIndex_ext _ _)))
  refine ((SSet.mapπ₀_mk _ _).trans ?_).trans h.symm
  exact congrArg SSet.π₀.mk (congrArg (fun t => t.app (op ⦋0⦌) y) e)

/-- A cell of a completion all of whose indices are `0` or `1` is joined by a path to the image of a
cell of the source. -/
theorem IsCompletion.exists_mk_eq {N : ℕ} {X Y : NUpleSimplicialSpace.{u} N} {i : X ⟶ Y}
    (hi : IsCompletion i) (K : Fin N → SimplexCategory) (hK : ∀ d, K d = ⦋0⦌ ∨ K d = ⦋1⦌)
    (f : (Y.obj (op K)) _⦋0⦌) : ∃ x : (X.obj (op K)) _⦋0⦌,
      SSet.π₀.mk ((i.app (op K)).app (op ⦋0⦌) x) = SSet.π₀.mk f := by
  induction N with
  | zero =>
    obtain rfl : K = zeroIndex 0 := Subsingleton.elim K _
    obtain ⟨q, hq⟩ := (IsWeakEquivalence.bijective_mapπ₀ hi.2.2).2 (SSet.π₀.mk f)
    obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective q
    exact ⟨x, (SSet.mapπ₀_mk _ _).symm.trans hq⟩
  | succ n ih =>
    obtain ⟨a, k, rfl⟩ : ∃ a k', K = (consFunctor n).obj (a, k') :=
      ⟨K 0, Fin.tail K, funext (Fin.cases rfl fun _ => rfl)⟩
    obtain rfl | rfl : a = ⦋0⦌ ∨ a = ⦋1⦌ := hK 0
    · obtain ⟨x, hx⟩ := hi.exists_mk_eq_map_toZero k f
      refine ⟨(X.map (toZero ((consFunctor n).obj (⦋0⦌, k))).op).app (op ⦋0⦌) x,
        Eq.trans (congrArg SSet.π₀.mk ?_) hx.symm⟩
      exact congrArg (fun t => t.app (op ⦋0⦌) x)
        (i.naturality (toZero ((consFunctor n).obj (⦋0⦌, k))).op)
    · -- the ends of `f` are joined to degenerate images of objects, so `f` lies under an arrow
      have : SSet.KanComplex ((Y.curry _⦋0⦌).obj (op k)) := hi.2.1.2.1 _
      have : SSet.KanComplex ((Y.curry _⦋0⦌ ⊗ Y.curry _⦋0⦌).obj (op k)) :=
        kanComplex_tensor ((Y.curry _⦋0⦌).obj (op k)) ((Y.curry _⦋0⦌).obj (op k))
      obtain ⟨x, hx⟩ := hi.exists_mk_eq_map_toZero k
        (((Y.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op k)).app (op ⦋0⦌) f)
      obtain ⟨y, hy⟩ := hi.exists_mk_eq_map_toZero k
        (((Y.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op k)).app (op ⦋0⦌) f)
      have hc {A : SSet.{u}} (a : A _⦋0⦌) : (SSet.const a : Δ[0] ⟶ A).app (op ⦋0⦌)
          (SSet.stdSimplex.obj₀Equiv.symm 0) = a := by simp
      obtain ⟨z, hz⟩ := Bridge.exists_hoPullback_point
        ((lift (Y.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
          (Y.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app (op k))
        ((lift (Y.objPoint (objMap i x)) (Y.objPoint (objMap i y))).app (op k))
        (a := f) (b := SSet.stdSimplex.obj₀Equiv.symm 0)
        ((π₀_mk_prod_eq hx hy).trans
          (congrArg SSet.π₀.mk (Prod.ext (hc _).symm (hc _).symm)))
      -- the spaces of arrows are completions one level down
      have hxy : IsCompletion (homSpaceMap i x y) :=
        ⟨hi.1.homSpace x y, isCompleteNFoldSegal_homSpace hi.2.1 _ _, hi.2.2.2 x y⟩
      obtain ⟨w, hw⟩ := ih hxy k (fun d => hK d.succ) z
      have h := (SSet.mapπ₀_mk _ _).symm.trans
        ((congrArg (SSet.mapπ₀ (Y.homSpaceFst (objMap i x) (objMap i y) k)) hw).trans
          ((SSet.mapπ₀_mk _ _).trans (congrArg SSet.π₀.mk hz)))
      have e : (homSpaceMap i x y).app (op k) ≫ Y.homSpaceFst (objMap i x) (objMap i y) k =
          X.homSpaceFst x y k ≫ i.app (op ((consFunctor n).obj (⦋1⦌, k))) := by
        dsimp only [homSpaceMap, hoPullbackFunctor.map, homSpaceFst]
        exact hoPullback.map_fst _ _ _ _ _
      exact ⟨(X.homSpaceFst x y k).app (op ⦋0⦌) w, Eq.trans (congrArg SSet.π₀.mk
        (congrArg (fun t => t.app (op ⦋0⦌) w) e).symm) h⟩

/-- Every `k`-morphism of a completion is joined by a path to the image of a `k`-morphism of the
source. -/
theorem IsCompletion.exists_mk_eq_flagIndex {N : ℕ} {X Y : NUpleSimplicialSpace.{u} N} {i : X ⟶ Y}
    (hi : IsCompletion i) (k : ℕ)
    (f : (Y.obj (op (FactorizationHomology.flagIndex N k))) _⦋0⦌) :
    ∃ x, SSet.π₀.mk ((i.app _).app (op ⦋0⦌) x) = SSet.π₀.mk f :=
  hi.exists_mk_eq _ (fun _ => (ite_eq_or_eq _ _ _).symm) f

end HigherCat
