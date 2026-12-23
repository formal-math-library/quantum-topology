import Canon.Lemmas.ComparisonTheorems.TCPresentation.StrongArrows.Cells
import Canon.Lemmas.Checks.PointedMorita.ShapeZero
import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.CompleteObjects
import Canon.Lemmas.HigherCat.IdentityCompletion
import Canon.Lemmas.HigherCat.UnderlyingSegalObjects
import Canon.Lemmas.HigherCat.WeakEquivalence

/-!
# The objects of a Morita category are algebras

Let `B` be a Morita `Γ`-object of the rows `π`, with `n` multiplications.  Its cells are algebras,
up to the completion.  Every object of `B⟨1⟩` is given by an algebra with `n` compatible
multiplications in the row at `(0, …, 0)`.  The rows of pointed objects are a case of this.

## Main definitions and results

* `Checks.PointedMorita.IsCellOf`: a cell of `B⟨1⟩` is given by an algebra.
* `Checks.PointedMorita.exists_isDeltaAlg_isCellOf`: every object is given by an algebra.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat HigherCat NUpleSimplicialSpace ComparisonTheorems.TCPresentation StrongArrows

namespace Checks.PointedMorita

/-- Every object of the target of a Dwyer–Kan equivalence is equivalent to the image of one of the
source. -/
theorem exists_isEquivalentObj_objMap {N : ℕ} {X Y : NUpleSimplicialSpace.{u} N} {f : X ⟶ Y}
    (h : IsDwyerKanEquivalence f) (y : Y.Obj) : ∃ x : X.Obj, IsEquivalentObj Y (objMap f x) y := by
  cases N with
  | zero =>
    obtain ⟨c, hc⟩ := (IsWeakEquivalence.bijective_mapπ₀ h).2 (SSet.π₀.mk y)
    obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c
    exact ⟨x, hc⟩
  | succ N => exact h.1 y

variable {m n : ℕ} {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
  {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}}

/-- The first algebra of a chain of maps between algebras of a row, in terms of the row at
`(0, …, 0)`. -/
theorem firstAlgebra_eq {K : Fin (n + 1 + m) → SimplexCategory}
    {x : (((rowsAmbient 𝒱 n).obj (1 : ℕ)).obj (op K)) _⦋0⦌}
    {G : stdSimplex.{u}.obj ((takeFunctor (n + 1) m).obj K (Fin.last n)) ⟶
      (rowAlg π n (1 : ℕ) ((initFunctor n).obj ((takeFunctor (n + 1) m).obj K))
        ((dropFunctor (n + 1) m).obj K) : SSet.{u})} (hG : G ≫ rowMaps π n (1 : ℕ) _ _ = chainMap x)
    {c : NDelta.over.{u} ((initFunctor n).obj ((takeFunctor (n + 1) m).obj K)) ⟶
      (deltaPower (π.app (op (zeroIndex m))) n (1 : ℕ) : SSet.{u})}
    (hc : degenerate _ c =
      rowValue (G.app _ (stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0)))) :
    firstAlgebra x = (c ≫ evalOne (π.app (op (zeroIndex m))) n) ≫ 𝒱.map (toZero _).op := by
  have h₀ : (homVertexEquiv _ _).symm ((chainMap x).app _
      (stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0))) = degenerate _ c := by
    rw [hc, ← hG]
    rfl
  have h₁ : firstAlgebra x = lift (SSet.const (gammaVertex (𝟙 _))) (𝟙 _) ≫
      MonoidalClosed.uncurry ((homVertexEquiv _ _).symm ((chainMap x).app _
        (stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0))) ≫ fst _ _) := rfl
  have h₂ : degenerate ((dropFunctor (n + 1) m).obj K) c ≫ fst _ _ =
      (c ≫ (deltaPower (π.app (op (zeroIndex m))) n (1 : ℕ)).ι ≫ fst _ _) ≫
        (ihom (gammaUnder.{u}.obj (op (1 : ℕ)))).map (𝒱.map (toZero _).op) := by
    simp only [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst]
  rw [h₁, h₀, h₂, MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_natural_left,
    evalOne, ← Category.assoc, ← Category.assoc, ← Category.assoc]
  refine congrArg (fun z => (z ≫ _) ≫ _) ?_
  exact CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)

/-- Let `i` be a map to `B` from the fold Segal spaces underlying a `Γ`-object `Y`, whose cells `ι`
describes as algebras in the rows `𝒱`.  A cell `f` of shape `K` of `B⟨1⟩` *is given by* the map `M`
from the nerve of the opposite of `Δⁿ_{/I}` to the row at `(0, …, 0)`, where `I` consists of the
first `n` entries of `K`, if `f` is joined by a path to the image of a point of `Y⟨1⟩` that is the
algebra `M`. -/
def IsCellOf {Y B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m)} (ι : Y ⟶ rowsAmbient 𝒱 n)
    (i : Y ⋙ underlyingSegal (n + 1 + m) ⟶ B) {K : Fin (n + 1 + m) → SimplexCategory}
    (M : NDelta.over.{u} ((initFunctor n).obj ((takeFunctor (n + 1) m).obj K)) ⟶
      𝒱.obj (op (zeroIndex m))) (f : ((B.obj (1 : ℕ)).obj (op K)) _⦋0⦌) : Prop :=
  ∃ y : (((Y ⋙ underlyingSegal (n + 1 + m)).obj (1 : ℕ)).obj (op K)) _⦋0⦌,
    firstAlgebra ((((underlyingSegalCounit (n + 1 + m)).app (Y.obj (1 : ℕ)) ≫
      ι.app (1 : ℕ)).app _).app (op ⦋0⦌) y) = M ≫ 𝒱.map (toZero _).op ∧
    SSet.π₀.mk (((i.app (1 : ℕ)).app _).app (op ⦋0⦌) y) = SSet.π₀.mk f

variable {Y B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m)} {ι : Y ⟶ rowsAmbient 𝒱 n}
  {i : Y ⋙ underlyingSegal (n + 1 + m) ⟶ B} {C : SSet.{u}} {t : C ⟶ 𝒱.obj (op (zeroIndex m))}
  {p : C ⟶ NDelta.{u} n}

/-- Every object of the Morita category is given by an algebra with `n` compatible multiplications
in the row at `(0, …, 0)`. -/
theorem exists_isDeltaAlg_isCellOf (hι : IsAlgRowsEmbedding π ι) (hi : IsCompletion (i.app (1 : ℕ)))
    (hq : InfinityCat.IsSymmetricMonoidal (π.app (op (zeroIndex m))))
    (ht : IsCutPullback (π.app (op (zeroIndex m))) p t) (x : (B.obj (1 : ℕ)).Obj) :
    ∃ A : NDelta.{u} n ⟶ C, IsDeltaAlg (𝟙 _) p A ∧
      IsCellOf (K := zeroIndex (n + 1 + m)) ι i (NDelta.overProj (zeroIndex n) ≫ A ≫ t) x := by
  obtain ⟨z, hz⟩ := exists_isEquivalentObj_objMap hi.2.2 x
  obtain ⟨G, hG⟩ := (exists_cell_iff (k := (1 : ℕ)) (K := zeroIndex (n + 1 + m)) hι _).1
    ⟨objMap ((underlyingSegalCounit (n + 1 + m)).app (Y.obj (1 : ℕ))) z, rfl⟩
  obtain ⟨c, hc, e⟩ := exists_degenerate_eq
    (G.app _ (stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0)))
  obtain ⟨A, hA, hA'⟩ := exists_isDeltaAlg_of_isComposite hq ht hc
  exact ⟨A, hA, z, (firstAlgebra_eq hG e).trans (congrArg (· ≫ _) hA'.symm),
    (FurtherTheory.FusionLoops.HigherCat.isEquivalentObj_iff_of_isCompleteNFoldSegal
      hi.2.1 _ _).1 hz⟩

end Checks.PointedMorita
