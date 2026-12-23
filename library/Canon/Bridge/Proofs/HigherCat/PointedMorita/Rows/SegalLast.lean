/-
The Segal condition in the direction of the maps of algebras.
-/
import Canon.Bridge.Proofs.HigherCat.Spaces
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.SliceLevels
import Canon.Lemmas.HigherCat.SegalSpaceIso
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.ClassifyingComplete

/-!
# Chains of maps of algebras in rows form Segal spaces

In the direction of the maps of algebras a `Γ`-object of composite algebras in rows is the
classifying diagram of the quasicategory of algebras of a row, so it is a Segal space there.

## Main results

* `HigherCat.Bridge.isSegalSpace_classifyingDiagram`
* `HigherCat.Bridge.nonempty_slice_castAdd_last_iso`: the slices in this direction.
* `HigherCat.Bridge.isSegalSpace_slice_castAdd_last`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite InfinityCat
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

namespace HigherCat.Bridge

/-- The classifying diagram of a quasicategory is a Segal space. -/
theorem isSegalSpace_classifyingDiagram (C : SSet.{u}) [Quasicategory C] :
    IsSegalSpace (InfinityCat.classifyingDiagram C) := by
  have h := isNUpleSegal_of_canon
    (Canon.isCompleteNFoldSegalSpace_classifyingDiagram C).toIsNFoldSegalSpace.toIsNUpleSegalSpace
    0 fun _ => ⦋0⦌
  have e : NUpleSimplicialSpace.slice (Canon.classifyingDiagram C : NUpleSimplicialSpace 1) 0
      (fun _ => ⦋0⦌) ≅ InfinityCat.classifyingDiagram C := NatIso.ofComponents (fun j =>
    { hom := Subcomplex.homOfLE (InfinityCat.core_eq_core _).ge
      inv := Subcomplex.homOfLE (InfinityCat.core_eq_core _).le }) fun _ => rfl
  exact h.of_iso e

/-- The entries of a line other than its own are constant. -/
theorem sliceFunctor_comp_eval_of_ne {d : ℕ} {i j : Fin d} (h : j ≠ i)
    (K : Fin d → SimplexCategory) :
    sliceFunctor i K ⋙ Pi.eval (fun _ => SimplexCategory) j = (Functor.const _).obj (K j) := by
  rw [sliceFunctor, Functor.pi'_eval, if_neg h]

/-- The entry of a line at its own place is the variable. -/
theorem sliceFunctor_comp_eval_self {d : ℕ} (i : Fin d) (K : Fin d → SimplexCategory) :
    sliceFunctor i K ⋙ Pi.eval (fun _ => SimplexCategory) i = 𝟭 _ := by
  rw [sliceFunctor, Functor.pi'_eval, if_pos rfl]

variable {n m : ℕ} {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
  {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}}
  (hπ : ∀ l, InfinityCat.IsSymmetricMonoidal (π.app l))
  (hdeg : ∀ (l : Fin m → SimplexCategory) (e : (𝒱.obj (op (zeroIndex m))) _⦋1⦌),
    IsCoCartesianEdge (π.app (op (zeroIndex m))) e →
      IsCoCartesianEdge (π.app (op l)) ((𝒱.map (toZero l).op).app _ e))
  (hn : 1 ≤ n)
  (hgood : ∀ (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
    IsDeltaOfSymmetric (π.app (op (zeroIndex m))) r → HasGoodRelativeTensorProducts r)

include hπ hdeg hn hgood

/-- In the direction of the maps of algebras a `Γ`-object of composite algebras in rows is the
classifying diagram of the algebras of a row. -/
theorem nonempty_slice_castAdd_last_iso
    {Y : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m)} (hY : IsAlgRows π n Y) (k : SegalGamma)
    (K : Fin (n + 1 + m) → SimplexCategory) :
    Nonempty ((Y.obj k).slice (Fin.castAdd m (Fin.last n)) K ≅ InfinityCat.classifyingDiagram
      (rowAlg π n k ((initFunctor n).obj ((takeFunctor (n + 1) m).obj K))
        ((dropFunctor (n + 1) m).obj K) : SSet.{u})) := by
  let i := Fin.castAdd m (Fin.last n)
  let I₀ := (initFunctor n).obj ((takeFunctor (n + 1) m).obj K)
  let l₀ := (dropFunctor (n + 1) m).obj K
  have hI : (Functor.const SimplexCategory).obj I₀ =
      sliceFunctor i K ⋙ takeFunctor (n + 1) m ⋙ initFunctor n := Functor.pi_ext _ _ fun t =>
    (sliceFunctor_comp_eval_of_ne (i := i) (j := Fin.castAdd m t.castSucc)
      (fun h => (Fin.castSucc_lt_last t).ne (Fin.castAdd_injective _ _ h)) K).symm
  have hl : (Functor.const SimplexCategory).obj l₀ =
      sliceFunctor i K ⋙ dropFunctor (n + 1) m := Functor.pi_ext _ _ fun t =>
    (sliceFunctor_comp_eval_of_ne (i := i) (j := Fin.natAdd (n + 1) t)
      (fun h => by simp [i, Fin.ext_iff] at h; omega) K).symm
  have hj : 𝟭 SimplexCategory = sliceFunctor i K ⋙ takeFunctor (n + 1) m ⋙
      Pi.eval (fun _ => SimplexCategory) (Fin.last n) := (sliceFunctor_comp_eval_self i K).symm
  refine nonempty_restriction_iso hπ hdeg hn hgood hY k (sliceFunctor i K) (eqToIso hI)
    (eqToIso hl) (eqToIso hj) (InfinityCat.classifyingDiagram (rowAlg π n k I₀ l₀ : SSet.{u}))
    (fun j => chainsIncl k π I₀ l₀ j) (fun j => mono_chainsIncl k π I₀ l₀ j) (fun _ => rfl)
    fun {c c'} f => by
      show InfinityCat.coreMap ((MonoidalClosed.pre (SSet.stdSimplex.{u}.map f)).app _) ≫
        chainsIncl k π I₀ l₀ c = chainsIncl k π I₀ l₀ c' ≫ tripleMap 𝒱 k (𝟙 I₀) (𝟙 l₀) f
      rw [tripleMap_id_id, chainsIncl, chainsIncl]
      simp only [Category.assoc]
      refine (InfinityCat.coreMap_ι_assoc _ _).trans ?_
      rw [← (MonoidalClosed.pre (SSet.stdSimplex.{u}.map f)).naturality_assoc,
        ← (MonoidalClosed.pre (SSet.stdSimplex.{u}.map f)).naturality]

/-- A `Γ`-object of composite algebras in rows is a Segal space in the direction of the maps of
algebras. -/
theorem isSegalSpace_slice_castAdd_last
    {Y : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m)} (hY : IsAlgRows π n Y) (k : SegalGamma)
    (K : Fin (n + 1 + m) → SimplexCategory) :
    IsSegalSpace ((Y.obj k).slice (Fin.castAdd m (Fin.last n)) K) :=
  have := quasicategory_rowAlg (n := n) hπ k
  (nonempty_slice_castAdd_last_iso hπ hdeg hn hgood hY k K).elim fun e =>
    (isSegalSpace_classifyingDiagram _).of_iso e.symm

end HigherCat.Bridge
