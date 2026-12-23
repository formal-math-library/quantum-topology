import Canon.CategoryTheory.Omega.Basic.InftyCat
import Canon.HigherCat.ZeroTruncated
import Canon.Lemmas.HigherCat.ConstantPathsFibre
import Canon.Lemmas.InfinityCat.SimplexContractions

/-!
# Towers of discrete levels are strict

An ∞-category all of whose levels have only constant paths is strict: its objects form a set, and
its ∞-categories of morphisms have such levels again. The point, the suspension of an ∞-category
with such levels, and so the disks, are of this kind.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.NUpleSimplicialSpace

namespace ComplementaryLemmas.InftyCat

section Discrete

variable {K : SSet.{u}}

/-- In a simplicial set with only constant paths every simplex is the degenerate one at its first
vertex. -/
theorem eq_map_const (hK : HasConstantPaths K) {n : ℕ} (s : K _⦋n⦌) :
    s = K.map (SimplexCategory.const ⦋n⦌ ⦋n⦌ 0).op s := by
  let f : Δ[n] ⟶ K := SSet.yonedaEquiv.symm s
  have hf (g : ⦋n⦌ ⟶ ⦋n⦌) : f.app _ (SSet.stdSimplex.objEquiv.symm g) = K.map g.op s :=
    SSet.yonedaEquiv_symm_app_objEquiv_symm s g
  have h := congrArg (fun Φ : Δ[1] ⊗ Δ[n] ⟶ K => Φ.app (op ⦋n⦌)
    (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 1),
      SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n⦌))) (hK _ (InfinityCat.fromFirstVertex n ≫ f))
  refine Eq.trans ?_ (h.trans ?_)
  · refine Eq.trans ?_ (hf (𝟙 _)).symm
    rw [op_id, K.map_id]
    rfl
  · exact hf (SimplexCategory.const ⦋n⦌ ⦋n⦌ 0)

/-- In a simplicial set with only constant paths all operators between two degrees agree. -/
theorem map_eq_map (hK : HasConstantPaths K) {m n : ℕ} (f g : ⦋m⦌ ⟶ ⦋n⦌) (s : K _⦋n⦌) :
    K.map f.op s = K.map g.op s := by
  rw [eq_map_const hK s, ← Functor.map_comp_apply, ← Functor.map_comp_apply]
  rfl

/-- In a simplicial set with only constant paths different vertices lie in different components. -/
theorem π₀_mk_injective (hK : HasConstantPaths K) :
    Function.Injective (SSet.π₀.mk : K _⦋0⦌ → SSet.π₀ K) := by
  let g : SSet.π₀ K → K _⦋0⦌ := SSet.π₀.lift id fun x y e =>
    e.src_eq.symm.trans ((map_eq_map hK _ _ e.edge).trans e.tgt_eq)
  exact Function.LeftInverse.injective (g := g) fun _ => rfl

/-- A simplicial set with only constant paths is homotopically discrete. -/
theorem isHomotopicallyDiscrete_of_hasConstantPaths (hK : HasConstantPaths K) :
    IsHomotopicallyDiscrete K := by
  let q : K ⟶ discrete.obj (SSet.π₀ K) := discreteHomEquiv.symm id
  have (j : SimplexCategoryᵒᵖ) : IsIso (q.app j) := by
    induction j using Opposite.rec with | _ j
    induction j using SimplexCategory.rec with | _ j
    refine (isIso_iff_bijective _).2 ⟨fun s t h => ?_, fun c => ?_⟩
    · have h' : vertex (n := ⦋j⦌) s 0 = vertex (n := ⦋j⦌) t 0 := π₀_mk_injective hK h
      have key (s : K _⦋j⦌) :
          s = K.map (SimplexCategory.const ⦋j⦌ ⦋0⦌ 0).op (vertex (n := ⦋j⦌) s 0) :=
        (eq_map_const hK s).trans (Functor.map_comp_apply K
          (SimplexCategory.const ⦋0⦌ ⦋j⦌ 0).op (SimplexCategory.const ⦋j⦌ ⦋0⦌ 0).op s)
      exact (key s).trans ((congrArg _ h').trans (key t).symm)
    · obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c
      refine ⟨K.map (SimplexCategory.const ⦋j⦌ ⦋0⦌ 0).op x, congrArg SSet.π₀.mk ?_⟩
      refine (Functor.map_comp_apply K _ _ x).symm.trans ?_
      refine (map_eq_map hK _ (𝟙 _) x).trans ?_
      rw [op_id, K.map_id]
      rfl
  have : IsIso q := NatIso.isIso_of_isIso_app _
  exact isWeakEquivalence_of_isIso q

/-- A simplicial set in which every simplex is degenerate at its first vertex has only constant
paths. -/
theorem hasConstantPaths_of_eq_map_const
    (h : ∀ (n : ℕ) (s : K _⦋n⦌), s = K.map (SimplexCategory.const ⦋n⦌ ⦋n⦌ 0).op s) :
    HasConstantPaths K := by
  let m : K ⟶ discrete.obj (K _⦋0⦌) :=
    { app := fun j => ↾fun s => vertex (n := j.unop) s 0
      naturality := fun i j f => by
        ext s
        induction i using Opposite.rec with | _ i
        induction i using SimplexCategory.rec with | _ i
        refine (Functor.map_comp_apply K f _ s).symm.trans ?_
        change _ = K.map (SimplexCategory.const ⦋0⦌ ⦋i⦌ 0).op s
        rw [h i s, ← Functor.map_comp_apply, ← Functor.map_comp_apply]
        rfl }
  have (j : SimplexCategoryᵒᵖ) : Mono (m.app j) := by
    induction j using Opposite.rec with | _ j
    induction j using SimplexCategory.rec with | _ j
    refine (mono_iff_injective _).2 fun s t e => ?_
    have key (s : K _⦋j⦌) :
        s = K.map (SimplexCategory.const ⦋j⦌ ⦋0⦌ 0).op (vertex (n := ⦋j⦌) s 0) :=
      (h j s).trans (Functor.map_comp_apply K
        (SimplexCategory.const ⦋0⦌ ⦋j⦌ 0).op (SimplexCategory.const ⦋j⦌ ⦋0⦌ 0).op s)
    exact (key s).trans ((congrArg _ e).trans (key t).symm)
  have : Mono m := NatTrans.mono_of_mono_app m
  exact (hasConstantPaths_discrete _).of_mono m

/-- The levels of a suspension have only constant paths if those of the space of arrows do. -/
theorem hasConstantPaths_suspension {n : ℕ} {Z : NUpleSimplicialSpace.{u} n}
    (hZ : ∀ k, HasConstantPaths (Z.obj k)) (k : (Fin (n + 1) → SimplexCategory)ᵒᵖ) :
    HasConstantPaths ((suspension.obj Z).obj k) := by
  refine hasConstantPaths_of_eq_map_const fun m s => ?_
  obtain ⟨⟨c, z⟩, hp⟩ := (show SuspensionSimplex Z k.unop (op ⦋m⦌) from s)
  refine SuspensionSimplex.ext rfl ?_
  cases z with
  | none => rfl
  | some a => exact congrArg some (eq_map_const (hZ _) a)

end Discrete

/-- All levels of all stages have only constant paths. -/
def HasDiscreteLevels (A : InftyCat.{u}) : Prop := ∀ n k, HasConstantPaths ((A.stage n).obj k)

namespace HasDiscreteLevels

variable {A : InftyCat.{u}}

/-- The objects form a set. -/
theorem isHomotopicallyDiscrete_objects (hA : A.HasDiscreteLevels) :
    IsHomotopicallyDiscrete A.objects :=
  isHomotopicallyDiscrete_of_hasConstantPaths (hA 0 _)

/-- The ∞-categories of morphisms have discrete levels. -/
theorem mor (hA : A.HasDiscreteLevels) (x y : A.objects _⦋0⦌) : (A.mor x y).HasDiscreteLevels :=
  fun n => hasConstantPaths_homSpace _ (hA (n + 1)) _ _

/-- A property of ∞-categories and dimensions that is inherited from the objects and the
∞-categories of morphisms, as strictness is, holds for discrete levels. -/
theorem induction {P : ℕ → InftyCat.{u} → Prop}
    (zero : ∀ A : InftyCat.{u}, IsHomotopicallyDiscrete A.objects → P 0 A)
    (succ : ∀ (n : ℕ) (A : InftyCat.{u}), IsHomotopicallyDiscrete A.objects →
      (∀ x y, P n (A.mor x y)) → P (n + 1) A) (n : ℕ) (hA : A.HasDiscreteLevels) : P n A := by
  induction n generalizing A with
  | zero => exact zero A hA.isHomotopicallyDiscrete_objects
  | succ n ih => exact succ n A hA.isHomotopicallyDiscrete_objects fun x y => ih (hA.mor x y)

end HasDiscreteLevels

/-- A space with only constant paths, as an ∞-category. -/
theorem hasDiscreteLevels_ofSpace {K : SSet.{u}} [SSet.KanComplex K] (hK : HasConstantPaths K) :
    (ofSpace K).HasDiscreteLevels :=
  fun _ _ => hK

/-- The suspension of an ∞-category with discrete levels has discrete levels. -/
theorem HasDiscreteLevels.susp {A : InftyCat.{u}} (hA : A.HasDiscreteLevels) :
    A.susp.HasDiscreteLevels
  | 0, _ => hasConstantPaths_suspension (hA 0) _
  | n + 1, k => hasConstantPaths_suspension (hA n) k

end ComplementaryLemmas.InftyCat
