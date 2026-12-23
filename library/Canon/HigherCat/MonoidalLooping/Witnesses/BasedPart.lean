import Canon.HigherCat.DwyerKan.Witnesses.DwyerKanComplete
import Canon.Lemmas.HigherCat.DeloopingSegal
import Canon.Lemmas.HigherCat.EnMonoidalOfBar
import Canon.Lemmas.HigherCat.LoopingBasedPart
import Canon.Lemmas.HigherCat.NFoldLoopingMonoidal

/-!
# The part of an `(∞, n + 1)`-category at an object is a monoid

The part `basedPart X x` of an `(∞, n + 1)`-category `X` at an object `x` has as its m-simplices
in the first direction the chains of `m` composable arrows between copies of `x`. It is a monoid
in `(∞, n)`-categories, the endomorphisms of `x` with their composition.

## Main statements

* `HigherCat.isIteratedMonoid_swapIndices`: which (n+k)-fold Segal spaces are bar constructions.
* `HigherCat.isIteratedMonoid_basedPart`
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite

namespace HigherCat

open NUpleSimplicialSpace

variable {n k : ℕ}

/-! ### Bar constructions -/

/-- Renumbering the directions along an equality keeps completeness in a direction. -/
theorem SatisfiesCSS.cast_comp {a b : ℕ} (h : a = b) {X : NUpleSimplicialSpace.{u} a} {i : Fin a}
    (hX : SatisfiesCSS X i) : SatisfiesCSS (show NUpleSimplicialSpace.{u} b from
      (Functor.pi' fun j : Fin a =>
        Pi.eval (fun _ : Fin b => SimplexCategory) (Fin.cast h j)).op ⋙ X) (Fin.cast h i) := by
  subst h
  exact hX

/-- An (n+k)-fold Segal space is the bar construction of an `E_k`-monoidal `(∞, n)`-category when
it is complete in the directions from `k` on and its levels with a `0` before are contractible. -/
theorem isIteratedMonoid_swapIndices {X : NUpleSimplicialSpace.{u} (n + k)} (hX : IsNFoldSegal X)
    (kX : ∀ K, SSet.KanComplex (X.obj K))
    (hC : ∀ i : Fin (n + k), k ≤ (i : ℕ) → SatisfiesCSS X i)
    (hJ : ∀ i : Fin (n + k), (i : ℕ) < k → ∀ K : Fin (n + k) → SimplexCategory, K i = ⦋0⦌ →
      IsWeakEquivalence (CartesianMonoidalCategory.toUnit (X.obj (op K)))) :
    IsIteratedMonoid k X.swapIndices := by
  have hS : IsNFoldSegal X.swapIndices := hX.cast_comp (Nat.add_comm n k)
  refine ⟨fun a => ?_, fun i K hi => ?_, fun i K => hS.1 _ K⟩
  · refine isCompleteNFoldSegal_prependIndexFunctor_comp (fun j K => hS.1 _ K)
      (fun j K => hS.2 _ K) (fun K => kX _) (fun j => ?_) a
    exact (hC (Fin.cast (Nat.add_comm k n) (Fin.natAdd k j)) (by simp)).cast_comp
      (Nat.add_comm n k)
  · exact hJ (Fin.cast (Nat.add_comm k n) (Fin.castAdd n i)) (by simp) _ hi

/-! ### The part at an object -/

/-- The levelwise powers of an n-fold Segal space by the vertices of a simplex form an n-fold
Segal space. -/
theorem IsNFoldSegal.comp_vertexPower_obj {A : NUpleSimplicialSpace.{u} n} (hA : IsNFoldSegal A)
    (kA : ∀ K, SSet.KanComplex (A.obj K)) (a : SimplexCategoryᵒᵖ) :
    IsNFoldSegal (A ⋙ vertexPower.obj a) :=
  ⟨fun i K => isSegalSpace_comp_vertexPower_obj (hA.1 i K) a, fun i K L =>
    have := kA (op ((freezeFunctor i K).obj L))
    have := kA (op ((freezeFunctor i K).obj (zeroIndex n)))
    IsWeakEquivalence.vertexPower_map a (hA.2 i K L)⟩

/-- The coskeleton of the levels with first index `0` of a fold Segal space is a fold Segal
space. -/
theorem isNFoldSegal_vertexCosk {X : NUpleSimplicialSpace.{u} (n + 1)} (hX : IsNFoldSegal X) :
    IsNFoldSegal (vertexCosk X) := by
  have kA : ∀ K, SSet.KanComplex ((X.curry _⦋0⦌).obj K) := fun _ => hX.kanComplex_level _
  refine isNFoldSegal_joinFirst _ (fun κ => ?_)
    (fun a => (hX.curry_obj ⦋0⦌).comp_vertexPower_obj kA (op a)) fun L => ?_
  · have := kA (op κ)
    exact isSegalSpace_vertexPower_flip_obj ((X.curry _⦋0⦌).obj (op κ))
  · have := kA (op L)
    have := kA (op (zeroIndex n))
    exact IsWeakEquivalence.vertexPower_map (op ⦋0⦌) (hX.isEssentiallyConstant_curry_zero L)

/-- The coskeleton of the levels with first index `0` is complete in a later direction when the
given space is. -/
theorem satisfiesCSS_vertexCosk {X : NUpleSimplicialSpace.{u} (n + 1)} {i : Fin n}
    (h : SatisfiesCSS X i.succ) : SatisfiesCSS (vertexCosk X) i.succ := fun K => by
  refine isCompleteSegalSpace_slice_succ_joinFirst _ i (zeroAfter i.succ K) ?_
  have e : (fun j : Fin n => zeroAfter i.succ K j.succ) = zeroAfter i fun j => K j.succ :=
    funext fun j => if_congr Fin.succ_lt_succ_iff rfl rfl
  rw [e]
  exact isCompleteSegalSpace_comp_vertexPower_obj (h.curry_obj ⦋0⦌ _) _

/-- Splitting off the first index and putting it back changes nothing. -/
theorem isIso_splitJoin_app (X : NUpleSimplicialSpace.{u} (n + 1)) :
    IsIso ((splitJoin n).app X) := by
  have h : ∀ k, IsIso (relabelFirst n k) := fun k =>
    ⟨fun i => Fin.cases (𝟙 _) (fun _ => 𝟙 _) i,
      funext fun i =>
        Fin.cases (Category.id_comp (𝟙 (k 0))) (fun j => Category.id_comp (𝟙 (k j.succ))) i,
      funext fun i =>
        Fin.cases (Category.id_comp (𝟙 (k 0))) (fun j => Category.id_comp (𝟙 (k j.succ))) i⟩
  have : ∀ k, IsIso (((splitJoin n).app X).app k) := fun k => by
    have := h k.unop
    exact inferInstanceAs (IsIso (X.map (relabelFirst n k.unop).op))
  exact NatIso.isIso_of_isIso_app _

/-- An (n+1)-uple simplicial space is isomorphic to itself with the first index split off and put
back. -/
theorem nonempty_iso_joinFirst (X : NUpleSimplicialSpace.{u} (n + 1)) :
    Nonempty (X ≅ (joinFirst n).obj ((splitFirst n).obj X)) :=
  have := isIso_splitJoin_app X
  ⟨(asIso ((splitJoin n).app X)).symm⟩

/-- The part of a fold Segal space at an object is a fold Segal space. -/
theorem isNFoldSegal_basedPart {X : NUpleSimplicialSpace.{u} (n + 1)} (hX : IsNFoldSegal X)
    (x : X.Obj) : IsNFoldSegal (basedPart X x) :=
  isNFoldSegal_hoPullbackFunctor _ _ (hX.of_iso (nonempty_iso_joinFirst X).some)
    (isNFoldSegal_vertexCosk hX)
    (isNFoldSegal_of_forall_isTerminal _ fun _ => ⟨SSet.stdSimplex.isTerminalObj₀⟩)

/-- The part of a fold Segal space at an object is complete in a later direction when the space
is. -/
theorem satisfiesCSS_basedPart {X : NUpleSimplicialSpace.{u} (n + 1)} {i : Fin n}
    (hX : SatisfiesCSS X i.succ) (x : X.Obj) : SatisfiesCSS (basedPart X x) i.succ :=
  .hoPullbackFunctor _ _ (hX.of_iso (nonempty_iso_joinFirst X).some) (satisfiesCSS_vertexCosk hX)
    (satisfiesCSS_const_point i.succ)

/-- The levels with first index `0` of the part at an object are weakly contractible. -/
theorem isWeakEquivalence_toUnit_basedPart {X : NUpleSimplicialSpace.{u} (n + 1)} (x : X.Obj)
    (K : Fin (n + 1) → SimplexCategory) (hK : K 0 = ⦋0⦌) :
    IsWeakEquivalence (CartesianMonoidalCategory.toUnit ((basedPart X x).obj (op K))) := by
  have e : K = (consFunctor n).obj (⦋0⦌, fun j => K j.succ) :=
    funext fun i => Fin.cases hK (fun _ => rfl) i
  rw [e]
  have h := (isWeakEquivalence_basedPart_zero_snd x fun j => K j.succ).comp
    (isWeakEquivalence_of_isIso (SSet.stdSimplex.isTerminalObj₀.{u}.uniqueUpToIso
      CartesianMonoidalCategory.isTerminalTensorUnit).hom)
  rwa [CartesianMonoidalCategory.toUnit_unique (_ ≫ _)
    (CartesianMonoidalCategory.toUnit _)] at h

/-- The part of an `(∞, n + 1)`-category at an object is a monoid in `(∞, n)`-categories. -/
theorem isIteratedMonoid_basedPart {X : NUpleSimplicialSpace.{u} (n + 1)}
    (hX : IsCompleteNFoldSegal X) (x : X.Obj) :
    IsIteratedMonoid 1 (NUpleSimplicialSpace.swapIndices (k := 1) (basedPart X x)) := by
  have hB := isNFoldSegal_basedPart hX.1 x
  refine isIteratedMonoid_swapIndices (k := 1) hB hB.kanComplex_level (fun i hi => ?_)
    fun i hi K hK => ?_
  · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 (fun h : i = 0 => by simp [h] at hi)
    exact satisfiesCSS_basedPart (hX.2.2 j.succ) x
  · obtain rfl : i = 0 := Fin.ext (Nat.lt_one_iff.1 hi)
    exact isWeakEquivalence_toUnit_basedPart x K hK

end HigherCat
