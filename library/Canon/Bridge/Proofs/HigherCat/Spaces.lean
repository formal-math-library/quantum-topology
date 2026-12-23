import Canon.Bridge.Proofs.HigherCat.SegalSpace
import Canon.HigherCat.GammaComplete
import Canon.Other.Proofs.HigherCategory.SegalSpace.SymmetricMonoidal

/-!
# Symmetric monoidal complete n-fold Segal spaces in the two parts of the library

An n-fold, or complete n-fold, Segal space of the library `Canon.MultiSimplicialSpace` is one of
the library `HigherCat`, and a symmetric monoidal complete n-fold Segal space written as one
functor on `Γ × (Δ^op)^n` gives one written as a functor from `Γ` to n-uple simplicial spaces,
along the functor `toCanonGamma` between the two forms of Segal's category.

## Main definitions and results

* `HigherCat.Bridge.toCanonGamma`: the functor between the two forms of Segal's category.
* `HigherCat.Bridge.ofGammaSpace A`: the functor from `Γ` induced by a diagram `A`.
* `HigherCat.Bridge.isSymmetricMonoidalComplete_ofGammaSpace`
-/

universe u

open CategoryTheory Simplicial Opposite Limits

namespace HigherCat.Bridge

variable {n : ℕ}

/-- An n-uple Segal space of the first definition is one of the second. -/
theorem isNUpleSegal_of_canon {X : NUpleSimplicialSpace.{u} n}
    (h : Canon.MultiSimplicialSpace.IsNUpleSegalSpace X) : IsNUpleSegal X :=
  fun i k => isSegalSpace_of_canon (h.isSegal i k)

/-- An n-fold Segal space of the first definition is one of the second. -/
theorem isNFoldSegal_of_canon {X : NUpleSimplicialSpace.{u} n}
    (h : Canon.MultiSimplicialSpace.IsNFoldSegalSpace X) : IsNFoldSegal X := by
  refine ⟨isNUpleSegal_of_canon h.toIsNUpleSegalSpace, fun i k k' => ?_⟩
  let M := (freezeFunctor i k).obj k'
  have hM : ∀ j, M j = if j < i then k j else if j = i then ⦋0⦌ else k' j := fun j => by
    simp only [M, freezeFunctor, Functor.pi'_obj]
    split_ifs <;> rfl
  have hMi : M i = ⦋0⦌ := by rw [hM, if_neg (lt_irrefl i), if_pos rfl]
  have hz : ∀ j, ¬ j < i → (freezeFunctor i k).obj (zeroIndex n) j = ⦋0⦌ := fun j hj => by
    simp only [freezeFunctor, Functor.pi'_obj, if_neg hj]
    split_ifs <;> rfl
  have hN : Canon.MultiSimplicialSpace.zeroAbove i M =
      (freezeFunctor i k).obj (zeroIndex n) := by
    funext j
    by_cases hj : j < i
    · rw [Canon.MultiSimplicialSpace.zeroAbove, if_neg (not_lt.2 hj.le), hM, if_pos hj]
      simp only [freezeFunctor, Functor.pi'_obj, if_pos hj]
      rfl
    · rw [hz j hj, Canon.MultiSimplicialSpace.zeroAbove]
      split_ifs with h'
      · rfl
      · rw [le_antisymm (not_lt.1 h') (not_lt.1 hj), hMi]
  have hmap : (freezeFunctor i k).map (toZero k') =
      Canon.MultiSimplicialSpace.toZeroAbove i M ≫ eqToHom hN := by
    funext j
    by_cases hj : j < i
    · have hL : (freezeFunctor i k).map (toZero k') j = eqToHom (by
          simp only [freezeFunctor, Functor.pi'_obj, if_pos hj]; rfl) := by
        have e : ∀ {F : (Fin n → SimplexCategory) ⥤ SimplexCategory}
            (_ : F = (Functor.const _).obj (k j)) (hh : F.obj k' = F.obj (zeroIndex n)),
            F.map (toZero k') = eqToHom hh := by
          rintro F rfl hh
          rfl
        exact e (if_pos hj) _
      rw [hL, Pi.comp_apply, Functor.eqToHom_proj, Canon.MultiSimplicialSpace.toZeroAbove,
        dif_neg (not_lt.2 hj.le)]
      exact (eqToHom_trans _ _).symm
    · have := hz j hj
      generalize (freezeFunctor i k).map (toZero k') j = a
      generalize (Canon.MultiSimplicialSpace.toZeroAbove i M ≫ eqToHom hN) j = b
      revert a b
      rw [this]
      intro a b
      exact Subsingleton.elim _ _
  change IsWeakEquivalence (X.map ((freezeFunctor i k).map (toZero k')).op)
  rw [hmap, op_comp, X.map_comp]
  exact (isWeakEquivalence_of_isIso _).comp
    ((isWeakEquivalence_iff _).1 (h.essentiallyConstant i M hMi))

/-- A complete n-fold Segal space of the first definition is one of the second. -/
theorem isCompleteNFoldSegal_of_canon {X : NUpleSimplicialSpace.{u} n}
    (h : Canon.MultiSimplicialSpace.IsCompleteNFoldSegalSpace X) : IsCompleteNFoldSegal X :=
  ⟨isNFoldSegal_of_canon h.toIsNFoldSegalSpace, fun k => h.isKan (op k), fun i k =>
    isCompleteSegalSpace_of_canon (h.isComplete i (zeroAfter i k) fun _ hj => if_pos hj)⟩

/-- The functor between the two forms of Segal's category: a based map of `{0, …, m}` is
recorded by its values away from the base point. -/
def toCanonGamma : SegalGamma ⥤ Canon.SegalGamma where
  obj m := ⟨m⟩
  map {m k} f := ⟨fun i => finSuccEquiv _ (f.hom.toFun i.succ)⟩
  map_id m := by
    apply Canon.SegalGamma.Hom.ext
    funext i
    exact finSuccEquiv_succ i
  map_comp {m k l} f g := by
    apply Canon.SegalGamma.Hom.ext
    funext i
    change finSuccEquiv _ (g.hom.toFun (f.hom.toFun i.succ)) =
      (finSuccEquiv _ (f.hom.toFun i.succ)).bind fun j => finSuccEquiv _ (g.hom.toFun j.succ)
    generalize f.hom.toFun i.succ = x
    induction x using Fin.cases with
    | zero =>
      rw [finSuccEquiv_zero]
      exact (congrArg (finSuccEquiv _) g.hom.map_point).trans finSuccEquiv_zero
    | succ j => rw [finSuccEquiv_succ]; rfl

/-- The functor carries the Segal morphisms to the Segal maps. -/
theorem toCanonGamma_map_segalMorphism (m : ℕ) (β : Fin m) :
    toCanonGamma.map (SegalGamma.segalMorphism m β) = Canon.SegalGamma.proj m β := by
  apply Canon.SegalGamma.Hom.ext
  refine funext fun i : Fin m => ?_
  change finSuccEquiv 1 (if i.succ.val = β.succ.val then 1 else 0) = if i = β then some 0 else none
  by_cases h : i = β
  · rw [if_pos h, if_pos (by rw [h])]
    rfl
  · rw [if_neg h, if_neg fun e => h (Fin.succ_injective _ (Fin.ext e))]
    rfl

/-- The functor from Segal's category to n-uple simplicial spaces of a diagram on
`Γ × (Δ^op)^n`. -/
def ofGammaSpace (A : Canon.GammaSpace.{u} n) : SegalGamma ⥤ NUpleSimplicialSpace.{u} n :=
  toCanonGamma ⋙ A.levels

/-- A diagram that is a symmetric monoidal complete n-fold Segal space gives a functor from
Segal's category that is one. -/
theorem isSymmetricMonoidalComplete_ofGammaSpace {A : Canon.GammaSpace.{u} n}
    (h : A.IsSymmetricMonoidalCompleteNFoldSegalSpace) :
    IsSymmetricMonoidalComplete (ofGammaSpace A) := by
  refine ⟨⟨fun m => isNFoldSegal_of_canon (h.isNFold m), fun m k => ?_⟩,
    fun m => isCompleteNFoldSegal_of_canon (h.isComplete m)⟩
  have hs := (isWeakEquivalence_iff _).1 (h.segal m k)
  have e : ∀ β : Fin m, ((ofGammaSpace A).map (SegalGamma.segalMorphism m β)).app k =
      (A.levelMap (Canon.SegalGamma.proj m β)).app k := fun β =>
    congrArg (fun t => (A.levels.map t).app k) (toCanonGamma_map_segalMorphism m β)
  have e' : (fun β : Fin m => ((ofGammaSpace A).map (SegalGamma.segalMorphism m β)).app k) =
      fun β : Fin m => (A.levelMap (Canon.SegalGamma.proj m β)).app k := funext e
  rw [e']
  exact hs

end HigherCat.Bridge
