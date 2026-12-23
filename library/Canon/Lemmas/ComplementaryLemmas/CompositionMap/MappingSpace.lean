import Canon.AlgebraicTopology.Quasicategory.MappingSpace
import Canon.Lemmas.SatakeTheory.DisjointAction.SliceFibration

/-!
# The left mapping spaces of a quasicategory are quasicategories

A simplex of `Hom^L_X(x, z)` is a simplex of `X`, one dimension higher, that starts at `x` and is
constant at `z` after it.  An inner horn of such simplices, together with the constant face
opposite to the first vertex, is an inner horn of `X`.

## Main results

* `ComplementaryLemmas.CompositionMap.homL_δ`: the faces of a simplex of the left mapping space.
* The instance `Quasicategory (homL X x z)` for a quasicategory `X`.
-/

universe u

open CategoryTheory Simplicial Opposite SSet SimplexCategory

noncomputable section

namespace ComplementaryLemmas.CompositionMap

variable {X : SSet.{u}} {x z : X _⦋0⦌}

/-- Adding a first vertex to the inclusion of a face gives the inclusion of the next face. -/
theorem addBottom_map_δ {n : ℕ} (j : Fin (n + 2)) :
    addBottom.map (δ j) = δ (j.succ : Fin (n + 3)) := by
  refine Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ ?_))
  induction i using Fin.cases with
  | zero => exact (Fin.succ_succAbove_zero j).symm
  | succ i => exact (Fin.succ_succAbove_succ j i).symm

/-- The faces of a simplex of the left mapping space are the faces that contain its first
vertex. -/
theorem homL_δ {n : ℕ} (j : Fin (n + 2)) (s : (homL X x z : SSet.{u}) _⦋n + 1⦌) :
    (((homL X x z : SSet.{u}).δ j s).1 : X _⦋n + 1⦌) = X.δ (j.succ : Fin (n + 3)) s.1 :=
  congrArg (fun g : ⦋n + 1⦌ ⟶ ⦋n + 2⦌ ↦ X.map g.op s.1) (addBottom_map_δ j)

/-- The left mapping spaces of a quasicategory are quasicategories. -/
instance [Quasicategory X] : Quasicategory (homL X x z : SSet.{u}) where
  hornFilling' n i σ₀ h₀ h₁ := by
    let η : ∀ j, j ≠ i → (homL X x z : SSet.{u}) _⦋n + 1⦌ :=
      fun j hj ↦ SSet.yonedaEquiv (horn.ι i j hj ≫ σ₀)
    let c (n : ℕ) : X _⦋n⦌ := X.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op z
    have hc {n : ℕ} (k : Fin (n + 2)) : X.δ k (c (n + 1)) = c n :=
      (Functor.map_comp_apply X _ _ z).symm
    let B : Fin (n + 3) → X _⦋n + 2⦌ := fun j ↦ if hj : j = i then c _ else (η j hj).1
    have hB : ∀ j (hj : j ≠ i), B j = (η j hj).1 := fun j hj ↦ dif_neg hj
    have hB₀ : ∀ j, j ≠ i → X.δ 0 (B j) = c _ := fun j hj ↦ by
      rw [hB j hj]
      exact (η j hj).2.2
    have hBB : ∀ j k (_ : j ≠ i) (_ : k ≠ i) (h : j < k), X.δ k (B j) =
        X.δ (j.succ.castPred (Fin.ne_last_of_lt (Fin.succ_lt_succ_iff.2 h))) (B k) := by
      intro j k hj hk h
      obtain ⟨k, rfl⟩ := k.eq_succ_of_ne_zero (Fin.ne_zero_of_lt h)
      obtain ⟨j, rfl⟩ := j.eq_castSucc_of_ne_last (Fin.ne_last_of_lt h)
      have e : (homL X x z : SSet.{u}).δ k (η j.castSucc hj) =
          (homL X x z : SSet.{u}).δ j (η k.succ hk) := by
        have := horn.IsCompatible.of_hom σ₀ j.castSucc k.succ hj hk h
        rw [← InfinityCat.yonedaEquiv_δ_comp, ← InfinityCat.yonedaEquiv_δ_comp]
        exact congrArg SSet.yonedaEquiv this
      rw [hB _ hj, hB _ hk]
      exact (homL_δ k (η j.castSucc hj)).symm.trans
        ((congrArg Subtype.val e).trans (homL_δ j (η k.succ hk)))
    obtain ⟨s, hs, -⟩ := SatakeTheory.DisjointAction.exists_simplex_of_faces
      (p := stdSimplex.isTerminalObj₀.from X) (i := i.succ) (Fin.cases (c _) B)
      (stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0))
      (fun j k hj hk h ↦ by
        obtain ⟨k, rfl⟩ := k.eq_succ_of_ne_zero (Fin.ne_zero_of_lt h)
        have hk' : k ≠ i := fun e ↦ hk (congrArg Fin.succ e)
        rw [Fin.pred_succ]
        induction j using Fin.cases with
        | zero => exact (hc k).trans (hB₀ k hk').symm
        | succ j =>
          exact hBB j k (fun e ↦ hj (congrArg Fin.succ e)) hk' (Fin.succ_lt_succ_iff.1 h))
      (fun j hj ↦ stdSimplex.objEquiv.injective (Subsingleton.elim _ _))
      fun σ₀ _ _ ↦ by
        obtain ⟨σ, hσ⟩ := Quasicategory.hornFilling (Fin.succ_pos i)
          (Fin.succ_lt_succ_iff.2 h₁) σ₀
        exact ⟨σ, hσ.symm, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
    have hsB : ∀ j (hj : j ≠ i), X.δ j.succ s = (η j hj).1 := fun j hj ↦
      (hs _ fun e ↦ hj (Fin.succ_injective _ e)).trans (hB j hj)
    let t : (homL X x z : SSet.{u}) _⦋n + 2⦌ := ⟨s, by
      refine Eq.trans ?_ (η 0 h₀.ne).2.1
      rw [← hsB]
      refine Eq.trans ?_ (Functor.map_comp_apply X _ _ s)
      exact congrArg (fun g : ⦋0⦌ ⟶ ⦋n + 3⦌ ↦ X.map g.op s) (Hom.ext_zero_left _ _ rfl),
      hs 0 (Fin.succ_ne_zero i).symm⟩
    refine ⟨SSet.yonedaEquiv.symm t, horn.hom_ext' fun j hj ↦ SSet.yonedaEquiv.injective ?_⟩
    rw [horn.ι_ι_assoc, InfinityCat.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    exact Subtype.ext ((hsB j hj).symm.trans (homL_δ j t).symm)

end ComplementaryLemmas.CompositionMap
