import Canon.Bridge.Proofs.InfinityCat.Directions.BarTransfer
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Tensor.BarDirection
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.UnderlyingEnMonoidal

/-!
# Good relative tensor products in every dimension

On a line through one direction the tuples of edges of a multi-simplex are the edges in that
direction. So the lines of the underlying `E_n`-monoidal quasicategory of a symmetric monoidal
quasicategory are its underlying monoidal quasicategory, and this has good relative tensor
products in every dimension as soon as it has them in dimension one.

## Main results

* `Canon.SymmetricMonoidalQuasicategory.hasBarColimits_lineThrough_iff_one`
* `Canon.SymmetricMonoidalQuasicategory.hasGoodEnRelativeTensorProducts_of_one`
-/

open CategoryTheory Opposite Simplicial

universe u

namespace Canon

namespace MultiSimplex

open SegalGamma (Covers)

variable {n : ℕ}

theorem len_lineThrough (i j : Fin n) (b : MultiSimplex 1) :
    (((lineThrough i).obj b) j).len = if j = i then (b 0).len else 1 := by
  rw [lineThrough_obj]
  simp [Function.update_apply]

/-- The tuples of edges on a line are the edges in its direction. -/
def lineTuples (i : Fin n) (b : MultiSimplex 1) :
    (∀ j, Fin ((b j).len)) ≃ ∀ j, Fin (((lineThrough i).obj b) j).len where
  toFun d j := ⟨if j = i then (d 0 : ℕ) else 0, by
    rw [len_lineThrough]
    split
    · exact (d 0).2
    · exact Nat.one_pos⟩
  invFun e t := ⟨e i, (e i).2.trans_eq (((len_lineThrough i i b).trans (if_pos rfl)).trans
    (congrArg (fun x ↦ (b x).len) (Subsingleton.elim (α := Fin 1) 0 t)))⟩
  left_inv d := funext fun t ↦ by
    obtain rfl := Subsingleton.elim t 0
    exact Fin.ext (if_pos rfl)
  right_inv e := funext fun j ↦ Fin.ext <| by
    by_cases h : j = i
    · subst h; exact if_pos rfl
    · refine (if_neg h).trans (Nat.lt_one_iff.1 ?_).symm
      exact (e j).2.trans_eq ((len_lineThrough i j b).trans (if_neg h))

theorem covers_lineTuples_iff (i : Fin n) {a b : MultiSimplex 1} (θ : a ⟶ b)
    (d : ∀ j, Fin ((a j).len)) (e : ∀ j, Fin ((b j).len)) :
    (∀ j, Covers ((lineThrough i).map θ j) (lineTuples i a d j) (lineTuples i b e j)) ↔
      ∀ j, Covers (θ j) (d j) (e j) := by
  refine ⟨fun h t ↦ ?_, fun h j ↦ ?_⟩
  · obtain rfl := Subsingleton.elim t 0
    have := h i
    simp [Covers, lineTuples, lineThrough_map_apply] at this
    exact this
  · by_cases hj : j = i
    · subst hj
      simp [Covers, lineTuples, lineThrough_map_apply]
      exact h 0
    · simp [Covers, lineTuples, lineThrough_map_apply, hj]

end MultiSimplex

namespace SegalGamma

open MultiSimplex

variable {n : ℕ}

/-- Multi-simplices on a line have the smash products of their edges in its direction. -/
noncomputable def ofSimplicesLineIso (i : Fin n) :
    ofSimplices 1 ≅ (lineThrough i).op ⋙ ofSimplices n :=
  NatIso.ofComponents
    (fun b ↦
      let E := finPiFinEquiv.symm.trans ((lineTuples i b.unop).trans finPiFinEquiv)
      { hom := ⟨fun x ↦ some (E x)⟩
        inv := ⟨fun x ↦ some (E.symm x)⟩
        hom_inv_id := Hom.ext (funext fun x ↦ congrArg some (E.symm_apply_apply x))
        inv_hom_id := Hom.ext (funext fun x ↦ congrArg some (E.apply_symm_apply x)) })
    fun {b a} θ ↦ Hom.ext (funext fun x ↦ Option.ext fun z ↦ by
      obtain ⟨e, rfl⟩ := finPiFinEquiv.surjective x
      obtain ⟨d, rfl⟩ := finPiFinEquiv.surjective z
      obtain ⟨d, rfl⟩ := (lineTuples i a.unop).surjective d
      show ((ofSimplicesHom θ.unop).toFun (finPiFinEquiv e)).bind
            (fun y ↦ some (finPiFinEquiv (lineTuples i a.unop (finPiFinEquiv.symm y)))) = _ ↔
          (ofSimplicesHom ((lineThrough i).map θ.unop)).toFun (finPiFinEquiv
            (lineTuples i b.unop (finPiFinEquiv.symm (finPiFinEquiv e)))) = _
      refine Option.bind_eq_some_iff.trans (Iff.trans ?_ (ofSimplicesHom_eq_some_iff _ _ _).symm)
      simp only [Equiv.symm_apply_apply, covers_lineTuples_iff, Option.some.injEq,
        Equiv.apply_eq_iff_eq]
      refine ⟨?_, fun h ↦ ⟨finPiFinEquiv d, ?_, ?_⟩⟩
      · rintro ⟨y, hy, rfl⟩ j
        simpa using (ofSimplicesHom_eq_some_iff _ _ _).1 hy j
      · exact (ofSimplicesHom_eq_some_iff _ _ _).2 fun j ↦ by simpa using h j
      · simp)

end SegalGamma

namespace SymmetricMonoidalQuasicategory

open MultiSimplex

variable (S : SymmetricMonoidalQuasicategory.{u}) {n : ℕ}

/-- The lines of the underlying `E_n`-monoidal quasicategory are the underlying monoidal one. -/
noncomputable def underlyingEnLineIso (i : Fin n) :
    (S.underlyingEn 1).diagram ≅ (lineThrough i).op ⋙ (S.underlyingEn n).diagram :=
  Functor.isoWhiskerRight (SegalGamma.ofSimplicesLineIso i)
    (((SegalGamma.smash ⋙ S.diagram).curryObj).obj (SegalGamma.mk 1))

/-- A line of the underlying `E_n`-monoidal quasicategory has bar colimits exactly when that of
the underlying monoidal quasicategory has. -/
theorem hasBarColimits_lineThrough_iff_one (i : Fin n) :
    HasBarColimits ((lineThrough i).op ⋙ (S.underlyingEn n).diagram) ↔
      HasBarColimits ((lineThrough (0 : Fin 1)).op ⋙ (S.underlyingEn 1).diagram) := by
  have key : ∀ {n : ℕ} (i : Fin n),
      HasBarColimits ((lineThrough i).op ⋙ (S.underlyingEn n).diagram) ↔
        HasBarColimits (S.underlyingEn 1).diagram := fun i ↦
    (hasBarColimits_iff_of_isCategoricalEquivalence (fun _ ↦ S.isQuasicategory _)
      (fun _ ↦ S.isQuasicategory _) (S.underlyingEnLineIso i).hom fun k ↦
        SSet.isCategoricalEquivalence_of_rlp (MorphismProperty.of_isIso _
          ((S.underlyingEnLineIso i).hom.app k))).symm
  exact (key i).trans (key 0).symm

/-- Good relative tensor products in dimension one give them in every dimension. -/
theorem hasGoodEnRelativeTensorProducts_of_one
    (h : HasGoodEnRelativeTensorProducts (S.underlyingEn 1)) (n : ℕ) :
    HasGoodEnRelativeTensorProducts (S.underlyingEn n) :=
  fun i ↦ (S.hasBarColimits_lineThrough_iff_one i).2 (h 0)

end SymmetricMonoidalQuasicategory

end Canon
