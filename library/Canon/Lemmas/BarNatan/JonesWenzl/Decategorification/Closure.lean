/-
Closing the boundary points of shifted smoothings by a pairing, as a functor to closed diagrams.
-/
import Canon.BarNatan.DottedOperation
import Canon.Lemmas.BarNatan.PlanarCrossingless
import Canon.Lemmas.BarNatan.DottedPlanarLaws

/-!
# Closing smoothings by a pairing

A smoothing `Q` with `k` boundary points, turned inside out, is an arc diagram with one hole
with `k` points and no point on the outer circle. Placing a smoothing into the hole closes it to
a collection of circles, and so the dotted cobordisms of degree `0` are carried to those between
closed collections of circles by an additive linear functor.

## Main definitions and results

* `BarNatan.Smoothing.closing`: the arc diagram, with `BarNatan.Smoothing.closing_isDrawable`.
* `BarNatan.ShiftedDotted.closeFunctor`: the functor.
-/

open CategoryTheory

namespace BarNatan

open Finset

variable {k : ℕ}

/-- The smoothing `Q` turned inside out: one hole with `k` points, joined in pairs as in `Q`,
and the loops of `Q`. -/
def Smoothing.closing (Q : Smoothing k) : ArcDiagram (Fin 1) (fun _ => k) 0 where
  pair := Sum.map id fun y => ⟨y.1, Q.pair y.2⟩
  pair_pair := by
    rintro (q | ⟨i, p⟩)
    · exact q.elim0
    · exact congrArg (fun r : Fin k => (Sum.inr ⟨i, r⟩ : ArcEnd (Fin 1) (fun _ => k) 0))
        (Q.pair_pair p)
  pair_ne := by
    rintro (q | ⟨i, p⟩) h
    · exact q.elim0
    · exact Q.pair_ne p (eq_of_heq (Sigma.mk.inj (Sum.inr_injective h)).2)
  loops := Fintype.card Q.Loop

/-- A crossingless pairing turned inside out is planar. -/
theorem Smoothing.closing_isDrawable (Q : Smoothing k) : Q.closing.IsDrawable := by
  refine ArcDiagram.isDrawable_of_forall_exists_potential fun z hz _ hin => ?_
  set f : Fin k → ℚ := fun q => (z (Sum.inr ⟨0, q⟩) : ℚ) with hf
  have hfp : ∀ q, f (Q.pair q) = -f q := by
    intro q
    have h2 : z (Sum.inr ⟨0, Q.pair q⟩) = -z (Sum.inr ⟨0, q⟩) := hz (Sum.inr ⟨0, q⟩)
    simp only [hf, h2, Int.cast_neg]
  have hsum : ∑ q, f q = 0 := by
    simp only [hf]
    exact_mod_cast hin 0
  have hco := Q.noncrossing.sum_Iic_sub_sum_Iic Q.pair_pair Q.pair_ne f hfp
  refine ⟨Sum.elim (fun q => q.elim0) fun y => f y.2 - ∑ j ∈ Iic y.2, f j, ?_, ?_⟩
  · rintro (q | ⟨i, p⟩)
    · exact q.elim0
    · show f (finRotate k (Q.pair p)) - ∑ j ∈ Iic (finRotate k (Q.pair p)), f j =
        f p - ∑ j ∈ Iic p, f j
      have h1 := sum_Iic_finRotate_symm f hsum (finRotate k (Q.pair p))
      rw [Equiv.symm_apply_apply] at h1
      linarith [hco p]
  · rintro (q | ⟨i, p⟩)
    · exact q.elim0
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      show f p = f p - ∑ j ∈ Iic p, f j - (f (Q.pair p) - ∑ j ∈ Iic (Q.pair p), f j)
      linarith [hco p, hfp p]

namespace ShiftedDotted

variable (R : Type) [CommRing R]

/-- The functor that closes a shifted smoothing by the pairing `Q`: the operation of the arc
diagram `Q.closing` with its one hole. -/
noncomputable def closeFunctor (Q : Smoothing k) : ShiftedDotted R k ⥤ ShiftedDotted R 0 :=
  Functor.pi' (fun _ : Fin 1 => 𝟭 (ShiftedDotted R k)) ⋙
    Q.closing.shiftedDotOp Q.closing_isDrawable

/-- Closing is additive. -/
instance closeFunctor_additive (Q : Smoothing k) : (closeFunctor R Q).Additive where
  map_add {X Y} f g := WideSubcategory.hom_ext _ (by
    have h := Q.closing.dotlMap_update_add R Q.closing_isDrawable
      (fun _ : Fin 1 => f.hom) 0 f.hom g.hom
    have e : ∀ x : X.obj.obj ⟶ Y.obj.obj,
        Function.update (fun _ : Fin 1 => f.hom) 0 x = fun _ => x := by
      intro x
      funext i
      obtain rfl : i = 0 := Subsingleton.elim _ _
      exact Function.update_self _ _ _
    rw [e, e, e] at h
    exact h)

/-- Closing is linear. -/
instance closeFunctor_linear (Q : Smoothing k) : (closeFunctor R Q).Linear R where
  map_smul {X Y} f a := WideSubcategory.hom_ext _ (by
    have h := Q.closing.dotlMap_update_smul R Q.closing_isDrawable
      (fun _ : Fin 1 => f.hom) 0 a f.hom
    have e : ∀ x : X.obj.obj ⟶ Y.obj.obj,
        Function.update (fun _ : Fin 1 => f.hom) 0 x = fun _ => x := by
      intro x
      funext i
      obtain rfl : i = 0 := Subsingleton.elim _ _
      exact Function.update_self _ _ _
    rw [e, e] at h
    exact h)

end ShiftedDotted

end BarNatan
