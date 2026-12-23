/-
Fillings of diffeomorphic manifolds up to a group of classes.
-/
import Canon.Lemmas.BordismPresentation.Signature.FourBound.IsoAlgebra
import Canon.Lemmas.BordismPresentation.Signature.FourBound.Tripod

/-!
# Fillings up to a group of classes

A filling of `Y` and one of `Y'` are near modulo a group of classes when, after some orientation
preserving diffeomorphism of `Y` onto `Y'`, their difference lies in the group.  This is an
equivalence relation, unchanged by isomorphisms.  How far the difference depends on the
diffeomorphism is measured by one filling of `Y` alone.

## Main results

* `BordismPresentation.Signature.Filling.IsNear`, with `refl`, `symm`, `trans`.
* `BordismPresentation.Signature.Filling.delta_map_self_eq`: the difference of a filling and
  itself renamed is the same for every filling.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace BordismPresentation.Signature.Filling

open BordismB

variable {Y Y' Y'' : ClosedOrientedManifold 3} {S : AddSubgroup (BordismGroup 4)}

/-- After some renaming of the end of `A`, the difference of `A` and `B` lies in `S`. -/
def IsNear [Nonempty Y'.carrier] (S : AddSubgroup (BordismGroup 4)) (A : Filling Y)
    (B : Filling Y') : Prop :=
  ∃ (f : Y.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Y'.carrier)
    (hf : Y.orientation.Preserves Y'.orientation f), (A.map f hf).delta B ∈ S

variable [Nonempty Y.carrier]

/-- Fillings of one manifold whose difference lies in `S` are near. -/
theorem IsNear.of_delta_mem {A B : Filling Y} (h : A.delta B ∈ S) : IsNear S A B :=
  ⟨Diffeomorph.refl (𝓡 3) Y.carrier ∞, Manifold.Orientation.Preserves.id _,
    by rwa [delta_congr_left (mapReflIso A) B]⟩

/-- Isomorphic fillings are near. -/
theorem IsNear.of_iso (S : AddSubgroup (BordismGroup 4)) {A B : Filling Y} (F : Iso A B) :
    IsNear S A B :=
  .of_delta_mem (by rw [delta_congr_left F B, delta_self]; exact S.zero_mem)

variable [Nonempty Y'.carrier]

omit [Nonempty Y.carrier] in
/-- Renaming the end gives a near filling. -/
theorem IsNear.of_map (S : AddSubgroup (BordismGroup 4)) (A : Filling Y)
    (e : Y.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Y'.carrier)
    (he : Y.orientation.Preserves Y'.orientation e) : IsNear S A (A.map e he) :=
  ⟨e, he, by rw [delta_self]; exact S.zero_mem⟩

/-- Nearness is symmetric. -/
theorem IsNear.symm {A : Filling Y} {B : Filling Y'} (h : IsNear S A B) : IsNear S B A := by
  obtain ⟨f, hf, h⟩ := h
  refine ⟨f.symm, hf.diffeomorph_symm, ?_⟩
  have e := delta_map (A.map f hf) B f.symm hf.diffeomorph_symm
  have F : Iso ((A.map f hf).map f.symm hf.diffeomorph_symm) A :=
    ((mapMapIso A f hf f.symm hf.diffeomorph_symm).trans (mapCongrIso A
      (f := Diffeomorph.refl (𝓡 3) Y.carrier ∞) _ (Manifold.Orientation.Preserves.id _)
      fun y => f.symm_apply_apply y)).trans (mapReflIso A)
  rw [delta_congr_left F] at e
  rw [delta_symm, e]
  exact S.neg_mem h

omit [Nonempty Y.carrier] in
/-- Nearness is transitive. -/
theorem IsNear.trans [Nonempty Y''.carrier] {A : Filling Y} {B : Filling Y'} {C : Filling Y''}
    (h₁ : IsNear S A B) (h₂ : IsNear S B C) : IsNear S A C := by
  obtain ⟨f, hf, h₁⟩ := h₁
  obtain ⟨g, hg, h₂⟩ := h₂
  refine ⟨f.trans g, hf.diffeomorph_trans hg, ?_⟩
  rw [← delta_congr_left (mapMapIso A f hf g hg) C, ← delta_add _ (B.map g hg) C,
    delta_map (A.map f hf) B g hg]
  exact S.add_mem h₁ h₂

/-- **The difference of a filling and itself renamed does not depend on the filling.** -/
theorem delta_map_self_eq (A B : Filling Y) (φ : Y.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Y.carrier)
    (hφ : Y.orientation.Preserves Y.orientation φ) :
    (A.map φ hφ).delta A = (B.map φ hφ).delta B := by
  rw [← delta_add (A.map φ hφ) (B.map φ hφ) A, ← delta_add (B.map φ hφ) B A, delta_map A B φ hφ,
    delta_symm A B]
  abel

omit [Nonempty Y.carrier] in
/-- Near fillings have their difference in `S` after any renaming, once one filling's differences
with its own renamings lie in `S`. -/
theorem IsNear.delta_map_mem {A : Filling Y} {B : Filling Y'} (C : Filling Y')
    (hC : ∀ φ hφ, (C.map φ hφ).delta C ∈ S) (h : IsNear S A B)
    (e : Y.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Y'.carrier)
    (he : Y.orientation.Preserves Y'.orientation e) : (A.map e he).delta B ∈ S := by
  obtain ⟨f, hf, h⟩ := h
  rw [← delta_add _ (A.map f hf) B]
  refine S.add_mem ?_ h
  have F : Iso ((A.map f hf).map (f.symm.trans e) (hf.diffeomorph_symm.diffeomorph_trans he))
      (A.map e he) :=
    (mapMapIso A f hf _ _).trans (mapCongrIso A _ he fun y =>
      congrArg e (f.symm_apply_apply y))
  rw [← delta_congr_left F, delta_map_self_eq _ C]
  exact hC _ _

end BordismPresentation.Signature.Filling

end
