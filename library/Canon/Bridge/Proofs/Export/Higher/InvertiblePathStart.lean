import Canon.InfinityCat.FullSubcomplex
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.PathStart
import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations

/-!
# Invertible paths with a given start, inside the simplicial set of paths

In a quasicategory an invertible path given over a subobject extends once its start does.  So
pulling the full simplicial subset of invertible paths back along evaluation at the start gives a
trivial fibration.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  Opposite
open SSet.modelCategoryQuillen

universe u

namespace Export

/-- The edge of a vertex of the simplicial set of paths. -/
noncomputable def pathEdge {Y : SSet.{u}}
    (v : ((ihom (Δ[1] : SSet.{u})).obj Y) _⦋0⦌) : Y _⦋1⦌ :=
  SSet.cylinderEdge ((ihom.ev (Δ[1] : SSet.{u})).app Y) v

/-- Projecting a pullback of invertible paths along their starts is a trivial fibration. -/
theorem rlp_of_isPullback_invertiblePaths {T : SSet.{u}} [SSet.Quasicategory T]
    {P : ((ihom (Δ[1] : SSet.{u})).obj T).Subcomplex}
    (hP : ∀ (m : SimplexCategoryᵒᵖ) s, s ∈ P.obj m ↔ ∀ v : ⦋0⦌ ⟶ m.unop,
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (pathEdge
        (((ihom (Δ[1] : SSet.{u})).obj T).map v.op s))))
    {Pf U : SSet.{u}} {fst' : Pf ⟶ U} {snd' : Pf ⟶ P} {f : U ⟶ T}
    (h : IsPullback fst' snd' f
      (P.ι ≫ SSet.atTime 0 ((ihom (Δ[1] : SSet.{u})).obj T) ≫ (ihom.ev Δ[1]).app T)) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp fst' := by
  rw [SSet.rlp_monomorphisms]
  intro A B j hj
  obtain ⟨m⟩ := hj
  refine ⟨fun {a b} sq ↦ ?_⟩
  let S : (Δ[m] : SSet.{u}).Subcomplex := ∂Δ[m]
  let g : (S : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj T := a ≫ snd' ≫ P.ι
  have hg : ∀ c : (S : SSet.{u}) _⦋0⦌, SSet.IsEquivalenceEdge_o
      (SSet.Edge.mk' (pathEdge (g.app _ c))) := fun c ↦ by
    have h' := (hP (op ⦋0⦌) _).1 ((a ≫ snd').app (op ⦋0⦌) c).2 (𝟙 _)
    rw [op_id, Functor.map_id_apply] at h'
    exact h'
  obtain ⟨H, hH₀, hHS, hH⟩ := SSet.exists_cylinder_extension SSet.hasEquivalenceHornFillers S
    (b ≫ f) ((Δ[1] : SSet.{u}) ◁ g ≫ (ihom.ev Δ[1]).app T)
    (fun c ↦ by rw [SSet.cylinderEdge_whiskerLeft]; exact hg c)
    (by
      rw [← reassoc_of% sq.w, ← Category.assoc]
      have e : SSet.atTime 0 (S : SSet.{u}) ≫ (Δ[1] : SSet.{u}) ◁ g =
          g ≫ SSet.atTime 0 _ := by
        refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
        · simp
        · simp
      rw [e, h.w]
      simp [g, comp_lift_assoc])
  let l : Δ[m] ⟶ (ihom (Δ[1] : SSet.{u})).obj T := curry H
  have hl : (Δ[1] : SSet.{u}) ◁ l ≫ (ihom.ev Δ[1]).app T = H := by
    rw [← uncurry_eq, uncurry_curry]
  have hmem : ∀ k (w : (Δ[m] : SSet.{u}).obj k), l.app k w ∈ P.obj k := fun k w ↦ by
    refine (hP k _).2 fun v ↦ ?_
    rw [← NatTrans.naturality_apply l, pathEdge, ← SSet.cylinderEdge_whiskerLeft, hl]
    exact hH _
  let l' : Δ[m] ⟶ P := SSet.Subcomplex.lift l (by
    rintro k _ ⟨w, rfl⟩
    exact hmem k w)
  have hl' : l' ≫ P.ι = l := rfl
  have w : b ≫ f = l' ≫ P.ι ≫
      SSet.atTime 0 ((ihom (Δ[1] : SSet.{u})).obj T) ≫ (ihom.ev Δ[1]).app T := by
    rw [reassoc_of% hl', ← hH₀, ← hl, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;> simp
  refine ⟨⟨⟨h.lift b l' w, ?_, h.lift_fst _ _ _⟩⟩⟩
  refine h.hom_ext ?_ ?_
  · rw [Category.assoc, h.lift_fst, sq.w]
  · rw [Category.assoc, h.lift_snd, ← cancel_mono P.ι, Category.assoc, hl']
    refine uncurry_injective ?_
    rw [uncurry_natural_left, uncurry_curry, Category.assoc, uncurry_eq]
    exact hHS

end Export
