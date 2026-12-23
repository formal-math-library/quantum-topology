/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CircleCore.Ring.OuterHorn
import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.SegalSpace
import Canon.Lemmas.HigherCat.HoPullbackFibrationFst
import Canon.Lemmas.HigherFusion.Pants.FibrantLifts

/-!
# Composition with an arrow in the component of an identity, from a fixed object

In an injectively fibrant Segal space let `w` be an arrow that a path joins to an identity. Then the
2-simplices with first vertex `o` and last edge `w` are equivalent to the arrows from `o` to the
target of `w`, through their long edges.

## Main results

* `AdditionalLemmas.CircleCore.isWeakEquivalence_longEdge`
-/

universe u

open CategoryTheory Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory
open HigherCat HomotopicalAlgebra SSet.modelCategoryQuillen
open Published3 (IsInjectivelyFibrant)

noncomputable section

namespace AdditionalLemmas.CircleCore

section Coordinates

variable {X A B : SSet.{u}} {f : X ⟶ A} {g : X ⟶ B}

/-- The objects with one coordinate at a given point map to the other coordinate by a fibration, if
both coordinates together are one. -/
theorem fibration_fst_comp [Fibration (lift f g)] (b : Δ[0] ⟶ B) :
    Fibration (pullback.fst g b ≫ f) := by
  have sq := IsPullback.of_hasPullback g b
  let z : A ⟶ Δ[0] := SSet.stdSimplex.isTerminalObj₀.from A
  have w : pullback.fst g b ≫ lift f g = (pullback.fst g b ≫ f) ≫ lift (𝟙 A) (z ≫ b) := by
    rw [comp_lift, comp_lift, Category.comp_id, sq.w, ← Category.assoc _ z]
    exact congrArg (fun t => lift _ (t ≫ b)) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  have key (s : PullbackCone (lift f g) (lift (𝟙 A) (z ≫ b))) :
      s.fst ≫ g = (s.snd ≫ z) ≫ b ∧ s.fst ≫ f = s.snd := by
    have h := s.condition
    rw [comp_lift, comp_lift, Category.comp_id] at h
    exact ⟨by simpa using congrArg (· ≫ snd A B) h, by simpa using congrArg (· ≫ fst A B) h⟩
  refine fibration_of_isPullback (sq := ⟨⟨w⟩, ⟨PullbackCone.IsLimit.mk _ (fun s =>
    sq.lift s.fst (s.snd ≫ z) (key s).1) (fun s => sq.lift_fst _ _ _) (fun s => ?_)
      fun s m hm _ => ?_⟩⟩)
  · rw [← Category.assoc, sq.lift_fst, (key s).2]
  · exact sq.hom_ext (hm.trans (sq.lift_fst _ _ _).symm)
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- Both coordinates can be fixed one after the other. -/
theorem isPullback_fst_comp {a : Δ[0] ⟶ A} {b : Δ[0] ⟶ B} {F : SSet.{u}} {k : F ⟶ X}
    {r : F ⟶ Δ[0]} (h : IsPullback k r (lift f g) (lift a b)) {k' : F ⟶ pullback g b}
    (hk : k' ≫ pullback.fst g b = k) : IsPullback k' r (pullback.fst g b ≫ f) a := by
  have sq := IsPullback.of_hasPullback g b
  have w := h.w
  rw [comp_lift, comp_lift] at w
  refine ⟨⟨?_⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => h.lift (s.fst ≫ pullback.fst g b) s.snd ?_)
    (fun s => sq.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))
      (fun s => h.lift_snd _ _ _) fun s m hm hm' =>
        h.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)⟩⟩
  · rw [← Category.assoc, hk]
    simpa using congrArg (· ≫ fst A B) w
  · rw [comp_lift, comp_lift, Category.assoc, Category.assoc, sq.w, s.condition,
      ← Category.assoc s.fst]
    exact congrArg (fun t => lift _ (t ≫ b)) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  · rw [Category.assoc, hk, h.lift_fst]
  · rw [h.lift_fst, ← hk, ← Category.assoc, hm]

end Coordinates

variable {Z : SimplicialObject SSet.{u}}

/-- The faces of an injectively fibrant simplicial space are fibrations. -/
theorem fibration_δ (hZ : IsInjectivelyFibrant Z) {n : ℕ} (i : Fin (n + 2)) : Fibration (Z.δ i) :=
  HigherFusion.Pants.fibration_of_faces hZ (Z.δ i) (ι := Unit) (fun _ => (SimplexCategory.δ i).op)
    (fun _ => 𝟙 _) (fun _ => Category.comp_id _) (fun h => by simpa using h ())
    fun {_ _ d} t t' h => congrArg (𝟙 _ ≫ Z.map ·) ((cancel_epi (SimplexCategory.δ i).op).1 h)

/-- The first vertex and the opposite face are a fibration. -/
theorem fibration_lift_vertex_δ (hZ : IsInjectivelyFibrant Z) {n : ℕ} :
    Fibration (lift (Z.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op) (Z.δ 0)) := by
  refine HigherFusion.Pants.fibration_of_faces hZ _ (ι := Bool)
    (c := fun b => Bool.rec (op ⦋0⦌) (op ⦋n⦌) b)
    (Bool.rec (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op (SimplexCategory.δ 0).op)
    (Bool.rec (fst _ _) (snd _ _)) (Bool.rec (lift_fst _ _) (lift_snd _ _))
    (fun h => CartesianMonoidalCategory.hom_ext _ _ (h false) (h true)) ?_
  rintro (_ | _) (_ | _) d t t' h
  · rw [show t = t' from Quiver.Hom.unop_inj (Subsingleton.elim _ _)]
  · exact (Fin.succ_ne_zero _ (congrArg (fun f => f.unop.toOrderHom 0) h).symm).elim
  · exact (Fin.succ_ne_zero _ (congrArg (fun f => f.unop.toOrderHom 0) h)).elim
  · rw [show t = t' from (cancel_epi (SimplexCategory.δ (0 : Fin (n + 2))).op).1 h]

/-- **Composition with an arrow in the component of an identity**, from a fixed object. -/
theorem isWeakEquivalence_longEdge (hZ : IsInjectivelyFibrant Z) (hS : IsSegalSpace Z)
    {o y : Δ[0] ⟶ Z _⦋0⦌} {w : Δ[0] ⟶ Z _⦋1⦌} (H : SSet.Homotopy w (y ≫ Z.σ 0)) {F G : SSet.{u}}
    {k : F ⟶ Z _⦋2⦌} {r : F ⟶ Δ[0]}
    (hF : IsPullback k r (lift (Z.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op) (Z.δ 0)) (lift o w))
    {l : G ⟶ Z _⦋1⦌} {t : G ⟶ Δ[0]} (hG : IsPullback l t
      (lift (Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op) (Z.δ 0)) (lift o (w ≫ Z.δ 0)))
    {ψ : F ⟶ G} (h : ψ ≫ l = k ≫ Z.δ 1) : IsWeakEquivalence ψ := by
  have := hS.1 0
  have := hS.1 1
  have := hS.1 2
  have := fibration_δ hZ (0 : Fin 2)
  have := fibration_δ hZ (0 : Fin 3)
  have := fibration_lift_vertex_δ hZ (n := 0)
  have := fibration_lift_vertex_δ hZ (n := 1)
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
  have sq := IsPullback.of_hasPullback (Z.δ (0 : Fin 2)) (Z.δ (1 : Fin 2))
  have : Fibration (pullback.snd (Z.δ (0 : Fin 2)) (Z.δ (1 : Fin 2))) := fibration_of_isPullback sq
  have : SSet.KanComplex (pullback (Z.δ (0 : Fin 2)) (Z.δ (1 : Fin 2))) :=
    isFibrant_of_fibration (pullback.snd (Z.δ (0 : Fin 2)) (Z.δ (1 : Fin 2)))
  have hS' := FurtherTheory.FusionLoops.HigherCat.IsSegalSpace.isHomotopyPullback_δ hS
  have hθ : IsWeakEquivalence (sq.lift (Z.δ (2 : Fin 3)) (Z.δ (0 : Fin 3)) hS'.1) := by
    refine (isWeakEquivalence_hoPullback_lift_of_fibration_fst sq).of_comp_right ?_
    refine Eq.mp (congrArg IsWeakEquivalence ?_) hS'.isWeakEquivalence_lift
    refine hoPullback.hom_ext ?_ ?_ ?_ <;> simp
  -- the simplices and the arrows with free first vertex
  have hF' := IsPullback.of_hasPullback (Z.δ (0 : Fin 3)) w
  have hG' := IsPullback.of_hasPullback (Z.δ (0 : Fin 2)) (w ≫ Z.δ 0)
  have e : Z.δ (1 : Fin 3) ≫ Z.δ (0 : Fin 2) = Z.δ (0 : Fin 3) ≫ Z.δ (0 : Fin 2) :=
    (Z.δ_comp_δ_self (i := 0)).symm
  let ψ' : pullback (Z.δ (0 : Fin 3)) w ⟶ pullback (Z.δ (0 : Fin 2)) (w ≫ Z.δ 0) :=
    hG'.lift (pullback.fst _ _ ≫ Z.δ 1) (pullback.snd _ _) (by
      rw [Category.assoc, e, ← Category.assoc, hF'.w, Category.assoc])
  have key : IsWeakEquivalence ψ' := isWeakEquivalence_outer (e₁ := Z.δ 1) (s := Z.σ 0)
    (s₁ := Z.σ 1) sq (sq.lift_fst _ _ _) (sq.lift_snd _ _ _) hθ e
    (Z.δ_comp_σ_of_le (i := 0) (j := 0) le_rfl) (Z.δ_comp_σ_self (i := 1))
    (Z.δ_comp_σ_succ (i := 1)) (Z.δ_comp_σ_succ (i := 0)) (Z.δ_comp_σ_self (i := 0)) H
    hF' hG' (hG'.lift_fst _ _ _) (hG'.lift_snd _ _ _)
  -- the first vertex
  have := fibration_of_isPullback hF'
  have := fibration_of_isPullback hG'
  have : SSet.KanComplex (pullback (Z.δ (0 : Fin 3)) w) := isFibrant_of_fibration (pullback.snd _ _)
  have : SSet.KanComplex (pullback (Z.δ (0 : Fin 2)) (w ≫ Z.δ 0)) :=
    isFibrant_of_fibration (pullback.snd _ _)
  have := fibration_fst_comp (f := Z.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op) (g := Z.δ 0) w
  have := fibration_fst_comp (f := Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op) (g := Z.δ 0)
    (w ≫ Z.δ 0)
  have hF₀ := isPullback_fst_comp hF (hF'.lift_fst k r (by
    simpa using congrArg (· ≫ snd (Z _⦋0⦌) (Z _⦋1⦌)) hF.w))
  have hG₀ := isPullback_fst_comp hG (hG'.lift_fst l t (by
    simpa using congrArg (· ≫ snd (Z _⦋0⦌) (Z _⦋0⦌)) hG.w))
  refine isWeakEquivalence_of_isPullback_of_isPullback key ?_ hG₀ hF₀ (hG'.hom_ext ?_
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  · rw [← Category.assoc, hG'.lift_fst, Category.assoc]
    exact congrArg _ ((Z.map_comp _ _).symm.trans (congrArg Z.map (congrArg Quiver.Hom.op
      (show SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 ≫ SimplexCategory.δ 1 = _ by decide))))
  · rw [Category.assoc, hG'.lift_fst, h, Category.assoc, hG'.lift_fst, hF'.lift_fst_assoc]

end AdditionalLemmas.CircleCore

end
