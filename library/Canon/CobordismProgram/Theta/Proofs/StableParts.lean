import Canon.CobordismProgram.MadsenTillmann.Proofs.Parts
import Canon.CobordismProgram.Theta.Proofs.StableThom

/-!
# Stable invariance of the parts of the Thom spaces

At every shift, the loops of the part over a subset `T` of the base of the Thom spaces of the
stages and the loops of the Thom spaces of the normal planes with values over `T` have the same
colimit: the deformation of a compact family into the stage keeps the points of its values.

## Main definitions

* `CobordismProgram.Stages.IsOver T x`: the value of a point of a Thom space of planes lies over
  `T`.
* `CobordismProgram.Stages.partPlanesSeq θ j T`: the loops of the parts over `T`.
* `CobordismProgram.Stages.stagePartToPlanes θ j T`: the map from the stages.

## Main results

* `CobordismProgram.Stages.isWeakEquivalence_colimMap_stagePartToPlanes`
-/

open CategoryTheory Limits Set Topology CobordismProgram.Submanifolds
  CobordismProgram.MadsenTillmann CobordismProgram.StableGluing
open scoped unitInterval Topology.Homotopy

noncomputable section

namespace CobordismProgram.Stages

variable {d : ℕ} {X : Type} [TopologicalSpace X] {θ : C(X, TopCat.infiniteGrassmannian d)}

/-- The value of a point of a Thom space of normal planes, if there is one, lies over a subset of
the base. -/
def IsOver (T : Set X) {N : ℕ} (x : ThomPlanes (euclideanPlaneMap θ N)) : Prop :=
  ∀ a ∈ thomKey _ x, valuePoint a.1 ∈ T

/-- Suspension keeps the values over a subset. -/
theorem IsOver.thomRaise {T : Set X} {N : ℕ} {x : ThomPlanes (euclideanPlaneMap θ N)}
    (h : IsOver T x) (t : I) : IsOver T (thomRaise θ N (t, x)) := by
  induction x using Quot.ind with
  | mk z =>
    rcases z with p | u
    · intro a ha
      change thomKey _ (thomMk _ (raiseDisc θ N (t, p))) = some a at ha
      rw [thomKey_thomMk] at ha
      split_ifs at ha with hlt
      obtain rfl := Option.some.inj ha
      have hp : ‖p.1.2‖ < 1 := p.2.2.lt_of_ne fun h1 => hlt.ne <| by
        have hsq : ‖raiseVector t p.1.2‖ ^ 2 = 1 := by rw [norm_raiseVector_sq, h1]; ring
        exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 hsq
      exact h p.1 (by show thomKey _ (thomMk _ p) = some p.1; rw [thomKey_thomMk, if_pos hp])
    · intro a ha
      change thomKey _ (thomBase _) = some a at ha
      rw [thomKey_base] at ha
      cases ha

variable (θ) (T : Set X) (j : ℕ)

/-- The Thom space of normal planes of `ℝ^N`, restricted to values over a subset, as a class of
families. -/
abbrev partPlanesClass (N : ℕ) : FamilyClass (ThomPlanes (euclideanPlaneMap θ N)) :=
  (continuousClass _).sub (IsOver T)

/-- The suspension of loops with values over a subset. -/
def partPlanesStep (q : ℕ) :
    ((partPlanesClass θ T (j + q)).loops q (thomBase _)).space ⟶
      ((partPlanesClass θ T (j + (q + 1))).loops (q + 1) (thomBase _)).space :=
  FamilyClass.suspendHom (F := partPlanesClass θ T (j + q))
    (G := partPlanesClass θ T (j + q + 1)) q (fun t x ↦ thomRaise θ (j + q) (t, x))
    (fun _ hv ↦ ⟨(continuous_thomRaise θ _).comp (continuous_snd.prodMk (hv.1.comp continuous_fst)),
      fun p ↦ (hv.2 p.1).thomRaise p.2⟩)
    (thomRaise_of_end θ _ (.inl rfl)) (thomRaise_of_end θ _ (.inr rfl)) (thomRaise_base θ _)

/-- The loops of the Thom spaces of normal planes over a subset, along suspension. -/
def partPlanesSeq : ℕ ⥤ SSet.{0} :=
  Functor.ofSequence (partPlanesStep θ T j)

/-- The part of a stage over a subset in the Thom space of normal planes. -/
def stagePartThom (N : ℕ) : C(part θ T N, ThomPlanes (euclideanPlaneMap θ N)) :=
  (stageThom θ N).comp ⟨Subtype.val, continuous_subtype_val⟩

variable {T} in
/-- A point of the stage is over a subset exactly when it is in the part over it. -/
theorem isOver_stageThom {N : ℕ} (z : ThomSpace θ N) :
    IsOver T (stageThom θ N z) ↔ z ∈ part θ T N := by
  induction z using Quot.ind with
  | mk a =>
    rcases a with p | u
    · refine ⟨fun h ↦ ?_, fun h a ha ↦ ?_⟩
      · rcases p.2.2.2.lt_or_eq with hp | hp
        · exact Or.inl (h (stageNormalDisc θ N p).1
            (by show thomKey _ (thomMk _ (stageNormalDisc θ N p)) = some _
                rw [thomKey_thomMk, if_pos (show ‖(stageNormalDisc θ N p).1.2‖ < 1 from hp)]))
        · exact Or.inr hp
      · change thomKey _ (thomMk _ (stageNormalDisc θ N p)) = some a at ha
        rw [thomKey_thomMk] at ha
        split_ifs at ha with hlt
        obtain rfl := Option.some.inj ha
        exact (show p.1.1 ∈ T ∨ ‖p.1.2‖ = 1 from h).resolve_right hlt.ne
    · refine iff_of_true (fun a ha ↦ ?_) trivial
      change thomKey _ (thomBase _) = some a at ha
      rw [thomKey_base] at ha
      cases ha

variable {T} in
/-- The image of the part is the image of the stage over the subset. -/
theorem mem_range_stagePartThom {N : ℕ} {x : ThomPlanes (euclideanPlaneMap θ N)} :
    x ∈ range (stagePartThom θ T N) ↔ x ∈ range (stageThom θ N) ∧ IsOver T x := by
  refine ⟨?_, ?_⟩
  · rintro ⟨z, rfl⟩
    exact ⟨⟨z.1, rfl⟩, (isOver_stageThom θ z.1).2 z.2⟩
  · rintro ⟨⟨z, rfl⟩, h⟩
    exact ⟨⟨z, (isOver_stageThom θ z).1 h⟩, rfl⟩

/-- The loops of a stage part as loops of normal planes over the subset. -/
def stagePartLoops (q : ℕ) :
    (loopSystem (partSpectrum θ j T)).obj q ⟶ (partPlanesSeq θ T j).obj q :=
  (partPlanesClass θ T (j + q)).singularLoopsHom q (T := part θ T (j + q))
    (t₀ := ⟨ThomSpace.base θ (j + q), base_mem_part θ T _⟩) (stagePartThom θ T (j + q))
    (stageThom_base θ _)
    fun g ↦ ⟨(stagePartThom θ T (j + q)).continuous.comp g.continuous,
      fun p ↦ (isOver_stageThom θ _).2 (g p).2⟩

/-- The loops of parts commute with suspension. -/
theorem stagePartLoops_succ (q : ℕ) :
    TopCat.toSSet.map (loopStageSucc (partSpectrum θ j T) q) ≫ stagePartLoops θ T j (q + 1) =
      stagePartLoops θ T j q ≫ partPlanesStep θ T j q := by
  ext L x
  refine Subtype.ext (funext fun s ↦ funext fun y ↦ ?_)
  exact stageThom_structFun θ (j + q) _ _

/-- The map from the stages of the part to the loops of normal planes over the subset. -/
def stagePartToPlanes : loopSystem (partSpectrum θ j T) ⟶ partPlanesSeq θ T j :=
  NatTrans.ofSequence (stagePartLoops θ T j) fun q ↦
    (congrArg (· ≫ stagePartLoops θ T j (q + 1)) (Functor.ofSequence_map_homOfLE_succ _ q)).trans
      ((stagePartLoops_succ θ T j q).trans
        (congrArg (stagePartLoops θ T j q ≫ ·)
          (Functor.ofSequence_map_homOfLE_succ (partPlanesStep θ T j) q).symm))

/-- **Stable invariance of the parts**: the stages of the infinite loop space of the part over a
subset and the loops of normal planes over it have weakly equivalent colimits. -/
theorem isWeakEquivalence_colimMap_stagePartToPlanes :
    HigherCat.IsWeakEquivalence (colimMap (stagePartToPlanes θ T j)) := by
  refine Theta.isWeakEquivalence_colimMap_of_stage_deformations
    (G := fun q ↦ (partPlanesClass θ T (j + q)).loops q (thomBase _))
    (p := fun q γ ↦ ∀ y, γ y ∈ range (stagePartThom θ T (j + q)))
    (step := partPlanesStep θ T j) (stagePartToPlanes θ T j) (fun q ↦ ?_) fun n l v hb ↦ ?_
  · exact exists_iso_singularLoops (F := partPlanesClass θ T (j + q)) (q := q)
      (f := stagePartThom θ T (j + q))
      ((isClosedEmbedding_stageThom θ (j + q)).isEmbedding.comp IsEmbedding.subtypeVal)
      (stageThom_base θ _) (fun _ ↦ Iff.rfl)
      (fun g ↦ ⟨(stagePartThom θ T (j + q)).continuous.comp g.continuous,
        fun p ↦ (isOver_stageThom θ _).2 (g p).2⟩) fun _ hv ↦ hv.1
  obtain ⟨M, hnM, hM⟩ := exists_isThomSupported
    (⟨fun k : Canon.TopologicalSimplex l × (Fin n → I) ↦ v.1 k.1 k.2, v.2.1.1⟩ :
      C(_, ThomPlanes (euclideanPlaneMap θ (j + n))))
  have hm : n ≤ 2 * M := by omega
  let v' := ((partPlanesSeq θ T j).map (homOfLE hm)).app _ v
  have hsupp : ∀ s y, IsThomSupported M (v'.1 s y) := fun s ↦ forall_map_suspension
    (step := partPlanesStep θ T j) (fun q t x ↦ thomRaise θ (j + q) (t, x)) (fun _ _ _ ↦ rfl)
    (fun _ ↦ IsThomSupported M) (fun _ t _ h ↦ h.thomRaise t) hm v s fun y ↦ hM (s, y)
  obtain ⟨W, hW0, hW1, hWr, hWb, hWp⟩ := exists_thomDeformation θ (j + 2 * M) (M := M) (by omega)
    (K := Canon.TopologicalSimplex l × (Fin (2 * M) → I))
    ⟨fun k ↦ v'.1 k.1 k.2, v'.2.1.1⟩ fun k ↦ hsupp k.1 k.2
  have hWo : ∀ k t, IsOver T (W (k, t)) := fun k t a ha ↦ by
    obtain ⟨a₀, ha₀, he⟩ := hWp k t a ha
    exact he ▸ v'.2.1.2 k a₀ ha₀
  refine ⟨2 * M, hm, fun z y ↦ W ((z.1, y), z.2), ⟨⟨?_, fun z ↦ hWo _ _⟩, fun z y hy ↦ ?_⟩,
    fun s ↦ funext fun y ↦ ?_, fun s y ↦ (mem_range_stagePartThom θ).2 ⟨hW1 (s, y), hWo _ _⟩,
    fun z hz y ↦ (mem_range_stagePartThom θ).2 ⟨hWr (z.1, y) ?_ z.2, hWo _ _⟩⟩
  · exact W.continuous.comp (f := fun p : (Canon.TopologicalSimplex l × I) × (Fin (2 * M) → I) ↦
      (((p.1.1, p.2), p.1.2) : (Canon.TopologicalSimplex l × (Fin (2 * M) → I)) × I)) (by fun_prop)
  · exact hWb (z.1, y) (v'.2.2 z.1 y hy) z.2
  · exact hW0 (s, y)
  · -- on the boundary the family already lies in the stage
    exact forall_map_suspension (step := partPlanesStep θ T j)
      (fun q t x ↦ thomRaise θ (j + q) (t, x)) (fun _ _ _ ↦ rfl)
      (fun q x ↦ x ∈ range (stageThom θ (j + q))) (fun _ t _ h ↦ thomRaise_mem_range t h) hm v z.1
      (fun y' ↦ ((mem_range_stagePartThom θ).1 (hb z.1 hz y')).1) y

end CobordismProgram.Stages
