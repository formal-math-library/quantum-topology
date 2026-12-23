/-
Systems with small circles about the basepoints, and steps with one small circle added.
-/
import Canon.Lemmas.FloerAnalysis.BP.LiftMoves
import Canon.Lemmas.FloerAnalysis.INV.PieceSlides
import Canon.Lemmas.FloerAnalysis.INV.RoundCircles
import Canon.Lemmas.FloerAnalysis.MOV.Systems

/-!
# Adding small circles

A small circle about a new basepoint is added to a pointed family, and to a chain of steps of
pointed families that avoids its disc.  So a system of circles with small circles about all
basepoints but the first is a pointed family, and the discs of these circles do not matter.

## Main definitions

* `FloerAnalysis.INV.IsRounds w Γ ψ`: discs about the basepoints after the first, off `Γ`.
* `FloerAnalysis.INV.withRounds T ψ`: the circles `T` and the boundaries of the discs.

## Main results

* `FloerAnalysis.INV.isPointedFamily_insert`, `FloerAnalysis.INV.familySteps_cons`.
* `FloerAnalysis.INV.IsRounds.isPointedFamily`.
* `FloerAnalysis.INV.familySteps_withRounds`: the choice of the discs does not matter.
* `FloerAnalysis.INV.exists_isRounds`: discs off a closed set exist.
-/

open Set Function Metric Topology Relation
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.INV

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {k d : ℕ} {w : Fin k → S}
  {γ γ' : Fin d → Circle → S}

/-- Families with the same circles are one step apart. -/
theorem isFamilyStep_of_ranges (hγ : IsPointedFamily w γ)
    (hemb : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (γ' i))
    (hdis : Pairwise fun i j => Disjoint (range (γ' i)) (range (γ' j)))
    (h : range (range ∘ γ') = range (range ∘ γ)) : IsFamilyStep w γ γ' := by
  have hU : ⋃ i, range (γ' i) = ⋃ i, range (γ i) := by
    rw [← sUnion_range, ← sUnion_range]
    exact congrArg sUnion h
  refine ⟨hγ, ⟨hemb, hdis, fun m => hU ▸ hγ.notMem m, fun p hp => ?_⟩, Or.inl ?_⟩
  · rw [hU] at hp ⊢
    exact hγ.component p hp
  · exact ⟨fun i p => γ i p.2, fun i => (hγ.isSmoothEmbedding i).contMDiff.comp contMDiff_snd,
      rfl, h.symm, fun _ _ => ⟨fun i => ⟨hγ.isSmoothEmbedding i, disjoint_left.2
        fun _ hx ⟨m, hm⟩ => hγ.notMem m (hm ▸ mem_iUnion.2 ⟨i, hx⟩)⟩, hγ.disjoint⟩⟩

/-- The values of two tuples one after the other. -/
theorem range_append {α : Type*} {g m : ℕ} (f : Fin g → α) (h : Fin m → α) :
    range (Fin.append f h) = range f ∪ range h := by
  refine Subset.antisymm (range_subset_iff.2 fun i => ?_) (union_subset
    (range_subset_iff.2 fun i => ⟨_, Fin.append_left f h i⟩)
    (range_subset_iff.2 fun j => ⟨_, Fin.append_right f h j⟩))
  induction i using Fin.addCases <;> simp

omit [TopologicalSpace S] [ChartedSpace ℂ S] in
/-- The union of a system and the boundaries of discs. -/
theorem iUnion_range_append {g m : ℕ} (T : Fin g → Circle → S) (R : Fin m → Circle → S) :
    ⋃ i, range (Fin.append T R i) = (⋃ i, range (T i)) ∪ ⋃ j, range (R j) := by
  rw [← biUnion_range (f := Fin.append T R) (g := fun c : Circle → S => range c), range_append,
    biUnion_union, biUnion_range, biUnion_range]

/-- A step between pointed families can be undone. -/
theorem IsFamilyStep.symm (h : IsFamilyStep w γ γ') : IsFamilyStep w γ' γ :=
  ⟨h.2.1, h.1, h.2.2.imp MOV.isSmoothCircleIsotopy_symm MOV.isSmoothHandleslide_symm⟩

/-- A chain of steps between pointed families can be undone. -/
theorem familySteps_symm (h : ReflTransGen (IsFamilyStep w) γ γ') :
    ReflTransGen (IsFamilyStep w) γ' γ := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact (ReflTransGen.single hs.symm).trans ih

variable [T2Space S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] {ψ : ℂ → S} {O : Set ℂ} {k' d' : ℕ}
  {w' : Fin k' → S}

/-- **One circle more.**  A pointed family and the boundary of a disc off it and its basepoints
are a pointed family for the basepoints and the centre. -/
theorem isPointedFamily_insert (hγ : IsPointedFamily w γ) (hψ : BP.IsDisc ψ O)
    (hO : closedBall (0 : ℂ) 2 ⊆ O)
    (hoff : Disjoint (ψ '' closedBall (0 : ℂ) 2) ((⋃ i, range (γ i)) ∪ range w))
    (hw' : Injective w') (hrw : range w' = insert (ψ 0) (range w))
    {δ : Fin d' → Circle → S} (hemb : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (δ i))
    (hdis : Pairwise fun i j => Disjoint (range (δ i)) (range (δ j)))
    (hunion : ⋃ i, range (δ i) = (⋃ i, range (γ i)) ∪ range (BP.discCircle ψ 0)) :
    IsPointedFamily w' δ := by
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  set Γ : Set S := ⋃ i, range (γ i)
  rw [BP.range_discCircle] at hunion
  set C₁ : Set S := ψ '' sphere (0 : ℂ) 1
  have h12 : closedBall (0 : ℂ) 1 ⊆ closedBall 0 2 := closedBall_subset_closedBall one_le_two
  set D : Set S := ψ '' closedBall (0 : ℂ) 1
  set B : Set S := ψ '' ball (0 : ℂ) 1
  have hcont : ContinuousOn ψ (closedBall (0 : ℂ) 2) := hψ.contMDiffOn.continuousOn.mono hO
  have hDclosed : IsClosed D :=
    ((isCompact_closedBall 0 1).image_of_continuousOn (hcont.mono h12)).isClosed
  have hBopen : IsOpen B :=
    hψ.isOpen_image isOpen_ball ((ball_subset_closedBall.trans h12).trans hO)
  have hDB : D = B ∪ C₁ := by rw [← image_union, ball_union_sphere]
  have hBC : Disjoint B C₁ := disjoint_left.2 fun _ ⟨y, hy, hyx⟩ ⟨z, hz, hzx⟩ => by
    obtain rfl := hψ.injOn (hO (h12 (ball_subset_closedBall hy)))
      (hO (h12 (sphere_subset_closedBall hz))) (hyx.trans hzx.symm)
    exact (mem_ball.1 hy).ne (mem_sphere.1 hz)
  have hwD : ∀ m, w m ∉ D := fun m hm =>
    disjoint_left.1 hoff (image_mono h12 hm) (Or.inr ⟨m, rfl⟩)
  have h0 : ψ 0 ∈ B := mem_image_of_mem ψ (mem_ball_self one_pos)
  have hBoff : B ⊆ (Γ ∪ C₁)ᶜ := fun x hx hxu => hxu.elim
    (fun h => disjoint_left.1 hoff (image_mono (ball_subset_closedBall.trans h12) hx) (Or.inl h))
    (disjoint_left.1 hBC hx)
  have hBpre : IsPreconnected B :=
    (convex_ball (0 : ℂ) 1).isPreconnected.image _ (hcont.mono (ball_subset_closedBall.trans h12))
  -- the inner piece
  have hball : ∀ x ∈ B, connectedComponentIn (Γ ∪ C₁)ᶜ x = B := fun x hx => by
    refine Subset.antisymm ?_ (hBpre.subset_connectedComponentIn hx hBoff)
    refine isPreconnected_connectedComponentIn.subset_left_of_subset_union hBopen
      hDclosed.isOpen_compl
      (disjoint_compl_right.mono_left (image_mono ball_subset_closedBall)) (fun y hy => ?_)
      ⟨x, mem_connectedComponentIn (hBoff hx), hx⟩
    by_cases hyD : y ∈ D
    · exact Or.inl ((hDB.subset hyD).resolve_right fun h =>
        connectedComponentIn_subset _ _ hy (Or.inr h))
    · exact Or.inr hyD
  have hcases : ∀ n, w' n = ψ 0 ∨ ∃ l, w' n = w l := fun n =>
    (hrw.subset (mem_range_self n)).imp id fun ⟨l, hl⟩ => ⟨l, hl.symm⟩
  refine ⟨hemb, hdis, fun n hn => ?_, fun p hp => ?_⟩
  · rw [hunion] at hn
    rcases hcases n with h | ⟨l, h⟩ <;> rw [h] at hn
    · exact hBoff h0 hn
    · exact hn.elim (hγ.notMem l) fun h => hwD l (image_mono sphere_subset_closedBall h)
  rw [hunion] at hp ⊢
  by_cases hpB : p ∈ B
  · rw [hball p hpB]
    obtain ⟨n₀, hn₀⟩ := hrw.superset (mem_insert _ _)
    refine ⟨n₀, by simpa [hn₀] using h0, fun n hn => hw' ?_⟩
    rcases hcases n with h | ⟨l, h⟩
    · rw [h, hn₀]
    · exact absurd (image_mono ball_subset_closedBall (h ▸ hn)) (hwD l)
  have hpD : p ∉ D := fun h => (hDB.subset h).elim hpB fun h => hp (Or.inr h)
  have hpΓ : p ∉ Γ := fun h => hp (Or.inl h)
  set C : Set S := connectedComponentIn Γᶜ p
  -- the piece of `p` loses the closed disc
  have hCD : IsPreconnected (C \ D) := by
    have h2 : ψ '' ball (0 : ℂ) 2 ⊆ Γᶜ := fun x hx h =>
      disjoint_left.1 hoff (image_mono ball_subset_closedBall hx) (Or.inl h)
    have h2pre : IsPreconnected (ψ '' ball (0 : ℂ) 2) :=
      (convex_ball (0 : ℂ) 2).isPreconnected.image _ (hcont.mono ball_subset_closedBall)
    by_cases hne : (C ∩ ψ '' ball (0 : ℂ) 2).Nonempty
    · obtain ⟨x, hxC, hx2⟩ := hne
      refine hψ.isPreconnected_diff_image_closedBall zero_le_one one_lt_two
        (ball_subset_closedBall.trans hO) isPreconnected_connectedComponentIn ?_
      show _ ⊆ connectedComponentIn Γᶜ p
      rw [connectedComponentIn_eq hxC]
      exact h2pre.subset_connectedComponentIn hx2 h2
    · rw [show C \ D = C from sdiff_eq_left.2 (disjoint_left.2 fun x hx hxD => hne
        ⟨x, hx, image_mono (closedBall_subset_ball one_lt_two) hxD⟩)]
      exact isPreconnected_connectedComponentIn
  have hcomp : connectedComponentIn (Γ ∪ C₁)ᶜ p = C \ D := by
    refine Subset.antisymm (fun x hx => ⟨?_, fun hxD => ?_⟩) (hCD.subset_connectedComponentIn
      ⟨mem_connectedComponentIn hpΓ, hpD⟩ fun x hx hxu => hxu.elim
        (connectedComponentIn_subset _ _ hx.1) fun h => hx.2 (image_mono sphere_subset_closedBall h))
    · exact connectedComponentIn_mono p (compl_subset_compl.2 subset_union_left) hx
    · have hxB : x ∈ B := (hDB.subset hxD).resolve_right fun h =>
        connectedComponentIn_subset _ _ hx (Or.inr h)
      exact hpB (hball x hxB ▸ connectedComponentIn_eq hx ▸ mem_connectedComponentIn hp)
  rw [hcomp]
  obtain ⟨l₀, hl₀, huniq⟩ := hγ.component p hpΓ
  obtain ⟨n₀, hn₀⟩ := hrw.superset (mem_insert_of_mem _ (mem_range_self l₀))
  refine ⟨n₀, by simpa [hn₀] using ⟨hl₀, hwD l₀⟩, fun n hn => hw' ?_⟩
  rcases hcases n with h | ⟨l, h⟩
  · exact absurd (h ▸ image_mono ball_subset_closedBall h0) hn.2
  · replace hn : w' n ∈ C \ D := hn
    rw [h] at hn ⊢
    rw [hn₀, huniq l hn.1]

/-- The family with the new circle in front. -/
theorem isPointedFamily_cons (hγ : IsPointedFamily w γ) (hψ : BP.IsDisc ψ O)
    (hO : closedBall (0 : ℂ) 2 ⊆ O)
    (hoff : Disjoint (ψ '' closedBall (0 : ℂ) 2) ((⋃ i, range (γ i)) ∪ range w))
    (hw' : Injective w') (hrw : range w' = insert (ψ 0) (range w)) :
    IsPointedFamily w' (Fin.cons (BP.discCircle ψ 0) γ : Fin (d + 1) → Circle → S) := by
  have h12 : sphere (0 : ℂ) 1 ⊆ closedBall 0 2 :=
    sphere_subset_closedBall.trans (closedBall_subset_closedBall one_le_two)
  have key : ∀ l, Disjoint (range (BP.discCircle ψ 0)) (range (γ l)) := fun l =>
    hoff.mono ((BP.range_discCircle ψ 0).subset.trans (image_mono h12))
      ((subset_iUnion (fun l => range (γ l)) l).trans subset_union_left)
  refine isPointedFamily_insert hγ hψ hO hoff hw' hrw
    (Fin.cases (hψ.isSmoothEmbedding_discCircle (h12.trans hO)) hγ.isSmoothEmbedding) ?_
    ((BP.PairData.iUnion_range_cons _ γ).trans (union_comm _ _))
  intro i j hij
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero => exact absurd rfl hij
    | succ j => simpa using key j
  | succ i =>
    induction j using Fin.cases with
    | zero => simpa using (key i).symm
    | succ j => simpa using hγ.disjoint (fun e => hij (congrArg Fin.succ e))

/-- **Steps with one circle more.**  A chain of steps which avoids a disc leaves it free and
gives a chain of steps with its boundary added. -/
theorem familySteps_cons {A : Set S} (h : ReflTransGen (IsFamilyStepOff w A) γ γ')
    (hψ : BP.IsDisc ψ O) (hO : closedBall (0 : ℂ) 2 ⊆ O) (hA : ψ '' closedBall (0 : ℂ) 2 ⊆ A)
    (hγ : Disjoint (ψ '' closedBall (0 : ℂ) 2) ((⋃ i, range (γ i)) ∪ range w))
    (hw' : Injective w') (hrw : range w' = insert (ψ 0) (range w)) :
    ReflTransGen (IsFamilyStep w') (Fin.cons (BP.discCircle ψ 0) γ : Fin (d + 1) → Circle → S)
      (Fin.cons (BP.discCircle ψ 0) γ') ∧
      Disjoint (ψ '' closedBall (0 : ℂ) 2) ((⋃ i, range (γ' i)) ∪ range w) := by
  have hc2 : range (BP.discCircle ψ 0) ⊆ ψ '' closedBall (0 : ℂ) 2 := by
    rw [BP.range_discCircle]
    exact image_mono (sphere_subset_closedBall.trans (closedBall_subset_closedBall one_le_two))
  have hw0 : ψ 0 ∈ ψ '' closedBall (0 : ℂ) 2 :=
    mem_image_of_mem ψ (mem_closedBall_self zero_le_two)
  have havoid : range w' ⊆ range w ∪ A :=
    hrw.subset.trans (insert_subset (Or.inr (hA hw0)) subset_union_left)
  induction h with
  | refl => exact ⟨.refl, hγ⟩
  | @tail b c hb hs ih =>
    obtain ⟨hsteps, hbd⟩ := ih
    have hP := isPointedFamily_cons hs.1 hψ hO hbd hw' hrw
    rcases hs.2.2 with hi | hi
    · obtain ⟨T, -, hTa, hcT, hcons⟩ := BP.exists_cons_of_isSmoothCircleIsotopy hi
      have hdT : Disjoint (ψ '' closedBall (0 : ℂ) 2) T :=
        (hTa.mono_right subset_union_right).symm.mono_left hA
      have hcd : Disjoint (ψ '' closedBall (0 : ℂ) 2) ((⋃ i, range (c i)) ∪ range w) :=
        disjoint_union_right.2 ⟨hdT.mono_right hcT, hbd.mono_right subset_union_right⟩
      exact ⟨hsteps.tail ⟨hP, isPointedFamily_cons hs.2.1 hψ hO hcd hw' hrw,
        Or.inl (hcons _ _ (hP.isSmoothEmbedding 0) (hdT.mono_left hc2)
          (disjoint_left.2 fun x hx ⟨n, hn⟩ => hP.notMem n (mem_iUnion.2 ⟨0, hn ▸ hx⟩))
          (hTa.symm.mono_left havoid))⟩, hcd⟩
    · obtain ⟨T, -, hTa, hcT, hcons⟩ := BP.exists_cons_of_isSmoothHandleslide hi
      have hdT : Disjoint (ψ '' closedBall (0 : ℂ) 2) T :=
        (hTa.mono_right subset_union_right).symm.mono_left hA
      have hcd : Disjoint (ψ '' closedBall (0 : ℂ) 2) ((⋃ i, range (c i)) ∪ range w) :=
        disjoint_union_right.2 ⟨(disjoint_union_right.2 ⟨hdT, hbd.mono_right subset_union_left⟩)
          |>.mono_right hcT, hbd.mono_right subset_union_right⟩
      exact ⟨hsteps.tail ⟨hP, isPointedFamily_cons hs.2.1 hψ hO hcd hw' hrw,
        Or.inr (hcons _ _ (hdT.mono_left hc2) (hTa.symm.mono_left havoid))⟩, hcd⟩

variable {g m : ℕ}

/-- Discs about the basepoints after the first, disjoint and off `Γ` and the first basepoint. -/
structure IsRounds (w : Fin (m + 1) → S) (Γ : Set S) (ψ : Fin m → ℂ → S) : Prop where
  /-- The discs reach radius two. -/
  exists_isDisc : ∀ j, ∃ O, BP.IsDisc (ψ j) O ∧ closedBall (0 : ℂ) 2 ⊆ O
  /-- The centres are the basepoints. -/
  apply_zero : ∀ j, ψ j 0 = w j.succ
  /-- The discs are disjoint. -/
  disjoint : Pairwise fun i j =>
    Disjoint (ψ i '' closedBall (0 : ℂ) 2) (ψ j '' closedBall (0 : ℂ) 2)
  /-- The discs miss the set and the first basepoint. -/
  disjoint_insert : ∀ j, Disjoint (ψ j '' closedBall (0 : ℂ) 2) (insert (w 0) Γ)

/-- The circles `T` and the boundaries of the discs. -/
def withRounds (T : Fin g → Circle → S) (ψ : Fin m → ℂ → S) : Fin (g + m) → Circle → S :=
  Fin.append T fun j => BP.discCircle (ψ j) 0

variable {w : Fin (m + 1) → S} {T : Fin g → Circle → S} {ψ ψ' : Fin m → ℂ → S}

omit [TopologicalSpace S] [ChartedSpace ℂ S] [T2Space S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] in
/-- The boundary of one of the discs lies in it. -/
theorem range_discCircle_subset (j : Fin m) :
    range (BP.discCircle (ψ j) 0) ⊆ ψ j '' closedBall (0 : ℂ) 2 :=
  (BP.range_discCircle _ _).subset.trans
    (image_mono (sphere_subset_closedBall.trans (closedBall_subset_closedBall one_le_two)))

/-- The circles of a system and small circles are embedded and disjoint. -/
theorem IsRounds.circles (h : IsRounds w (⋃ i, range (T i)) ψ) (hT : MOV.IsSystem (range w) T) :
    (∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (withRounds T ψ i)) ∧
      Pairwise fun i j => Disjoint (range (withRounds T ψ i)) (range (withRounds T ψ j)) := by
  have key : ∀ i j, Disjoint (range (T i)) (range (BP.discCircle (ψ j) 0)) := fun i j =>
    ((h.disjoint_insert j).mono (range_discCircle_subset j)
      ((subset_iUnion (fun i => range (T i)) i).trans (subset_insert _ _))).symm
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · induction i using Fin.addCases with
    | left i => simpa [withRounds] using hT.isSmoothEmbedding i
    | right j =>
      obtain ⟨O, hψ, hO⟩ := h.exists_isDisc j
      simpa [withRounds] using hψ.isSmoothEmbedding_discCircle
        ((sphere_subset_closedBall.trans (closedBall_subset_closedBall one_le_two)).trans hO)
  induction i using Fin.addCases with
  | left i =>
    induction j using Fin.addCases with
    | left j => simpa [withRounds] using hT.disjoint (fun e => hij (congrArg (Fin.castAdd m) e))
    | right j => simpa [withRounds] using key i j
  | right i =>
    induction j using Fin.addCases with
    | left j => simpa [withRounds] using (key j i).symm
    | right j =>
      simpa [withRounds] using (h.disjoint fun e => hij (congrArg (Fin.natAdd g) e)).mono
        (range_discCircle_subset i) (range_discCircle_subset j)

omit [T2Space S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] in
/-- The discs about all basepoints but the last. -/
theorem IsRounds.castSucc {w : Fin (m + 2) → S} {Γ : Set S} {ψ : Fin (m + 1) → ℂ → S}
    (h : IsRounds w Γ ψ) :
    IsRounds (fun i : Fin (m + 1) => w i.castSucc) Γ fun j : Fin m => ψ j.castSucc :=
  ⟨fun j => h.exists_isDisc _, fun j => (h.apply_zero _).trans (by rw [Fin.succ_castSucc]),
    h.disjoint.comp_of_injective (Fin.castSucc_injective _), fun j => by
      simpa using h.disjoint_insert j.castSucc⟩

omit [T2Space S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] in
/-- Rounds off a set are off its subsets. -/
theorem IsRounds.mono {Γ Γ' : Set S} (h : IsRounds w Γ ψ) (hΓ : Γ' ⊆ Γ) : IsRounds w Γ' ψ :=
  ⟨h.exists_isDisc, h.apply_zero, h.disjoint,
    fun j => (h.disjoint_insert j).mono_right (insert_subset_insert hΓ)⟩

omit [T2Space S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] in
/-- One disc more, about the last basepoint. -/
theorem IsRounds.snoc {w : Fin (m + 2) → S} {Γ : Set S}
    (h : IsRounds (fun i : Fin (m + 1) => w i.castSucc) Γ ψ) {χ : ℂ → S} {O : Set ℂ}
    (hχ : BP.IsDisc χ O) (hO : closedBall (0 : ℂ) 2 ⊆ O) (h0 : χ 0 = w (Fin.last (m + 1)))
    (hoff : Disjoint (χ '' closedBall (0 : ℂ) 2)
      (insert (w 0) Γ ∪ ⋃ j, ψ j '' closedBall (0 : ℂ) 2)) :
    IsRounds w Γ (Fin.snoc ψ χ : Fin (m + 1) → ℂ → S) := by
  refine ⟨fun j => ?_, fun j => ?_, fun i j hij => ?_, fun j => ?_⟩
  · induction j using Fin.lastCases with
    | last => exact ⟨O, by simpa using hχ, hO⟩
    | cast j => simpa using h.exists_isDisc j
  · induction j using Fin.lastCases with
    | last => simpa using h0
    | cast j => rw [Fin.snoc_castSucc, h.apply_zero, Fin.succ_castSucc]
  · have key : ∀ l, Disjoint (χ '' closedBall (0 : ℂ) 2) (ψ l '' closedBall (0 : ℂ) 2) := fun l =>
      hoff.mono_right ((subset_iUnion (fun j => ψ j '' closedBall (0 : ℂ) 2) l).trans
        subset_union_right)
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => exact absurd rfl hij
      | cast j => simpa using key j
    | cast i =>
      induction j using Fin.lastCases with
      | last => simpa using (key i).symm
      | cast j => simpa using h.disjoint (fun e => hij (congrArg Fin.castSucc e))
  · induction j using Fin.lastCases with
    | last => simpa using hoff.mono_right (subset_union_left (s := insert (w 0) Γ))
    | cast j => simpa using h.disjoint_insert j

omit [T2Space S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] in
/-- The last disc misses the circles and the other basepoints. -/
theorem IsRounds.disjoint_last {w : Fin (m + 2) → S} {ψ : Fin (m + 1) → ℂ → S}
    (h : IsRounds w (⋃ i, range (T i)) ψ) :
    Disjoint (ψ (Fin.last m) '' closedBall (0 : ℂ) 2)
      ((⋃ i, range (withRounds T (fun j : Fin m => ψ j.castSucc) i)) ∪
        range fun i : Fin (m + 1) => w i.castSucc) := by
  have hj : ∀ j : Fin m, Disjoint (ψ (Fin.last m) '' closedBall (0 : ℂ) 2)
      (ψ j.castSucc '' closedBall (0 : ℂ) 2) := fun j =>
    h.disjoint (Fin.castSucc_lt_last j).ne'
  rw [withRounds, iUnion_range_append]
  refine disjoint_union_right.2 ⟨disjoint_union_right.2 ⟨(h.disjoint_insert _).mono_right
    (subset_insert _ _), disjoint_iUnion_right.2 fun j =>
      (hj j).mono_right (range_discCircle_subset (ψ := fun j : Fin m => ψ j.castSucc) j)⟩, ?_⟩
  refine disjoint_left.2 fun x hx ⟨i, hi⟩ => ?_
  induction i using Fin.cases with
  | zero => exact disjoint_left.1 (h.disjoint_insert _) hx (Or.inl hi.symm)
  | succ j =>
    refine disjoint_left.1 (hj j) hx ⟨0, mem_closedBall_self zero_le_two, ?_⟩
    rw [h.apply_zero, ← hi, Fin.succ_castSucc]

/-- **A system and small circles about all basepoints but the first are a pointed family.** -/
theorem IsRounds.isPointedFamily (h : IsRounds w (⋃ i, range (T i)) ψ) (hw : Injective w)
    (hT : MOV.IsSystem (range w) T) : IsPointedFamily w (withRounds T ψ) := by
  induction m with
  | zero =>
    have hU : ⋃ i, range (withRounds T ψ i) = ⋃ i, range (T i) := by
      rw [withRounds, iUnion_range_append]
      simp
    have h0 : w 0 ∈ (⋃ i, range (T i))ᶜ := fun h0 =>
      let ⟨i, hi⟩ := mem_iUnion.1 h0
      disjoint_left.1 (hT.disjoint_avoid i) hi (mem_range_self _)
    refine ⟨(h.circles hT).1, (h.circles hT).2, fun n hn => ?_, fun p hp => ?_⟩
    · rw [hU, show n = 0 from Fin.fin_one_eq_zero n] at hn
      exact h0 hn
    · rw [hU] at hp ⊢
      exact ⟨0, hT.isPreconnected_compl.subset_connectedComponentIn hp Subset.rfl h0,
        fun n _ => Fin.fin_one_eq_zero n⟩
  | succ m ih =>
    obtain ⟨O, hψ, hO⟩ := h.exists_isDisc (Fin.last m)
    refine isPointedFamily_insert (w := fun i : Fin (m + 1) => w i.castSucc)
      (ih h.castSucc (hw.comp (Fin.castSucc_injective _))
        ⟨hT.isSmoothEmbedding, hT.disjoint, fun i => (hT.disjoint_avoid i).mono_right
          (range_comp_subset_range _ _), hT.isPreconnected_compl⟩)
      hψ hO h.disjoint_last hw ?_ (h.circles hT).1 (h.circles hT).2 ?_
    · ext x
      simp [h.apply_zero, Fin.exists_fin_succ', eq_comm, or_comm]
    · simp only [withRounds, iUnion_range_append]
      ext x
      simp [Fin.exists_fin_succ', or_assoc]

/-- **The choice of the discs does not matter**: small circles about the same points are joined
by isotopies off the basepoints. -/
theorem familySteps_withRounds [IsManifold 𝓘(ℂ) ω S] (hw : Injective w)
    (hT : MOV.IsSystem (range w) T) (h : IsRounds w (⋃ i, range (T i)) ψ)
    (h' : IsRounds w (⋃ i, range (T i)) ψ') :
    ReflTransGen (IsFamilyStep w) (withRounds T ψ) (withRounds T ψ') := by
  -- discs inside both families of discs
  have hex : ∀ j, ∃ χ O, BP.IsDisc χ O ∧ closedBall (0 : ℂ) 2 ⊆ O ∧ χ 0 = w j.succ ∧
      χ '' closedBall (0 : ℂ) 2 ⊆ ψ j '' closedBall (0 : ℂ) 2 ∩ ψ' j '' closedBall (0 : ℂ) 2 := by
    intro j
    have hnhds : ∀ {φ : Fin m → ℂ → S}, IsRounds w (⋃ i, range (T i)) φ →
        φ j '' closedBall (0 : ℂ) 2 ∈ 𝓝 (w j.succ) := fun {φ} hφ => by
      obtain ⟨O, hd, hO⟩ := hφ.exists_isDisc j
      exact Filter.mem_of_superset
        ((hd.isOpen_image isOpen_ball (ball_subset_closedBall.trans hO)).mem_nhds
          ⟨0, mem_ball_self two_pos, hφ.apply_zero j⟩) (image_mono ball_subset_closedBall)
    exact BP.exists_disc_within _ (Filter.inter_mem (hnhds h) (hnhds h'))
  choose χ Oχ hχ hOχ hχ0 hχsub using hex
  have hr : IsRounds w (⋃ i, range (T i)) χ :=
    ⟨fun j => ⟨Oχ j, hχ j, hOχ j⟩, hχ0, fun i j hij => (h.disjoint hij).mono
      ((hχsub i).trans inter_subset_left) ((hχsub j).trans inter_subset_left),
      fun j => (h.disjoint_insert j).mono_left ((hχsub j).trans inter_subset_left)⟩
  have key : ∀ {φ : Fin m → ℂ → S}, IsRounds w (⋃ i, range (T i)) φ →
      (∀ j, χ j '' closedBall (0 : ℂ) 2 ⊆ φ j '' closedBall (0 : ℂ) 2) →
      IsSmoothCircleIsotopy (range w) (withRounds T χ) (withRounds T φ) := fun {φ} hφ hsub => by
    refine IsCircleMove.glue (V := Fin.append (fun i => range (T i))
      fun j => φ j '' closedBall (0 : ℂ) 2 \ {φ j 0}) (fun l => ?_) (fun l l' hll => ?_) fun l => ?_
    · induction l using Fin.addCases with
      | left i => simpa [withRounds] using isCircleMove_refl (hT.isSmoothEmbedding i) Subset.rfl
      | right j =>
        obtain ⟨O, hd, hO⟩ := hφ.exists_isDisc j
        simpa [withRounds] using isCircleMove_discs hd hO (hχ j) (hOχ j)
          ((hφ.apply_zero j).trans (hχ0 j).symm) Subset.rfl (hsub j) (c := 0) (by simp)
    · have key : ∀ i j, Disjoint (range (T i)) (φ j '' closedBall (0 : ℂ) 2 \ {φ j 0}) :=
        fun i j => ((hφ.disjoint_insert j).mono sdiff_subset
          ((subset_iUnion (fun i => range (T i)) i).trans (subset_insert _ _))).symm
      induction l using Fin.addCases with
      | left i =>
        induction l' using Fin.addCases with
        | left j => simpa using hT.disjoint (fun e => hll (congrArg (Fin.castAdd m) e))
        | right j => simpa using key i j
      | right i =>
        induction l' using Fin.addCases with
        | left j => simpa using (key j i).symm
        | right j =>
          simpa using (hφ.disjoint fun e => hll (congrArg (Fin.natAdd g) e)).mono
            sdiff_subset sdiff_subset
    · induction l using Fin.addCases with
      | left i => simpa using hT.disjoint_avoid i
      | right j =>
        simp only [Fin.append_right]
        refine disjoint_left.2 fun x hx ⟨n, hn⟩ => ?_
        induction n using Fin.cases with
        | zero => exact disjoint_left.1 (hφ.disjoint_insert j) hx.1 (Or.inl hn.symm)
        | succ i =>
          by_cases hij : i = j
          · exact hx.2 (by rw [mem_singleton_iff, hφ.apply_zero, ← hn, hij])
          · exact disjoint_left.1 (hφ.disjoint hij) ⟨0, mem_closedBall_self zero_le_two,
              (hφ.apply_zero i).trans hn⟩ hx.1
  have hp := hr.isPointedFamily hw hT
  exact (ReflTransGen.single ⟨h.isPointedFamily hw hT, hp, Or.inl (MOV.isSmoothCircleIsotopy_symm
    (key h fun j => (hχsub j).trans inter_subset_left))⟩).trans
      (.single ⟨hp, h'.isPointedFamily hw hT, Or.inl (key h' fun j =>
        (hχsub j).trans inter_subset_right)⟩)

omit [T2Space S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] in
/-- An isotopy of the system off the basepoints and the discs moves the family with the rounds. -/
theorem isSmoothCircleIsotopy_withRounds {T' : Fin g → Circle → S}
    (hi : IsSmoothCircleIsotopy (range w ∪ ⋃ j, ψ j '' closedBall (0 : ℂ) 2) T T')
    (h : IsRounds w (⋃ i, range (T i)) ψ) (hp : IsPointedFamily w (withRounds T ψ)) :
    IsSmoothCircleIsotopy (range w) (withRounds T ψ) (withRounds T' ψ) := by
  obtain ⟨F, hF, h0, h1, ht⟩ := hi
  have hr : ∀ (s : ℝ) (T₁ : Fin g → Circle → S),
      (range fun i => range fun u => F i (s, u)) = range (range ∘ T₁) →
      (range fun i => range fun u => Fin.append F (fun j (q : ℝ × Circle) =>
        BP.discCircle (ψ j) 0 q.2) i (s, u)) = range (range ∘ withRounds T₁ ψ) := fun s T₁ hs => by
    refine Eq.trans (b := range (Fin.append (fun i => range fun u => F i (s, u))
      fun j => range (BP.discCircle (ψ j) 0))) (congrArg range (funext fun i => ?_)) ?_
    · induction i using Fin.addCases <;> simp
    · rw [range_append, hs, ← range_append]
      exact congrArg range (funext fun i => by induction i using Fin.addCases <;> simp [withRounds])
  refine ⟨Fin.append F fun j q => BP.discCircle (ψ j) 0 q.2, fun i => ?_, hr 0 T h0, hr 1 T' h1,
    fun t hm => ⟨fun i => ?_, fun i j hij => ?_⟩⟩
  · induction i using Fin.addCases with
    | left i => simpa using hF i
    | right j =>
      simpa [withRounds, comp_def] using (hp.isSmoothEmbedding (Fin.natAdd g j)).contMDiff.comp
        (contMDiff_snd (I := 𝓘(ℝ, ℝ)) (J := 𝓡 1) (n := ∞))
  · induction i using Fin.addCases with
    | left i => simpa using ⟨((ht t hm).1 i).1, ((ht t hm).1 i).2.mono_right subset_union_left⟩
    | right j =>
      refine ⟨by simpa [withRounds] using hp.isSmoothEmbedding (Fin.natAdd g j),
        disjoint_left.2 fun x hx ⟨n, hn⟩ => hp.notMem n ?_⟩
      simp only [Fin.append_right] at hx
      exact mem_iUnion.2 ⟨Fin.natAdd g j, by simpa [withRounds, hn] using hx⟩
  · have key : ∀ i j, Disjoint (range fun u => F i (t, u)) (range (BP.discCircle (ψ j) 0)) :=
      fun i j => ((ht t hm).1 i).2.mono_right
        (((range_discCircle_subset j).trans
          (subset_iUnion (fun j => ψ j '' closedBall (0 : ℂ) 2) j)).trans subset_union_right)
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j => simpa using (ht t hm).2 (fun e => hij (congrArg (Fin.castAdd m) e))
      | right j => simpa using key i j
    | right i =>
      induction j using Fin.addCases with
      | left j => simpa using (key j i).symm
      | right j =>
        simpa using (h.disjoint fun e => hij (congrArg (Fin.natAdd g) e)).mono
          (range_discCircle_subset i) (range_discCircle_subset j)

/-- **Discs exist** about the basepoints after the first, off a closed set free of these. -/
theorem exists_isRounds [IsManifold 𝓘(ℂ) ω S] (hw : Injective w) {Γ : Set S} (hΓ : IsClosed Γ)
    (hwΓ : ∀ j : Fin m, w j.succ ∉ Γ) : ∃ ψ, IsRounds w Γ ψ := by
  obtain ⟨U, hU, hUd⟩ := (finite_range w).t2_separation
  have hW : ∀ j : Fin m, U (w j.succ) ∩ (insert (w 0) Γ)ᶜ ∈ 𝓝 (w j.succ) := fun j =>
    Filter.inter_mem ((hU _).2.mem_nhds (hU _).1) ((isClosed_singleton.union hΓ : IsClosed (insert (w 0) Γ)).isOpen_compl.mem_nhds fun h =>
      h.elim (fun h => Fin.succ_ne_zero j (hw h)) (hwΓ j))
  choose ψ O hψ hO hψ0 hψW using fun j => BP.exists_disc_within _ (hW j)
  exact ⟨ψ, fun j => ⟨O j, hψ j, hO j⟩, hψ0, fun i j hij => (hUd (mem_range_self _)
    (mem_range_self _) (hw.ne fun e => hij (Fin.succ_injective _ e))).mono
      ((hψW i).trans inter_subset_left) ((hψW j).trans inter_subset_left),
    fun j => disjoint_compl_left.mono_left ((hψW j).trans inter_subset_right)⟩

end FloerAnalysis.INV

end
