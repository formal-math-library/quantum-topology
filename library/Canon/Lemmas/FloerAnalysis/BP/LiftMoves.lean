/-
Moves of a diagram lift to its free stabilisations.
-/
import Canon.Lemmas.FloerAnalysis.BP.FreeStabilisation
import Canon.Lemmas.Manifold3.Handlebody
import Mathlib.Logic.Relation
import Canon.Lemmas.FloerAnalysis.BP.LiftMoves.Core

/-!
# Moves lift to free stabilisations

A move of a pointed diagram that respects a finite set of further points lifts to the free
stabilisations at one of these points and at its image: the disc is chosen small enough to miss
the isotopy, the pair of pants or the point of the connected sum, and the two new circles are
carried along.  Since the free stabilisation does not depend on the disc, chains of moves lift to
chains of moves between the free stabilisations in any discs.

## Main results

* `FloerAnalysis.BP.exists_stabilisationMove_of_isMove`: one move lifts to one move.
* `FloerAnalysis.BP.exists_stabilisationsJoined_of_isMove`: one move lifts.
* `FloerAnalysis.BP.exists_stabilisationsJoined_of_moves`: a chain of moves lifts.
-/

open Set Function Metric Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.BP

/-- One move between diagrams with further points. -/
abbrev MoveStep (P Q : Σ E : PointedDiagram, Set E.Surface) : Prop :=
  PointedDiagram.IsMove P.1 P.2 Q.1 Q.2

/-- The further points are finitely many, off the circles and none of them a basepoint. -/
structure IsFurtherPoints (D : PointedDiagram) (Z : Set D.Surface) : Prop where
  finite : Z.Finite
  disjoint : Disjoint Z ((⋃ i, range (D.lower i)) ∪ (⋃ j, range (D.upper j)) ∪ range D.w)

/-- The free stabilisations at `p` and at `p'`, in any free discs, are joined by moves. -/
def StabilisationsJoined (D : PointedDiagram) (Z : Set D.Surface) (p : D.Surface)
    (D' : PointedDiagram) (Z' : Set D'.Surface) (p' : D'.Surface) : Prop :=
  ∀ ⦃ψ O⦄ (h : IsFreeDisc D Z p ψ O) ⦃ψ' O'⦄ (h' : IsFreeDisc D' Z' p' ψ' O'),
    Relation.ReflTransGen MoveStep ⟨h.stabilised, newPoints ψ Z p⟩
      ⟨h'.stabilised, newPoints ψ' Z' p'⟩

variable {D D' D'' : PointedDiagram} {Z : Set D.Surface} {p : D.Surface} {Z' : Set D'.Surface}
  {p' : D'.Surface} {Z'' : Set D''.Surface} {p'' : D''.Surface}

/-- Some free stabilisation at `p'` is obtained from some free stabilisation at `p` by one move. -/
def StabilisationMove (D : PointedDiagram) (Z : Set D.Surface) (p : D.Surface)
    (D' : PointedDiagram) (Z' : Set D'.Surface) (p' : D'.Surface) : Prop :=
  ∃ ψ O ψ' O', ∃ (h : IsFreeDisc D Z p ψ O) (h' : IsFreeDisc D' Z' p' ψ' O'),
    PointedDiagram.IsMove h.stabilised (newPoints ψ Z p) h'.stabilised (newPoints ψ' Z' p')

/-- One move between the stabilisations in one pair of discs joins them in all discs. -/
theorem stabilisationsJoined_of_isMove {ψ O ψ' O'} (h : IsFreeDisc D Z p ψ O)
    (h' : IsFreeDisc D' Z' p' ψ' O')
    (hm : PointedDiagram.IsMove h.stabilised (newPoints ψ Z p) h'.stabilised
      (newPoints ψ' Z' p')) : StabilisationsJoined D Z p D' Z' p' :=
  fun _ _ g _ _ g' => (Relation.ReflTransGen.single (r := MoveStep)
      (b := ⟨h.stabilised, newPoints ψ Z p⟩) (Or.inl (g.areDiffeomorphic h))).trans
    ((Relation.ReflTransGen.single (r := MoveStep)
      (b := ⟨h'.stabilised, newPoints ψ' Z' p'⟩) hm).trans
      (.single (Or.inl (h'.areDiffeomorphic g'))))

/-- Free discs exist at each of the further points. -/
theorem IsFurtherPoints.exists_disc (hZ : IsFurtherPoints D Z) (hp : p ∈ Z) {W : Set D.Surface}
    (hW : W ∈ 𝓝 p) : ∃ ψ O, IsFreeDisc D Z p ψ O ∧ ψ '' closedBall (0 : ℂ) 2 ⊆ W :=
  IsFreeDisc.exists_within D hZ.finite
    (fun h => disjoint_left.1 hZ.disjoint hp (Or.inl h))
    (fun h => disjoint_left.1 hZ.disjoint hp (Or.inr h)) hW

/-- Being joined composes. -/
theorem StabilisationsJoined.trans (h₁ : StabilisationsJoined D Z p D' Z' p')
    (hZ' : IsFurtherPoints D' Z') (hp' : p' ∈ Z')
    (h₂ : StabilisationsJoined D' Z' p' D'' Z'' p'') : StabilisationsJoined D Z p D'' Z'' p'' := by
  intro ψ O h ψ'' O'' h''
  obtain ⟨ψ', O', h', -⟩ := hZ'.exists_disc hp' univ_mem
  exact (h₁ h h').trans (h₂ h' h'')

/-- The images of the circles of two families with the same images have the same union. -/
theorem iUnion_range_eq {S : Type*} {n m : ℕ} {γ : Fin n → Circle → S} {γ' : Fin m → Circle → S}
    (h : range (range ∘ γ) = range (range ∘ γ')) : ⋃ i, range (γ i) = ⋃ i, range (γ' i) := by
  simpa only [sUnion_range, comp_apply] using congrArg sUnion h

/-- The images of the circles of a family with one more. -/
theorem range_range_cons {S : Type*} {n : ℕ} (c : Circle → S) (γ : Fin n → Circle → S) :
    range (range ∘ (Fin.cons c γ : Fin (n + 1) → Circle → S)) =
      insert (range c) (range (range ∘ γ)) := by
  ext A
  simp [Fin.exists_fin_succ, eq_comm]

/-- A map applied to a family with one more circle. -/
theorem comp_cons {S S' : Type*} {n : ℕ} (f : S → S') (c : Circle → S) (γ : Fin n → Circle → S) :
    (fun i => f ∘ (Fin.cons c γ : Fin (n + 1) → Circle → S) i) =
      Fin.cons (f ∘ c) fun i => f ∘ γ i :=
  funext <| Fin.cases rfl fun _ => rfl

namespace IsFreeDisc

variable {ψ : ℂ → D.Surface} {O : Set ℂ}

/-- The circles and marked points of the free stabilisation are old ones or lie in the disc. -/
theorem stabilised_sets_subset (h : IsFreeDisc D Z p ψ O) :
    (⋃ i, range (h.stabilised.lower i)) ∪ (⋃ j, range (h.stabilised.upper j)) ∪
        (range h.stabilised.w ∪ newPoints ψ Z p) ⊆
      ((⋃ i, range (D.lower i)) ∪ (⋃ j, range (D.upper j)) ∪ range D.w ∪ Z) ∪
        ψ '' closedBall (0 : ℂ) 2 := by
  have hK : ∀ {c : ℂ}, ‖c‖ = 1 / 2 → range (discCircle ψ c) ⊆ ψ '' closedBall (0 : ℂ) 2 :=
    fun hc => (range_discCircle ψ _).subset.trans (image_mono (ball_half_subset hc).2.1)
  refine union_subset (union_subset (iUnion_subset ?_) (iUnion_subset ?_)) (union_subset ?_ ?_)
  · refine Fin.cases ?_ fun i => ?_
    · exact (hK (c := -(1 / 2)) (by simp)).trans subset_union_right
    · exact fun x hx => Or.inl (Or.inl (Or.inl (Or.inl (mem_iUnion.2 ⟨i, hx⟩))))
  · refine Fin.cases ?_ fun j => ?_
    · exact (hK (c := 1 / 2) (by simp)).trans subset_union_right
    · exact fun x hx => Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.2 ⟨j, hx⟩))))
  · rw [h.range_w]
    exact insert_subset (Or.inr (mem_image_of_mem ψ (mem_closedBall_self zero_le_two)))
      fun x hx => Or.inl (Or.inl (Or.inr hx))
  · rintro x ((rfl | rfl) | hx)
    · exact Or.inr (mem_image_of_mem ψ (by simp))
    · exact Or.inr (mem_image_of_mem ψ (by simp))
    · exact Or.inl (Or.inr hx.1)

/-- What misses the old marked points and the disc misses the marked points. -/
theorem disjoint_marked (h : IsFreeDisc D Z p ψ O) {T : Set D.Surface}
    (hK : Disjoint (ψ '' closedBall (0 : ℂ) 2) T) (hold : Disjoint (range D.w ∪ Z) T) :
    Disjoint (range h.stabilised.w ∪ newPoints ψ Z p) T := by
  refine Disjoint.mono_left ?_ (hold.union_left hK)
  rw [h.range_w]
  refine union_subset (insert_subset (Or.inr (mem_image_of_mem ψ
    (mem_closedBall_self zero_le_two))) fun x hx => Or.inl (Or.inl hx)) ?_
  rintro x ((rfl | rfl) | hx)
  · exact Or.inr (mem_image_of_mem ψ (by simp))
  · exact Or.inr (mem_image_of_mem ψ (by simp))
  · exact Or.inl (Or.inr hx.1)

/-- The new circles miss the marked points of the free stabilisation. -/
theorem disjoint_range_marked (h : IsFreeDisc D Z p ψ O) {c : ℂ}
    (hc : c = 1 / 2 ∨ c = -(1 / 2)) :
    Disjoint (range (discCircle ψ c)) (range h.stabilised.w ∪ newPoints ψ Z p) :=
  h.isFingerDisc.disjoint_range_marked hc

end IsFreeDisc

/-- The map `f`, an orientation-preserving embedding of `V`, carries the diagram with its further
points to the other outside the set `T`. -/
structure IsCarriedBy (D : PointedDiagram) (Z : Set D.Surface) (D' : PointedDiagram)
    (Z' : Set D'.Surface) (f : D.Surface → D'.Surface) (V : Set D.Surface)
    (T : Set D'.Surface) : Prop where
  isOpen : IsOpen V
  isClosed : IsClosed T
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f V
  injOn : InjOn f V
  det_pos : IsOrientationPreservingOn f V
  subset : (⋃ i, range (D.lower i)) ∪ (⋃ j, range (D.upper j)) ∪ range D.w ∪ Z ⊆ V
  image_w : f '' range D.w = range D'.w
  image_points : f '' Z = Z'
  curves_subset : (⋃ i, range (D'.lower i)) ∪ (⋃ j, range (D'.upper j)) ⊆
    T ∪ f '' ((⋃ i, range (D.lower i)) ∪ ⋃ j, range (D.upper j))
  disjoint : Disjoint Z' T

namespace IsCarriedBy

variable {f : D.Surface → D'.Surface} {V : Set D.Surface} {T : Set D'.Surface}

/-- The further points are carried to further points. -/
theorem isFurtherPoints (hf : IsCarriedBy D Z D' Z' f V T) (hZ : IsFurtherPoints D Z) :
    IsFurtherPoints D' Z' := by
  refine ⟨hf.image_points ▸ hZ.finite.image f, disjoint_left.2 fun x hx hx' => ?_⟩
  have hxT : x ∉ T := disjoint_left.1 hf.disjoint hx
  rw [← hf.image_points] at hx
  obtain ⟨q, hq, rfl⟩ := hx
  have key : ∀ q' ∈ (⋃ i, range (D.lower i)) ∪ (⋃ j, range (D.upper j)) ∪ range D.w,
      f q' ≠ f q := fun q' hq' he =>
    disjoint_left.1 hZ.disjoint hq
      (hf.injOn (hf.subset (Or.inl hq')) (hf.subset (Or.inr hq)) he ▸ hq')
  rcases hx' with hx' | hx'
  · rcases hf.curves_subset hx' with h | ⟨q', hq', he⟩
    · exact hxT h
    · exact key q' (Or.inl hq') he
  · rw [← hf.image_w] at hx'
    obtain ⟨q', hq', he⟩ := hx'
    exact key q' (Or.inr hq') he

/-- A small free disc at a further point is carried to one at its image. -/
theorem exists_disc (hf : IsCarriedBy D Z D' Z' f V T) (hZ : IsFurtherPoints D Z) (hp : p ∈ Z) :
    ∃ ψ O O', IsFreeDisc D Z p ψ O ∧ IsFreeDisc D' Z' (f p) (f ∘ ψ) O' ∧
      ψ '' closedBall (0 : ℂ) 2 ⊆ V ∧ Disjoint ((f ∘ ψ) '' closedBall (0 : ℂ) 2) T := by
  have hW : V ∩ f ⁻¹' Tᶜ ∈ 𝓝 p :=
    (hf.contMDiffOn.continuousOn.isOpen_inter_preimage hf.isOpen
      hf.isClosed.isOpen_compl).mem_nhds
      ⟨hf.subset (Or.inr hp), disjoint_left.1 hf.disjoint (hf.image_points ▸ mem_image_of_mem f hp)⟩
  obtain ⟨ψ, O, h, hsub⟩ := hZ.exists_disc hp hW
  have hK : ψ '' closedBall (0 : ℂ) 2 ⊆ V := fun x hx => (hsub hx).1
  have hT : Disjoint ((f ∘ ψ) '' closedBall (0 : ℂ) 2) T := by
    rw [image_comp, disjoint_left]
    rintro _ ⟨x, hx, rfl⟩
    exact (hsub hx).2
  refine ⟨ψ, O, O ∩ ψ ⁻¹' V, h, ⟨(hf.isFurtherPoints hZ).finite, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩,
    hK, hT⟩
  · exact h.isDisc.contMDiffOn.continuousOn.isOpen_inter_preimage h.isDisc.isOpen hf.isOpen
  · exact hf.contMDiffOn.comp (h.isDisc.contMDiffOn.mono inter_subset_left) fun _ hz => hz.2
  · exact fun a ha b hb he => h.isDisc.injOn ha.1 hb.1 (hf.injOn ha.2 hb.2 he)
  · exact fun z hz => det_mfderiv_comp_pos (h.isDisc.mdifferentiableAt hz.1)
      ((hf.contMDiffOn.contMDiffAt (hf.isOpen.mem_nhds hz.2)).mdifferentiableAt (n := ∞) (by simp))
      (h.isDisc.det_pos z hz.1) (hf.det_pos _ hz.2)
  · exact fun z hz => ⟨h.subset hz, hK (mem_image_of_mem ψ hz)⟩
  · simp [h.centre]
  · refine disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ hobs
    have key : ∀ q ∈ obstacles D Z p, q ∈ V → f q ≠ f (ψ z) := fun q hq hqV he =>
      h.notMem hz (hf.injOn hqV (hK (mem_image_of_mem ψ hz)) he ▸ hq)
    rcases hobs with (hobs | hobs) | hobs
    · rcases hf.curves_subset hobs with hxT | ⟨q, hq, he⟩
      · exact disjoint_left.1 hT (mem_image_of_mem _ hz) hxT
      · exact key q (Or.inl (Or.inl hq)) (hf.subset (Or.inl (Or.inl hq))) he
    · rw [← hf.image_w] at hobs
      obtain ⟨q, hq, he⟩ := hobs
      exact key q (Or.inl (Or.inr hq)) (hf.subset (Or.inl (Or.inr hq))) he
    · obtain ⟨hx, hne⟩ := hobs
      rw [← hf.image_points] at hx
      obtain ⟨q, hq, he⟩ := hx
      refine key q (Or.inr ⟨hq, fun hqp => hne ?_⟩) (hf.subset (Or.inr hq)) he
      rw [mem_singleton_iff] at hqp ⊢
      rw [← hqp]
      exact he.symm

/-- The new further points are carried to the new further points. -/
theorem image_newPoints (hf : IsCarriedBy D Z D' Z' f V T) (hp : p ∈ Z) (ψ : ℂ → D.Surface) :
    f '' newPoints ψ Z p = newPoints (f ∘ ψ) Z' (f p) := by
  have hZV : Z ⊆ V := fun x hx => hf.subset (Or.inr hx)
  rw [newPoints, newPoints, image_union, image_insert_eq, image_singleton,
    ← hf.image_points, ← image_singleton (f := f) (a := p),
    (hf.injOn.mono hZV).image_sdiff_subset (singleton_subset_iff.2 hp)]
  rfl

/-- The basepoints of the stabilisation are carried to those of the stabilisation. -/
theorem image_stabilised_w (hf : IsCarriedBy D Z D' Z' f V T) {ψ : ℂ → D.Surface} {O O' : Set ℂ}
    (h : IsFreeDisc D Z p ψ O) (h' : IsFreeDisc D' Z' (f p) (f ∘ ψ) O') :
    f '' range h.stabilised.w = range h'.stabilised.w := by
  rw [h.range_w, h'.range_w, image_insert_eq, hf.image_w]
  rfl

end IsCarriedBy

/-- The three boundary circles of the standard pair of pants lie in it. -/
theorem spheres_subset_discWithHoles {z : ℂ}
    (hz : z ∈ sphere (0 : ℂ) 3 ∪ sphere 0 (1 / 4) ∪ sphere 1 (1 / 4)) :
    z ∈ Manifold3.discWithHoles 2 := by
  have h1 := norm_sub_norm_le z 1
  have h2 := norm_sub_norm_le (1 : ℂ) z
  have h3 := norm_le_norm_add_norm_sub' z 1
  rw [norm_one] at h1 h2 h3
  rw [norm_sub_rev 1 z] at h2
  simp only [mem_union, mem_sphere_iff_norm, sub_zero] at hz
  refine ⟨by push_cast; rcases hz with (h | h) | h <;> linarith, fun k hk => ?_⟩
  interval_cases k <;> simp only [Nat.cast_zero, sub_zero, Nat.cast_one] <;>
    rcases hz with (h | h) | h <;> linarith

section Families

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S] {avoid : Set S}
  {n m : ℕ} {γ : Fin n → Circle → S} {γ' : Fin m → Circle → S}

/-- An isotopy of circles has a closed track, off which a further circle can be left at rest. -/
theorem exists_cons_of_isSmoothCircleIsotopy (h : IsSmoothCircleIsotopy avoid γ γ') :
    ∃ T : Set S, IsClosed T ∧ Disjoint T avoid ∧ (⋃ i, range (γ' i)) ⊆ T ∧
      ∀ (c : Circle → S) (avoid' : Set S), Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c →
        Disjoint (range c) T → Disjoint (range c) avoid' → Disjoint avoid' T →
        IsSmoothCircleIsotopy avoid' (Fin.cons c γ) (Fin.cons c γ') := by
  obtain ⟨F, hF, h0, h1, ht⟩ := h
  set T : Set S := ⋃ i, F i '' (Icc (0 : ℝ) 1 ×ˢ univ)
  have hin : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, (range fun u => F i (t, u)) ⊆ T := fun t hmem i x hx => by
    obtain ⟨u, rfl⟩ := hx
    exact mem_iUnion.2 ⟨i, (t, u), ⟨hmem, trivial⟩, rfl⟩
  refine ⟨T, isClosed_iUnion_of_finite fun i =>
    ((isCompact_Icc.prod isCompact_univ).image (hF i).continuous).isClosed, ?_, ?_, ?_⟩
  · refine disjoint_iUnion_left.2 fun i => disjoint_left.2 ?_
    rintro _ ⟨⟨t, u⟩, ⟨hmem, -⟩, rfl⟩ hx
    exact disjoint_left.1 ((ht t hmem).1 i).2 ⟨u, rfl⟩ hx
  · refine (iUnion_range_eq (γ' := γ') (γ := fun i u => F i (1, u)) h1).symm.subset.trans
      (iUnion_subset fun i => hin 1 (right_mem_Icc.2 zero_le_one) i)
  · intro c avoid' hc hcT hca haT
    refine ⟨Fin.cons (fun q => c q.2) F, Fin.cases (hc.contMDiff.comp contMDiff_snd) hF,
      ?_, ?_, fun t hmem => ⟨Fin.cases ⟨hc, hca⟩ fun i => ⟨((ht t hmem).1 i).1,
        (haT.mono_right (hin t hmem i)).symm⟩, ?_⟩⟩
    · rw [range_range_cons, ← h0]
      ext A
      simp [Fin.exists_fin_succ, eq_comm]
    · rw [range_range_cons, ← h1]
      ext A
      simp [Fin.exists_fin_succ, eq_comm]
    · intro i j hij
      induction i using Fin.cases with
      | zero => induction j using Fin.cases with
        | zero => exact absurd rfl hij
        | succ j => exact hcT.mono_right (hin t hmem j)
      | succ i => induction j using Fin.cases with
        | zero => exact (hcT.mono_right (hin t hmem i)).symm
        | succ j => exact (ht t hmem).2 fun e => hij (congrArg Fin.succ e)

/-- A handleslide has a closed pair of pants, off which a further circle can be left at rest. -/
theorem exists_cons_of_isSmoothHandleslide (h : IsSmoothHandleslide avoid γ γ') :
    ∃ T : Set S, IsClosed T ∧ Disjoint T avoid ∧
      (⋃ i, range (γ' i)) ⊆ T ∪ ⋃ i, range (γ i) ∧
      ∀ (c : Circle → S) (avoid' : Set S), Disjoint (range c) T → Disjoint avoid' T →
        IsSmoothHandleslide avoid' (Fin.cons c γ) (Fin.cons c γ') := by
  obtain ⟨σ, i, j, hij, hl, U, P, hU, hsub, hinj, hP, hdiff, havoid, hdis, hbd⟩ := h
  refine ⟨P '' Manifold3.discWithHoles 2,
    ((Manifold3.isCompact_discWithHoles 2).image_of_continuousOn
      (hP.continuousOn.mono hsub)).isClosed, havoid, iUnion_subset fun l => ?_,
    fun c avoid' hcT haT => ?_⟩
  · obtain ⟨l, rfl⟩ := σ.surjective l
    rcases eq_or_ne l j with rfl | hlj
    · have hmem : range (γ' (σ l)) ∈ ({range (γ i), range (γ l), range (γ' (σ l))} : Set (Set S)) :=
        Or.inr (Or.inr rfl)
      rw [← hbd] at hmem
      refine subset_union_of_subset_left ?_ _
      rcases hmem with he | he | he <;> rw [he] <;> apply image_mono <;> intro z hz
      exacts [spheres_subset_discWithHoles (Or.inl (Or.inl hz)),
        spheres_subset_discWithHoles (Or.inl (Or.inr hz)), spheres_subset_discWithHoles (Or.inr hz)]
    · exact subset_union_of_subset_right
        ((hl l hlj).subset.trans (subset_iUnion (fun i => range (γ i)) l)) _
  · let σ' : Fin (n + 1) ≃ Fin (m + 1) :=
      (finSuccEquiv n).trans (σ.optionCongr.trans (finSuccEquiv m).symm)
    have hσ : ∀ l : Fin n, σ' l.succ = (σ l).succ := fun l => by simp [σ']
    have hσ0 : σ' 0 = 0 := by simp [σ']
    refine ⟨σ', i.succ, j.succ, fun e => hij (Fin.succ_injective _ e), ?_, U, P, hU, hsub, hinj,
      hP, hdiff, haT.symm, ?_, ?_⟩
    · refine Fin.cases (fun _ => by simp [hσ0]) fun l hlj => ?_
      simpa [hσ] using hl l fun e => hlj (congrArg Fin.succ e)
    · refine Fin.cases (fun _ _ => hcT.symm) fun l hli hlj => ?_
      simpa using hdis l (fun e => hli (congrArg Fin.succ e)) fun e => hlj (congrArg Fin.succ e)
    · simpa [hσ] using hbd

end Families

/-- A diffeomorphism of diagrams lifts. -/
theorem exists_stabilisationMove_of_areDiffeomorphic (hZ : IsFurtherPoints D Z)
    (h : PointedDiagram.AreDiffeomorphic D Z D' Z') (hp : p ∈ Z) :
    IsFurtherPoints D' Z' ∧ ∃ p' ∈ Z', StabilisationMove D Z p D' Z' p' := by
  obtain ⟨e, ⟨hdet, hl, hu, hw⟩, hz⟩ := h
  have hl' : ⋃ i, range (D'.lower i) = e '' ⋃ i, range (D.lower i) := by
    rw [← iUnion_range_eq (γ := fun i => e ∘ D.lower i) hl]
    simp [image_iUnion, range_comp]
  have hu' : ⋃ i, range (D'.upper i) = e '' ⋃ i, range (D.upper i) := by
    rw [← iUnion_range_eq (γ := fun i => e ∘ D.upper i) hu]
    simp [image_iUnion, range_comp]
  have hf : IsCarriedBy D Z D' Z' e univ ∅ :=
    ⟨isOpen_univ, isClosed_empty, e.contMDiff.contMDiffOn, e.injective.injOn, hdet, subset_univ _,
      hw, hz, by rw [empty_union, hl', hu', image_union], disjoint_empty _⟩
  obtain ⟨ψ, O, O', hd, hd', -, -⟩ := hf.exists_disc hZ hp
  refine ⟨hf.isFurtherPoints hZ, e p, hz ▸ mem_image_of_mem e hp,
    ψ, O, _, O', hd, hd', Or.inl ⟨e, ⟨hdet, ?_, ?_, hf.image_stabilised_w hd hd'⟩,
      hf.image_newPoints hp ψ⟩⟩
  · show range (range ∘ fun i => e ∘ (Fin.cons _ D.lower : Fin (D.d + 1) → _) i) =
      range (range ∘ Fin.cons _ D'.lower)
    rw [comp_cons, range_range_cons, range_range_cons]
    exact congrArg (insert _) hl
  · show range (range ∘ fun i => e ∘ (Fin.cons _ D.upper : Fin (D.d + 1) → _) i) =
      range (range ∘ Fin.cons _ D'.upper)
    rw [comp_cons, range_range_cons, range_range_cons]
    exact congrArg (insert _) hu

/-- A biholomorphism is smooth over the reals. -/
theorem contMDiff_biholomorphism {S S' : Type*} [TopologicalSpace S]
    [ChartedSpace ℂ S] [TopologicalSpace S'] [ChartedSpace ℂ S']
    (e : S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S') : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e :=
  fun x => ⟨(e.contMDiff x).1, (e.contMDiff x).2.restrict_scalars ℝ⟩

/-- An isotopy lifts. -/
theorem exists_stabilisationMove_of_isIsotopic (hZ : IsFurtherPoints D Z)
    (h : PointedDiagram.IsIsotopic D Z D' Z') (hp : p ∈ Z) :
    IsFurtherPoints D' Z' ∧ ∃ p' ∈ Z', StabilisationMove D Z p D' Z' p' := by
  obtain ⟨e, hw, hz, hl, hu⟩ := h
  obtain ⟨Tl, hTl, hTla, hl', hlc⟩ := exists_cons_of_isSmoothCircleIsotopy hl
  obtain ⟨Tu, hTu, hTua, hu', huc⟩ := exists_cons_of_isSmoothCircleIsotopy hu
  have hf : IsCarriedBy D Z D' Z' e univ (Tl ∪ Tu) :=
    ⟨isOpen_univ, hTl.union hTu, (contMDiff_biholomorphism e).contMDiffOn, e.injective.injOn,
      isOrientationPreservingOn_biholomorphism e, subset_univ _, hw, hz,
      union_subset ((hl'.trans subset_union_left).trans subset_union_left)
        ((hu'.trans subset_union_right).trans subset_union_left),
      (hTla.union_left hTua).symm.mono_left subset_union_right⟩
  obtain ⟨ψ, O, O', hd, hd', -, hT⟩ := hf.exists_disc hZ hp
  have hmarked : Disjoint (range hd'.stabilised.w ∪ newPoints (e ∘ ψ) Z' (e p)) (Tl ∪ Tu) :=
    hd'.disjoint_marked hT (hTla.union_left hTua).symm
  have hsub : ∀ c : ℂ, ‖c‖ = 1 / 2 → range (discCircle (e ∘ ψ) c) ⊆
      (e ∘ ψ) '' closedBall (0 : ℂ) 2 := fun c hc =>
    (range_discCircle _ c).subset.trans (image_mono (ball_half_subset hc).2.1)
  refine ⟨hf.isFurtherPoints hZ, e p, hz ▸ mem_image_of_mem e hp,
    ψ, O, _, O', hd, hd', Or.inr (Or.inl
      ⟨e, hf.image_stabilised_w hd hd', hf.image_newPoints hp ψ, ?_, ?_⟩)⟩
  · show IsSmoothCircleIsotopy _ (fun i => e ∘ (Fin.cons _ D.lower : Fin (D.d + 1) → _) i)
      (Fin.cons _ D'.lower)
    rw [comp_cons]
    exact hlc _ _ hd'.pairData.a_isSmoothEmbedding
      ((hT.mono_left (hsub _ (by simp))).mono_right subset_union_left)
      (hd'.disjoint_range_marked (Or.inr rfl)) (hmarked.mono_right subset_union_left)
  · show IsSmoothCircleIsotopy _ (fun i => e ∘ (Fin.cons _ D.upper : Fin (D.d + 1) → _) i)
      (Fin.cons _ D'.upper)
    rw [comp_cons]
    exact huc _ _ hd'.pairData.b_isSmoothEmbedding
      ((hT.mono_left (hsub _ (by simp))).mono_right subset_union_right)
      (hd'.disjoint_range_marked (Or.inl rfl)) (hmarked.mono_right subset_union_right)

/-- A handleslide lifts. -/
theorem exists_stabilisationMove_of_isHandleslide (hZ : IsFurtherPoints D Z)
    (h : PointedDiagram.IsHandleslide D Z D' Z') (hp : p ∈ Z) :
    IsFurtherPoints D' Z' ∧ ∃ p' ∈ Z', StabilisationMove D Z p D' Z' p' := by
  obtain ⟨e, hw, hz, hcases⟩ := h
  have himg : ∀ γ : Fin D.d → Circle → D.Surface,
      ⋃ i, range (e ∘ γ i) = e '' ⋃ i, range (γ i) := fun γ => by simp [image_iUnion, range_comp]
  have main : ∀ T, IsClosed T → Disjoint T (range D'.w ∪ Z') →
      (⋃ i, range (D'.lower i)) ∪ (⋃ j, range (D'.upper j)) ⊆
        T ∪ e '' ((⋃ i, range (D.lower i)) ∪ ⋃ j, range (D.upper j)) →
      IsFurtherPoints D' Z' ∧ ∃ ψ O O', ∃ (hd : IsFreeDisc D Z p ψ O)
        (hd' : IsFreeDisc D' Z' (e p) (e ∘ ψ) O'),
        e '' range hd.stabilised.w = range hd'.stabilised.w ∧
          e '' newPoints ψ Z p = newPoints (e ∘ ψ) Z' (e p) ∧
          Disjoint (range hd'.stabilised.w ∪ newPoints (e ∘ ψ) Z' (e p)) T ∧
          ∀ c : ℂ, ‖c‖ = 1 / 2 → Disjoint (range (discCircle (e ∘ ψ) c)) T := by
    intro T hT hTa hsub
    have hf : IsCarriedBy D Z D' Z' e univ T :=
      ⟨isOpen_univ, hT, (contMDiff_biholomorphism e).contMDiffOn, e.injective.injOn,
        isOrientationPreservingOn_biholomorphism e, subset_univ _, hw, hz, hsub,
        hTa.symm.mono_left subset_union_right⟩
    obtain ⟨ψ, O, O', hd, hd', -, hK⟩ := hf.exists_disc hZ hp
    exact ⟨hf.isFurtherPoints hZ, ψ, O, O', hd, hd', hf.image_stabilised_w hd hd',
      hf.image_newPoints hp ψ, hd'.disjoint_marked hK hTa.symm, fun c hc => hK.mono_left
        ((range_discCircle _ c).subset.trans
          (image_mono (ball_half_subset hc).2.1))⟩
  rcases hcases with ⟨hsame, hslide⟩ | ⟨hsame, hslide⟩
  · obtain ⟨T, hT, hTa, hsub, hcons⟩ := exists_cons_of_isSmoothHandleslide hslide
    obtain ⟨hZ', ψ, O, O', hd, hd', hw', hz', hm, hcirc⟩ := main T hT hTa (by
      refine union_subset ?_ (hsub.trans (union_subset_union_right T ?_))
      · rw [← iUnion_range_eq (γ := fun i => e ∘ D.lower i) hsame, himg]
        exact (image_mono subset_union_left).trans subset_union_right
      · rw [himg]
        exact image_mono subset_union_right)
    refine ⟨hZ', e p, hz ▸ mem_image_of_mem e hp, ψ, O, _, O', hd, hd',
      Or.inr (Or.inr (Or.inl ⟨e, hw', hz', Or.inl ⟨?_, ?_⟩⟩))⟩
    · show range (range ∘ fun i => e ∘ (Fin.cons _ D.lower : Fin (D.d + 1) → _) i) =
        range (range ∘ Fin.cons _ D'.lower)
      rw [comp_cons, range_range_cons, range_range_cons]
      exact congrArg (insert _) hsame
    · show IsSmoothHandleslide _ (fun i => e ∘ (Fin.cons _ D.upper : Fin (D.d + 1) → _) i)
        (Fin.cons _ D'.upper)
      rw [comp_cons]
      exact hcons _ _ (hcirc _ (by simp)) hm
  · obtain ⟨T, hT, hTa, hsub, hcons⟩ := exists_cons_of_isSmoothHandleslide hslide
    obtain ⟨hZ', ψ, O, O', hd, hd', hw', hz', hm, hcirc⟩ := main T hT hTa (by
      refine union_subset (hsub.trans (union_subset_union_right T ?_)) ?_
      · rw [himg]
        exact image_mono subset_union_left
      · rw [← iUnion_range_eq (γ := fun i => e ∘ D.upper i) hsame, himg]
        exact (image_mono subset_union_right).trans subset_union_right)
    refine ⟨hZ', e p, hz ▸ mem_image_of_mem e hp, ψ, O, _, O', hd, hd',
      Or.inr (Or.inr (Or.inl ⟨e, hw', hz', Or.inr ⟨?_, ?_⟩⟩))⟩
    · show range (range ∘ fun i => e ∘ (Fin.cons _ D.upper : Fin (D.d + 1) → _) i) =
        range (range ∘ Fin.cons _ D'.upper)
      rw [comp_cons, range_range_cons, range_range_cons]
      exact congrArg (insert _) hsame
    · show IsSmoothHandleslide _ (fun i => e ∘ (Fin.cons _ D.lower : Fin (D.d + 1) → _) i)
        (Fin.cons _ D'.lower)
      rw [comp_cons]
      exact hcons _ _ (hcirc _ (by simp)) hm

/-- A stabilisation lifts, at every further point, and carries further points to further
points, also backwards. -/
theorem exists_lift_of_isStabilisation (h : PointedDiagram.IsStabilisation D Z D' Z') :
    ∃ f : D.Surface → D'.Surface, InjOn f Z ∧ f '' Z = Z' ∧
      (IsFurtherPoints D Z → IsFurtherPoints D' Z') ∧
      (IsFurtherPoints D' Z' → IsFurtherPoints D Z) ∧
      (IsFurtherPoints D Z → ∀ p ∈ Z, ∃ ψ O O', ∃ (hd : IsFreeDisc D Z p ψ O)
        (hd' : IsFreeDisc D' Z' (f p) (f ∘ ψ) O'),
        PointedDiagram.IsStabilisation hd.stabilised (newPoints ψ Z p) hd'.stabilised
          (newPoints (f ∘ ψ) Z' (f p))) := by
  obtain ⟨q, a, b, c, f, hq, hab, hsrc, htgt, hf1, hf2, hdet, hl, hu, hw, hz⟩ := h
  set T : Set D'.Surface := range (D'.lower a) ∪ range (D'.upper b)
  have hV : (⋃ i, range (D.lower i)) ∪ (⋃ j, range (D.upper j)) ∪ range D.w ∪ Z ⊆ f.source :=
    fun x hx => by
      rw [hsrc]
      exact fun hxq => hq ((mem_singleton_iff.1 hxq) ▸ hx)
  have hunion : ∀ (γ : Fin D.d → Circle → D.Surface) (γ' : Fin D'.d → Circle → D'.Surface)
      (C : Set D'.Surface), range (range ∘ γ') = insert C (range fun i => range (f ∘ γ i)) →
      ⋃ i, range (γ' i) = C ∪ f '' ⋃ i, range (γ i) := fun γ γ' C he => by
    have := congrArg sUnion he
    rw [sUnion_range, sUnion_insert, sUnion_range] at this
    simpa [image_iUnion, range_comp] using this
  have hl' := hunion D.lower D'.lower _ hl
  have hu' := hunion D.upper D'.upper _ hu
  have hmaps : MapsTo f f.source Tᶜ := fun x hx => htgt ▸ f.map_source hx
  have hcar : IsCarriedBy D Z D' Z' f f.source T :=
    ⟨f.open_source, ((isCompact_range (D'.lower_isSmoothEmbedding a).contMDiff.continuous).union
        (isCompact_range (D'.upper_isSmoothEmbedding b).contMDiff.continuous)).isClosed,
      hf1, f.injOn, hdet, hV, hw, hz, by
        rw [hl', hu', image_union]
        intro x hx
        simp only [T, mem_union] at hx ⊢
        tauto, by
        rw [← hz, disjoint_left]
        rintro _ ⟨x, hx, rfl⟩
        exact hmaps (hV (Or.inr hx))⟩
  refine ⟨f, f.injOn.mono fun x hx => hV (Or.inr hx), hz, hcar.isFurtherPoints, fun hZ' => ?_,
    fun hZ p hp => ?_⟩
  · have hinj : InjOn f Z := f.injOn.mono fun x hx => hV (Or.inr hx)
    refine ⟨(hz ▸ hZ'.finite : (f '' Z).Finite).of_finite_image hinj,
      disjoint_left.2 fun x hx hx' =>
      disjoint_left.1 hZ'.disjoint (hz ▸ mem_image_of_mem f hx) ?_⟩
    rw [hl', hu', ← hw]
    rcases hx' with (hx' | hx') | hx'
    · exact Or.inl (Or.inl (Or.inr (mem_image_of_mem f hx')))
    · exact Or.inl (Or.inr (Or.inr (mem_image_of_mem f hx')))
    · exact Or.inr (mem_image_of_mem f hx')
  · obtain ⟨ψ, O, O', hd, hd', hK, -⟩ := hcar.exists_disc hZ hp
    refine ⟨ψ, O, O', hd, hd', q, a.succ, b.succ, c, f, ?_, by simpa using hab, hsrc,
      by simpa [T] using htgt, hf1, hf2, hdet, ?_, ?_, hcar.image_stabilised_w hd hd',
      hcar.image_newPoints hp ψ⟩
    · intro hx
      rw [union_assoc] at hx
      rcases hd.stabilised_sets_subset hx with hold | hdisc
      · exact hq hold
      · have := hK hdisc
        rw [hsrc] at this
        exact this rfl
    · show range (range ∘ Fin.cons _ D'.lower) = insert _ (range (range ∘ fun i =>
        f ∘ (Fin.cons _ D.lower : Fin (D.d + 1) → _) i))
      rw [comp_cons, range_range_cons, range_range_cons, hl, insert_comm]
      rfl
    · show range (range ∘ Fin.cons _ D'.upper) = insert _ (range (range ∘ fun i =>
        f ∘ (Fin.cons _ D.upper : Fin (D.d + 1) → _) i))
      rw [comp_cons, range_range_cons, range_range_cons, hu, insert_comm]
      rfl

/-- **One move lifts to one move.**  A move keeps finiteness and position of the further points,
and some free stabilisation at each of them has a move to one at one of the new ones. -/
theorem exists_stabilisationMove_of_isMove (hZ : IsFurtherPoints D Z)
    (h : PointedDiagram.IsMove D Z D' Z') (hp : p ∈ Z) :
    IsFurtherPoints D' Z' ∧ ∃ p' ∈ Z', StabilisationMove D Z p D' Z' p' := by
  rcases h with h | h | h | h | h
  · exact exists_stabilisationMove_of_areDiffeomorphic hZ h hp
  · exact exists_stabilisationMove_of_isIsotopic hZ h hp
  · exact exists_stabilisationMove_of_isHandleslide hZ h hp
  · obtain ⟨f, -, hz, hfw, -, hdisc⟩ := exists_lift_of_isStabilisation h
    obtain ⟨ψ, O, O', hd, hd', hs⟩ := hdisc hZ p hp
    exact ⟨hfw hZ, f p, hz ▸ mem_image_of_mem f hp, ψ, O, _, O', hd, hd',
      Or.inr (Or.inr (Or.inr (Or.inl hs)))⟩
  · obtain ⟨f, -, hz, -, hbw, hdisc⟩ := exists_lift_of_isStabilisation h
    obtain ⟨p', hp', rfl⟩ : p ∈ f '' Z' := hz.symm ▸ hp
    obtain ⟨ψ, O, O', hd, hd', hs⟩ := hdisc (hbw hZ) p' hp'
    exact ⟨hbw hZ, p', hp', _, O', ψ, O, hd', hd, Or.inr (Or.inr (Or.inr (Or.inr hs)))⟩

/-- **One move lifts.**  It takes every free stabilisation at one of the further points to the
free stabilisations at one of the new ones. -/
theorem exists_stabilisationsJoined_of_isMove (hZ : IsFurtherPoints D Z)
    (h : PointedDiagram.IsMove D Z D' Z') (hp : p ∈ Z) :
    IsFurtherPoints D' Z' ∧ ∃ p' ∈ Z', StabilisationsJoined D Z p D' Z' p' := by
  obtain ⟨hZ', p', hp', ψ, O, ψ', O', hd, hd', hm⟩ := exists_stabilisationMove_of_isMove hZ h hp
  exact ⟨hZ', p', hp', stabilisationsJoined_of_isMove hd hd' hm⟩

/-- **A chain of moves lifts.** -/
theorem exists_stabilisationsJoined_of_moves (hZ : IsFurtherPoints D Z)
    (h : Relation.ReflTransGen MoveStep ⟨D, Z⟩ ⟨D', Z'⟩) (hp : p ∈ Z) :
    IsFurtherPoints D' Z' ∧ ∃ p' ∈ Z', StabilisationsJoined D Z p D' Z' p' := by
  suffices ∀ Q, Relation.ReflTransGen MoveStep ⟨D, Z⟩ Q →
      IsFurtherPoints Q.1 Q.2 ∧ ∃ p' ∈ Q.2, StabilisationsJoined D Z p Q.1 Q.2 p' from this _ h
  intro Q hQ
  induction hQ with
  | refl => exact ⟨hZ, p, hp, fun ψ O g ψ' O' g' => .single (Or.inl (g.areDiffeomorphic g'))⟩
  | tail _ hstep ih =>
    obtain ⟨hQ, q, hq, hj⟩ := ih
    obtain ⟨hR, r, hr, hj'⟩ := exists_stabilisationsJoined_of_isMove hQ hstep hq
    exact ⟨hR, r, hr, hj.trans hQ hq hj'⟩

end FloerAnalysis.BP
