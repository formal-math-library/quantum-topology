import Canon.Algebra.CircuitAlgebra.DirectedLaws.Cycles

namespace DirectedCircuitAlgebra.WiringDiagram

/-- The arcs of the inner diagrams of a composite as one bijection, as in `glue`: from the
outgoing points of their inputs and the incoming points of the outer diagram's inputs, to the
incoming points of their inputs and the outgoing points of the outer diagram's inputs. -/
def innerArcs {ι : Type} {ins : ι → ℕ × ℕ} {κ : ι → Type} [∀ j, Fintype (κ j)]
    {ins' : ∀ j, κ j → ℕ × ℕ} (Ds : ∀ j, WiringDiagram (ins' j) (ins j)) :
    (Σ p : Σ j, κ j, Fin (ins' p.1 p.2).2) ⊕ (Σ j, Fin (ins j).1) ≃
      (Σ p : Σ j, κ j, Fin (ins' p.1 p.2).1) ⊕ (Σ j, Fin (ins j).2) :=
  (Equiv.sumComm _ _).trans <|
    ((Equiv.refl _).sumCongr (Equiv.sigmaAssoc fun j k => Fin (ins' j k).2)).trans <|
    (Equiv.sigmaSumDistrib (fun j => Fin (ins j).1) fun j => Σ k, Fin (ins' j k).2).symm.trans <|
    (Equiv.sigmaCongrRight fun j => (Ds j).arc).trans <|
    (Equiv.sigmaSumDistrib (fun j => Fin (ins j).2) fun j => Σ k, Fin (ins' j k).1).trans <|
    ((Equiv.refl _).sumCongr (Equiv.sigmaAssoc fun j k => Fin (ins' j k).1).symm).trans
    (Equiv.sumComm _ _)

/-- A gluing of the first stage, read as one gluing through both sets of glued points. -/
def unstage {T U G₁ G₂ : Type} (S : (T ⊕ G₂) ⊕ G₁ ≃ (U ⊕ G₂) ⊕ G₁) :
    T ⊕ (G₁ ⊕ G₂) ≃ U ⊕ (G₁ ⊕ G₂) :=
  (stageEquiv T G₁ G₂).symm.trans (S.trans (stageEquiv U G₁ G₂))

/-- The first stage of a gluing read back from a first stage is that first stage. -/
theorem stage_unstage {T U G₁ G₂ : Type} (S : (T ⊕ G₂) ⊕ G₁ ≃ (U ⊕ G₂) ⊕ G₁) :
    (stageEquiv T G₁ G₂).trans ((unstage S).trans (stageEquiv U G₁ G₂).symm) = S :=
  Equiv.ext fun x => by simp [unstage]

/-- Walking through a gluing read back from a first stage is walking its two stages. -/
theorem walkEquiv_unstage (hS : StagedWalk) {T U G₁ G₂ : Type} [Fintype G₁] [Fintype G₂]
    (S : (T ⊕ G₂) ⊕ G₁ ≃ (U ⊕ G₂) ⊕ G₁) :
    walkEquiv (unstage S) = walkEquiv (walkEquiv S) := by
  have h := hS T U G₁ G₂ (unstage S)
  rw [stage_unstage] at h
  exact h.symm

/-- The cycles of a gluing read back from a first stage are those of its two stages. -/
theorem cycleCount_unstage (hC : StagedCycles) {T U G₁ G₂ : Type} [Fintype G₁] [Fintype G₂]
    (S : (T ⊕ G₂) ⊕ G₁ ≃ (U ⊕ G₂) ⊕ G₁) :
    cycleCount (unstage S) = cycleCount S + cycleCount (walkEquiv S) := by
  have h := hC T U G₁ G₂ (unstage S)
  rwa [stage_unstage] at h

section Assoc

variable {ι : Type} [Fintype ι] {ins : ι → ℕ × ℕ} {out : ℕ × ℕ} (D : WiringDiagram ins out)
  {κ : ι → Type} [∀ j, Fintype (κ j)] {ins' : ∀ j, κ j → ℕ × ℕ}
  (Ds : ∀ j, WiringDiagram (ins' j) (ins j)) {μ : (Σ j, κ j) → Type} [∀ p, Fintype (μ p)]
  {ins'' : ∀ p, μ p → ℕ × ℕ} (Es : ∀ p, WiringDiagram (ins'' p) (ins' p.1 p.2))

/-- The first stage of the left composite: the gluing of the two outer layers, with the arcs of
the innermost layer passing beside it, re-sorted so that the points between the two inner layers
join the tails and heads. -/
def stageLeft :=
  ((Equiv.sumSumSumComm _ _ _ _).sumCongr (Equiv.refl _)).symm.trans
    ((sumSpectator (glue D Ds) (innerArcs Es)).trans
      (((Equiv.sumSumSumComm _ _ _ _).trans
        ((Equiv.refl _).sumCongr (Equiv.sumComm _ _))).sumCongr (Equiv.refl _)))

/-- The tails of the first stage of the right composite, re-sorted. -/
def tailsRight :=
  ((Equiv.sumSumSumComm (Fin out.1)
      (Σ s : Σ j, Σ k, μ ⟨j, k⟩, Fin (ins'' ⟨s.1, s.2.1⟩ s.2.2).2)
      (Σ j, Fin (ins j).2) (Σ j, Fin (ins j).1)).trans
    (((Equiv.refl _).sumCongr ((Equiv.sumComm _ _).trans
      (((Equiv.refl _).sumCongr
        (Equiv.sigmaAssoc fun j (r : Σ k, μ ⟨j, k⟩) => Fin (ins'' ⟨j, r.1⟩ r.2).2)).trans
      (Equiv.sigmaSumDistrib (fun j => Fin (ins j).1)
        fun j => Σ r : Σ k, μ ⟨j, k⟩, Fin (ins'' ⟨j, r.1⟩ r.2).2).symm))).trans
      (Equiv.sumComm _ _))).symm

/-- The heads of the first stage of the right composite, re-sorted. -/
def headsRight :=
  (Equiv.sumComm _ _).trans <|
    ((Equiv.refl (Fin out.2 ⊕ Σ j, Fin (ins j).1)).sumCongr
      ((Equiv.sigmaSumDistrib (fun j => Fin (ins j).2)
        fun j => Σ r : Σ k, μ ⟨j, k⟩, Fin (ins'' ⟨j, r.1⟩ r.2).1).trans
      (((Equiv.refl _).sumCongr
        (Equiv.sigmaAssoc fun j (r : Σ k, μ ⟨j, k⟩) => Fin (ins'' ⟨j, r.1⟩ r.2).1).symm).trans
        (Equiv.sumComm _ _)))).trans <|
    (Equiv.sumSumSumComm _ _ _ _).trans ((Equiv.refl _).sumCongr (Equiv.sumComm _ _))

/-- The first stage of the right composite: the gluings of the two inner layers side by side, with
the arcs of the outer diagram passing beside them, re-sorted so that the points between the two
outer layers join the tails and heads. -/
def stageRight :=
  ((tailsRight (ins := ins) (out := out) (ins'' := ins'')).sumCongr (Equiv.refl _)).symm.trans
    ((sumSpectator (sigmaGlue fun j => glue (Ds j) fun k => Es ⟨j, k⟩) D.arc).trans
      ((headsRight (ins := ins) (out := out) (ins'' := ins'')).sumCongr (Equiv.refl _)))

/-- The walks of the first stage of the left composite are the arcs of its outer gluing. -/
theorem walkEquiv_stageLeft (hT : WalkTransport) (hP : SpectatorWalk) :
    walkEquiv (stageLeft D Ds Es) = glue (D.comp Ds) Es := by
  rw [stageLeft, (hT _ _ _ _ _ _ _ _ _ _).1, (hP _ _ _ _ _ _ _).1, Equiv.sumSumSumComm_symm]
  rfl

/-- The first stage of the left composite counts the cycles of the gluing of the two outer
layers. -/
theorem cycleCount_stageLeft (hT : WalkTransport) (hP : SpectatorWalk) :
    cycleCount (stageLeft D Ds Es) = cycleCount (glue D Ds) := by
  rw [stageLeft, (hT _ _ _ _ _ _ _ _ _ _).2, (hP _ _ _ _ _ _ _).2]

/-- The walks of the first stage of the right composite are the arcs of its outer gluing. -/
theorem walkEquiv_stageRight (hT : WalkTransport) (hP : SpectatorWalk) (hF : SigmaFamilyWalk) :
    walkEquiv (stageRight D Ds Es) = glue D fun j => (Ds j).comp fun k => Es ⟨j, k⟩ := by
  rw [stageRight, (hT _ _ _ _ _ _ _ _ _ _).1, (hP _ _ _ _ _ _ _).1, (hF _ _ _ _ _).1,
    tailsRight, Equiv.symm_symm]
  refine Equiv.ext ?_
  rintro ((o | ⟨⟨j, k, m⟩, z⟩) | (⟨j, b⟩ | ⟨j, a⟩)) <;> rfl

/-- The first stage of the right composite counts the cycles of the inner gluings. -/
theorem cycleCount_stageRight (hT : WalkTransport) (hP : SpectatorWalk) (hF : SigmaFamilyWalk) :
    cycleCount (stageRight D Ds Es) =
      ∑ j, cycleCount (glue (Ds j) fun k => Es ⟨j, k⟩) := by
  rw [stageRight, (hT _ _ _ _ _ _ _ _ _ _).2, (hP _ _ _ _ _ _ _).2, (hF _ _ _ _ _).2]

/-- The outer incoming points and the outgoing points of the innermost inputs, read in the two
nestings of the innermost inputs. -/
def assocTails : Fin out.1 ⊕ (Σ q : Σ p, μ p, Fin (ins'' q.1 q.2).2) ≃
    Fin out.1 ⊕ (Σ s : Σ j, Σ k, μ ⟨j, k⟩, Fin (ins'' ⟨s.1, s.2.1⟩ s.2.2).2) :=
  ((Equiv.refl (Fin out.1)).sumCongr (Equiv.sigmaCongrLeft'
    (β := fun s : Σ j, Σ k, μ ⟨j, k⟩ => Fin (ins'' ⟨s.1, s.2.1⟩ s.2.2).2)
    (Equiv.sigmaAssoc fun j k => μ ⟨j, k⟩).symm)).symm

/-- The outer outgoing points and the incoming points of the innermost inputs, read in the two
nestings of the innermost inputs. -/
def assocHeads : Fin out.2 ⊕ (Σ q : Σ p, μ p, Fin (ins'' q.1 q.2).1) ≃
    Fin out.2 ⊕ (Σ s : Σ j, Σ k, μ ⟨j, k⟩, Fin (ins'' ⟨s.1, s.2.1⟩ s.2.2).1) :=
  ((Equiv.refl (Fin out.2)).sumCongr (Equiv.sigmaCongrLeft'
    (β := fun s : Σ j, Σ k, μ ⟨j, k⟩ => Fin (ins'' ⟨s.1, s.2.1⟩ s.2.2).1)
    (Equiv.sigmaAssoc fun j k => μ ⟨j, k⟩).symm)).symm

/-- The glued points of both stages, sorted by the left staging and by the right staging. -/
def assocGlued :=
  (Equiv.sumComm ((Σ j, Fin (ins j).2) ⊕ (Σ j, Fin (ins j).1))
    ((Σ p : Σ j, κ j, Fin (ins' p.1 p.2).2) ⊕ (Σ p : Σ j, κ j, Fin (ins' p.1 p.2).1))).trans
    ((((Equiv.sigmaAssoc fun j k => Fin (ins' j k).2).sumCongr
      (Equiv.sigmaAssoc fun j k => Fin (ins' j k).1)).trans
      (Equiv.sigmaSumDistrib (fun j => Σ k, Fin (ins' j k).2)
        fun j => Σ k, Fin (ins' j k).1).symm).sumCongr (Equiv.refl _))

/-- Both stagings are one gluing, renamed: at every point, one step of the right staging is one
step of the left staging, renamed. -/
theorem unstage_stageRight_apply
    (y : (Fin out.1 ⊕ Σ q : Σ p, μ p, Fin (ins'' q.1 q.2).2) ⊕
      (((Σ j, Fin (ins j).2) ⊕ (Σ j, Fin (ins j).1)) ⊕
        ((Σ p : Σ j, κ j, Fin (ins' p.1 p.2).2) ⊕ (Σ p : Σ j, κ j, Fin (ins' p.1 p.2).1)))) :
    unstage (stageRight D Ds Es)
        (((assocTails (ins'' := ins'')).sumCongr (assocGlued (ins := ins) (ins' := ins'))) y) =
      ((assocHeads (ins'' := ins'')).sumCongr (assocGlued (ins := ins) (ins' := ins')))
        (unstage (stageLeft D Ds Es) y) := by
  rcases y with (o | ⟨⟨⟨j, k⟩, m⟩, z⟩) | ((⟨j, b⟩ | ⟨j, a⟩) | (⟨⟨j, k⟩, d⟩ | ⟨⟨j, k⟩, c⟩))
  on_goal 6 => rcases h : (Es ⟨j, k⟩).arc (Sum.inl c) with d' | ⟨m', e⟩
  on_goal 5 => rcases h : (Ds j).arc (Sum.inr ⟨k, d⟩) with b' | ⟨k', c'⟩
  on_goal 4 => rcases h : (Ds j).arc (Sum.inl a) with b' | ⟨k', c'⟩
  on_goal 3 => rcases h : D.arc (Sum.inr ⟨j, b⟩) with o' | ⟨j', a'⟩
  on_goal 2 => rcases h : (Es ⟨j, k⟩).arc (Sum.inr ⟨m, z⟩) with d' | ⟨m', e⟩
  on_goal 1 => rcases h : D.arc (Sum.inl o) with o' | ⟨j', a'⟩
  all_goals simp only [unstage, stageLeft, stageRight, tailsRight, headsRight, assocTails,
    assocHeads, assocGlued, sumSpectator, sigmaGlue, stageEquiv, innerArcs, Equiv.trans_apply,
    Equiv.symm_trans_apply, Equiv.sumCongr_apply, Equiv.sumCongr_symm, Equiv.symm_symm,
    Equiv.refl_apply, Equiv.refl_symm, Sum.map_inl, Sum.map_inr, Equiv.sumComm_apply,
    Equiv.sumComm_symm, Sum.swap_inl, Sum.swap_inr, Equiv.sumAssoc_apply_inl_inl,
    Equiv.sumAssoc_apply_inl_inr, Equiv.sumAssoc_apply_inr, Equiv.sumAssoc_symm_apply_inl,
    Equiv.sumAssoc_symm_apply_inr_inl, Equiv.sumAssoc_symm_apply_inr_inr,
    Equiv.sumSumSumComm_symm, Equiv.sumSumSumComm_apply, Function.comp_apply, _root_.id,
    glue_inl_inl, glue_inl_inr, glue_inr_inl, glue_inr_inr, Sum.elim_inl, Sum.elim_inr,
    Equiv.sigmaSumDistrib_apply, Equiv.sigmaSumDistrib_symm_apply, Equiv.sigmaCongrRight_apply,
    Equiv.sigmaCongrLeft', Equiv.sigmaCongrLeft_apply, Equiv.sigmaAssoc, Equiv.coe_fn_mk,
    Equiv.coe_fn_symm_mk, Sigma.map, h]

/-- Both stagings are one gluing, renamed. -/
theorem unstage_stageRight :
    unstage (stageRight D Ds Es) =
      ((assocTails (ins'' := ins'')).sumCongr (assocGlued (ins := ins) (ins' := ins'))).symm.trans
        ((unstage (stageLeft D Ds Es)).trans
          ((assocHeads (ins'' := ins'')).sumCongr (assocGlued (ins := ins) (ins' := ins')))) := by
  refine Equiv.ext fun x => ?_
  obtain ⟨y, rfl⟩ :=
    ((assocTails (ins'' := ins'')).sumCongr (assocGlued (ins := ins) (ins' := ins'))).surjective x
  rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.symm_apply_apply]
  exact unstage_stageRight_apply D Ds Es y

end Assoc

/-- A bijection renamed at both ends and renamed back is the bijection itself. -/
theorem apply_eq_renamed {A A' B B' : Type} (R : A' ≃ A) (H : B' ≃ B) (W : A ≃ B) (x : A) :
    W x = (R.symm.trans ((R.symm.symm.trans (W.trans H.symm)).trans H)) x := by
  simp

/-- The join: associativity follows from the three staged sub-lemmas and the two riding ones. -/
theorem compAssocOfRoad : CompAssocOfRoad := by
  intro hT hS hC hP hF ι _ ins out D κ _ ins' Ds μ _ ins'' Es
  have hw := hT _ _ _ _ _ _ (unstage (stageLeft D Ds Es)) (assocTails (ins'' := ins''))
    (assocHeads (ins'' := ins'')) (assocGlued (ins := ins) (ins' := ins'))
  have hwa : walkEquiv (unstage (stageRight D Ds Es)) = (assocTails (ins'' := ins'')).symm.trans
      ((walkEquiv (unstage (stageLeft D Ds Es))).trans (assocHeads (ins'' := ins''))) := by
    rw [unstage_stageRight]
    exact hw.1
  have hwc : cycleCount (unstage (stageRight D Ds Es)) =
      cycleCount (unstage (stageLeft D Ds Es)) := by
    rw [unstage_stageRight]
    exact hw.2
  refine eq_of_arc_circles (fun x => ?_) ?_
  · have hL : ((D.comp Ds).comp Es).arc = walkEquiv (unstage (stageLeft D Ds Es)) := by
      rw [walkEquiv_unstage hS, walkEquiv_stageLeft D Ds Es hT hP]
      rfl
    have hR : (D.comp fun j => (Ds j).comp fun k => Es ⟨j, k⟩).arc =
        walkEquiv (unstage (stageRight D Ds Es)) := by
      rw [walkEquiv_unstage hS, walkEquiv_stageRight D Ds Es hT hP hF]
      rfl
    simp only [hL, reindex, hR, hwa, assocTails, assocHeads]
    exact apply_eq_renamed _ _ _ x
  · have hcL := cycleCount_unstage hC (stageLeft D Ds Es)
    rw [walkEquiv_stageLeft D Ds Es hT hP, cycleCount_stageLeft D Ds Es hT hP] at hcL
    have hcR := cycleCount_unstage hC (stageRight D Ds Es)
    rw [walkEquiv_stageRight D Ds Es hT hP hF, cycleCount_stageRight D Ds Es hT hP hF, hwc] at hcR
    simp only [reindex, comp_circles, Finset.sum_add_distrib, Fintype.sum_sigma]
    omega

/-- Composition is associative, up to the re-nesting of the sigma types of inputs. -/
theorem comp_assoc : CompAssoc :=
  compAssocOfRoad walkTransport stagedWalk stagedCycles spectatorWalk sigmaFamilyWalk

/-- The seven laws of composition of directed wiring diagrams. -/
theorem compositionLaws : CompositionLaws :=
  compositionLaws_of_road compAssocOfRoad stagedWalk stagedCycles spectatorWalk sigmaFamilyWalk

end DirectedCircuitAlgebra.WiringDiagram
