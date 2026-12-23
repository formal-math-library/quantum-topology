/-
Marks over the seam of the gluing of a zigzag.
-/
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.SeamTurns

/-!
# Marks over the seam of a zigzag

Four cylinders make one by gluing two glued pairs, and the zigzag of a bent cylinder uses the same
four pieces, the inner two with bent ends.  A structure on the cylinder that pulls back to the
product on all four relative to their straight ends may be marked again over the three parts of
the seam so that it pulls back to them relative to the bent ends: the two sides ask for the same
marks, as the turns on the two sides of the seam have one image.

## Main results

* `BordismB.IsGluing.exists_zigzag_marks`
-/

open scoped Manifold ContDiff Topology
open Module Set Function Filter Manifold.OrientedFrameBundle

noncomputable section

namespace Manifold.RigidSpinStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M M' M'' : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [TopologicalSpace M'] [ChartedSpace H M'] [IsManifold I 1 M']
  [TopologicalSpace M''] [ChartedSpace H M''] [IsManifold I 1 M'']
  {o : Orientation I M} {o' : Orientation I M'} {o'' : Orientation I M''}

/-- A composite of two changes of marks after pull-backs, with a third change at the end, is a
pull-back relative to the frames where the product of the three is one. -/
theorem isPullback_comp_gauge {f : M → M'} {g : M' → M''} (hf : o.Preserves o' f)
    (hg : o'.Preserves o'' g) (hgf : o.Preserves o'' (g ∘ f)) (hc : ContMDiff I I 1 f)
    (hd : ContMDiff I I 1 g) {q : RigidSpinStructure o} {q' : RigidSpinStructure o'}
    {q'' : RigidSpinStructure o''} {u : OrientedFrameBundle o → ℤˣ}
    {v : OrientedFrameBundle o' → ℤˣ} {W : OrientedFrameBundle o'' → ℤˣ}
    (e : q.transport = (q'.transport.comap (push hf hc)).gauge u)
    (e' : q'.transport = (q''.transport.comap (push hg hd)).gauge v)
    {A : Set (OrientedFrameBundle o)}
    (hA : ∀ a ∈ A, W (push hg hd (push hf hc a)) * (v (push hf hc a) * u a) = 1) :
    q.IsPullback (g ∘ f) (q''.gauge W) A := by
  refine (isPullback_iff hgf (hd.comp hc)).2
    ⟨fun a => W (push hg hd (push hf hc a)) * (v (push hf hc a) * u a), hA, ?_⟩
  refine PathTransport.ext' fun {a b} γ => ?_
  rw [e, e']
  simp only [PathTransport.gauge_toFun, transport_gauge, PathTransport.comap_gauge,
    Int.units_inv_eq_self, comp_apply]
  rw [← push_push hf hg hgf hc hd a, ← push_push hf hg hgf hc hd b]
  have hγ : (q''.transport.comap (push hgf (hd.comp hc))).toFun γ =
      ((q''.transport.comap (push hg hd)).comap (push hf hc)).toFun γ :=
    q''.transport.toFun_congr _ _ fun t => (push_push hf hg hgf hc hd (γ t)).symm
  show u a * ((v (push hf hc a) *
    ((q''.transport.comap (push hg hd)).comap (push hf hc)).toFun γ * v (push hf hc b))) * u b =
      W (push hg hd (push hf hc a)) * (v (push hf hc a) * u a) *
        (W (push hg hd (push hf hc a)) * (q''.transport.comap (push hgf (hd.comp hc))).toFun γ *
          W (push hg hd (push hf hc b))) * (W (push hg hd (push hf hc b)) *
            (v (push hf hc b) * u b))
  rw [hγ]
  generalize ((q''.transport.comap (push hg hd)).comap (push hf hc)).toFun γ = x
  generalize W (push hg hd (push hf hc a)) = Wa
  generalize W (push hg hd (push hf hc b)) = Wb
  have hsq : ∀ y : ℤˣ, y * y = 1 := Int.units_mul_self
  calc _ = (Wa * Wa) * (Wb * Wb) * (u a * (v (push hf hc a) * x * v (push hf hc b)) * u b) := by
        rw [hsq, hsq, one_mul, one_mul]
    _ = _ := by ac_rfl

end Manifold.RigidSpinStructure

namespace BordismB.IsGluing

variable {M : ClosedOrientedManifold 2} {j₁ j₂ : (cylinder M).carrier → (cylinder M).carrier}
  (h : IsGluing (cylinder M) (cylinder M) (cylinder M) j₁ j₂)
include h

/-- The seam is off the incoming end. -/
theorem seam_ne_inCollar (x y : M.carrier) :
    j₁ ((cylinder M).outCollar (Manifold.halfLineMk 0, x)) ≠
      (cylinder M).inCollar (Manifold.halfLineMk 0, y) := fun e =>
  (cylinder M).inCollar_ne_outCollar _ _ (h.injective_left (e.trans (h.inCollar_zero y).symm)).symm

/-- The seam is off the outgoing end. -/
theorem seam_ne_outCollar (x y : M.carrier) :
    j₁ ((cylinder M).outCollar (Manifold.halfLineMk 0, x)) ≠
      (cylinder M).outCollar (Manifold.halfLineMk 0, y) := fun e =>
  (cylinder M).inCollar_ne_outCollar _ _
    (h.injective_right ((h.seam x).symm.trans (e.trans (h.outCollar_zero y).symm)))

/-- Two images meet on the seam only. -/
theorem exists_eq_outCollar {a b : (cylinder M).carrier} (e : j₁ a = j₂ b) :
    (∃ y, a = (cylinder M).outCollar (Manifold.halfLineMk 0, y)) ∧
      ∃ y, b = (cylinder M).inCollar (Manifold.halfLineMk 0, y) := by
  obtain ⟨y, hy, hy'⟩ := (h.eq_iff _ _).1 e
  exact ⟨⟨y, hy⟩, y, hy'⟩

/-- **Marks making a structure on the glued cylinder fit the bent pieces.** -/
theorem exists_zigzag_marks {σ : Manifold.RigidSpinStructure M.orientation}
    {q q₁ q₂ : Manifold.RigidSpinStructure (cylinder M).orientation} (hb : IsBentProduct σ q)
    (h₁ : q.IsPullback j₁ q₁ (cylinder M).endFrames)
    (h₂ : q.IsPullback j₂ q₁ (cylinder M).endFrames)
    (k₁ : q₁.IsPullback j₁ q₂ (cylinder M).endFrames)
    (k₂ : q₁.IsPullback j₂ q₂ (cylinder M).endFrames) :
    ∃ r : Manifold.RigidSpinStructure (cylinder M).orientation,
      q₂.IsPullback id r (cylinder M).endFrames ∧
      q.IsPullback (j₂ ∘ j₁) r
        (range (timeFrame M ⟨1, by simp⟩) ∪ range (bentTimeFrame M ⟨0, by simp⟩)) ∧
      q.IsPullback (j₁ ∘ j₁) r
        (range (timeFrame M ⟨0, by simp⟩) ∪ range (timeFrame M ⟨1, by simp⟩)) ∧
      q.IsPullback (j₂ ∘ j₂) r
        (range (timeFrame M ⟨0, by simp⟩) ∪ range (timeFrame M ⟨1, by simp⟩)) ∧
      q.IsPullback (j₁ ∘ j₂) r
        (range (bentTimeFrame M ⟨1, by simp⟩) ∪ range (timeFrame M ⟨0, by simp⟩)) := by
  obtain ⟨u₁, u₁0, u₁1, e₁, u₁b, -⟩ := hb.exists_marks h.preserves_left
    (h.contMDiff_left.of_le (by simp)) h₁
  obtain ⟨u₂, u₂0, u₂1, e₂, -, u₂b⟩ := hb.exists_marks h.preserves_right
    (h.contMDiff_right.of_le (by simp)) h₂
  obtain ⟨v₁, hv₁, f₁⟩ := (Manifold.RigidSpinStructure.isPullback_iff h.preserves_left
    (h.contMDiff_left.of_le (by simp))).1 k₁
  obtain ⟨v₂, hv₂, f₂⟩ := (Manifold.RigidSpinStructure.isPullback_iff h.preserves_right
    (h.contMDiff_right.of_le (by simp))).1 k₂
  have v₁0 : ∀ p, v₁ (timeFrame M ⟨0, by simp⟩ p) = 1 := fun p =>
    hv₁ _ (Or.inl ⟨p, isEndFrame_cylinderFrame_zero p⟩)
  have v₁1 : ∀ p, v₁ (timeFrame M ⟨1, by simp⟩ p) = 1 := fun p =>
    hv₁ _ (Or.inr ⟨p, isEndFrame_cylinderFrame_one p⟩)
  have v₂0 : ∀ p, v₂ (timeFrame M ⟨0, by simp⟩ p) = 1 := fun p =>
    hv₂ _ (Or.inl ⟨p, isEndFrame_cylinderFrame_zero p⟩)
  have v₂1 : ∀ p, v₂ (timeFrame M ⟨1, by simp⟩ p) = 1 := fun p =>
    hv₂ _ (Or.inr ⟨p, isEndFrame_cylinderFrame_one p⟩)
  -- the value at the middle part of the seam
  let w : Manifold.OrientedFrameBundle M.reverse.orientation → ℤˣ := fun p =>
    q₂.transport.toFun (((turnHomotopy M ⟨0, by simp⟩).evalAt p).map h.rightFrames.continuous)
  have hw₁ : ∀ p, v₂ (bentTimeFrame M ⟨0, by simp⟩ p) * u₁ (bentTimeFrame M ⟨0, by simp⟩ p) =
      w p := fun p => by
    have hT : q₁.transport.toFun (((turnHomotopy M ⟨0, by simp⟩).evalAt p).map
        h.leftFrames.continuous) = q₁.transport.toFun ((turnHomotopy M ⟨0, by simp⟩).evalAt p) :=
      q₁.transport.toFun_congr _ _ fun s => h.leftFrames_turn_zero s p
    rw [u₁b p, hT, f₂, PathTransport.gauge_toFun]
    simp only [Int.units_inv_eq_self]
    show v₂ _ * (v₂ (timeFrame M _ (reverseFrame M p)) * w p * v₂ _) = w p
    rw [v₂0, one_mul, mul_left_comm, Int.units_mul_self, mul_one]
  have hw₂ : ∀ p, v₁ (bentTimeFrame M ⟨1, by simp⟩ p) * u₂ (bentTimeFrame M ⟨1, by simp⟩ p) =
      w p := fun p => by
    have hT : q₁.transport.toFun (((turnHomotopy M ⟨1, by simp⟩).evalAt p).map
        h.rightFrames.continuous) = q₁.transport.toFun ((turnHomotopy M ⟨1, by simp⟩).evalAt p) :=
      q₁.transport.toFun_congr _ _ fun s => h.rightFrames_turn_one s p
    have hU : q₂.transport.toFun (((turnHomotopy M ⟨1, by simp⟩).evalAt p).map
        h.leftFrames.continuous) = w p :=
      q₂.transport.toFun_congr _ _ fun s => (h.turn_seam s p).symm
    rw [u₂b p, hT, f₁, PathTransport.gauge_toFun]
    simp only [Int.units_inv_eq_self]
    show v₁ _ * (v₁ (timeFrame M _ (reverseFrame M p)) * _ * v₁ _) = w p
    rw [v₁1, one_mul]
    exact ((congrArg (fun x => v₁ _ * (x * v₁ _)) hU).trans
      (by rw [mul_left_comm, Int.units_mul_self, mul_one]))
  -- the frames of the three parts of the seam
  let F : Manifold.OrientedFrameBundle M.orientation ⊕ (Manifold.OrientedFrameBundle M.orientation ⊕
      Manifold.OrientedFrameBundle M.reverse.orientation) →
      Manifold.OrientedFrameBundle (cylinder M).orientation :=
    Sum.elim (fun p => h.rightFrames (h.leftFrames (timeFrame M ⟨1, by simp⟩ p)))
      (Sum.elim (fun p => h.leftFrames (h.leftFrames (timeFrame M ⟨1, by simp⟩ p)))
        fun p => h.rightFrames (bentTimeFrame M ⟨0, by simp⟩ p))
  have bsf : ∀ p, proj (h.leftFrames (timeFrame M ⟨1, by simp⟩ p)) =
      j₁ ((cylinder M).outCollar (Manifold.halfLineMk 0, p.1.1)) := fun p =>
    congrArg j₁ (isEndFrame_cylinderFrame_one p).1
  have bb : ∀ p, proj (bentTimeFrame M ⟨0, by simp⟩ p) =
      (cylinder M).inCollar (Manifold.halfLineMk 0, p.1.1) := fun p =>
    (isEndFrame_bentTimeFrame_zero p).1
  have hsb : ∀ p p', h.leftFrames (timeFrame M ⟨1, by simp⟩ p) ≠
      bentTimeFrame M ⟨0, by simp⟩ p' := fun p p' e =>
    h.seam_ne_inCollar p.1.1 p'.1.1 ((bsf p).symm.trans ((congrArg proj e).trans (bb p')))
  have hmeet : ∀ p b, h.leftFrames (h.leftFrames (timeFrame M ⟨1, by simp⟩ p)) ≠
      h.rightFrames b := fun p b e => by
    obtain ⟨⟨y, hy⟩, -⟩ := h.exists_eq_outCollar (congrArg proj e)
    exact h.seam_ne_outCollar _ y ((bsf p).symm.trans hy)
  have hsf : Injective fun p => h.leftFrames (timeFrame M ⟨1, by simp⟩ p) := fun p p' e =>
    congrArg Prod.snd (cylinderFrame_injective M (h.leftFrames_injective e))
  have hbi : Injective fun p => bentTimeFrame M ⟨0, by simp⟩ p := fun p p' e =>
    congrArg Prod.snd (bentFrame_injective e)
  have hF : Injective F := by
    rintro (p | p | p) (p' | p' | p') e
    · exact congrArg Sum.inl (hsf (h.rightFrames_injective e))
    · exact absurd e.symm (hmeet p' _)
    · exact absurd (h.rightFrames_injective e) (hsb p p')
    · exact absurd e (hmeet p _)
    · exact congrArg (Sum.inr ∘ Sum.inl) (hsf (h.leftFrames_injective e))
    · exact absurd e (hmeet p _)
    · exact absurd (h.rightFrames_injective e).symm (hsb p' p)
    · exact absurd e.symm (hmeet p' _)
    · exact congrArg (Sum.inr ∘ Sum.inr) (hbi (h.rightFrames_injective e))
  let val : Manifold.OrientedFrameBundle M.orientation ⊕
      (Manifold.OrientedFrameBundle M.orientation ⊕
        Manifold.OrientedFrameBundle M.reverse.orientation) → ℤˣ :=
    Sum.elim (fun p => v₂ (h.leftFrames (timeFrame M ⟨1, by simp⟩ p)))
      (Sum.elim (fun p => v₁ (h.leftFrames (timeFrame M ⟨1, by simp⟩ p))) w)
  let W := Function.extend F val fun _ => 1
  have hWP : ∀ p, W (h.rightFrames (h.leftFrames (timeFrame M ⟨1, by simp⟩ p))) =
      v₂ (h.leftFrames (timeFrame M ⟨1, by simp⟩ p)) := fun p => hF.extend_apply val _ (Sum.inl p)
  have hWM : ∀ p, W (h.leftFrames (h.leftFrames (timeFrame M ⟨1, by simp⟩ p))) =
      v₁ (h.leftFrames (timeFrame M ⟨1, by simp⟩ p)) := fun p =>
    hF.extend_apply val _ (Sum.inr (Sum.inl p))
  have hWN : ∀ p, W (h.rightFrames (bentTimeFrame M ⟨0, by simp⟩ p)) = w p := fun p =>
    hF.extend_apply val _ (Sum.inr (Sum.inr p))
  have hright : ∀ b y, proj (h.rightFrames b) ≠
      (cylinder M).inCollar (Manifold.halfLineMk 0, y) := fun b y e => by
    obtain ⟨⟨z, hz⟩, -⟩ := h.exists_eq_outCollar ((h.inCollar_zero y).trans e.symm)
    exact (cylinder M).inCollar_ne_outCollar _ _ hz
  have hWend : ∀ a ∈ (cylinder M).endFrames, W a = 1 := fun a ha => by
    refine Function.extend_apply' _ _ _ ?_
    rintro ⟨x, rfl⟩
    rcases ha with ⟨p', hp'⟩ | ⟨p', hp'⟩ <;> rcases x with p | p | p
    · exact hright _ _ hp'.1
    · exact h.seam_ne_inCollar p.1.1 p'.1.1 ((bsf p).symm.trans
        (h.injective_left (hp'.1.trans (h.inCollar_zero _).symm)))
    · exact hright _ _ hp'.1
    · exact h.seam_ne_outCollar p.1.1 p'.1.1 ((bsf p).symm.trans
        (h.injective_right (hp'.1.trans (h.outCollar_zero _).symm)))
    · obtain ⟨-, ⟨z, hz⟩⟩ := h.exists_eq_outCollar (hp'.1.trans (h.outCollar_zero _).symm)
      exact (cylinder M).inCollar_ne_outCollar _ _ hz.symm
    · exact (cylinder M).inCollar_ne_outCollar _ _ ((bb p).symm.trans
        (h.injective_right (hp'.1.trans (h.outCollar_zero _).symm)))
  have hW0 : ∀ p, W (timeFrame M ⟨0, by simp⟩ p) = 1 := fun p =>
    hWend _ (Or.inl ⟨p, isEndFrame_cylinderFrame_zero p⟩)
  have hW1 : ∀ p, W (timeFrame M ⟨1, by simp⟩ p) = 1 := fun p =>
    hWend _ (Or.inr ⟨p, isEndFrame_cylinderFrame_one p⟩)
  have hLb : ∀ p, h.leftFrames (bentTimeFrame M ⟨0, by simp⟩ p) = bentTimeFrame M ⟨0, by simp⟩ p :=
    fun p => h.leftFrames_turn_zero 1 p
  have hRb : ∀ p, h.rightFrames (bentTimeFrame M ⟨1, by simp⟩ p) =
      bentTimeFrame M ⟨1, by simp⟩ p :=
    fun p => h.rightFrames_turn_one 1 p
  have hRL : ∀ p, h.rightFrames (bentTimeFrame M ⟨0, by simp⟩ p) =
      h.leftFrames (bentTimeFrame M ⟨1, by simp⟩ p) :=
    fun p => h.turn_seam 1 p
  have hcl : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) 1 j₁ := h.contMDiff_left.of_le (by simp)
  have hcr : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) 1 j₂ := h.contMDiff_right.of_le (by simp)
  have hl := h.preserves_left
  have hr := h.preserves_right
  refine ⟨q₂.gauge W, Manifold.RigidSpinStructure.isPullback_id_iff.2 ⟨W, hWend,
    Manifold.RigidSpinStructure.transport_injective ?_⟩, ?_, ?_, ?_, ?_⟩
  · simp [PathTransport.gauge_gauge, PathTransport.gauge_one]
  · refine Manifold.RigidSpinStructure.isPullback_comp_gauge hl hr
      (fun x => (hr _).comp (hl x) (hcr.mdifferentiable one_ne_zero _)
        (hcl.mdifferentiable one_ne_zero _)) hcl hcr e₁ f₂ ?_
    rintro _ (⟨p, rfl⟩ | ⟨p, rfl⟩)
    · rw [hWP, u₁1, mul_one, Int.units_mul_self]
    · rw [hLb, hWN, hw₁, Int.units_mul_self]
  · refine Manifold.RigidSpinStructure.isPullback_comp_gauge hl hl
      (fun x => (hl _).comp (hl x) (hcl.mdifferentiable one_ne_zero _)
        (hcl.mdifferentiable one_ne_zero _)) hcl hcl e₁ f₁ ?_
    rintro _ (⟨p, rfl⟩ | ⟨p, rfl⟩)
    · rw [h.leftFrames_timeFrame_zero, h.leftFrames_timeFrame_zero, hW0, v₁0, u₁0, one_mul,
        one_mul]
    · rw [hWM, u₁1, mul_one, Int.units_mul_self]
  · refine Manifold.RigidSpinStructure.isPullback_comp_gauge hr hr
      (fun x => (hr _).comp (hr x) (hcr.mdifferentiable one_ne_zero _)
        (hcr.mdifferentiable one_ne_zero _)) hcr hcr e₂ f₂ ?_
    rintro _ (⟨p, rfl⟩ | ⟨p, rfl⟩)
    · rw [h.frames_seam, hWP, u₂0, mul_one, Int.units_mul_self]
    · rw [h.rightFrames_timeFrame_one, h.rightFrames_timeFrame_one, hW1, v₂1, u₂1, one_mul,
        one_mul]
  · refine Manifold.RigidSpinStructure.isPullback_comp_gauge hr hl
      (fun x => (hl _).comp (hr x) (hcl.mdifferentiable one_ne_zero _)
        (hcr.mdifferentiable one_ne_zero _)) hcr hcl e₂ f₁ ?_
    rintro _ (⟨p, rfl⟩ | ⟨p, rfl⟩)
    · rw [hRb, ← hRL, hWN, hw₂, Int.units_mul_self]
    · rw [h.frames_seam, hWM, u₂0, mul_one, Int.units_mul_self]

end BordismB.IsGluing

end
