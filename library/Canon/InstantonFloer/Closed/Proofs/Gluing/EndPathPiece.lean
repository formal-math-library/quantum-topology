/-
Solutions of interpolating data as pieces for gluing in every order of the scale.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.FrameContinuity
import Canon.InstantonFloer.Closed.Proofs.Gluing.FlowLinePiece
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.EndPath

/-!
# Paths in moving frames as pieces for gluing

A path of forms in the components of the moving frame of interpolating data, read as fields of the
first frame, is the path of fields of the forms multiplied by the root of the ratio of the volumes.
These forms make a path with ends, as the frame is constant near both ends.  So in every order of
the scale at the trivial connection the fields are a piece for gluing at either end, as a solution
needs to be.

## Main results

* `FarTopology.InstantonClosed.frameFields_formField`: the fields.
* `FarTopology.InstantonClosed.IsEndPath.rootDensity_smul`: the path with ends.
* `FarTopology.InstantonClosed.exists_isDecayingPiece_rests`: the pieces along frames at rest at
  two frames.
* `FarTopology.InstantonClosed.exists_isDecayingPiece_moving`: the pieces.
-/

open Set UniformSpace InstantonFloer.Closed
open FarTopology.InstantonClosed.Cylinder
open scoped Manifold ContDiff Quaternion

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] in
/-- A connection times the root of the ratio of the volumes is a connection. -/
theorem isConnection_rootDensity_smul (f : OrientedFrame o) {b : Form M} (hb : IsConnection b) :
    IsConnection fun a x => rootDensity e f x • b a x := fun a =>
  ⟨(contMDiff_rootDensity e f).smul (hb a).1, fun x => by simp [(hb a).2 x]⟩

/-- **The fields of a form in another frame** are those of the form times the root of the ratio of
the volumes. -/
theorem frameFields_formField (f : OrientedFrame o) {b : Form M} (hb : IsConnection b) :
    frameFields e f (formField f b hb) = formField e (fun a x => rootDensity e f x • b a x)
      (isConnection_rootDensity_smul f hb) := FrameFields.ext' <| funext fun x => by
  simp [coe_formField, smul_add]

variable {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  {α γ : Form M} {L : ℝ → Form M}

omit [MeasurableSpace M] [BorelSpace M] in
/-- A path with ends in the components of frames which rest at two frames at the ends is one in the
first frame after multiplication by the root of the ratio of the volumes. -/
theorem IsEndPath.rootDensity_smul_rests {F : ℝ → OrientedFrame o}
    (hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b) {e₀ e₁ : OrientedFrame o}
    {r₀ r₁ : ℝ} (hl : ∀ t, t ≤ r₀ → F t = e₀) (hr : ∀ t, r₁ ≤ t → F t = e₁)
    (h : IsEndPath e α γ L) (hα : IsConnection α) (hγ : IsConnection γ) :
    IsEndPath e (fun a x => rootDensity e e₀ x • α a x) (fun a x => rootDensity e e₁ x • γ a x)
      fun t a x => rootDensity e (F t) x • L t a x := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hs : IsSmoothPath fun t a x => rootDensity e (F t) x • L t a x := fun a =>
    (isSmoothFamily_rootDensity F hF).smul (h2 a)
  have key : ∀ {f : OrientedFrame o} {c : Form M} {S O K : Set ℝ}, IsConnection c → IsOpen O →
      IsCompact K → S ⊆ O ∪ K → (∀ t ∈ O, F t = f) →
      IsExpSmall e S (fun t => (0, L t - c)) →
      IsExpSmall e S fun t => (0, (fun a x => rootDensity e (F t) x • L t a x) -
        fun a x => rootDensity e f x • c a x) := by
    intro f c S O K hc hO hK hSK hf h
    refine isExpSmall_of_eqOn
      (v := fun t => turnPair (fun x => rootDensity e f x • (1 : Matrix (Fin 3) (Fin 3) ℝ))
        ((0 : M → ℍ[ℝ]), L t - c))
      (isSmoothPairPath_sub hs (isConnection_rootDensity_smul f hc)) hO hK hSK (fun t ht => ?_) ?_
    · change _ = turnPair _ ((0 : M → ℍ[ℝ]), L t - c)
      refine Prod.ext rfl (funext fun a => funext fun x => ?_)
      simp [hf t ht, turnPair, matForm, Matrix.one_apply, smul_sub]
    · obtain ⟨δ, hδ, hC⟩ := isExpSmall_turnPair (e' := e)
        (T := fun x => rootDensity e f x • (1 : Matrix (Fin 3) (Fin 3) ℝ))
        (fun a b => (contMDiff_rootDensity e f).mul
          (contMDiff_const (c := (1 : Matrix (Fin 3) (Fin 3) ℝ) a b)))
        (isSmoothPairPath_sub h2 hc) h
      exact ⟨δ, hδ, fun j w => (hC j w).imp fun C hC t ht => hC t ht.1⟩
  refine ⟨fun t => isConnection_rootDensity_smul _ (h1 t), hs, ?_, ?_⟩
  · refine key hα (O := Iio r₀) isOpen_Iio (isCompact_Icc (a := r₀ - 1) (b := (0 : ℝ)))
      (fun t ht => ?_) (fun t ht => hl t (le_of_lt ht)) h3
    rcases lt_or_ge t r₀ with h | h
    · exact Or.inl h
    · exact Or.inr ⟨by linarith, ht⟩
  · refine key hγ (O := Ioi r₁) isOpen_Ioi (isCompact_Icc (a := (0 : ℝ)) (b := r₁ + 1))
      (fun t ht => ?_) (fun t ht => hr t (le_of_lt ht)) h4
    rcases lt_or_ge r₁ t with h | h
    · exact Or.inl h
    · exact Or.inr ⟨ht, by linarith⟩

omit [MeasurableSpace M] [BorelSpace M] in
/-- A path with ends in the components of frames which rest at both ends is one in the first
frame after multiplication by the root of the ratio of the volumes. -/
theorem IsEndPath.rootDensity_smul_ends {F : ℝ → OrientedFrame o}
    (hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b) {r₀ r₁ : ℝ}
    (hl : ∀ t, t ≤ r₀ → F t = e) (hr : ∀ t, r₁ ≤ t → F t = e')
    (h : IsEndPath e α γ L) (hα : IsConnection α) (hγ : IsConnection γ) :
    IsEndPath e α (fun a x => rootDensity e e' x • γ a x)
      fun t a x => rootDensity e (F t) x • L t a x := by
  simpa [rootDensity_self] using IsEndPath.rootDensity_smul_rests hF hl hr h hα hγ

/-- **A path with ends in the components of the moving frame is one in the first frame** after
multiplication by the root of the ratio of the volumes. -/
theorem IsEndPath.rootDensity_smul (H : Homotopy P π P' π') (h : IsEndPath e α γ L)
    (hα : IsConnection α) (hγ : IsConnection γ) :
    IsEndPath e α (fun a x => rootDensity e e' x • γ a x)
      fun t a x => rootDensity e (H.frame t) x • L t a x :=
  IsEndPath.rootDensity_smul_ends H.smooth_frame H.frame_left H.frame_right h
    hα hγ

variable [T2Space M]

/-- **A path with ends in frames which rest at two frames is a piece at either end in every
order**, with one rate. -/
theorem exists_isDecayingPiece_rests {F : ℝ → OrientedFrame o}
    (hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b) {e₀ e₁ : OrientedFrame o}
    {r₀ r₁ : ℝ} (hl : ∀ t, t ≤ r₀ → F t = e₀) (hr : ∀ t, r₁ ≤ t → F t = e₁)
    (h : IsEndPath e α γ L) (hα : IsConnection α) (hγ : IsConnection γ) :
    ∃ δ > 0, ∀ n, ∃ (C : ℝ) (d : ℝ → Completion (PairFields e)),
      IsDecayingPiece
        (fun s => (solvableOperator_extendedHessianEnd isConnection_trivial).embed n
          (frameFields e (F s) (formField (F s) (L s) (h.1 s)))) d
        ((solvableOperator_extendedHessianEnd isConnection_trivial).embed n
          (frameFields e e₁ (formField e₁ γ hγ))) C δ ∧
      IsDecayingPiece
        (fun s => (solvableOperator_extendedHessianEnd isConnection_trivial).embed n
          (frameFields e (F (-s)) (formField (F (-s)) (L (-s)) (h.1 (-s)))))
        (fun s => -d (-s))
        ((solvableOperator_extendedHessianEnd isConnection_trivial).embed n
          (frameFields e e₀ (formField e₀ α hα))) C δ := by
  obtain ⟨h1, h2, h3, h4⟩ := IsEndPath.rootDensity_smul_rests hF hl hr h hα hγ
  obtain ⟨δ, hδ, hC⟩ := exists_isDecayingPiece_of_ends h1 h2 h3 h4
    (isConnection_rootDensity_smul e₀ hα) (isConnection_rootDensity_smul e₁ hγ) (β := 0)
    isConnection_trivial (by simpa using isConnection_rootDensity_smul (e := e) e₀ hα)
    (by simpa using isConnection_rootDensity_smul (e := e) e₁ hγ)
  refine ⟨δ, hδ, fun n => ?_⟩
  obtain ⟨C, d, hC⟩ := hC n
  exact ⟨C, d, by simpa only [sub_zero, frameFields_formField] using hC⟩

/-- **A path with ends in the moving frame is a piece at either end in every order**, with one
rate. -/
theorem exists_isDecayingPiece_moving (H : Homotopy P π P' π') (h : IsEndPath e α γ L)
    (hα : IsConnection α) (hγ : IsConnection γ) :
    ∃ δ > 0, ∀ n, ∃ (C : ℝ) (d : ℝ → Completion (PairFields e)),
      IsDecayingPiece
        (fun s => (solvableOperator_extendedHessianEnd isConnection_trivial).embed n
          (frameFields e (H.frame s) (formField (H.frame s) (L s) (h.1 s)))) d
        ((solvableOperator_extendedHessianEnd isConnection_trivial).embed n
          (frameFields e e' (formField e' γ hγ))) C δ ∧
      IsDecayingPiece
        (fun s => (solvableOperator_extendedHessianEnd isConnection_trivial).embed n
          (frameFields e (H.frame (-s)) (formField (H.frame (-s)) (L (-s)) (h.1 (-s)))))
        (fun s => -d (-s))
        ((solvableOperator_extendedHessianEnd isConnection_trivial).embed n (formField e α hα))
        C δ := by
  obtain ⟨δ, hδ, hC⟩ :=
    exists_isDecayingPiece_rests H.smooth_frame H.frame_left H.frame_right h hα hγ
  refine ⟨δ, hδ, fun n => ?_⟩
  obtain ⟨C, d, hp, hp'⟩ := hC n
  exact ⟨C, d, hp, by simpa only [frameFields_self] using hp'⟩

end FarTopology.InstantonClosed

end
