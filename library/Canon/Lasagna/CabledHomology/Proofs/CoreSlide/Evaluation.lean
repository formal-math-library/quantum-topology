/-
Standard fillings in the skein lasagna module.
-/
import Canon.Lemmas.Lasagna.Renumber
import Canon.Lemmas.Lasagna.TwoHandle.InnerBall
import Canon.Lemmas.Lasagna.UnitBall.BallCongr

/-!
# Evaluation of standard fillings

A standard filling is its diagram inserted into the ball of a filling by cores of the same radius,
so its class is that of the cores with the value of the diagram as label.

## Main results

* `Lasagna.HandleChart.IsStandard.mk_eq`: the class of a standard filling.
-/

open scoped Manifold ContDiff
open Metric Set

noncomputable section

namespace Lasagna.HandleChart

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] [T2Space W] {o : Manifold.Orientation (𝓡∂ 4) W}
  {g : EuclideanSpace ℝ (Fin 4) → W} {η : Fin m → ℂ × ℂ → W} {H : HandleChart o g η T}
  {k : (Fin m → ℕ) × (Fin m → ℕ)} {r : ℝ} {R : Type} [CommRing R] {N : ℕ} {A : Theory.{0} R N}

/-- **The class of a standard filling.**  It is the class of the cores, their ball labelled by the
value of the diagram. -/
theorem IsStandard.mk_eq {n : ℕ} {Ls : Fin n → SphereLink} {D : Diagram Ls (cable T k)}
    {G : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls} (hG : H.IsStandard r D G) (h : IsHandleMaps o T g η)
    {C : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) fun _ : Fin 1 => cable T k}
    (hC : H.IsCores r C) (d : Fin n → ℤ × ℤ) (v : ∀ j, A.space (Ls j) (d j)) :
    (SkeinModule.mk ⟨n, Ls, G, d, v⟩ : SkeinModule A o _) =
      SkeinModule.mk ⟨1, fun _ => cable T k, C, fun _ => D.surface.degree N d,
        fun _ => A.evaluate D d v⟩ := by
  obtain ⟨b, hb⟩ := h.exists_innerBall hG.1
  obtain ⟨-, hGb, hGc, hGf, hGn⟩ := hG
  obtain ⟨-, hCb, hCc, hCf, hCn⟩ := hC
  let _ := sumOrder (Fin n) (Fin 0)
  let _ := optionOrder (Fin 0)
  obtain ⟨F, hFb, hFS⟩ := G.exists_reindex (L' := Sum.elim Ls (Fin.elim0 : Fin 0 → SphereLink))
    (Equiv.sumEmpty (Fin n) (Fin 0)) fun i => by
      rcases i with i | i
      · rfl
      · exact i.elim0
  let e : Option (Fin 0) ≃ Fin 1 := Equiv.ofUnique _ _
  obtain ⟨F₂, hF₂b, hF₂S⟩ :=
    C.exists_reindex (L' := fun i : Option (Fin 0) => i.elim (cable T k) Fin.elim0) e fun i => by
      rcases i with - | i
      · rfl
      · exact i.elim0
  have hball : ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (F₂.ball none).toFun p = g (r • p) := fun p hp => by
    rw [hF₂b, show e none = 0 from Subsingleton.elim _ _]
    exact hCb p hp
  have hD : ∀ j, ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (D.ball j).toFun p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun j p hp =>
    ball_subset_closedBall (D.image_subset' j (mem_image_of_mem _ hp))
  have hmd : ∀ v : TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4)),
      v.proj ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 →
        tangentMap (𝓡 4) (𝓡∂ 4) (fun x => g (r • x)) v =
          tangentMap (𝓡 4) (𝓡∂ 4) (F₂.ball none).toFun v := fun v hv => by
    rw [← hb]
    exact tangentMap_eq_of_eqOn_closedBall (fun p hp => (congrFun hb p).trans (hball p hp).symm)
      hv (b.mdifferentiableAt_toFun hv) ((F₂.ball none).mdifferentiableAt_toFun hv)
  have hins : IsInsertion D F₂.ball F₂.surface F.ball F.surface := by
    refine ⟨fun j p hp => ?_, fun j => j.elim0, ?_, ?_, ?_⟩
    · rw [hFb, hball _ (hD j p hp)]
      exact hGb j p hp
    · rw [hFS, hF₂S, hGc, hCc]
      exact congrArg _ (image_congr fun p hp => (hball p (D.carrier_subset' hp)).symm)
    · rw [hFS, hF₂S, hGf, hCf]
      exact congrArg _ (image_congr fun q hq => Prod.ext
        (hmd _ (D.carrier_subset' (D.surface.proj_mem_carrier_of_mem_frames hq).1))
        (hmd _ (D.carrier_subset' (D.surface.proj_mem_carrier_of_mem_frames hq).2)))
    · rw [hFS, hF₂S, hGn, hCn]
      exact congrArg _ (image_congr fun v hv =>
        hmd _ (D.carrier_subset' (D.surface.proj_mem_carrier_of_mem_normal hv)))
  have hrel := (Submodule.Quotient.eq (skeinRelations A o _)).2 (Submodule.subset_span (Or.inr
    ⟨n, 0, Ls, Fin.elim0, cable T k, D, F₂, F, d, Fin.elim0, v, fun j => j.elim0, hins, rfl⟩))
  exact (SkeinModule.mk_eq_mk_ofFilling ⟨n, Ls, G, d, v⟩ F (Equiv.sumEmpty (Fin n) (Fin 0)).symm
    (fun a b hab => Sum.Lex.inl_lt_inl_iff.2 hab) (fun _ => rfl) (fun i p _ => by rw [hFb]; rfl) hFS _ _ (fun _ => rfl)
    fun _ => HEq.rfl).trans (hrel.trans (SkeinModule.mk_eq_mk_ofFilling
      ⟨1, fun _ => cable T k, C, fun _ => D.surface.degree N d, fun _ => A.evaluate D d v⟩ F₂ e.symm
      (fun a b hab => absurd (Subsingleton.elim a b) hab.ne)
      (fun i => by rw [show e.symm i = none from Subsingleton.elim _ _]; rfl)
      (fun i p _ => by rw [hF₂b, e.apply_symm_apply]) hF₂S _ _
      (fun i => by rw [show e.symm i = none from Subsingleton.elim _ _]; rfl)
      fun i => by rw [show e.symm i = none from Subsingleton.elim _ _]; exact HEq.rfl).symm)

end Lasagna.HandleChart

end
