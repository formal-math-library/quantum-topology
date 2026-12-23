/-
The seam of the graphs of a gluing.
-/
import Canon.Bridge.Proofs.CGP.State.Cylinder.Reading
import Canon.Bridge.Proofs.CGP.State.Gluing.Data
import Canon.Bridge.Proofs.CGP.State.Seam
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.DisjointUnion

/-!
# The graphs of a gluing at the seam

At a point of the seam the covering graph has minus the vector of the marked point, pushed along
the bicollar, as band vector up to a positive factor, and such a vector is drawn in the glued
figure.

## Main results

* `CGP.DecoratedCobordism.GluedGraphs.band_seam`: the band of the covering graph.
* `CGP.DecoratedCobordism.GluedGraphs.isDrawnAt_seam`: it is drawn.
-/

open scoped Manifold ContDiff Topology
open BordismB QuantumGroup UnrolledSl2 Set

noncomputable section

namespace CGP.DecoratedCobordism.GluedGraphs

private abbrev E₂ := EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)
private abbrev E₃ := EuclideanSpace ℝ (Fin (2 + 1))

attribute [local instance] Bridge.weightRibbon

variable {r : ℕ} [NeZero r] [r.AtLeastTwo] {S S' S'' : DecoratedSurface r}
  {M₁ : DecoratedCobordism S S'}
  {M₂ : DecoratedCobordism S' S''} {X : DecoratedCobordism S S''}
  {j₁ : M₁.toBordismB.carrier → X.toBordismB.carrier}
  {j₂ : M₂.toBordismB.carrier → X.toBordismB.carrier}
  {G₁ : Canon.EmbeddedRibbonGraph (Canon.UnrolledWeightModule r)
    (Canon.CouponColour (Canon.UnrolledWeightModule r)) (Canon.collarModel 2)
    M₁.toBordismB.toOther.carrier}
  {G₂ : Canon.EmbeddedRibbonGraph (Canon.UnrolledWeightModule r)
    (Canon.CouponColour (Canon.UnrolledWeightModule r)) (Canon.collarModel 2)
    M₂.toBordismB.toOther.carrier}
  {GX G : Canon.EmbeddedRibbonGraph (Canon.UnrolledWeightModule r)
    (Canon.CouponColour (Canon.UnrolledWeightModule r)) (Canon.collarModel 2)
    X.toBordismB.toOther.carrier}
  (h : GluedGraphs M₁ M₂ X j₁ j₂ G₁ G₂ GX G)
include h

/-- The bicollar at the seam is the outgoing end of the first piece. -/
theorem bicollar_seam (y : S'.surface.carrier) :
    bicollar M₁.toBordismB M₂.toBordismB j₁ j₂ (0, y) = j₁ (M₁.toBordismB.outEnd y) :=
  h.gluing.bicollar_zero y

/-- **The band of the covering graph at the seam.** -/
theorem band_seam {e : G.Strand} {t : ℝ} (ht : t ∈ G.domain e)
    {p : Fin (Nat.card S'.marks)}
    (hx : G.curve e t =
      X.toBordismB.toOtherDiffeomorph (j₁ (M₁.toBordismB.outEnd (S'.mark p).pt))) :
    ∃ α : ℝ, 0 < α ∧ ((G.band e t).2 : E₂) = α • (show E₂ from
      mfderiv (𝓡∂ (2 + 1)) (Canon.collarModel 2) X.toBordismB.toOtherDiffeomorph
        (bicollar M₁.toBordismB M₂.toBordismB j₁ j₂ (0, (S'.mark p).pt))
        (mfderiv (𝓡 2) (𝓡∂ (2 + 1))
          (fun y => bicollar M₁.toBordismB M₂.toBordismB j₁ j₂ (0, y)) (S'.mark p).pt
          (-(S'.mark p).vec))) := by
  have P := h.pieces
  set β₀ := fun y => bicollar M₁.toBordismB M₂.toBordismB j₁ j₂ (0, y)
  have hi₁ : BordismB.IsGluing.otherLeft M₁.toBordismB X.toBordismB j₁ ∘
      M₁.toBordismB.toOther.outFace = X.toBordismB.toOtherDiffeomorph ∘ β₀ := funext fun y => by
    show BordismB.IsGluing.otherLeft M₁.toBordismB X.toBordismB j₁
      (M₁.toBordismB.toOther.outFace y) = _
    rw [M₁.toOther_outFace, otherLeft_apply]
    exact congrArg _ (h.bicollar_seam y).symm
  have hβ₀ : MDifferentiableAt (𝓡 2) (𝓡∂ (2 + 1)) β₀ (S'.mark p).pt :=
    MDifferentiableAt.comp (S'.mark p).pt (f := fun y => ((0 : ℝ), y))
      ((h.gluing.isLocalDiffeomorphAt_bicollar _).mdifferentiableAt (by simp))
      (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
  have hpush : ∀ (f : S'.surface.carrier → X.toBordismB.toOther.carrier),
      f = X.toBordismB.toOtherDiffeomorph ∘ β₀ → ∀ α : ℝ,
      α • (show E₂ from Canon.differential (𝓡 2) (Canon.collarModel 2) f (S'.mark p).pt
        (S'.toOther.strandVector p)) = α • (show E₂ from
      mfderiv (𝓡∂ (2 + 1)) (Canon.collarModel 2) X.toBordismB.toOtherDiffeomorph
        (β₀ (S'.mark p).pt) (mfderiv (𝓡 2) (𝓡∂ (2 + 1)) β₀ (S'.mark p).pt (-(S'.mark p).vec))) := by
    rintro _ rfl α
    refine congrArg (α • ·) ?_
    rw [S'.strandVector_toOther]
    exact DFunLike.congr_fun (mfderiv_comp _ (X.toBordismB.toOtherDiffeomorph.mdifferentiable
      (by simp) _) hβ₀) _
  have hid : ∀ (v : E₂), (Canon.differential (Canon.collarModel 2) (Canon.collarModel 2) id
      (G.curve e t) v : E₂) = v := fun v => by
    rw [Canon.differential, mfderiv_id]
    rfl
  have hmem : _ ∈ G.strandsAlong (Canon.collarModel 2) id univ :=
    ⟨e, t, ht, mem_univ _, rfl⟩
  rw [h.strands] at hmem
  rcases hmem with ⟨e₁, t₁, ht₁, -, heq⟩ | ⟨e₁, t₁, ht₁, -, heq⟩
  all_goals
    have hband := congrArg (fun q => q.2.1) heq
    dsimp only at hband
    have hx₁ := congrArg Bundle.TotalSpace.proj hband
    have hb : ((G.band e t).2 : E₂) = _ :=
      (hid _).symm.trans (congrArg (fun q : TangentBundle (Canon.collarModel 2)
        X.toBordismB.toOther.carrier => (q.2 : E₂)) hband)
    dsimp only at hx₁
    change G.curve e t = _ at hx₁
    rw [hx] at hx₁
  · have hc : G₁.curve e₁ t₁ = M₁.toBordismB.toOther.outFace (S'.toOther.point p).proj := by
      refine P.injective_left (hx₁.symm.trans ?_)
      show X.toBordismB.toOtherDiffeomorph _ = BordismB.IsGluing.otherLeft _ _ _
        (M₁.toBordismB.toOther.outFace (S'.mark p).pt)
      rw [M₁.toOther_outFace, otherLeft_apply]
    obtain ⟨ε, hε⟩ := h.marked₁
    obtain ⟨α, hα, hband₁⟩ := (exists_band_of_isMarkedEnd G₁ ε hε ht₁).2 p hc
    refine ⟨α, hα, ?_⟩
    rw [← hpush _ hi₁ α, hb, hc, hband₁]
    refine (map_smul _ _ _).trans (congrArg (α • ·) ?_)
    exact (DFunLike.congr_fun (mfderiv_comp (S'.mark p).pt
      (P.smooth_left.mdifferentiable (by simp) _)
      (M₁.toBordismB.toOther.contMDiff_outFace.mdifferentiable (by simp) _)) _).symm
  · have hc : G₂.curve e₁ t₁ = M₂.toBordismB.toOther.inFace (S'.toOther.point p).proj := by
      refine P.injective_right (hx₁.symm.trans ?_)
      show X.toBordismB.toOtherDiffeomorph _ = BordismB.IsGluing.otherRight _ _ _
        (M₂.toBordismB.toOther.inFace (S'.mark p).pt)
      rw [← P.middle, M₁.toOther_outFace, otherLeft_apply]
    obtain ⟨ε, hε⟩ := h.marked₂
    obtain ⟨α, hα, hband₁⟩ := (exists_band_of_isMarkedEnd G₂ ε hε ht₁).1 p hc
    refine ⟨α, hα, ?_⟩
    have hi₂ : BordismB.IsGluing.otherRight M₂.toBordismB X.toBordismB j₂ ∘
        M₂.toBordismB.toOther.inFace = X.toBordismB.toOtherDiffeomorph ∘ β₀ :=
      (funext fun y => (P.middle y).symm).trans hi₁
    rw [← hpush _ hi₂ α, hb, hc, hband₁]
    refine (map_smul _ _ _).trans (congrArg (α • ·) ?_)
    exact (DFunLike.congr_fun (mfderiv_comp (S'.mark p).pt
      (P.smooth_right.mdifferentiable (by simp) _)
      (M₂.toBordismB.toOther.contMDiff_inFace.mdifferentiable (by simp) _)) _).symm

/-- **The pushed vector is drawn at the seam.** -/
theorem isDrawnAt_seam {c : Canon.UnrolledWeightModule r} {v b : E₂} {p : Fin (Nat.card S'.marks)}
    (hd : X.graph.IsDrawnAt
      (X.toBordismB.toOtherDiffeomorph (j₁ (M₁.toBordismB.outEnd (S'.mark p).pt))) c v b)
    {α : ℝ} (hα : 0 < α) :
    X.graph.IsDrawnAt (X.toBordismB.toOtherDiffeomorph (j₁ (M₁.toBordismB.outEnd (S'.mark p).pt)))
      c v (α • (show E₂ from
      mfderiv (𝓡∂ (2 + 1)) (Canon.collarModel 2) X.toBordismB.toOtherDiffeomorph
        (bicollar M₁.toBordismB M₂.toBordismB j₁ j₂ (0, (S'.mark p).pt))
        (mfderiv (𝓡 2) (𝓡∂ (2 + 1))
          (fun y => bicollar M₁.toBordismB M₂.toBordismB j₁ j₂ (0, y)) (S'.mark p).pt
          (-(S'.mark p).vec)))) := by
  obtain ⟨z, hz, w, k, hk, hx, hc, hv, -, -⟩ := hd
  obtain ⟨hn, ρ, s, hs, a, ha, b', hb', c', hN, rfl⟩ := X.graph.exists_of_mem_figure_fst hz
  set q := X.graph.diagram.strand ρ s
  set T₀ := deriv (X.graph.diagram.strand ρ) s
  have hqx : X.graph.chart hn q =
      bicollar M₁.toBordismB M₂.toBordismB j₁ j₂ (0, (S'.mark p).pt) :=
    (X.toBordismB.toOtherDiffeomorph.injective hx).symm.trans (h.bicollar_seam _).symm
  set u : E₃ := mfderiv (𝓡 2) (𝓡∂ (2 + 1))
    (fun y => bicollar M₁.toBordismB M₂.toBordismB j₁ j₂ (0, y)) (S'.mark p).pt
    (-(S'.mark p).vec)
  set D : (ℝ × ℝ × ℝ) →L[ℝ] E₃ :=
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (X.graph.chart hn) q
  obtain ⟨B, hB⟩ : ∃ B, D B = u := (X.graph.bijective_mfderiv_chart hn hN).surjective u
  obtain ⟨β, hβ, γ, hBe⟩ := exists_framing_at_seam h.gluing
    (fun _ hz => (h.points.ge (Or.inl hz)).1) (S'.mark_mem p) hn hN hqx hB hs rfl
  refine ⟨_, hz, α • u, k, hk, hx, hc, hv, ?_, ?_⟩
  · rw [← hqx]
    exact (map_smul _ _ _).symm
  · refine ⟨X.graph.chart hn, q, (a * RibbonGraphB.outward (X.graph.diagram.graph.dir ρ)) • T₀,
      α • B, b' • X.graph.diagram.framing ρ s + c' • T₀, rfl,
      ((X.graph.contMDiffOn_chart hn).contMDiffAt
        (X.graph.isOpen_nhd.mem_nhds hN)).mdifferentiableAt (by simp),
      X.graph.preservesAt_chart hn q hN, rfl, ?_, rfl, Or.inr ⟨α * β / b', by positivity,
        (α * γ - α * β / b' * c') / (a * RibbonGraphB.outward (X.graph.diagram.graph.dir ρ)), ?_⟩⟩
    · exact (map_smul D α B).trans (congrArg (α • ·) hB)
    · have ho : RibbonGraphB.outward (X.graph.diagram.graph.dir ρ) ≠ 0 := by
        cases X.graph.diagram.graph.dir ρ <;> simp [RibbonGraphB.outward]
      rw [hBe]
      match_scalars <;> field_simp
      ring

end CGP.DecoratedCobordism.GluedGraphs

end
