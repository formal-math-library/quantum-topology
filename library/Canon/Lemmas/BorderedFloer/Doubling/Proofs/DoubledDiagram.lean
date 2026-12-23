/-
The doubled diagram of a bordered diagram on the double of a split manifold.
-/
import Canon.Bordism.Basic
import Canon.Lemmas.BorderedFloer.Doubling.Proofs.Closure
import Canon.Lemmas.BorderedFloer.Doubling.Proofs.MirrorPiece
import Canon.Lemmas.BorderedFloer.Doubling.SmoothDouble
import Canon.Manifold.Double

/-!
# The doubled diagram

A manifold split by the surface of a bordered diagram is a fundamental domain of an involution of a
closed manifold, of which the double of the diagram is a Heegaard diagram.

## Main result

* `BorderedFloer.Gluing.IsCutPiece.exists_doubledDiagram`.
-/

open scoped Manifold ContDiff Topology
open Set Metric Function Published3.ConjugateSurface BorderedFloer.PointedMatchedCircle
  BorderedFloer.Gluing

noncomputable section

namespace BorderedFloer.Doubling

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

variable {k : ℕ} {W : PointedMatchedCircle k}

section

variable {H₁ : AnalyticBorderedDiagram W.reverse} {H₂ : AnalyticBorderedDiagram W}
  {M : Type*} [TopologicalSpace M] {e₁ : H₁.Surface → M} {e₂ : H₂.Surface → M} {bd : ℝ → M}
  {a₁ a₂ : ℝ → ℝ} {θ : GluedSurface H₁ H₂ → M}

/-- A curve off the chart at the puncture misses the discs of the neck. -/
theorem notMem_neck {m : ℕ} {Z : PointedMatchedCircle m} {H : AnalyticBorderedDiagram Z}
    {x : H.Surface} (hx : x ∉ H.endChart.source) : x ∉ H.endChart.symm '' ball 0 (1 / 2) :=
  notMem_disc _ hx (ball_subset_ball (by norm_num))

omit [TopologicalSpace M] in
/-- The α-curves without the puncture. -/
theorem image_alphaSet_sdiff {m : ℕ} {Z : PointedMatchedCircle m} (H : AnalyticBorderedDiagram Z)
    (e : H.Surface → M) : e '' (H.alphaSet \ {H.puncture}) =
      (⋃ i, e '' range (H.alpha i)) ∪ ⋃ i, e '' (range (H.arc i) \ {H.puncture}) := by
  have hp : H.puncture ∉ ⋃ i, range (H.alpha i) := fun h => by
    obtain ⟨i, s, hs⟩ := mem_iUnion.1 h
    exact alpha_notMem H i s (hs ▸ H.endChart_spec.1)
  rw [AnalyticBorderedDiagram.alphaSet, union_assoc, union_sdiff_left, union_sdiff_distrib,
    sdiff_singleton_eq_self hp, iUnion_sdiff, image_union, image_iUnion, image_iUnion]

/-- The upper circles of the glued diagram in the space. -/
theorem image_upperCircles (h : IsGluedEmbedding H₁ H₂ e₁ e₂ bd a₁ a₂ θ) :
    θ '' Manifold3.circleSet (upperCircle H₁ H₂) = e₁ '' H₁.betaSet ∪ e₂ '' H₂.betaSet := by
  simp only [Manifold3.circleSet, AnalyticBorderedDiagram.betaSet, iUnion_sum, image_union,
    image_iUnion, ← range_comp]
  exact congrArg₂ _
    (iUnion_congr fun j => congrArg range (funext fun s =>
      h.apply_left _ (notMem_neck (beta_notMem H₁ j s))))
    (iUnion_congr fun j => congrArg range (funext fun s =>
      h.apply_right _ (notMem_neck (beta_notMem H₂ j s))))

/-- The lower circles of the glued diagram in the space. -/
theorem image_lowerCircles (h : IsGluedEmbedding H₁ H₂ e₁ e₂ bd a₁ a₂ θ)
    (ha₁ : AnalyticBorderedDiagram.IsTurn H₁.angle a₁)
    (ha₂ : AnalyticBorderedDiagram.IsTurn H₂.angle a₂) :
    θ '' Manifold3.circleSet (lowerCircle H₁ H₂) = e₁ '' (H₁.alphaSet \ {H₁.puncture}) ∪
      e₂ '' (H₂.alphaSet \ {H₂.puncture}) ∪ bd '' range (middle (k := k)) := by
  have hmid : bd '' range (middle (k := k)) =
      ⋃ i, bd '' (middle '' {q | W.reverse.matching q = i}) := by
    rw [← image_iUnion, ← image_iUnion, ← image_univ]
    refine congrArg (fun A => bd '' (middle '' A)) (eq_univ_of_forall fun q => ?_).symm
    exact mem_iUnion.2 ⟨_, rfl⟩
  have h1 : ∀ i, θ '' range (left H₁ H₂ ∘ H₁.alpha i) = e₁ '' range (H₁.alpha i) := fun i => by
    rw [← range_comp, ← range_comp]
    exact congrArg range (funext fun s => h.apply_left _ (notMem_neck (alpha_notMem H₁ i s)))
  have h2 : ∀ i, θ '' range (right H₁ H₂ ∘ H₂.alpha i) = e₂ '' range (H₂.alpha i) := fun i => by
    rw [← range_comp, ← range_comp]
    exact congrArg range (funext fun s => h.apply_right _ (notMem_neck (alpha_notMem H₂ i s)))
  simp only [Manifold3.circleSet, iUnion_sum, image_union, image_iUnion, lowerCircle, Sum.elim_inl,
    Sum.elim_inr, h1, h2, range_gluedArcCircle, h.image_gluedArc ha₁ ha₂, iUnion_union_distrib,
    image_alphaSet_sdiff, ← hmid]
  ac_rfl

end

variable {H : AnalyticBorderedDiagram W} {Y : Type} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanHalfSpace 3) Y] [IsManifold (𝓡∂ 3) ∞ Y]
  {o : Manifold.Orientation (𝓡∂ 3) Y} {φ : W.Surface → Y} {e : H.Surface → Y} {Hα Hβ : Set Y}
  {turn : ℝ → ℝ}

/-- **The double of a splitting.**  A manifold split by the surface of a diagram is a fundamental
domain of an orientation reversing involution `s` of a closed manifold `M`, its double.  The double
of the diagram, in which each arc is closed up by its mirror image, is a Heegaard diagram of `M`,
whose halves `s` keeps and which cut the given bodies out of the fundamental domain. -/
theorem _root_.BorderedFloer.Gluing.IsCutPiece.exists_doubledDiagram {κ μ : E2 → W.Surface}
    {ed : Fin (2 * k) × Bool → ℝ → E2} (hκ : IsOutsideDisc W κ ed) (hμ : IsMarkedDisc W μ)
    (hP : IsCutPiece H o φ κ μ ed e Hα Hβ turn) :
    ∃ (M : BordismB.ClosedOrientedManifold 3) (s : M.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M.carrier)
      (j : Y → M.carrier) (double : Set H.Surface → Set M.carrier) (A B : Set M.carrier)
      (α β : Fin (2 * H.genus) → Circle → M.carrier),
      Involutive s ∧ Manifold.IsDouble o M.orientation j (s ∘ j) ∧
      (∀ C, double C = closure (j '' (e '' (C \ {H.puncture}))) ∪
        s '' closure (j '' (e '' (C \ {H.puncture})))) ∧
      Manifold3.IsPointedHeegaardDiagram (2 * H.genus) 1 A B α β
        (fun _ => j (φ (Surface.markedCircle W 0))) ∧ s '' A = A ∧ s '' B = B ∧
      A ∩ B = double univ ∧ Manifold3.circleSet α = double H.alphaSet ∧
      Manifold3.circleSet β = double H.betaSet ∧ j ⁻¹' A = Hα ∧ j ⁻¹' B = Hβ := by
  have hY := hP.isPiece.bordered
  have := hY.compactSpace
  obtain ⟨M, _, _, _, _, _, oM, s, j, hs, hsr, hj, hcov, hij, hsm, hpo⟩ :=
    exists_involutive_double Y o
  obtain ⟨c, hc⟩ := conj_homeomorph W
  -- the boundary is fixed
  have hbd : ∀ x, (𝓡∂ 3).IsBoundaryPoint (φ x) := fun x =>
    hY.isEmbedding_boundary.2.le (mem_range_self x)
  have hfix : ∀ x, s (j (φ x)) = j (φ x) := fun x => ((hij _ _).2 ⟨rfl, hbd x⟩).symm
  have hrev : o.Reverses oM (s ∘ j) := fun a => (hsr (j a)).comp (hpo a)
    (s.contMDiff.mdifferentiableAt (by simp)) (hsm.mdifferentiableAt (by simp))
  have hsj : Topology.IsEmbedding (s ∘ j) := s.toHomeomorph.isEmbedding.comp hj
  obtain ⟨θ, hθ, hint, hD⟩ := (hP.mirror hc).exists_gluedEmbedding hP hκ hμ hsj hj
    ((union_comm _ _).trans hcov) fun a b => by
      rw [comp_apply, eq_comm, hij]
      constructor
      · rintro ⟨rfl, hb⟩
        obtain ⟨x, rfl⟩ := hY.isEmbedding_boundary.2.ge hb
        exact ⟨x, by simp [← hc], rfl⟩
      · rintro ⟨x, rfl, rfl⟩
        exact ⟨by simp [← hc], hbd x⟩
  -- the two bodies are exchanged with themselves
  have hss : ∀ C : Set Y, s '' ((s ∘ j) '' C ∪ j '' C) = (s ∘ j) '' C ∪ j '' C := fun C => by
    rw [image_union, image_comp s j, ← image_comp s s, hs.comp_self, image_id, union_comm]
  -- the doubled surface and its curves
  have hjc : Topology.IsClosedEmbedding j := ⟨hj, (isCompact_range hj.continuous).isClosed⟩
  have hend : ∀ T : Set ℝ, (fun τ => (s ∘ j) ((φ ∘ c.symm) (Surface.markedCircle W.reverse τ))) ''
      ((fun τ => 1 - τ) '' T) = j '' (φ '' (Surface.markedCircle W '' T)) := fun T => by
    simp only [image_image]
    refine image_congr fun τ _ => (hfix _).trans (congrArg (j ∘ φ) (c.symm_apply_eq.2 ?_))
    rw [hc, conj_markedCircle]
  have hdouble : ∀ {C : Set H.Surface} {T : Set ℝ},
      closure (e '' (C \ {H.puncture})) =
        e '' (C \ {H.puncture}) ∪ φ '' (Surface.markedCircle W '' T) →
      (s ∘ j) '' (e '' (C \ {H.puncture})) ∪ j '' (e '' (C \ {H.puncture})) ∪
          j '' (φ '' (Surface.markedCircle W '' T)) =
        closure (j '' (e '' (C \ {H.puncture}))) ∪
          s '' closure (j '' (e '' (C \ {H.puncture}))) := fun {C T} hCT => by
    have hf : s '' (j '' (φ '' (Surface.markedCircle W '' T))) =
        j '' (φ '' (Surface.markedCircle W '' T)) := by
      simp only [image_image, hfix]
    rw [hjc.closure_image_eq, hCT, image_union, image_union, hf, image_comp,
      union_union_union_comm, union_self, union_comm (s '' _)]
  have hflip : (fun τ : ℝ => 1 - τ) '' Icc (0 : ℝ) 1 = Icc 0 1 := by
    rw [image_const_sub_Icc, sub_self, sub_zero]
  have hmid : (fun τ : ℝ => 1 - τ) '' range (middle (k := k)) = range (middle (k := k)) := by
    rw [← range_comp, ← Fin.revPerm.surjective.range_comp]
    exact congrArg range (funext fun q => (middle_rev q.rev).symm.trans (by simp))
  have hα : θ '' Manifold3.circleSet (lowerCircle H.mirror H) =
      closure (j '' (e '' (H.alphaSet \ {H.puncture}))) ∪
        s '' closure (j '' (e '' (H.alphaSet \ {H.puncture}))) := by
    rw [← hdouble hP.isPiece.closure_alphaSet, ← hend, hmid]
    refine (image_lowerCircles hθ (isTurn_mirror hP.isPiece.isTurn) hP.isPiece.isTurn).trans ?_
    rw [image_comp j e]
    exact congrArg (· ∪ _ ∪ _) (image_comp (s ∘ j) e (H.alphaSet \ {H.puncture}))
  have hβ : θ '' Manifold3.circleSet (upperCircle H.mirror H) =
      closure (j '' (e '' (H.betaSet \ {H.puncture}))) ∪
        s '' closure (j '' (e '' (H.betaSet \ {H.puncture}))) := by
    rw [hjc.closure_image_eq, hP.isPiece.closure_betaSet, union_comm, ← image_comp s j]
    refine (image_upperCircles hθ).trans ?_
    rw [image_comp j e]
    exact congrArg (· ∪ _) (image_comp (s ∘ j) e H.betaSet)
  have hS : range θ = closure (j '' (e '' (univ \ {H.puncture}))) ∪
      s '' closure (j '' (e '' (univ \ {H.puncture}))) := by
    have hcl := hP.isPiece.closure_surface
    rw [compl_eq_univ_sdiff, ← image_markedCircle] at hcl
    rw [← hdouble hcl, ← hend, hflip]
    refine hθ.range_eq.trans ?_
    rw [image_comp j e, compl_eq_univ_sdiff (s := {H.puncture})]
    exact congrArg (· ∪ _ ∪ _) ((congrArg _ (compl_eq_univ_sdiff _)).trans
      (image_comp (s ∘ j) e (univ \ {H.puncture})))
  have hw : θ (gluedBasepoint H.mirror H) = j (φ (Surface.markedCircle W 0)) := by
    have h := hθ.apply_neck (1 / 4) ⟨le_rfl, by norm_num⟩ 0 ⟨le_rfl, zero_le_one⟩
    have ht := isTurn_mirror hP.isPiece.isTurn
    have ht' := hP.isPiece.isTurn
    rw [neckTurn_zero ⟨ht.2.2.1, ht.2.2.2.1⟩ ⟨ht'.2.2.1, ht'.2.2.2.1⟩, if_pos rfl] at h
    refine h.trans ((hfix _).trans (congrArg (j ∘ φ) (c.symm_apply_eq.2 ?_)))
    rw [hc, conj_markedCircle, sub_zero, markedCircle_one]
  have hD' : ∀ n (hn : n = H.mirror.genus + H.genus), Manifold3.IsPointedHeegaardDiagram n 1
      ((s ∘ j) '' Hα ∪ j '' Hα) ((s ∘ j) '' Hβ ∪ j '' Hβ)
      (fun i => θ ∘ lowerCircle H.mirror H (lowerIndex H.mirror H (Fin.cast hn i)))
      (fun i => θ ∘ upperCircle H.mirror H (upperIndex H.mirror H (Fin.cast hn i)))
      fun _ => j (φ (Surface.markedCircle W 0)) := by
    rintro _ rfl
    rw [← hw]
    exact hD
  have hcs : ∀ {ι : Type} (σ : Fin (2 * H.genus) ≃ ι) (γ : ι → Circle → GluedSurface H.mirror H),
      Manifold3.circleSet (fun i => θ ∘ γ (σ i)) = θ '' Manifold3.circleSet γ := fun σ γ => by
    refine (σ.surjective.iUnion_comp fun i => range (θ ∘ γ i)).trans ?_
    exact (iUnion_congr fun i => range_comp θ (γ i)).trans image_iUnion.symm
  -- the bodies in the fundamental domain
  have hpre : ∀ C : Set Y, j ⁻¹' ((s ∘ j) '' C ∪ j '' C) = C := fun C => by
    rw [preimage_union, preimage_image_eq _ hj.injective, union_eq_right]
    rintro x ⟨y, hy, hyx⟩
    exact ((hij _ _).1 hyx.symm).1 ▸ hy
  refine ⟨{ carrier := M, orientation := oM }, s, j,
    fun C => closure (j '' (e '' (C \ {H.puncture}))) ∪
      s '' closure (j '' (e '' (C \ {H.puncture}))), _, _,
    fun i => θ ∘ lowerCircle H.mirror H (lowerIndex H.mirror H (i.cast (two_mul _))),
    fun i => θ ∘ upperCircle H.mirror H (upperIndex H.mirror H (i.cast (two_mul _))),
    hs, ⟨⟨hjc, ⟨hsj, (isCompact_range hsj.continuous).isClosed⟩, hcov, hij⟩, hpo, hrev⟩,
    fun _ => rfl, ?_, hss Hα, hss Hβ, hint.symm.trans hS,
    (hcs ((finCongr (two_mul _)).trans (lowerIndex H.mirror H)) _).trans hα,
    (hcs ((finCongr (two_mul _)).trans (upperIndex H.mirror H)) _).trans hβ, hpre Hα, hpre Hβ⟩
  exact hD' _ (two_mul _)

end BorderedFloer.Doubling
