/-
Surgery on framed links in open manifolds exists.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedExistence

/-!
# Surgery on framed links in open manifolds

The complement of a framed link, glued to the union of its tubes by the exchange of the two
circles, is a smooth Hausdorff manifold also when the given manifold is not compact, as an interior
piece of a cobordism need not be.

## Main results

* `FiniteTypeFoundations.Cutting.exists_open_gluing`
-/

open Topology Set Function
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations.Cutting

open Canon Canon.TubeGluing
open Canon.UnknotTube (V)

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace V M] [IsManifold (𝓡 3) ∞ M]
  {o : ManifoldOrientation (𝓡 3) M} {ι : Type*} {τ : ι → Circle × ℂ → M}

/-- Every framed link with a component in an oriented 3-manifold without boundary has a result of
surgery. -/
theorem exists_open_gluing [Nonempty ι] (h : IsFramedLinkTubes o τ) :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : T2Space N) (_ : ChartedSpace V N)
      (_ : IsManifold (𝓡 3) ∞ N) (o' : ManifoldOrientation (𝓡 3) N) (σ : ι → Circle × ℂ → N)
      (ψ : M → N), IsFramedSurgeryGluing o o' τ σ ψ := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let b₀ : tubePart h := ⟨τ i₀ (1, 1), mem_iUnion.2 ⟨i₀, _, rfl⟩⟩
  let a₀ : exteriorPart h :=
    ⟨τ i₀ (1, 1), punctured_subset h (tube_mem_punctured one_ne_zero)⟩
  let Φ := gluingMap h a₀ b₀
  let o' := OpenGluing.orientation (Φ := Φ) (preservesOrientationAt_gluingMap h a₀ b₀)
  let σ : ι → Circle × ℂ → OpenGluing Φ := fun i p =>
    OpenGluing.right Φ ⟨τ i p, mem_iUnion.2 ⟨i, p, rfl⟩⟩
  let ψ : M → OpenGluing Φ := fun q =>
    if hq : q ∈ exteriorPart h then OpenGluing.left Φ ⟨q, hq⟩ else OpenGluing.left Φ a₀
  have hψv : ψ ∘ Subtype.val = OpenGluing.left Φ := funext fun a => dif_pos a.2
  have hψd : ∀ q ∈ exteriorPart h, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ ψ q := fun q hq =>
    ((exteriorPart h).isLocalDiffeomorph_val ⟨q, hq⟩).of_comp_right
      (hψv ▸ OpenGluing.isLocalDiffeomorph_left _)
  have hval : ∀ i (p : Circle × ℂ), p.2 ≠ 0 → σ i p = ψ (exchange τ (τ i p)) := fun i p hp => by
    have hm : τ i p ∈ punctured τ := tube_mem_punctured hp
    show OpenGluing.right Φ _ = _
    rw [OpenGluing.right_of_mem (show (⟨τ i p, mem_iUnion.2 ⟨i, p, rfl⟩⟩ : tubePart h) ∈
      Φ.source from hm)]
    rw [show ψ (exchange τ (τ i p)) = OpenGluing.left Φ ⟨_, punctured_subset h (exchange_mem h hm)⟩
      from dif_pos (c := exchange τ (τ i p) ∈ exteriorPart h)
        (punctured_subset h (exchange_mem h hm))]
    exact congrArg _ (Subtype.ext (coe_gluingMap h a₀ b₀ hm))
  have hσinj : ∀ i, Injective (σ i) := fun i p q e =>
    (h.tube i).isOpenEmbedding.injective (congrArg Subtype.val (OpenGluing.right_injective e) :)
  have hσemb : ∀ i, IsOpenEmbedding (σ i) := fun i =>
    OpenGluing.isOpenEmbedding_right.comp
      ((tubePart h).isOpen.isOpenEmbedding_subtypeVal.of_comp
        (f := fun p => (⟨τ i p, mem_iUnion.2 ⟨i, p, rfl⟩⟩ : tubePart h))
        (by exact (h.tube i).isOpenEmbedding))
  have hσd : ∀ i, IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (σ i) := fun i p =>
    (((tubePart h).isLocalDiffeomorph_val ⟨τ i p, mem_iUnion.2 ⟨i, p, rfl⟩⟩).of_comp
      (g := fun p => (⟨τ i p, mem_iUnion.2 ⟨i, p, rfl⟩⟩ : tubePart h))
      (((h.tube i).isOpenEmbedding.continuous).subtype_mk _).continuousAt
      ((h.tube i).isLocalDiffeomorph p)).comp (K := 𝓡 3) (P := OpenGluing Φ)
        (OpenGluing.isLocalDiffeomorph_right _)
  have hcores : ∀ x, x ∈ (⋃ i, coreCircle (σ i)) ↔
      ∀ a, OpenGluing.left Φ a ≠ x := fun x => by
    constructor
    · rintro hx a rfl
      obtain ⟨i, z, hz⟩ := mem_iUnion.1 hx
      obtain ⟨hm, -⟩ := OpenGluing.left_eq_right_iff.1 hz.symm
      exact punctured_subset h hm (mem_iUnion.2 ⟨i, z, rfl⟩)
    · intro hx
      obtain ⟨a, rfl⟩ | ⟨⟨b, hb⟩, hbs, rfl⟩ := OpenGluing.exists_left_or_right x
      · exact absurd rfl (hx a)
      · obtain ⟨i, p, rfl⟩ := mem_iUnion.1 hb
        have hp : p.2 = 0 := not_not.1 fun hp => hbs (tube_mem_punctured hp)
        refine mem_iUnion.2 ⟨i, p.1, ?_⟩
        show OpenGluing.right Φ _ = OpenGluing.right Φ _
        simp [← hp]
  have : T2Space (OpenGluing Φ) := by
    refine OpenGluing.t2Space fun a ha b hb => ?_
    obtain ⟨i, p, hip⟩ := mem_iUnion.1 b.2
    let K : Set M := τ i '' (univ ×ˢ Metric.closedBall 0 1)
    have hK : IsClosed K := ((isCompact_univ.prod (isCompact_closedBall _ _)).image
      (h.tube i).isOpenEmbedding.continuous).isClosed
    have hp : p.2 = 0 := not_not.1 fun hp => hb <| show (b : M) ∈ punctured τ from
      hip ▸ tube_mem_punctured hp
    have haK : (a : M) ∉ K := by
      rintro ⟨x, -, hx⟩
      refine ha (show (a : M) ∈ punctured τ from hx ▸ tube_mem_punctured fun hx0 => ?_)
      exact a.2 (mem_iUnion.2 ⟨i, x.1, by
        show τ i (x.1, 0) = _
        rw [← hx0]; exact hx⟩)
    refine ⟨Subtype.val ⁻¹' Kᶜ, (hK.isOpen_compl.preimage continuous_subtype_val).mem_nhds haK,
      Subtype.val ⁻¹' (τ i '' (univ ×ˢ Metric.ball 0 1)),
      (((h.tube i).isOpenEmbedding.isOpenMap _ (isOpen_univ.prod Metric.isOpen_ball)).preimage
        continuous_subtype_val).mem_nhds ⟨p, ⟨mem_univ _, by simp [hp]⟩, hip⟩, ?_⟩
    rintro x ⟨y, ⟨-, hy⟩, hyx⟩ hx hU
    refine hU ?_
    rw [coe_gluingMap h a₀ b₀ hx, ← hyx, exchange_apply h]
    exact ⟨_, ⟨mem_univ _, by
      rw [Metric.mem_closedBall, dist_zero_right, norm_exchangeCircles_snd]
      exact (mem_ball_zero_iff.1 hy).le⟩, rfl⟩
  refine ⟨OpenGluing Φ, inferInstance, inferInstance, inferInstance, inferInstance, o', σ, ψ,
    { link := h
      newTube_isOpenEmbedding := hσemb
      newTube_isLocalDiffeomorph := hσd
      newTube_disjoint := fun i j hij => Set.disjoint_left.2 ?_
      contMDiffOn := fun q hq => (hψd q hq).contMDiffAt.contMDiffWithinAt
      injOn := fun p hp q hq e => congrArg Subtype.val (OpenGluing.left_injective
        (a₁ := (⟨p, hp⟩ : exteriorPart h)) (a₂ := (⟨q, hq⟩ : exteriorPart h))
        ((dif_pos (c := p ∈ exteriorPart h) hp).symm.trans
          (e.trans (dif_pos (c := q ∈ exteriorPart h) hq))))
      image_compl := ?_
      orientation := fun p hp => ?_
      gluing := fun i z x hx => ?_ }⟩
  · rintro _ ⟨z, rfl⟩ ⟨w, hw⟩
    have e : τ j (w, 0) = τ i (z, 0) := congrArg Subtype.val (OpenGluing.right_injective hw)
    exact Set.disjoint_left.1 (h.disjoint hij) ⟨_, rfl⟩ ⟨_, e⟩
  · ext x
    simp only [mem_compl_iff, hcores, not_forall, not_not, mem_image]
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨⟨q, hq⟩, (congrFun hψv ⟨q, hq⟩).symm⟩
    · rintro ⟨a, rfl⟩
      exact ⟨a, a.2, congrFun hψv a⟩
  · have hp' : p ∈ exteriorPart h := fun hc => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hc
      exact hp i hi
    have h1 := OpenGluing.isOrientationPreserving_left
      (preservesOrientationAt_gluingMap h a₀ b₀) ⟨p, hp'⟩
    exact PreservesOrientationAt.of_comp_right (g := ψ) (o'' := o')
      (f := (Subtype.val : exteriorPart h → M))
      (o.isOrientationPreserving_restrict (exteriorPart h) ⟨p, hp'⟩)
      (PreservesOrientationAt.congr (f := OpenGluing.left Φ)
        (f' := ψ ∘ Subtype.val) h1 (.of_forall fun a => congrFun hψv a))
      ((hψd _ hp').mdifferentiableAt (by simp))
      (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))
  · rw [hval i _ (exchangeCircles_snd_ne_zero hx), exchange_apply h,
      exchangeCircles_exchangeCircles hx]

end FiniteTypeFoundations.Cutting

end
