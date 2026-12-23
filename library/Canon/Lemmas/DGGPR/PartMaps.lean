import Canon.Lemmas.DGGPR.Parts
import Canon.Lemmas.DGGPR.PlainCobordism
import Canon.Lemmas.Manifold.LocalDiffeomorphOfCompLeft

/-!
# Parts of parts of closed decorated cobordisms

## Main results

* `DGGPR.DecoratedCobordism.IsPart.comp`, `DGGPR.DecoratedCobordism.IsPart.of_comp`: parts of
  parts.
* `DGGPR.DecoratedCobordism.IsGluing.exists_refinement`: two decompositions of a closed cobordism
  have a common refinement.
-/

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory BordismB Set TopologicalSpace
open Function hiding Injective

noncomputable section

universe v u

namespace DGGPR

/-- An injective map with injective differentials carries different figures to different ones. -/
theorem BordismFigure.map_injective {K : Type u} [Category.{v} K] {X Y : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] [TopologicalSpace Y]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) Y] {j : X → Y} (hj : Function.Injective j)
    (hd : ∀ x, Function.Injective (mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j x)) :
    Function.Injective (BordismFigure.map (C := K) j) := fun T T' h => by
  refine Prod.ext (image_injective.2 ?_ (congrArg Prod.fst h :))
    (image_injective.2 ?_ (congrArg Prod.snd h :))
  · rintro ⟨x, a, b, c⟩ ⟨y, a', b', c'⟩ hxy
    obtain rfl : x = y := hj (congrArg Sigma.fst hxy)
    have h' := eq_of_heq (Sigma.mk.inj hxy).2
    simp only [Prod.mk.injEq] at h'
    obtain ⟨ha, hb, rfl⟩ := h'
    rw [hd x ha, hd x hb]
  · rintro ⟨w, a⟩ ⟨w', a'⟩ hw
    exact Prod.ext (hj.comp_left (congrArg Prod.fst hw)) (congrArg Prod.snd hw :)

namespace DecoratedCobordism

variable {K : Type u} [Category.{v} K] [MonoidalCategory K] [RigidCategory K]
  {X M N P : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface K)
    DecoratedSurface.empty} {j : M.toBordismB.carrier → X.toBordismB.carrier}
  {i : P.toBordismB.carrier → M.toBordismB.carrier}

/-- A part of a part is a part. -/
theorem IsPart.comp (h : X.IsPart M j) (h' : M.IsPart P i) : X.IsPart P (j ∘ i) where
  isLocalDiffeomorph x := (h'.isLocalDiffeomorph x).comp _ _ (h.isLocalDiffeomorph (i x))
  injective := h.injective.comp h'.injective
  preserves x := Manifold.Orientation.PreservesAt.comp (h.preserves (i x)) (h'.preserves x)
    ((h.isLocalDiffeomorph _).mdifferentiableAt (by simp))
    ((h'.isLocalDiffeomorph x).mdifferentiableAt (by simp))
  figure := by
    rw [range_comp, BordismFigure.part_image h.injective h.figure, h'.figure]
    exact BordismFigure.map_map_of_mem _ _ _
      (fun z _ => (h'.isLocalDiffeomorph z.1).mdifferentiableAt (by simp))
      fun z _ => (h.isLocalDiffeomorph (i z.1)).mdifferentiableAt (by simp)

/-- A part that lies in a part is a part of it. -/
theorem IsPart.of_comp (h : X.IsPart M j) (h' : X.IsPart P (j ∘ i)) : M.IsPart P i := by
  have hj := h.isLocalDiffeomorph.isLocalHomeomorph.isOpenEmbedding_of_injective h.injective
  have hi : Continuous i :=
    hj.isInducing.continuous_iff.2 h'.isLocalDiffeomorph.contMDiff.continuous
  have hl : IsLocalDiffeomorph (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ i := fun x =>
    IsLocalDiffeomorphAt.of_comp_left hi.continuousAt (h.isLocalDiffeomorph _)
      (h'.isLocalDiffeomorph x)
  refine ⟨hl, h'.injective.of_comp, fun x =>
    (h.preserves (i x)).of_comp_left (h'.preserves x)
      ((h.isLocalDiffeomorph _).mdifferentiableAt (by simp))
      ((hl x).mdifferentiableAt (by simp)),
    BordismFigure.map_injective h.injective (fun x =>
      (h.isLocalDiffeomorph.mfderivToContinuousLinearEquiv (by simp) x).injective) ?_⟩
  rw [← BordismFigure.part_image h.injective h.figure, ← range_comp, h'.figure]
  exact (BordismFigure.map_map_of_mem _ _ _
    (fun z _ => (hl z.1).mdifferentiableAt (by simp))
    fun z _ => (h.isLocalDiffeomorph (i z.1)).mdifferentiableAt (by simp)).symm

/-- The colours met in the component of a point of a part are those met in the whole. -/
theorem IsPart.exists_mem_connectedComponent (h : X.IsPart M j) {p : K → Prop}
    {x : M.toBordismB.carrier}
    (hx : ∃ z ∈ X.graph.figure.1, z.1 ∈ connectedComponent (j x) ∧ p z.2.2.2) :
    ∃ z ∈ M.graph.figure.1, z.1 ∈ connectedComponent x ∧ p z.2.2.2 := by
  obtain ⟨z, hz, hc, hp⟩ := hx
  have hj := h.isLocalDiffeomorph.contMDiff.continuous
  have ho := h.isLocalDiffeomorph.isLocalHomeomorph.isOpenMap
  have hr : connectedComponent (j x) ⊆ range j :=
    IsClopen.connectedComponent_subset ⟨(isCompact_range hj).isClosed, ho.isOpen_range⟩
      (mem_range_self x)
  obtain ⟨z₀, hz₀, rfl⟩ := (congrArg Prod.fst h.figure).subset
    (show z ∈ (X.graph.figure.part (range j)).1 from ⟨hz, hr hc⟩)
  exact ⟨z₀, hz₀, (isPreconnected_connectedComponent.preimage_of_isOpenMap h.injective ho
    hr).subset_connectedComponent mem_connectedComponent hc, hp⟩

/-- The colours met in all components of a closed composite are met in all those of its parts. -/
theorem IsGluing.exists_mem_connectedComponent {S : DecoratedSurface K}
    (hS : S = DecoratedSurface.empty) {P Q X : DecoratedCobordism S S} (h : P.IsGluing Q X)
    {p : K → Prop}
    (hX : ∀ x, ∃ z ∈ X.graph.figure.1, z.1 ∈ connectedComponent x ∧ p z.2.2.2) :
    (∀ x, ∃ z ∈ P.graph.figure.1, z.1 ∈ connectedComponent x ∧ p z.2.2.2) ∧
      ∀ x, ∃ z ∈ Q.graph.figure.1, z.1 ∈ connectedComponent x ∧ p z.2.2.2 := by
  subst hS
  obtain ⟨j₁, j₂, h₁, h₂, -, -⟩ := h.exists_isPart
  exact ⟨fun x => h₁.exists_mem_connectedComponent (hX _),
    fun x => h₂.exists_mem_connectedComponent (hX _)⟩

/-- The intersection of two parts is a part of both. -/
theorem IsPart.exists_inter {Q : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface K)
    DecoratedSurface.empty} {q : Q.toBordismB.carrier → X.toBordismB.carrier}
    (h : X.IsPart M j) (h' : X.IsPart Q q) (w : ℤ) :
    ∃ (A : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface K)
        DecoratedSurface.empty) (a : A.toBordismB.carrier → M.toBordismB.carrier)
      (b : A.toBordismB.carrier → Q.toBordismB.carrier), M.IsPart A a ∧ Q.IsPart A b ∧
        range a = j ⁻¹' range q ∧ range b = q ⁻¹' range j ∧ A.weight = w := by
  have hc : ∀ {N : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface K)
      DecoratedSurface.empty} {n : N.toBordismB.carrier → X.toBordismB.carrier},
      X.IsPart N n → IsClopen (range n) := fun hn =>
    ⟨(isCompact_range hn.isLocalDiffeomorph.contMDiff.continuous).isClosed,
      hn.isLocalDiffeomorph.isLocalHomeomorph.isOpenMap.isOpen_range⟩
  have hU := (hc h).inter (hc h')
  obtain ⟨A, c, hA, hr, hw⟩ := X.exists_isPart ⟨_, hU.isOpen⟩ hU.isClosed w
  have hr' : range c = range j ∩ range q := hr
  choose a ha using fun x => (hr'.subset (mem_range_self x)).1
  choose b hb using fun x => (hr'.subset (mem_range_self x)).2
  obtain rfl : j ∘ a = c := funext ha
  have hb' : q ∘ b = j ∘ a := funext hb
  refine ⟨A, a, b, h.of_comp hA, h'.of_comp (hb' ▸ hA), ?_, ?_, hw⟩
  · rw [← preimage_image_eq (range a) h.injective, ← range_comp, hr', preimage_inter,
      preimage_range, univ_inter]
  · rw [← preimage_image_eq (range b) h'.injective, ← range_comp, hb', hr', preimage_inter,
      preimage_range, inter_univ]

/-- **Two decompositions of a closed cobordism have a common refinement.** -/
theorem IsGluing.exists_refinement {S : DecoratedSurface K} (hS : S = DecoratedSurface.empty)
    {P Q M N X : DecoratedCobordism S S} (h : P.IsGluing Q X) (h' : M.IsGluing N X) :
    ∃ A B A' B' : DecoratedCobordism S S,
      A.IsGluing B P ∧ A'.IsGluing B' Q ∧ A.IsGluing A' M ∧ B.IsGluing B' N := by
  subst hS
  obtain ⟨p, q, hp, hq, hpq, hw⟩ := h.exists_isPart
  obtain ⟨m, n, hm, hn, hmn, hw'⟩ := h'.exists_isPart
  obtain ⟨A, a, a', hA, hA', ha, ha', wA⟩ := hp.exists_inter hm 0
  obtain ⟨B, b, b', hB, hB', hb, hb', wB⟩ := hp.exists_inter hn P.weight
  obtain ⟨A₁, c, c', hC, hC', hc, hc', wC⟩ := hq.exists_inter hm M.weight
  obtain ⟨B₁, d, d', hD, hD', hd, hd', wD⟩ := hq.exists_inter hn (Q.weight - M.weight)
  refine ⟨A, B, A₁, B₁, isGluing_of_isPart hA hB ?_ (by omega),
    isGluing_of_isPart hC hD ?_ (by omega), isGluing_of_isPart hA' hC' ?_ (by omega),
    isGluing_of_isPart hB' hD' ?_ (by omega)⟩
  · rw [ha, hb, hmn, preimage_compl]
  · rw [hc, hd, hmn, preimage_compl]
  · rw [ha', hc', hpq, preimage_compl]
  · rw [hb', hd', hpq, preimage_compl]

end DecoratedCobordism

end DGGPR

end
