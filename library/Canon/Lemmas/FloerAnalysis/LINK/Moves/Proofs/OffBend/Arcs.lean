/-
Axes carried by diffeomorphisms, and arcs inside the arcs of axes.
-/
import Canon.Lemmas.FloerAnalysis.BP.Proofs.ArcPlaced
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Axes

/-!
# Arcs inside axes

An orientation preserving diffeomorphism carries axes to axes.  An arc inside an arc is the image
of a subinterval, its ends are the images of the ends of the subinterval, and it is the whole arc
when it holds both ends.

## Main results

* `FloerAnalysis.Link.IsAxes.map`: axes carried by a diffeomorphism.
* `FloerAnalysis.Link.exists_Icc_of_arc`: subarcs are subintervals.
* `FloerAnalysis.Link.exists_subset_axis_of_isPreconnected`: connected sets lie in one axis.
-/

open Set Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerAnalysis.Link

section map

variable {S T : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S]
  [TopologicalSpace T] [ChartedSpace ℂ T] [IsManifold 𝓘(ℝ, ℂ) ∞ T] {k : ℕ} {x y : Fin k → S}
  {A : Set S} {ξ : Fin k → ℂ → S}

omit [IsManifold 𝓘(ℝ, ℂ) ∞ S] [IsManifold 𝓘(ℝ, ℂ) ∞ T] in
/-- An orientation preserving diffeomorphism carries axes to axes. -/
theorem IsAxes.map (h : IsAxes x y A ξ) (φ : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T)
    (hφ : IsOrientationPreservingOn φ univ) :
    IsAxes (φ ∘ x) (φ ∘ y) (φ '' A) fun i => φ ∘ ξ i := by
  refine ⟨fun i => ?_, fun i => congrArg φ (h.left i), fun i => congrArg φ (h.right i),
    fun i j hij => ?_, fun i => ?_⟩
  · obtain ⟨O, hO, hseg⟩ := h.isDisc i
    exact ⟨O, ⟨hO.isOpen, φ.contMDiff.comp_contMDiffOn hO.contMDiffOn,
      fun a ha b hb e => hO.injOn ha hb (φ.injective e), fun z hz =>
        BP.det_mfderiv_comp_pos (hO.mdifferentiableAt hz) (φ.contMDiff.mdifferentiable (by simp) _)
          (hO.det_pos z hz) (hφ _ (mem_univ _))⟩, hseg⟩
  · show Disjoint ((φ ∘ ξ i) '' axisSeg) ((φ ∘ ξ j) '' axisSeg)
    rw [image_comp, image_comp]
    exact disjoint_image_of_injective φ.injective (h.disjoint hij)
  · rw [image_comp]
    exact disjoint_image_of_injective φ.injective (h.avoids i)

omit [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] [TopologicalSpace T]
  [ChartedSpace ℂ T] [IsManifold 𝓘(ℝ, ℂ) ∞ T] in
/-- The union of carried axes is the image of the union. -/
theorem axisSet_comp (φ : S → T) (ξ : Fin k → ℂ → S) :
    axisSet (fun i => φ ∘ ξ i) = φ '' axisSet ξ := by
  simp only [axisSet, image_iUnion, image_comp]

omit [IsManifold 𝓘(ℝ, ℂ) ∞ S] in
/-- An axis runs injectively and continuously. -/
theorem IsAxes.arc (h : IsAxes x y A ξ) (i : Fin k) :
    ContinuousOn (fun s : ℝ => ξ i s) (Icc (-1) 1) ∧
      InjOn (fun s : ℝ => ξ i s) (Icc (-1) 1) := by
  obtain ⟨O, hO, hseg⟩ := h.isDisc i
  exact ⟨hO.contMDiffOn.continuousOn.comp Complex.continuous_ofReal.continuousOn
      fun s hs => hseg ⟨s, hs, rfl⟩,
    fun s hs t ht e =>
      Complex.ofReal_injective (hO.injOn (hseg ⟨s, hs, rfl⟩) (hseg ⟨t, ht, rfl⟩) e)⟩

end map

variable {S : Type*} [TopologicalSpace S] [T2Space S] {f g : ℝ → S} {a b : ℝ}

/-- **Subarcs are subintervals.**  An arc inside the arc `f` of `[a, b]` is the image of a
subinterval, and its ends are the images of the ends of that. -/
theorem exists_Icc_of_arc (hf : ContinuousOn f (Icc a b)) (hfi : InjOn f (Icc a b))
    (hg : ContinuousOn g (Icc (-1) 1)) (hgi : InjOn g (Icc (-1) 1))
    (hsub : g '' Icc (-1) 1 ⊆ f '' Icc a b) :
    ∃ s t, a ≤ s ∧ s < t ∧ t ≤ b ∧ f '' Icc s t = g '' Icc (-1) 1 ∧
      ({f s, f t} : Set S) = {g (-1), g 1} := by
  set F : Icc a b → S := (Icc a b).domRestrict f
  have hF : Topology.IsEmbedding F :=
    ((hf.domRestrict).isClosedEmbedding hfi.injective).isEmbedding
  choose! p hp hpg using fun u (hu : u ∈ Icc (-1 : ℝ) 1) => hsub (mem_image_of_mem g hu)
  have hpc : ContinuousOn p (Icc (-1) 1) := by
    have hc : Continuous fun u : Icc (-1 : ℝ) 1 => (⟨p u, hp u u.2⟩ : Icc a b) :=
      hF.continuous_iff.2 (hg.domRestrict.congr fun u => (hpg u u.2).symm)
    exact continuousOn_iff_continuous_domRestrict.2 (continuous_subtype_val.comp hc)
  have hpi : InjOn p (Icc (-1) 1) := fun u hu v hv e =>
    hgi hu hv (by rw [← hpg u hu, ← hpg v hv, e])
  have himg : ∀ {s t : ℝ}, p '' Icc (-1) 1 = Icc s t → f '' Icc s t = g '' Icc (-1) 1 := by
    intro s t hst
    rw [← hst, image_image]
    exact image_congr fun u hu => hpg u hu
  have hm : (-1 : ℝ) ≤ 1 := by norm_num
  have h1 : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := left_mem_Icc.2 hm
  have h2 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := right_mem_Icc.2 hm
  rcases hpc.strictMonoOn_of_injOn_Icc' hm hpi with hmono | hanti
  · exact ⟨p (-1), p 1, (hp _ h1).1, hmono h1 h2 (by norm_num), (hp _ h2).2,
      himg (hpc.image_Icc_of_monotoneOn hm hmono.monotoneOn), by rw [hpg _ h1, hpg _ h2]⟩
  · exact ⟨p 1, p (-1), (hp _ h2).1, hanti h1 h2 (by norm_num), (hp _ h1).2,
      himg (hpc.image_Icc_of_antitoneOn hm hanti.antitoneOn),
      by rw [hpg _ h1, hpg _ h2, pair_comm]⟩

/-- An arc inside an arc which holds both of its ends is the whole arc. -/
theorem eq_of_arc_subset (hf : ContinuousOn f (Icc a b)) (hfi : InjOn f (Icc a b))
    {C : Set S} (hC : IsPreconnected C) (hsub : C ⊆ f '' Icc a b) (ha : f a ∈ C) (hb : f b ∈ C) :
    C = f '' Icc a b := by
  refine hsub.antisymm fun y ⟨u, hu, hy⟩ => hy ▸ ?_
  by_contra hn
  have hcl : ∀ {c d}, Icc c d ⊆ Icc a b → IsClosed (f '' Icc c d) := fun {c d} h =>
    ((isCompact_Icc).image_of_continuousOn (hf.mono h)).isClosed
  have h1 : Icc a u ⊆ Icc a b := Icc_subset_Icc_right hu.2
  have h2 : Icc u b ⊆ Icc a b := Icc_subset_Icc_left hu.1
  obtain ⟨z, hz, ⟨v, hv, hv'⟩, ⟨v', hv'', hv'''⟩⟩ := isPreconnected_closed_iff.1 hC _ _
    (hcl h1) (hcl h2) (hsub.trans (by rw [← image_union, Icc_union_Icc_eq_Icc hu.1 hu.2]))
    ⟨f a, ha, ⟨a, left_mem_Icc.2 hu.1, rfl⟩⟩ ⟨f b, hb, ⟨b, right_mem_Icc.2 hu.2, rfl⟩⟩
  obtain rfl : v = v' := hfi (h1 hv) (h2 hv'') (hv'.trans hv'''.symm)
  exact hn (le_antisymm hv.2 hv''.1 ▸ hv'.symm ▸ hz)

variable [ChartedSpace ℂ S] {k : ℕ} {x y : Fin k → S} {ξ : Fin k → ℂ → S} {A : Set S}

/-- A connected set in finitely many disjoint axes lies in one of them. -/
theorem exists_subset_axis_of_isPreconnected [IsManifold 𝓘(ℝ, ℂ) ∞ S] (h : IsAxes x y A ξ)
    {J : Set S} (hJ : IsPreconnected J) (hne : J.Nonempty) (hsub : J ⊆ axisSet ξ) :
    ∃ j, J ⊆ ξ j '' axisSeg := by
  obtain ⟨q, hq⟩ := hne
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hsub hq)
  refine ⟨j, fun p hp => ?_⟩
  by_contra hpj
  have hcl : ∀ i, IsClosed (ξ i '' axisSeg) := fun i => by
    rw [axisSeg, image_image]
    exact (isCompact_Icc.image_of_continuousOn (h.arc i).1).isClosed
  obtain ⟨w, -, hwj, hw⟩ := isPreconnected_closed_iff.1 hJ (ξ j '' axisSeg)
    (⋃ i : {i // i ≠ j}, ξ i '' axisSeg) (hcl j) (isClosed_iUnion_of_finite fun i => hcl i)
    (fun w hw => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hsub hw)
      rcases eq_or_ne i j with rfl | hij
      · exact .inl hi
      · exact .inr (mem_iUnion.2 ⟨⟨i, hij⟩, hi⟩))
    ⟨q, hq, hj⟩
    (by
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hsub hp)
      exact ⟨p, hp, mem_iUnion.2 ⟨⟨i, fun he => hpj (he ▸ hi)⟩, hi⟩⟩)
  obtain ⟨⟨i, hij⟩, hi⟩ := mem_iUnion.1 hw
  exact disjoint_left.1 (h.disjoint hij) hi hwj

/-- A connected part of an axis which holds two ends of the axes is the whole axis. -/
theorem IsAxes.eq_of_ends_mem [IsManifold 𝓘(ℝ, ℂ) ∞ S] (h : IsAxes x y A ξ) {J : Set S}
    (hJ : IsPreconnected J) {i : Fin k} (hsub : J ⊆ ξ i '' axisSeg) {a b : S} (ha : a ∈ J)
    (hb : b ∈ J) (hab : a ≠ b) (ha' : a ∈ range x ∪ range y) (hb' : b ∈ range x ∪ range y) :
    J = ξ i '' axisSeg := by
  have key : ∀ q ∈ J, q ∈ range x ∪ range y → q = ξ i (-1) ∨ q = ξ i 1 := by
    intro q hq hq'
    have hmem : ∀ {l}, q ∈ ξ l '' axisSeg → l = i := fun {l} hl => by
      by_contra hne
      exact disjoint_left.1 (h.disjoint hne) hl (hsub hq)
    rcases hq' with ⟨l, rfl⟩ | ⟨l, rfl⟩
    · obtain rfl := hmem ⟨-1, ⟨-1, by norm_num, by simp⟩, h.left l⟩
      exact .inl (h.left l).symm
    · obtain rfl := hmem ⟨1, ⟨1, by norm_num, by simp⟩, h.right l⟩
      exact .inr (h.right l).symm
  have hboth : ξ i (-1) ∈ J ∧ ξ i 1 ∈ J := by
    rcases key a ha ha' with rfl | rfl <;> rcases key b hb hb' with rfl | rfl
    exacts [absurd rfl hab, ⟨ha, hb⟩, ⟨hb, ha⟩, absurd rfl hab]
  have heq : J = (fun u : ℝ => ξ i u) '' Icc (-1) 1 :=
    eq_of_arc_subset (h.arc i).1 (h.arc i).2 hJ (by simpa [axisSeg, image_image] using hsub)
      (by simpa using hboth.1) (by simpa using hboth.2)
  simpa [axisSeg, image_image] using heq

end FloerAnalysis.Link

end
