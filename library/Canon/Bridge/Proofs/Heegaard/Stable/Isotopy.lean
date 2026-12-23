/-
Ambient isotopies from flows and from isotopies supported in a chart.
-/
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Equivariant
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.Basic
import Canon.Skein.AmbientIsotopyB

/-!
# Ambient isotopies of a closed three-manifold

A smooth family of diffeomorphisms which starts at the identity and has compact support gives an
ambient isotopy of every set to its image. So a set moved by flows is ambient isotopic to its
image, with its closure and its frontier, and an isotopy of space with support in a ball of a
chart extends to the manifold.

## Main results

* `Bridge.Stable.ambientIsotopic_of_isFlowMovable`: flow moves are ambient isotopies, for the set,
  its closure and its frontier.
* `Bridge.Stable.exists_chartIsotopy`: an isotopy of space read in a chart.
-/

noncomputable section

open Set Metric Function
open scoped Manifold ContDiff Topology

namespace Bridge.Stable

open Canon

section Family

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A smooth family of bijections with smooth inverses, which is the identity at time `0` and
outside a compact set, is an ambient isotopy of every set to its image at time `1`. -/
theorem ambientIsotopic_of_family {g g' : ℝ → M → M}
    (hg : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun p : ℝ × M => g p.1 p.2)
    (hg' : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun p : ℝ × M => g' p.1 p.2)
    (h0 : ∀ x, g 0 x = x) (hl : ∀ t x, g' t (g t x) = x) (hr : ∀ t x, g t (g' t x) = x)
    {K : Set M} (hK : IsCompact K) (hout : ∀ t, ∀ x ∉ K, g t x = x) (A : Set M) :
    Skein.AmbientIsotopic I A (g 1 '' A) :=
  ⟨{ toFun := fun p => (p.1, g p.1 p.2)
     invFun := fun p => (p.1, g' p.1 p.2)
     left_inv := fun p => Prod.ext rfl (hl p.1 p.2)
     right_inv := fun p => Prod.ext rfl (hr p.1 p.2)
     contMDiff_toFun := contMDiff_fst.prodMk hg
     contMDiff_invFun := contMDiff_fst.prodMk hg' },
    fun _ => rfl, fun x => Prod.ext rfl (h0 x),
    ⟨K, hK, fun t x hx => Prod.ext rfl (hout t x hx)⟩, rfl⟩

end Family

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- A diffeomorphism which is the end of an ambient isotopy of every set. -/
def IsIsotopyEnd (h : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) : Prop :=
  ∀ A : Set M, Skein.AmbientIsotopic (𝓡 3) A (h '' A)

variable [CompactSpace M]

/-- The time-one map of a flow is the end of an isotopy. -/
theorem isIsotopyEnd_timeDiffeo {φ : ℝ → M → M} {X : M → EuclideanSpace ℝ (Fin 3)}
    (hφ : IsFlowOf φ X) : IsIsotopyEnd (hφ.timeDiffeo 1) := fun A =>
  ambientIsotopic_of_family (g := φ) (g' := fun t => φ (-t)) hφ.contMDiff
    (hφ.contMDiff.comp (((contDiff_neg.contMDiff : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ fun t : ℝ => -t).comp
      contMDiff_fst).prodMk contMDiff_snd))
    hφ.map_zero (fun t => hφ.neg_apply t) (fun t => hφ.apply_neg t) isCompact_univ
    (fun _ x hx => absurd (mem_univ x) hx) A

/-- Flow moves are ambient isotopies of the set, of its closure and of its frontier, with one
diffeomorphism. -/
theorem exists_isIsotopyEnd_of_isFlowMovable {U V : Set M} (h : IsFlowMovable 3 U V) :
    ∃ e : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, IsIsotopyEnd e ∧ e '' U = V ∧ e '' closure U = closure V ∧
      e '' frontier U = frontier V := by
  induction h with
  | refl =>
    refine ⟨Diffeomorph.refl _ _ _, fun A => ?_, ?_, ?_, ?_⟩
    · rw [Diffeomorph.coe_refl, image_id]
      exact Skein.AmbientIsotopic.refl A
    all_goals simp
  | tail _ hs ih =>
    obtain ⟨e, he, hU, hc, hf⟩ := ih
    obtain ⟨ψ, Y, -, hψ, rfl⟩ := hs
    refine ⟨e.trans (hψ.timeDiffeo 1), fun A => ?_, ?_, ?_, ?_⟩
    · rw [Diffeomorph.coe_trans, image_comp]
      exact (he A).trans (isIsotopyEnd_timeDiffeo hψ _)
    · rw [Diffeomorph.coe_trans, image_comp, hU]
      rfl
    · rw [Diffeomorph.coe_trans, image_comp, hc]
      exact (hψ.timeDiffeo 1).toHomeomorph.image_closure _
    · rw [Diffeomorph.coe_trans, image_comp, hf]
      exact (hψ.timeDiffeo 1).toHomeomorph.image_frontier _

/-- Sets moved into each other by flows are ambient isotopic, and so are their closures and
their frontiers. -/
theorem ambientIsotopic_of_isFlowMovable {U V : Set M} (h : IsFlowMovable 3 U V) :
    Skein.AmbientIsotopic (𝓡 3) U V ∧ Skein.AmbientIsotopic (𝓡 3) (closure U) (closure V) ∧
      Skein.AmbientIsotopic (𝓡 3) (frontier U) (frontier V) := by
  obtain ⟨e, he, hU, hc, hf⟩ := exists_isIsotopyEnd_of_isFlowMovable h
  exact ⟨hU ▸ he U, hc ▸ he _, hf ▸ he _⟩

omit [IsManifold (𝓡 3) ∞ M] [CompactSpace M] in
/-- An isotopy of space which fixes all points outside a closed ball contained in the target of a
chart extends to an isotopy of the manifold by the identity. -/
theorem exists_chartIsotopy [T2Space M]
    {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    (he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) {r : ℝ} (hr : closedBall 0 r ⊆ e.target)
    {g g' : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hg : ContDiff ℝ ∞ (uncurry g)) (hg' : ContDiff ℝ ∞ (uncurry g')) (h0 : ∀ p, g 0 p = p)
    (hl : ∀ t p, g' t (g t p) = p) (hrr : ∀ t p, g t (g' t p) = p)
    (hout : ∀ t p, r ≤ ‖p‖ → g t p = p) :
    ∃ h : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, IsIsotopyEnd h ∧
      (∀ x ∈ e.source, h x = e.symm (g 1 (e x))) ∧
      (∀ p ∈ e.target, g 1 p ∈ e.target) ∧ ∀ x ∉ e.source, h x = x := by
  classical
  set K := e.symm '' closedBall 0 r
  have hKc : IsCompact K :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) r).image_of_continuousOn
      (e.continuousOn_symm.mono hr)
  have hout' : ∀ t p, r ≤ ‖p‖ → g' t p = p := fun t p hp => by
    conv_lhs => rw [← hout t p hp]
    exact hl t p
  have hmem : ∀ {k k' : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)},
      (∀ t p, k' t (k t p) = p) → (∀ t p, r ≤ ‖p‖ → k' t p = p) → ∀ t, ∀ p ∈ e.target,
        (∀ q, r ≤ ‖q‖ → k t q = q) → k t p ∈ e.target := fun {k k'} hkl hk' t p hp hk => by
    rcases le_or_gt r ‖p‖ with h | h
    · rwa [hk p h]
    · refine hr (mem_closedBall_zero_iff.2 ?_)
      by_contra! hlt
      have := hkl t p
      rw [hk' t _ hlt.le] at this
      rw [this] at hlt
      linarith
  set G : (ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) → ℝ → M → M :=
    fun k t x => if x ∈ e.source then e.symm (k t (e x)) else x
  have hsm : ∀ k : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      ContDiff ℝ ∞ (uncurry k) → (∀ t, ∀ p ∈ e.target, k t p ∈ e.target) →
      (∀ t p, r ≤ ‖p‖ → k t p = p) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun q : ℝ × M => G k q.1 q.2 := by
    intro k hk hkt hkout q
    have hfix : ∀ z : ℝ × M, z.2 ∉ K → G k z.1 z.2 = z.2 := fun z hz => by
      by_cases hzs : z.2 ∈ e.source
      · have : r ≤ ‖e z.2‖ := not_lt.1 fun h => hz
          ⟨e z.2, mem_closedBall_zero_iff.2 h.le, e.left_inv hzs⟩
        simp [G, hzs, hkout _ _ this, e.left_inv hzs]
      · simp [G, hzs]
    by_cases hq : q.2 ∈ e.source
    · have hev : (fun z : ℝ × M => G k z.1 z.2) =ᶠ[𝓝 q] fun z => e.symm (k z.1 (e z.2)) := by
        filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
          (e.open_source.mem_nhds hq)] with z hz
        simp [G, show z.2 ∈ e.source from hz]
      refine ContMDiffAt.congr_of_eventuallyEq ?_ hev
      refine ((contMDiffOn_symm_of_mem_maximalAtlas he).contMDiffAt
        (e.open_target.mem_nhds (hkt q.1 _ (e.map_source hq)))).comp q ?_
      exact ContMDiffAt.comp q (g := fun z : ℝ × EuclideanSpace ℝ (Fin 3) => k z.1 z.2)
        (f := fun z : ℝ × M => (z.1, e z.2)) hk.contMDiff.contMDiffAt
        (contMDiffAt_fst.prodMk_space ((((contMDiffOn_of_mem_maximalAtlas he).contMDiffAt
          (e.open_source.mem_nhds hq))).comp q contMDiffAt_snd))
    · have hqK : q.2 ∉ K := by
        rintro ⟨p, hp, hpq⟩
        exact hq (hpq ▸ e.map_target (hr hp))
      refine contMDiffAt_snd.congr_of_eventuallyEq ?_
      filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
        (hKc.isClosed.isOpen_compl.mem_nhds hqK)] with z hz
      exact hfix z hz
  have hgt : ∀ t, ∀ p ∈ e.target, g t p ∈ e.target := fun t p hp =>
    hmem hl hout' t p hp (hout t)
  have hgt' : ∀ t, ∀ p ∈ e.target, g' t p ∈ e.target := fun t p hp =>
    hmem hrr hout t p hp (hout' t)
  have hinv : ∀ {k k' : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)},
      (∀ t, ∀ p ∈ e.target, k t p ∈ e.target) → (∀ t p, k' t (k t p) = p) → ∀ t x,
      G k' t (G k t x) = x := fun {k k'} hkt hkl t x => by
    by_cases hx : x ∈ e.source
    · simp [G, hx, e.map_target (hkt t _ (e.map_source hx)),
        e.right_inv (hkt t _ (e.map_source hx)), hkl, e.left_inv hx]
    · simp [G, hx]
  have hs := hsm g hg hgt hout
  have hs' := hsm g' hg' hgt' hout'
  have hone : ∀ k : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      (ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun q : ℝ × M => G k q.1 q.2) →
      ContMDiff (𝓡 3) (𝓡 3) ∞ (G k 1) := fun k hk =>
    hk.comp (contMDiff_const.prodMk contMDiff_id)
  refine ⟨{ toFun := G g 1
            invFun := G g' 1
            left_inv := hinv hgt hl 1
            right_inv := hinv hgt' hrr 1
            contMDiff_toFun := hone g hs
            contMDiff_invFun := hone g' hs' }, fun A => ?_, fun x hx => if_pos hx, hgt 1,
    fun x hx => if_neg hx⟩
  refine ambientIsotopic_of_family (g := G g) (g' := G g') hs hs' (fun x => ?_) (hinv hgt hl)
    (hinv hgt' hrr) hKc (fun t x hx => ?_) A
  · by_cases hx : x ∈ e.source <;> simp [G, hx, h0, e.left_inv]
  · by_cases hxs : x ∈ e.source
    · have : r ≤ ‖e x‖ := not_lt.1 fun h => hx
        ⟨e x, mem_closedBall_zero_iff.2 h.le, e.left_inv hxs⟩
      simp [G, hxs, hout _ _ this, e.left_inv hxs]
    · simp [G, hxs]

end Bridge.Stable

end
