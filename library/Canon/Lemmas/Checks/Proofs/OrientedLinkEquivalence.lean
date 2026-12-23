import Canon.Bridge.Proofs.Knot.CoreStraightening.LinkRegular
import Canon.Bridge.Proofs.Kirby.SphereDiffeo
import Canon.Bridge.Proofs.Knot.HomeomorphEquivalenceComparison
import Canon.Bridge.Proofs.Manifold.HomotopicOrientation
import Canon.Knot.OrientationPreservingEquivalence
import Canon.Lemmas.BordismPresentation.ModularFunctor.HomeomorphPreservesAt
import Canon.Lemmas.Knot.OrientedSkeinTriple
import Canon.Lemmas.Knot.SmoothIsotopyExtension
import Canon.Lemmas.Topology.CircleOrderIso
import Canon.Lemmas.TopologicalFour.NullShrink

/-!
# Equivalent oriented links are isotopic

Two smooth oriented links of the 3-sphere are equivalent when an orientation-preserving
homeomorphism of the sphere carries the one onto the other, with the directions of the components.
Then a diffeomorphism of the sphere does so too, and the links are smoothly isotopic up to the
numbering of their components.

The homeomorphism is made regular along one component after another.  Each time it is changed only
inside a tube about the image of the component.  A homeomorphism that rests outside a solid torus
and keeps its core runs through the core in the old direction, so no direction is lost.

## Main results

* `Checks.OrientedLinkEquivalence.exists_diffeomorph`: a homeomorphism of compact smooth 3-manifolds
  that carries one oriented link to another is homotopic to a diffeomorphism that does so.
* `Checks.OrientedLinkEquivalence.orientedLinkEquivalent_iff_exists_diffeomorph`: in the definition
  of equivalence for the 3-sphere, homeomorphisms may be replaced by diffeomorphisms.
* `Checks.OrientedLinkEquivalence.orientedLinkEquivalent_iff_equivalent`: equivalence is smooth
  isotopy up to the numbering of the components.
-/

open Set Function Metric Topology Filter Knot
open scoped Manifold ContDiff

namespace Checks.OrientedLinkEquivalence

attribute [local instance] finrank_real_complex_fact'

variable {M N : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]

/-- A homeomorphism that rests outside a subset of an open piece restricts to the piece. -/
theorem exists_conj {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {j : X → Y}
    (hj : IsOpenEmbedding j) (F : Y ≃ₜ Y) {K : Set Y} (hK : K ⊆ range j) (hF : ∀ y ∉ K, F y = y) :
    ∃ ψ : X ≃ₜ X, ∀ p, j (ψ p) = F (j p) := by
  refine Link.exists_conj_of_isOpenEmbedding hj F fun y => ?_
  by_cases hy : y ∈ K
  · refine iff_of_true (hK hy) (hK ?_)
    by_contra h
    rw [F.injective (hF _ h)] at h
    exact h hy
  · rw [hF y hy]

/-- A compact part of the open unit solid torus lies in a smaller one. -/
theorem exists_radius {K : Set (Circle × ℂ)} (hK : IsCompact K) (h1 : ∀ p ∈ K, ‖p.2‖ < 1) :
    ∃ ρ < (1 : ℝ), ∀ p ∈ K, ‖p.2‖ < ρ := by
  rcases K.eq_empty_or_nonempty with h0 | h0
  · exact ⟨0, one_pos, by simp [h0]⟩
  · obtain ⟨p, hp, hmax⟩ := hK.exists_isMaxOn h0 continuous_snd.norm.continuousOn
    exact ⟨(‖p.2‖ + 1) / 2, by linarith [h1 p hp], fun q hq =>
      (hmax hq).trans_lt (by linarith [h1 p hp])⟩

omit [IsManifold (𝓡 3) ∞ M] in
/-- **Thin tubes.**  A smooth tube whose core lies in an open set can be shrunk into this set. -/
theorem exists_thin_tube {b : Circle × ℂ → M} (hb : IsOpenEmbedding b)
    (hbl : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ b) {U : Set M} (hU : IsOpen U)
    (hbU : ∀ z, b (z, 0) ∈ U) :
    ∃ c : Circle × ℂ → M, IsOpenEmbedding c ∧
      IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ c ∧ (∀ p, c p ∈ U) ∧
      ∀ z, c (z, 0) = b (z, 0) := by
  obtain ⟨u, v, -, hv, hu, hv0, huv⟩ := generalized_tube_lemma (isCompact_univ (X := Circle))
    (isCompact_singleton (x := (0 : ℂ))) (hU.preimage hb.continuous)
    (by rintro ⟨z, w⟩ ⟨-, rfl : w = 0⟩; exact hbU z)
  obtain ⟨ε, hε, hεv⟩ := nhds_basis_ball.mem_iff.1 (hv.mem_nhds (hv0 rfl))
  let s := OpenPartialHomeomorph.univBall (0 : ℂ) ε
  have hssrc : s.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have hsl : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ s := fun w =>
    ⟨{ s.toPartialEquiv with
        open_source := s.open_source
        open_target := s.open_target
        contMDiffOn_toFun :=
          (OpenPartialHomeomorph.contDiff_univBall (n := (⊤ : ℕ∞))).contMDiff.contMDiffOn
        contMDiffOn_invFun := by
          show ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ s.symm s.target
          rw [OpenPartialHomeomorph.univBall_target _ hε]
          exact (OpenPartialHomeomorph.contDiffOn_univBall_symm (n := (⊤ : ℕ∞))).contMDiffOn },
      hssrc.symm ▸ mem_univ w, fun _ _ => rfl⟩
  refine ⟨fun p => b (p.1, s p.2), hb.comp (IsOpenEmbedding.id.prodMap (s.isOpenEmbedding hssrc)),
    fun p => (((Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph p.1).prodMap (hsl p.2)).comp
      (K := 𝓡 3) (P := M) (hbl _), fun p => ?_, fun z => ?_⟩
  · refine huv (show (p.1, s p.2) ∈ u ×ˢ v from ⟨hu (mem_univ p.1), hεv ?_⟩)
    rw [← OpenPartialHomeomorph.univBall_target (0 : ℂ) hε]
    exact s.map_source (hssrc ▸ mem_univ p.2)
  · exact congrArg (fun w => b (z, w)) (OpenPartialHomeomorph.univBall_apply_zero _ _)

/-- **Regularity along one circle.**  Let `g` carry the core of a smooth tube onto the core of
another.  For some homeomorphism `F` that keeps the second core and rests outside the closed solid
torus about it, `F ∘ g` is a local diffeomorphism along the first core. -/
theorem exists_regular_core [T2Space M] [T2Space N] {b : Circle × ℂ → M} {j : Circle × ℂ → N}
    (hb : IsOpenEmbedding b) (hbl : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ b)
    (hj : IsOpenEmbedding j) (hjl : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ j)
    (g : M ≃ₜ N) (hg : range (fun z => g (b (z, 0))) = range fun z => j (z, 0)) :
    ∃ F : N ≃ₜ N, (∀ y ∉ j '' (univ ×ˢ closedBall 0 1), F y = y) ∧
      range (fun z => F (j (z, 0))) = range (fun z => j (z, 0)) ∧
      (∀ z, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (g.trans F) (b (z, 0))) ∧
      (g.trans F : C(M, N)).Homotopic (g : C(M, N)) := by
  have hbU : ∀ z, g (b (z, 0)) ∈ j '' (univ ×ˢ ball 0 1) := fun z => by
    obtain ⟨w, hw⟩ := hg.le ⟨z, rfl⟩
    exact ⟨(w, 0), ⟨mem_univ _, mem_ball_self one_pos⟩, hw⟩
  have hW : IsOpen (j '' (univ ×ˢ ball 0 1)) := hj.isOpenMap _ (isOpen_univ.prod isOpen_ball)
  obtain ⟨T, CT, hCT, hCTU, hT, -, hreg, hTh⟩ :=
    Manifold3.SmoothUniqueness.exists_regular_on_compact g isClosed_empty (empty_subset _)
    (isCompact_range (f := fun z => b (z, 0)) (hb.continuous.comp (by fun_prop)))
    (hW.preimage g.continuous) (range_subset_iff.2 hbU)
  rw [empty_union] at hreg
  set h₀ : M ≃ₜ N := T.trans g
  set Ψ : N ≃ₜ N := g.symm.trans h₀
  set K := g '' CT
  have hKW : K ⊆ j '' (univ ×ˢ ball 0 1) := image_subset_iff.2 hCTU
  have hΨ : ∀ y ∉ K, Ψ y = y := fun y hy => by
    show g (T (g.symm y)) = y
    rw [hT _ fun h => hy ⟨_, h, g.apply_symm_apply y⟩, g.apply_symm_apply]
  have hKr : K ⊆ range j := hKW.trans (image_subset_range _ _)
  obtain ⟨ψ, hψ⟩ := exists_conj hj Ψ hKr hΨ
  have hlt : ∀ p ∈ j ⁻¹' K, ‖p.2‖ < 1 := fun p hp => by
    obtain ⟨r, hr, e⟩ := hKW hp
    exact hj.injective e ▸ mem_ball_zero_iff.1 hr.2
  obtain ⟨ρ, hρ, hρK⟩ := exists_radius
    (hj.isInducing.isCompact_preimage' (hCT.image g.continuous) hKr) hlt
  have hψid : ∀ p, ρ ≤ ‖p.2‖ → ψ p = p := fun p hp => hj.injective (by
    rw [hψ, hΨ _ fun h => not_lt.2 hp (hρK p h)])
  have hh₀ : ∀ x p, g x = j p → h₀ x = j (ψ p) := fun x p h => by
    rw [hψ, ← h]
    simp [Ψ]
  -- a thin tube about the first circle, all of it carried smoothly into the second tube
  obtain ⟨c, hc, hcl, hcU, hcb⟩ := exists_thin_tube hb hbl
    ((Canon.Smoothing.isOpen_regularSet h₀).inter (hW.preimage h₀.continuous)) fun z => by
      obtain ⟨w, hw⟩ := hg.le ⟨z, rfl⟩
      refine ⟨hreg ⟨z, rfl⟩, ψ (w, 0), ⟨mem_univ _, mem_ball_zero_iff.2 ?_⟩, (hh₀ _ _ hw.symm).symm⟩
      exact Canon.CoreStraightening.norm_map_lt hψid hρ.le (by simp)
  let q₀ : Circle × ℂ → Circle × ℂ := fun p => invFun j (h₀ (c p))
  have hq₀ : ∀ p, j (q₀ p) = h₀ (c p) := fun p =>
    invFun_eq (image_subset_range _ _ (hcU p).2)
  have hq₀e : IsOpenEmbedding q₀ := hj.of_comp _ (by
    rw [show j ∘ q₀ = h₀ ∘ c from funext hq₀]
    exact h₀.isOpenEmbedding.comp hc)
  have hq₀l : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ q₀ := fun p => by
    refine (hjl (q₀ p)).of_comp hq₀e.continuous.continuousAt ?_
    rw [show j ∘ q₀ = h₀ ∘ c from funext hq₀]
    exact (hcl p).comp (K := 𝓡 3) (P := N) (hcU p).1
  obtain ⟨φ, hφid, hφc, hφl⟩ := Canon.CoreStraightening.exists_straightening hρ hψid
    (q := Canon.CoreStraightening.axisTube ∘ q₀)
    (Canon.CoreStraightening.isOpenEmbedding_axisTube.comp hq₀e)
    (fun p => (hq₀l p).comp (K := 𝓡 3) (P := EuclideanSpace ℝ (Fin 3))
      (Canon.CoreStraightening.isLocalDiffeomorph_axisTube _))
    (by
      rintro _ ⟨p, rfl⟩
      obtain ⟨r, hr, e⟩ := (hcU p).2
      refine mem_image_of_mem _ ?_
      rw [hj.injective ((hq₀ p).trans e.symm)]
      exact hr)
    (by
      have h : ∀ z w, g (b (z, 0)) = j (w, 0) → q₀ (z, 0) = ψ (w, 0) := fun z w h =>
        hj.injective (by rw [hq₀, hcb, hh₀ _ _ h])
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨z, rfl⟩
        obtain ⟨w, hw⟩ := hg.le ⟨z, rfl⟩
        exact ⟨w, congrArg Canon.CoreStraightening.axisTube (h z w hw.symm).symm⟩
      · rintro _ ⟨w, rfl⟩
        obtain ⟨z, hz⟩ := hg.ge ⟨w, rfl⟩
        exact ⟨z, congrArg Canon.CoreStraightening.axisTube (h z w hz)⟩)
  -- the straightening, extended by the identity
  obtain ⟨E, hE, hEC⟩ : ∃ E : N ≃ₜ N, (∀ p, E (j p) = j (φ p)) ∧
      ∀ y ∉ j '' (univ ×ˢ closedBall 0 1), E y = y := by
    have : Nonempty (Circle × ℂ) := ⟨(1, 0)⟩
    obtain ⟨E, hE, hEC⟩ := TopologicalFour.exists_homeomorph_extend
      (hj.toOpenPartialHomeomorph j).symm φ (isCompact_univ.prod (isCompact_closedBall (0 : ℂ) 1))
      (by simp) fun p hp => hφid p (le_of_lt (not_le.1 fun h =>
        hp ⟨mem_univ _, mem_closedBall_zero_iff.2 h⟩))
    refine ⟨E, fun p => ?_, by simpa using hEC⟩
    rw [hE _ (by simp)]
    simp [hj.toOpenPartialHomeomorph_left_inv]
  have hFj : ∀ p, (Ψ.trans E) (j p) = j (φ (ψ p)) := fun p => by
    rw [Homeomorph.trans_apply, ← hψ, hE]
  have hgF : g.trans (Ψ.trans E) = h₀.trans E := Homeomorph.ext fun x => by simp [Ψ]
  refine ⟨Ψ.trans E, fun y hy => ?_, ?_, fun z => ?_, ?_⟩
  · rw [Homeomorph.trans_apply, hΨ y fun h => hy ?_, hEC y hy]
    exact image_mono (prod_mono subset_rfl ball_subset_closedBall) (hKW h)
  · simp only [hFj]
    rw [show (fun z : Circle => j (φ (ψ (z, 0)))) = j ∘ fun z => φ (ψ (z, 0)) from rfl, range_comp,
      hφc, ← range_comp]
    rfl
  · obtain ⟨w, hw⟩ := hg.le ⟨z, rfl⟩
    rw [hgF]
    refine IsLocalDiffeomorphAt.comp (K := 𝓡 3) (P := N) (hreg ⟨z, rfl⟩) ?_
    rw [hh₀ _ _ hw.symm]
    exact Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (hjl _)
      ((hφl w).comp (K := 𝓡 3) (P := N) (hjl _)) (.of_forall hE)
  · have hEh : (E : C(N, N)).Homotopic (ContinuousMap.id N) :=
      Canon.CoreStraightening.homotopic_id_of_tube hj φ.continuous hφid (E : C(N, N)) hE hEC
    rw [hgF]
    simpa [h₀] using hEh.comp ((ContinuousMap.Homotopic.refl (g : C(M, N))).comp hTh)

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] in
/-- A homeomorphism that rests outside a closed solid torus and keeps the core runs through the
core in its direction. -/
theorem exists_orderIso_core {j : Circle × ℂ → N} (hj : IsOpenEmbedding j) (F : N ≃ₜ N)
    (hF : ∀ y ∉ j '' (univ ×ˢ closedBall 0 1), F y = y)
    (hFc : range (fun z => F (j (z, 0))) = range fun z => j (z, 0)) :
    ∃ θ : ℝ ≃o ℝ, (∀ t, θ (t + 2 * Real.pi) = θ t + 2 * Real.pi) ∧
      ∀ t, F (j (Circle.exp t, 0)) = j (Circle.exp (θ t), 0) := by
  obtain ⟨ψ, hψ⟩ := exists_conj hj F (image_subset_range _ _) hF
  have hψ2 : ∀ z, (ψ (z, 0)).2 = 0 := fun z => by
    obtain ⟨w, hw⟩ := hFc.le ⟨z, rfl⟩
    rw [← hj.injective (hw.trans (hψ (z, 0)).symm)]
  have hsb : Bijective fun z => (ψ (z, 0)).1 := by
    refine ⟨fun z w h => ?_, fun w => ?_⟩
    · exact congrArg Prod.fst (ψ.injective (Prod.ext h ((hψ2 z).trans (hψ2 w).symm)))
    · obtain ⟨z, hz⟩ := hFc.ge ⟨w, rfl⟩
      exact ⟨z, congrArg Prod.fst (hj.injective ((hψ (z, 0)).trans hz))⟩
  have hsc : Continuous fun z => (ψ (z, 0)).1 := by fun_prop
  let s : Circle ≃ₜ Circle := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hsb) hsc
  obtain ⟨θ, hθ, hs⟩ := Circle.exists_orderIso_of_homotopic_id s ⟨{
    toFun := fun p => (ψ (p.2, 2 * ((p.1 : ℝ) : ℂ))).1
    continuous_toFun := by fun_prop
    map_zero_left := fun z => by
      simp only [Set.Icc.coe_zero, Complex.ofReal_zero, mul_zero]
      rfl
    map_one_left := fun z => by
      have : ψ (z, 2) = (z, 2) := hj.injective (by
        rw [hψ, hF]
        rintro ⟨p, hp, e⟩
        have := mem_closedBall_zero_iff.1 hp.2
        rw [hj.injective e] at this
        norm_num at this)
      simp [this] }⟩
  refine ⟨θ, hθ, fun t => ?_⟩
  rw [← hψ, ← hs]
  exact congrArg j (Prod.ext rfl (hψ2 _))

variable {n n' : ℕ} {L : Link (𝓡 3) M n} {L' : Link (𝓡 3) N n'}

/-- **Regularity along an oriented link.**  A homeomorphism that carries the components of a link to
components of another in their directions is homotopic to one that does so and is a local
diffeomorphism along the link. -/
theorem exists_regular [T2Space M] [T2Space N] (B : Tube L) (A : Tube L') {σ : Fin n → Fin n'}
    (hσ : Injective σ) (g : M ≃ₜ N) {θ : Fin n → ℝ ≃o ℝ}
    (hθ : ∀ i t, θ i (t + 2 * Real.pi) = θ i t + 2 * Real.pi)
    (hg : ∀ i t, g (L i t) = L' (σ i) (θ i t)) :
    ∃ (G : M ≃ₜ N) (η : Fin n → ℝ ≃o ℝ), (∀ i t, η i (t + 2 * Real.pi) = η i t + 2 * Real.pi) ∧
      (∀ i t, G (L i t) = L' (σ i) (η i t)) ∧
      (∀ i t, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ G (L i t)) ∧
      (G : C(M, N)).Homotopic (g : C(M, N)) := by
  classical
  suffices key : ∀ s : Finset (Fin n), ∃ (G : M ≃ₜ N) (η : Fin n → ℝ ≃o ℝ),
      (∀ i t, η i (t + 2 * Real.pi) = η i t + 2 * Real.pi) ∧
      (∀ i t, G (L i t) = L' (σ i) (η i t)) ∧
      (∀ i ∈ s, ∀ t, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ G (L i t)) ∧
      (G : C(M, N)).Homotopic (g : C(M, N)) by
    simpa using key Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨g, θ, hθ, hg, by simp, .refl _⟩
  | insert i s _ ih =>
    obtain ⟨G, η, hη, hG, hGr, hGh⟩ := ih
    let j := A.circleTube (σ i)
    have hj : IsOpenEmbedding j := A.isOpenEmbedding_circleTube (σ i)
    have hjL : ∀ t, j (Circle.exp t, 0) = L' (σ i) t := fun t => by
      rw [show j (Circle.exp t, 0) = A (σ i) (t, 0) from A.circleTube_exp _ _ _, A.core]
    have hbL : ∀ t, B.circleTube i (Circle.exp t, 0) = L i t := fun t => by
      rw [B.circleTube_exp, B.core]
    obtain ⟨F, hF, hFc, hFr, hFh⟩ := exists_regular_core
      (B.isOpenEmbedding_circleTube i) (B.isLocalDiffeomorph_circleTube i) hj
      (A.isLocalDiffeomorph_circleTube (σ i)) G (by
        rw [A.range_circleTube_core, show (fun z => G (B.circleTube i (z, 0))) =
          G ∘ fun z => B.circleTube i (z, 0) from rfl, range_comp, B.range_circleTube_core,
          ← range_comp, show G ∘ L i = L' (σ i) ∘ η i from funext (hG i),
          (η i).surjective.range_comp])
    obtain ⟨θ', hθ', hFθ⟩ := exists_orderIso_core hj F hF hFc
    have hoff : ∀ k ≠ i, ∀ t, G (L k t) ∉ j '' (univ ×ˢ closedBall 0 1) := by
      rintro k hk t ⟨p, -, hp⟩
      refine disjoint_left.1 (A.disjoint_range_circleTube (hσ.ne hk.symm)) ⟨p, hp⟩ ?_
      exact ⟨(Circle.exp (η k t), 0), by rw [A.circleTube_exp, A.core, hG]⟩
    refine ⟨G.trans F, update η i ((η i).trans θ'), fun k t => ?_, fun k t => ?_, fun k hk t => ?_,
      hFh.trans hGh⟩
    · rcases eq_or_ne k i with rfl | hki
      · simp [hη, hθ']
      · simp [hki, hη]
    · rcases eq_or_ne k i with rfl | hki
      · rw [Homeomorph.trans_apply, hG, ← hjL, hFθ, hjL, update_self, OrderIso.trans_apply]
      · rw [Homeomorph.trans_apply, hF _ (hoff k hki t), hG, update_of_ne hki]
    · rcases eq_or_ne k i with rfl | hki
      · exact hbL t ▸ hFr _
      · refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
          (hGr k ((Finset.mem_insert.1 hk).resolve_left hki) t) ?_
        filter_upwards [G.continuous.continuousAt.preimage_mem_nhds
          (((isCompact_univ.prod (isCompact_closedBall (0 : ℂ) 1)).image
            hj.continuous).isClosed.isOpen_compl.mem_nhds (hoff k hki t))] with x hx
        exact (hF _ hx).symm

/-- **Oriented links that correspond under a homeomorphism are diffeomorphic.**  A homeomorphism of
compact 3-manifolds that carries the components of a link to components of another in their
directions is homotopic to a diffeomorphism that does so. -/
theorem exists_diffeomorph [T2Space M] [T2Space N] [CompactSpace M] (B : Tube L) (A : Tube L')
    {σ : Fin n → Fin n'} (hσ : Injective σ) (g : M ≃ₜ N) {θ : Fin n → ℝ ≃o ℝ}
    (hθ : ∀ i t, θ i (t + 2 * Real.pi) = θ i t + 2 * Real.pi)
    (hg : ∀ i t, g (L i t) = L' (σ i) (θ i t)) :
    ∃ (D : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) (η : Fin n → ℝ ≃o ℝ),
      (∀ i t, η i (t + 2 * Real.pi) = η i t + 2 * Real.pi) ∧
      (∀ i t, D (L i t) = L' (σ i) (η i t)) ∧
      (D.toHomeomorph : C(M, N)).Homotopic (g : C(M, N)) := by
  obtain ⟨G, η, hη, hG, hGr, hGh⟩ := exists_regular B A hσ g hθ hg
  obtain ⟨D, hD, hDh⟩ := Manifold3.SmoothUniqueness.exists_diffeomorph_eqOn_homotopic G
    L.isCompact_carrier.isClosed fun x hx => by
      obtain ⟨i, t, rfl⟩ := Link.mem_carrier.1 hx
      exact hGr i t
  exact ⟨D, η, hη, fun i t => (hD (L.apply_mem_carrier i t)).trans (hG i t), hDh.trans hGh⟩

/-- An increasing change of parameter between components of smooth links is smooth, with positive
derivative. -/
theorem contDiff_of_comp (B : Tube L) {K : Link (𝓡 3) M n'} {i : Fin n'} {k : Fin n} {θ : ℝ ≃o ℝ}
    (h : ∀ t, K i t = L k (θ t)) : ContDiff ℝ ∞ θ ∧ ∀ t, 0 < deriv θ t := by
  have hθ : ContDiff ℝ ∞ θ := by
    refine contMDiff_iff_contDiff.1 fun t => ?_
    have hB : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (B k) (θ t, 0) := by
      rw [← B.circleTube_comp_exp]
      exact ((isLocalDiffeomorphAt_circleExp (θ t)).prodMap
        ((Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞).isLocalDiffeomorph 0)).comp (K := 𝓡 3) (P := M)
        (B.isLocalDiffeomorph_circleTube k _)
    have hK : B k (θ t, 0) = K i t := by rw [B.core, h]
    have h1 := hB.localInverse_contMDiffAt
    rw [hK] at h1
    refine (contMDiffAt_fst.comp t (h1.comp t (K.contMDiff i t))).congr_of_eventuallyEq ?_
    have hc : ContinuousAt (fun s => (θ s, (0 : ℂ))) t := by fun_prop
    filter_upwards [hc.eventually hB.localInverse_eventuallyEq_left] with s hs
    rw [Function.comp_apply, Function.comp_apply, h, ← B.core]
    exact (congrArg Prod.fst hs).symm
  refine ⟨hθ, fun t => (θ.monotone.deriv_nonneg).lt_of_ne fun h0 => K.mfderiv_ne_zero i t ?_⟩
  refine ContinuousLinearMap.ext_ring ?_
  rw [show K i = fun s => L k (θ s) from funext h]
  exact (Link.mfderiv_comp_reparam L k hθ t).trans (by rw [← h0, zero_smul]; rfl)

/-- The 3-sphere, the unit sphere of `ℝ⁴`. -/
private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- A diffeomorphism of the sphere preserves the standard orientation exactly when it has local
degree one everywhere. -/
theorem preserves_iff (f : S3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ S3) :
    (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) f ↔
      PreservesSphereOrientation f.toHomeomorph :=
  (BordismPresentation.ModularFunctor.preserves_iff_homeomorphPreserves f).trans
    homeomorphPreserves_iff_preservesSphereOrientation

variable {l l' : ℕ} {K : Link (𝓡 3) S3 l} {K' : Link (𝓡 3) S3 l'}

/-- **Homeomorphisms may be replaced by diffeomorphisms.**  Two oriented links of the 3-sphere are
equivalent exactly when, for some bijection `σ` of the indices, an orientation-preserving
diffeomorphism of the sphere carries the `a`-th component to the `σ a`-th component of the other
link, as an oriented knot. -/
theorem orientedLinkEquivalent_iff_exists_diffeomorph :
    OrientedLinkEquivalent K K' ↔ ∃ (f : S3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ S3) (σ : Fin l ≃ Fin l'),
      (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) f ∧
        ∀ a, (K'.component (σ a)).IsReparametrization ((K.component a).mapDiffeo f) := by
  constructor
  · rintro ⟨g, σ, θ, hg, hθ, h⟩
    obtain ⟨B⟩ := Tube.nonempty_sphere K
    obtain ⟨A⟩ := Tube.nonempty_sphere K'
    obtain ⟨D, η, hη, hD, hDh⟩ := exists_diffeomorph B A σ.injective g hθ h
    have : ConnectedSpace S3 := Subtype.connectedSpace
      (isConnected_sphere (by
        rw [← Module.finrank_eq_rank]
        exact_mod_cast (by simp : 1 < Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)))) 0 zero_le_one)
    refine ⟨D, σ, ?_, fun a => ⟨1, fun _ => η a, fun i => ?_⟩⟩
    · exact (BordismPresentation.ModularFunctor.preserves_iff_homeomorphPreserves D).2
        ((homeomorphPreserves_iff_preservesSphereOrientation.2 hg).of_homotopic (m := 2) one_le_two
          hDh.symm)
    · obtain ⟨h1, h2⟩ := contDiff_of_comp A (K := K.mapDiffeo D) (i := a) (k := σ a) (hD a)
      exact ⟨h1, h2, hη a, hD a⟩
  · rintro ⟨f, σ, hf, h⟩
    choose τ θ hθ using h
    choose ψ hψ using fun a => exists_inverse_reparam (hθ a 0).1 (hθ a 0).2.1 (hθ a 0).2.2.1
    exact ⟨f.toHomeomorph, σ, fun a => (strictMono_of_deriv_pos (hθ a 0).2.1).orderIsoOfRightInverse
      _ (ψ a) (hψ a).2.2.2.1, (preserves_iff f).1 hf, fun a => (hθ a 0).2.2.1,
      fun a => (hθ a 0).2.2.2⟩

/-- **Equivalence is isotopy.**  Two oriented links of the 3-sphere with equally many components are
equivalent exactly when they are smoothly isotopic up to the numbering of the components. -/
theorem orientedLinkEquivalent_iff_equivalent {K' : Link (𝓡 3) S3 l} :
    OrientedLinkEquivalent K K' ↔ K.Equivalent K' := by
  constructor
  · intro h
    obtain ⟨f, σ, hf, h⟩ := orientedLinkEquivalent_iff_exists_diffeomorph.1 h
    choose τ θ hθ using h
    have h1 : K'.IsReparametrization (K.mapDiffeo f) := ⟨σ, fun a => θ a 0, fun a => hθ a 0⟩
    exact (K.isotopicB_mapDiffeo_sphere f hf).symm.equivalent.trans h1.equivalent.symm
  · rintro ⟨σ, hσ⟩
    obtain ⟨ψ, hψ, h0, h1⟩ := hσ.exists_diffeomorph_family_sphere
    refine ⟨(ψ 1).toHomeomorph, σ.symm, fun _ => OrderIso.refl ℝ, ?_, fun _ _ => rfl, fun i t => ?_⟩
    · exact Sphere.isOrientationPreserving_of_isotopy isOpen_univ
        (h := fun p => ψ p.2 p.1)
        (hψ.continuous.comp ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst))
        (fun t => (ψ t).injective) (fun x => by simp [h0]) fun _ => by simp
    · rw [OrderIso.refl_apply, ← h1]
      show ψ 1 (K i t) = ψ 1 (K (σ (σ.symm i)) t)
      rw [σ.apply_symm_apply]

end Checks.OrientedLinkEquivalence
