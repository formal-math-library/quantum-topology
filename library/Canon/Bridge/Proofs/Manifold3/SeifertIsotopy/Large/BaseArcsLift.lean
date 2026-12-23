/-
A system of arcs in the space of fibres gives a system of vertical bands and tori.
-/
import Canon.Bridge.Proofs.Manifold3.SeifertIsotopy.Large.Setting
import Canon.Lemmas.Manifold3.SeifertIsotopy.ArcSystem
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Large.TubeOverDisc
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Examples

/-!
# The system over an arc system

The fibres over the strips of an arc system outside the disc of a tube about a regular fibre are
bands, and those over its discs are fibred solid tori.

## Main results

* `Manifold3.SeifertIsotopy.isBand_of_isOpenEmbedding`: open embeddings of the thickened annulus
  are bands.
* `Manifold3.SeifertIsotopy.exists_torusSystem_of_arcSystem`: the system.
-/

open Set Function Topology Metric
open scoped unitInterval Manifold

noncomputable section

namespace Manifold3.SeifertIsotopy

open NormalSurfaces.AnnulusCut (IsBand)

/-- An open embedding of the thickened annulus in a space is a band. -/
theorem isBand_of_isOpenEmbedding {X : Type} [TopologicalSpace X] {c : (Circle × I) × ℝ → X}
    (hc : IsOpenEmbedding c) : IsBand c := by
  refine IsBand.of_collar hc fun p => ?_
  have : Nonempty ((Circle × I) × ℝ) := ⟨(p, 0)⟩
  have h := Canon.OpenPartialHomeomorph.mem_manifoldBoundary_iff (n := 3)
    (hc.toOpenPartialHomeomorph c) (x := (p, (0 : ℝ))) (mem_univ _)
  rw [IsOpenEmbedding.toOpenPartialHomeomorph_apply] at h
  rw [← h, Canon.IsTopologicalManifoldWithBoundary.mem_manifoldBoundary_prod_real_iff
    Canon.Annulus.manifold, Canon.Annulus.mem_boundary_iff]
  simp only [← Subtype.coe_inj (a := p.2), Icc.coe_zero, Icc.coe_one]

variable {M : Type} [TopologicalSpace M] [T2Space M] {S : SeifertFibration M} {T : S.FibredTube}
  {φ : ℂ × Circle → M}

omit [T2Space M] in
/-- A tube extended to an open tube lies over the closed unit disc of the chart of that tube, and
its open part over the open one. -/
theorem exists_tubeDiscChart (hφ : S.IsTube T.p 1 φ)
    (hT : ∀ a, T.toFun a = φ ((a.1 : ℂ), a.2)) :
    IsOpenEmbedding (fun v => S.fibreMk (φ (v, 1))) ∧
      range T.toFun = S.fibreMk ⁻¹' ((fun v => S.fibreMk (φ (v, 1))) '' closedBall 0 1) ∧
      T.openPart = S.fibreMk ⁻¹' ((fun v => S.fibreMk (φ (v, 1))) '' ball 0 1) := by
  obtain ⟨j, hj, hjφ, hjr⟩ := hφ.exists_chart
  have hjv : (fun v => S.fibreMk (φ (v, 1))) = j := funext fun v => by
    rw [← hjφ]
    simp [tubeProj]
  rw [hjv]
  have key : ∀ (P : ℝ → Prop) (s : Set ℂ), (∀ v, v ∈ s ↔ P ‖v‖) → (∀ v : ℂ, P ‖v‖ → ‖v‖ ≤ 1) →
      T.toFun '' {a : closedBall (0 : ℂ) 1 × Circle | P ‖(a.1 : ℂ)‖} = S.fibreMk ⁻¹' (j '' s) := by
    intro P s hs hP
    ext x
    constructor
    · rintro ⟨a, ha, rfl⟩
      refine ⟨tubeProj T.p 1 ((a.1 : ℂ), a.2), (hs _).2 ?_, by rw [hjφ, hT]⟩
      rw [norm_tubeProj, pow_one]
      exact ha
    · rintro ⟨v, hv, hvx⟩
      obtain ⟨a, rfl⟩ : x ∈ range φ := hjr ▸ ⟨v, hvx⟩
      rw [← hjφ] at hvx
      have hn : P ‖a.1‖ := by
        have := (hs _).1 (hj.injective hvx ▸ hv)
        rwa [norm_tubeProj, pow_one] at this
      exact ⟨(⟨a.1, mem_closedBall_zero_iff.2 (hP _ hn)⟩, a.2), hn, hT _⟩
  refine ⟨hj, ?_, key (· < 1) _ (fun v => mem_ball_zero_iff) fun v hv => hv.le⟩
  rw [← key (· ≤ 1) _ (fun v => mem_closedBall_zero_iff) fun v hv => hv, ← image_univ]
  exact congrArg _ (eq_univ_of_forall fun a => mem_closedBall_zero_iff.1 a.1.2).symm

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- **The system over an arc system.** -/
theorem exists_torusSystem_of_arcSystem (hφ : S.IsTube T.p 1 φ)
    (hT : ∀ a, T.toFun a = φ ((a.1 : ℂ), a.2)) {C : Set (Quotient S.fibres)}
    (hC : ∀ b, b ∉ C → b ∈ S.regularPart)
    (A : ArcSystem (fun v => S.fibreMk (φ (v, 1))) C) :
    ∃ W : TorusSystem S T,
      (W.frame ∩ range T.toFun ⊆ S.fibreMk ⁻¹' A.endSet) ∧
      ∀ i, ∃ ε > (0 : ℝ), ∃ a b : ℝ → Circle, IsOpenEmbedding a ∧ IsOpenEmbedding b ∧
        ∀ z (t : I) s, ((t : ℝ) ≤ ε →
            S.fibres (φ (((1 + (t : ℝ) : ℝ) : ℂ) * a s, 1)) (W.band i ((z, t), s))) ∧
          (1 - ε ≤ (t : ℝ) →
            S.fibres (φ (((2 - (t : ℝ) : ℝ) : ℂ) * b s, 1)) (W.band i ((z, t), s))) := by
  obtain ⟨hJ, hclosed, hopen⟩ := exists_tubeDiscChart hφ hT
  choose c hc hcr hcm using fun i => exists_planeProduct (A.isOpenEmbedding_strip i)
    (range_subset_iff.2 fun q => hC _ (A.strip_notMem i q))
  have houtc : ∀ i q, c i q ∈ (T.openPartᶜ : Set M) ↔ q.1.1 ∈ Icc (0 : ℝ) 1 := fun i q => by
    rw [mem_compl_iff, hopen, mem_preimage, hcm, A.strip_mem_ball_iff, not_not]
  let g : ∀ i, (Circle × I) × ℝ → (T.openPartᶜ : Set M) := fun i q =>
    ⟨c i (((q.1.2 : ℝ), q.2), q.1.1), (houtc i _).2 q.1.2.2⟩
  have hg : ∀ i, IsOpenEmbedding (g i) := fun i => by
    let κ : (Circle × I) × ℝ ≃ₜ (c i ⁻¹' (T.openPartᶜ : Set M)) :=
      { toFun := fun q => ⟨(((q.1.2 : ℝ), q.2), q.1.1), (houtc i _).2 q.1.2.2⟩
        invFun := fun q => ((q.1.2, ⟨q.1.1.1, (houtc i _).1 q.2⟩), q.1.1.2)
        left_inv := fun q => rfl
        right_inv := fun q => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    exact ((hc i).restrictPreimage _).comp κ.isOpenEmbedding
  choose V hVc hVo using fun j => exists_fibredTube_disc (A.isOpenEmbedding_disc j)
    fun v hv => hC _ (A.disc_notMem j v hv)
  have hmid : S.fibreMk ⁻¹' A.arcSet = ⋃ i, range fun a => (g i (a, 0) : M) := by
    ext x
    simp only [ArcSystem.arcSet, mem_preimage, mem_iUnion, mem_image, mem_range]
    constructor
    · rintro ⟨i, t, ht, hx⟩
      have hx' : x ∈ range (c i) := by
        rw [hcr i]
        exact ⟨_, hx⟩
      obtain ⟨q, rfl⟩ := hx'
      rw [hcm, (A.isOpenEmbedding_strip i).injective.eq_iff] at hx
      exact ⟨i, (q.2, ⟨t, ht⟩), by show c i ((t, 0), q.2) = _; rw [hx]⟩
    · rintro ⟨i, ⟨z, t⟩, rfl⟩
      exact ⟨i, t, t.2, (hcm i (((t : ℝ), 0), z)).symm⟩
  let W : TorusSystem S T :=
    { annuli := A.arcs
      band := g
      isBand_band := fun i => isBand_of_isOpenEmbedding (hg i)
      disjoint_band := fun i j hij => disjoint_left.2 fun x ⟨q, hq⟩ ⟨q', hq'⟩ => by
        have h1 : A.strip i (q.1.2, q.2) = A.strip j (q'.1.2, q'.2) := by
          rw [← hcm i ((_, _), q.1.1), ← hcm j ((_, _), q'.1.1)]
          exact congrArg (fun y : (T.openPartᶜ : Set M) => S.fibreMk y) (hq.trans hq'.symm)
        exact disjoint_left.1 (A.disjoint_strip hij) ⟨_, ⟨q.1.2.2, trivial⟩, h1⟩
          ⟨_, ⟨q'.1.2.2, trivial⟩, rfl⟩
      fibre_band := fun i t s => by
        refine ⟨c i (((t : ℝ), s), 1), Set.ext fun x => ⟨?_, fun hx => ?_⟩⟩
        · rintro ⟨z, rfl⟩
          exact S.fibreMk_eq_iff.1 ((hcm i (((t : ℝ), s), z)).trans (hcm i (((t : ℝ), s), 1)).symm)
        · have hx' : S.fibreMk x = A.strip i (t, s) := (S.fibreMk_eq_iff.2 hx).trans (hcm i _)
          obtain ⟨q, rfl⟩ : x ∈ range (c i) := by
            rw [hcr i]
            exact ⟨_, hx'.symm⟩
          rw [hcm, (A.isOpenEmbedding_strip i).injective.eq_iff] at hx'
          exact ⟨q.2, by show c i (((t : ℝ), s), q.2) = _; rw [← hx']⟩
      pieces := A.pieces
      piece := V
      piece_subset := fun j => by
        rw [hVc, hopen, ← preimage_compl]
        exact preimage_mono (disjoint_left.1 (A.disjoint_ball j))
      cover := by
        simp only [hVc, hopen, ← preimage_compl, ← preimage_iUnion]
        exact preimage_mono A.cover
      openPart_subset := fun j => by
        rw [hVo, hclosed, ← hmid, ← preimage_union, ← preimage_compl]
        exact preimage_mono (A.ball_subset j)
      frontier_subset := fun j => by
        rw [hVc, hVo, hclosed, ← hmid, ← preimage_union, ← preimage_sdiff,
          ← image_sdiff (A.isOpenEmbedding_disc j).injective, closedBall_sdiff_ball]
        exact preimage_mono (A.sphere_subset j)
      inter_subset := fun j k hjk => by
        beta_reduce
        rw [hVc, hVc, ← hmid, ← preimage_inter]
        exact preimage_mono (A.inter_subset hjk) }
  refine ⟨W, ?_, fun i => ?_⟩
  · rw [TorusSystem.frame, ← hmid, hclosed, ← preimage_inter]
    exact preimage_mono (A.arcSet_inter_subset hJ)
  · obtain ⟨ε, hε, a, b, ha, hb, hab⟩ := A.radial i
    exact ⟨ε, hε, a, b, ha, hb, fun z t s =>
      ⟨fun ht => S.fibreMk_eq_iff.1
          (((hab t s).1 ⟨t.2.1, ht⟩).symm.trans (hcm i (((t : ℝ), s), z)).symm),
        fun ht => S.fibreMk_eq_iff.1
          (((hab t s).2 ⟨ht, t.2.2⟩).symm.trans (hcm i (((t : ℝ), s), z)).symm)⟩⟩

end Manifold3.SeifertIsotopy

end
