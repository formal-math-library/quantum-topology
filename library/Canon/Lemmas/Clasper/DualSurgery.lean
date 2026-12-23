/-
Surgery along the dual link: a manifold is recovered from the result of a surgery along framed
solid tori by the surgery along the new solid tori.
-/
import Canon.Lemmas.Clasper.SurgeryHausdorff
import Canon.Lemmas.Clasper.TurnOver
import Canon.Lemmas.Manifold.LocalRightInverse
import Canon.Lemmas.Manifold.Orientation.PreservesAt

/-!
# Surgery along the dual link

Let `f` and the new solid tori `ν x` present an oriented manifold `M'` as the result of the
surgery on `M` along framed solid tori `κ x` (`Clasper.IsFramedSurgery`).  The cores of the new
solid tori form the dual link in `M'`, and the surgery along it gives `M` back: the new solid
tori, shrunk to half their radius, are framed solid tori in `M'`, and the inverse of `f`,
together with the solid tori `κ x` turned over and shrunk, presents `M` as the result of the
surgery along them.

## Main definitions and results

* `Clasper.halfDisc`: the map `(s, v) ↦ (s, v / 2)` of `ℝ × ℂ`.
* `Clasper.IsFramedSurgery.image_compl_tubeCores_eq`: the map of a surgery carries the
  complement of the link onto the complement of the dual link.
* `Clasper.IsFramedSurgery.exists_isFramedSurgery_dual`: the surgery along the dual link gives
  the manifold back.
-/

open Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace Clasper

/-- The map `(s, v) ↦ (s, v / 2)` of `ℝ × ℂ`, which shrinks the solid torus `‖v‖ ≤ 1` to half
its radius. -/
def halfDisc (q : ℝ × ℂ) : ℝ × ℂ := (q.1, (1 / 2 : ℝ) • q.2)

/-- The map `Clasper.halfDisc` is smooth. -/
theorem contDiff_halfDisc : ContDiff ℝ ∞ halfDisc :=
  contDiff_fst.prodMk (contDiff_snd.const_smul (1 / 2 : ℝ))

/-- The map `Clasper.halfDisc` halves the norm of the disc coordinate. -/
theorem norm_halfDisc_snd (q : ℝ × ℂ) : ‖(halfDisc q).2‖ = ‖q.2‖ / 2 := by
  simp only [halfDisc, norm_smul, Real.norm_eq_abs]
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  ring

/-- The map `Clasper.halfDisc` preserves the standard orientation of `ℝ × ℂ`. -/
theorem preservesAt_halfDisc (z : ℝ × ℂ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex)
      halfDisc z := by
  have hd : HasFDerivAt halfDisc
      ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod ((1 / 2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℂ)) z :=
    hasFDerivAt_fst.prodMk (hasFDerivAt_snd.const_smul (1 / 2 : ℝ))
  refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
  rw [hd.fderiv]
  have h3 : (((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
      ((1 / 2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℂ) : ℝ × ℂ →L[ℝ] ℝ × ℂ) : ℝ × ℂ →ₗ[ℝ] ℝ × ℂ) =
      LinearMap.prodMap LinearMap.id ((1 / 2 : ℝ) • LinearMap.id) := by
    ext p <;> simp
  rw [ContinuousLinearMap.det, h3, LinearMap.det_prodMap, LinearMap.det_id, LinearMap.det_smul,
    LinearMap.det_id, Complex.finrank_real_complex]
  norm_num

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' 1 M'] {o' : Manifold.Orientation I' M'} {ι : Type*}
  {κ : ι → ℝ × ℂ → M} {f : M → M'} {ν : ι → ℝ × ℂ → M'}

/-- The map of a surgery carries the complement of the link onto the complement of the cores of
the new solid tori. -/
theorem IsFramedSurgery.image_compl_tubeCores_eq (h : IsFramedSurgery o κ o' f ν) :
    f '' (GraphClasper.tubeCores κ)ᶜ = (GraphClasper.tubeCores ν)ᶜ := by
  obtain ⟨hκ, -, -, -, -, -, -, hcore, hcover, hswap⟩ := h
  apply Subset.antisymm
  · intro y hy hyc
    obtain ⟨x, hx⟩ := mem_iUnion.1 hyc
    obtain ⟨s, rfl⟩ := hx
    exact hcore x s hy
  · intro y hy
    rcases eq_univ_iff_forall.1 hcover y with hy' | hy'
    · exact hy'
    · obtain ⟨x, hx⟩ := mem_iUnion.1 hy'
      obtain ⟨⟨s, v⟩, ⟨-, hv⟩, rfl⟩ := hx
      have hv0 : v ≠ 0 := by
        rintro rfl
        exact hy (mem_iUnion.2 ⟨x, s, rfl⟩)
      have hr : ‖v‖ ∈ Ioo (0 : ℝ) 1 := ⟨norm_pos_iff.2 hv0, by simpa using hv⟩
      have h1 := hswap x (Complex.arg v) (-s) ‖v‖ hr
      rw [neg_neg, Complex.norm_mul_exp_arg_mul_I] at h1
      refine ⟨_, hκ.notMem_tubeCores x _ ?_ ?_, h1⟩
      · exact mul_ne_zero (Complex.ofReal_ne_zero.2 hr.1.ne') (Complex.exp_ne_zero _)
      · rw [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one, norm_norm]
        exact hr.2.le

end General

section Dual

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') 1 M']
  {ι : Type*} {o : Manifold.Orientation 𝓘(ℝ, E) M} {o' : Manifold.Orientation 𝓘(ℝ, E') M'}
  {κ : ι → ℝ × ℂ → M} {f : M → M'} {ν : ι → ℝ × ℂ → M'}

/-- **Surgery along the dual link gives the manifold back.**  If `f` and the new solid tori
`ν x` present `M'` as the result of the surgery on a Hausdorff manifold `M` along the solid
tori `κ x`, the manifolds being without boundary, then the new solid tori shrunk to half their
radius are framed solid tori in `M'`, and the inverse `g` of `f` on the complement of their
cores, with the solid tori `κ x` turned over and shrunk, presents `M` as the result of the
surgery along them. -/
theorem IsFramedSurgery.exists_isFramedSurgery_dual (h : IsFramedSurgery o κ o' f ν) :
    ∃ g : M' → M, (∀ p, p ∉ GraphClasper.tubeCores κ → g (f p) = p) ∧
      IsFramedSurgery o' (fun x => ν x ∘ halfDisc) o g fun x => κ x ∘ turnOver ∘ halfDisc := by
  have hκ := h.1
  have hC : IsClosed (GraphClasper.tubeCores κ) := hκ.isCompact_tubeCores.isClosed
  have himg := h.image_compl_tubeCores_eq
  obtain ⟨-, hf, hinj, hor, hν, hνor, hνinj, hcore, hcover, hswap⟩ := id h
  have hball : IsOpen ((univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1) :=
    isOpen_univ.prod Metric.isOpen_ball
  have hsub : (univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1 ⊆ univ ×ˢ Metric.closedBall (0 : ℂ) 1 :=
    prod_mono subset_rfl Metric.ball_subset_closedBall
  have hTO : ContDiff ℝ ∞ turnOver := contDiff_turn true
  have hTOp : ∀ z : ℝ × ℂ,
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).PreservesAt
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex)
        turnOver z := fun z => preservesAt_turn true z
  -- the inverse of `f` on the image of the complement of the link
  obtain ⟨g, hg⟩ : ∃ g : M' → M, ∀ p ∈ (GraphClasper.tubeCores κ)ᶜ, g (f p) = p := by
    rcases isEmpty_or_nonempty M with hM | hM
    · have hM' : IsEmpty M' := ⟨fun y => by
        rcases eq_univ_iff_forall.1 hcover y with ⟨p, -, -⟩ | hy
        · exact hM.false p
        · obtain ⟨x, -⟩ := mem_iUnion.1 hy
          exact hM.false (κ x (0, 0))⟩
      exact ⟨fun y => isEmptyElim y, fun p => isEmptyElim p⟩
    · exact ⟨Function.invFunOn f (GraphClasper.tubeCores κ)ᶜ, fun p hp =>
        hinj.leftInvOn_invFunOn hp⟩
  have hmem : ∀ y ∈ (GraphClasper.tubeCores ν)ᶜ, ∃ p ∈ (GraphClasper.tubeCores κ)ᶜ, f p = y := by
    intro y hy
    rw [← himg] at hy
    exact hy
  -- the shrunk solid tori lie in the open solid tori
  have hhalf : ∀ q : ℝ × ℂ, q ∈ (univ : Set ℝ) ×ˢ Metric.closedBall (0 : ℂ) 1 →
      halfDisc q ∈ (univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1 := by
    intro q hq
    refine ⟨mem_univ _, ?_⟩
    rw [mem_ball_zero_iff, norm_halfDisc_snd]
    have := mem_closedBall_zero_iff.1 hq.2
    linarith
  have hturn : ∀ q : ℝ × ℂ, q ∈ (univ : Set ℝ) ×ˢ Metric.closedBall (0 : ℂ) 1 →
      turnOver (halfDisc q) ∈ (univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1 := by
    intro q hq
    refine ⟨mem_univ _, ?_⟩
    have h1 : ‖(turnOver (halfDisc q)).2‖ = ‖(halfDisc q).2‖ := RCLike.norm_conj _
    rw [mem_ball_zero_iff, h1, norm_halfDisc_snd]
    have := mem_closedBall_zero_iff.1 hq.2
    linarith
  have hcores' : GraphClasper.tubeCores (fun x => ν x ∘ halfDisc) = GraphClasper.tubeCores ν := by
    unfold GraphClasper.tubeCores
    simp [halfDisc]
  have hexp : ∀ a : ℝ, Complex.exp (((-a : ℝ) : ℂ) * Complex.I) =
      (Complex.exp ((a : ℂ) * Complex.I))⁻¹ := fun a => by
    rw [← Complex.exp_neg]
    congr 1
    push_cast
    ring
  refine ⟨g, fun p hp => hg p hp, ⟨hκ.1, fun x => ?_, fun x q hq => ?_,
    fun x x' q hq q' hq' => ?_⟩, ?_⟩
  · exact (hν x).comp contDiff_halfDisc.contMDiff.contMDiffOn fun q hq => hhalf q hq
  · have hq' := hhalf q (hsub hq)
    exact Manifold.Orientation.PreservesAt.comp (hνor x _ hq') (preservesAt_halfDisc q)
      (((hν x).contMDiffAt (hball.mem_nhds hq')).mdifferentiableAt (by simp))
      (contDiff_halfDisc.contMDiff.mdifferentiableAt (by simp))
  · refine (hνinj x x' _ (hhalf q hq) _ (hhalf q' hq')).trans
      (and_congr_right fun _ => and_congr ?_ Iff.rfl)
    exact (smul_right_injective ℂ (by norm_num : (1 / 2 : ℝ) ≠ 0)).eq_iff
  · rw [IsTubeRegluing, hcores']
    refine ⟨fun y hy => ?_, fun y hy y' hy' e => ?_, fun y hy => ?_, fun x => ?_,
      fun x q hq => ?_, fun x x' q hq q' hq' => ?_, fun x s => ?_, ?_, fun x t φ r hr => ?_⟩
    · obtain ⟨p, hp, rfl⟩ := hmem y hy
      have hopen : (GraphClasper.tubeCores κ)ᶜ ∈ 𝓝 p := hC.isOpen_compl.mem_nhds hp
      have h1 : ContMDiffAt 𝓘(ℝ, E') 𝓘(ℝ, E) ∞ g (f p) :=
        Manifold.contMDiffAt_of_comp_eventuallyEq (by simp) (hf.contMDiffAt hopen)
          (Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (hor p hp)) contMDiffAt_id
          (Filter.eventually_of_mem hopen fun z hz => hg z hz)
      exact h1.contMDiffWithinAt
    · obtain ⟨p, hp, rfl⟩ := hmem y hy
      obtain ⟨p', hp', rfl⟩ := hmem y' hy'
      rw [hg p hp, hg p' hp'] at e
      rw [e]
    · obtain ⟨p, hp, rfl⟩ := hmem y hy
      have hopen : (GraphClasper.tubeCores κ)ᶜ ∈ 𝓝 p := hC.isOpen_compl.mem_nhds hp
      have hfp : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f p := hf.contMDiffAt hopen
      have hgp : ContMDiffAt 𝓘(ℝ, E') 𝓘(ℝ, E) ∞ g (f p) :=
        Manifold.contMDiffAt_of_comp_eventuallyEq (by simp) hfp
          (Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (hor p hp)) contMDiffAt_id
          (Filter.eventually_of_mem hopen fun z hz => hg z hz)
      have hid : o.PreservesAt o (g ∘ f) p :=
        (Manifold.Orientation.preservesAt_id o p).congr_of_eventuallyEq
          (Filter.eventually_of_mem hopen fun z hz => (hg z hz).symm)
      exact Manifold.Orientation.PreservesAt.of_comp_right (hor p hp) hid
        (hgp.mdifferentiableAt (by simp)) (hfp.mdifferentiableAt (by simp))
    · exact (hκ.2.1 x).comp (hTO.comp contDiff_halfDisc).contMDiff.contMDiffOn
        fun q hq => hsub (hturn q (hsub hq))
    · have hq' := hturn q (hsub hq)
      have h1 := (hTOp (halfDisc q)).comp (preservesAt_halfDisc q)
        (hTO.contMDiff.mdifferentiableAt (by simp))
        (contDiff_halfDisc.contMDiff.mdifferentiableAt (by simp))
      have hnhds := Filter.mem_of_superset (hball.mem_nhds hq') hsub
      exact Manifold.Orientation.PreservesAt.comp (hκ.2.2.1 x _ hq') h1
        (((hκ.2.1 x).contMDiffAt hnhds).mdifferentiableAt (by simp))
        ((hTO.comp contDiff_halfDisc).contMDiff.mdifferentiableAt (by simp))
    · refine (hκ.2.2.2 x x' _ (hsub (hturn q (hsub hq))) _ (hsub (hturn q' (hsub hq')))).trans
        (and_congr_right fun _ => and_congr ?_ ?_)
      · exact (starRingEnd ℂ).injective.eq_iff.trans
          (smul_right_injective ℂ (by norm_num : (1 / 2 : ℝ) ≠ 0)).eq_iff
      · show Complex.exp (((-q.1 : ℝ) : ℂ) * Complex.I) =
            Complex.exp (((-q'.1 : ℝ) : ℂ) * Complex.I) ↔ _
        rw [hexp, hexp, inv_inj]
    · rintro ⟨y, hy, hys⟩
      obtain ⟨p, hp, rfl⟩ := hmem y hy
      rw [hg p hp] at hys
      refine hp (mem_iUnion.2 ⟨x, -s, ?_⟩)
      rw [hys]
      simp [turnOver, halfDisc]
    · rw [eq_univ_iff_forall]
      intro p
      by_cases hp : p ∈ GraphClasper.tubeCores κ
      · obtain ⟨x, hx⟩ := mem_iUnion.1 hp
        obtain ⟨t, rfl⟩ := hx
        refine Or.inr (mem_iUnion.2 ⟨x, (-t, 0), ⟨mem_univ _, by simp⟩, ?_⟩)
        simp [turnOver, halfDisc]
      · refine Or.inl ⟨f p, ?_, hg p hp⟩
        rw [← himg]
        exact ⟨p, hp, rfl⟩
    · have hr2 : r / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hr.1], by linarith [hr.2]⟩
      have h1 := hswap x φ (-t) (r / 2) hr2
      rw [neg_neg] at h1
      have e1 : halfDisc (t, (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) =
          (t, ((r / 2 : ℝ) : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) := by
        refine Prod.ext rfl ?_
        simp only [halfDisc, Complex.real_smul]
        push_cast
        ring
      have e2 : turnOver (halfDisc (-φ, (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))) =
          (φ, ((r / 2 : ℝ) : ℂ) * Complex.exp (((-t : ℝ) : ℂ) * Complex.I)) := by
        refine Prod.ext (neg_neg φ) ?_
        simp only [turnOver, halfDisc, Complex.real_smul, map_mul, Complex.conj_ofReal,
          ← Complex.exp_conj, Complex.conj_I]
        push_cast
        ring_nf
      have hp : κ x (φ, ((r / 2 : ℝ) : ℂ) * Complex.exp (((-t : ℝ) : ℂ) * Complex.I)) ∉
          GraphClasper.tubeCores κ := by
        refine hκ.notMem_tubeCores x _ ?_ ?_
        · exact mul_ne_zero (Complex.ofReal_ne_zero.2 hr2.1.ne') (Complex.exp_ne_zero _)
        · rw [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
            Real.norm_of_nonneg hr2.1.le]
          exact hr2.2.le
      show g (ν x (halfDisc (t, (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)))) =
        κ x (turnOver (halfDisc (-φ, (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))))
      rw [e1, e2, ← h1, hg _ hp]

end Dual

end Clasper
