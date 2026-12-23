/-
One torus slid along a disc to a prescribed parallel.
-/
import Canon.Lemmas.DiscEmbedding.Grope.Slide.Moves
import Canon.Lemmas.DiscEmbedding.Grope.Slide.Strip
import Canon.Lemmas.Manifold.MovePoints
import Mathlib.LinearAlgebra.Complex.Determinant
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Sliding one dual torus

A framed torus which meets plumbed discs only over its point `0`, where its fibre lies in the disc
`j`, slides along that disc, missing any finite set, until near `0` it is, after possibly
conjugating its two coordinates, the product of a fibre and a small disc about any given point of
the disc `j` off the double points.

## Main results

* `DiscEmbedding.PlumbedDiscs.notMem_centres`: the torus meets the disc off the double points.
* `DiscEmbedding.PlumbedDiscs.exists_slide`: the slide.
-/

open Set Metric Function Filter Complex
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

/-- The change of coordinates as a linear map. -/
def flipCLM (b : Bool) : ℂ →L[ℝ] ℂ :=
  if b then ContinuousLinearMap.id ℝ ℂ else (conjCLE : ℂ →L[ℝ] ℂ)

/-- Its values. -/
theorem flipCLM_apply (b : Bool) (z : ℂ) : flipCLM b z = sheetFlip b z := by
  cases b <;> simp [flipCLM, sheetFlip]

/-- Its determinant. -/
theorem det_flipCLM (b : Bool) : (flipCLM b).det = if b then 1 else -1 := by
  cases b
  · exact det_conjAe
  · exact LinearMap.det_id

/-- One of the two changes of coordinates makes an injective map preserve the orientation. -/
theorem exists_det_comp_flip_pos {A : ℂ →L[ℝ] ℂ} (hA : Injective A) (b : Bool) :
    ∃ s, 0 < (A.comp ((flipCLM s).comp (flipCLM b))).det := by
  have hd : ∀ f g : ℂ →L[ℝ] ℂ, (f.comp g).det = f.det * g.det := fun f g => LinearMap.det_comp _ _
  have hne : A.det ≠ 0 :=
    (LinearEquiv.isUnit_det' (LinearEquiv.ofBijective (A : ℂ →ₗ[ℝ] ℂ)
      ⟨hA, LinearMap.injective_iff_surjective.1 hA⟩)).ne_zero
  rcases hne.lt_or_gt with h | h
  · exact ⟨!b, by cases b <;> simp [hd, det_flipCLM, h]⟩
  · exact ⟨b, by cases b <;> simp [hd, det_flipCLM, h]⟩

/-- The origin is the only period of norm less than one. -/
theorem eq_zero_of_mem_gaussLattice {z : ℂ} (hz : z ∈ gaussLattice) (h : ‖z‖ < 1) : z = 0 := by
  obtain ⟨⟨m, hm⟩, n, hn⟩ := mem_gaussLattice.1 hz
  have h0 : ∀ k : ℤ, |(k : ℝ)| < 1 → (k : ℝ) = 0 := fun k hk => by
    rw [← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff] at hk
    simp [hk]
  apply Complex.ext
  · rw [hm, zero_re]
    exact h0 m (hm ▸ (abs_re_le_norm z).trans_lt h)
  · rw [hn, zero_im]
    exact h0 n (hn ▸ (abs_im_le_norm z).trans_lt h)

/-- The periods are kept by the changes of coordinates. -/
theorem sheetFlip_mem_gaussLattice_iff (b : Bool) (z : ℂ) :
    sheetFlip b z ∈ gaussLattice ↔ z ∈ gaussLattice := by
  cases b
  · simp only [sheetFlip, Bool.false_eq_true, if_false, mem_gaussLattice, conj_re, conj_im]
    refine and_congr_right fun _ => ⟨fun ⟨n, hn⟩ => ⟨-n, ?_⟩, fun ⟨n, hn⟩ => ⟨-n, ?_⟩⟩ <;>
      push_cast <;> linarith
  · simp [sheetFlip]

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [CompleteSpace EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold J ∞ M]

/-- **Normal form of a transverse germ.**  A germ of local diffeomorphism of `ℂ × ℂ` at `0`
which sends the second factor into the plane is brought, after conjugations of its two factors and
by a family supported near its value which keeps the plane, to the exchange of the factors. -/
theorem exists_planeNormalForm {L : ℂ × ℂ → ℂ × ℂ} {y₁ : ℂ}
    (hLs : ∀ᶠ p in 𝓝 (0 : ℂ × ℂ), ContDiffAt ℝ ∞ L p) (hdLi : Injective (fderiv ℝ L 0))
    (hL0 : L 0 = (y₁, 0)) (hfib₁ : ∀ᶠ w in 𝓝 (0 : ℂ), (L (0, w)).2 = 0) (b : Bool)
    {O : Set (ℂ × ℂ)} (hO : IsOpen O) (hc : (y₁, (0 : ℂ)) ∈ O) :
    ∃ Θ : ℝ → ℂ × ℂ → ℂ × ℂ, Manifold.IsSupportedFamily O Θ ∧
      (∀ t z, (Θ t z).2 = 0 ↔ z.2 = 0) ∧ ∃ sa sb : Bool, ∀ᶠ p in 𝓝 (0 : ℂ × ℂ),
        Θ 1 (L (sheetFlip sa p.1, sheetFlip sb p.2)) = (y₁ + sheetFlip b p.2, sheetFlip b p.1) := by
  set dL := fderiv ℝ L 0
  have hdL : HasFDerivAt L dL 0 := (hLs.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  have hdL2 : ∀ w, (dL (0, w)).2 = 0 := fun w => by
    have h1 : HasFDerivAt (fun w => (L (0, w)).2) ((ContinuousLinearMap.snd ℝ ℂ ℂ).comp
        (dL.comp (ContinuousLinearMap.inr ℝ ℂ ℂ))) 0 :=
      (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp 0
        ((show HasFDerivAt L dL (0, (0 : ℂ)) from hdL).comp (f := fun w : ℂ => ((0 : ℂ), w)) 0
          (ContinuousLinearMap.inr ℝ ℂ ℂ).hasFDerivAt)
    exact congrArg (fun A : ℂ →L[ℝ] ℂ => A w)
      (h1.unique ((hasFDerivAt_const (0 : ℂ) 0).congr_of_eventuallyEq hfib₁))
  -- the two blocks are injective
  set A : ℂ →L[ℝ] ℂ :=
    (ContinuousLinearMap.fst ℝ ℂ ℂ).comp (dL.comp (ContinuousLinearMap.inr ℝ ℂ ℂ))
  set B : ℂ →L[ℝ] ℂ :=
    (ContinuousLinearMap.snd ℝ ℂ ℂ).comp (dL.comp (ContinuousLinearMap.inl ℝ ℂ ℂ))
  have hA : Injective A := (injective_iff_map_eq_zero A).2 fun w hw =>
    (Prod.ext_iff.1 (hdLi (a₁ := (0, w)) (a₂ := 0)
      (by rw [map_zero]; exact Prod.ext hw (hdL2 w)))).2
  have hB : Injective B := (injective_iff_map_eq_zero B).2 fun a ha => by
    obtain ⟨w, hw⟩ := (LinearMap.injective_iff_surjective (f := (A : ℂ →ₗ[ℝ] ℂ))).1 hA (dL (a, 0)).1
    exact (Prod.ext_iff.1 (hdLi (a₁ := (a, 0)) (a₂ := (0, w))
      (Prod.ext hw.symm (ha.trans (hdL2 w).symm)))).1
  obtain ⟨sb, hsb⟩ := exists_det_comp_flip_pos hA b
  obtain ⟨sa, hsa⟩ := exists_det_comp_flip_pos hB b
  -- the germ
  let σ : ℂ × ℂ → ℂ × ℂ := fun z =>
    (sheetFlip sa (sheetFlip b z.2), sheetFlip sb (sheetFlip b (z.1 - y₁)))
  set dσ : ℂ × ℂ →L[ℝ] ℂ × ℂ :=
    (((flipCLM sa).comp (flipCLM b)).comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).prod
      (((flipCLM sb).comp (flipCLM b)).comp (ContinuousLinearMap.fst ℝ ℂ ℂ))
  have hσe : σ = fun z => dσ (z - (y₁, 0)) := funext fun z => by simp [σ, dσ, flipCLM_apply]
  have hσd : HasFDerivAt σ dσ (y₁, 0) := by
    rw [hσe]
    exact dσ.hasFDerivAt.comp (y₁, (0 : ℂ)) ((hasFDerivAt_id _).sub_const _)
  have hσc : σ (y₁, 0) = 0 := by rw [hσe]; simp
  have hσsm : ContDiff ℝ ∞ σ := by
    rw [hσe]; exact dσ.contDiff.comp (contDiff_id.sub contDiff_const)
  have hσt : Tendsto σ (𝓝 (y₁, 0)) (𝓝 0) := hσsm.continuous.tendsto' _ _ hσc
  have hψ : ∀ᶠ z in 𝓝 (y₁, (0 : ℂ)), ContDiffAt ℝ ∞ (L ∘ σ) z :=
    (hσt.eventually hLs).mono fun z hz => hz.comp z hσsm.contDiffAt
  have hψd : fderiv ℝ (L ∘ σ) (y₁, 0) = dL.comp dσ :=
    ((show HasFDerivAt L dL (σ (y₁, 0)) by rw [hσc]; exact hdL).comp _ hσd).fderiv
  have hplane : ∀ᶠ y in 𝓝 y₁, ((L ∘ σ) (y, 0)).2 = 0 := by
    have h1 : Tendsto (fun y => (σ (y, 0)).2) (𝓝 y₁) (𝓝 0) :=
      (continuous_snd.comp (hσsm.continuous.comp (Continuous.prodMk_left 0))).tendsto' _ _
        (by simp [σ, sheetFlip_zero])
    filter_upwards [h1.eventually hfib₁] with y hy
    simpa [σ, sheetFlip_zero] using hy
  obtain ⟨Θ₂, hΘ₂, hkeep₂, hΘ₂ψ⟩ := exists_planeGerm (c := (y₁, (0 : ℂ))) rfl hψ
    (by rw [comp_apply, hσc, hL0]) hplane
    (by
      rw [hψd]
      convert hsb using 2
      ext w; simp [A, dσ, flipCLM_apply, sheetFlip_zero])
    (by
      rw [hψd]
      convert hsa using 2
      ext w; simp [B, dσ, flipCLM_apply, sheetFlip_zero])
    hO hc
  obtain ⟨Θ₃, hΘ₃, hinv⟩ := hΘ₂.exists_inverse
  refine ⟨Θ₃, hΘ₃, fun t z => by rw [← hkeep₂ t (Θ₃ t z), (hinv t z).2], sa, sb, ?_⟩
  set e : ℂ × ℂ → ℂ × ℂ := fun p => (y₁ + sheetFlip b p.2, sheetFlip b p.1) with he
  have hec : Continuous e := by
    rw [he]; simp only [← flipCLM_apply]; fun_prop
  have het : Tendsto e (𝓝 0) (𝓝 (y₁, 0)) := hec.tendsto' _ _ (by simp [e, sheetFlip_zero])
  filter_upwards [het.eventually hΘ₂ψ] with p hp
  have hσp : σ (e p) = (sheetFlip sa p.1, sheetFlip sb p.2) := by
    simp [σ, e, sheetFlip_sheetFlip]
  rw [← hσp, ← show Θ₂ 1 (e p) = L (σ (e p)) from hp, (hinv 1 _).1]

namespace PlumbedDiscs

variable {ι : Type*} {D : PlumbedDiscs J M ι} {R : ℂ × ℂ → M} {j : ι} {z₀ : ℂ}

/-- A torus which meets the discs only over its point `0` meets no double point: a local chart
would carry both sheets into the fibre over `0`. -/
theorem notMem_centres (hR : IsTube J gaussLattice R)
    (hmem : ∀ᶠ w in 𝓝 (0 : ℂ), ∀ z, R (z, w) ∈ D.support → z ∈ gaussLattice)
    (h0 : R 0 = D.toFun j (z₀, 0)) :
    z₀ ∉ D.centres j := by
  rintro ⟨pq, h, h'⟩
  have hr := D.radius_pos
  set B : ℂ × ℂ → M := fun p => D.toFun pq.1.1 (pq.1.2 + p.1, p.2)
  have hB0 : B 0 = R 0 := by
    have hp := D.plumbed pq h 0 0 (by simpa) (by simpa)
    simp only [sheetFlip_zero, add_zero] at hp
    rcases h' with h' | h' <;> rw [h0] <;> simp only [B, Prod.fst_zero, Prod.snd_zero, add_zero]
    · rw [h']
    · rw [hp, h']
  have hBd : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) J ∞ B 0 := by
    have hc : ((pq.1.2 + (0 : ℂ × ℂ).1, (0 : ℂ × ℂ).2) : ℂ × ℂ) ∈
        ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) D.radius :=
      ⟨mem_ball_zero_iff.2 (by
        rw [Prod.fst_zero, add_zero]
        linarith [(D.norm_pairs pq h).1]), by simpa using hr⟩
    let T : (ℂ × ℂ) ≃ₘ⟮𝓘(ℝ, ℂ × ℂ), 𝓘(ℝ, ℂ × ℂ)⟯ ℂ × ℂ :=
      { toFun := fun p => (pq.1.2 + p.1, p.2)
        invFun := fun p => (p.1 - pq.1.2, p.2)
        left_inv := fun p => by simp
        right_inv := fun p => by simp
        contMDiff_toFun := ((contDiff_const.add contDiff_fst).prodMk contDiff_snd).contMDiff
        contMDiff_invFun := ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd).contMDiff }
    exact IsLocalDiffeomorphAt.comp J M (T.isLocalDiffeomorph 0)
      (g := D.toFun pq.1.1) (D.isLocalDiffeomorphAt_toFun _ hc)
  have hRd := hR.isLocalDiffeomorphAt 0
  set g : ℂ × ℂ → ℂ × ℂ := hRd.localInverse ∘ B
  have hg : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ g 0 :=
    IsLocalDiffeomorphAt.comp _ _ hBd (g := hRd.localInverse)
      (by rw [hB0]; exact hRd.localInverse_isLocalDiffeomorphAt)
  have hg0 : g 0 = 0 := by
    show hRd.localInverse (B 0) = 0
    rw [hB0]
    exact hRd.localInverse_left_inv hRd.localInverse_mem_target
  have hgd : HasFDerivAt g (fderiv ℝ g 0) 0 :=
    ((contMDiffAt_iff_contDiffAt.1 hg.contMDiffAt).differentiableAt (by simp)).hasFDerivAt
  have hgR : ∀ᶠ p in 𝓝 (0 : ℂ × ℂ), R (g p) = B p ∧ ‖(g p).1‖ < 1 := by
    have h1 : ∀ᶠ p in 𝓝 (0 : ℂ × ℂ), R (g p) = B p := by
      have := hRd.localInverse_eventuallyEq_right
      rw [← hB0] at this
      exact hBd.contMDiffAt.continuousAt.eventually this
    refine h1.and ?_
    exact ((continuous_fst.continuousAt.comp hg.contMDiffAt.continuousAt).norm).eventually_lt
      continuousAt_const (by simp [hg0])
  -- both sheets lie over the point `0` of the torus
  have hsheet : ∀ᶠ p in 𝓝 (0 : ℂ × ℂ), (p.1 = 0 ∨ p.2 = 0) → (g p).1 = 0 := by
    have hsm : ∀ᶠ p in 𝓝 (0 : ℂ × ℂ), ‖p.1‖ < D.radius ∧ ‖p.2‖ < D.radius :=
      ((continuous_fst.norm.tendsto 0).eventually_lt_const (by simpa)).and
        ((continuous_snd.norm.tendsto 0).eventually_lt_const (by simpa))
    have hgm : ∀ᶠ p in 𝓝 (0 : ℂ × ℂ), ∀ z, R (z, (g p).2) ∈ D.support → z ∈ gaussLattice :=
      ((continuous_snd.continuousAt.comp hg.contMDiffAt.continuousAt).tendsto.eventually
        (by simpa [hg0] using hmem))
    filter_upwards [hgR, hsm, hgm] with p hp hp' hm hcase
    refine eq_zero_of_mem_gaussLattice (hm _ ?_) hp.2
    rw [Prod.mk.eta, hp.1]
    rcases hcase with h1 | h2
    · have hp2 := D.plumbed pq h 0 p.2 (by simpa) hp'.2
      rw [sheetFlip_zero] at hp2
      exact mem_iUnion.2 ⟨pq.2.1, pq.2.2 + sheetFlip (D.sign pq) p.2,
        add_mem_closedBall_snd h (by rw [norm_sheetFlip]; exact hp'.2),
        by simp only [B, h1]; exact hp2.symm⟩
    · exact mem_iUnion.2 ⟨pq.1.1, _, add_mem_closedBall_fst h hp'.1, by simp [B, h2]⟩
  have key : ∀ l : ℂ →L[ℝ] ℂ × ℂ, (∀ a, (l a).1 = 0 ∨ (l a).2 = 0) →
      ∀ a, (fderiv ℝ g 0 (l a)).1 = 0 := fun l hl a => by
    have hd : HasFDerivAt g (fderiv ℝ g 0) (l 0) := by rw [map_zero]; exact hgd
    have h1 : HasFDerivAt (fun a => (g (l a)).1)
        ((ContinuousLinearMap.fst ℝ ℂ ℂ).comp ((fderiv ℝ g 0).comp l)) 0 :=
      (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp 0 (hd.comp 0 l.hasFDerivAt)
    have h2 : (fun a => (g (l a)).1) =ᶠ[𝓝 0] fun _ => (0 : ℂ) :=
      ((l.continuous.tendsto' 0 0 (map_zero l)).eventually hsheet).mono fun a h => h (hl a)
    exact congrArg (fun A : ℂ →L[ℝ] ℂ => A a)
      (h1.unique ((hasFDerivAt_const (0 : ℂ) 0).congr_of_eventuallyEq h2))
  obtain ⟨x, hx'⟩ : ∃ x : ℂ × ℂ, fderiv ℝ g 0 x = (1, 0) := by
    obtain ⟨x, hx⟩ := (hg.mfderivToContinuousLinearEquiv (by simp)).surjective (1, 0)
    exact ⟨x, by rw [← hx, ← mfderiv_eq_fderiv]; rfl⟩
  refine one_ne_zero (α := ℂ) ?_
  rw [show x = (ContinuousLinearMap.inl ℝ ℂ ℂ) x.1 + (ContinuousLinearMap.inr ℝ ℂ ℂ) x.2 by
    ext <;> simp, map_add] at hx'
  have := congrArg Prod.fst hx'
  rw [Prod.fst_add, key _ (fun a => Or.inr rfl), key _ (fun a => Or.inl rfl), add_zero] at this
  exact this.symm

variable [T2Space M]

/-- **The slide of one torus.**  The diffeomorphism has compact support in `U` off the finite set
`P` and keeps every disc; it carries the torus, with coordinates possibly conjugated, to the
product at `y₁` near the point `0`. -/
theorem exists_slide (hR : IsTube J gaussLattice R)
    (hfib : ∀ᶠ w in 𝓝 (0 : ℂ), R (0, w) ∈ D.disc j)
    (hmem : ∀ᶠ w in 𝓝 (0 : ℂ), ∀ z, R (z, w) ∈ D.support → z ∈ gaussLattice) (hrim : R 0 ∉ D.rim j) {U : Set M}
    (hU : IsOpen U) {P : Set M} (hDU : ∀ y ∈ ball (0 : ℂ) 1, D.toFun j (y, 0) ∈ U ∪ P)
    (hP : P.Finite) (h0P : R 0 ∉ P) {y₁ : ℂ} (hy₁ : ‖y₁‖ < 1) (hy₁c : y₁ ∉ D.centres j)
    (hy₁P : D.toFun j (y₁, 0) ∉ P) (b : Bool) :
    ∃ Φ : M ≃ₘ⟮J, J⟯ M,
      (∃ C, IsCompact C ∧ C ⊆ (U \ P) ∩ J.interior M ∧ ∀ x ∉ C, Φ x = x) ∧
      (∀ i x, Φ x ∈ D.disc i ↔ x ∈ D.disc i) ∧
      ∃ sa sb : Bool, ∀ᶠ p in 𝓝 (0 : ℂ × ℂ), Φ (R (sheetFlip sa p.1, sheetFlip sb p.2)) =
        D.toFun j (y₁ + sheetFlip b p.2, sheetFlip b p.1) := by
  set q := D.toFun j
  obtain ⟨z₀, hz₀, h0⟩ : ∃ z₀ ∈ closedBall (0 : ℂ) 1, q (z₀, 0) = R 0 :=
    hfib.self_of_nhds
  have hz₀1 : ‖z₀‖ < 1 := by
    refine lt_of_le_of_ne (mem_closedBall_zero_iff.1 hz₀) fun h => hrim ⟨z₀, by simpa using h, h0⟩
  have hz₀c := notMem_centres hR hmem h0.symm
  have hW : IsOpen (U \ P) := hU.sdiff hP.isClosed
  set O := D.strip j ∩ q ⁻¹' (U \ P)
  have hO : IsOpen O :=
    ((D.contMDiffOn j).continuousOn.mono (D.strip_subset j)).isOpen_inter_preimage
      (D.isOpen_strip j) hW
  -- the open disc less finitely many points
  set F := D.centres j ∪ {y : ℂ | ‖y‖ < 1 ∧ y ∉ D.centres j ∧ q (y, 0) ∈ P}
  have hFfin : F.Finite := (D.finite_centres j).union <| Set.Finite.of_finite_image
    (f := fun y => q (y, 0)) (hP.subset fun _ ⟨y, hy, he⟩ => he ▸ hy.2.2)
    fun y hy y' hy' he => (Prod.ext_iff.1 (D.injOn_strip j (D.mk_zero_mem_strip hy.1 hy.2.1)
      (D.mk_zero_mem_strip hy'.1 hy'.2.1) he)).1
  have hNO : ∀ y ∈ ball (0 : ℂ) 1 \ F, (y, (0 : ℂ)) ∈ O := fun y ⟨hy, hyF⟩ => by
    rw [mem_ball_zero_iff] at hy
    have hP' : q (y, 0) ∉ P := fun h => hyF (Or.inr ⟨hy, fun h => hyF (Or.inl h), h⟩)
    exact ⟨D.mk_zero_mem_strip hy fun h => hyF (Or.inl h),
      (hDU y (mem_ball_zero_iff.2 hy)).resolve_right hP', hP'⟩
  have hrank : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; norm_num
  have hNc : IsPreconnected (ball (0 : ℂ) 1 \ F) :=
    Manifold.isPreconnected_diff_finite (I := 𝓘(ℝ, ℂ)) hrank isOpen_ball
      (convex_ball (0 : ℂ) 1).isPreconnected (fun _ _ => BoundarylessManifold.isInteriorPoint) hFfin
  obtain ⟨Θ₁, hΘ₁, hkeep₁, hpush⟩ := exists_planePush hO (isOpen_ball.sdiff hFfin.isClosed) hNc hNO
    (a := z₀) (b := y₁)
    ⟨mem_ball_zero_iff.2 hz₀1, fun h => h.elim hz₀c fun h => h0P (h0 ▸ h.2.2)⟩
    ⟨mem_ball_zero_iff.2 hy₁, fun h => h.elim hy₁c fun h => hy₁P h.2.2⟩
  obtain ⟨Φ₁, ⟨C₁, hC₁, hC₁U, hC₁id⟩, hdisc₁, hΦ₁⟩ :=
    D.exists_discMove j hW hΘ₁ fun t z => by rw [hkeep₁]
  have hc : (y₁, (0 : ℂ)) ∈ O :=
    hNO y₁ ⟨mem_ball_zero_iff.2 hy₁, fun h => h.elim hy₁c fun h => hy₁P h.2.2⟩
  have hR₁0 : Φ₁ (R 0) = q (y₁, 0) := by
    rw [← h0, hΦ₁ _ (D.mk_zero_mem_strip hz₀1 hz₀c), hpush]
  -- the torus in the chart
  have hsub : O ⊆ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) D.radius :=
    inter_subset_left.trans (D.strip_subset j)
  have hqd : ∀ z ∈ O, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) J ∞ q z := fun z hz =>
    D.isLocalDiffeomorphAt_toFun _ (hsub hz)
  have hinj : InjOn q O := (D.injOn_strip j).mono inter_subset_left
  set L : ℂ × ℂ → ℂ × ℂ := fun p => invFunOn q O (Φ₁ (R p))
  have hR₁ : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) J ∞ (Φ₁ ∘ R) 0 :=
    IsLocalDiffeomorphAt.comp J M (hR.isLocalDiffeomorphAt 0) (g := Φ₁) (Φ₁.isLocalDiffeomorph _)
  have hL : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ L 0 :=
    IsLocalDiffeomorphAt.comp _ _ hR₁ (g := invFunOn q O) (by
      rw [comp_apply, hR₁0]
      exact Manifold.isLocalDiffeomorphAt_invFunOn hO hinj hc (hqd _ hc))
  have hL0 : L 0 = (y₁, 0) := by simp only [L, hR₁0, hinj.leftInvOn_invFunOn hc]
  have hqL : ∀ᶠ p in 𝓝 (0 : ℂ × ℂ), q (L p) = Φ₁ (R p) ∧ L p ∈ O := by
    have h1 : q '' O ∈ 𝓝 ((Φ₁ ∘ R) 0) :=
      (Manifold.isOpen_image_of_isLocalDiffeomorphAt hO hqd).mem_nhds ⟨_, hc, hR₁0.symm⟩
    filter_upwards [hR₁.contMDiffAt.continuousAt.preimage_mem_nhds h1] with p hp
    have hp' : ∃ z ∈ O, q z = Φ₁ (R p) := hp
    exact ⟨invFunOn_eq hp', invFunOn_mem hp'⟩
  have hfib₁ : ∀ᶠ w in 𝓝 (0 : ℂ), (L (0, w)).2 = 0 := by
    filter_upwards [((Continuous.prodMk_right (0 : ℂ)).tendsto' 0 0 rfl).eventually hqL, hfib]
      with w hw hw'
    exact ((D.strip_mem_disc_iff hw.2.1).1 (hw.1 ▸ (hdisc₁ j _).2 hw')).2
  obtain ⟨Φd, hΦd, hLΦd⟩ := id hL
  have hLs : ∀ᶠ p in 𝓝 (0 : ℂ × ℂ), ContDiffAt ℝ ∞ L p :=
    (Φd.open_source.eventually_mem hΦd).mono fun p hp =>
      contMDiffAt_iff_contDiffAt.1 (IsLocalDiffeomorphAt.contMDiffAt ⟨Φd, hp, hLΦd⟩)
  have hdLi : Injective (fderiv ℝ L 0) := by
    have h1 := (hL.mfderivToContinuousLinearEquiv (by simp)).injective
    intro x x' hxx
    refine h1 ?_
    show mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) L 0 x = mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) L 0 x'
    rw [mfderiv_eq_fderiv]
    exact hxx
  obtain ⟨Θ₃, hΘ₃, hkeep₃, sa, sb, hnorm⟩ :=
    exists_planeNormalForm hLs hdLi hL0 hfib₁ b hO hc
  obtain ⟨Φ₂, ⟨C₂, hC₂, hC₂U, hC₂id⟩, hdisc₂, hΦ₂⟩ := D.exists_discMove j hW hΘ₃ hkeep₃
  refine ⟨Φ₁.trans Φ₂, ⟨C₁ ∪ C₂, hC₁.union hC₂, union_subset hC₁U hC₂U, fun x hx => ?_⟩,
    fun i x => (hdisc₂ i _).trans (hdisc₁ i x), sa, sb, ?_⟩
  · simp only [mem_union, not_or] at hx
    show Φ₂ (Φ₁ x) = x
    rw [hC₁id x hx.1, hC₂id x hx.2]
  have hflip : Tendsto (fun p : ℂ × ℂ => (sheetFlip sa p.1, sheetFlip sb p.2)) (𝓝 0) (𝓝 0) := by
    simp only [← flipCLM_apply]
    exact (((flipCLM sa).continuous.comp continuous_fst).prodMk
      ((flipCLM sb).continuous.comp continuous_snd)).tendsto' _ _ (by simp)
  filter_upwards [hnorm, hflip.eventually hqL] with p hp ⟨hp₂, hp₃⟩
  show Φ₂ (Φ₁ (R _)) = _
  rw [← hp₂, hΦ₂ _ hp₃.1, hp]

end PlumbedDiscs

end DiscEmbedding
