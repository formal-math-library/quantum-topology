/-
An annular slab from an annulus in the cut side.
-/
import Canon.Bridge.Proofs.Manifold3.AnnularSurgery.InnerAnnulus
import Canon.Bridge.Proofs.Manifold3.AnnularSurgery.Smooth

/-!
# Annular surgery along an annulus of the cut side

The cut side of a frame is the part of cut function at least one half, a manifold whose boundary
is the level one half. An annulus in it, one rim off the slab and the other in the slab on one
side of the surface and off the collar, gives an annular slab of a parallel surface whose core is
homotopic to the second rim there and whose new rims are the feet of circles homotopic to the
first.

Route: cut the annulus off a little above the boundary of the side and push it into the manifold.

## Main results

* `Canon.CutFrame.exists_annularSlab_of_annulus`
-/

noncomputable section

open Set Filter Function Topology unitInterval
open scoped Manifold ContDiff

namespace Canon

namespace CutFrame

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M] {S : Set M} (D : CutFrame S)
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace 3) Y]
  [IsManifold (𝓡∂ 3) ∞ Y] [T2Space Y] [CompactSpace Y]

/-- **An annulus of the cut side gives an annular surgery.** Of an annulus in the cut side with
its first rim off the slab and its second in the slab on the side `e` off the collar, the inner
part is the annulus of an annular slab of a parallel surface on that side, with smooth surgered
surface. The core is homotopic to the second rim within that part of the slab, and the new rims
lie in any given open part of the boundary that contains the feet of the first rim. -/
theorem exists_annularSlab_of_annulus (hS : IsClosed S) {ι : Y → M} {ρ : M → Y}
    (hι : ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ ι) (hρι : LeftInverse ρ ι)
    (hρ : ContMDiffOn (𝓡∂ 3) (𝓡∂ 3) ∞ ρ (range ι))
    (hmem : ∀ y, 1 / 2 ≤ D.cutFunction (ι y))
    (hopen : IsOpen (Subtype.val ⁻¹' range ι : Set {x // 1 / 2 ≤ D.cutFunction x}))
    (hbd : ∀ y, y ∈ manifoldBoundary 3 Y ↔ D.cutFunction (ι y) = 1 / 2)
    {U A : Set Y} {f : Y → ℝ} (hU : IsOpen U) (hf : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f U)
    (hA : IsClosed A) (hAf : A = {x ∈ U | f x = 0})
    (hreg : ∀ x ∈ A, ∃ v : EuclideanSpace ℝ (Fin 3), (x ∈ (𝓡∂ 3).boundary Y → v 0 = 0) ∧
      mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f x v ≠ (0 : ℝ))
    (E : Circle × I ≃ₜ ↥A)
    (hE : ∀ q, (E q : Y) ∈ manifoldBoundary 3 Y ↔ q.2 = 0 ∨ q.2 = 1) {e : ℝ}
    (he : e = 1 ∨ e = -1)
    (h₀ : ∀ u, ι (E (u, 0)) ∉ D.slab '' {q | |(q.2 : ℝ)| ≤ 3 / 2})
    {O₀ : Set M} (hO₀ : IsOpen (Subtype.val ⁻¹' O₀ : Set (manifoldBoundary 3 M)))
    (hfoot : ∀ u, D.proj (ι (E (u, 0))) ∈ O₀)
    (h₁ : ∀ u, ι (E (u, 1)) ∈
      D.slab '' {q | 0 < e * q.2} \ D.collar '' {q | (q.2 : ℝ) ≤ D.depth}) :
    ∃ (r : ℝ) (B : Manifold3.AnnularSlab (D.levelSurface r)) (W : Set M),
      0 < e * r ∧ |r| < 3 / 2 ∧ slabProfile r ∈ Ioo (1 / 2 : ℝ) 1 ∧
      IsSmoothTwoSidedSurface B.surgered ∧ IsOpen W ∧ B.band (3 / 4) ⊆ W ∧
      W ⊆ range D.slab ∧
      (∀ z ∈ W, 0 < r * D.level z ∧
        (z ∈ B.map '' {p | p.2.1 ≠ 1 ∧ |(p.2.2 : ℝ)| < B.height (p.1, p.2.1)} ↔
          |r| < |D.level z|)) ∧
      (∀ u t, B.map (u, 0, t) ∈ O₀) ∧
      ∃ H : C(I × Circle, M), (∀ u, H (0, u) = B.core u) ∧
        (∀ u, H (1, u) = ι (E (u, 1))) ∧
        ∀ p, H p ∈ D.slab '' {q | 0 < e * q.2} \ D.collar '' {q | (q.2 : ℝ) ≤ D.depth} := by
  classical
  have hιc := hι.continuous
  obtain ⟨V, hV, hVι⟩ := isOpen_induced_iff.1 hopen
  have hιV : ∀ x, 1 / 2 ≤ D.cutFunction x → (x ∈ V ↔ x ∈ range ι) := fun x hx =>
    Set.ext_iff.1 hVι ⟨x, hx⟩
  obtain ⟨O₁, hO₁, hO₁'⟩ := isOpen_induced_iff.1 hO₀
  have hcut := D.contMDiff_cutFunction hS
  -- the inclusion has bijective differential
  have hbij : ∀ y, Surjective (mfderiv (𝓡∂ 3) (𝓡∂ 3) ι y) := fun y => by
    have hd := ((hρ.mdifferentiableOn (by simp)) (ι y) (mem_range_self y)).hasMFDerivWithinAt.comp y
      (hι.mdifferentiableAt (by simp) (x := y)).hasMFDerivAt.hasMFDerivWithinAt (s := univ)
      fun z _ => mem_range_self z
    have hid : HasMFDerivAt (𝓡∂ 3) (𝓡∂ 3) (ρ ∘ ι) y
        (ContinuousLinearMap.id ℝ (TangentSpace (𝓡∂ 3) y)) :=
      (hasMFDerivAt_id y).congr_of_eventuallyEq (Eventually.of_forall hρι)
    have h := hasMFDerivAt_unique (hasMFDerivWithinAt_univ.1 hd) hid
    have hinj : Injective (mfderiv (𝓡∂ 3) (𝓡∂ 3) ι y) :=
      Function.LeftInverse.injective fun v => DFunLike.congr_fun h v
    exact (LinearMap.injective_iff_surjective
      (f := (show EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) from
        mfderiv (𝓡∂ 3) (𝓡∂ 3) ι y).toLinearMap)).1 hinj
  -- the boundary function of the side
  set h : Y → ℝ := fun y => D.cutFunction (ι y) - 1 / 2 with hh
  have hhs : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ h := (hcut.comp hι).sub contMDiff_const
  have hdh : ∀ y (v : EuclideanSpace ℝ (Fin 3)), mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) h y v =
      mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.cutFunction (ι y) (mfderiv (𝓡∂ 3) (𝓡∂ 3) ι y v) := fun y v => by
    have hd : HasMFDerivAt (𝓡∂ 3) 𝓘(ℝ, ℝ) h y
        ((mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.cutFunction (ι y)).comp (mfderiv (𝓡∂ 3) (𝓡∂ 3) ι y)) :=
      ((((hcut (ι y)).mdifferentiableAt (by simp)).hasMFDerivAt.comp y
        (hι.mdifferentiableAt (by simp)).hasMFDerivAt).sub
          (hasMFDerivAt_const (1 / 2 : ℝ) y)).congr_mfderiv (sub_zero _)
    rw [hd.mfderiv]
    rfl
  -- the neighbourhoods of the rims
  set V₁ : Set M := D.slab '' {q | 0 < e * q.2} \ D.collar '' {q | (q.2 : ℝ) ≤ D.depth}
  set V₀ : Set M := range D.collar ∩ D.proj ⁻¹' O₁
  have hV₁ : IsOpen V₁ :=
    (D.isOpenEmbedding.isOpenMap _ (isOpen_lt continuous_const (by fun_prop))).sdiff
      (D.isCompact_collar_le D.depth_lt).isClosed
  have hV₀ : IsOpen V₀ := D.isCollar.smooth_proj.continuousOn.isOpen_inter_preimage
    D.isCollar.isOpenEmbedding.isOpen_range hO₁
  have hproj : ∀ x ∈ range D.collar, D.proj x ∈ manifoldBoundary 3 M := by
    rintro _ ⟨q, rfl⟩
    rw [D.isCollar.proj_apply]
    exact q.1.2
  have hVO : ∀ x ∈ range D.collar, D.proj x ∈ O₁ ↔ D.proj x ∈ O₀ := fun x hx =>
    Set.ext_iff.1 hO₁' ⟨_, hproj x hx⟩
  have hE₀ : ∀ u, ι (E (u, 0)) ∈ V₀ \ D.slab '' {q | |(q.2 : ℝ)| ≤ 3 / 2} := fun u => by
    have hc : ι (E (u, 0)) ∈ range D.collar := by_contra fun hn => ?_
    refine ⟨⟨hc, (hVO _ hc).2 (hfoot u)⟩, h₀ u⟩
    have h1 := (hbd _).1 ((hE (u, 0)).2 (.inl rfl))
    rw [cutFunction, D.collarFactor_eq_one fun h => hn (image_subset_range _ _ h),
      D.slabFactor_eq_one (h₀ u)] at h1
    norm_num at h1
  obtain ⟨c₀, hc₀, hI⟩ := exists_innerAnnulus hhs (fun y => sub_nonneg.2 (hmem y))
    (fun y => sub_eq_zero.trans (hbd y).symm) (fun y hy => by
      obtain ⟨w, hw⟩ := D.exists_mfderiv_cutFunction_ne_zero hS ((hbd y).1 hy)
      obtain ⟨v, hv⟩ := hbij y w
      exact ⟨v, fun h' => hw ((congrArg (mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.cutFunction (ι y)) hv).symm.trans
        ((hdh y v).symm.trans h'))⟩)
    hU hf hA hAf hreg E hE ((hV₀.sdiff (D.isCompact_slab_le hS (by norm_num)).isClosed).preimage hιc)
    (hV₁.preimage hιc) hE₀ h₁
  obtain ⟨c', hc', hc'1⟩ : ∃ c' ∈ Ioo 0 c₀, c' < 1 / 2 :=
    ⟨min (c₀ / 2) (1 / 4), ⟨lt_min (half_pos hc₀) (by norm_num),
      (min_le_left _ _).trans_lt (half_lt_self hc₀)⟩, (min_le_right _ _).trans_lt (by norm_num)⟩
  obtain ⟨⟨E', hE', hEN, hhom⟩, hind⟩ := hI c' hc'
  set c := 1 / 2 + c' with hc
  have hcI : c ∈ Ioo (1 / 2 : ℝ) 1 := ⟨by linarith [hc'.1], by linarith⟩
  have hhc : ∀ y, h y = c' ↔ D.cutFunction (ι y) = c := fun y => by
    simp only [hh, hc]
    constructor <;> intro <;> linarith
  -- the level of the parallel surface
  obtain ⟨R, hR, hRc⟩ : ∃ R ∈ Icc (0 : ℝ) (3 / 2), slabProfile R = c :=
    intermediate_value_Icc (by norm_num) contDiff_slabProfile.continuous.continuousOn
      (by rw [slabProfile_eq_one (q := 3 / 2) (by norm_num)]
          simp only [slabProfile]
          simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
            Real.smoothTransition.zero, mem_Icc]
          constructor <;> linarith [hcI.1, hcI.2])
  have hR0 : 0 < R := hR.1.lt_of_ne fun h0 => by
    rw [← h0] at hRc
    simp [slabProfile] at hRc
    linarith [hcI.1]
  set r := e * R with hr
  have hrc : slabProfile r = c := by
    rcases he with rfl | rfl <;> simp [r, slabProfile] at hRc ⊢ <;> exact hRc
  have her : 0 < e * r := by
    rcases he with rfl | rfl <;> simp [r, hR0]
  -- the shifted annulus
  set O : Set M := ({x | 1 / 2 < D.cutFunction x} ∩ V) ∩ ρ ⁻¹' U
  have hsubι : {x | 1 / 2 < D.cutFunction x} ∩ V ⊆ range ι := fun x hx =>
    (hιV x (le_of_lt hx.1)).1 hx.2
  have hO : IsOpen O := (hρ.continuousOn.mono hsubι).isOpen_inter_preimage
    ((isOpen_lt continuous_const hcut.continuous).inter hV) hU
  have hOi : O ⊆ (𝓡∂ 3).interior M := fun x hx => D.tsupport_cutFunction_subset
    (subset_tsupport _ (ne_of_gt (lt_trans (by norm_num) hx.1.1)))
  set G : M → ℝ := f ∘ ρ
  have hG : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ G O :=
    hf.comp (hρ.mono fun x hx => hsubι hx.1) fun x hx => hx.2
  set φ : Circle × I → M := fun q => ι (E' q)
  have hφ : Continuous φ := hιc.comp (by fun_prop)
  have hmemA : ∀ q, (E' q : Y) ∈ U ∧ f (E' q) = 0 ∧ c ≤ D.cutFunction (ι (E' q)) := fun q => by
    obtain ⟨h1, h2⟩ := hAf.le (E' q).2.1
    have h3 : c' ≤ D.cutFunction (ι (E' q)) - 1 / 2 := (E' q).2.2
    exact ⟨h1, h2, by linarith⟩
  have hφO : ∀ q, φ q ∈ O := fun q =>
    ⟨⟨hcI.1.trans_le (hmemA q).2.2, (hιV _ (hmem _)).2 (mem_range_self _)⟩,
      show ρ (ι _) ∈ U by rw [hρι]; exact (hmemA q).1⟩
  have hdG : ∀ q (v : EuclideanSpace ℝ (Fin 3)),
      mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) G (φ q) (mfderiv (𝓡∂ 3) (𝓡∂ 3) ι (E' q : Y) v) =
        mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f (E' q : Y) v := fun q v => by
    have hd : HasMFDerivAt (𝓡∂ 3) 𝓘(ℝ, ℝ) f (E' q : Y)
        ((mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) G (φ q)).comp (mfderiv (𝓡∂ 3) (𝓡∂ 3) ι (E' q : Y))) :=
      ((((hG.contMDiffAt (hO.mem_nhds (hφO q))).mdifferentiableAt (by simp)).hasMFDerivAt
        : HasMFDerivAt (𝓡∂ 3) 𝓘(ℝ, ℝ) G (ι (E' q : Y)) _).comp (E' q : Y)
        (hι.mdifferentiableAt (by simp)).hasMFDerivAt).congr_of_eventuallyEq
          (Eventually.of_forall fun y => (congrArg f (hρι y)).symm)
    rw [hd.mfderiv]
    rfl
  have hrangeφ : range φ = {x | x ∈ O ∧ G x = 0 ∧ c ≤ D.cutFunction x} := by
    refine Subset.antisymm (range_subset_iff.2 fun q => ⟨hφO q, ?_, (hmemA q).2.2⟩) ?_
    · show f (ρ (ι _)) = 0
      rw [hρι]
      exact (hmemA q).2.1
    · rintro x ⟨⟨hxV, hxU⟩, hG0, hxc⟩
      have hx : ι (ρ x) = x := by
        obtain ⟨y, rfl⟩ := hsubι hxV
        rw [hρι y]
      refine ⟨E'.symm ⟨ρ x, hAf.ge ⟨hxU, hG0⟩, ?_⟩, ?_⟩
      · show c' ≤ D.cutFunction (ι (ρ x)) - 1 / 2
        rw [hx]
        linarith
      · simp [φ, hx]
  have hV₁s : ∀ u, φ (u, 1) ∈ D.levelSurface r := fun u => by
    obtain ⟨⟨q, hq, hqu⟩, hn⟩ := (hEN u).2
    have hsl : φ (u, 1) ∈ range D.slab := ⟨q, hqu⟩
    have hcu : D.cutFunction (φ (u, 1)) = c := (hhc _).1 ((hE' (u, 1)).2 (.inr rfl))
    rw [cutFunction, D.collarFactor_eq_one hn, one_mul, ← hrc,
      D.slabFactor_eq_iff (hrc ▸ hcI.2) hsl] at hcu
    refine D.mem_levelSurface_iff.2 ⟨hsl, ?_⟩
    refine (abs_eq_abs.1 hcu).resolve_right fun hneg => ?_
    have hq' : 0 < e * D.level (φ (u, 1)) := by
      rw [show φ (u, 1) = D.slab q from hqu.symm, D.level_slab]
      exact hq
    rw [hneg] at hq'
    linarith
  obtain ⟨B, W, hcore, hfeet, hsm, hW, hBW, hWs, hWside⟩ :=
    D.exists_annularSlab hS (c := c) ⟨by linarith [hcI.1], hcI.2⟩ hrc hO hOi hG hφ
      (fun q q' hq => E'.injective (Subtype.ext
        (by simpa only [φ, hρι _] using congrArg ρ hq)))
      hrangeφ (by
        rintro _ ⟨q, rfl⟩
        obtain ⟨v, -, hv⟩ := hreg _ (E' q).2.1
        exact ⟨_, fun h' => hv ((hdG q v).symm.trans h')⟩)
      (fun q hq => by
        obtain ⟨v, hv, hvf⟩ := hind _ (E' q).2.1 ((hhc _).2 hq)
        exact ⟨_, (hdh _ v).symm.trans hv, fun h' => hvf ((hdG q v).symm.trans h')⟩)
      (fun q => ((hhc _).symm.trans (hE' q)))
      hV₀ (fun u => (hEN u).1) (fun u => ⟨hV₁s u, (hEN u).2.2⟩)
  obtain ⟨H₁, hH₁⟩ := hhom 1 (.inr rfl)
  refine ⟨r, B, W, her, lt_of_not_ge fun h32 => ?_, hrc ▸ hcI, hsm, hW, hBW, hWs, hWside,
    fun u t => ?_, ⟨fun p => ι (H₁ p : Y), hιc.comp (by fun_prop)⟩, fun u => ?_, fun u => ?_,
    fun p => (hH₁ p).2 rfl⟩
  · exact hcI.2.ne (hrc ▸ slabProfile_eq_one h32)
  · obtain ⟨x, ⟨⟨hxc, hx⟩, -⟩, hxB⟩ := hfeet u t
    exact hxB ▸ (hVO x hxc).1 hx
  · show ι (H₁ (0, u) : Y) = _
    rw [hcore]
    simp [φ]
  · show ι (H₁ (1, u) : Y) = _
    simp

end CutFrame

end Canon

end
