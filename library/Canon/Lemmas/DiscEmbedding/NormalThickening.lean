import Canon.Lemmas.DiscEmbedding.BoundaryPush
import Canon.Lemmas.DiscEmbedding.FrameTransport
import Canon.Manifold.ImmersedSurface
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Topology.Compactness.Compact

/-!
# Normal thickenings of immersed discs

Every generically immersed disc in a Hausdorff smooth four-manifold with boundary has a normal
thickening. The disc is moved by finitely many pushes whose velocities span a complement of the
tangent planes; the orthogonal complement of the parameters whose velocities are tangent is a
bundle of planes over the disc, and a frame of it gives the thickening.
-/

open Set Metric Function Filter Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

/-- The plane of the disc. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The model space of a four-manifold. -/
abbrev FourSpace := EuclideanSpace ℝ (Fin 4)

/-- The closed unit disc. -/
abbrev unitDisc : Set Plane := closedBall 0 1

section Linear

variable {X E G : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A family of linear maps is surjective near a point where it is continuous and surjective. -/
theorem eventually_surjective_of_continuousWithinAt [FiniteDimensional ℝ G]
    {A : X → E →L[ℝ] G} {s : Set X} {x : X}
    (hA : ContinuousWithinAt A s x) (h : Surjective (A x)) :
    ∀ᶠ y in 𝓝[s] x, Surjective (A y) := by
  have : CompleteSpace G := FiniteDimensional.complete ℝ G
  obtain ⟨r, hr⟩ := LinearMap.exists_rightInverse_of_surjective (A x : E →ₗ[ℝ] G)
    (LinearMap.range_eq_top.2 h)
  set r' : G →L[ℝ] E := LinearMap.toContinuousLinearMap r
  have hid : (A x).comp r' = (ContinuousLinearEquiv.refl ℝ G : G →L[ℝ] G) :=
    ContinuousLinearMap.ext fun z => LinearMap.congr_fun hr z
  have hc : ContinuousWithinAt (fun y => (A y).comp r') s x :=
    hA.clm_comp continuousWithinAt_const
  filter_upwards [hc.preimage_mem_nhdsWithin (hid ▸ ContinuousLinearEquiv.nhds _)] with y hy z
  obtain ⟨e, he⟩ := hy
  refine ⟨r' (e.symm z), ?_⟩
  have := congrArg (fun T : G →L[ℝ] G => T (e.symm z)) he
  simpa using this.symm

/-- A family of linear maps is bijective near a point where it is continuous and bijective. -/
theorem eventually_bijective_of_continuousWithinAt [FiniteDimensional ℝ E]
    {A : X → E →L[ℝ] G} {s : Set X} {x : X}
    (hA : ContinuousWithinAt A s x) (h : Bijective (A x)) :
    ∀ᶠ y in 𝓝[s] x, Bijective (A y) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  set e : E ≃L[ℝ] G :=
    (LinearEquiv.ofBijective (A x : E →ₗ[ℝ] G) h).toContinuousLinearEquiv
  have hx : (e : E →L[ℝ] G) = A x := ContinuousLinearMap.ext fun z => rfl
  filter_upwards [hA.preimage_mem_nhdsWithin (hx ▸ ContinuousLinearEquiv.nhds e)] with y hy
  obtain ⟨e', he'⟩ := hy
  rw [← he']
  exact e'.bijective

end Linear

section Chart

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [NeZero n]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {G : Z → M} {s : Set Z} {p : Z} {y : M}

/-- The differential of a smooth map read in the chart at `y` is its manifold differential
followed by an isomorphism. -/
theorem exists_fderivWithin_extChartAt (hG : ContMDiffOn 𝓘(ℝ, Z) (𝓡∂ n) ∞ G s)
    (hs : UniqueDiffOn ℝ s) (hp : p ∈ s) (hy : G p ∈ (extChartAt (𝓡∂ n) y).source) :
    ∃ Φ : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n),
      ∀ v : Z, fderivWithin ℝ (fun q => extChartAt (𝓡∂ n) y (G q)) s p v =
        Φ (mfderivWithin 𝓘(ℝ, Z) (𝓡∂ n) G s p v) := by
  obtain ⟨Φ, hΦ⟩ := isInvertible_mfderiv_extChartAt hy
  refine ⟨Φ, fun v => ?_⟩
  have h := mfderiv_comp_mfderivWithin p
    (mdifferentiableAt_extChartAt (I := 𝓡∂ n) (by rwa [extChartAt_source] at hy))
    ((hG p hp).mdifferentiableWithinAt (by simp))
    (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (hs p hp))
  rw [mfderivWithin_eq_fderivWithin, ← hΦ] at h
  exact congrArg (fun T => T v) h

/-- A smooth map read in a chart is smooth where it meets the domain of the chart, and so is its
differential. -/
theorem contDiffWithinAt_fderivWithin_extChartAt (hG : ContMDiffOn 𝓘(ℝ, Z) (𝓡∂ n) ∞ G s)
    (hs : UniqueDiffOn ℝ s) (hp : p ∈ s) (hy : G p ∈ (extChartAt (𝓡∂ n) y).source) :
    ContDiffWithinAt ℝ ∞ (fun q => extChartAt (𝓡∂ n) y (G q)) s p ∧
      ContDiffWithinAt ℝ ∞ (fderivWithin ℝ (fun q => extChartAt (𝓡∂ n) y (G q)) s) s p := by
  have h : ContDiffWithinAt ℝ ∞ (fun q => extChartAt (𝓡∂ n) y (G q)) s p :=
    contMDiffWithinAt_iff_contDiffWithinAt.1
      ((contMDiffAt_extChartAt' (by rwa [extChartAt_source] at hy)).comp_contMDiffWithinAt p
        (hG p hp))
  exact ⟨h, h.fderivWithin_right hs (by simp) hp⟩

omit [IsManifold (𝓡∂ n) ∞ M] in
/-- A map is submersive where its composite with a linear map is. -/
theorem surjective_mfderivWithin_of_comp {Z' : Type*} [NormedAddCommGroup Z'] [NormedSpace ℝ Z']
    (ι : Z' →L[ℝ] Z) {t : Set Z'} {q : Z'} (hG : ContMDiffOn 𝓘(ℝ, Z) (𝓡∂ n) ∞ G s)
    (hts : MapsTo ι t s) (hq : q ∈ t) (hu : UniqueDiffWithinAt ℝ t q) (hp : ι q = p)
    (h : Surjective (mfderivWithin 𝓘(ℝ, Z') (𝓡∂ n) (G ∘ ι) t q)) :
    Surjective (mfderivWithin 𝓘(ℝ, Z) (𝓡∂ n) G s p) := by
  subst hp
  rw [mfderivWithin_comp (I' := 𝓘(ℝ, Z)) (u := s) q
    ((hG _ (hts hq)).mdifferentiableWithinAt (by simp))
    (ι.contDiff.contMDiff.mdifferentiableAt (n := ∞) (by simp)).mdifferentiableWithinAt hts
    (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 hu)] at h
  intro y
  obtain ⟨v, hv⟩ := h y
  exact ⟨_, hv⟩

omit [IsManifold (𝓡∂ n) ∞ M] in
/-- The composite of a local diffeomorphism after one of vector spaces is one. -/
theorem bijective_mfderivWithin_comp {Z' : Type*} [NormedAddCommGroup Z'] [NormedSpace ℝ Z']
    {g : Z' → Z} {B : Z' →L[ℝ] Z} {t : Set Z'} {q : Z'} (hG : ContMDiffOn 𝓘(ℝ, Z) (𝓡∂ n) ∞ G s)
    (hts : MapsTo g t s) (hq : q ∈ t) (hu : UniqueDiffWithinAt ℝ t q)
    (hg : HasFDerivWithinAt g B t q) (hB : Bijective B)
    (h : Bijective (mfderivWithin 𝓘(ℝ, Z) (𝓡∂ n) G s (g q))) :
    Bijective (mfderivWithin 𝓘(ℝ, Z') (𝓡∂ n) (G ∘ g) t q) := by
  rw [mfderivWithin_comp (I' := 𝓘(ℝ, Z)) (u := s) q
    ((hG _ (hts hq)).mdifferentiableWithinAt (by simp))
    hg.hasMFDerivWithinAt.mdifferentiableWithinAt hts
    (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 hu),
    mfderivWithin_eq_fderivWithin, hg.fderivWithin hu]
  exact h.comp hB

end Chart

section Product

variable {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] {U : Type*} [NormedAddCommGroup U]
  [NormedSpace ℝ U] {F : Plane × T → U} {F' : Plane × T →L[ℝ] U}

/-- The partial differentials of a map of the product of the disc and a vector space. -/
theorem hasFDerivWithinAt_partial {x : Plane} {t : T} (hx : x ∈ unitDisc)
    (h : HasFDerivWithinAt F F' (unitDisc ×ˢ univ) (x, t)) :
    HasFDerivWithinAt (fun z => F (z, t)) (F'.comp (ContinuousLinearMap.inl ℝ Plane T)) unitDisc x ∧
      HasFDerivAt (fun u => F (x, u)) (F'.comp (ContinuousLinearMap.inr ℝ Plane T)) t := by
  refine ⟨h.comp x (f := fun z : Plane => (z, t)) (hasFDerivAt_prodMk_left x t).hasFDerivWithinAt
    fun z hz => ⟨hz, mem_univ _⟩, ?_⟩
  exact hasFDerivWithinAt_univ.1 (h.comp t (f := fun u : T => (x, u))
    (hasFDerivAt_prodMk_right x t).hasFDerivWithinAt
    fun u _ => ⟨hx, mem_univ _⟩)

/-- The product of the disc and a vector space has unique differentials. -/
theorem uniqueDiffOn_disc_prod : UniqueDiffOn ℝ (unitDisc ×ˢ (univ : Set T)) :=
  (uniqueDiffOn_convex (convex_closedBall 0 1)
    (by rw [interior_closedBall _ one_ne_zero]; exact ⟨0, mem_ball_self one_pos⟩)).prod
      uniqueDiffOn_univ

end Product

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M] {f : Plane → M}

/-- Moving the disc by a family of self-maps of the manifold gives a smooth map. -/
theorem contMDiffOn_moveDisc (hf : ContMDiffOn (𝓡 2) (𝓡∂ 4) ∞ f unitDisc) {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] {Γ : W × M → M}
    (hΓ : ContMDiff (𝓘(ℝ, W).prod (𝓡∂ 4)) (𝓡∂ 4) ∞ Γ) :
    ContMDiffOn 𝓘(ℝ, Plane × W) (𝓡∂ 4) ∞ (fun p => Γ (p.2, f p.1)) (unitDisc ×ˢ univ) :=
  hΓ.comp_contMDiffOn (contDiff_snd.contMDiff.contMDiffOn.prodMk
    (hf.comp contDiff_fst.contMDiff.contMDiffOn fun _ hp => hp.1))

variable [IsManifold (𝓡∂ 4) ∞ M] [T2Space M]

/-- Near each point of the disc one push spans a complement of the tangent plane. -/
theorem exists_spanning_push (hfs : ContMDiffOn (𝓡 2) (𝓡∂ 4) ∞ f unitDisc)
    (htr : ∀ x ∈ unitDisc, f x ∈ (𝓡∂ 4).boundary M →
      ∃ v, (show FourSpace from mfderivWithin (𝓡 2) (𝓡∂ 4) f unitDisc x v) 0 ≠ 0)
    {x₀ : Plane} (hx₀ : x₀ ∈ unitDisc) :
    ∃ Γ : FourSpace × M → M, ContMDiff (𝓘(ℝ, FourSpace).prod (𝓡∂ 4)) (𝓡∂ 4) ∞ Γ ∧
      (∀ y, Γ (0, y) = y) ∧
      (∀ w y, Γ (w, y) ∈ (𝓡∂ 4).boundary M ↔ y ∈ (𝓡∂ 4).boundary M) ∧
      ∀ᶠ x in 𝓝[unitDisc] x₀, Surjective (mfderivWithin 𝓘(ℝ, Plane × FourSpace) (𝓡∂ 4)
        (fun p => Γ (p.2, f p.1)) (unitDisc ×ˢ univ) (x, 0)) := by
  set φ := extChartAt (𝓡∂ 4) (f x₀) with hφ
  obtain ⟨Γ, hΓ, h0, hb, A, hA, hrange⟩ := exists_push (n := 4) (f x₀)
  refine ⟨Γ, hΓ, h0, hb, ?_⟩
  have hG := contMDiffOn_moveDisc hfs hΓ
  set G : Plane × FourSpace → M := fun p => Γ (p.2, f p.1) with hGdef
  have hu := uniqueDiffOn_disc_prod (T := FourSpace)
  have hmem : (x₀, (0 : FourSpace)) ∈ unitDisc ×ˢ (univ : Set FourSpace) := ⟨hx₀, mem_univ _⟩
  have hsrc : G (x₀, 0) ∈ φ.source := by
    simp only [hGdef, h0]
    exact mem_extChartAt_source (f x₀)
  obtain ⟨hψ, hdψ⟩ := contDiffWithinAt_fderivWithin_extChartAt hG hu hmem hsrc
  set Λ := fderivWithin ℝ (fun q => φ (G q)) (unitDisc ×ˢ univ) with hΛ
  obtain ⟨h1, h2⟩ := hasFDerivWithinAt_partial hx₀
    (hψ.differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hA' : A = (Λ (x₀, 0)).comp (ContinuousLinearMap.inr ℝ Plane FourSpace) := hA.unique h2
  have hu₁ : UniqueDiffWithinAt ℝ unitDisc x₀ := uniqueDiffOn_convex (convex_closedBall 0 1)
    (by rw [interior_closedBall _ one_ne_zero]; exact ⟨0, mem_ball_self one_pos⟩) x₀ hx₀
  -- the tangent plane in the chart
  have hD : (show Plane →L[ℝ] FourSpace from mfderivWithin (𝓡 2) (𝓡∂ 4) f unitDisc x₀) =
      (Λ (x₀, 0)).comp (ContinuousLinearMap.inl ℝ Plane FourSpace) := by
    have h := (((hfs x₀ hx₀).mdifferentiableWithinAt (by simp)).mfderivWithin)
    simp only [mfld_simps, writtenInExtChartAt, chartAt_self_eq] at h
    refine h.trans ((h1.congr (fun z hz => ?_) ?_).fderivWithin hu₁)
    · simp [hGdef, h0]
    · simp [hGdef, h0]
  have hsurj : Surjective (Λ (x₀, 0)) := by
    intro y
    have hsplit : ∀ a w, Λ (x₀, 0) (a, w) = Λ (x₀, 0) (a, 0) + A w := fun a w => by
      rw [hA', ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, ← map_add]
      simp
    by_cases hx : f x₀ ∈ (𝓡∂ 4).boundary M
    · obtain ⟨v, hv⟩ : ∃ v : Plane, Λ (x₀, 0) (v, 0) 0 ≠ 0 := by
        obtain ⟨v, hv⟩ := htr x₀ hx₀ hx
        refine ⟨v, ?_⟩
        rwa [show (show FourSpace from mfderivWithin (𝓡 2) (𝓡∂ 4) f unitDisc x₀ v) = Λ (x₀, 0)
          (v, 0) from
          congrArg (fun T : Plane →L[ℝ] FourSpace => T v) hD] at hv
      obtain ⟨w, hw⟩ := hrange (y - (y 0 / Λ (x₀, 0) (v, 0) 0) • Λ (x₀, 0) (v, 0)) fun _ => by
        simp [div_mul_cancel₀ _ hv]
      refine ⟨((y 0 / Λ (x₀, 0) (v, 0) 0) • v, w), ?_⟩
      refine (hsplit _ w).trans ?_
      rw [hw, show ((y 0 / Λ (x₀, 0) (v, 0) 0) • v, (0 : FourSpace)) =
        (y 0 / Λ (x₀, 0) (v, 0) 0) • (v, (0 : FourSpace)) by simp, map_smul]
      abel
    · have hne : φ (f x₀) 0 ≠ 0 := fun h => hx
        ((mem_boundary_iff_extChartAt_eq_zero (mem_extChartAt_source (f x₀))).2 h)
      obtain ⟨w, hw⟩ := hrange y fun h => absurd h hne
      refine ⟨(0, w), (hsplit 0 w).trans ?_⟩
      rw [hw, show ((0 : Plane), (0 : FourSpace)) = 0 from rfl, map_zero, zero_add]
  have hι : Tendsto (fun x : Plane => (x, (0 : FourSpace))) (𝓝[unitDisc] x₀)
      (𝓝[unitDisc ×ˢ univ] (x₀, 0)) :=
    (continuous_id.prodMk continuous_const).continuousWithinAt.tendsto_nhdsWithin
      fun z hz => ⟨hz, mem_univ _⟩
  filter_upwards [hι.eventually ((eventually_surjective_of_continuousWithinAt
    hdψ.continuousWithinAt hsurj).and ((hG.continuousOn _ hmem).preimage_mem_nhdsWithin
      ((isOpen_extChartAt_source (f x₀)).mem_nhds hsrc))), self_mem_nhdsWithin] with x hx hxD
  obtain ⟨Φ, hΦ⟩ := exists_fderivWithin_extChartAt hG hu
    (p := (x, (0 : FourSpace))) ⟨hxD, mem_univ _⟩ hx.2
  intro y
  obtain ⟨v, hv⟩ := hx.1 (Φ y)
  rw [hΦ] at hv
  exact ⟨v, Φ.injective hv⟩

/-- A family of self-maps whose velocities span complements of all the tangent planes of the
disc. -/
theorem exists_spanning_family (hfs : ContMDiffOn (𝓡 2) (𝓡∂ 4) ∞ f unitDisc)
    (htr : ∀ x ∈ unitDisc, f x ∈ (𝓡∂ 4).boundary M →
      ∃ v, (show FourSpace from mfderivWithin (𝓡 2) (𝓡∂ 4) f unitDisc x v) 0 ≠ 0) :
    ∃ (k : ℕ) (Γ : EuclideanSpace ℝ (Fin k) × M → M),
      ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin k)).prod (𝓡∂ 4)) (𝓡∂ 4) ∞ Γ ∧
      (∀ y, Γ (0, y) = y) ∧
      (∀ w y, Γ (w, y) ∈ (𝓡∂ 4).boundary M ↔ y ∈ (𝓡∂ 4).boundary M) ∧
      ∀ x ∈ unitDisc, Surjective (mfderivWithin 𝓘(ℝ, Plane × EuclideanSpace ℝ (Fin k)) (𝓡∂ 4)
        (fun p => Γ (p.2, f p.1)) (unitDisc ×ˢ univ) (x, 0)) := by
  let P : Set Plane → Prop := fun s => ∃ (k : ℕ) (Γ : EuclideanSpace ℝ (Fin k) × M → M),
      ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin k)).prod (𝓡∂ 4)) (𝓡∂ 4) ∞ Γ ∧
      (∀ y, Γ (0, y) = y) ∧
      (∀ w y, Γ (w, y) ∈ (𝓡∂ 4).boundary M ↔ y ∈ (𝓡∂ 4).boundary M) ∧
      ∀ x ∈ unitDisc,
        x ∈ s → Surjective (mfderivWithin 𝓘(ℝ, Plane × EuclideanSpace ℝ (Fin k)) (𝓡∂ 4)
        (fun p => Γ (p.2, f p.1)) (unitDisc ×ˢ univ) (x, 0))
  suffices h : P unitDisc by
    obtain ⟨k, Γ, h1, h2, h3, h4⟩ := h
    exact ⟨k, Γ, h1, h2, h3, fun x hx => h4 x hx hx⟩
  refine IsCompact.induction_on (s := unitDisc) (isCompact_closedBall (0 : Plane) 1) ?_ ?_ ?_ ?_
  · exact ⟨0, Prod.snd, contMDiff_snd, fun _ => rfl, fun _ _ => Iff.rfl, by simp⟩
  · rintro s t hst ⟨k, Γ, h1, h2, h3, h4⟩
    exact ⟨k, Γ, h1, h2, h3, fun x hx hs => h4 x hx (hst hs)⟩
  · rintro s t ⟨k₁, Γ₁, hs1, h01, hb1, hsur1⟩ ⟨k₂, Γ₂, hs2, h02, hb2, hsur2⟩
    obtain ⟨e⟩ : Nonempty (EuclideanSpace ℝ (Fin (k₁ + k₂)) ≃L[ℝ]
        EuclideanSpace ℝ (Fin k₁) × EuclideanSpace ℝ (Fin k₂)) :=
      FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq (by simp)
    set Γ : EuclideanSpace ℝ (Fin (k₁ + k₂)) × M → M :=
      fun p => Γ₁ ((e p.1).1, Γ₂ ((e p.1).2, p.2)) with hΓdef
    have hpair : ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin (k₁ + k₂))).prod (𝓡∂ 4))
        (𝓘(ℝ, EuclideanSpace ℝ (Fin k₂)).prod (𝓡∂ 4)) ∞
        fun p : EuclideanSpace ℝ (Fin (k₁ + k₂)) × M => ((e p.1).2, p.2) :=
      (((contDiff_snd.comp e.contDiff).contMDiff).comp contMDiff_fst).prodMk contMDiff_snd
    have hΓ : ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin (k₁ + k₂))).prod (𝓡∂ 4)) (𝓡∂ 4) ∞ Γ :=
      hs1.comp (((contDiff_fst.comp e.contDiff).contMDiff.comp contMDiff_fst).prodMk
        (hs2.comp hpair))
    refine ⟨k₁ + k₂, Γ, hΓ, fun y => by simp [hΓdef, h01, h02],
      fun w y => by simp only [hΓdef, hb1, hb2], fun x hx hxst => ?_⟩
    -- surjectivity passes to the composite
    have key : ∀ {k : ℕ} {Γ' : EuclideanSpace ℝ (Fin k) × M → M}
        (j : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin (k₁ + k₂))),
        (∀ w y, Γ (j w, y) = Γ' (w, y)) →
        Surjective (mfderivWithin 𝓘(ℝ, Plane × EuclideanSpace ℝ (Fin k)) (𝓡∂ 4)
          (fun p => Γ' (p.2, f p.1)) (unitDisc ×ˢ univ) (x, 0)) →
        Surjective (mfderivWithin 𝓘(ℝ, Plane × EuclideanSpace ℝ (Fin (k₁ + k₂))) (𝓡∂ 4)
          (fun p => Γ (p.2, f p.1)) (unitDisc ×ˢ univ) (x, 0)) := by
      intro k Γ' j hj hsur
      refine surjective_mfderivWithin_of_comp ((ContinuousLinearMap.id ℝ Plane).prodMap j)
        (t := unitDisc ×ˢ univ) (contMDiffOn_moveDisc hfs hΓ)
        (fun p hp => ⟨hp.1, mem_univ _⟩)
        (q := (x, (0 : EuclideanSpace ℝ (Fin k)))) ⟨hx, mem_univ _⟩
        (uniqueDiffOn_disc_prod _ ⟨hx, mem_univ _⟩) (by simp) ?_
      rw [show (fun p : Plane × EuclideanSpace ℝ (Fin (k₁ + k₂)) => Γ (p.2, f p.1)) ∘
        ((ContinuousLinearMap.id ℝ Plane).prodMap j) = fun p => Γ' (p.2, f p.1) from
        funext fun p => hj p.2 (f p.1)]
      exact hsur
    rcases hxst with h | h
    · refine key (e.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ _ _))
        (fun w y => ?_) (hsur1 x hx h)
      simp [hΓdef, h02]
    · refine key (e.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ _ _))
        (fun w y => ?_) (hsur2 x hx h)
      simp [hΓdef, h01]
  · intro x₀ hx₀
    obtain ⟨Γ, h1, h2, h3, h4⟩ := exists_spanning_push hfs htr hx₀
    exact ⟨{x | x ∈ unitDisc → Surjective (mfderivWithin 𝓘(ℝ, Plane × FourSpace) (𝓡∂ 4)
      (fun p => Γ (p.2, f p.1)) (unitDisc ×ˢ univ) (x, 0))},
      h4.mono fun x hx _ => hx, 4, Γ, h1, h2, h3, fun x hx hxt => hxt hx⟩

/-- Where a family of linear maps of `Plane × W` onto `FourSpace` is injective on the first summand,
    the
parameters in `W` which it sends into the image of the first summand form the kernel of a family
of maps onto a plane, which is as smooth. -/
theorem exists_kernel_family {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {s : Set Plane}
    {Λ : Plane → (Plane × W →L[ℝ] FourSpace)} {x₀ : Plane} (hΛs : ContDiffWithinAt ℝ ∞ Λ s x₀)
    (hinj : ∀ a, Λ x₀ (a, 0) = 0 → a = 0) (hsur : Surjective (Λ x₀)) :
    ∃ R : Plane → W →L[ℝ] Plane, ContDiffWithinAt ℝ ∞ R s x₀ ∧ Surjective (R x₀) ∧
      ∀ᶠ x in 𝓝[s] x₀, ∀ w, R x w = 0 ↔ ∃ a : Plane, Λ x (a, 0) = Λ x (0, w) := by
  set D : Plane →L[ℝ] FourSpace :=
    (Λ x₀).comp (ContinuousLinearMap.inl ℝ Plane (W)) with hD
  have hDinj : Injective D := by
    rw [injective_iff_map_eq_zero]
    exact fun a ha => hinj a ha
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.range (D : Plane →ₗ[ℝ] FourSpace))
  have hCdim : finrank ℝ C = 2 := by
    have := Submodule.finrank_add_eq_of_isCompl hC
    rw [LinearMap.finrank_range_of_inj hDinj] at this
    simp only [finrank_euclideanSpace, Fintype.card_fin] at this
    omega
  obtain ⟨e⟩ : Nonempty (Plane ≃L[ℝ] C) :=
    FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq (by simp [hCdim])
  set j : Plane →L[ℝ] FourSpace := C.subtypeL.comp (e : Plane →L[ℝ] C) with hj
  set Θ : Plane → (Plane × Plane →L[ℝ] FourSpace) := fun x =>
    (Λ x).comp ((ContinuousLinearMap.inl ℝ Plane (W)).comp
      (ContinuousLinearMap.fst ℝ Plane Plane)) + j.comp (ContinuousLinearMap.snd ℝ Plane Plane) with
        hΘdef
  have hΘs : ContDiffWithinAt ℝ ∞ Θ s x₀ :=
    (hΛs.clm_comp contDiffWithinAt_const).add contDiffWithinAt_const
  have hΘinj : Injective (Θ x₀) := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨a, b⟩ hab
    have hab' : D a = -(e b : FourSpace) := eq_neg_of_add_eq_zero_left hab
    have h1 : D a ∈ LinearMap.range (D : Plane →ₗ[ℝ] FourSpace) ⊓ C :=
      ⟨⟨a, rfl⟩, hab' ▸ C.neg_mem (e b).2⟩
    rw [hC.inf_eq_bot, Submodule.mem_bot] at h1
    obtain rfl := hDinj (h1.trans (map_zero D).symm)
    rw [map_zero, eq_comm, neg_eq_zero, ZeroMemClass.coe_eq_zero, e.map_eq_zero_iff] at hab'
    rw [hab']
    rfl
  have hΘbij : Bijective (Θ x₀) :=
    ⟨hΘinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)
      (f := (Θ x₀ : Plane × Plane →ₗ[ℝ] FourSpace))).1 hΘinj⟩
  set Θ₀ : (Plane × Plane) ≃L[ℝ] FourSpace :=
    (LinearEquiv.ofBijective (Θ x₀ : Plane × Plane →ₗ[ℝ] FourSpace) hΘbij).toContinuousLinearEquiv
  have hΘ₀ : Θ x₀ = Θ₀ := ContinuousLinearMap.ext fun z => rfl
  set R : Plane → W →L[ℝ] Plane := fun x =>
    (ContinuousLinearMap.snd ℝ Plane Plane).comp ((Θ x).inverse.comp
      ((Λ x).comp (ContinuousLinearMap.inr ℝ Plane (W)))) with hRdef
  have hRs : ContDiffWithinAt ℝ ∞ R s x₀ := by
    have h := contDiffAt_map_inverse (n := ∞) Θ₀
    rw [← hΘ₀] at h
    exact contDiffWithinAt_const.clm_comp
      ((h.comp_contDiffWithinAt (f := Θ) x₀ hΘs).clm_comp
        (hΛs.clm_comp contDiffWithinAt_const))
  refine ⟨R, hRs, fun b => ?_, ?_⟩
  · obtain ⟨⟨a, w⟩, h1⟩ := hsur (j b)
    refine ⟨w, ?_⟩
    have h2 : Λ x₀ (0, w) = Θ₀ (-a, b) := by
      show _ = Θ x₀ (-a, b)
      show _ = Λ x₀ (-a, 0) + j b
      rw [← h1, ← map_add]
      simp
    show ((Θ x₀).inverse (Λ x₀ (0, w))).2 = b
    rw [hΘ₀, ContinuousLinearMap.inverse_equiv, h2]
    simp
  filter_upwards [hΘs.continuousWithinAt.preimage_mem_nhdsWithin
    (hΘ₀ ▸ ContinuousLinearEquiv.nhds Θ₀)] with x hxΘ w
  obtain ⟨e', he'⟩ := hxΘ
  show ((Θ x).inverse (Λ x (0, w))).2 = 0 ↔ _
  rw [← he', ContinuousLinearMap.inverse_equiv]
  constructor
  · intro h
    refine ⟨(e'.symm (Λ x (0, w))).1, ?_⟩
    calc Λ x ((e'.symm (Λ x (0, w))).1, 0) = Θ x (e'.symm (Λ x (0, w))) := by
          rw [show Θ x (e'.symm (Λ x (0, w))) = Λ x ((e'.symm (Λ x (0, w))).1, 0) +
              j (e'.symm (Λ x (0, w))).2 from rfl,
            show (e'.symm (Λ x (0, w))).2 = 0 from h, map_zero, add_zero]
      _ = Λ x (0, w) := by rw [← he']; exact e'.apply_symm_apply _
  · rintro ⟨a, ha⟩
    have h : Λ x (0, w) = e' (a, 0) := by
      show _ = (e' : Plane × Plane →L[ℝ] FourSpace) (a, 0)
      rw [he', ← ha]
      simp [hΘdef]
    show (e'.symm (Λ x (0, w))).2 = 0
    rw [h]
    simp

omit [T2Space M] in
/-- A map of the product of the disc and the plane which is a local diffeomorphism along the disc
becomes one everywhere when the planes are shrunk smoothly into thin tubes. -/
theorem exists_squeeze {H : Plane × Plane → M}
    (hH : ContMDiffOn 𝓘(ℝ, Plane × Plane) (𝓡∂ 4) ∞ H (unitDisc ×ˢ univ))
    (hbij : ∀ x ∈ unitDisc, Bijective
      (mfderivWithin 𝓘(ℝ, Plane × Plane) (𝓡∂ 4) H (unitDisc ×ˢ univ) (x, 0))) :
    ∃ β : Plane → Plane, ContDiff ℝ ∞ β ∧ β 0 = 0 ∧ ∀ x ∈ unitDisc, ∀ v, Bijective
      (mfderivWithin 𝓘(ℝ, Plane × Plane) (𝓡∂ 4) (H ∘ Prod.map id β) (unitDisc ×ˢ univ) (x, v)) := by
  have hu₂ := uniqueDiffOn_disc_prod (T := Plane)
  -- and so on a tube around it
  set O := interior {p : Plane × Plane | p ∈ unitDisc ×ˢ (univ : Set Plane) →
    Bijective (mfderivWithin 𝓘(ℝ, Plane × Plane) (𝓡∂ 4) H (unitDisc ×ˢ univ) p)} with hOdef
  have hO : unitDisc ×ˢ ({0} : Set Plane) ⊆ O := by
    rintro ⟨x, u⟩ ⟨hx, rfl : u = 0⟩
    have hmem : (x, (0 : Plane)) ∈ unitDisc ×ˢ (univ : Set Plane) := ⟨hx, mem_univ _⟩
    have hsrc := mem_extChartAt_source (I := 𝓡∂ 4) (H (x, 0))
    obtain ⟨-, hdψ⟩ := contDiffWithinAt_fderivWithin_extChartAt hH hu₂ hmem hsrc
    obtain ⟨Φ₀, hΦ₀⟩ := exists_fderivWithin_extChartAt hH hu₂ hmem hsrc
    have hx0 : Bijective (fderivWithin ℝ (fun q => extChartAt (𝓡∂ 4) (H (x, 0)) (H q))
        (unitDisc ×ˢ univ) (x, (0 : Plane))) := by
      rw [funext hΦ₀]
      exact Φ₀.bijective.comp (hbij x hx)
    rw [hOdef, mem_interior_iff_mem_nhds, ← Filter.eventually_mem_set]
    refine (eventually_nhdsWithin_iff.1 ?_).mono fun p hp => hp
    filter_upwards [eventually_bijective_of_continuousWithinAt hdψ.continuousWithinAt hx0,
      self_mem_nhdsWithin, (hH.continuousOn _ hmem).preimage_mem_nhdsWithin
        ((isOpen_extChartAt_source (H (x, 0))).mem_nhds hsrc)] with p hp hpS hps
    obtain ⟨Φ, hΦ⟩ := exists_fderivWithin_extChartAt hH hu₂ hpS hps
    rw [funext hΦ] at hp
    exact (Bijective.of_comp_iff' Φ.bijective _).1 hp
  obtain ⟨ε, hε, hεO⟩ := ((isCompact_closedBall (0 : Plane) 1).prod
    isCompact_singleton).exists_thickening_subset_open isOpen_interior hO
  -- squeeze the fibres into the tube
  set q : Plane × Plane → Plane × Plane :=
    Prod.map id (OpenPartialHomeomorph.univBall (0 : Plane) ε) with hqdef
  have hball : ∀ v, OpenPartialHomeomorph.univBall (0 : Plane) ε v ∈ ball (0 : Plane) ε := fun v =>
    OpenPartialHomeomorph.univBall_target (0 : Plane) hε ▸
      (OpenPartialHomeomorph.univBall (0 : Plane) ε).map_source (by simp)
  have hqS : MapsTo q (unitDisc ×ˢ univ) (unitDisc ×ˢ univ) := fun p hp => ⟨hp.1, mem_univ _⟩
  refine ⟨OpenPartialHomeomorph.univBall (0 : Plane) ε, OpenPartialHomeomorph.contDiff_univBall,
    OpenPartialHomeomorph.univBall_apply_zero _ _, fun x hx v => ?_⟩
  have hmem : (x, v) ∈ unitDisc ×ˢ (univ : Set Plane) := ⟨hx, mem_univ _⟩
  set β := fun v => OpenPartialHomeomorph.univBall (0 : Plane) ε v with hβ
  have hd : HasFDerivAt β (fderiv ℝ β v) v :=
    ((OpenPartialHomeomorph.contDiff_univBall (n := ⊤) (c := (0 : Plane)) (r := ε)).differentiable
      (by simp) v).hasFDerivAt
  have hBinj : Injective (fderiv ℝ β v) := by
    set γ := fun w => (OpenPartialHomeomorph.univBall (0 : Plane) ε).symm w with hγ
    have hγd : DifferentiableAt ℝ γ (β v) :=
      ((OpenPartialHomeomorph.contDiffOn_univBall_symm (n := ⊤)).contDiffAt
        (isOpen_ball.mem_nhds (hball v))).differentiableAt (by simp)
    have hid : γ ∘ β = id := funext fun w =>
      (OpenPartialHomeomorph.univBall (0 : Plane) ε).left_inv (by simp)
    have h := (hγd.hasFDerivAt.comp v hd)
    rw [hid] at h
    intro w w' hw
    have h' := h.unique (hasFDerivAt_id v)
    have e1 := congrArg (fun T => T w) h'
    have e2 := congrArg (fun T => T w') h'
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at e1 e2
    rw [← e1, ← e2, hw]
  have hBsur : Surjective (fderiv ℝ β v) :=
    (LinearMap.injective_iff_surjective (f := (fderiv ℝ β v : Plane →ₗ[ℝ] Plane))).1 hBinj
  refine bijective_mfderivWithin_comp hH hqS hmem (hu₂ _ hmem)
    (B := (ContinuousLinearMap.id ℝ Plane).prodMap (fderiv ℝ β v))
    (((hasFDerivAt_id x).prodMap (p := (x, v)) hd).hasFDerivWithinAt) ?_ ?_
  · exact bijective_id.prodMap ⟨hBinj, hBsur⟩
  · have hqO : q (x, v) ∈ O := hεO (mem_thickening_iff.2 ⟨(x, 0), ⟨hx, rfl⟩, by
      have h := hball v
      rw [mem_ball] at h
      rw [hqdef, Prod.map_apply, Prod.dist_eq]
      simp only [id_eq, dist_self]
      exact max_lt hε h⟩)
    exact interior_subset hqO (hqS hmem)

/-- An immersed disc which is transverse to the boundary where it meets it has a thickening: a
smooth map of its product with the plane with bijective differential, under which the boundary
points are those over the boundary points of the disc. -/
theorem exists_thickening (hfs : ContMDiffOn (𝓡 2) (𝓡∂ 4) ∞ f unitDisc)
    (htr : ∀ x ∈ unitDisc, f x ∈ (𝓡∂ 4).boundary M →
      ∃ v, (show FourSpace from mfderivWithin (𝓡 2) (𝓡∂ 4) f unitDisc x v) 0 ≠ 0)
    (hfi : ∀ x ∈ unitDisc, Injective (mfderivWithin (𝓡 2) (𝓡∂ 4) f unitDisc x)) :
    ∃ F : Plane × Plane → M, ContMDiffOn ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) ∞ F (unitDisc ×ˢ univ) ∧
      (∀ x ∈ unitDisc, ∀ v, Bijective
        (mfderivWithin ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) F (unitDisc ×ˢ univ) (x, v))) ∧
      (∀ x ∈ unitDisc, F (x, 0) = f x) ∧
      ∀ x ∈ unitDisc, ∀ v, F (x, v) ∈ (𝓡∂ 4).boundary M ↔ f x ∈ (𝓡∂ 4).boundary M := by
  obtain ⟨k, Γ, hΓ, h0, hb, hsur⟩ := exists_spanning_family hfs htr
  have hG := contMDiffOn_moveDisc hfs hΓ
  set G : Plane × EuclideanSpace ℝ (Fin k) → M := fun p => Γ (p.2, f p.1) with hGdef
  have hu := uniqueDiffOn_disc_prod (T := EuclideanSpace ℝ (Fin k))
  have hu₁ : UniqueDiffOn ℝ unitDisc := uniqueDiffOn_convex (convex_closedBall 0 1)
    (by rw [interior_closedBall _ one_ne_zero]; exact ⟨0, mem_ball_self one_pos⟩)
  have hG0 : ∀ x : Plane, G (x, 0) = f x := fun x => h0 _
  -- the differential along the disc and the parameters with tangent velocity
  let L : Plane → (Plane × EuclideanSpace ℝ (Fin k) →L[ℝ] FourSpace) := fun x =>
    mfderivWithin 𝓘(ℝ, Plane × EuclideanSpace ℝ (Fin k)) (𝓡∂ 4) G (unitDisc ×ˢ univ) (x, 0)
  let K : Plane → Submodule ℝ (EuclideanSpace ℝ (Fin k)) := fun x =>
    (LinearMap.range ((L x).comp (ContinuousLinearMap.inl ℝ Plane (EuclideanSpace ℝ (Fin k)))
      : Plane →ₗ[ℝ] FourSpace)).comap
    ((L x).comp (ContinuousLinearMap.inr ℝ Plane (EuclideanSpace ℝ (Fin k)))
      : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] FourSpace)
  have hK : ∀ x w, w ∈ K x ↔ ∃ a : Plane, L x (a, 0) = L x (0, w) := fun x w => by
    simp [K, Submodule.mem_comap]
  have hinj : ∀ x ∈ unitDisc, ∀ a : Plane, L x (a, 0) = 0 → a = 0 := by
    intro x hx a ha
    have hmem : (x, (0 : EuclideanSpace ℝ (Fin k))) ∈ unitDisc ×ˢ (univ : Set _) := ⟨hx, mem_univ _⟩
    have hsrc : G (x, 0) ∈ (extChartAt (𝓡∂ 4) (f x)).source := by
      rw [hG0]; exact mem_extChartAt_source _
    obtain ⟨Φ, hΦ⟩ := exists_fderivWithin_extChartAt hG hu hmem hsrc
    obtain ⟨hψ, -⟩ := contDiffWithinAt_fderivWithin_extChartAt hG hu hmem hsrc
    obtain ⟨h1, -⟩ := hasFDerivWithinAt_partial hx
      (hψ.differentiableWithinAt (by simp)).hasFDerivWithinAt
    obtain ⟨Φ', hΦ'⟩ := exists_fderivWithin_extChartAt hfs hu₁ hx
      (mem_extChartAt_source (I := 𝓡∂ 4) (f x))
    simp only [hG0] at h1
    have h : Φ' (mfderivWithin 𝓘(ℝ, Plane) (𝓡∂ 4) f unitDisc x a) = 0 := by
      rw [← hΦ', h1.fderivWithin (hu₁ x hx)]
      show fderivWithin ℝ (fun q => extChartAt (𝓡∂ 4) (f x) (G q)) (unitDisc ×ˢ univ) (x, 0) (a, 0)
        = 0
      rw [hΦ, show (mfderivWithin 𝓘(ℝ, Plane × EuclideanSpace ℝ (Fin k)) (𝓡∂ 4) G (unitDisc ×ˢ univ)
        (x, 0) (a, 0)) = (0 : FourSpace) from ha]
      exact Φ.map_zero
    refine hfi x hx ?_
    exact (Φ'.map_eq_zero_iff.1 h).trans (map_zero _).symm
  -- locally the tangent parameters form the kernel of a smooth family of maps onto a plane
  have hloc : ∀ x₀ ∈ unitDisc, ∃ R : Plane → EuclideanSpace ℝ (Fin k) →L[ℝ] Plane,
      ContDiffWithinAt ℝ ∞ R unitDisc x₀ ∧ Surjective (R x₀) ∧
        ∀ᶠ x in 𝓝[unitDisc] x₀, LinearMap.ker (R x : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] Plane) = K x :=
          by
    intro x₀ hx₀
    have hmem : (x₀, (0 : EuclideanSpace ℝ (Fin k))) ∈ unitDisc ×ˢ (univ : Set _) :=
      ⟨hx₀, mem_univ _⟩
    have hsrc : G (x₀, 0) ∈ (extChartAt (𝓡∂ 4) (f x₀)).source := by
      rw [hG0]; exact mem_extChartAt_source _
    obtain ⟨-, hdψ⟩ := contDiffWithinAt_fderivWithin_extChartAt hG hu hmem hsrc
    set Λ := fun x : Plane => fderivWithin ℝ (fun q => extChartAt (𝓡∂ 4) (f x₀) (G q))
      (unitDisc ×ˢ univ) (x, (0 : EuclideanSpace ℝ (Fin k))) with hΛ
    have hΛs : ContDiffWithinAt ℝ ∞ Λ unitDisc x₀ :=
      hdψ.comp x₀ (f := fun x : Plane => (x, (0 : EuclideanSpace ℝ (Fin k))))
        (contDiff_id.prodMk contDiff_const).contDiffWithinAt
        fun z hz => ⟨hz, mem_univ _⟩
    obtain ⟨Φ₀, hΦ₀⟩ := exists_fderivWithin_extChartAt hG hu hmem hsrc
    have hΛ₀ : ∀ v, Λ x₀ v = Φ₀ (L x₀ v) := hΦ₀
    obtain ⟨R, hRs, hRsur, hker⟩ := exists_kernel_family hΛs
      (fun a ha => hinj x₀ hx₀ a (Φ₀.map_eq_zero_iff.1 ((hΛ₀ _).symm.trans ha)))
      fun y => by
        obtain ⟨v, hv⟩ := hsur x₀ hx₀ (Φ₀.symm y)
        exact ⟨v, (hΛ₀ v).trans ((congrArg Φ₀ hv).trans (Φ₀.apply_symm_apply y))⟩
    refine ⟨R, hRs, hRsur, ?_⟩
    have hι : Tendsto (fun x : Plane => (x, (0 : EuclideanSpace ℝ (Fin k)))) (𝓝[unitDisc] x₀)
        (𝓝[unitDisc ×ˢ univ] (x₀, 0)) :=
      (continuous_id.prodMk continuous_const).continuousWithinAt.tendsto_nhdsWithin
        fun z hz => ⟨hz, mem_univ _⟩
    filter_upwards [self_mem_nhdsWithin, hker, hι.eventually ((hG.continuousOn _
      hmem).preimage_mem_nhdsWithin ((isOpen_extChartAt_source (f x₀)).mem_nhds hsrc))]
      with x hx hxR hxs
    replace hxs : G (x, 0) ∈ (extChartAt (𝓡∂ 4) (f x₀)).source := hxs
    obtain ⟨Φ, hΦ⟩ := exists_fderivWithin_extChartAt hG hu
      (show (x, (0 : EuclideanSpace ℝ (Fin k))) ∈ unitDisc ×ˢ univ from ⟨hx, mem_univ _⟩) hxs
    ext w
    rw [LinearMap.mem_ker, hK]
    exact (hxR w).trans (exists_congr fun a =>
      ⟨fun h => Φ.injective ((hΦ _).symm.trans (h.trans (hΦ _))),
        fun h => (hΦ _).trans ((congrArg Φ h).trans (hΦ _).symm)⟩)
  -- a frame of the complementary planes
  set P : Plane → EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
    fun x => (K x)ᗮ.starProjection with hPdef
  have hPs : ContDiffOn ℝ ∞ P unitDisc := fun x₀ hx₀ => by
    obtain ⟨R, hR, hRsur, hker⟩ := hloc x₀ hx₀
    refine (contDiffWithinAt_starProjection_ker_orthogonal hR hx₀ hRsur
      ).congr_of_eventuallyEq_of_mem ?_ hx₀
    filter_upwards [hker] with x hx
    simp only [hPdef, hx]
  have h0D : (0 : Plane) ∈ unitDisc := mem_closedBall_self zero_le_one
  have hdim : finrank ℝ (K 0)ᗮ = 2 := by
    obtain ⟨R, -, hRsur, hker⟩ := hloc 0 h0D
    refine Submodule.finrank_add_finrank_orthogonal' ?_
    rw [← hker.self_of_nhdsWithin h0D, add_comm]
    have h := LinearMap.finrank_range_add_finrank_ker
      (R 0 : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] Plane)
    rwa [LinearMap.range_eq_top.2 hRsur, finrank_top, finrank_euclideanSpace_fin] at h
  set b := finBasisOfFinrankEq ℝ _ hdim
  obtain ⟨a, ha, hframe⟩ := exists_frame_of_projection hPs
    (fun x _ v => Submodule.starProjection_eq_self_iff.2
      (Submodule.starProjection_apply_mem _ _))
    (a₀ := fun i => (b i : EuclideanSpace ℝ (Fin k)))
    (b.linearIndependent.map' (K 0)ᗮ.subtype (Submodule.ker_subtype _))
    (fun i => Submodule.starProjection_eq_self_iff.2 (b i).2)
  set σ : Plane × Plane → EuclideanSpace ℝ (Fin k) := fun p => ∑ i, p.2 i • a i p.1 with hσdef
  have hσ : ContDiffOn ℝ ∞ σ (unitDisc ×ˢ univ) := ContDiffOn.sum fun i _ =>
    (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd).contDiffOn).smul
      ((ha i).comp contDiff_fst.contDiffOn fun p hp => hp.1)
  set g : Plane × Plane → Plane × EuclideanSpace ℝ (Fin k) := fun p => (p.1, σ p) with hgdef
  have hg : ContDiffOn ℝ ∞ g (unitDisc ×ˢ univ) := contDiff_fst.contDiffOn.prodMk hσ
  have hgS : MapsTo g (unitDisc ×ˢ univ) (unitDisc ×ˢ univ) := fun p hp => ⟨hp.1, mem_univ _⟩
  set H : Plane × Plane → M := G ∘ g with hHdef
  have hH : ContMDiffOn 𝓘(ℝ, Plane × Plane) (𝓡∂ 4) ∞ H (unitDisc ×ˢ univ) :=
      hG.comp hg.contMDiffOn hgS
  have hu₂ := uniqueDiffOn_disc_prod (T := Plane)
  -- the differential is bijective along the disc
  have hbij : ∀ x ∈ unitDisc, Bijective
      (mfderivWithin 𝓘(ℝ, Plane × Plane) (𝓡∂ 4) H (unitDisc ×ˢ univ) (x, 0)) := by
    intro x hx
    have hmem : (x, (0 : Plane)) ∈ unitDisc ×ˢ (univ : Set Plane) := ⟨hx, mem_univ _⟩
    obtain ⟨J, hJ⟩ : DifferentiableWithinAt ℝ g (unitDisc ×ˢ univ) (x, 0) :=
      (hg _ hmem).differentiableWithinAt (by simp)
    obtain ⟨h1, h2⟩ := hasFDerivWithinAt_partial hx hJ
    have hg0 : ∀ z, g (z, 0) = (z, 0) := fun z => by simp [hgdef, hσdef]
    simp only [hg0] at h1
    have hJ1 : J.comp (ContinuousLinearMap.inl ℝ Plane Plane) =
        ContinuousLinearMap.inl ℝ Plane (EuclideanSpace ℝ (Fin k)) :=
      (hu₁ x hx).eq h1 (hasFDerivAt_prodMk_left x 0).hasFDerivWithinAt
    let B : Plane →L[ℝ] EuclideanSpace ℝ (Fin k) :=
      ∑ i, (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (a i x)
    have hB : ∀ u, B u = ∑ i, u i • a i x := fun u => by simp [B]
    have hJ2 : J.comp (ContinuousLinearMap.inr ℝ Plane Plane) = (0 : Plane →L[ℝ] Plane).prod B := by
      refine h2.unique ?_
      have : (fun u => g (x, u)) = fun u => (x, B u) := funext fun u => by simp [hgdef, hσdef, hB]
      rw [this]
      exact (hasFDerivAt_const x (0 : Plane)).prodMk B.hasFDerivAt
    have hJv : ∀ v u, J (v, u) = (v, B u) := fun v u => by
      have e1 : J (v, 0) = (v, 0) := congrArg (fun T => T v) hJ1
      have e2 : J (0, u) = (0, B u) := congrArg (fun T => T u) hJ2
      rw [show (v, u) = (v, (0 : Plane)) + ((0 : Plane), u) by simp, map_add, e1, e2]
      simp
    have hchain : ∀ z, mfderivWithin 𝓘(ℝ, Plane × Plane) (𝓡∂ 4) H (unitDisc ×ˢ univ) (x, 0) z =
        L x (J z) := fun z => by
      rw [hHdef, mfderivWithin_comp (I' := 𝓘(ℝ, Plane × EuclideanSpace ℝ (Fin k)))
        (u := unitDisc ×ˢ univ) (x, (0 : Plane))
        (by rw [hg0]; exact (hG (x, 0) ⟨hx, mem_univ _⟩).mdifferentiableWithinAt (by simp))
        hJ.hasMFDerivWithinAt.mdifferentiableWithinAt hgS
        (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (hu₂ _ hmem)),
        mfderivWithin_eq_fderivWithin, hJ.fderivWithin (hu₂ _ hmem)]
      show (show FourSpace from mfderivWithin 𝓘(ℝ, Plane × EuclideanSpace ℝ (Fin k)) (𝓡∂ 4) G
        (unitDisc ×ˢ univ)
        (g (x, 0)) (J z)) = L x (J z)
      rw [hg0]
      rfl
    let Λ : Plane × Plane →L[ℝ] FourSpace :=
      mfderivWithin 𝓘(ℝ, Plane × Plane) (𝓡∂ 4) H (unitDisc ×ˢ univ) (x, 0)
    have hinjΛ : Injective Λ := by
      rw [injective_iff_map_eq_zero]
      rintro ⟨v, u⟩ hz
      have hz' : L x (v, B u) = 0 := by rw [← hJv]; exact (hchain _).symm.trans hz
      have hmemK : B u ∈ K x := by
        refine (hK x _).2 ⟨-v, ?_⟩
        rw [← sub_eq_zero, ← map_sub, show (-v, (0 : EuclideanSpace ℝ (Fin k))) - (0, B u) =
          -(v, B u) by simp, map_neg, hz', neg_zero]
      have hmemO : B u ∈ (K x)ᗮ := by
        rw [hB]
        exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
          (Submodule.starProjection_eq_self_iff.1 ((hframe x hx).2 i))
      have hBu : B u = 0 := inner_self_eq_zero.1 (hmemO _ hmemK)
      have hu0 : u = 0 := PiLp.ext fun i =>
        Fintype.linearIndependent_iff.1 (hframe x hx).1 (fun i => u i) (by rw [← hB, hBu]) i
      rw [hBu] at hz'
      rw [hinj x hx v hz', hu0]
      rfl
    exact ⟨hinjΛ, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)
      (f := (Λ : Plane × Plane →ₗ[ℝ] FourSpace))).1 hinjΛ⟩
  obtain ⟨β, hβ, hβ0, hβbij⟩ := exists_squeeze hH hbij
  refine ⟨H ∘ Prod.map id β, ?_, fun x hx v => ?_, fun x hx => ?_, fun x hx v => ?_⟩
  · have h : ContMDiffOn 𝓘(ℝ, Plane × Plane) (𝓡∂ 4) ∞ (H ∘ Prod.map id β) (unitDisc ×ˢ univ) :=
      hH.comp (contDiff_id.prodMap hβ).contMDiff.contMDiffOn
      fun p hp => ⟨hp.1, mem_univ _⟩
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact h
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hβbij x hx v
  · show Γ (σ (x, β 0), f x) = f x
    simp [hσdef, hβ0, h0]
  · exact hb _ _

/-- **Every generically immersed disc has a normal thickening.** -/
theorem exists_isNormalThickening (hf : Manifold.IsGenericDiscImmersion f) :
    ∃ F : Plane × Plane → M, Manifold.IsNormalThickening f F := by
  obtain ⟨F, h1, h2, h3, h4⟩ := exists_thickening hf.contMDiffOn
    (fun x hx hxb => hf.transverse_boundary x ((hf.mem_boundary_iff x hx).1 hxb))
    hf.injective_mfderivWithin
  exact ⟨F, h1, h2, h3, fun x hx v => (h4 x hx v).trans (hf.mem_boundary_iff x hx)⟩

end DiscEmbedding
