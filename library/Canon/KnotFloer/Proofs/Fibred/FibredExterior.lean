/-
The exterior of a fibred knot with a fibre surface as sheet and an angle without critical points.
-/
import Canon.Bridge.Proofs.Knot.Genus
import Canon.Bridge.Proofs.Knot.Sphere
import Canon.Bridge.Proofs.Knot.SphereLink
import Canon.KnotFloer.Proofs.Fibred.ExteriorPiece
import Canon.Lemmas.ContactOpenBook.RadialProjection
import Canon.Lemmas.ContactOpenBook.Tubes
import Canon.Lemmas.FloerApplications.KnotFibred.BindingPage
import Canon.Lemmas.FloerApplications.KnotFibred.CircleMap
import Canon.Lemmas.FloerApplications.KnotFibred.Proofs.FibreGenus
import Canon.Lemmas.FloerApplications.KnotFibred.Proofs.SmoothFibration
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.LinkDrilling
import Canon.Other.Proofs.Lemmas.Manifold.BorromeanTubes
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.ChartOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SeifertTubeExists

/-!
# The exterior of a fibred knot

A fibred knot is isotopic to a knot of space with a Seifert surface of least genus whose
exterior has an angle without critical points: the argument of a smooth function on the sphere
that vanishes exactly on the knot, read in a tube where it is a positive multiple of the disc
coordinate, so that the surface is the level of the angle over `1`.

## Main results

* `FarFloer.FibredDetection.exists_surfaceExterior_of_isFibred`
-/

noncomputable section

open Set Metric Function Filter Topology Module Canon Canon.Sutured
open scoped Manifold ContDiff ComplexConjugate

namespace FarFloer.FibredDetection

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- A regular connected zero set of a smooth function on the sphere has a tube off a given point
in which the function is a positive multiple of the disc coordinate. -/
theorem exists_openTube_of_regular {g : SphereThree → ℂ}
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ g)
    (hreg : ∀ x, g x = 0 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) g x))
    (hconn : IsConnected {x | g x = 0}) {p₀ : SphereThree} (hp₀ : g p₀ ≠ 0) :
    ∃ σ : Circle × ℂ → SphereThree, IsOpenEmbedding σ ∧
      IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ σ ∧
      range (fun z : Circle => σ (z, 0)) = {x | g x = 0} ∧ p₀ ∉ range σ ∧
      ∀ z w, ∃ c : ℝ, 0 < c ∧ g (σ (z, w)) = c • w := by
  classical
  obtain ⟨n, L, T, hL, -, hT⟩ :=
    ContactOpenBook.exists_link_tube_of_regular (Manifold.sphereOrientation 3) hg hreg
  -- one component
  obtain ⟨i₀, -⟩ : ∃ i : Fin n, True := by
    obtain ⟨x, hx⟩ := hconn.nonempty
    rw [← hL] at hx
    obtain ⟨i, -⟩ := mem_iUnion.1 hx
    exact ⟨i, trivial⟩
  have hcl : ∀ i, IsClosed (range (L i)) := fun i =>
    ((L.periodic i).compact_of_continuous Real.two_pi_pos.ne'
      (L.contMDiff i).continuous).isClosed
  have hcar : range (L i₀) = {x | g x = 0} := by
    refine Subset.antisymm (fun x hx => hL ▸ mem_iUnion.2 ⟨i₀, hx⟩) fun x hx =>
      by_contra fun hx' => ?_
    set B := ⋃ i ∈ {i | i ≠ i₀}, range (L i)
    have hB : IsClosed B := (Set.toFinite _).isClosed_biUnion fun i _ => hcl i
    have hsub : {x | g x = 0} ⊆ range (L i₀) ∪ B := by
      rw [← hL]
      refine iUnion_subset fun i y hy => ?_
      rcases eq_or_ne i i₀ with rfl | hi
      · exact Or.inl hy
      · exact Or.inr (mem_biUnion (show i ∈ {i | i ≠ i₀} from hi) hy)
    obtain ⟨y, -, hy1, hy2⟩ := (isPreconnected_closed_iff.1 hconn.2) _ _ (hcl i₀) hB hsub
      ⟨L i₀ 0, hL ▸ mem_iUnion.2 ⟨i₀, 0, rfl⟩, mem_range_self 0⟩
      ⟨x, hx, (hsub hx).resolve_left hx'⟩
    obtain ⟨s, rfl⟩ := hy1
    obtain ⟨i, hi, t, ht⟩ := mem_iUnion₂.1 hy2
    rw [← T.core, ← T.core] at ht
    exact hi (T.injective ht).1
  set σ₀ : Circle × ℂ → SphereThree := fun q => T i₀ (Complex.arg (q.1 : ℂ), q.2)
  have hd₀ : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ σ₀ :=
    SeibergWitten.TorsionSide.isLocalDiffeomorph_apply_arg T i₀
  have hinj₀ : Injective σ₀ := fun p q h => by
    obtain ⟨-, hw, m, hm⟩ := T.injective h
    refine Prod.ext ?_ hw
    rw [← Circle.exp_arg p.1, ← Circle.exp_arg q.1]
    exact Circle.exp_eq_exp.2 ⟨m, by linarith⟩
  -- squeeze the discs off the point
  obtain ⟨r, hr, hrp⟩ : ∃ r : ℝ, 0 < r ∧ ∀ q : Circle × ℂ, ‖q.2‖ < r → σ₀ q ≠ p₀ := by
    by_cases h : ∃ q, σ₀ q = p₀
    · obtain ⟨q, hq⟩ := h
      refine ⟨‖q.2‖, norm_pos_iff.2 fun h0 => hp₀ ?_, fun q' hq' h' =>
        absurd hq' (by rw [hinj₀ (h'.trans hq.symm)]; exact lt_irrefl _)⟩
      obtain ⟨c, -, hc⟩ := hT i₀ (Complex.arg (q.1 : ℂ)) q.2
      rw [← hq]
      show g (T i₀ _) = 0
      rw [hc, h0, smul_zero]
    · exact ⟨1, one_pos, fun q _ => fun hq => h ⟨q, hq⟩⟩
  set σ : Circle × ℂ → SphereThree := fun q => σ₀ (q.1, BorromeanTubes.squeeze r q.2)
  have hd : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ σ := fun p =>
    (((Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph p.1).prodMap
      (BorromeanTubes.isLocalDiffeomorph_squeeze hr.ne' p.2)).comp _ _ (hd₀ _)
  refine ⟨σ, hd.isOpenEmbedding' fun p q h => ?_, hd, ?_, ?_, fun z w => ?_⟩
  · have h' := hinj₀ h
    exact Prod.ext (congrArg Prod.fst h' :)
      (BorromeanTubes.injective_squeeze hr.ne' (congrArg Prod.snd h' :))
  · rw [← hcar]
    ext x
    simp only [σ, σ₀, BorromeanTubes.squeeze_zero, T.core, mem_range]
    refine ⟨fun ⟨z, hz⟩ => ⟨_, hz⟩, fun ⟨t, ht⟩ => ⟨Circle.exp t, ?_⟩⟩
    rw [← T.core, T.apply_arg_exp, T.core, ht]
  · rintro ⟨q, hq⟩
    exact hrp _ (BorromeanTubes.norm_squeeze_lt hr _) hq
  · obtain ⟨c, hc, he⟩ := hT i₀ (Complex.arg (z : ℂ)) (BorromeanTubes.squeeze r w)
    refine ⟨c * (r * (Real.sqrt (1 + ‖w‖ ^ 2))⁻¹), by positivity, he.trans ?_⟩
    rw [BorromeanTubes.squeeze, OpenPartialHomeomorph.univUnitBall_apply, smul_smul, smul_smul]
    congr 1
    ring

/-- A lift to space of a tube of the sphere that misses the pole is an open smooth embedding. -/
theorem isOpenEmbedding_and_contMDiff_of_toSphereThree_comp {σ : Circle × ℂ → SphereThree}
    (hσ : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ σ) (hσe : IsOpenEmbedding σ)
    {τ : Circle × ℂ → EuclideanSpace ℝ (Fin 3)} (hτ : ∀ q, toSphereThree (τ q) = σ q) :
    IsOpenEmbedding τ ∧ ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ τ := by
  have hloc : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ toSphereThree :=
    isLocalDiffeomorph_of_bijective_mfderiv contMDiff_toSphereThree fun p =>
      (preservesOrientationAt_toSphereThree p).bijective
  have hc : toSphereThree ∘ τ = σ := funext hτ
  have hτc : Continuous τ := by
    rw [isOpenEmbedding_toSphereThree.isEmbedding.continuous_iff, hc]
    exact hσe.continuous
  refine ⟨(isOpenEmbedding_toSphereThree.of_comp_iff τ).1 (hc ▸ hσe), fun q => ?_⟩
  refine ((hloc (τ q)).localInverse_contMDiffAt.comp_of_eq (hσ q).contMDiffAt
    (hτ q).symm).congr_of_eventuallyEq ?_
  filter_upwards [hτc.continuousAt.eventually (hloc (τ q)).localInverse_eventuallyEq_left]
    with u hu
  rw [comp_apply, ← hτ u]
  exact hu.symm

/-- **A regular angle on a surface exterior.**  A smooth function on the sphere that vanishes
exactly on a knot, has regular angle elsewhere and is a positive multiple of the disc coordinate
in an oriented tube gives the exterior of the knot with the surface where it is real and not
negative as the sheet of an angle without critical points. -/
theorem exists_surfaceExterior_of_function {K : Canon.Knot} (F : SeifertSurface K.1)
    {g : SphereThree → ℂ} (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ g)
    (h0 : ∀ x, g x = 0 ↔ x ∈ K.1.sphereImage)
    (hgreg : ∀ x, g x ≠ 0 → ∃ v : TangentSpace (𝓡 3) x,
      (conj (g x) * mvfderiv (𝓡 3) g x v).im ≠ 0)
    (hF : toSphereThree '' F.carrier = {x | (g x).im = 0 ∧ 0 ≤ (g x).re})
    {τ : Circle × ℂ → EuclideanSpace ℝ (Fin 3)} (hτ : IsOpenEmbedding τ)
    (hτs : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ τ)
    (hor : IsOrientedTube (ManifoldOrientation.sphere 3) K.1.sphereImage (toSphereThree ∘ τ))
    (hmul : ∀ z w, ∃ c : ℝ, 0 < c ∧ g (toSphereThree (τ (z, w))) = c • w) :
    ∃ E φ, IsSurfaceExterior F τ E φ ∧
      ∀ x, 0 ≤ E.height x → ∃ v : TangentSpace (𝓡 3) x,
        (conj (φ x) * mvfderiv (𝓡 3) φ x v).im ≠ 0 := by
  set f : Circle × ℂ → SphereThree := toSphereThree ∘ τ with hf
  have hfe : IsOpenEmbedding f := hor.isOpenEmbedding
  have hfl : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ f := hor.isLocalDiffeomorph
  obtain ⟨E, hside, hHf, hout, hsign, hfill⟩ := exists_exteriorPiece hfe hfl
  -- away from the core the function is bounded below
  set A : Set SphereThree := (f '' (univ ×ˢ ball 0 (1 / 2)))ᶜ
  have hA0 : ∀ x ∈ A, g x ≠ 0 := fun x hx h => by
    rw [h0, ← hor.range_core] at h
    obtain ⟨z, rfl⟩ := h
    exact hx ⟨(z, 0), ⟨trivial, mem_ball_self (by norm_num)⟩, rfl⟩
  have hEA : ∀ x, 0 ≤ E.height x → x ∈ A := fun x hx hxA =>
    hside.le hx (image_mono (Set.prod_mono Subset.rfl (ball_subset_ball (by norm_num))) hxA)
  have hAt : ∀ z, ∀ w : ℂ, 1 / 2 ≤ ‖w‖ → f (z, w) ∈ A := fun z w hw ⟨q, hq, hqe⟩ => by
    obtain rfl := hfe.injective hqe
    exact (mem_ball_zero_iff.1 hq.2).not_ge hw
  obtain ⟨m, hm, hmA⟩ : ∃ m : ℝ, 0 < m ∧ ∀ x ∈ A, m ≤ ‖g x‖ := by
    have hAc : IsCompact A :=
      (hfe.isOpenMap _ (isOpen_univ.prod isOpen_ball)).isClosed_compl.isCompact
    obtain ⟨x, hx, hmin⟩ := hAc.exists_isMinOn ⟨f (1, 1), hAt 1 1 (by norm_num)⟩
      hg.continuous.norm.continuousOn
    exact ⟨‖g x‖, norm_pos_iff.2 (hA0 x hx), fun y hy => hmin hy⟩
  obtain ⟨ν, hν, -, hνout, -⟩ := exists_capProfile (half_pos hm) (half_lt_self hm)
  set φ : SphereThree → ℂ := fun x => ν (g x)
  have hφs : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ := hν.contMDiff.comp hg
  have hφA : ∀ x ∈ A, φ x = g x / (‖g x‖ : ℂ) := fun x hx => hνout _ (hmA x hx)
  have hφ1 : ∀ x ∈ A, ‖φ x‖ = 1 := fun x hx => by
    rw [hφA x hx, norm_div, Complex.norm_real, norm_norm,
      div_self (norm_ne_zero_iff.2 (hA0 x hx))]
  have hregφ : ∀ x, 0 ≤ E.height x → ∃ v : TangentSpace (𝓡 3) x,
      (conj (φ x) * mvfderiv (𝓡 3) φ x v).im ≠ 0 := fun x hx => by
    obtain ⟨v, hv⟩ := hgreg x (hA0 x (hEA x hx))
    have hne := hA0 x (hEA x hx)
    refine ⟨v, ?_⟩
    have hev : φ =ᶠ[𝓝 x] (fun u : ℂ => u / (‖u‖ : ℂ)) ∘ g := by
      have hcl : f '' (univ ×ˢ closedBall 0 (1 / 2)) ∈ {s | IsClosed s} :=
        ((isCompact_univ.prod (isCompact_closedBall _ _)).image hfe.continuous).isClosed
      have hxn : x ∉ f '' (univ ×ˢ closedBall 0 (1 / 2)) := fun h => hside.le hx
        (image_mono (Set.prod_mono Subset.rfl (closedBall_subset_ball (by norm_num))) h)
      filter_upwards [(show IsClosed _ from hcl).isOpen_compl.mem_nhds hxn] with y hy
      exact hφA y fun h => hy (image_mono (Set.prod_mono Subset.rfl ball_subset_closedBall) h)
    have hu := (ContactOpenBook.contDiffAt_unit hne).differentiableAt (by simp)
    have h := mfderiv_comp x hu.mdifferentiableAt (hg.mdifferentiableAt (by simp))
    rw [← hev.mfderiv_eq, mfderiv_eq_fderiv] at h
    have e : mvfderiv (𝓡 3) φ x v =
        fderiv ℝ (fun u : ℂ => u / (‖u‖ : ℂ)) (g x) (mvfderiv (𝓡 3) g x v) :=
      congrArg (fun L : TangentSpace (𝓡 3) x →L[ℝ] ℂ => L v) h
    rw [e, hφA x (hEA x hx), ContactOpenBook.im_conj_unit_fderiv hne]
    exact div_ne_zero hv (pow_ne_zero 2 (norm_ne_zero_iff.2 hne))
  have hsheet : ∀ x, 0 ≤ E.height x → (φ x = 1 ↔ x ∈ toSphereThree '' F.carrier) := fun x hx => by
    have hne := hA0 x (hEA x hx)
    rw [hF, hφA x (hEA x hx), div_eq_one_iff_eq (by simpa using hne)]
    show g x = (‖g x‖ : ℂ) ↔ (g x).im = 0 ∧ 0 ≤ (g x).re
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [h]
      simp
    · exact Complex.ext (by simp [Complex.norm_def, Complex.normSq_apply, h.1,
        Real.sqrt_mul_self h.2]) (by simp [h.1])
  have hφtube : ∀ z, ∀ w : ℂ, 1 / 2 < ‖w‖ → ‖w‖ < 2 → φ (f (z, w)) = w / (‖w‖ : ℂ) := by
    intro z w h1 _
    obtain ⟨c, hc, he⟩ := hmul z w
    rw [hφA _ (hAt z w h1.le), show g (f (z, w)) = c • w from he, norm_smul,
      Real.norm_of_nonneg hc.le, Complex.real_smul, Complex.ofReal_mul,
      mul_div_mul_left _ _ (Complex.ofReal_ne_zero.2 hc.ne')]
  have himφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (φ y).im :=
    Complex.imCLM.contDiff.contMDiff.comp hφs
  have htrans : ∀ x, E.height x = 0 → φ x = 1 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (E.height y, (φ y).im)) x) :=
    fun x hx h1 => by
    obtain ⟨⟨z, w⟩, ⟨-, hw⟩, rfl⟩ : x ∈ f '' (univ ×ˢ ball 0 2) :=
      not_not.1 fun h => by linarith [hout x h]
    rw [hHf z w (mem_ball_zero_iff.1 hw)] at hx
    have hw1 : ‖w‖ = 1 := by nlinarith [norm_nonneg w]
    have hw' : w = 1 := by
      rwa [hφtube z w (by linarith) (by linarith), hw1, Complex.ofReal_one, div_one] at h1
    subst hw'
    have hev : (fun v : ℂ => (E.height (f (z, v)), (φ (f (z, v))).im)) =ᶠ[𝓝 (1 : ℂ)]
        fun v => (‖v‖ ^ 2 - 1, v.im / ‖v‖) := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
        (show (1 / 2 : ℝ) < ‖(1 : ℂ)‖ by norm_num),
        (isOpen_lt continuous_norm continuous_const).mem_nhds
          (show ‖(1 : ℂ)‖ < 2 by norm_num)] with v h1 h2
      rw [hHf z v h2, hφtube z v h1 h2, Complex.div_ofReal_im]
    have hd : HasFDerivAt (fun v : ℂ => (‖v‖ ^ 2 - 1, v.im / ‖v‖))
        (((2 : ℝ) • Complex.reCLM).prod Complex.imCLM) (1 : ℂ) := by
      have h1 : HasFDerivAt (fun v : ℂ => ‖v‖ ^ 2 - 1) ((2 : ℝ) • Complex.reCLM) (1 : ℂ) := by
        refine ((hasStrictFDerivAt_norm_sq (1 : ℂ)).hasFDerivAt.sub_const 1).congr_fderiv ?_
        ext v
        simp [Complex.inner, two_mul]
      have hn : HasFDerivAt (fun v : ℂ => ‖v‖⁻¹) (fderiv ℝ (fun v : ℂ => ‖v‖⁻¹) 1) (1 : ℂ) :=
        (((contDiffAt_norm ℝ one_ne_zero).differentiableAt one_ne_zero).inv
          (by simp)).hasFDerivAt
      refine h1.prodMk ((Complex.imCLM.hasFDerivAt.mul hn).congr_fderiv ?_)
      ext v
      simp
    intro y
    have hP := ((E.isCompactSide.contMDiff.prodMk_space himφ).mdifferentiableAt (by simp)
      (x := f (z, 1)))
    have h := mfderiv_comp (1 : ℂ) hP
      ((hfl.contMDiff.mdifferentiableAt (by simp)).comp (1 : ℂ)
        (mdifferentiableAt_const.prodMk mdifferentiableAt_id) :
        MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 3) (fun v : ℂ => f (z, v)) 1)
    rw [show (fun y => (E.height y, (φ y).im)) ∘ (f ∘ Prod.mk z) =
      fun v => (E.height (f (z, v)), (φ (f (z, v))).im) from rfl,
      (hd.congr_of_eventuallyEq hev).hasMFDerivAt.mfderiv] at h
    refine ⟨_, (congrArg (fun L : ℂ →L[ℝ] ℝ × ℝ => L (⟨y.1 / 2, y.2⟩ : ℂ)) h).symm.trans ?_⟩
    change ((2 : ℝ) * (y.1 / 2), y.2) = y
    exact Prod.ext (mul_div_cancel₀ _ two_ne_zero) rfl
  refine ⟨E, φ, ⟨hτ, hτs, ?_, fun z w => ?_, hside, hHf, hout, hsign, hfill,
    ⟨hφs, fun x hx => hφ1 x (hEA x hx), fun x hx h1 h => ?_, htrans,
      fun x _ h => absurd h (by rw [hsign]; norm_num),
      fun x h => absurd h (by rw [hfill]; exact notMem_empty x)⟩, hφtube, ?_⟩, hregφ⟩
  · have hne : ∀ x : ↥(K.1.sphereImageᶜ), g x ≠ 0 := fun x h => x.2 ((h0 x).1 h)
    have hmem : ∀ x : ↥(K.1.sphereImageᶜ), g x / (‖g x‖ : ℂ) ∈ Submonoid.unitSphere ℂ := fun x => by
      simp [Submonoid.unitSphere, hne x]
    let χ : C(↥(K.1.sphereImageᶜ), Circle) := ⟨fun x => ⟨g x / (‖g x‖ : ℂ), hmem x⟩,
      ((hg.continuous.comp continuous_subtype_val).div
        (Complex.continuous_ofReal.comp (hg.continuous.comp continuous_subtype_val).norm)
        fun x => by simpa using hne x).subtype_mk hmem⟩
    refine isSeifertFramedTube_of_circleMap hor χ fun z u h => Subtype.ext ?_
    obtain ⟨c, hc, he⟩ := hmul z u
    show g (toSphereThree (τ (z, u))) / (‖g (toSphereThree (τ (z, u)))‖ : ℂ) = u
    rw [he, norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg hc.le, Complex.real_smul,
      mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hc.ne')]
  · obtain ⟨c, hc, he⟩ := hmul z w
    rw [← toSphereThree_injective.mem_set_image, hF]
    show (g (toSphereThree (τ (z, w)))).im = 0 ∧ _ ↔ _
    simp only [he, Complex.smul_im, Complex.smul_re, smul_eq_mul, mul_eq_zero, hc.ne', false_or,
      mul_nonneg_iff_of_pos_left hc]
  · obtain ⟨v, hv⟩ := hregφ x hx
    rw [h1, map_one, one_mul] at hv
    have hc := mfderiv_comp x Complex.imCLM.mdifferentiableAt
      (hφs.mdifferentiableAt (by simp) (x := x))
    rw [show (Complex.imCLM : ℂ → ℝ) ∘ φ = fun y => (φ y).im from rfl, h,
      Complex.imCLM.mfderiv_eq] at hc
    exact hv (congrArg (fun L : TangentSpace (𝓡 3) x →L[ℝ] ℝ => L v) hc).symm
  · refine Set.ext fun x => ⟨fun ⟨hx, h1⟩ => ?_, ?_⟩
    · obtain ⟨p, hp, rfl⟩ := (hsheet x hx).1 h1
      exact ⟨p, ⟨hp, fun ⟨q, hq, hqp⟩ => hside.le hx ⟨q, hq, by rw [← hqp]; rfl⟩⟩, rfl⟩
    · rintro ⟨p, ⟨hp, hpB⟩, rfl⟩
      have hx : 0 ≤ E.height (toSphereThree p) := hside.ge fun ⟨q, hq, hqp⟩ =>
        hpB ⟨q, hq, toSphereThree_injective hqp⟩
      exact ⟨hx, (hsheet _ hx).2 ⟨p, hp, rfl⟩⟩

/-- **The exterior of a fibred knot.**  A fibred knot of the 3-sphere is isotopic to the link of a
knot of space with a Seifert surface of least genus that is the sheet of an exterior whose angle
has no critical point. -/
theorem exists_surfaceExterior_of_isFibred
    {K : _root_.Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : _root_.Knot.IsFibred K) :
    ∃ (k : _root_.Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
      (F : SeifertSurface k.toPeriodOneKnot.1) (τ : Circle × ℂ → EuclideanSpace ℝ (Fin 3))
      (E : Piece SphereThree) (φ : SphereThree → ℂ), K.IsotopicB k.toSphere ∧
      F.HasGenus (_root_.Knot.genus K) ∧
      k.toPeriodOneKnot.1.HasSeifertGenus (_root_.Knot.genus K) ∧
      IsSurfaceExterior F τ E φ ∧
      ∀ x, 0 ≤ E.height x → ∃ v : TangentSpace (𝓡 3) x,
        (conj (φ x) * mvfderiv (𝓡 3) φ x v).im ≠ 0 := by
  obtain ⟨k, hk⟩ := _root_.Knot.Link.exists_isotopic_toSphere K
  obtain ⟨f, hf, hf0, hfsub, hfreg⟩ :=
    exists_bindingFunction_of_isFibred ((_root_.Knot.isFibred_iff_of_isotopic_sphere hk).1 hK)
  obtain ⟨u, hu, hpage⟩ := exists_isFibreSurface_level k hf hf0 hfsub hfreg
  set g : SphereThree → ℂ := fun x => conj (u : ℂ) * f x
  have hu0 : conj (u : ℂ) ≠ 0 := by simp
  have hgd : ∀ x v, mvfderiv (𝓡 3) g x v = conj (u : ℂ) * mvfderiv (𝓡 3) f x v := fun x v => by
    have h := mfderiv_comp x (conj (u : ℂ) • ContinuousLinearMap.id ℝ ℂ).mdifferentiableAt
      (hf.mdifferentiableAt (by simp) (x := x))
    rw [ContinuousLinearMap.mfderiv_eq] at h
    exact congrArg (fun L : TangentSpace (𝓡 3) x →L[ℝ] ℂ => L v) h
  have hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ g :=
    (conj (u : ℂ) • ContinuousLinearMap.id ℝ ℂ).contMDiff.comp hf
  have hg0 : ∀ x, g x = 0 ↔ x ∈ k.toPeriodOneKnot.1.sphereImage := fun x => by
    show conj (u : ℂ) * f x = 0 ↔ _
    rw [mul_eq_zero, or_iff_right hu0, hf0, _root_.Knot.Link.carrier_toSphere]
    show _ ↔ x ∈ toSphereThree '' k.toPeriodOne.image
    rw [_root_.Knot.Link.image_toPeriodOne, _root_.Knot.toSphereThree_eq_stereoInv]
  have hgsub : ∀ x, g x = 0 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) g x) := fun x hx (y : ℂ) => by
    obtain ⟨v, hv⟩ := hfsub x ((mul_eq_zero.1 hx).resolve_left hu0)
      ((conj (u : ℂ))⁻¹ * y : ℂ)
    refine ⟨v, (hgd x v).trans ?_⟩
    rw [show mvfderiv (𝓡 3) f x v = (conj (u : ℂ))⁻¹ * y from hv]
    exact mul_inv_cancel_left₀ hu0 y
  have hgreg : ∀ x, g x ≠ 0 → ∃ v : TangentSpace (𝓡 3) x,
      (conj (g x) * mvfderiv (𝓡 3) g x v).im ≠ 0 := fun x hx => by
    obtain ⟨v, hv⟩ := hfreg x (right_ne_zero_of_mul hx)
    refine ⟨v, ?_⟩
    rwa [hgd, show conj (g x) * (conj (u : ℂ) * mvfderiv (𝓡 3) f x v) =
      ((u : ℂ) * conj (u : ℂ)) * (conj (f x) * mvfderiv (𝓡 3) f x v) by
        simp only [g, map_mul, Complex.conj_conj]; ring, Complex.mul_conj',
      Circle.norm_coe, Complex.ofReal_one, one_pow, one_mul]
  -- the surface
  set G : Set SphereThree := {x | (g x).im = 0 ∧ 0 ≤ (g x).re}
  have hGpole : _root_.Knot.spherePole ∉ G := hu
  have hgenus : _root_.Knot.genus k.toSphere = _root_.Knot.genus K :=
    (_root_.Knot.genus_eq_of_isotopic_sphere hk).symm
  obtain ⟨p, hp⟩ := hpage.isSeifertSurface.exists_isOfType
  obtain rfl := genus_eq_of_isFibreSurface hpage hp
  obtain ⟨S, hS, hSg⟩ := _root_.Knot.Link.exists_other_of_isSeifertSurface
    ((hpage.isSeifertSurface).of_toSphere hGpole)
    (_root_.Knot.isOfType_preimage_stereoInv hGpole hp)
  have hS' : toSphereThree '' S.carrier = G := by
    rw [hS, _root_.Knot.toSphereThree_eq_stereoInv]
    refine image_preimage_eq_of_subset fun y hy => ?_
    rw [_root_.Knot.range_stereoInv_eq_compl_pole]
    exact fun h => hGpole (h ▸ hy)
  -- the tube
  have hconn : IsConnected {x | g x = 0} := by
    rw [show {x | g x = 0} = k.toPeriodOneKnot.1.sphereImage from Set.ext hg0]
    show IsConnected (toSphereThree '' k.toPeriodOne.image)
    rw [_root_.Knot.Link.image_toPeriodOne, _root_.Knot.carrier_eq_range_of_knot]
    exact (isConnected_range (k.contMDiff 0).continuous).image _
      continuous_toSphereThree.continuousOn
  have hp₀ : g _root_.Knot.spherePole ≠ 0 := fun h => hGpole ⟨by rw [h]; simp, by rw [h]; simp⟩
  obtain ⟨σ, hσe, hσd, hcore, hσp, hσmul⟩ := exists_openTube_of_regular hg hgsub hconn hp₀
  obtain ⟨g', σ', hg', hg'0, hg'reg, hg'G, hor, hmul, hσ'p⟩ : ∃ (g' : SphereThree → ℂ)
      (σ' : Circle × ℂ → SphereThree), ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ g' ∧
      (∀ x, g' x = 0 ↔ x ∈ k.toPeriodOneKnot.1.sphereImage) ∧
      (∀ x, g' x ≠ 0 → ∃ v : TangentSpace (𝓡 3) x,
        (conj (g' x) * mvfderiv (𝓡 3) g' x v).im ≠ 0) ∧
      G = {x | (g' x).im = 0 ∧ 0 ≤ (g' x).re} ∧
      IsOrientedTube (ManifoldOrientation.sphere 3) k.toPeriodOneKnot.1.sphereImage σ' ∧
      (∀ z w, ∃ c : ℝ, 0 < c ∧ g' (σ' (z, w)) = c • w) ∧ _root_.Knot.spherePole ∉ range σ' := by
    rcases isOrientedTube_or_discConj (o := ManifoldOrientation.sphere 3) hσe hσd
      (hcore.trans (Set.ext hg0)) with h | h
    · exact ⟨g, σ, hg, hg0, hgreg, rfl, h, hσmul, hσp⟩
    refine ⟨fun x => conj (g x), σ ∘ discConj, Complex.conjCLE.contDiff.contMDiff.comp hg,
      fun x => by simp [hg0], fun x hx => ?_,
      Set.ext fun x => show _ ↔ (conj (g x)).im = 0 ∧ 0 ≤ (conj (g x)).re from by simp [G],
      h, fun z w => ?_, fun ⟨q, hq⟩ => hσp ⟨_, hq⟩⟩
    · obtain ⟨v, hv⟩ := hgreg x (by simpa using hx)
      refine ⟨v, ?_⟩
      have h := mfderiv_comp x Complex.conjCLE.toContinuousLinearMap.mdifferentiableAt
        (hg.mdifferentiableAt (by simp) (x := x))
      rw [ContinuousLinearMap.mfderiv_eq] at h
      have e : mvfderiv (𝓡 3) (fun x => conj (g x)) x v = conj (mvfderiv (𝓡 3) g x v) :=
        congrArg (fun L : TangentSpace (𝓡 3) x →L[ℝ] ℂ => L v) h
      rw [e, ← map_mul, Complex.conj_im]
      exact neg_ne_zero.2 hv
    · obtain ⟨c, hc, he⟩ := hσmul z (conj w)
      refine ⟨c, hc, ?_⟩
      show conj (g (σ (z, conj w))) = _
      rw [he, Complex.real_smul, map_mul, Complex.conj_ofReal, Complex.conj_conj,
        Complex.real_smul]
  have hrange : ∀ q, ∃ p, toSphereThree p = σ' q := fun q => by
    have h : σ' q ∈ range _root_.Knot.stereoInv := by
      rw [_root_.Knot.range_stereoInv_eq_compl_pole]
      exact fun hq => hσ'p ⟨q, hq⟩
    rwa [← _root_.Knot.toSphereThree_eq_stereoInv] at h
  choose τ hτ using hrange
  obtain ⟨hτe, hτs⟩ := isOpenEmbedding_and_contMDiff_of_toSphereThree_comp hor.isLocalDiffeomorph
    hor.isOpenEmbedding hτ
  have hor' : IsOrientedTube (ManifoldOrientation.sphere 3) k.toPeriodOneKnot.1.sphereImage
      (toSphereThree ∘ τ) := by
    rwa [show toSphereThree ∘ τ = σ' from funext hτ]
  obtain ⟨E, φ, hX, hreg⟩ := exists_surfaceExterior_of_function (K := k.toPeriodOneKnot) S hg' hg'0
    hg'reg (hS'.trans hg'G) hτe hτs hor' fun z w => by rw [hτ]; exact hmul z w
  exact ⟨k, S, τ, E, φ, hk, hgenus ▸ hSg,
    (_root_.Knot.Link.hasSeifertGenus_iff_genus_of_isotopicB hk).2 rfl, hX, hreg⟩

end FarFloer.FibredDetection
