/-
Parametrisations of nested balls adapted to a morphism of linked balls.
-/
import Canon.FoamCategories.Ball.Standard
import Canon.Lemmas.FloerLinks.BallCoordinates.AnnulusChart
import Canon.Lemmas.FloerLinks.BallCoordinates.CobordismCoordinates
import Canon.Lemmas.FloerLinks.BallCoordinates.EndCharts
import Canon.Lemmas.FloerLinks.BallCoordinates.PointOffSurface
import Canon.Lemmas.FoamCategories.Ball.LinkBall
import Canon.Lemmas.Knot.StereographicOrientation
import Canon.Lemmas.Lasagna.Pole.Rotation

/-!
# Adapted parametrisations

The two balls of a morphism of linked balls have parametrisations by the unit ball in which the
inner ball is the concentric one of half the radius, the surface is a product near both spheres in
radial coordinates and no point of it lies on the segment over the north pole.  So every morphism
is a link cobordism in standard form.

## Main results

* `FoamCat.Standard.Witnesses.exists_adapted_nested`: the nested balls, straightened.
* `FoamCat.Standard.Witnesses.exists_isStandard_form`: every morphism is in standard form for some
  parametrisations.
-/

open Set Function Metric Module Manifold FoamCat
open scoped Manifold ContDiff Topology

noncomputable section

namespace FoamCat.Standard.Witnesses

open FloerLinks.Ball

/-- Euclidean four-space. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- A map that preserves orientation carries every positive frame to a positive frame. -/
private theorem exists_basis_of_preservesAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]
    {o : Manifold.Orientation I M} {o' : Manifold.Orientation J N} {f : M → N} {x : M}
    (hf : o.PreservesAt o' f x) (h : finrank ℝ E = finrank ℝ E')
    (b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x)) (hb : b.orientation = o.toFun x) :
    ∃ c : Basis (Fin (finrank ℝ E')) ℝ (TangentSpace J (f x)), c.orientation = o'.toFun (f x) ∧
      ∀ i, mfderiv I J f x (b i) = c (Fin.cast h i) := by
  obtain ⟨A, hA, hAo⟩ := hf
  let b₀ : Basis (Fin (finrank ℝ E)) ℝ E := b
  let A₀ : E ≃ₗ[ℝ] E' := A
  have key : _root_.Orientation.reindex ℝ E' (finCongr A₀.finrank_eq)
      (_root_.Orientation.map (Fin (finrank ℝ E)) A₀ b₀.orientation) =
        ((b₀.map A₀).reindex (finCongr A₀.finrank_eq)).orientation := by
    rw [← Basis.orientation_map, ← Basis.orientation_reindex]
  refine ⟨(b₀.map A₀).reindex (finCongr A₀.finrank_eq), ?_, fun i => ?_⟩
  · refine key.symm.trans ?_
    rw [← hb] at hAo
    exact hAo
  · have h1 : ((b₀.map A₀).reindex (finCongr A₀.finrank_eq)) (Fin.cast h i) = A₀ (b₀ i) := by
      rw [Basis.reindex_apply, Basis.map_apply]
      rfl
    exact ((hA _).symm.trans rfl).trans h1.symm

/-- A diffeomorphism of the unit ball preserves its orientation if it is the restriction of a
diffeomorphism of the space that preserves the orientation of the space. -/
theorem preserves_of_euclidean {G : E4 → E4} (hG : ContDiff ℝ ∞ G)
    (g : UnitBall.Pt ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ UnitBall.Pt)
    (hg : ∀ q, UnitBall.val (g q) = G (UnitBall.val q))
    (hA : (Orientation.euclidean 4).Preserves (Orientation.euclidean 4) G) :
    UnitBall.orientation.Preserves UnitBall.orientation g := by
  have hgd : ∀ x, Bijective (mfderiv (𝓡∂ 4) (𝓡∂ 4) g x) := fun x =>
    (g.mfderivToContinuousLinearEquiv (by simp) x).bijective
  have e : UnitBall.val ∘ g = G ∘ UnitBall.val := funext hg
  have hc : ContMDiff (𝓡∂ 4) (𝓡 4) 1 (UnitBall.val ∘ g) :=
    (UnitBall.contMDiff_val.comp g.contMDiff).of_le (by simp)
  have hb : ∀ x, Bijective (mfderiv (𝓡∂ 4) (𝓡 4) (UnitBall.val ∘ g) x) := fun x => by
    rw [mfderiv_comp x ((UnitBall.contMDiff_val (g x)).mdifferentiableAt (by simp))
      ((g.contMDiff x).mdifferentiableAt (by simp))]
    exact (UnitBall.bijective_mfderiv_val (g x)).comp (hgd x)
  have hp : UnitBall.orientation.Preserves (Orientation.euclidean 4) (UnitBall.val ∘ g) := by
    intro x
    rw [e]
    exact (hA (UnitBall.val x)).comp (Orientation.preserves_comap _ _ _ _ x)
      (hG.contMDiff.mdifferentiableAt (by simp))
      ((UnitBall.contMDiff_val x).mdifferentiableAt (by simp))
  have h := (Orientation.eq_comap_of_preserves hc hb hp).trans
    (Orientation.comap_comp (Orientation.euclidean 4) UnitBall.val g
      (UnitBall.contMDiff_val.of_le (by simp)) UnitBall.bijective_mfderiv_val
      (g.contMDiff.of_le (by simp)) hgd hc hb).symm
  intro x
  have := Orientation.preserves_comap UnitBall.orientation g (g.contMDiff.of_le (by simp)) hgd x
  rwa [← show UnitBall.orientation = UnitBall.orientation.comap g (g.contMDiff.of_le (by simp))
    hgd from h] at this

/-- A diffeomorphism of the space that is the identity near the origin preserves the orientation of
the space. -/
theorem euclidean_preserves_of_eq_near_zero (G : E4 ≃ₘ⟮𝓡 4, 𝓡 4⟯ E4) {r : ℝ} (hr : 0 < r)
    (h : ∀ x, ‖x‖ < r → G x = x) :
    (Orientation.euclidean 4).Preserves (Orientation.euclidean 4) G := by
  intro x
  have h0 : (Orientation.euclidean 4).PreservesAt (Orientation.euclidean 4) G 0 := by
    refine (Orientation.Preserves.id _ (0 : E4)).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds
      (show ‖(0 : E4)‖ < r by rwa [norm_zero])] with y hy
    exact (h y hy).symm
  exact Orientation.carriesOrientation_mfderiv_of_isPreconnected isOpen_univ isPreconnected_univ
    (G.contMDiff.of_le (by simp)).contMDiffOn
    (fun y _ => (G.mfderivToContinuousLinearEquiv (by simp) y).bijective)
    (mem_univ (0 : E4)) h0 (mem_univ x)

/-- A positive diffeomorphism from the unit ball, read through the retraction, is a
parametrisation. -/
theorem isBallParametrization_comp_retract {X : BallLink}
    {P : UnitBall.Pt ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ X.space}
    (hP : UnitBall.orientation.Preserves X.orientation P) :
    IsBallParametrization X.orientation fun x => P (UnitBall.retract x) := by
  refine ⟨P.contMDiff.comp_contMDiffOn UnitBall.contMDiffOn_retract,
    P.injective.comp_injOn UnitBall.injOn_retract, ?_, fun x hx => ?_⟩
  · show (P ∘ UnitBall.retract) '' closedBall 0 1 = univ
    rw [image_comp, UnitBall.image_retract, image_univ, EquivLike.range_eq_univ]
  · obtain ⟨b, hb, hbo⟩ := UnitBall.exists_positive_basis (mem_closedBall_zero_iff.1 hx)
    obtain ⟨c, hco, hc⟩ := exists_basis_of_preservesAt (hP _) rfl b hbo
    refine ⟨c, fun i => ?_, hco⟩
    refine (hc (Fin.cast (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)).symm i)).symm.trans ?_
    rw [hb i]
    have hu : UniqueMDiffWithinAt (𝓡 4) (closedBall (0 : E4) 1) x :=
      uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_convex (convex_closedBall 0 1)
        (by simp [interior_closedBall]) x hx)
    exact (DFunLike.congr_fun (mfderiv_comp_mfderivWithin x
      ((P.contMDiff _).mdifferentiableAt (by simp))
      ((UnitBall.contMDiffOn_retract x hx).mdifferentiableWithinAt (by simp)) hu)
      (EuclideanSpace.single i (1 : ℝ))).symm

/-- Nested round balls in which the surface is a product near both spheres give product
coordinates, the radial ones. -/
theorem isAnnulusChart_nested {X Y : BallLink} (f : BallCobordism X Y)
    {P : UnitBall.Pt ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ Y.space} {Q : UnitBall.Pt ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ X.space}
    (hP : UnitBall.orientation.Preserves Y.orientation P)
    (hPQ : ∀ q, P (UnitBall.half q) = f.embedding (Q q))
    (hprod : ∃ ε > 0, ∀ p, ∀ t ∈ Icc (0 : ℝ) 1,
      (t < ε → (P (UnitBall.shell (p, t)) ∈ f.surface.carrier ↔
        P (UnitBall.shell (p, 0)) ∈ f.embedding '' X.link.carrier)) ∧
      (1 - ε < t → (P (UnitBall.shell (p, t)) ∈ f.surface.carrier ↔
        P (UnitBall.shell (p, 1)) ∈ Y.link.carrier))) :
    f.IsAnnulusChart (P ∘ UnitBall.shell) := by
  obtain ⟨hs, hsi, hsb, hsimage, -, hsbot⟩ := UnitBall.shell_props
  obtain ⟨hPi, hPb⟩ := nested_images hPQ
  refine ⟨P.contMDiff.comp_contMDiffOn hs, P.injective.comp_injOn hsi, fun q hq => ?_, ?_, ?_, ?_,
    hprod⟩
  · rw [mfderiv_comp_mfderivWithin q ((P.contMDiff _).mdifferentiableAt (by simp))
      ((hs q hq).mdifferentiableWithinAt (by simp))
      ((uniqueMDiffOn_univ.prod (uniqueDiffOn_Icc zero_lt_one).uniqueMDiffOn) q hq)]
    exact (P.mfderivToContinuousLinearEquiv (by simp) _).bijective.comp (hsb q hq)
  · rw [image_comp, hsimage, image_compl_eq (show Bijective (⇑P) from P.bijective), hPi]
  · convert isBoundary_comp_retract hP using 2 with p
    refine congrArg P (congrArg UnitBall.retract ?_)
    show ((1 / 2 + 1 / 2 * (1 : ℝ)) • (p : E4)) = _
    norm_num
  · rw [image_comp, hsbot, hPb]

/-- **Adapted nested balls.**  Some nested round balls show the surface as the product over the
link near each of the two spheres. -/
theorem exists_adapted_nested {X Y : BallLink} (f : BallCobordism X Y) :
    ∃ (P : UnitBall.Pt ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ Y.space) (Q : UnitBall.Pt ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ X.space),
      UnitBall.orientation.Preserves Y.orientation P ∧
      UnitBall.orientation.Preserves X.orientation Q ∧
      (∀ q, P (UnitBall.half q) = f.embedding (Q q)) ∧
      ∃ ε > 0, ∀ p, ∀ t ∈ Icc (0 : ℝ) 1,
        (t < ε → (P (UnitBall.shell (p, t)) ∈ f.surface.carrier ↔
          P (UnitBall.shell (p, 0)) ∈ f.embedding '' X.link.carrier)) ∧
        (1 - ε < t → (P (UnitBall.shell (p, t)) ∈ f.surface.carrier ↔
          P (UnitBall.shell (p, 1)) ∈ Y.link.carrier)) := by
  obtain ⟨P₀, Q₀, hP₀, hQ₀, h₀⟩ := exists_nested_diffeomorph f
  set R : Y.space → E4 := fun y => UnitBall.val (P₀.symm y) with hRdef
  have hR : ContMDiff (𝓡∂ 4) (𝓡 4) ∞ R := UnitBall.contMDiff_val.comp P₀.symm.contMDiff
  have hRi : Injective R := UnitBall.val_injective.comp P₀.symm.injective
  have hRP : ∀ q, R (P₀ q) = UnitBall.val q := fun q =>
    congrArg UnitBall.val (P₀.symm_apply_apply q)
  have hRd : ∀ y, Surjective (mfderiv (𝓡∂ 4) (𝓡 4) R y) := fun y => by
    rw [hRdef, show (fun y => UnitBall.val (P₀.symm y)) = UnitBall.val ∘ P₀.symm from rfl,
      mfderiv_comp y ((UnitBall.contMDiff_val _).mdifferentiableAt (by simp))
        ((P₀.symm.contMDiff y).mdifferentiableAt (by simp))]
    exact ((UnitBall.bijective_mfderiv_val _).comp
      (P₀.symm.mfderivToContinuousLinearEquiv (by simp) y).bijective).2
  -- the outer sphere
  obtain ⟨L₁, η₁, hη₁, hn₁, hfar₁, hid₁, hL₁⟩ := exists_straightening_of_isCollaredAlong
    f.collar_outer' (Or.inr rfl) hR hRi hRd (fun y => (nested_norms h₀ y).2.2.1)
    (fun y _ => by linarith [UnitBall.norm_val_le (P₀.symm y)]) (δ := 1 / 4) (by norm_num)
  -- the inner sphere, seen at twice the size
  let two : E4 ≃L[ℝ] E4 := ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (Units.mk0 (2 : ℝ) two_ne_zero)
  have htwo : ∀ x : E4, two x = (2 : ℝ) • x := fun x => rfl
  have htwo' : ∀ x : E4, two.symm x = (1 / 2 : ℝ) • x := fun x => by
    rw [two.symm_apply_eq, htwo, smul_smul]
    norm_num
  have hn2 : ∀ x : E4, ‖two x‖ = 2 * ‖x‖ := fun x => by rw [htwo, norm_smul, Real.norm_two]
  obtain ⟨L₂, η₂, hη₂, hn₂, hfar₂, hid₂, hL₂⟩ := exists_straightening_of_isCollaredAlong
    f.collar_inner' (Or.inl rfl) (R := two ∘ R) (two.contDiff.contMDiff.comp hR)
    (two.injective.comp hRi) (fun y => by
      rw [mfderiv_comp y two.differentiableAt.mdifferentiableAt
        ((hR y).mdifferentiableAt (by simp)), mfderiv_eq_fderiv, ContinuousLinearEquiv.fderiv]
      exact two.surjective.comp (hRd y))
    (fun z hz => by rw [comp_apply, hn2, (nested_norms h₀ z).2.1.1 hz]; norm_num)
    (fun y hy => by rw [comp_apply, hn2]; linarith [(nested_norms h₀ y).1.1 hy]) (δ := 1 / 4)
    (by norm_num)
  let G : E4 ≃ₘ⟮𝓡 4, 𝓡 4⟯ E4 :=
    L₁.symm.trans (two.toDiffeomorph.trans (L₂.symm.trans two.toDiffeomorph.symm))
  have hns : ∀ (L : E4 ≃ₘ⟮𝓡 4, 𝓡 4⟯ E4), (∀ x, ‖L x‖ = ‖x‖) → ∀ x, ‖L.symm x‖ = ‖x‖ :=
    fun L h x => by rw [← h (L.symm x), L.apply_symm_apply]
  have hfix : ∀ (L : E4 ≃ₘ⟮𝓡 4, 𝓡 4⟯ E4) (x : E4), L x = x → L.symm x = x := fun L x h => by
    conv_lhs => rw [← h]
    exact L.symm_apply_apply x
  have hGval : ∀ x, G x = (1 / 2 : ℝ) • L₂.symm (two (L₁.symm x)) := fun x => htwo' _
  have hGn : ∀ x, ‖G x‖ = ‖x‖ := fun x => by
    rw [hGval, norm_smul, hns L₂ hn₂, hn2, hns L₁ hn₁, Real.norm_of_nonneg (by norm_num)]
    ring
  have hGout : ∀ x, 3 / 4 ≤ ‖x‖ → G x = L₁.symm x := fun x hx => by
    rw [hGval, hfix L₂ _ (hfar₂ _ (by rw [hn2, hns L₁ hn₁, le_abs]; left; linarith)), htwo,
      smul_smul]
    norm_num
  have hGin : ∀ x, ‖x‖ ≤ 3 / 4 → G x = (1 / 2 : ℝ) • L₂.symm (two x) := fun x hx => by
    rw [hGval, hfix L₁ x (hfar₁ x (by rw [le_abs]; right; linarith))]
  obtain ⟨g, hg⟩ := exists_diffeomorph_pt G fun x => by rw [hGn]
  obtain ⟨g', hg'⟩ := exists_diffeomorph_pt L₂.symm fun x => by rw [hns L₂ hn₂]
  have hgg : ∀ q, g (UnitBall.half q) = UnitBall.half (g' q) := fun q => by
    refine UnitBall.val_injective ?_
    rw [hg]
    show G (UnitBall.half q : E4) = (UnitBall.half (g' q) : E4)
    rw [UnitBall.coe_half, UnitBall.coe_half, hGin _ (by
      rw [UnitBall.norm_half_smul]; linarith [UnitBall.norm_val_le q]),
      show UnitBall.val (g' q) = L₂.symm (UnitBall.val q) from hg' q]
    refine congrArg (fun z => (1 / 2 : ℝ) • L₂.symm z) ?_
    rw [htwo, smul_smul]
    norm_num
  have hgo : UnitBall.orientation.Preserves UnitBall.orientation g :=
    preserves_of_euclidean G.contMDiff.contDiff g hg <|
      euclidean_preserves_of_eq_near_zero G (show (0 : ℝ) < 1 / 4 by norm_num) fun x hx => by
        rw [hGin x (by linarith), hfix L₂ _ (hfar₂ _ (by rw [hn2, le_abs]; right; linarith)),
          htwo, smul_smul]
        norm_num
  have hgo' : UnitBall.orientation.Preserves UnitBall.orientation g' :=
    preserves_of_euclidean L₂.symm.contMDiff.contDiff g' hg' <|
      euclidean_preserves_of_eq_near_zero L₂.symm (show (0 : ℝ) < 1 / 2 by norm_num) fun x hx =>
        hfix L₂ x (hfar₂ x (by rw [le_abs]; right; linarith))
  refine ⟨g.trans P₀, g'.trans Q₀,
    hP₀.comp hgo (P₀.contMDiff.mdifferentiable (by simp)) (g.contMDiff.mdifferentiable (by simp)),
    hQ₀.comp hgo' (Q₀.contMDiff.mdifferentiable (by simp)) (g'.contMDiff.mdifferentiable (by simp)),
    fun q => (congrArg P₀ (hgg q)).trans (h₀ (g' q)), min (min η₁ η₂) (1 / 4),
    lt_min (lt_min hη₁ hη₂) (by norm_num), ?_⟩
  -- a point of the shell and its end, in the straightened coordinates
  have hr : ∀ (p : sphere (0 : E4) 1) {t : ℝ}, t ∈ Icc (0 : ℝ) 1 →
      R ((g.trans P₀) (UnitBall.shell (p, t))) = G ((1 / 2 + 1 / 2 * t) • (p : E4)) ∧
        ‖R ((g.trans P₀) (UnitBall.shell (p, t)))‖ = 1 / 2 + 1 / 2 * t := fun p t ht => by
    have e : R ((g.trans P₀) (UnitBall.shell (p, t))) = G ((1 / 2 + 1 / 2 * t) • (p : E4)) :=
      (hRP _).trans <| (hg _).trans <| congrArg G
        (UnitBall.coe_radialCollar (UnitBall.shell_radius ht).1.le (UnitBall.shell_radius ht).2)
    exact ⟨e, by rw [e, hGn, UnitBall.norm_radial p (UnitBall.shell_radius ht).1.le]⟩
  intro p t ht
  set y := (g.trans P₀) (UnitBall.shell (p, t))
  have hyA : y ∈ (f.embedding '' (𝓡∂ 4).interior X.space)ᶜ :=
    (nested_norms h₀ y).1.2 (by show _ ≤ ‖R y‖; rw [(hr p ht).2]; linarith [ht.1])
  constructor <;> intro htε
  · obtain ⟨z, hz, hLz, hiff⟩ := hL₂ y hyA (by
      rw [comp_apply, hn2, (hr p ht).2, abs_lt]
      constructor <;> linarith [ht.1, min_le_left (min η₁ η₂) (1 / 4), min_le_right η₁ η₂])
    have hy : two (R y) = L₂.symm (two ((1 / 2 + 1 / 2 * t) • (p : E4))) := by
      rw [(hr p ht).1, hGin _ (by
        rw [UnitBall.norm_radial p (UnitBall.shell_radius ht).1.le]
        linarith [min_le_right (min η₁ η₂) (1 / 4)])]
      exact (htwo _).trans (by rw [smul_smul]; norm_num)
    simp only [comp_apply] at hLz
    rw [hy, L₂.apply_symm_apply, hns L₂ hn₂, hn2,
      UnitBall.norm_radial p (UnitBall.shell_radius ht).1.le, htwo, htwo, smul_smul, smul_smul]
      at hLz
    have hz' : z = (g.trans P₀) (UnitBall.shell (p, 0)) := by
      refine hRi ?_
      rw [(hr p (left_mem_Icc.2 zero_le_one)).1, hGin _ (by
        rw [UnitBall.norm_radial p (by norm_num)]; norm_num),
        hfix L₂ _ (hid₂ _ (by
          rw [hn2, UnitBall.norm_radial p (by norm_num)]; norm_num)), htwo, smul_smul, smul_smul]
      refine smul_right_injective E4 (show (2 * (1 + t) : ℝ) ≠ 0 by linarith [ht.1]) ?_
      dsimp only
      rw [smul_smul]
      convert hLz.symm using 2 <;> ring
    rw [hiff, ← hz']
    simp only [Knot.Link.carrier, mem_image, mem_iUnion, mem_range]
    exact ⟨fun ⟨i, s, e⟩ => ⟨_, ⟨i, s, rfl⟩, e.symm⟩,
      fun ⟨_, ⟨i, s, rfl⟩, e⟩ => ⟨i, s, e.symm⟩⟩
  · obtain ⟨z, hz, hLz, hiff⟩ := hL₁ y hyA (by
      rw [(hr p ht).2, abs_lt]
      constructor <;> linarith [ht.2, min_le_left (min η₁ η₂) (1 / 4), min_le_left η₁ η₂])
    have hy : R y = L₁.symm ((1 / 2 + 1 / 2 * t) • (p : E4)) := by
      rw [(hr p ht).1, hGout _ (by
        rw [UnitBall.norm_radial p (UnitBall.shell_radius ht).1.le]
        linarith [min_le_right (min η₁ η₂) (1 / 4)])]
    rw [(hr p ht).2, hy, L₁.apply_symm_apply] at hLz
    have hz' : z = (g.trans P₀) (UnitBall.shell (p, 1)) := by
      refine hRi ?_
      rw [(hr p (right_mem_Icc.2 zero_le_one)).1, show (1 / 2 + 1 / 2 * (1 : ℝ)) = 1 by norm_num,
        one_smul, hGout _ (by rw [norm_eq_of_mem_sphere p]; norm_num),
        hfix L₁ _ (hid₁ _ (norm_eq_of_mem_sphere p))]
      exact (smul_right_injective E4 (show (1 / 2 + 1 / 2 * t : ℝ) ≠ 0 by linarith [ht.1]) hLz).symm
    rw [hiff, ← hz']
    simp only [Knot.Link.carrier, mem_iUnion, mem_range, eq_comm]

/-- **Every morphism is in standard form.**  For some parametrisations of its two balls it is a
link cobordism between the links seen in the standard charts, placed in the shell. -/
theorem exists_isStandard_form {X Y : BallLink} (f : BallCobordism X Y) :
    ∃ (φ : E4 → X.space) (φ' : E4 → Y.space) (c : LinkChart X) (c' : LinkChart Y)
      (S : Knot.LinkCobordism c.link c'.link),
      c.IsStandard φ ∧ c'.IsStandard φ' ∧ f.IsStandard φ φ' S := by
  obtain ⟨P, Q, hP, hQ, hPQ, hprod⟩ := exists_adapted_nested f
  obtain ⟨q, hq⟩ := exists_point_off_surface (isAnnulusChart_nested f hP hPQ hprod)
  let T : E4 ≃ₗᵢ[ℝ] E4 := (Lasagna.Pole.turn q).symm
  let T' : E4 ≃ₘ⟮𝓡 4, 𝓡 4⟯ E4 := T.toContinuousLinearEquiv.toDiffeomorph
  obtain ⟨r, hr⟩ := exists_diffeomorph_pt T' fun x => by
    show ‖T x‖ ≤ 1 ↔ _
    rw [T.norm_map]
  have hro : UnitBall.orientation.Preserves UnitBall.orientation r := by
    refine preserves_of_euclidean T'.contMDiff.contDiff r hr
      (Orientation.euclidean_preserves_of_det_pos T.toContinuousLinearEquiv ?_)
    show 0 < LinearMap.det (T.toLinearEquiv : E4 →ₗ[ℝ] E4)
    have h : LinearMap.det ((Lasagna.Pole.turn q).toLinearEquiv : E4 →ₗ[ℝ] E4) *
        LinearMap.det (T.toLinearEquiv : E4 →ₗ[ℝ] E4) = 1 := by
      rw [← LinearMap.det_comp]
      exact (congrArg _ (LinearMap.ext fun x =>
        (Lasagna.Pole.turn q).apply_symm_apply x)).trans LinearMap.det_id
    rw [Lasagna.Pole.det_turn, one_mul] at h
    rw [h]
    exact one_pos
  have hhalf : ∀ x, r (UnitBall.half x) = UnitBall.half (r x) := fun x => UnitBall.val_injective <| by
    refine ((hr _).trans ?_).trans (UnitBall.coe_half (r x)).symm
    rw [show UnitBall.val (UnitBall.half x) = _ from UnitBall.coe_half x,
      show UnitBall.val (r x) = _ from hr x]
    exact T.map_smul _ _
  have hshell : ∀ (p : sphere (0 : E4) 1) {t : ℝ}, t ∈ Icc (0 : ℝ) 1 →
      r (UnitBall.shell (p, t)) =
        UnitBall.shell ((⟨T p, by simp [T.norm_map]⟩ : sphere (0 : E4) 1), t) := fun p t ht => by
    refine UnitBall.val_injective ?_
    rw [hr, UnitBall.shell,
      UnitBall.coe_radialCollar (UnitBall.shell_radius ht).1.le (UnitBall.shell_radius ht).2,
      UnitBall.coe_radialCollar (UnitBall.shell_radius ht).1.le (UnitBall.shell_radius ht).2]
    exact T.map_smul _ _
  set P' := r.trans P
  set Q' := r.trans Q
  have hP' : UnitBall.orientation.Preserves Y.orientation P' :=
    hP.comp hro (P.contMDiff.mdifferentiable (by simp)) (r.contMDiff.mdifferentiable (by simp))
  have hQ' : UnitBall.orientation.Preserves X.orientation Q' :=
    hQ.comp hro (Q.contMDiff.mdifferentiable (by simp)) (r.contMDiff.mdifferentiable (by simp))
  have hPQ' : ∀ x, P' (UnitBall.half x) = f.embedding (Q' x) := fun x =>
    (congrArg P (hhalf x)).trans (hPQ (r x))
  obtain ⟨ε, hε, hprod⟩ := hprod
  have hΘ : f.IsAnnulusChart (P' ∘ UnitBall.shell) :=
    isAnnulusChart_nested f hP' hPQ' ⟨ε, hε, fun p t ht => by
      show (_ → (P (r _) ∈ _ ↔ P (r _) ∈ _)) ∧ (_ → (P (r _) ∈ _ ↔ P (r _) ∈ _))
      rw [hshell p ht, hshell p (left_mem_Icc.2 zero_le_one),
        hshell p (right_mem_Icc.2 zero_le_one)]
      exact hprod _ t ht⟩
  have hτ : IsSphereChart Knot.spherePole Knot.stereoInv :=
    ⟨Knot.contMDiff_stereoInv, Knot.stereoInv_injective, Knot.range_stereoInv_eq_compl_pole,
      Knot.preserves_stereoInv⟩
  have hoff : ∀ t ∈ Icc (0 : ℝ) 1,
      (P' ∘ UnitBall.shell) (Knot.spherePole, t) ∉ f.surface.carrier := fun t ht => by
    show P (r _) ∉ _
    rw [hshell _ ht]
    have hTq : T (Knot.spherePole : E4) = q := by
      show (Lasagna.Pole.turn q).symm _ = _
      rw [show (Knot.spherePole : E4) = Lasagna.Pole.turn q q from
        ((Lasagna.Pole.turn_self q).trans rfl).symm]
      exact (Lasagna.Pole.turn q).symm_apply_apply _
    simp only [hTq]
    exact hq t ht
  obtain ⟨c, c', h1, h2, h3, h4⟩ := exists_endCharts hΘ hτ hoff
  obtain ⟨S, hS⟩ := exists_isCobordismInCoordinates hΘ hτ hoff h2 h4
  have hφ := isBallParametrization_comp_retract hQ'
  have hφ' := isBallParametrization_comp_retract hP'
  have htop : ∀ p : sphere (0 : E4) 1,
      P' (UnitBall.shell (p, 1)) = P' (UnitBall.retract p) := fun p => by
    refine congrArg P' (congrArg UnitBall.retract ?_)
    show ((1 / 2 + 1 / 2 * (1 : ℝ)) • (p : E4)) = _
    norm_num
  have hbot : ∀ p : sphere (0 : E4) 1,
      P' (UnitBall.shell (p, 0)) = f.embedding (Q' (UnitBall.retract p)) := fun p => by
    refine Eq.trans (congrArg P' ?_) (hPQ' _)
    refine congrArg UnitBall.retract ?_
    show ((1 / 2 + 1 / 2 * (0 : ℝ)) • (p : E4)) = _
    rw [UnitBall.coe_retract (norm_eq_of_mem_sphere p).le]
    norm_num
  refine ⟨fun x => Q' (UnitBall.retract x), fun x => P' (UnitBall.retract x), c, c', S,
    ⟨hφ, f.injective_embedding' (h1.trans (hbot _)),
      fun x => f.injective_embedding' ((h2 x).trans (hbot _))⟩,
    ⟨hφ', h3.trans (htop _), fun x => (h4 x).trans (htop _)⟩, hφ, hφ', fun x hx => ?_, ?_⟩
  · refine (hPQ' _).symm.trans (congrArg P' (congrArg UnitBall.retract ?_))
    rw [UnitBall.coe_retract (mem_closedBall_zero_iff.1 hx)]
  · rw [show (fun q : sphere (0 : E4) 1 × ℝ =>
        P' (UnitBall.retract (((1 + q.2) / 2) • (q.1 : E4)))) = P' ∘ UnitBall.shell from
      funext fun q => congrArg P' (congrArg UnitBall.retract (by congr 1; ring))]
    exact hS

end FoamCat.Standard.Witnesses

end
