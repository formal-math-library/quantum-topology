/-
The Dehn twist about a curve of an oriented surface depends on the curve only.
-/
import Canon.Bridge.Proofs.CGP.State.Johnson.PairBand
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Faithful.BandTwistUnique
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.CollaredDomain

/-!
# The Dehn twist is determined by its curve

On an oriented surface, possibly with boundary and with marked points, two right-handed Dehn
twists about the same curve are one mapping class: the annular neighbourhood does not matter.

Both twists are twists along positive bands, the second inside the first.  Read in the cylinder
over the first band, the two bands have the same core, so an isotopy with compact support carries
one onto the other near the core, up to the signs of the two parameters.  The signs agree because
both bands are positive.  Narrowing a band changes its twist by an isotopy, and isotopies with
compact support of the cylinder extend to the surface by the identity.

## Main results

* `Checks.eq_of_isDehnTwist`: the class of the twist is determined by the curve.
-/

open Set Function Filter Topology Module
open scoped Manifold ContDiff
open Canon

noncomputable section

namespace Checks

namespace DehnTwistUnique

/-! ### The cylinder under the strip -/

/-- The strip as a covering of the cylinder. -/
def cover : ℝ × ℝ → Circle × ℝ :=
  Prod.map (fun t : ℝ => Circle.exp (2 * Real.pi * t)) id

/-- The covering of the cylinder is a local diffeomorphism. -/
theorem isLocalDiffeomorph_cover :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞ cover := by
  have h : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞ cover :=
    (Manifold.isLocalDiffeomorph_circleExp_mul Real.two_pi_pos.ne').prodMap
      (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph
  rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h

/-- The covering of the cylinder is surjective. -/
theorem surjective_cover : Surjective cover := fun z => by
  obtain ⟨a, ha⟩ := Circle.exp_surjective z.1
  exact ⟨(a / (2 * Real.pi), z.2), Prod.ext
    (by simp [cover, mul_div_cancel₀ _ Real.two_pi_pos.ne', ha]) rfl⟩

/-- The covering of the cylinder is a band. -/
theorem isAnnularBand_cover : IsAnnularBand ((𝓡 1).prod 𝓘(ℝ, ℝ)) cover where
  contMDiff := isLocalDiffeomorph_cover.contMDiff
  periodic x s := Prod.ext (by
    change Circle.exp (2 * Real.pi * (x + 1)) = Circle.exp (2 * Real.pi * x)
    rw [mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi, mul_one]) rfl
  injective_mod p q h := by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h1
    refine ⟨h2, -m, mul_left_cancel₀ Real.two_pi_pos.ne' ?_⟩
    push_cast
    linear_combination -hm
  bijective_mfderiv q :=
    ((isLocalDiffeomorph_cover q).mfderivToContinuousLinearEquiv (by simp)).bijective

/-! ### A band read in the cylinder -/

section Annulus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {e e' : ℝ × ℝ → S}

/-- A band is a local diffeomorphism, also into a surface with boundary. -/
theorem isLocalDiffeomorph_band (he : IsAnnularBand I e) :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) I ∞ e := fun q =>
  Surface.AnnulusExtension.isLocalDiffeomorphAt_of_isInteriorPoint he.contMDiff
    BoundarylessManifold.isInteriorPoint (he.bijective_mfderiv q)

/-- A band is an injective local diffeomorphism of the cylinder, read on the strip. -/
theorem exists_annulus (he : IsAnnularBand I e) : ∃ a : Circle × ℝ → S, Injective a ∧
    IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℝ)) I ∞ a ∧ ∀ q, a (cover q) = e q := by
  let a : Circle × ℝ → S := extend cover e fun _ => e 0
  have ha : ∀ q, a (cover q) = e q := fun q =>
    (isAnnularBand_cover.factorsThrough (g := e) fun x s m => he.apply_add_int x s m).extend_apply
      _ q
  refine ⟨a, fun z z' h => ?_, fun z => ?_, ha⟩
  · obtain ⟨p, rfl⟩ := surjective_cover z
    obtain ⟨q, rfl⟩ := surjective_cover z'
    rw [ha, ha] at h
    obtain ⟨h2, m, hm⟩ := he.injective_mod p q h
    rw [show q = (p.1 + m, p.2) from Prod.ext hm h2.symm]
    exact (isAnnularBand_cover.apply_add_int p.1 p.2 m).symm
  · obtain ⟨q, rfl⟩ := surjective_cover z
    exact (isLocalDiffeomorph_cover q).of_comp_right
      ((isLocalDiffeomorph_band he q).congr_of_eventuallyEq (.of_forall ha))

/-- A band inside the image of the cylinder is a band of the cylinder. -/
theorem exists_band_cylinder {a : Circle × ℝ → S} (ha : Injective a)
    (had : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℝ)) I ∞ a) (he' : IsAnnularBand I e')
    (hr : range e' ⊆ range a) :
    ∃ b : ℝ × ℝ → Circle × ℝ, IsAnnularBand ((𝓡 1).prod 𝓘(ℝ, ℝ)) b ∧ ∀ q, a (b q) = e' q := by
  choose b hb using fun q => hr (mem_range_self q)
  have hopen : IsOpenEmbedding a := .of_continuous_injective_isOpenMap had.contMDiff.continuous ha
    had.isOpenMap
  have hbc : Continuous b := hopen.continuous_iff.2 (by
    rw [show a ∘ b = e' from funext hb]
    exact he'.contMDiff.continuous)
  have hbd : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞ b := fun q =>
    (had (b q)).of_comp hbc.continuousAt
      ((isLocalDiffeomorph_band he' q).congr_of_eventuallyEq (.of_forall hb))
  refine ⟨b, ⟨hbd.contMDiff, fun x s => ha ?_, fun p q h => he'.injective_mod p q ?_, fun q =>
    ((hbd q).mfderivToContinuousLinearEquiv (by simp)).bijective⟩, hb⟩
  · rw [hb, hb, he'.periodic]
  · rw [← hb, ← hb, h]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- The twist along a band of the cylinder, read in the surface. -/
theorem twist_annulus {a : Circle × ℝ → S} (ha : Injective a) {b : ℝ × ℝ → Circle × ℝ}
    (hb : IsAnnularBand ((𝓡 1).prod 𝓘(ℝ, ℝ)) b) (he : IsAnnularBand I e)
    (hab : ∀ q, a (b q) = e q) (n : ℤ) (z : Circle × ℝ) :
    Band.twist e n (a z) = a (Band.twist b n z) := by
  by_cases hz : z ∈ range b
  · obtain ⟨q, rfl⟩ := hz
    rw [hab, Band.twist_apply he, Band.twist_apply hb, hab]
  · rw [Band.twist_of_notMem hz, Band.twist_of_notMem]
    rintro ⟨q, hq⟩
    exact hz ⟨q, ha ((hab q).trans hq)⟩

end Annulus

/-! ### Twists along bands which agree near the core -/

section Linear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M] in
/-- A band turned by half a turn or not at all is a band with the same twist. -/
theorem exists_band_sign {b : ℝ × ℝ → M} (hb : IsAnnularBand I b) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    IsAnnularBand I (fun q : ℝ × ℝ => b (σ * q.1, σ * q.2)) ∧
      ∀ n, Band.twist (fun q : ℝ × ℝ => b (σ * q.1, σ * q.2)) n = Band.twist b n := by
  rcases hσ with rfl | rfl
  · exact ⟨by simpa using hb, by simp⟩
  · have hneg : (fun q : ℝ × ℝ => b (-1 * q.1, -1 * q.2)) = fun q => b (-q) :=
      funext fun q => congrArg b (by ext <;> simp)
    have hb' : IsAnnularBand I fun q => b (-q) := by
      refine ⟨hb.contMDiff.comp contDiff_neg.contMDiff, fun x s => ?_, fun p q h => ?_,
        fun q => ?_⟩
      · change b (-(x + 1), -s) = b (-x, -s)
        rw [← hb.periodic (-(x + 1)) (-s), show -(x + 1) + 1 = -x by ring]
      · obtain ⟨h2, m, hm⟩ := hb.injective_mod _ _ h
        exact ⟨by simpa using h2, -m, by simp at hm; push_cast; linarith⟩
      · have hd : HasFDerivAt (fun x : ℝ × ℝ => -x) (-ContinuousLinearMap.id ℝ (ℝ × ℝ)) q :=
          (hasFDerivAt_id q).fun_neg
        rw [show (fun q : ℝ × ℝ => b (-q)) = b ∘ fun q => -q from rfl,
          mfderiv_comp q ((hb.contMDiff.mdifferentiable (by simp)) _)
            hd.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, hd.fderiv]
        exact (hb.bijective_mfderiv (-q)).comp ⟨fun a b h => neg_injective h, fun w =>
          ⟨-w, neg_neg w⟩⟩
    rw [hneg]
    exact ⟨hb', fun n => Band.twist_comp_neg hb hb' n⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- If an isotopy carries a band near its core to another band, perhaps turned by half a turn,
then isotopies carry the twist along the first band to that along the second. -/
theorem exists_twist_eq {b b' : ℝ × ℝ → M} (hb : IsAnnularBand I b) (hb' : IsAnnularBand I b')
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {g : M → M} (hg : IsIsotopicToIdIn I univ g) {ε : ℝ}
    (hε : 0 < ε) (hgb : ∀ q : ℝ × ℝ, |q.2| < ε → g (b q) = b' (σ * q.1, σ * q.2)) (n : ℤ) :
    ∃ k k', IsIsotopicToIdIn I univ k ∧ IsIsotopicToIdIn I univ k' ∧
      Band.twist b' n = k ∘ Band.twist b n ∘ k' := by
  obtain ⟨hc, hct⟩ := exists_band_sign hb' hσ
  obtain ⟨g', hg', hg'g, hgg'⟩ := hg.exists_inverse
  have hw := CobordismLow.isAnnularBand_squeeze hb hε
  have hw' := CobordismLow.isAnnularBand_squeeze hc hε
  have heq : g ∘ (fun q : ℝ × ℝ => b (q.1, squeezeLine ε q.2)) =
      fun q : ℝ × ℝ => b' (σ * q.1, σ * squeezeLine ε q.2) :=
    funext fun q => hgb _ (abs_squeezeLine_lt hε q.2)
  obtain ⟨k₁, hk₁, h₁⟩ := CobordismLow.exists_twist_squeeze_eq_comp hb (subset_univ _) hε n
  obtain ⟨k₂, hk₂, h₂⟩ := CobordismLow.exists_twist_squeeze_eq_comp hc (subset_univ _) hε n
  obtain ⟨l₂, hl₂, hlk₂, -⟩ := hk₂.exists_inverse
  refine ⟨l₂ ∘ g ∘ k₁, g', hl₂.comp (hg.comp hk₁), hg', funext fun x => ?_⟩
  have hconj := Band.comp_twist hg.bijective hw (heq ▸ hw') n (g' x)
  rw [heq, hgg' x, h₁, h₂, hct] at hconj
  simp only [comp_apply] at hconj ⊢
  rw [hconj, hlk₂]

end Linear

/-! ### Isotopies of the cylinder extend to the surface -/

section Extension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]

/-- A map of the cylinder isotopic to the identity with compact support extends by the identity to
a diffeomorphism of the surface with trivial mapping class. -/
theorem exists_extension (o : Manifold.Orientation I S) {P : Set S} {a : Circle × ℝ → S}
    (ha : Injective a) (had : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℝ)) I ∞ a)
    (hP : Disjoint (range a) P) {g : Circle × ℝ → Circle × ℝ}
    (hg : IsIsotopicToIdIn ((𝓡 1).prod 𝓘(ℝ, ℝ)) univ g) :
    ∃ G : Surface.diffeoGroup o P, (∀ z, (G : S ≃ₜ S) (a z) = a (g z)) ∧
      (∀ x, x ∉ range a → (G : S ≃ₜ S) x = x) ∧ (QuotientGroup.mk G : Surface.Mod o P) = 1 := by
  obtain ⟨Φ, hΦ, -, h0, h1, K, hK, -, hid⟩ := hg
  have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  obtain ⟨F, hF, hFs, hFa, hFo⟩ := Surface.AnnulusExtension.exists_extend_family
    (J := (𝓡 1).prod 𝓘(ℝ, ℝ)) (N := Circle × ℝ) o ha had.contMDiff hK hK.ne_univ
    (fun p _ => BoundarylessManifold.isInteriorPoint)
    (fun p _ => ((had p).mfderivToContinuousLinearEquiv (by simp)).bijective) hP
    (Φ := fun τ => (Φ τ).toHomeomorph) hΦ (fun τ => (Φ τ).symm.contMDiff) hid
  have hF0 : F 0 = 1 := Homeomorph.ext fun x => by
    by_cases hx : x ∈ range a
    · obtain ⟨z, rfl⟩ := hx
      exact (hFa 0 z).trans (congrArg a (h0 z))
    · exact hFo 0 x hx
  refine ⟨⟨F 1, hF 1⟩, fun z => (hFa 1 z).trans (congrArg a (congrFun h1 z)), hFo 1, ?_⟩
  exact Surface.Mod.mk_eq_mk_iff.2 (Surface.SmoothIsotopicThrough.symm ⟨F, hF, hFs, hF0, rfl⟩)

omit [T2Space S] in
/-- If a diffeomorphism that preserves orientation carries one positive band near its core to
another, up to the signs of the parameters, then the signs agree. -/
theorem sign_eq {o : Manifold.Orientation I S} {P : Set S} {e e' : ℝ × ℝ → S}
    (he : IsAnnularBand I e) (he' : IsAnnularBand I e')
    (hp : IsOrientationPreserving Skein.Torus.planeManifoldOrientation o.toOther e)
    (hp' : IsOrientationPreserving Skein.Torus.planeManifoldOrientation o.toOther e')
    (G : Surface.diffeoGroup o P) {σ τ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1) {ε : ℝ}
    (hε : 0 < ε)
    (hG : ∀ q : ℝ × ℝ, |q.2| < ε → (G : S ≃ₜ S) (e q) = e' (σ * q.1, τ * q.2)) : σ = τ := by
  have hGs := Surface.contMDiff_of_mem_diffeoGroup G.2
  let D : ℝ × ℝ → ℝ × ℝ := fun q => (σ * q.1, τ * q.2)
  have hD : HasFDerivAt D ((σ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (τ • ContinuousLinearMap.snd ℝ ℝ ℝ)) (0, 0) :=
    (hasFDerivAt_fst.const_mul σ).prodMk (hasFDerivAt_snd.const_mul τ)
  have h1 : PreservesOrientationAt Skein.Torus.planeManifoldOrientation o.toOther
      ((G : S ≃ₜ S) ∘ e) (0, 0) :=
    PreservesOrientationAt.comp ((o.preserves_toOther_iff o _).2 G.2.1.1.2.2 (e (0, 0))) (hp (0, 0))
      (hGs.mdifferentiableAt (by simp)) (he.contMDiff.mdifferentiableAt (by simp))
  have hev : (e' ∘ D) =ᶠ[𝓝 (0, 0)] ((G : S ≃ₜ S) ∘ e) := by
    filter_upwards [(continuous_snd.abs.tendsto ((0 : ℝ), (0 : ℝ))).eventually_lt_const
      (show |((0 : ℝ), (0 : ℝ)).2| < ε by simpa using hε)] with q hq
    exact (hG q hq).symm
  have h2 := PreservesOrientationAt.of_comp_left (o' := Skein.Torus.planeManifoldOrientation)
    (hp' (D (0, 0))) (h1.congr hev)
    (he'.contMDiff.mdifferentiableAt (by simp)) hD.differentiableAt.mdifferentiableAt
  have h3 : PreservesOrientation (differential 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) D (0, 0)).toLinearMap
    Skein.Torus.planeOrientation Skein.Torus.planeOrientation := h2
  rw [preservesOrientation_self_iff_det_pos] at h3
  unfold differential at h3
  rw [mfderiv_eq_fderiv, hD.fderiv, det_of_apply_fst (a := σ) (by simp)] at h3
  rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl <;> first | rfl | norm_num at h3

end Extension

end DehnTwistUnique

open DehnTwistUnique in
/-- **The Dehn twist is determined by its curve**: on an oriented surface with marked points two
right-handed Dehn twists about the same curve are the same mapping class. -/
theorem eq_of_isDehnTwist {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
    {o : Manifold.Orientation I S} {P c : Set S} {φ ψ : Surface.Mod o P}
    (h : Surface.IsDehnTwist o P c φ) (h' : Surface.IsDehnTwist o P c ψ) : φ = ψ := by
  have hfin : FiniteDimensional ℝ E := by
    obtain ⟨e, -, -, -, hor, -⟩ := h
    let p₀ : Circle × Icc (0 : ℝ) 1 := (1, ⊥)
    have hA : FiniteDimensional ℝ (TangentSpace ((𝓡 1).prod (𝓡∂ 1)) p₀) :=
      inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)))
    exact (LinearEquiv.ofBijective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) I e p₀).toLinearMap
      (Surface.AnnulusExtension.bijective_mfderiv_of_preserves hor p₀)).finiteDimensional
  obtain ⟨e, he, hp, -, hP, hc, f, hf, rfl⟩ :=
    Surface.exists_band_of_isDehnTwist h isOpen_univ (subset_univ _)
  obtain ⟨a, ha, had, hae⟩ := exists_annulus he
  have hra : range a = range e := by
    rw [show e = a ∘ cover from funext fun q => (hae q).symm, surjective_cover.range_comp]
  obtain ⟨e', he', hp', hr, -, hc', f', hf', rfl⟩ :=
    Surface.exists_band_of_isDehnTwist h' had.isOpenMap.isOpen_range
      (hc ▸ hra ▸ range_subset_iff.2 fun x => mem_range_self _)
  obtain ⟨b, hb, hab⟩ := exists_band_cylinder ha had he' hr
  have hcore : range (fun x : ℝ => cover (x, 0)) = range fun x : ℝ => b (x, 0) := by
    refine ha.image_injective ?_
    rw [← range_comp, ← range_comp]
    simp only [comp_def, hae, hab, hc, hc']
  obtain ⟨σ, τ, hσ, hτ, g, hg, ε, hε, hgb⟩ := isAnnularBand_cover.exists_isIsotopicToIdIn_linear hb
    hcore isOpen_univ fun x => mem_univ _
  have hP' : Disjoint (range a) P := hra ▸ hP
  obtain ⟨G, hG, -, -⟩ := exists_extension o ha had hP' hg
  obtain rfl : σ = τ := sign_eq he he' hp hp' G hσ hτ hε fun q hq => by
    rw [← hae, hG, hgb q hq, hab]
  obtain ⟨k, k', hk, hk', hkk⟩ := exists_twist_eq isAnnularBand_cover hb hσ hg hε hgb 1
  obtain ⟨K, hKa, hKo, hK⟩ := exists_extension o ha had hP' hk
  obtain ⟨K', hKa', hKo', hK'⟩ := exists_extension o ha had hP' hk'
  have hff : f' = K * f * K' := Subtype.ext (Homeomorph.ext fun x => by
    change (f' : S ≃ₜ S) x = (K : S ≃ₜ S) ((f : S ≃ₜ S) ((K' : S ≃ₜ S) x))
    by_cases hx : x ∈ range a
    · obtain ⟨z, rfl⟩ := hx
      rw [hf', twist_annulus ha hb he' hab, hkk, hKa', hf,
        twist_annulus ha isAnnularBand_cover he hae, hKa]
      rfl
    · rw [hKo' x hx, hf, hf', Band.twist_of_notMem fun h => hx (hr h),
        Band.twist_of_notMem (hra ▸ hx), hKo x hx])
  have hmul : (QuotientGroup.mk f' : Surface.Mod o P) =
      QuotientGroup.mk K * QuotientGroup.mk f * QuotientGroup.mk K' := congrArg _ hff
  rw [hmul, hK, hK', one_mul, mul_one]

end Checks
