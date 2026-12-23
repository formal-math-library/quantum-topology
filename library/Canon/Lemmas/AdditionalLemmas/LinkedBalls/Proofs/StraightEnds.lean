/-
Cobordisms of linked balls with a framing that is straight near an end.
-/
import Canon.Lemmas.AdditionalLemmas.LinkedBalls.Equivalence
import Canon.Lemmas.FloerLinks.Ball.CompositeReading.Matching
import Canon.Lemmas.FloerLinks.Ball.Proofs.CompositeUniqueCore
import Canon.Lemmas.FloerLinks.Ball.Witnesses.CompositeUniqueStraighten
import Canon.Lemmas.FloerLinks.BallCoordinates.BottomBoundary
import Canon.Lemmas.FoamCategories.Ball.Witnesses.FramedComposite
import Canon.Lemmas.Manifold.RetractionTurn
import Canon.Lemmas.FurtherNotions.LinkedBalls.OuterIsotopy
import Canon.Lemmas.FurtherNotions.LinkedBalls.Regions

/-!
# Straight framings near an end

Near both ends the surface of a cobordism of linked balls is a product in suitable product
coordinates of its region.  By an isotopy that fixes the surface and both spheres its framing, if it
has one, becomes a product near one end too.

## Main results

* `AdditionalLemmas.LinkedBalls.exists_supportedFamily_straight`: the isotopy, in space.
* `AdditionalLemmas.LinkedBalls.exists_isotopy_straight`: the isotopy of the outer ball.
* `AdditionalLemmas.LinkedBalls.exists_equivalent_straight`: every cobordism is equivalent to one with a
  straight framing near an end.
-/

open scoped ContDiff Topology RealInnerProductSpace Manifold
open Metric Set Function Manifold FoamCat FurtherNotions.LinkedBalls FloerLinks.Ball
  FloerLinks.LinkedBall

noncomputable section

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

namespace AdditionalLemmas.LinkedBalls

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

section Space

variable {n : ℕ} {c : Fin n → ℝ → E4}

/-- A map into disjointly embedded closed curves has its differentials along them. -/
theorem exists_mfderiv_eq_smul_deriv (hc : ∀ i, ContDiff ℝ ∞ (c i))
    (hper : ∀ i, Periodic (c i) (2 * Real.pi)) (hne : ∀ i t, deriv (c i) t ≠ 0)
    (hinj : ∀ i j s t, c i s = c j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)) {F H M : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
    [TopologicalSpace M] [ChartedSpace H M] {g : M → E4} {x : M}
    (hg : MDifferentiableAt I (𝓡 4) g x) (h : ∀ᶠ y in 𝓝 x, g y ∈ ⋃ i, range (c i)) {i : Fin n}
    {t : ℝ} (hx : g x = c i t) (v : TangentSpace I x) :
    ∃ a : ℝ, (mfderiv I (𝓡 4) g x v : E4) = a • deriv (c i) t := by
  -- the parameter as a function of the point
  set e := deriv (c i) t
  have hd : HasStrictDerivAt (c i) e t := (hc i).contDiffAt.hasStrictDerivAt (by simp)
  let f : ℝ → ℝ := fun s => ⟪e, c i s⟫
  have hf : HasStrictDerivAt f ⟪e, e⟫ t := by
    simpa using! (innerSL ℝ e).hasStrictFDerivAt.comp_hasStrictDerivAt t hd
  have he : ⟪e, e⟫ ≠ 0 := (real_inner_self_pos.2 (hne i t)).ne'
  let L := hf.localInverse f _ t he
  have hL : HasStrictDerivAt L ⟪e, e⟫⁻¹ (f t) := hf.to_localInverse he
  have hLt : L (f t) = t := (hf.eventually_left_inverse he).self_of_nhds
  have hev : g =ᶠ[𝓝 x] c i ∘ fun y => L ⟪e, g y⟫ := by
    filter_upwards [h, (hx ▸ hg.continuousAt : Filter.Tendsto g (𝓝 x) (𝓝 (c i t))).eventually
      (eventually_parameter_near (fun j => (hc j).continuous) hper hinj i t
        (hf.eventually_left_inverse he))] with y hy hy'
    obtain ⟨s, hs, e'⟩ := hy' hy
    rw [comp_apply, ← e']
    exact congrArg (c i) hs.symm
  have hφ : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y => L ⟪e, g y⟫) x := by
    have h1 : DifferentiableAt ℝ (fun z : E4 => L ⟪e, z⟫) (g x) := by
      rw [hx]
      exact DifferentiableAt.comp (c i t) hL.hasDerivAt.differentiableAt
        (innerSL ℝ e).differentiableAt
    exact h1.mdifferentiableAt.comp x hg
  have hc' : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 4) (c i) (L ⟪e, g x⟫) :=
    ((hc i).differentiable (by simp) _).mdifferentiableAt
  refine ⟨mfderiv I 𝓘(ℝ, ℝ) (fun y => L ⟪e, g y⟫) x v, ?_⟩
  rw [hev.mfderiv_eq, mfderiv_comp x hc' hφ, mfderiv_eq_fderiv, show L ⟪e, g x⟫ = t by rw [hx, hLt]]
  exact (hd.hasDerivAt.hasFDerivAt.fderiv ▸ rfl)

/-- A vector tangent to the unit sphere is carried by all maps of concentric spheres. -/
theorem exists_mfderiv_smul_eq {p : sphere (0 : E4) 1} (w : TangentSpace (𝓡 3) p) :
    ∃ u : E4, ∀ {K : E4 → E4} {s : ℝ}, DifferentiableAt ℝ K (s • (p : E4)) →
      (mfderiv (𝓡 3) (𝓡 4) (fun q : sphere (0 : E4) 1 => K (s • (q : E4))) p w : E4) =
        fderiv ℝ K (s • (p : E4)) (s • u) := by
  have hi : MDifferentiableAt (𝓡 3) (𝓡 4) ((↑) : sphere (0 : E4) 1 → E4) p :=
    (contMDiff_coe_sphere (n := 3) (m := ∞) p).mdifferentiableAt (by simp)
  refine ⟨mfderiv (𝓡 3) (𝓡 4) ((↑) : sphere (0 : E4) 1 → E4) p w, fun {K s} hK => ?_⟩
  have h := (hK.hasFDerivAt.comp (p : E4)
    ((hasFDerivAt_id (p : E4)).const_smul s)).hasMFDerivAt.comp p hi.hasMFDerivAt
  exact DFunLike.congr_fun h.mfderiv w

/-- **A field along the end of a product is made straight.**  In the coordinates `K` the closed set
`A` is, near the sphere of radius `r`, a cone over the closed curves `c`, and along these the field
`ν` is tangent to the sphere and not to the curves.  An isotopy that fixes `A` and the sphere turns
the field, along `A` near the sphere, into that whose values are constant along the rays. -/
theorem exists_supportedFamily_straight {K : OpenPartialHomeomorph E4 E4}
    (hK : ContDiffOn ℝ ∞ K K.source) (hK' : ContDiffOn ℝ ∞ K.symm K.target)
    (h0 : (0 : E4) ∉ K.source) {r : ℝ} (hr : 0 < r)
    (hrK : ∀ p : sphere (0 : E4) 1, r • (p : E4) ∈ K.source) (hc : ∀ i, ContDiff ℝ ∞ (c i))
    (hper : ∀ i, Periodic (c i) (2 * Real.pi)) (hne : ∀ i t, deriv (c i) t ≠ 0)
    (hinj : ∀ i j s t, c i s = c j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (hcr : ∀ x ∈ ⋃ i, range (c i), ∃ p : sphere (0 : E4) 1, K (r • (p : E4)) = x) {A O : Set E4}
    (hA : IsClosed A) (hcA : ⋃ i, range (c i) ⊆ A) {ε : ℝ} (hε : 0 < ε)
    (hAc : ∀ (p : sphere (0 : E4) 1) (s : ℝ), |s - r| < ε → s • (p : E4) ∈ K.source →
      K (s • (p : E4)) ∈ A → K (r • (p : E4)) ∈ ⋃ i, range (c i))
    (hO : IsOpen O) (hcO : ⋃ i, range (c i) ⊆ O) {ν : E4 → E4} (hν : ContDiff ℝ ∞ ν)
    (htan : ∀ p : sphere (0 : E4) 1, K (r • (p : E4)) ∈ ⋃ i, range (c i) →
      ∃ w : TangentSpace (𝓡 3) p, (mfderiv (𝓡 3) (𝓡 4)
        (fun q : sphere (0 : E4) 1 => K (r • (q : E4))) p w : E4) = ν (K (r • (p : E4))))
    (hoff : ∀ i t (a : ℝ), a • deriv (c i) t ≠ ν (c i t)) :
    ∃ (Θ : ℝ → E4 → E4) (δ : ℝ), IsSupportedFamily O Θ ∧ (∀ t, ∀ x ∈ A, Θ t x = x) ∧
      (∀ t (p : sphere (0 : E4) 1), Θ t (K (r • (p : E4))) = K (r • (p : E4))) ∧ 0 < δ ∧
      ∀ (p : sphere (0 : E4) 1) (w : TangentSpace (𝓡 3) p), (mfderiv (𝓡 3) (𝓡 4)
        (fun q : sphere (0 : E4) 1 => K (r • (q : E4))) p w : E4) = ν (K (r • (p : E4))) →
        ∀ s : ℝ, |s - r| < δ → s • (p : E4) ∈ K.source → K (s • (p : E4)) ∈ A →
          fderiv ℝ (Θ 1) (K (s • (p : E4))) (ν (K (s • (p : E4)))) = mfderiv (𝓡 3) (𝓡 4)
            (fun q : sphere (0 : E4) 1 => K (s • (q : E4))) p w := by
  have hπ : (2 * Real.pi) ≠ 0 := by positivity
  set L := ⋃ i, range (c i) with hLdef
  have hLc : IsCompact L := isCompact_iUnion fun i =>
    (hper i).compact_of_continuous hπ (hc i).continuous
  obtain ⟨U, R, hU, hLU, hR, hRL, hRf⟩ := exists_retraction_onto_curves hc hper hne hinj
  -- the projection to the sphere
  let ρ : E4 → E4 := fun y => (r * ‖y‖⁻¹) • y
  have hρ : ContDiffOn ℝ ∞ ρ {0}ᶜ := fun y hy => by
    have h := contDiffAt_norm ℝ (n := ∞) hy
    exact ((contDiffAt_const.mul (h.inv (norm_ne_zero_iff.2 hy))).smul
      contDiffAt_id).contDiffWithinAt
  have hρp : ∀ (p : sphere (0 : E4) 1) {s : ℝ}, 0 < s → ‖s • (p : E4)‖ = s ∧
      ρ (s • (p : E4)) = r • (p : E4) := fun p s hs => by
    have h : ‖s • (p : E4)‖ = s := by
      rw [norm_smul, norm_eq_of_mem_sphere p, mul_one, Real.norm_of_nonneg hs.le]
    refine ⟨h, ?_⟩
    simp only [ρ, h]
    rw [smul_smul, mul_assoc, inv_mul_cancel₀ hs.ne', mul_one]
  have hpol : ∀ {y : E4}, y ≠ 0 → ∃ p : sphere (0 : E4) 1, ‖y‖ • (p : E4) = y := fun {y} hy => by
    have h := norm_ne_zero_iff.2 hy
    exact ⟨⟨‖y‖⁻¹ • y, by simp [norm_smul, h]⟩, smul_inv_smul₀ h y⟩
  have hLK : L ⊆ K.target := fun x hx => by
    obtain ⟨p, rfl⟩ := hcr x hx
    exact K.map_source (hrK p)
  -- the retraction to the cone, in the coordinates
  let V₀ : Set E4 := K.source ∩ ρ ⁻¹' (K.source ∩ K ⁻¹' U)
  have h0' : K.source ⊆ {0}ᶜ := fun y hy h => h0 (h ▸ hy)
  have hV₀ : IsOpen V₀ := (hρ.continuousOn.mono h0').isOpen_inter_preimage K.open_source
    (K.isOpen_inter_preimage hU)
  have hn : ContDiffOn ℝ ∞ (fun y : E4 => ‖y‖ * r⁻¹) V₀ := ContDiffOn.mul
    (fun y hy => (contDiffAt_norm ℝ (h0' hy.1)).contDiffWithinAt) contDiffOn_const
  have hKρ : ContDiffOn ℝ ∞ (fun y => K (ρ y)) V₀ :=
    hK.comp (hρ.mono (inter_subset_left.trans h0')) fun y hy => hy.2.1
  let q : E4 → E4 := fun y => (‖y‖ * r⁻¹) • K.symm (R (K (ρ y)))
  have hq : ContDiffOn ℝ ∞ q V₀ := hn.smul (hK'.comp (hR.comp hKρ fun y hy => hy.2.2)
    fun y hy => hLK (hRL _ hy.2.2))
  let V : Set E4 := V₀ ∩ q ⁻¹' K.source ∩ {y | |‖y‖ - r| < ε}
  have hV : IsOpen V := (hq.continuousOn.isOpen_inter_preimage hV₀ K.open_source).inter
    (isOpen_lt (continuous_norm.sub continuous_const).abs continuous_const)
  let W : Set E4 := K.target ∩ K.symm ⁻¹' V
  have hW : IsOpen W := K.isOpen_inter_preimage_symm hV
  let P : E4 → E4 := fun x => K (q (K.symm x))
  have hP : ContDiffOn ℝ ∞ P W := hK.comp (hq.comp (hK'.mono inter_subset_left)
    fun x hx => hx.2.1.1) fun x hx => hx.2.1.2
  have hcone : ∀ {p : sphere (0 : E4) 1} {s : ℝ}, 0 < s → s • (p : E4) ∈ K.source →
      K (r • (p : E4)) ∈ L → s • (p : E4) ∈ V₀ ∧ q (s • (p : E4)) = s • (p : E4) :=
    fun {p s} hs hsK hpL => by
    obtain ⟨h1, h2⟩ := hρp p hs
    refine ⟨⟨hsK, ?_, ?_⟩, ?_⟩
    · rw [h2]
      exact hrK p
    · rw [mem_preimage, h2]
      exact hLU hpL
    · simp only [q, h1, h2]
      rw [hRf _ hpL, K.left_inv (hrK p), smul_smul, inv_mul_cancel_right₀ hr.ne']
  have hLW : L ⊆ W := fun x hx => by
    obtain ⟨p, rfl⟩ := hcr x hx
    obtain ⟨h1, h2⟩ := hcone hr (hrK p) hx
    refine ⟨hLK hx, ?_⟩
    rw [mem_preimage, K.left_inv (hrK p)]
    refine ⟨⟨h1, ?_⟩, ?_⟩
    · rw [mem_preimage, h2]
      exact hrK p
    · rw [mem_ofPred_eq, (hρp p hr).1, sub_self, abs_zero]
      exact hε
  have hPA : ∀ x ∈ A ∩ W, P x = x := fun x hx => by
    have hy : K.symm x ∈ K.source := hx.2.2.1.1.1
    obtain ⟨p, hp⟩ := hpol (h0' hy)
    have hKx : K (‖K.symm x‖ • (p : E4)) = x := by rw [hp, K.right_inv hx.2.1]
    have h := hcone (norm_pos_iff.2 (h0' hy)) (mem_of_eq_of_mem hp hy)
      (hAc p _ hx.2.2.2 (mem_of_eq_of_mem hp hy) (mem_of_eq_of_mem hKx hx.1))
    exact (congrArg K ((congrArg q hp.symm).trans h.2)).trans hKx
  have hPB : ∀ x ∈ (range fun p : sphere (0 : E4) 1 => K (r • (p : E4))) ∩ W, P x ∈ L := by
    rintro _ ⟨⟨p, rfl⟩, hpW⟩
    have hpU : K (r • (p : E4)) ∈ U := by
      have h := hpW.2.1.1.2.2
      rwa [K.left_inv (hrK p), mem_preimage, (hρp p hr).2] at h
    show K (q (K.symm (K (r • (p : E4))))) ∈ L
    rw [K.left_inv (hrK p)]
    simp only [q, hρp p hr]
    rw [mul_inv_cancel₀ hr.ne', one_smul, K.right_inv (hLK (hRL _ hpU))]
    exact hRL _ hpU
  -- the straight field
  have hdK : ∀ {y : E4}, y ∈ K.source → HasFDerivAt K (fderiv ℝ K y) y := fun hy =>
    ((hK.contDiffAt (K.open_source.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
  have hinv : ∀ {y : E4} (_ : y ∈ K.source) (v : E4),
      fderiv ℝ K.symm (K y) (fderiv ℝ K y v) = v := fun {y} hy v => by
    have h := ((hK'.contDiffAt (K.open_target.mem_nhds (K.map_source hy))).differentiableAt
      (by simp)).hasFDerivAt.comp y (hdK hy)
    have e : K.symm ∘ K =ᶠ[𝓝 y] id := by
      filter_upwards [K.open_source.mem_nhds hy] with z hz using K.left_inv hz
    exact DFunLike.congr_fun (h.unique ((hasFDerivAt_id y).congr_of_eventuallyEq e)) v
  let M : E4 → E4 := fun y =>
    fderiv ℝ K y ((‖y‖ * r⁻¹) • fderiv ℝ K.symm (K (ρ y)) (ν (K (ρ y))))
  have hM : ContDiffOn ℝ ∞ M V₀ := ((hK.fderiv_of_isOpen K.open_source le_rfl).mono
    inter_subset_left).clm_apply (hn.smul (((hK'.fderiv_of_isOpen K.open_target le_rfl).comp hKρ
      fun y hy => K.map_source hy.2.1).clm_apply (hν.comp_contDiffOn hKρ)))
  have hMp : ∀ {p : sphere (0 : E4) 1} {w : TangentSpace (𝓡 3) p}, (mfderiv (𝓡 3) (𝓡 4)
      (fun q : sphere (0 : E4) 1 => K (r • (q : E4))) p w : E4) = ν (K (r • (p : E4))) →
      ∀ {s : ℝ}, 0 < s → s • (p : E4) ∈ K.source → M (s • (p : E4)) = mfderiv (𝓡 3) (𝓡 4)
        (fun q : sphere (0 : E4) 1 => K (s • (q : E4))) p w := fun {p w} hw {s} hs hsK => by
    obtain ⟨u, hu⟩ := exists_mfderiv_smul_eq w
    simp only [M, hρp p hs]
    rw [← hw, hu (hdK (hrK p)).differentiableAt, hu (hdK hsK).differentiableAt, hinv (hrK p),
      smul_smul, inv_mul_cancel_right₀ hr.ne']
  -- the sphere
  let k : sphere (0 : E4) 1 → E4 := fun p => K (r • (p : E4))
  have hkc : Continuous k :=
    hK.continuousOn.comp_continuous (continuous_subtype_val.const_smul r) hrK
  have hkd : ∀ p, MDifferentiableAt (𝓡 3) (𝓡 4) k p := fun p => by
    have h : DifferentiableAt ℝ (fun y : E4 => K (r • y)) p :=
      (hdK (hrK p)).differentiableAt.comp (p : E4) (differentiableAt_id.const_smul r)
    exact h.mdifferentiableAt.comp p
      ((contMDiff_coe_sphere (n := 3) (m := ∞) p).mdifferentiableAt (by simp))
  obtain ⟨Θ, hΘ, hΘf, hΘm⟩ := exists_supportedFamily_turning_of_retraction (n := ν)
    (m := fun x => M (K.symm x)) (B := range k) hLc hW hLW hO hcO hP hν.contDiffOn
    (hM.comp (hK'.mono inter_subset_left) fun x hx => hx.2.1.1) hA (isCompact_range hkc).isClosed
    hcA hPA hPB (fun x hx => by
      obtain ⟨p, rfl⟩ := hcr x hx
      obtain ⟨w, hw⟩ := htan p hx
      rw [K.left_inv (hrK p), hMp hw hr (hrK p), hw]) fun x hx h => by
      obtain ⟨p, rfl⟩ := hcr x hx
      obtain ⟨w, hw⟩ := htan p hx
      obtain ⟨i, t, hit⟩ := mem_iUnion.1 hx
      have hPd := ((hP.contDiffAt (hW.mem_nhds (hLW hx))).differentiableAt (by simp)).hasFDerivAt
      have h1 := HasMFDerivAt.comp p (f := k) hPd.hasMFDerivAt (hkd p).hasMFDerivAt
      obtain ⟨a, ha⟩ := exists_mfderiv_eq_smul_deriv hc hper hne hinj h1.mdifferentiableAt
        (((hkc.tendsto p).eventually (hW.mem_nhds (hLW hx))).mono fun q hq =>
          hPB _ ⟨mem_range_self q, hq⟩) ((hPA _ ⟨hcA hx, hLW hx⟩).trans hit.symm) w
      refine hoff i t a (ha.symm.trans ?_)
      rw [h1.mfderiv, hit]
      exact (congrArg (fderiv ℝ P (k p)) hw).trans h
  -- a uniform width
  obtain ⟨N, hN, hLN, hNe⟩ := eventually_nhdsSet_iff_exists.1 hΘm
  have hZ : IsOpen ((fun z : ℝ × sphere (0 : E4) 1 => z.1 • (z.2 : E4)) ⁻¹'
      (K.source ∩ K ⁻¹' N)) := (K.isOpen_inter_preimage hN).preimage
    (continuous_fst.smul (continuous_subtype_val.comp continuous_snd))
  obtain ⟨u, v, hu, -, hru, hLv, huv⟩ := generalized_tube_lemma (isCompact_singleton (x := r))
    (hLc.isClosed.preimage hkc).isCompact hZ (by
      rintro ⟨s, p⟩ ⟨rfl, hp⟩
      exact ⟨hrK p, hLN hp⟩)
  obtain ⟨δ, hδ, hδu⟩ := Metric.isOpen_iff.1 hu r (hru rfl)
  refine ⟨Θ, min (min δ ε) r, hΘ, fun t x hx => hΘf t x (Or.inl hx),
    fun t p => hΘf t _ (Or.inr (mem_range_self p)), by positivity, fun p w hw s hs hsK hsA => ?_⟩
  have hs0 : 0 < s := by linarith [(abs_lt.1 (hs.trans_le (min_le_right _ _))).1]
  replace hs := hs.trans_le (min_le_left _ _)
  have hz : (s, p) ∈ _ := huv ⟨hδu (mem_ball.2 (hs.trans_le (min_le_left _ _))),
    hLv (mem_preimage.2 (hAc p s (hs.trans_le (min_le_right _ _)) hsK hsA))⟩
  rw [hNe _ hz.2 hsA, K.left_inv hsK, hMp hw hs0 hsK]

end Space

variable {X Y : BallLink}

/-- **The framing of a surface is made straight near an end.**  Product coordinates `Θ` of a framed
cobordism carry the framing at the height `e` of one end to fields at all heights.  An isotopy of
the outer ball that fixes the surface and both spheres carries the framing to one that consists of
these fields near that end. -/
theorem exists_isotopy_straight {f : BallCobordism X Y true} {Θ : sphere (0 : E4) 1 × ℝ → Y.space}
    (hΘ : f.unframe.IsAnnulusChart Θ) {e : ℝ} (he : e = 0 ∨ e = 1) {n : ℕ}
    {L : Knot.Link (𝓡∂ 4) Y.space n} (hLΘ : ∀ x ∈ L.carrier, ∃ p, Θ (p, e) = x)
    (hLf : ∀ i t, ∃ u, ((⟨L i t, u⟩, ⟨L i t, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 4) (L i) t (1 : ℝ)⟩) :
      TangentBundle (𝓡∂ 4) Y.space × TangentBundle (𝓡∂ 4) Y.space) ∈ f.surface.frames)
    {ε : ℝ} (hε : 0 < ε) (hend : ∀ p, ∀ t ∈ Icc (0 : ℝ) 1, |t - e| < ε →
      (Θ (p, t) ∈ f.surface.carrier ↔ Θ (p, e) ∈ L.carrier))
    (htan : ∀ v ∈ f.framing, v.proj ∈ L.carrier →
      ∃ w, tangentMap (𝓡 3) (𝓡∂ 4) (fun p => Θ (p, e)) w = v) :
    ∃ (ψ : ℝ → Y.space ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ Y.space) (δ : ℝ), 0 < δ ∧
      IsIsotopyFixing ((𝓡∂ 4).boundary Y.space ∪ f.embedding '' (𝓡∂ 4).boundary X.space ∪
        f.surface.carrier) ψ ∧
      ∀ w, tangentMap (𝓡 3) (𝓡∂ 4) (fun p => Θ (p, e)) w ∈ f.framing →
        ∀ t ∈ Icc (0 : ℝ) 1, |t - e| < δ → tangentMap (𝓡 3) (𝓡∂ 4) (fun p => Θ (p, t)) w ∈
          tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ 1) '' f.framing := by
  obtain ⟨P, Q, K, -, -, hPQ, hK, hK0, hKs, hKs', -, -, hKE⟩ := exists_shellCoordinates hΘ
  replace hKE : ∀ p : sphere (0 : E4) 1, ∀ t ∈ Icc (0 : ℝ) 1,
    K ((1 / 2 + 1 / 2 * t) • (p : E4)) = coord P (Θ (p, t)) := hKE
  obtain ⟨hΘs, hΘi, -, hΘr, htop, hbot, -⟩ := id hΘ
  have heI : e ∈ Icc (0 : ℝ) 1 := by rcases he with rfl | rfl <;> simp
  have hshell : ∀ (p : sphere (0 : E4) 1) {s : ℝ}, s ∈ Icc (1 / 2 : ℝ) 1 →
      s • (p : E4) ∈ K.source := fun p s hs => hK (by
    have h : ‖s • (p : E4)‖ = s := by
      rw [norm_smul, norm_eq_of_mem_sphere p, mul_one, Real.norm_of_nonneg (by linarith [hs.1])]
    exact ⟨h.symm ▸ hs.1, h.symm ▸ hs.2⟩)
  let C : Knot.Link (𝓡 4) E4 n := L.map (coord P) (contMDiff_coord P) (injective_coord P)
    fun y => (bijective_mfderiv_coord P y).1
  have hC : ∀ {x}, x ∈ ⋃ i, range (C i) ↔ x ∈ coord P '' L.carrier := fun {x} => by
    rw [← Knot.Link.carrier_map L (coord P) (contMDiff_coord P) (injective_coord P)
      fun y => (bijective_mfderiv_coord P y).1]
    rfl
  have hCe : ∀ p : sphere (0 : E4) 1,
      K ((1 / 2 + 1 / 2 * e) • (p : E4)) ∈ ⋃ i, range (C i) ↔ Θ (p, e) ∈ L.carrier := fun p => by
    rw [hC, hKE p e heI, (injective_coord P).mem_set_image]
  have hLS : ∀ x ∈ L.carrier, x ∈ f.surface.carrier := fun x hx => by
    obtain ⟨p, rfl⟩ := hLΘ x hx
    exact (hend p e heI (by simpa using hε)).2 hx
  have hfr : ∀ {y}, y ∈ f.surface.carrier → ∃ v ∈ f.framing, v.proj = y := fun hy =>
    f.bijOn_framing.surjOn hy
  -- the framing as a field in the coordinates
  obtain ⟨F, -, -, hFn⟩ := f.isFraming'.2.2.1
  obtain ⟨ν, hν, hνF⟩ := exists_field_of_normal F (contMDiff_coord P) (injective_coord P)
    fun y => (bijective_mfderiv_coord P y).1
  rw [hFn] at hνF
  -- the fields at all heights
  have hsl : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w, tangentMap (𝓡∂ 4) (𝓡 4) (coord P)
      (tangentMap (𝓡 3) (𝓡∂ 4) (fun p => Θ (p, t)) w) = tangentMap (𝓡 3) (𝓡 4)
        (fun q : sphere (0 : E4) 1 => K ((1 / 2 + 1 / 2 * t) • (q : E4))) w := fun t ht w => by
    have hs : ContMDiff (𝓡 3) (𝓡∂ 4) ∞ fun p => Θ (p, t) :=
      hΘs.comp_contMDiff (contMDiff_id.prodMk contMDiff_const) fun p => ⟨mem_univ _, ht⟩
    rw [show (fun q : sphere (0 : E4) 1 => K ((1 / 2 + 1 / 2 * t) • (q : E4))) =
      coord P ∘ fun p => Θ (p, t) from funext fun q => hKE q t ht,
      tangentMap_comp ((contMDiff_coord P).mdifferentiable (by simp))
        (hs.mdifferentiable (by simp))]
    rfl
  have hSc : IsCompact f.surface.carrier := by
    obtain ⟨T, _, _, _, _, _, -, ι, hι, -, -, h1, -⟩ := f.surface.exists_parametrization'
    exact h1 ▸ isCompact_range hι.continuous
  have hcc : Continuous (coord P) := (contMDiff_coord P).continuous
  have he' : 1 - e ∈ Icc (0 : ℝ) 1 := ⟨by linarith [heI.2], by linarith [heI.1]⟩
  have hO : IsClosed (coord P '' (Θ '' (univ ×ˢ {1 - e}))) :=
    (((isCompact_univ.prod isCompact_singleton).image_of_continuousOn (hΘs.continuousOn.mono
      (prod_mono subset_rfl (singleton_subset_iff.2 he')))).image hcc).isClosed
  have hdC : ∀ i t, deriv (C i) t = mfderiv (𝓡∂ 4) (𝓡 4) (coord P) (L i t)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 4) (L i) t (1 : ℝ)) := fun i t => by
    have h := mfderiv_comp t ((contMDiff_coord P _).mdifferentiableAt (by simp))
      ((L.contMDiff i t).mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at h
    exact DFunLike.congr_fun h (1 : ℝ)
  obtain ⟨Ψ, δ, hΨ, hΨA, hΨB, hδ, hΨm⟩ := exists_supportedFamily_straight (c := C) hKs hKs' hK0
    (r := 1 / 2 + 1 / 2 * e) (by linarith [heI.1])
    (fun p => hshell p ⟨by linarith [heI.1], by linarith [heI.2]⟩)
    (fun i => (C.contMDiff i).contDiff) C.periodic (fun i t h => C.mfderiv_ne_zero i t
      (ContinuousLinearMap.ext_ring (by rw [mfderiv_eq_fderiv]; exact h)))
    (fun i j s t h => C.injective h) (fun x hx => by
      obtain ⟨y, hy, rfl⟩ := hC.1 hx
      obtain ⟨p, rfl⟩ := hLΘ y hy
      exact ⟨p, hKE p e heI⟩) (hSc.image hcc).isClosed
    (fun x hx => image_mono hLS (hC.1 hx)) (ε := min (ε / 2) (1 / 2)) (by positivity)
    (fun p s hs hsK hsA => by
      obtain ⟨y, hy, hye⟩ := hsA
      obtain ⟨⟨p', t⟩, ⟨-, ht⟩, rfl⟩ := hΘr.ge (f.surface_subset' hy)
      have hs0 : 0 < s := by linarith [(abs_lt.1 (hs.trans_le (min_le_right _ _))).1, heI.1]
      have ht0 : (0 : ℝ) < 1 / 2 + 1 / 2 * t := by linarith [ht.1]
      have h := K.injOn (hshell p' ⟨by linarith [ht.1], by linarith [ht.2]⟩) hsK
        ((hKE p' t ht).trans hye)
      obtain rfl : 1 / 2 + 1 / 2 * t = s := by
        have h' := congrArg norm h
        rwa [norm_smul, norm_smul, norm_eq_of_mem_sphere p, norm_eq_of_mem_sphere p', mul_one,
          mul_one, Real.norm_of_nonneg ht0.le, Real.norm_of_nonneg hs0.le] at h'
      obtain rfl : p' = p := Subtype.ext (smul_right_injective E4 ht0.ne' h)
      refine (hCe _).2 ((hend _ t ht ?_).1 hy)
      replace hs := hs.trans_le (min_le_left _ _)
      rw [show 1 / 2 + 1 / 2 * t - (1 / 2 + 1 / 2 * e) = (t - e) / 2 by ring, abs_div,
        abs_two] at hs
      linarith) hO.isOpen_compl (fun x hx => by
      obtain ⟨y, hy, rfl⟩ := hC.1 hx
      obtain ⟨p, rfl⟩ := hLΘ y hy
      rintro ⟨_, ⟨⟨p', t⟩, ⟨-, rfl⟩, rfl⟩, h⟩
      have h' := congrArg Prod.snd (hΘi ⟨mem_univ _, he'⟩ ⟨mem_univ _, heI⟩ (injective_coord P h))
      rcases he with rfl | rfl <;> norm_num at h') hν
    (fun p hp => by
      obtain ⟨v, hv, hvp⟩ := hfr (hLS _ ((hCe p).1 hp))
      obtain ⟨⟨p', w⟩, rfl⟩ := htan v hv (hvp ▸ (hCe p).1 hp)
      obtain rfl : p' = p := congrArg Prod.fst (hΘi ⟨mem_univ _, heI⟩ ⟨mem_univ _, heI⟩ hvp)
      refine ⟨w, ?_⟩
      have h := hνF _ hv
      rw [hsl e heI] at h
      exact h.trans (congrArg ν (hKE _ e heI).symm)) fun i t a ha => by
      obtain ⟨⟨y, v⟩, hv, rfl⟩ := hfr (hLS _ (mem_iUnion.2 ⟨i, t, rfl⟩))
      obtain ⟨u, hu⟩ := hLf i t
      have h : a • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 4) (L i) t (1 : ℝ) = v :=
        (bijective_mfderiv_coord P _).1 ((map_smul _ _ _).trans
          ((congrArg (a • ·) (hdC i t)).symm.trans (ha.trans (hνF _ hv).symm)))
      have h1 := Fintype.linearIndependent_iff.1 (f.linearIndependent_framing hu hv) ![0, a, -1]
        (by simp [Fin.sum_univ_three, h]) 2
      exact absurd (show (-1 : ℝ) = 0 from h1) (by norm_num)
  -- both spheres are fixed
  have hfix : ∀ t p, ∀ s : ℝ, s = e ∨ s = 1 - e →
      Ψ t (coord P (Θ (p, s))) = coord P (Θ (p, s)) := by
    rintro t p s (rfl | rfl)
    · rw [← hKE p s heI, hΨB]
    · exact hΨ.eq_of_notMem t fun h => h ⟨_, ⟨(p, 1 - e), ⟨mem_univ _, rfl⟩, rfl⟩, rfl⟩
  have h0 : (0 : ℝ) = e ∨ (0 : ℝ) = 1 - e := by rcases he with rfl | rfl <;> simp
  have h1 : (1 : ℝ) = e ∨ (1 : ℝ) = 1 - e := by rcases he with rfl | rfl <;> simp
  have hbY : ∀ {y}, y ∈ (𝓡∂ 4).boundary Y.space → ∃ p, Θ (p, 1) = y := fun hy => htop.2.2.1.ge hy
  obtain ⟨ψ, hψ, hψc⟩ := exists_isotopy_of_family P hΨ fun t x => (norm_lt_one_iff_of_fixed hΨ
    (fun t x hx => by
      have hx1 := mem_sphere_zero_iff_norm.1 hx
      obtain ⟨p, hp⟩ := hbY ((nested_norms hPQ (point P x)).2.2.2
        ((congrArg norm (coord_point P hx1.le)).trans hx1))
      rw [← coord_point P hx1.le, ← hp, hfix t p 1 h1]) t x).2
  refine ⟨ψ, min δ ε, by positivity, isIsotopyFixing_of_coord hψ hψc ?_, ?_⟩
  · rintro t y ((hy | hy) | hy)
    · obtain ⟨p, rfl⟩ := hbY hy
      exact hfix t p 1 h1
    · obtain ⟨⟨p, s⟩, ⟨-, hs⟩, rfl⟩ := hbot.ge hy
      obtain rfl : s = 0 := hs
      exact hfix t p 0 h0
    · exact hΨA t _ (mem_image_of_mem _ hy)
  rintro ⟨p, w⟩ hw t ht hte
  have hpL : Θ (p, e) ∈ L.carrier :=
    (hend p e heI (by simpa using hε)).1 (f.proj_mem_carrier hw)
  have hpt := (hend p t ht (hte.trans_le (min_le_right _ _))).2 hpL
  obtain ⟨⟨y, v⟩, hv, hvp⟩ := hfr hpt
  obtain rfl : y = Θ (p, t) := hvp
  refine ⟨_, hv, injective_tangentMap_coord P ?_⟩
  have hc : tangentMap (𝓡∂ 4) (𝓡 4) (coord P) ∘ tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ 1) =
      tangentMap (𝓡 4) (𝓡 4) (Ψ 1) ∘ tangentMap (𝓡∂ 4) (𝓡 4) (coord P) := by
    rw [← tangentMap_comp ((contMDiff_coord P).mdifferentiable (by simp))
      ((ψ 1).contMDiff.mdifferentiable (by simp)), ← tangentMap_comp
      ((hΨ.contDiff 1).contMDiff.mdifferentiable (by simp))
      ((contMDiff_coord P).mdifferentiable (by simp))]
    exact congrArg _ (funext (hψc 1))
  rw [hsl t ht]
  refine (congrFun hc _).trans (Bundle.TotalSpace.ext
    ((hΨA 1 _ (mem_image_of_mem _ hpt)).trans (hKE p t ht).symm) (heq_of_eq ?_))
  have hw' := hνF _ hw
  rw [hsl e heI] at hw'
  have h := hΨm p w (hw'.trans (congrArg ν (hKE _ e heI).symm)) (1 / 2 + 1 / 2 * t) (by
    rw [show 1 / 2 + 1 / 2 * t - (1 / 2 + 1 / 2 * e) = (t - e) / 2 by ring, abs_div, abs_two]
    linarith [hte.trans_le (min_le_left _ _), abs_nonneg (t - e)])
    (hshell p ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    (mem_of_eq_of_mem (hKE p t ht) (mem_image_of_mem _ hpt))
  rw [hKE p t ht, ← hνF _ hv] at h
  exact (DFunLike.congr_fun (mfderiv_eq_fderiv (f := Ψ 1)) _).trans h

/-- The link at an end of the product coordinates, with what `exists_isotopy_straight` asks for. -/
theorem exists_link_end {f : BallCobordism X Y true} {Θ : sphere (0 : E4) 1 × ℝ → Y.space}
    (hΘ : f.unframe.IsAnnulusChart Θ) {e : ℝ} (he : e = 0 ∨ e = 1) :
    ∃ (n : ℕ) (L : Knot.Link (𝓡∂ 4) Y.space n) (ε : ℝ), (∀ x ∈ L.carrier, ∃ p, Θ (p, e) = x) ∧
      (∀ i t, ∃ u, ((⟨L i t, u⟩, ⟨L i t, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 4) (L i) t (1 : ℝ)⟩) :
        TangentBundle (𝓡∂ 4) Y.space × TangentBundle (𝓡∂ 4) Y.space) ∈ f.surface.frames) ∧
      0 < ε ∧ (∀ p, ∀ t ∈ Icc (0 : ℝ) 1, |t - e| < ε →
        (Θ (p, t) ∈ f.surface.carrier ↔ Θ (p, e) ∈ L.carrier)) ∧
      ∀ v ∈ f.framing, v.proj ∈ L.carrier →
        ∃ w, tangentMap (𝓡 3) (𝓡∂ 4) (fun p => Θ (p, e)) w = v := by
  obtain ⟨-, -, -, -, htop, hbot, ε, hε, hprod⟩ := id hΘ
  rcases he with rfl | rfl
  · obtain ⟨j, hj, hje, hjb⟩ := exists_isBoundary_bottom hΘ
    have hs := f.contMDiff_embedding'
    let L := X.link.map f.embedding hs f.injective_embedding' fun x v w h => by
      have h' := f.injective_tangentMap_embedding (a₁ := ⟨x, v⟩) (a₂ := ⟨x, w⟩)
        (Bundle.TotalSpace.ext rfl (heq_of_eq h))
      exact eq_of_heq ((Bundle.TotalSpace.mk.injEq _ _ _ _).mp h').2
    have hL : L.carrier = f.embedding '' X.link.carrier := Knot.Link.carrier_map _ _ _ _ _
    refine ⟨_, L, ε, fun x hx => ?_, fun i t => ?_, hε, fun p t ht hte => ?_, fun v hv hvL => ?_⟩
    · obtain ⟨y, hy, rfl⟩ := hL.le hx
      obtain ⟨p, rfl⟩ := hjb.2.2.1.ge (X.link_subset_boundary' hy)
      exact ⟨p, (hje p).symm⟩
    · obtain ⟨δ, c, -, -, -, -, hb, -, -, -, hfr⟩ := f.collar_inner'
      obtain ⟨⟨p, s⟩, ⟨-, hs⟩, hp⟩ := hb.ge (mem_image_of_mem f.embedding
        (X.link_subset_boundary' (mem_iUnion.2 ⟨i, t, rfl⟩)))
      obtain rfl : s = 0 := hs
      exact ⟨_, hfr p i t hp⟩
    · rw [hL]
      exact (hprod p t ht).1 (by simpa using (le_abs_self _).trans_lt hte)
    · obtain ⟨x, hx, hxv⟩ := hL.le hvL
      obtain ⟨⟨y, u⟩, hu, rfl⟩ := f.isFraming'.1.bijOn.surjOn hx
      obtain ⟨hut, hub⟩ := f.mem_boundaryTangentSpace_of_mem_inner hu
      obtain ⟨p, rfl⟩ := hjb.2.2.1.ge hub
      obtain ⟨w, rfl⟩ := BallCobordism.exists_mfderiv_eq hj
        (fun q => hjb.2.2.1.le (mem_range_self q)) (hjb.2.2.2.1 p) hut
      refine ⟨⟨p, w⟩, ?_⟩
      rw [f.inner_eq] at hu
      refine Eq.trans ?_ (f.bijOn_framing.injOn hu hv hxv)
      rw [show (fun p => Θ (p, 0)) = f.embedding ∘ j from funext fun p => (hje p).symm,
        tangentMap_comp (hs.mdifferentiable (by simp)) (hj.mdifferentiable (by simp))]
      rfl
  · refine ⟨_, Y.link, ε, fun x hx => htop.2.2.1.ge (Y.link_subset_boundary' hx), fun i t => ?_, hε,
      fun p t ht hte => (hprod p t ht).2 (by linarith [(abs_lt.1 hte).1]), fun v hv hvL => ?_⟩
    · obtain ⟨δ, c, -, -, -, -, hb, -, -, -, hfr⟩ := f.collar_outer'
      obtain ⟨⟨p, s⟩, ⟨-, hs⟩, hp⟩ := hb.ge (Y.link_subset_boundary' (mem_iUnion.2 ⟨i, t, rfl⟩))
      obtain rfl : s = 0 := hs
      exact ⟨_, hfr p i t hp⟩
    · have hvo : v ∈ f.outer := f.outer_eq.ge ⟨hv, Y.link_subset_boundary' hvL⟩
      obtain ⟨ht, hb⟩ := f.mem_boundaryTangentSpace_of_mem_outer hvo
      obtain ⟨x, v⟩ := v
      obtain ⟨p, rfl⟩ := htop.2.2.1.ge hb
      obtain ⟨w, rfl⟩ := BallCobordism.exists_mfderiv_eq (contMDiff_top hΘ)
        (fun q => htop.2.2.1.le (mem_range_self q)) (htop.2.2.2.1 p) ht
      exact ⟨⟨p, w⟩, rfl⟩

/-- **Framings that are straight near an end.**  Every cobordism is equivalent to one with the same
surface whose framing is constant, near a given end, along the rays of given product coordinates. -/
theorem exists_equivalent_straight {framed : Bool} {f : BallCobordism X Y framed}
    {Θ : sphere (0 : E4) 1 × ℝ → Y.space} (hΘ : f.unframe.IsAnnulusChart Θ) {e : ℝ}
    (he : e = 0 ∨ e = 1) :
    ∃ (f' : BallCobordism X Y framed) (δ : ℝ), 0 < δ ∧ f.Equivalent f' ∧
      f'.unframe = f.unframe ∧ ∀ p, ∀ t ∈ Icc (0 : ℝ) 1, |t - e| < δ → ∀ v ∈ f'.framing,
        v.proj = Θ (p, t) → ∃ w, tangentMap (𝓡 3) (𝓡∂ 4) (fun q => Θ (q, t)) w = v ∧
          ∀ s ∈ Icc (0 : ℝ) 1, |s - e| < δ →
            tangentMap (𝓡 3) (𝓡∂ 4) (fun q => Θ (q, s)) w ∈ f'.framing := by
  cases framed with
  | false => exact ⟨f, 1, one_pos, Equivalent.refl f false, rfl, by simp⟩
  | true =>
    obtain ⟨n, L, ε, hLΘ, hLf, hε, hend, htan⟩ := exists_link_end hΘ he
    obtain ⟨ψ, δ, hδ, hψ, hst⟩ := exists_isotopy_straight hΘ he hLΘ hLf hε hend htan
    have hfS : ∀ y ∈ f.surface.carrier, ψ 1 y = y := fun y hy => hψ.2.2 1 y (Or.inr hy)
    have hb : ∀ y ∈ (𝓡∂ 4).boundary Y.space, ψ 1 y = y := fun y hy =>
      hψ.2.2 1 y (Or.inl (Or.inl hy))
    have hi : ∀ x ∈ (𝓡∂ 4).boundary X.space, ψ 1 (f.embedding x) = f.embedding x := fun x hx =>
      hψ.2.2 1 _ (Or.inl (Or.inr (mem_image_of_mem _ hx)))
    have hc : ψ 1 '' f.surface.carrier = f.surface.carrier := (image_congr hfS).trans (image_id' _)
    have hF : Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ 1)) (tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ 1)) ''
        f.surface.frames = f.surface.frames :=
      (image_congr fun _ => map_frames_eq_of_eqOn (ψ 1).contMDiff hfS).trans (image_id' _)
    let f' : BallCobordism X Y true :=
      { f with
        framing := tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ 1) '' f.framing
        isFraming' := by
          have h := f.isFraming_image f.contMDiff_embedding' (ψ 1) hb hi
          rwa [hc, hF] at h }
    refine ⟨f', min δ ε, by positivity, ⟨ψ, isIsotopyFixing_mono hψ fun y hy => Or.inl (Or.inl hy),
      fun h => absurd h Bool.false_ne_true, hi, hc, hF, rfl⟩, rfl, fun p t ht hte v hv hvp => ?_⟩
    have heI : e ∈ Icc (0 : ℝ) 1 := by rcases he with rfl | rfl <;> simp
    have hvS : Θ (p, t) ∈ f.surface.carrier := hvp ▸ f'.proj_mem_carrier hv
    have hpL := (hend p t ht (hte.trans_le (min_le_right _ _))).1 hvS
    obtain ⟨u, hu, hup⟩ := f.bijOn_framing.surjOn ((hend p e heI (by simpa using hε)).2 hpL)
    obtain ⟨⟨q, w⟩, rfl⟩ := htan u hu (hup ▸ hpL)
    obtain rfl : q = p := congrArg Prod.fst (hΘ.2.1 ⟨mem_univ _, heI⟩ ⟨mem_univ _, heI⟩ hup)
    have hst' := fun s hs (hse : |s - e| < min δ ε) =>
      hst ⟨q, w⟩ hu s hs (hse.trans_le (min_le_left _ _))
    exact ⟨⟨q, w⟩, f'.bijOn_framing.injOn (hst' t ht hte) hv hvp.symm, hst'⟩

end AdditionalLemmas.LinkedBalls

end
