/-
Invariant polyhedral surfaces modelling invariant smooth surfaces of a rotation about a knot.
-/
import Canon.Bridge.Proofs.SmithConjecture.Core.Model.Existence
import Canon.Bridge.Proofs.SmithConjecture.Core.Model.Flow
import Canon.Bridge.Proofs.SmithConjecture.Core.Symmetry

/-!
# The model of an invariant surface

An invariant compact regular level off the knot is carried by an equivariant homeomorphism onto an
invariant surface of a periodic polyhedron: the mean over the symmetry of a fine piecewise affine
approximation of the function rises along an equivariant flow, so its level at a small generic
height is a graph over the given one, and a shift along the flow lines inside the collar carries
the given level onto this graph.

## Main results

* `SmithConjecture.exists_model`: the model of an invariant surface.
-/

open Set Function Filter Geometry
open scoped Manifold ContDiff Topology

noncomputable section

namespace SmithConjecture

open Canon

/-- When affine functions have constant signs on an open face, the closed face lies in the closed
cell of each of these points. -/
theorem isSignFace_of_mem_openFace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : Finset (E →ᴬ[ℝ] ℝ)} {s : Finset E}
    (hsign : ∀ ℓ ∈ L, ∀ x ∈ openFace s, ∀ y ∈ openFace s,
      SignType.sign (ℓ x) = SignType.sign (ℓ y))
    {x y : E} (hy : y ∈ openFace s) (hx : x ∈ convexHull ℝ (s : Set E)) :
    IsSignFace (signVector L x) (signVector L y) := by
  classical
  intro ℓ
  have hmid : ∀ t ∈ Ioo (0 : ℝ) 1, AffineMap.lineMap y x t ∈ openFace s := by
    intro t ht
    obtain ⟨w, hw, hw₁, rfl⟩ := hy
    obtain ⟨u, hu, hu₁, rfl⟩ := Finset.mem_convexHull'.1 hx
    refine ⟨fun v ↦ (1 - t) * w v + t * u v, fun v hv ↦ ?_, ?_, ?_⟩
    · have := mul_pos (sub_pos.2 ht.2) (hw v hv)
      have := mul_nonneg ht.1.le (hu v hv)
      linarith
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hw₁, hu₁]
      ring
    · simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
      rw [AffineMap.lineMap_apply_module]
  have hval : ∀ t : ℝ, ℓ.1 (AffineMap.lineMap y x t) = (1 - t) * ℓ.1 y + t * ℓ.1 x := fun t ↦ by
    have := (ℓ.1 : E →ᵃ[ℝ] ℝ).apply_lineMap y x t
    simp only [ContinuousAffineMap.coe_toAffineMap] at this
    rw [this, AffineMap.lineMap_apply_module, smul_eq_mul, smul_eq_mul]
  have key := fun t ht ↦ hsign ℓ.1 ℓ.2 _ (hmid t ht) y hy
  simp only [hval] at key
  show SignType.sign (ℓ.1 x) = 0 ∨ SignType.sign (ℓ.1 x) = SignType.sign (ℓ.1 y)
  rcases lt_trichotomy (ℓ.1 y) 0 with h | h | h
  · rcases lt_trichotomy (ℓ.1 x) 0 with h' | h' | h'
    · exact .inr (by rw [sign_neg h', sign_neg h])
    · exact .inl (sign_eq_zero_iff.2 h')
    · have hd : 0 < ℓ.1 x - ℓ.1 y := by linarith
      have hk := key (-ℓ.1 y / (ℓ.1 x - ℓ.1 y))
        ⟨div_pos (by linarith) hd, (div_lt_one hd).2 (by linarith)⟩
      rw [sign_neg h, sign_eq_neg_one_iff] at hk
      field_simp at hk
      linarith
  · have hk := key (1 / 2) ⟨by norm_num, by norm_num⟩
    rw [h, sign_zero, sign_eq_zero_iff] at hk
    exact .inl (sign_eq_zero_iff.2 (by linarith))
  · rcases lt_trichotomy (ℓ.1 x) 0 with h' | h' | h'
    · have hd : 0 < ℓ.1 y - ℓ.1 x := by linarith
      have hk := key (ℓ.1 y / (ℓ.1 y - ℓ.1 x))
        ⟨div_pos h hd, (div_lt_one hd).2 (by linarith)⟩
      rw [sign_pos h, sign_eq_one_iff] at hk
      field_simp at hk
      linarith
    · exact .inl (sign_eq_zero_iff.2 h')
    · exact .inr (by rw [sign_pos h', sign_pos h])

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [SimplyConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {g : M → M} {p : ℕ}

/-- **The model of an invariant surface**: a compact regular zero level, off the knot, of a
function invariant under a rotation about the knot corresponds to an invariant surface of a
periodic polyhedron under an equivariant homeomorphism. -/
theorem exists_model {k : Knot.Link (𝓡 3) M 1} (T : Knot.Tube k) (hp : p.Prime)
    (hg : ContMDiff (𝓡 3) (𝓡 3) ∞ g) (hper : g^[p] = id) (hfix : fixedPoints g = k.carrier)
    {ζ : ℂ} (hζ : ζ ^ p = 1) (hT : ∀ t w, g (T 0 (t, w)) = T 0 (t, ζ * w))
    {W : Set M} (hW : IsOpen W) (hWg : MapsTo g W W) {F : M → ℝ}
    (hF : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ F W) (hFg : ∀ x ∈ W, F (g x) = F x)
    (hS : IsCompact {x | x ∈ W ∧ F x = 0})
    (hreg : ∀ x ∈ W, F x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) F x ≠ 0)
    (hk : ∀ x ∈ W, F x = 0 → g x ≠ x) :
    ∃ (m : ℕ) (K : SimplicialComplex ℝ (Fin m → ℝ)) (L : (Fin m → ℝ) ≃L[ℝ] (Fin m → ℝ))
      (Φ : M ≃ₜ K.space) (P : (Fin m → ℝ) → ℝ) (S : Set (Fin m → ℝ)),
      IsInvariantSurface K L p P S ∧ (∀ x, L (Φ x) = Φ (g x)) ∧
      (fun x ↦ (Φ x : Fin m → ℝ)) '' {x | x ∈ W ∧ F x = 0} = S := by
  classical
  set S₀ := {x | x ∈ W ∧ F x = 0}
  obtain ⟨m, K, L, h, hK, hpoly, himg⟩ := exists_equivariant_complex T hp hg hper hfix hζ hT
  have hh := hK.smooth
  have hKint : ∀ y, y ∈ interior (h '' K.space) := by simp [himg]
  have : Nonempty M := ⟨T 0 (0, 0)⟩
  set inv := Function.invFunOn h K.space
  have hinvc : Continuous inv := continuousOn_univ.1
    (himg ▸ continuousOn_invFunOn hh.isCompact_space hh.continuousOn hh.injOn)
  have hinv : ∀ y, inv y ∈ K.space ∧ h (inv y) = y := fun y ↦
    ⟨Function.invFunOn_mem (himg.symm.subset (mem_univ y)),
      Function.invFunOn_eq (himg.symm.subset (mem_univ y))⟩
  have hinvg : ∀ i y, inv (g^[i] y) = L^[i] (inv y) := fun i y ↦ by
    obtain ⟨h1, h2⟩ := hinv y
    conv_lhs => rw [← h2, ← hK.comm_iterate i h1]
    exact hh.injOn.leftInvOn_invFunOn (hK.iterate_mem i h1)
  have hinvh : ∀ {y x}, x ∈ K.space → y = h x → inv y = x := fun {y x} hx e ↦
    e ▸ hh.injOn.leftInvOn_invFunOn hx
  let Φ : M ≃ₜ K.space :=
    { toFun := fun y ↦ ⟨inv y, (hinv y).1⟩
      invFun := fun x ↦ h x
      left_inv := fun y ↦ (hinv y).2
      right_inv := fun x ↦ Subtype.ext (hh.injOn.leftInvOn_invFunOn x.2)
      continuous_toFun := hinvc.subtype_mk _
      continuous_invFun := continuousOn_iff_continuous_domRestrict.1 hh.continuousOn }
  -- the collar, off the knot
  set W₁ := W ∩ (fixedPoints g)ᶜ
  have hgi : Injective g := fun a b e ↦ by
    have := congrArg g^[p - 1] e
    rwa [← iterate_succ_apply, ← iterate_succ_apply, Nat.succ_eq_add_one,
      Nat.sub_add_cancel hp.one_lt.le, hper] at this
  have hW₁g : MapsTo g W₁ W₁ := fun x hx ↦ ⟨hWg hx.1, fun e ↦ hx.2 (hgi e)⟩
  have hgS : MapsTo g S₀ S₀ := fun x hx ↦ ⟨hWg hx.1, by rw [hFg x hx.1]; exact hx.2⟩
  obtain ⟨fl, X, δ, Ω, hc, hSΩ, hΩW, hδ, hΩg, hflg⟩ := exists_equivariant_isFlowCollar
    hp.pos hper hg (hW.inter (isClosed_fixedPoints hg.continuous).isOpen_compl) hW₁g
    (hF.mono inter_subset_left) (fun x hx ↦ hFg x hx.1) hS
    (fun x hx ↦ ⟨hx.1, hk x hx.1 hx.2⟩) hgS (fun x hx ↦ hreg x hx.1 hx.2) fun x hx ↦ hx.2
  set r := collarProjection F fl
  have hflgi : ∀ i t x, fl t (g^[i] x) = g^[i] (fl t x) := fun i t x ↦ by
    induction i with
    | zero => rfl
    | succ i ih => rw [iterate_succ_apply', hflg, ih, ← iterate_succ_apply' g i]
  have hFgi : ∀ i, ∀ x ∈ Ω, F (g^[i] x) = F x := fun i x hx ↦ by
    induction i with
    | zero => rfl
    | succ i ih => rw [iterate_succ_apply', hFg _ (hΩW (hΩg.iterate i hx)).1, ih]
  set δ₁ := δ / 2
  have hδ₁ : 0 < δ₁ := half_pos hδ
  have hflow : ∀ z ∈ S₀, ∀ t ∈ Icc (-δ₁) δ₁,
      fl t z ∈ Ω ∧ F (fl t z) = t ∧ r (fl t z) = z := fun z hz t ht ↦
    hc.flow_mem (hSΩ hz) hz.2 ((abs_le.2 ht).trans_lt (half_lt_self hδ))
  set B := (fun q : ℝ × M ↦ fl q.1 q.2) '' (Icc (-δ₁) δ₁ ×ˢ S₀)
  have hB : IsCompact B := (isCompact_Icc.prod hS).image hc.continuous_flow
  have hBΩ : B ⊆ Ω := by
    rintro _ ⟨⟨t, z⟩, ⟨ht, hz⟩, rfl⟩
    exact (hflow z hz t ht).1
  have hrS : ∀ y ∈ Ω, r y ∈ S₀ := fun y hy ↦
    ⟨(hΩW (hc.projection_mem hy).1).1, (hc.projection_mem hy).2⟩
  have hmemB : ∀ y ∈ Ω, |F y| ≤ δ₁ → y ∈ B := fun y hy hyF ↦
    ⟨(F y, r y), ⟨abs_le.1 hyF, hrS y hy⟩, hc.flow_projection y⟩
  -- an approximation of a cut-off of the function rising along the flow
  obtain ⟨χ, N, hχ, hN, hBN, hN1, hχΩ, -⟩ :=
    exists_cutoff_of_isCompact (E := EuclideanSpace ℝ (Fin 3)) hB hc.isOpen hBΩ
  set u : M → ℝ := fun y ↦ χ y * F y
  have hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u := contMDiff_of_tsupport fun y hy ↦
    (hχ y).mul (hc.smooth.contMDiffAt (hc.isOpen.mem_nhds (hχΩ (tsupport_mul_subset_left hy))))
  have huF : ∀ y ∈ N, u y = F y := fun y hy ↦ by simp [u, hN1 y hy]
  have hrise : ∀ x ∈ B, ∃ ε > 0, ∀ᶠ y in 𝓝 x, ∀ P : (Fin m → ℝ) → ℝ, ContinuousOn P K.space →
      (∀ s ∈ K.faces, ∀ a ∈ convexHull ℝ (s : Set (Fin m → ℝ)),
        ∀ b ∈ convexHull ℝ (s : Set (Fin m → ℝ)),
          |(P a - u (h a)) - (P b - u (h b))| ≤ ε * ‖a - b‖) →
      RisesAlong (P ∘ inv) y (X y) := by
    intro x hx
    refine hh.exists_eventually_risesAlong (hKint x) isOpen_univ trivial hu.contMDiffOn
      ((continuousOn_coord_field hc.contMDiff_field).continuousAt
        ((isOpen_extChartAt_source x).mem_nhds (mem_extChartAt_source x))) ?_
    have hev : u =ᶠ[𝓝 x] F := eventually_of_mem (hN.mem_nhds (hBN hx)) huF
    rw [hev.mfderiv_eq]
    exact one_pos.trans_eq (hc.mfderiv_field (hBΩ hx)).symm
  choose! εx hεx hevx using hrise
  obtain ⟨t₀, ht₀⟩ := hB.elim_nhds_subcover' (fun x _ ↦ {y | ∀ P : (Fin m → ℝ) → ℝ,
    ContinuousOn P K.space → (∀ s ∈ K.faces, ∀ a ∈ convexHull ℝ (s : Set (Fin m → ℝ)),
      ∀ b ∈ convexHull ℝ (s : Set (Fin m → ℝ)),
        |(P a - u (h a)) - (P b - u (h b))| ≤ εx x * ‖a - b‖) →
      RisesAlong (P ∘ inv) y (X y)}) hevx
  obtain ⟨ε, hε, hεδ, hεt⟩ : ∃ ε > 0, ε ≤ δ₁ / 3 ∧ ∀ x ∈ t₀, ε ≤ εx x.1 := by
    rcases t₀.eq_empty_or_nonempty with rfl | hne
    · exact ⟨δ₁ / 3, by positivity, le_rfl, by simp⟩
    · obtain ⟨x₀, hx₀, hmin⟩ := t₀.exists_min_image (fun x ↦ εx x.1) hne
      exact ⟨min (δ₁ / 3) (εx x₀.1), lt_min (by positivity) (hεx x₀.1 x₀.2), min_le_left _ _,
        fun x hx ↦ (min_le_right _ _).trans (hmin x hx)⟩
  obtain ⟨K₁, P₀, hK₁, hsub₁, hval, hlip⟩ := hh.exists_subdivision_vertexMap_sub_le isOpen_univ
    (mapsTo_univ _ _) (hu.of_le (by simp)).contMDiffOn hε
  set Pf := vertexMap K₁ P₀
  have hPf : IsPiecewiseAffineOn Pf K.space :=
    hsub₁.space_eq ▸ isPiecewiseAffineOn_vertexMap hK₁ P₀
  set G := Pf ∘ inv
  have hGc : Continuous G := continuousOn_univ.1
    (hPf.1.comp hinvc.continuousOn fun y _ ↦ (hinv y).1)
  have hGr : ∀ y ∈ B, RisesAlong G y (X y) := fun y hy ↦ by
    obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (ht₀ hy)
    refine hyx Pf hPf.1 fun s hs a ha b hb ↦ ?_
    refine ((Real.norm_eq_abs _).symm.trans_le (hlip s hs a ha b hb)).trans ?_
    gcongr
    exact hεt x hx
  have hGF : ∀ y ∈ B, |G y - F y| ≤ ε := fun y hy ↦ by
    obtain ⟨h1, h2⟩ := hinv y
    have := hval _ h1
    rwa [h2, huF y (hBN hy), Real.norm_eq_abs] at this
  -- the mean over the symmetry
  set Pm : (Fin m → ℝ) → ℝ := fun x ↦ ∑ i ∈ Finset.range p, (p : ℝ)⁻¹ * Pf (L^[i] x)
  have hPL : ∀ x, Pm (L x) = Pm x := fun x ↦ by
    have h1 := Finset.sum_range_succ' (fun i ↦ (p : ℝ)⁻¹ * Pf (L^[i] x)) p
    rw [Finset.sum_range_succ, hK.iterate_eq, iterate_zero_apply] at h1
    simp only [Pm, ← iterate_succ_apply]
    exact (add_right_cancel h1).symm
  have hPaff : IsPiecewiseAffineOn Pm K.space := isPiecewiseAffineOn_sum _ fun i _ ↦ by
    let A : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) := (L : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) ^ i
    have hA : ∀ x, A x = L^[i] x := fun x ↦ by
      simp only [A, FunLike.coe_pow_eq_iterate, ContinuousLinearEquiv.coe_coe]
    refine ((isPiecewiseAffineOn_continuousAffineMap
      ((p : ℝ)⁻¹ • ContinuousAffineMap.id ℝ ℝ) univ).comp
      (hPf.comp (isPiecewiseAffineOn_continuousAffineMap A.toContinuousAffineMap K.space)
        fun x hx ↦ ?_) (mapsTo_univ _ _)).congr fun x _ ↦ by simp [hA]
    show A x ∈ K.space
    rw [hA]
    exact hK.iterate_mem i hx
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 hp.pos
  have hline : ∀ z ∈ S₀, ∀ t, Pm (inv (fl t z)) =
      ∑ i ∈ Finset.range p, (p : ℝ)⁻¹ * G (fl t (g^[i] z)) := fun z _ t ↦ by
    simp only [Pm, G, comp_apply, hflgi, hinvg]
  have hmono : ∀ z ∈ S₀, StrictMonoOn (fun t ↦ Pm (inv (fl t z))) (Icc (-δ₁) δ₁) := by
    intro z hz a ha b hb hab
    simp only [hline z hz]
    refine Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.2 hp.pos.ne') fun i _ ↦
      mul_lt_mul_of_pos_left ?_ (inv_pos.2 hp0)
    have hγ : MapsTo (fun t ↦ fl t (g^[i] z)) (Icc (-δ₁) δ₁) B := fun t ht ↦
      ⟨(t, g^[i] z), ⟨ht, hgS.iterate i hz⟩, rfl⟩
    exact strictMonoOn_of_risesWithinAt
      (hGc.comp (hc.continuous_flow.comp (Continuous.prodMk_left _))).continuousOn
      (fun t ht ↦ (RisesAlong.comp_isMIntegralCurve hc.contMDiff_field (hc.integralCurve _)
        (hGr _ (hγ ht))).mono (subset_univ _)) ha hb hab
  have hPF : ∀ z ∈ S₀, ∀ t ∈ Icc (-δ₁) δ₁, |Pm (inv (fl t z)) - t| ≤ ε := fun z hz t ht ↦ by
    have he : Pm (inv (fl t z)) - t =
        ∑ i ∈ Finset.range p, (p : ℝ)⁻¹ * (G (fl t (g^[i] z)) - t) := by
      simp only [hline z hz, mul_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
      rw [← mul_assoc, mul_inv_cancel₀ hp0.ne', one_mul]
    rw [he]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ ((p : ℝ)⁻¹ * ε) fun i _ ↦ ?_).trans ?_
    · rw [abs_mul, abs_of_pos (inv_pos.2 hp0)]
      refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 hp0).le
      have h1 := hGF _ ⟨(t, g^[i] z), ⟨ht, hgS.iterate i hz⟩, rfl⟩
      rwa [(hflow _ (hgS.iterate i hz) t ht).2.1] at h1
    · rw [Finset.card_range, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hp0.ne', one_mul]
  -- a symmetric subdivision on whose faces the mean is affine, and a generic height
  obtain ⟨L₀, -, haff⟩ := exists_eqOn_of_isSignFace hh.finite hPaff
  obtain ⟨K', hpoly', hsd, hsign, -⟩ :=
    hpoly.exists_invariant_subdivision L₀ (S := ∅) finite_empty
  have hspace := hsd.space_eq
  obtain ⟨c, ⟨hc0, hc1⟩, hcv⟩ :=
    ((Ioo_infinite (show (0 : ℝ) < δ₁ / 3 by positivity)).sdiff
      ((hpoly'.finite.biUnion fun s _ ↦ s.finite_toSet).image Pm)).nonempty
  set P : (Fin m → ℝ) → ℝ := fun x ↦ Pm x - c
  have hPv : ∀ x ∈ K.space, vertexMap K' P x = Pm x - c := fun x hx ↦ by
    obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 (hspace.symm ▸ hx)
    obtain ⟨y, hy⟩ := openFace_nonempty (K'.nonempty_of_mem_faces hs)
    obtain ⟨A, hA⟩ := haff y
      (hspace ▸ K'.convexHull_subset_space hs (openFace_subset_convexHull _ hy))
    have hA' : ∀ z ∈ convexHull ℝ (s : Set (Fin m → ℝ)), Pm z = A z := fun z hz ↦
      hA z (isSignFace_of_mem_openFace (fun ℓ hℓ ↦ hsign s hs ℓ hℓ) hy hz)
    rw [vertexMap_eq_affine hs hxs (g := A - ContinuousAffineMap.const ℝ _ c) fun v hv ↦ by
      simp [P, hA' v (subset_convexHull ℝ _ hv)], hA' x hxs]
    simp
  set O := {y | y ∈ Ω ∧ |F y| < δ₁}
  have hO : IsOpen O :=
    hc.smooth.continuousOn.abs.isOpen_inter_preimage hc.isOpen (isOpen_Iio (a := δ₁))
  obtain ⟨U, hU, hUeq⟩ := continuousOn_iff'.1 hh.continuousOn O hO
  set S := U ∩ {y | y ∈ K'.space ∧ vertexMap K' P y = 0}
  have hSmem : ∀ x, x ∈ S ↔ x ∈ K.space ∧ h x ∈ B ∧ Pm x = c := by
    intro x
    constructor
    · rintro ⟨hxU, hxK, hx0⟩
      rw [hspace] at hxK
      rw [hPv x hxK, sub_eq_zero] at hx0
      obtain ⟨hxO, -⟩ := hUeq.superset ⟨hxU, hxK⟩
      exact ⟨hxK, hmemB _ hxO.1 hxO.2.le, hx0⟩
    · rintro ⟨hxK, ⟨⟨t, z⟩, ⟨ht, hz⟩, htz⟩, hx0⟩
      have h1 := hPF z hz t ht
      rw [show inv (fl t z) = x from hinvh hxK htz, hx0] at h1
      refine ⟨(hUeq.subset ⟨show h x ∈ O from ?_, hxK⟩).1, hspace.symm ▸ hxK, ?_⟩
      · rw [← htz]
        refine ⟨(hflow z hz t ht).1, ?_⟩
        rw [(hflow z hz t ht).2.1, abs_lt]
        constructor <;> linarith [(abs_le.1 h1).1, (abs_le.1 h1).2]
      · rw [hPv x hxK, hx0, sub_self]
  have hSc : IsCompact S := by
    refine hh.isCompact_space.of_isClosed_subset ?_ fun x hx ↦ ((hSmem x).1 hx).1
    rw [show S = (K.space ∩ h ⁻¹' B) ∩ (K.space ∩ Pm ⁻¹' {c}) from Set.ext fun x ↦
      (hSmem x).trans ⟨fun ⟨a, b, d⟩ ↦ ⟨⟨a, b⟩, a, d⟩, fun ⟨⟨a, b⟩, _, d⟩ ↦ ⟨a, b, d⟩⟩]
    exact (hh.continuousOn.preimage_isClosed_of_isClosed hh.isCompact_space.isClosed
      hB.isClosed).inter (hPaff.1.preimage_isClosed_of_isClosed hh.isCompact_space.isClosed
        isClosed_singleton)
  have hSL : MapsTo L S S := fun x hx ↦ by
    obtain ⟨hxK, ⟨⟨t, z⟩, ⟨ht, hz⟩, htz⟩, hx0⟩ := (hSmem x).1 hx
    exact (hSmem _).2 ⟨hK.mapsTo hxK, ⟨(t, g z), ⟨ht, hgS hz⟩,
      by rw [hK.comm x hxK, ← htz]; exact hflg t z⟩, by rw [hPL, hx0]⟩
  -- the graph over the level
  have hSB : ∀ x : S, h x ∈ B := fun x ↦ ((hSmem _).1 x.2).2.1
  let ρ : S → S₀ := fun x ↦ ⟨r (h x), hrS _ (hBΩ (hSB x))⟩
  have hρ : Continuous ρ := Continuous.subtype_mk
    ((hc.contMDiffOn_projection.continuousOn.comp
      (hh.continuousOn.mono fun x hx ↦ ((hSmem x).1 hx).1)
      fun x hx ↦ hBΩ ((hSmem x).1 hx).2.1).domRestrict) _
  have hρinj : Injective ρ := fun a b e ↦ by
    obtain ⟨haK, ⟨⟨s, z⟩, ⟨hs, hz⟩, hsz⟩, ha0⟩ := (hSmem _).1 a.2
    obtain ⟨hbK, ⟨⟨t, w⟩, ⟨ht, hw⟩, htw⟩, hb0⟩ := (hSmem _).1 b.2
    have he : r (h a) = r (h b) := congrArg Subtype.val e
    rw [← hsz, ← htw, (hflow z hz s hs).2.2, (hflow w hw t ht).2.2] at he
    subst he
    have h1 : inv (fl s z) = a := hinvh haK hsz
    have h2 : inv (fl t z) = b := hinvh hbK htw
    obtain rfl : s = t := (hmono z hz).injOn hs ht (by simp only [h1, h2, ha0, hb0])
    exact Subtype.ext (h1.symm.trans h2)
  have hρsurj : Surjective ρ := fun z ↦ by
    have h1 := (abs_le.1 (hPF z z.2 (-δ₁) (left_mem_Icc.2 (by linarith)))).2
    have h2 := (abs_le.1 (hPF z z.2 δ₁ (right_mem_Icc.2 (by linarith)))).1
    obtain ⟨t, ht, htc⟩ := intermediate_value_Icc (show -δ₁ ≤ δ₁ by linarith)
      (f := fun t ↦ Pm (inv (fl t z))) ((hPaff.1.comp_continuous (hinvc.comp
        (hc.continuous_flow.comp (Continuous.prodMk_left _))) fun t ↦ (hinv _).1).continuousOn)
      (show c ∈ Icc _ _ from ⟨by linarith, by linarith⟩)
    obtain ⟨h3, h4⟩ := hinv (fl t z)
    refine ⟨⟨_, (hSmem _).2 ⟨h3, by rw [h4]; exact ⟨(t, z), ⟨ht, z.2⟩, rfl⟩, htc⟩⟩, ?_⟩
    exact Subtype.ext (by simp only [ρ, h4]; exact (hflow z z.2 t ht).2.2)
  have := isCompact_iff_compactSpace.1 hSc
  let e : S₀ ≃ₜ S :=
    (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective ρ ⟨hρinj, hρsurj⟩) hρ).symm
  have hre : ∀ z, r (h (e z)) = z := fun z ↦
    congrArg Subtype.val ((Equiv.ofBijective ρ ⟨hρinj, hρsurj⟩).apply_symm_apply z)
  have hge : ∀ x y : S₀, g x = y → g (h (e x)) = h (e y) := fun x y hxy ↦ by
    have hxK := ((hSmem _).1 (e x).2).1
    have h1 : (⟨L (e x), hSL (e x).2⟩ : S) = e y := by
      refine hρinj (Subtype.ext ?_)
      show r (h (L (e x))) = r (h (e y))
      rw [hre y, hK.comm _ hxK, ← hxy]
      show fl (-F (g (h (e x)))) (g (h (e x))) = g x
      rw [hFg _ (hΩW (hBΩ (hSB (e x)))).1, hflg]
      exact congrArg g (hre x)
    rw [← hK.comm _ hxK]
    exact congrArg (fun z : S ↦ h z) h1
  -- the shift along the flow lines onto the graph
  let τ : S₀ → ℝ := fun z ↦ F (h (e z))
  have hτ : ∀ z, h (e z) = fl (τ z) z := fun z ↦
    (hc.flow_projection _).symm.trans (congrArg (fl (τ z)) (hre z))
  have hτB : ∀ z, |τ z| < δ₁ := fun z ↦ by
    obtain ⟨hxK, ⟨⟨t, w⟩, ⟨ht, hw⟩, htw⟩, hx0⟩ := (hSmem _).1 (e z).2
    have h1 := hPF w hw t ht
    rw [show inv (fl t w) = e z from hinvh hxK htw, hx0] at h1
    simp only [τ, ← htw, (hflow w hw t ht).2.1, abs_lt]
    constructor <;> linarith [(abs_le.1 h1).1, (abs_le.1 h1).2]
  have hτg : ∀ x y : S₀, g x = y → τ y = τ x := fun x y hxy ↦ by
    show F (h (e y)) = F (h (e x))
    rw [← hge x y hxy]
    exact hFg _ (hΩW (hBΩ (hSB (e x)))).1
  have hτc : Continuous τ := hc.smooth.continuousOn.comp_continuous
    (hh.continuousOn.comp_continuous (continuous_subtype_val.comp e.continuous)
      fun z ↦ ((hSmem _).1 (e z).2).1) fun z ↦ hBΩ (hSB (e z))
  let v : M → ℝ := fun y ↦
    if hy : y ∈ Ω then τ ⟨r y, hrS y hy⟩ * max 0 (1 - |F y| / δ₁) else 0
  have hvB : ∀ y, y ∉ B → v y = 0 := fun y hy ↦ by
    by_cases hyΩ : y ∈ Ω
    · have : δ₁ < |F y| := not_le.1 fun h' ↦ hy (hmemB y hyΩ h')
      simp only [v, dif_pos hyΩ]
      rw [max_eq_left (sub_nonpos.2 ((one_le_div hδ₁).2 this.le)), mul_zero]
    · exact dif_neg hyΩ
  have hvc : Continuous v := continuous_iff_continuousAt.2 fun y ↦ by
    by_cases hy : y ∈ B
    · refine ContinuousOn.continuousAt ?_ (hc.isOpen.mem_nhds (hBΩ hy))
      rw [continuousOn_iff_continuous_domRestrict]
      have hcont : Continuous fun z : Ω ↦ τ ⟨r z, hrS z z.2⟩ * max 0 (1 - |F z| / δ₁) :=
        (hτc.comp (hc.contMDiffOn_projection.continuousOn.domRestrict.subtype_mk
          fun z ↦ hrS z.1 z.2)).mul (continuous_const.max (continuous_const.sub
            (hc.smooth.continuousOn.domRestrict.abs.div_const δ₁)))
      exact hcont.congr fun z ↦ by simp [v]
    · exact (continuousAt_const (y := (0 : ℝ))).congr (eventually_of_mem
        (hB.isClosed.isOpen_compl.mem_nhds hy) fun z hz ↦ (hvB z hz).symm)
  let σ : M → M := fun y ↦ fl (v y) y
  have hσc : Continuous σ := hc.continuous_flow.comp (hvc.prodMk continuous_id)
  let θ : S₀ → ℝ → ℝ := fun z t ↦ t + τ z * (1 - |t| / δ₁)
  have hθ : ∀ z, ∀ t ∈ Icc (-δ₁) δ₁, θ z t ∈ Icc (-δ₁) δ₁ := fun z t ht ↦ by
    have hs : 0 ≤ 1 - |t| / δ₁ := sub_nonneg.2 ((div_le_one hδ₁).2 (abs_le.2 ht))
    refine abs_le.1 ((abs_add_le _ _).trans ?_)
    rw [abs_mul, abs_of_nonneg hs]
    have := mul_le_mul_of_nonneg_right (hτB z).le hs
    have : δ₁ * (1 - |t| / δ₁) = δ₁ - |t| := by field_simp
    linarith
  have hσf : ∀ z : S₀, ∀ t ∈ Icc (-δ₁) δ₁, σ (fl t z) = fl (θ z t) z := fun z t ht ↦ by
    obtain ⟨h1, h2, h3⟩ := hflow z z.2 t ht
    have : v (fl t z) = τ z * (1 - |t| / δ₁) := by
      simp only [v, dif_pos h1, h2]
      rw [max_eq_right (sub_nonneg.2 ((div_le_one hδ₁).2 (abs_le.2 ht)))]
      exact congrArg (fun w ↦ τ w * _) (Subtype.ext h3)
    show fl (v (fl t z)) (fl t z) = _
    rw [this, ← hc.add, add_comm]
  have hout : ∀ y ∉ B, σ y = y := fun y hy ↦ by simp [σ, hvB y hy, hc.zero]
  have hin : ∀ y ∈ B, σ y ∈ B := by
    rintro _ ⟨⟨t, z⟩, ⟨ht, hz⟩, rfl⟩
    rw [hσf ⟨z, hz⟩ t ht]
    exact ⟨(θ ⟨z, hz⟩ t, z), ⟨hθ _ _ ht, hz⟩, rfl⟩
  have hσinj : Injective σ := fun a b hab ↦ by
    by_cases ha : a ∈ B
    · by_cases hb : b ∈ B
      · obtain ⟨⟨s, z⟩, ⟨hs, hz⟩, rfl⟩ := ha
        obtain ⟨⟨t, w⟩, ⟨ht, hw⟩, rfl⟩ := hb
        rw [hσf ⟨z, hz⟩ s hs, hσf ⟨w, hw⟩ t ht] at hab
        obtain ⟨-, hF₁, hr₁⟩ := hflow z hz _ (hθ ⟨z, hz⟩ _ hs)
        obtain ⟨-, hF₂, hr₂⟩ := hflow w hw _ (hθ ⟨w, hw⟩ _ ht)
        obtain rfl : z = w := hr₁.symm.trans ((congrArg r hab).trans hr₂)
        have h1 : θ ⟨z, hz⟩ s = θ ⟨z, hz⟩ t := hF₁.symm.trans ((congrArg F hab).trans hF₂)
        have h2 : (s - t) * δ₁ = τ ⟨z, hz⟩ * (|s| - |t|) := by
          simp only [θ] at h1
          field_simp at h1
          linarith
        have h3 := congrArg abs h2
        rw [abs_mul, abs_mul, abs_of_pos hδ₁] at h3
        by_contra hne
        have hst : 0 < |s - t| := abs_pos.2 (sub_ne_zero.2 fun h' ↦ hne (by rw [h']))
        have := mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub s t)
          (abs_nonneg (τ ⟨z, hz⟩))
        have := mul_lt_mul_of_pos_right (hτB ⟨z, hz⟩) hst
        linarith
      · exact absurd ((hout b hb) ▸ hab ▸ hin a ha) hb
    · by_cases hb : b ∈ B
      · exact absurd ((hout a ha) ▸ hab.symm ▸ hin b hb) ha
      · rwa [hout a ha, hout b hb] at hab
  have hσsurj : Surjective σ := fun y ↦ by
    by_cases hy : y ∈ B
    · obtain ⟨⟨t, z⟩, ⟨ht, hz⟩, rfl⟩ := hy
      obtain ⟨s, hs, hst⟩ := intermediate_value_Icc (show -δ₁ ≤ δ₁ by linarith)
        (f := θ ⟨z, hz⟩) (by fun_prop) (show t ∈ Icc _ _ by
          simpa [θ, abs_of_pos hδ₁, hδ₁.ne'] using ht)
      exact ⟨fl s z, (hσf ⟨z, hz⟩ s hs).trans (by rw [hst])⟩
    · exact ⟨y, hout y hy⟩
  have hσg : ∀ y, σ (g y) = g (σ y) := fun y ↦ by
    have hv : v (g y) = v y := by
      by_cases hy : y ∈ Ω
      · simp only [v, dif_pos hy, dif_pos (hΩg hy), hFg _ (hΩW hy).1]
        congr 1
        exact hτg _ _ (by simp only [r, collarProjection, hFg _ (hΩW hy).1, hflg])
      · rw [hvB y fun h' ↦ hy (hBΩ h'), hvB]
        intro h'
        have := hΩg.iterate (p - 1) (hBΩ h')
        rw [← iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hp.one_lt.le, hper]
          at this
        exact hy this
    show fl (v (g y)) (g y) = _
    rw [hv, hflg]
  let σ' : M ≃ₜ M :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective σ ⟨hσinj, hσsurj⟩) hσc
  refine ⟨m, K', L, σ'.trans (Φ.trans (Homeomorph.setCongr hspace.symm)), P, S,
    ⟨hpoly', fun v hv ↦ by simp only [P, hPL], fun s hs v hv h0 ↦ hcv
      ⟨v, mem_biUnion hs hv, sub_eq_zero.1 h0⟩, ⟨U, hU, rfl⟩, hSc,
      hpoly'.image_eq_of_mapsTo hSL⟩,
    fun x ↦ ((congrArg inv (hσg x)).trans (hinvg 1 (σ x))).symm, ?_⟩
  have hσS : ∀ z : S₀, inv (σ z) = e z := fun z ↦ by
    have h1 := hσf z 0 ⟨by linarith, hδ₁.le⟩
    rw [hc.zero] at h1
    simp only [θ, abs_zero, zero_div, sub_zero, mul_one, zero_add, ← hτ] at h1
    exact hinvh ((hSmem _).1 (e z).2).1 h1
  refine subset_antisymm (image_subset_iff.2 fun z hz ↦ ?_) fun x hx ↦ ?_
  · show inv (σ z) ∈ S
    exact hσS ⟨z, hz⟩ ▸ (e ⟨z, hz⟩).2
  · obtain ⟨z, hz⟩ := e.surjective ⟨x, hx⟩
    exact ⟨z, z.2, (hσS z).trans (congrArg Subtype.val hz)⟩

end SmithConjecture
