/-
The two decompositions given by a surgery on a circle.
-/
import Canon.Bordism.SurgerySemisimple
import Canon.Bordism.StablyDiffeomorphic.Proofs.SumPuncture
import Canon.Bordism.StablyDiffeomorphic.Proofs.SurgeryMap
import Canon.Lemmas.Bordism.StableInvariance.TorusCollar
import Canon.Lemmas.HandleCalculus.CircleSurgery

/-!
# A common piece of a bordism and of its surgery on a circle

A bordism is a thickened circle followed by some bordism `W'`, and a puncture of its surgery on a
circle, for instance of its sum with `S² × S²`, is a punctured `S² × D²` followed by the same `W'`.

## Main results

* `BordismB.HandleCalculus.IsCircleSurgery.exists_surgeryPieces`.
* `BordismB.IsSphereProductSum.exists_surgeryPieces`.
-/

open Set Function Filter Topology Metric Module Manifold.CircleSurgery
open scoped Manifold ContDiff

noncomputable section

namespace BordismB

variable {N : ClosedOrientedManifold 3}

/-- **The two decompositions of a surgery.**  The bordism `W` is a thickened circle followed by a
bordism, and a puncture of the surgered `W₁` is a punctured `S² × D²` followed by the same
bordism. -/
theorem HandleCalculus.IsCircleSurgery.exists_surgeryPieces
    {W W₁ : BordismB (ClosedOrientedManifold.empty 3) N} (hs : HandleCalculus.IsCircleSurgery W W₁)
    (Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ((𝓡 2).prod (𝓡 2)) (EuclideanSpace ℝ
        (Fin 4)) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2)) ∞)
    (hΦs : Φ.source = univ) (hΦo : (Manifold.Orientation.euclidean 4).Preserves
      ((Manifold.sphereOrientation 2).prod (Manifold.Orientation.euclidean 2)) Φ)
    (hΦr : ∀ v, ‖(Φ v).2‖ < 1 / 2) :
    ∃ (T : BordismB (ClosedOrientedManifold.empty 3) SphereCircle.manifold) (ι : T.carrier →
        EuclideanSpace ℝ (Fin 3) × Circle)
      (P : BordismB (ClosedOrientedManifold.sphere 3) SphereCircle.manifold) (ι' : P.carrier →
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2))
      (Wc : BordismB SphereCircle.manifold N) (V : BordismB (ClosedOrientedManifold.sphere 3) N)
      (c : EuclideanSpace ℝ (Fin 4) → W₁.carrier),
      IsThickenedCircle T SphereCircle.prod ι ∧ IsPuncturedSphereDisc P SphereCircle.prod ι' Φ ∧
      (Hom.mk T).comp (Hom.mk Wc) = Hom.mk W ∧ W₁.IsPuncture c V ∧
      (Hom.mk P).comp (Hom.mk Wc) = Hom.mk V := by
  obtain ⟨FT, FP, h, ⟨hTd, hTi, hTo⟩, ⟨hPd, hPi, hPo⟩, hh, hhi, hhr, hswap, -, hhout⟩ := hs
  have hTe : IsOpenEmbedding FT := IsOpenEmbedding.of_continuous_injective_isOpenMap
    hTd.contMDiff.continuous hTi hTd.isOpenMap
  have hPe : IsOpenEmbedding FP := IsOpenEmbedding.of_continuous_injective_isOpenMap
    hPd.contMDiff.continuous hPi hPd.isOpenMap
  have hbT : ∀ p, FT p ∉ (𝓡∂ 4).boundary W.carrier := fun p hp =>
    (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1
      (((hTd p).isInteriorPoint_iff (by simp)).1 BoundarylessManifold.isInteriorPoint) hp
  have hbP : ∀ p, FP p ∉ (𝓡∂ 4).boundary W₁.carrier := fun p hp =>
    (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1
      (((hPd p).isInteriorPoint_iff (by simp)).1 BoundarylessManifold.isInteriorPoint) hp
  let C : Set W.carrier := FT '' {p | p.1 = 0}
  have hC : IsClosed C := by
    have : {p : EuclideanSpace ℝ (Fin 3) × Circle | p.1 = 0} = ({0} : Set (EuclideanSpace ℝ
        (Fin 3))) ×ˢ (univ : Set Circle) := by
      ext p; simp
    refine IsCompact.isClosed ?_
    show IsCompact (FT '' _)
    rw [this]
    exact (isCompact_singleton.prod isCompact_univ).image hTd.contMDiff.continuous
  have hCmem : ∀ p, FT p ∈ C ↔ p.1 = 0 := fun p => by
    simp [C, hTi.mem_set_image]
  -- the two levels
  let fT : EuclideanSpace ℝ (Fin 3) × Circle → ℝ := fun p => min (‖p.1‖ - 1) 1
  let fP : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2) → ℝ := fun q =>
      min (‖q.2‖ - 1) 1
  let gT : W.carrier → ℝ := Function.extend FT fT fun _ => 1
  let gP : W₁.carrier → ℝ := Function.extend FP fP fun _ => 1
  have hgT : ∀ p, gT (FT p) = min (‖p.1‖ - 1) 1 := fun p => hTi.extend_apply _ _ p
  have hgP : ∀ q, gP (FP q) = min (‖q.2‖ - 1) 1 := fun q => hPi.extend_apply _ _ q
  let KT : Set W.carrier := FT '' (closedBall 0 2 ×ˢ univ)
  let KP : Set W₁.carrier := FP '' (univ ×ˢ closedBall 0 2)
  have hfT : ∀ p ∉ (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2 ×ˢ (univ : Set Circle)), fT p = 1 :=
      fun p hp => by
    simp only [mem_prod, mem_univ, and_true, mem_closedBall_zero_iff, not_le] at hp
    exact min_eq_right (by linarith)
  have hfP : ∀ q ∉ ((univ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ×ˢ closedBall
      (0 : EuclideanSpace ℝ (Fin 2)) 2), fP q = 1 := fun q hq => by
    simp only [mem_prod, mem_univ, true_and, mem_closedBall_zero_iff, not_le] at hq
    exact min_eq_right (by linarith)
  have hgTc : Continuous gT := hTe.continuous_extend_const
    (by fun_prop) ((isCompact_closedBall 0 2).prod isCompact_univ) hfT
  have hgPc : Continuous gP := hPe.continuous_extend_const
    (by fun_prop) (isCompact_univ.prod (isCompact_closedBall 0 2)) hfP
  have hgT1 : ∀ x ∉ KT, gT x = 1 := fun x hx => by
    by_cases hr : x ∈ range FT
    · obtain ⟨p, rfl⟩ := hr
      exact (hgT p).trans (hfT p fun hp => hx ⟨p, hp, rfl⟩)
    · exact Function.extend_apply' _ _ _ hr
  have hgP1 : ∀ x ∉ KP, gP x = 1 := fun x hx => by
    by_cases hr : x ∈ range FP
    · obtain ⟨p, rfl⟩ := hr
      exact (hgP p).trans (hfP p fun hp => hx ⟨p, hp, rfl⟩)
    · exact Function.extend_apply' _ _ _ hr
  have hmin : ∀ {a : ℝ}, |min (a - 1) 1| < 1 / 2 → |a - 1| < 1 / 2 := fun {a} ha => by
    rcases le_total (a - 1) 1 with h1 | h1
    · rwa [min_eq_left h1] at ha
    · rw [min_eq_right h1] at ha
      norm_num at ha
  have hlt : ∀ {q : ℝ × SphereCircle.manifold.carrier}, |q.1| < 1 / 2 → -1 < q.1 :=
    fun hq => by linarith [(abs_lt.1 hq).1]
  have hnz : ∀ {q : ℝ × SphereCircle.manifold.carrier}, |q.1| < 1 / 2 → (torusCollar q).1 ≠ 0 :=
    fun {q} hq e => by
      have := Manifold.norm_radial (p := (q.1, (SphereCircle.prod q.2).1)) (hlt hq)
      rw [show Manifold.radial (q.1, (SphereCircle.prod q.2).1) = (torusCollar q).1 from rfl, e,
        norm_zero] at this
      linarith [hlt hq]
  let βT : ℝ × SphereCircle.manifold.carrier → W.carrier := FT ∘ torusCollar
  have hβTd : ∀ q : ℝ × SphereCircle.manifold.carrier, |q.1| < 1 / 2 →
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡∂ 4) ∞ βT q := fun q hq =>
    IsLocalDiffeomorphAt.comp _ _ (isLocalDiffeomorphAt_torusCollar (hlt hq)) (hTd _)
  have hβTo : ∀ q : ℝ × SphereCircle.manifold.carrier, |q.1| < 1 / 2 →
      (Manifold.lineOrientation.prod SphereCircle.manifold.orientation).PreservesAt W.orientation
        βT q :=
    fun q hq => Manifold.Orientation.PreservesAt.comp (hTo _)
      (preservesAt_torusCollar (hlt hq)) ((hTd _).contMDiffAt.mdifferentiableAt (by simp))
      ((isLocalDiffeomorphAt_torusCollar (hlt hq)).contMDiffAt.mdifferentiableAt (by simp))
  -- cut `W`
  obtain ⟨εT, hεT, havT⟩ := exists_collar_avoid W
    W.isLocalDiffeomorph_outCollar.contMDiff.continuous (fun y => outEnd_mem_boundary W y)
    (((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2).prod (isCompact_univ
        (X := Circle))).image
      hTd.contMDiff.continuous).isClosed (fun x ⟨p, _, hp⟩ => hp ▸ hbT p)
  obtain ⟨T, Wc, jT, jc, hTW, hjT, hjc, hrT, hrc, hTout, hcin, -, hcout⟩ :=
    exists_cut (L := SphereCircle.manifold) W βT gT (δ := 1 / 2) (by norm_num) hgTc hβTd
      (fun p hp q hq e => injOn_torusCollar (hlt hp) (hlt hq) (hTi e)) hβTo
      (fun q hq => by
        show gT (FT (torusCollar q)) = q.1
        rw [hgT, show (torusCollar q).1 = Manifold.radial (q.1, (SphereCircle.prod q.2).1) from rfl,
          Manifold.norm_radial (hlt hq), add_sub_cancel_left,
          min_eq_left (by linarith [(abs_lt.1 hq).2])])
      (fun x hx => by
        obtain ⟨p, -, rfl⟩ : x ∈ KT := by
          by_contra h'
          rw [hgT1 x h'] at hx
          norm_num at hx
        rw [hgT] at hx
        have hp0 : p.1 ≠ 0 := fun e => by
          have := hmin hx
          rw [e, norm_zero] at this
          norm_num at this
        obtain ⟨y, hy⟩ := exists_torusCollar_eq hp0
        exact ⟨(‖p.1‖ - 1, y), hmin hx, congrArg FT hy⟩)
      ⟨1, one_pos, fun p => isEmptyElim p.2⟩
      ⟨εT, hεT, fun p hp => by rw [hgT1 _ (havT p hp)]; norm_num⟩
  have hrange : range jT = FT '' (closedBall 0 1 ×ˢ univ) := by
    rw [hrT]
    ext x
    refine ⟨fun (hx : gT x ≤ 0) => ?_, ?_⟩
    · obtain ⟨p, -, rfl⟩ : x ∈ KT := by
        by_contra h'
        rw [hgT1 x h'] at hx
        norm_num at hx
      rw [hgT] at hx
      refine ⟨p, ⟨mem_closedBall_zero_iff.2 ?_, mem_univ _⟩, rfl⟩
      rcases min_le_iff.1 hx with h1 | h1 <;> linarith
    · rintro ⟨p, ⟨hp, -⟩, rfl⟩
      rw [mem_closedBall_zero_iff] at hp
      show gT (FT p) ≤ 0
      rw [hgT]
      exact min_le_of_left_le (by linarith)
  let ι : T.carrier → EuclideanSpace ℝ (Fin 3) × Circle := fun t => invFun FT (jT t)
  have hι : FT ∘ ι = jT := funext fun t => invFun_eq (by
    obtain ⟨p, -, hp⟩ := hrange.subset ⟨t, rfl⟩
    exact ⟨p, hp⟩)
  have hT : IsThickenedCircle T SphereCircle.prod ι := by
    refine ⟨IsDomain.lift (F := FT) (by rwa [hι]) hTi hTd hTo, ?_, fun y => hTi ?_⟩
    · have := hrange
      rw [← hι, range_comp] at this
      exact hTi.image_injective this
    · rw [show FT (ι (T.outEnd y)) = jT (T.outEnd y) from congrFun hι _, hTout]
      exact congrArg FT (torusCollar_zero y)
  -- puncture `W₁` inside the tube of the sphere
  let c : EuclideanSpace ℝ (Fin 4) → W₁.carrier := FP ∘ Φ
  have hΦd : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ((𝓡 2).prod (𝓡 2)) ∞ Φ := fun v =>
    ⟨Φ, hΦs.symm ▸ mem_univ v, fun _ _ => rfl⟩
  have hΦi : Injective Φ := fun v w e => Φ.toPartialEquiv.injOn
    (hΦs.symm ▸ mem_univ v) (hΦs.symm ▸ mem_univ w) e
  have hc : W₁.IsBall c :=
    ⟨fun v => IsLocalDiffeomorphAt.comp _ _ (hΦd v) (hPd _), hPi.comp hΦi, fun v =>
      Manifold.Orientation.PreservesAt.comp (hPo _) (hΦo v)
        ((hPd _).contMDiffAt.mdifferentiableAt (by simp))
        ((hΦd v).contMDiffAt.mdifferentiableAt (by simp))⟩
  obtain ⟨V, hV⟩ := exists_isPuncture (by norm_num) hc
  obtain ⟨-, jV, hjV, hrV, hVin, hVout⟩ := hV
  have hcball : ∀ {x}, x ∈ c '' closedBall 0 1 → gP x < -1 / 2 := by
    rintro _ ⟨v, -, rfl⟩
    show gP (FP (Φ v)) < -1 / 2
    rw [hgP]
    exact min_lt_iff.2 (Or.inl (by linarith [hΦr v]))
  have hopen : ∀ {x}, -1 / 2 ≤ gP x → range jV ∈ 𝓝 x := fun {x} hx => by
    refine mem_of_superset (((isCompact_closedBall 0 1).image
      hc.1.contMDiff.continuous).isClosed.isOpen_compl.mem_nhds fun h' =>
        absurd (hcball h') (not_lt.2 hx)) ?_
    rw [hrV]
    exact compl_subset_compl.2 (image_mono ball_subset_closedBall)
  have : Nonempty V.carrier :=
    ⟨V.inEnd (ClosedOrientedManifold.nonempty_sphere_carrier 3).some⟩
  let βP : ℝ × SphereCircle.manifold.carrier → W₁.carrier := h ∘ βT
  have hβC : ∀ {q : ℝ × SphereCircle.manifold.carrier}, |q.1| < 1 / 2 → βT q ∉ C :=
    fun hq e => hnz hq ((hCmem _).1 e)
  have hβPeq : ∀ q : ℝ × SphereCircle.manifold.carrier, |q.1| < 1 / 2 → βP q =
      FP ((SphereCircle.prod q.2).1, (1 + q.1) • circleVector (SphereCircle.prod q.2).2) := by
    intro q hq
    show h (FT ((torusCollar q).1, (torusCollar q).2)) = _
    rw [hswap _ (hnz hq)]
    congr 1
    have hn : ‖(torusCollar q).1‖ = 1 + q.1 := Manifold.norm_radial (hlt hq)
    refine Prod.ext (Subtype.ext ?_) (by rw [hn]; rfl)
    rw [Schoenflies.coe_sphereRetraction (hnz hq), hn]
    show (1 + q.1)⁻¹ • Manifold.radial (q.1, (SphereCircle.prod q.2).1) = _
    rw [Manifold.radial, smul_smul, inv_mul_cancel₀ (by linarith [hlt hq]), one_smul]
  have hgβ : ∀ q : ℝ × SphereCircle.manifold.carrier, |q.1| < 1 / 2 → gP (βP q) = q.1 :=
      fun q hq => by
    rw [hβPeq q hq, hgP, norm_smul, norm_circleVector, mul_one,
      Real.norm_of_nonneg (by linarith [hlt hq]), add_sub_cancel_left,
      min_eq_left (by linarith [(abs_lt.1 hq).2])]
  have hβn : ∀ {q : ℝ × SphereCircle.manifold.carrier}, |q.1| < 1 / 2 → range jV ∈ 𝓝 (βP q) :=
    fun {q} hq => hopen (by rw [hgβ q hq]; linarith [(abs_lt.1 hq).1])
  let βV : ℝ × SphereCircle.manifold.carrier → V.carrier := fun q => invFun jV (βP q)
  have hβV : ∀ {q : ℝ × SphereCircle.manifold.carrier}, |q.1| < 1 / 2 → jV (βV q) = βP q :=
    fun hq => invFun_eq (mem_of_mem_nhds (hβn hq) : _ ∈ range jV)
  have hband : IsOpen {q : ℝ × SphereCircle.manifold.carrier | |q.1| < 1 / 2} :=
    isOpen_lt (continuous_abs.comp continuous_fst) continuous_const
  have hβPd : ∀ q : ℝ × SphereCircle.manifold.carrier, |q.1| < 1 / 2 →
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡∂ 4) ∞ βP q := fun q hq =>
    IsLocalDiffeomorphAt.comp _ _ (hβTd q hq) (hh _ (hβC hq)).1
  have hjVd : ∀ {q : ℝ × SphereCircle.manifold.carrier}, |q.1| < 1 / 2 →
      IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ jV (βV q) := fun {q} hq =>
    hjV.isLocalDiffeomorphAt (by rw [hβV hq]; exact hβn hq)
  have hβVd : ∀ q : ℝ × SphereCircle.manifold.carrier, |q.1| < 1 / 2 →
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡∂ 4) ∞ βV q := fun q hq => by
    have h1 := Manifold.invFun_eventuallyEq_localInverse (hjVd hq) hjV.1
    rw [hβV hq] at h1
    refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      (f := (hjVd hq).localInverse ∘ βP) (IsLocalDiffeomorphAt.comp _ _ (hβPd q hq) ?_) ?_
    · have h2 := (hjVd hq).localInverse_isLocalDiffeomorphAt
      rwa [hβV hq] at h2
    · exact ((hβPd q hq).contMDiffAt.continuousAt.eventually h1).mono fun z hz => hz.symm
  obtain ⟨εi, hεi, havi⟩ := exists_collar_mapsTo V
    V.isLocalDiffeomorph_inCollar.contMDiff.continuous
    (O := jV ⁻¹' {x | gP x < -1 / 2}) ((isOpen_lt hgPc continuous_const).preimage
      hjV.2.1.continuous) fun z => hcball ⟨z.1, sphere_subset_closedBall z.2, (hVin z).symm⟩
  obtain ⟨εo, hεo, havo⟩ := exists_collar_mapsTo V
    V.isLocalDiffeomorph_outCollar.contMDiff.continuous (O := jV ⁻¹' KPᶜ)
    (((isCompact_univ.prod (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2)).image
      hPd.contMDiff.continuous).isClosed.isOpen_compl.preimage hjV.2.1.continuous)
    fun y ⟨p, _, hp⟩ => hbP p ((hp.trans (hVout y)) ▸ outEnd_mem_boundary W₁ y)
  obtain ⟨P, Wc', jP, jc', hPV, hjP, hjc', hrP, hrc', hPout, hcin', hPin, hcout'⟩ :=
    exists_cut (L := SphereCircle.manifold) V βV (gP ∘ jV) (δ := 1 / 2) (by norm_num)
      (hgPc.comp hjV.2.1.continuous) hβVd
      (fun p hp q hq e => by
        have e' := congrArg jV e
        rw [hβV hp, hβV hq] at e'
        exact injOn_torusCollar (hlt hp) (hlt hq) (hTi (hhi (hβC hp) (hβC hq) e')))
      (fun q hq => by
        refine Manifold.Orientation.PreservesAt.of_comp_left (hjV.2.2.2 _) ?_
          (hjV.2.1.mdifferentiableAt (by simp))
          ((hβVd q hq).contMDiffAt.mdifferentiableAt (by simp))
        refine (Manifold.Orientation.PreservesAt.comp (hh _ (hβC hq)).2 (hβTo q hq)
          ((hh _ (hβC hq)).1.contMDiffAt.mdifferentiableAt (by simp))
          ((hβTd q hq).contMDiffAt.mdifferentiableAt (by simp))).congr_of_eventuallyEq ?_
        filter_upwards [hband.mem_nhds hq] with z hz
        exact (hβV hz).symm)
      (fun q hq => by
        show gP (jV (βV q)) = q.1
        rw [hβV hq, hgβ q hq])
      (fun x (hx : |gP (jV x)| < 1 / 2) => by
        obtain ⟨p, -, hp⟩ : jV x ∈ KP := by
          by_contra h'
          rw [hgP1 _ h'] at hx
          norm_num at hx
        rw [← hp, hgP] at hx
        have hn := hmin hx
        have hw : p.2 ≠ 0 := fun e => by rw [e, norm_zero] at hn; norm_num at hn
        have hw' : Complex.orthonormalBasisOneI.repr.symm p.2 ≠ 0 := fun e =>
          hw (Complex.orthonormalBasisOneI.repr.symm.injective (e.trans (map_zero _).symm))
        refine ⟨(‖p.2‖ - 1, SphereCircle.prod.symm
          (p.1, PlanarDomain.dir (Complex.orthonormalBasisOneI.repr.symm p.2))), hn, hjV.1 ?_⟩
        rw [hβV (q := (‖p.2‖ - 1, _)) hn, hβPeq _ hn, ← hp]
        simp only [Diffeomorph.apply_symm_apply, add_sub_cancel, circleVector,
          PlanarDomain.coe_dir hw', LinearIsometryEquiv.norm_map]
        congr 2
        rw [div_eq_inv_mul, ← Complex.ofReal_inv, ← Complex.real_smul, map_smul,
          LinearIsometryEquiv.apply_symm_apply, smul_smul,
          mul_inv_cancel₀ (norm_ne_zero_iff.2 hw), one_smul])
      ⟨εi, hεi, fun p hp => by
        have : gP (jV (V.inCollar p)) < -1 / 2 := havi p hp
        show gP (jV (V.inCollar p)) ≤ _
        linarith⟩
      ⟨εo, hεo, fun p hp => by
        show 1 / 2 ≤ gP (jV (V.outCollar p))
        rw [hgP1 _ (havo p hp)]
        norm_num⟩
  have hK2 : IsDomain W₁.orientation Wc' (jV ∘ jc') :=
    hjc'.comp_left hjV.1 hjV.2.1 hjV.2.2.1 hjV.2.2.2
  have hP' : IsDomain W₁.orientation P (jV ∘ jP) :=
    hjP.comp_left hjV.1 hjV.2.1 hjV.2.2.1 hjV.2.2.2
  have hrP' : range (jV ∘ jP) = FP '' ((univ ×ˢ closedBall 0 1) \ Φ '' ball 0 1) := by
    rw [range_comp, hrP]
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨x, (hx : gP (jV x) ≤ 0), rfl⟩
      obtain ⟨p, -, hp⟩ : jV x ∈ KP := by
        by_contra h'
        rw [hgP1 _ h'] at hx
        norm_num at hx
      refine ⟨p, ⟨⟨mem_univ _, mem_closedBall_zero_iff.2 ?_⟩, ?_⟩, hp⟩
      · rw [← hp, hgP] at hx
        rcases min_le_iff.1 hx with h1 | h1 <;> linarith
      · rintro ⟨v, hv, e⟩
        have h2 : jV x ∈ c '' ball 0 1 := ⟨v, hv, (congrArg FP e).trans hp⟩
        exact hrV.subset ⟨x, rfl⟩ h2
    · rintro _ ⟨p, ⟨⟨-, hp⟩, hpΦ⟩, rfl⟩
      obtain ⟨x, hx⟩ : FP p ∈ range jV := hrV.symm.subset fun ⟨v, hv, e⟩ => hpΦ ⟨v, hv, hPi e⟩
      refine ⟨x, ?_, hx⟩
      show gP (jV x) ≤ 0
      rw [hx, hgP]
      exact min_le_of_left_le (by linarith [mem_closedBall_zero_iff.1 hp])
  have : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2)) :=
      ⟨Φ 0⟩
  let ι' : P.carrier → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2) :=
      fun t => invFun FP (jV (jP t))
  have hι' : FP ∘ ι' = jV ∘ jP := funext fun t => invFun_eq (by
    obtain ⟨p, -, hp⟩ := hrP'.subset ⟨t, rfl⟩
    exact ⟨p, hp⟩)
  have hP : IsPuncturedSphereDisc P SphereCircle.prod ι' Φ := by
    refine ⟨IsDomain.lift (F := FP) (by rwa [hι']) hPi hPd hPo, hΦs.symm ▸ subset_univ _, ?_, ?_,
      fun z => hPi ?_, fun y => hPi ?_⟩
    · rintro _ ⟨v, -, rfl⟩
      exact ⟨mem_univ _, mem_ball_zero_iff.2 (by linarith [hΦr v])⟩
    · have := hrP'
      rw [← hι', range_comp] at this
      exact hPi.image_injective this
    · exact (congrFun hι' _).trans ((congrArg jV (hPin z)).trans (hVin z))
    · rw [show FP (ι' (P.outEnd y)) = jV (jP (P.outEnd y)) from congrFun hι' _, hPout,
        hβV (q := (0, y)) (by norm_num), hβPeq _ (by norm_num), add_zero, one_smul]
      rfl
  -- the common piece
  have hout_range : ∀ w, w ∉ range FT → w ∉ C → h w ∉ range FP := by
    rintro w hw hwC ⟨q, hq⟩
    have hq0 : q.2 ≠ 0 := fun e =>
      hhr.subset ⟨w, hwC, rfl⟩ ⟨q, e, hq⟩
    have hq' : Complex.orthonormalBasisOneI.repr.symm q.2 ≠ 0 := fun e =>
      hq0 (Complex.orthonormalBasisOneI.repr.symm.injective (e.trans (map_zero _).symm))
    set a : EuclideanSpace ℝ (Fin 3) := ‖q.2‖ • (q.1 : EuclideanSpace ℝ (Fin 3))
    have ha : a ≠ 0 := smul_ne_zero (norm_ne_zero_iff.2 hq0) (ne_zero_of_mem_unit_sphere q.1)
    let θ := PlanarDomain.dir (Complex.orthonormalBasisOneI.repr.symm q.2)
    refine hw ⟨(a, θ), hhi (fun e => ha ((hCmem _).1 e)) hwC ?_⟩
    rw [hswap a ha θ, ← hq]
    have hna : ‖a‖ = ‖q.2‖ := by
      rw [norm_smul, norm_norm, norm_eq_of_mem_sphere, mul_one]
    congr 1
    refine Prod.ext (Subtype.ext ?_) ?_
    · rw [Schoenflies.coe_sphereRetraction ha, hna, smul_smul,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hq0), one_smul]
    · show ‖a‖ • Complex.orthonormalBasisOneI.repr (θ : ℂ) = q.2
      rw [hna, PlanarDomain.coe_dir hq', LinearIsometryEquiv.norm_map, div_eq_inv_mul,
        ← Complex.ofReal_inv, ← Complex.real_smul, map_smul, LinearIsometryEquiv.apply_symm_apply,
        smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hq0), one_smul]
  have hg : ∀ w ∉ C, gP (h w) = gT w := fun w hw => by
    by_cases hr : w ∈ range FT
    · obtain ⟨⟨a, θ⟩, rfl⟩ := hr
      rw [hswap a (fun e => hw ((hCmem _).2 e)) θ, hgP, hgT, norm_smul, norm_norm,
        norm_circleVector, mul_one]
    · exact (Function.extend_apply' _ _ _ (hout_range w hr hw)).trans
        (Function.extend_apply' fT (fun _ => 1) _ hr).symm
  have hCneg : ∀ w ∈ C, gT w = -1 := by
    rintro _ ⟨p, hp, rfl⟩
    rw [hgT, show p.1 = 0 from hp, norm_zero]
    norm_num
  have hcC : range jc ⊆ Cᶜ := fun w hw e => by
    rw [hrc] at hw
    have : 0 ≤ gT w := hw
    linarith [hCneg w e]
  have hK1 : IsDomain W₁.orientation Wc (h ∘ jc) :=
    hjc.comp_left_on hC.isOpen_compl hcC hhi fun w hw => hh w hw
  have heq : Wc.Equiv Wc' := by
    refine hK1.equiv hK2 ?_ (fun y => ?_) fun y => ?_
    · rw [range_comp, range_comp, hrc, hrc']
      refine subset_antisymm ?_ ?_
      · rintro _ ⟨w, (hw : 0 ≤ gT w), rfl⟩
        have hwC : w ∉ C := fun e => by linarith [hCneg w e]
        have h0 : 0 ≤ gP (h w) := (hg w hwC).symm ▸ hw
        obtain ⟨x, hx⟩ := mem_of_mem_nhds (hopen (x := h w) (by linarith))
        exact ⟨x, show 0 ≤ gP (jV x) from hx.symm ▸ h0, hx⟩
      · rintro _ ⟨x, (hx : 0 ≤ gP (jV x)), rfl⟩
        have hx' : jV x ∈ (FP '' {q | q.2 = 0})ᶜ := by
          rintro ⟨q, hq, e⟩
          rw [← e, hgP, show q.2 = 0 from hq, norm_zero] at hx
          norm_num at hx
        obtain ⟨w, hw, hwx⟩ := hhr.symm.subset hx'
        exact ⟨w, show 0 ≤ gT w by rw [← hg w hw, hwx]; exact hx, hwx⟩
    · show h (jc (Wc.inEnd y)) = jV (jc' (Wc'.inEnd y))
      rw [hcin, hcin', hβV (q := (0, y)) (by norm_num)]
      rfl
    · show h (jc (Wc.outEnd y)) = jV (jc' (Wc'.outEnd y))
      rw [hcout, hcout', hhout, hVout]
  exact ⟨T, ι, P, ι', Wc, V, c, hT, hP, hTW, ⟨hc, jV, hjV, hrV, hVin, hVout⟩,
    by rw [Hom.mk_eq_mk heq]; exact hPV⟩

/-- A sum with `S² × S²` is a surgery on a circle, so it has the two decompositions. -/
theorem IsSphereProductSum.exists_surgeryPieces
    {W W₁ : BordismB (ClosedOrientedManifold.empty 3) N} [ConnectedSpace W.carrier]
    (hs : IsSphereProductSum W W₁)
    (Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ((𝓡 2).prod (𝓡 2)) (EuclideanSpace ℝ
        (Fin 4)) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2)) ∞)
    (hΦs : Φ.source = univ) (hΦo : (Manifold.Orientation.euclidean 4).Preserves
      ((Manifold.sphereOrientation 2).prod (Manifold.Orientation.euclidean 2)) Φ)
    (hΦr : ∀ v, ‖(Φ v).2‖ < 1 / 2) :
    ∃ (T : BordismB (ClosedOrientedManifold.empty 3) SphereCircle.manifold) (ι : T.carrier →
        EuclideanSpace ℝ (Fin 3) × Circle)
      (P : BordismB (ClosedOrientedManifold.sphere 3) SphereCircle.manifold) (ι' : P.carrier →
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2))
      (Wc : BordismB SphereCircle.manifold N) (V : BordismB (ClosedOrientedManifold.sphere 3) N)
      (c : EuclideanSpace ℝ (Fin 4) → W₁.carrier),
      IsThickenedCircle T SphereCircle.prod ι ∧ IsPuncturedSphereDisc P SphereCircle.prod ι' Φ ∧
      (Hom.mk T).comp (Hom.mk Wc) = Hom.mk W ∧ W₁.IsPuncture c V ∧
      (Hom.mk P).comp (Hom.mk Wc) = Hom.mk V :=
  HandleCalculus.IsCircleSurgery.exists_surgeryPieces hs.exists_surgeryMap Φ hΦs hΦo hΦr

end BordismB
