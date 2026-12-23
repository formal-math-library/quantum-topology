/-
The networks of a cut sheet at any labels, seen in the thin half-discs.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.IntervalNetworks.RecolouredCut
import Canon.DefectTQFT.Proofs.FRS.Factorisation.IntervalNetworks.ShownStrands
import Canon.DefectTQFT.Proofs.FRS.Factorisation.IntervalSquash.ColumnJoin
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Band.CapWindow
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Band.EndArcs
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.HandlePicture.CapCurves

/-!
# The picture of a cap

In a thin window `-w ≤ side b * z` of a half-disc the drawn network of a cut layout has only the
piece of the pole and segments of the boundary: the leg, the rectangle of the field and the two
arcs of the line of depth one which arrive at it.  So at any labels of the new insertions its
figures are there those of the picture of the cap.

## Main results

* `DefectTQFT.FRS.IntervalCut.CapCollar.exists_moduleArc`: the two arcs are pieces of segments.
* `DefectTQFT.FRS.IntervalCut.CapCollar.isShownOver_recolour`: the picture of the cap.
-/

open CategoryTheory MonoidalCategory MonObj Set RibbonGraphB DGGPR BordismB Filter
open scoped Manifold ContDiff Topology Real

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {f : ℝ × ℝ → X.carrier}
  {ε : ℝ} {M N : Mod C A} {U U' V V' : C} {ψ : boundaryFields k M N U}
  {ψ' : boundaryFields k N M U'}

namespace IntervalCut

omit [RightRigidCategory C] in
/-- The coordinates of the column in the open half-disc are a regular chart of the cut sheet. -/
theorem exists_regular_capPlanePoint (Y : IntervalCut X f ε M N U U' ψ ψ') (b : Bool) :
    ∃ O : Set (ℝ × ℝ), IsOpen O ∧
      (∀ p, (capPlanePoint b p).1 ^ 2 + (capPlanePoint b p).2 ^ 2 < 1 →
        -ε < side b * (capPlanePoint b p).2 → p ∈ O) ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (Y.cap b ∘ capPlanePoint b) O ∧
      ∀ p ∈ O, Function.Injective
        (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (Y.cap b ∘ capPlanePoint b) p) := by
  set D : Set (ℝ × ℝ) := {z | z.1 ^ 2 + z.2 ^ 2 < 1 ∧ -ε < side b * z.2}
  have hE : ContDiff ℝ ∞ (capPlanePoint b) := by
    unfold capPlanePoint
    fun_prop
  have hD : IsOpen D :=
    (isOpen_lt (by fun_prop : Continuous fun z : ℝ × ℝ => z.1 ^ 2 + z.2 ^ 2)
      continuous_const).inter
      (isOpen_lt continuous_const (by fun_prop : Continuous fun z : ℝ × ℝ => side b * z.2))
  have hsub : D ⊆ discCap ε b := fun z hz => ⟨le_of_lt (a := z.1 ^ 2 + z.2 ^ 2) hz.1, hz.2⟩
  have hsm := ((Y.cap_smooth b).mono hsub).comp hE.contMDiff.contMDiffOn
    (mapsTo_preimage (capPlanePoint b) D)
  refine ⟨capPlanePoint b ⁻¹' D, hD.preimage hE.continuous, fun p h1 h2 => ⟨h1, h2⟩, hsm,
    fun p hp => (injective_iff_map_eq_zero _).2 fun (a : ℝ × ℝ) ha => ?_⟩
  have hcap : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (Y.cap b) (capPlanePoint b p) :=
    (((Y.cap_smooth b).mono hsub).contMDiffAt (hD.mem_nhds hp)).mdifferentiableAt (by simp)
  have hd : HasDerivAt (fun t : ℝ => capPlanePoint b (p + t • a)) (8 / 5 * a.1, -(3 * a.2)) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => 8 / 5 * (p.1 + t * a.1 - 1 / 2)) (8 / 5 * a.1) 0 :=
      (((((hasDerivAt_id' (0 : ℝ)).mul_const a.1).const_add p.1).sub_const _).const_mul
        _).congr_deriv (by rw [_root_.one_mul])
    have h2 : HasDerivAt (fun t : ℝ => side b - 3 * (p.2 + t * a.2 - 1 / 2)) (-(3 * a.2)) 0 :=
      (((((hasDerivAt_id' (0 : ℝ)).mul_const a.2).const_add p.2).sub_const _).const_mul
        _).const_sub _ |>.congr_deriv (by rw [_root_.one_mul])
    exact h1.prodMk h2
  have he : fderiv ℝ (capPlanePoint b) p a = (8 / 5 * a.1, -(3 * a.2)) := by
    refine HasDerivAt.unique ?_ hd
    have h := ((hE.differentiable (by simp)) p).hasFDerivAt
    exact (show HasFDerivAt (capPlanePoint b) _ (p + (0 : ℝ) • a) by
      simpa using h).comp_hasDerivAt 0
      (((hasDerivAt_id' (0 : ℝ)).smul_const a).const_add p |>.congr_deriv (one_smul ℝ a))
  rw [mfderiv_comp p hcap (hE.differentiable (by simp) p).mdifferentiableAt, mfderiv_eq_fderiv]
    at ha
  change mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (Y.cap b) (capPlanePoint b p)
    (fderiv ℝ (capPlanePoint b) p a) = 0 at ha
  rw [he, ← mfderivWithin_of_mem_nhds (mem_of_superset (hD.mem_nhds hp) hsub)] at ha
  by_contra hne
  refine ((Y.cap_positive b _ (hsub hp)).2 (3 * a.2, 8 / 5 * a.1) (8 / 5 * a.1, -(3 * a.2))
    ?_).right_ne_zero ha
  have : 0 < a.1 ^ 2 + a.2 ^ 2 := by
    by_contra h
    exact hne (Prod.ext (by nlinarith [sq_nonneg a.1, sq_nonneg a.2] : a.1 = 0)
      (by nlinarith [sq_nonneg a.1, sq_nonneg a.2] : a.2 = 0))
  show 3 * a.2 * -(3 * a.2) - 8 / 5 * a.1 * (8 / 5 * a.1) < 0
  nlinarith

namespace CapCollar

variable {Y : IntervalCut X f ε M N U U' ψ ψ'} {r : ℝ → ℝ} {δ κ : ℝ} (K : Y.CapCollar r δ κ)
  (L : Layout K.collar) {c₀ w : ℝ} {b : Bool} {i₀ : L.Site}

omit [RightRigidCategory C] in
/-- A piece which reaches into the window is that of the pole. -/
theorem eq_site_of_mem_image (hr : IsLineRadius r) (hδ : δ ∈ Ioo 0 ε) (hw : 0 ≤ w)
    (hwδ : 100 * w ≤ δ) (hwc : 25 / 4 * w ≤ c₀) (hreg : L.region i₀ = Y.capRegion c₀ b)
    {i : L.Site} {x : Y.sheet.carrier} (hx : x ∈ (L.piece i).part.image)
    (hxw : x ∈ Y.capRegion w b) : i = i₀ := by
  by_contra hne
  obtain ⟨y, hy, hy'⟩ : ∃ y, y ∈ L.region i ∧ y ∈ L.region i₀ := by
    rw [hreg]
    rcases (L.piece i).image_subset hx with ⟨y, hy, rfl⟩ | ⟨h1, h2⟩
    · exact ⟨y, hy, K.mem_capRegion_of_push_mem hr hδ hw hwδ hwc hxw⟩
    · exact ⟨_, h2, K.proj_mem_capRegion hr hδ hw hwδ hwc hxw h1.le⟩
  exact disjoint_left.1 (L.region_apart i i₀ hne) hy hy'

omit [RightRigidCategory C] in
/-- A segment which reaches into the window is one of the boundary. -/
theorem boundary_of_push_mem (hr : IsLineRadius r) (hδ : δ ∈ Ioo 0 ε) (hw : 0 ≤ w)
    (hwδ : 100 * w ≤ δ) (hwc : 25 / 4 * w ≤ c₀)
    (hcap : L.carrier ∩ Y.capRegion c₀ b ⊆ (𝓡∂ 2).boundary Y.sheet.carrier) {σ : L.Seg} {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (h : K.collar.push (L.curve σ s) ∈ Y.capRegion w b) :
    ∀ s ∈ Icc (0 : ℝ) 1, L.curve σ s ∈ (𝓡∂ 2).boundary Y.sheet.carrier := fun s' hs' =>
  (((L.sides σ).resolve_right fun h' => h' s hs (hcap ⟨(L.curve_mem σ hs).1,
    K.mem_capRegion_of_push_mem hr hδ hw hwδ hwc h⟩)) s' hs').1

/-- **The arcs of the two modules in the window** are pieces of segments of the boundary, run
towards the rectangle on the bottom and away from it on the top, in the colours of the field. -/
theorem exists_moduleArc (hf : IsIntervalCollar X f ε M N) (hr : IsLineRadius r)
    (hδ : δ ∈ Ioo 0 ε) (hw : 0 < w) (hwδ : 100 * w ≤ δ) (hwc : 25 / 4 * w ≤ c₀)
    (hreg : L.region i₀ = Y.capRegion c₀ b)
    (hpt : L.point i₀ = Y.sheet.bdryPt (Y.bdryEquiv (Sum.inr b)))
    (hkind : ∀ d, (L.piece i₀).part.kind d = .boundaryField (Y.bdryEquiv (Sum.inr b)))
    (hplaque : ∀ d, (L.piece i₀).part.plaque d = Y.capDraw b ∘ poleSquare b)
    {q : Bool → ℝ → ℝ} (hqc : ∀ b, IsLegCot b (q b))
    (hq : ∀ b, ∀ t ∈ Icc (0 : ℝ) (legEnd b), cotAngle (q b t) = (K.band b).angle t (π / 2))
    {i : Fin 3} (hk : i ≠ 0) :
    ∃ σ, ∃ a a' c d : ℝ, a < a' ∧ Icc a a' ⊆ Icc 0 1 ∧ c < d ∧ capTimes b w i = Icc c d ∧
      (fun s => K.collar.push (L.curve σ s)) '' Icc a a' =
        (fun t => Y.cap b (capPlanePoint b (pictureCurve r q 0 (capSide b i) t))) '' Icc c d ∧
      K.collar.push (L.curve σ a) =
        Y.cap b (capPlanePoint b (pictureCurve r q 0 (capSide b i) c)) ∧
      L.network.colouring.ribbon (L.ribbon (.inr σ)) =
        if capEnd b i then (if b then N.X else M.X) else (if b then M.X else N.X) := by
  have hw' : w ∈ Icc (0 : ℝ) (1 / 2) := ⟨hw.le, by linarith [hδ.2, hf.width.2]⟩
  obtain ⟨c, d, hcd, htimes, hlev⟩ := capTimes_eq_Icc (b := b) hw' hk
  obtain ⟨top, htop⟩ : ∃ top, top = capEnd b i := ⟨_, rfl⟩
  rw [← htop] at hlev ⊢
  set p : ℝ → ℝ × ℝ := fun t => capPlanePoint b (pictureCurve r q 0 (capSide b i) t)
  set crv : ℝ → Y.sheet.carrier := fun t => Y.cap b (p t)
  have hsub : Icc c d ⊆ Icc 0 1 := htimes ▸ capTimes_subset hw' i
  have hwin : ∀ t ∈ Icc c d, ((p t).1 ^ 2 + (p t).2 ^ 2 < 1 ∧ -w ≤ side b * (p t).2) :=
    fun t ht => (mem_capTimes_iff hr (K.band b) (hq b) hw' i (hsub ht)).2 (htimes ▸ ht)
  have hwε : w < ε := by linarith [hδ.1, hδ.2]
  have hmem : ∀ t ∈ Icc c d, p t ∈ discCap ε b ∧ crv t ∈ Y.capRegion w b := fun t ht =>
    ⟨⟨(hwin t ht).1.le, by linarith [(hwin t ht).2]⟩,
      ⟨p t, ⟨(hwin t ht).1.le, (hwin t ht).2⟩, rfl⟩⟩
  have hinj : InjOn crv (Icc c d) := fun s hs t ht e =>
    injOn_pictureCurve hr (K.band b) (hq b) i (hsub hs) (hsub ht) (capPlanePoint_injective b
      (Y.cap_injective b b _ _ (hmem s hs).1 (hmem t ht).1 e).2)
  have hcrv : ContinuousOn crv (Icc c d) := by
    refine (Y.cap_smooth b).continuousOn.comp (Continuous.continuousOn ?_) fun t ht => (hmem t ht).1
    have h := (contDiff_pictureCurve hr hqc (capSide b i))
    exact (by unfold capPlanePoint; fun_prop : Continuous (capPlanePoint b)).comp h.continuous
  have hend : level (!top) ∈ Icc c d := by
    rw [hlev]
    cases top <;> simp [hcd.le]
  have hQ : (poleSlot b, level top) ∈ unitSquare := by
    refine ⟨?_, Layout.level_mem top⟩
    cases b <;> norm_num [poleSlot]
  obtain ⟨d₀, -, -⟩ := (L.piece i₀).boundaryField (Y.bdryEquiv (Sum.inr b)) hpt.symm
  -- off its end an arc misses the rectangle, so boundary segments cover it
  have hcov : ∀ t ∈ Ioo c d, ∃ σ : {σ : L.Seg // ∀ s ∈ Icc (0 : ℝ) 1,
      L.curve σ s ∈ (𝓡∂ 2).boundary Y.sheet.carrier},
      crv t ∈ (fun s => K.collar.push (L.curve σ.1 s)) '' Icc 0 1 := by
    intro t ht
    have ht' := Ioo_subset_Icc_self ht
    obtain ⟨x, hx, hχx⟩ : ∃ χ ∈ Icc (-δ / 4) (π + δ / 4), p t = capPolar b (r χ) χ :=
      exists_mem_Icc_of_mem_capTimes hr hw' hk (by linarith) (htimes ▸ ht')
    have hd1 : K.collar.depth (crv t) = 1 := by
      show K.collar.depth (Y.cap b (p t)) = 1
      rw [hχx]
      exact K.depth_arch hδ hx
    rcases L.isShiftedBoundary.1 _ hd1 with ⟨ρ, hρ, s, hs, he⟩ | ⟨c', -, q', hq', he⟩
    · obtain ⟨z, rfl⟩ := L.gluing.ribbonEquiv.surjective ρ
      obtain ⟨σ, rfl, hσ⟩ := (L.endsAsModule_iff z).1 hρ
      exact ⟨⟨σ, hσ⟩, s, hs, (L.strand_ribbon (.inr σ) s).symm.trans he⟩
    · obtain ⟨i', d', rfl⟩ := L.exists_coupon c'
      rw [L.plaque_coupon] at he
      obtain rfl := K.eq_site_of_mem_image L hr hδ hw.le hwδ hwc hreg
        ((L.piece i').part.plaque_mem_image d' hq') (he ▸ (hmem t ht').2)
      rw [hplaque] at he
      obtain ⟨h1, h2⟩ := poleSquare_inside b hq'
      have h3 : (poleSquare b q' 0, poleSquare b q' 1) = p t :=
        (Y.cap_injective b b _ _ ⟨h1.le, by linarith [hδ.1, hδ.2]⟩ (hmem t ht').1 he).2
      have h4 := eq_level_of_mem_poleSquare hr hw' hk (htimes ▸ ht') ⟨q', hq', by
        ext j
        fin_cases j
        exacts [congrArg Prod.fst h3, congrArg Prod.snd h3]⟩
      have h5 : t = level (!top) := hinj ht' hend (congrArg (Y.cap b) (htop ▸ h4))
      rw [h5, hlev] at ht
      cases top <;> simp at ht
  obtain ⟨⟨σ, hσ⟩, g, hgc, hgi, hg⟩ := exists_lift_of_cover hcd hcrv hinj
    (g := fun σ : {σ : L.Seg // ∀ s ∈ Icc (0 : ℝ) 1,
      L.curve σ s ∈ (𝓡∂ 2).boundary Y.sheet.carrier} => fun s => K.collar.push (L.curve σ.1 s))
    (p := fun _ => 0) (q := fun _ => 1)
    (fun σ => K.collar.contMDiff_push.continuous.comp_continuousOn (L.cuts.smooth σ.1).continuousOn)
    (fun σ s hs s' hs' e => (L.cuts.injective σ.1 σ.1 s hs s' hs'
      (K.collar.injective_push e)).2)
    hcov (by
      rintro t - σ σ' ⟨s, hs, e⟩ ⟨s', hs', e'⟩
      exact Subtype.ext (L.cuts.injective σ.1 σ'.1 s hs s' hs'
        (K.collar.injective_push (e.trans e'.symm))).1)
  -- at its end the segment is attached to the field
  have hpole : crv (level (!top)) = L.network.plaque (L.coupon i₀ d₀) (poleSlot b, level top) := by
    rw [L.plaque_coupon, hplaque]
    rw [htop]
    exact congrArg (Y.cap b) (pictureCurve_level hr hk)
  obtain ⟨e, top', hleg, htime, hlevel⟩ := L.network.strand_plaque (L.ribbon (.inr σ))
    (L.coupon i₀ d₀) (g (level (!top))) (hg _ hend).1 (poleSlot b, level top) hQ (by
      rw [L.strand_eq (.inr σ), ← hpole]
      exact Prod.ext (hg _ hend).2 rfl)
  obtain rfl : top = top' := by
    cases top' <;> cases top <;> simp [level] at hlevel ⊢
  obtain ⟨l, hl, hlr, rfl⟩ := L.mem_legs hleg
  have hcolour : L.network.colouring.ribbon (L.ribbon (.inr σ)) =
      Sum.elim (L.piece i₀).part.colour (L.piece i₀).col l := by
    rw [hlr]
    exact (L.gluing.network_colour _).trans (L.gluing.colour_leg i₀ l)
  have hmono : StrictMonoOn g (Icc c d) := by
    refine (hgc.strictMonoOn_of_injOn_Icc' hcd.le hgi).resolve_right fun hanti => ?_
    have h1 := hanti (left_mem_Icc.2 hcd.le) (right_mem_Icc.2 hcd.le) hcd
    have h2 := hg c (left_mem_Icc.2 hcd.le)
    have h3 := hg d (right_mem_Icc.2 hcd.le)
    cases top <;> simp [level] at hlev htime <;> subst hlev <;>
      linarith [h2.1.1, h2.1.2, h3.1.1, h3.1.2]
  have himg : g '' Icc c d = Icc (g c) (g d) := by
    rw [image_Icc_eq_uIcc hcd.le hgc hgi]
    exact uIcc_of_le (hmono.monotoneOn (left_mem_Icc.2 hcd.le) (right_mem_Icc.2 hcd.le) hcd.le)
  refine ⟨σ, g c, g d, c, d, hmono (left_mem_Icc.2 hcd.le) (right_mem_Icc.2 hcd.le) hcd,
    Icc_subset_Icc (hg c (left_mem_Icc.2 hcd.le)).1.1 (hg d (right_mem_Icc.2 hcd.le)).1.2, hcd,
    htimes, ?_, (hg c (left_mem_Icc.2 hcd.le)).2, hcolour.trans ?_⟩
  · rw [← himg, image_image]
    exact image_congr fun t ht => (hg t ht).2
  obtain ⟨h1, h2, -⟩ := (L.piece i₀).shapes d₀
  obtain ⟨hsrc, htgt⟩ := Y.pole_modules b
  rw [hkind] at h1 h2
  obtain ⟨m, hm⟩ := List.getElem?_of_mem hl
  cases top
  · rcases m with _ | _ | m
    · have e₁ := congrArg (·[0]?) h1
      simp only [List.getElem?_map, hm, Option.map_some, CouponKind.bottom,
        List.getElem?_cons_zero, Option.some.injEq] at e₁
      simpa [apply_ite Mod.X] using e₁.trans (congrArg Mod.X hsrc)
    · obtain ⟨ρ, rfl⟩ := L.inner_of_boundaryField (hkind d₀) hm
      exact absurd (L.gluing.ribbonEquiv.injective hlr) Sum.inr_ne_inl
    · have e₁ := congrArg List.length h1
      obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.1 hm
      simp [CouponKind.bottom] at e₁
      omega
  · rcases m with _ | m
    · have e₁ := congrArg (·[0]?) h2
      simp only [List.getElem?_map, hm, Option.map_some, CouponKind.top,
        List.getElem?_cons_zero, Option.some.injEq] at e₁
      simpa [apply_ite Mod.X] using e₁.trans (congrArg Mod.X htgt)
    · have e₁ := congrArg List.length h2
      obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.1 hm
      simp [CouponKind.top] at e₁
      omega

/-- **The picture of the cap.**  In the thin window the network at any labels consists of the
leg, the two modules and the rectangle of the picture of the cap. -/
theorem isShownOver_recolour (hf : IsIntervalCollar X f ε M N) (hr : IsLineRadius r)
    (hδ : δ ∈ Ioo 0 ε) {D₀ : Double Y.sheet} {Φ : Y.sheet.Bulk → ℝ × ℝ → Y.sheet.carrier}
    {O : Y.sheet.Bulk → Set (ℝ × ℝ)}
    {g : ∀ i, (L.piece i).part.Inner → ℝ → Y.sheet.carrier × ℝ}
    {ν : ∀ i, (L.piece i).part.Inner → ℝ → EuclideanSpace ℝ (Fin 2) × ℝ}
    (hΦd : ∀ p p', p ≠ p' → Disjoint (Φ p '' O p) (Φ p' '' O p'))
    (h : ∀ i, (L.piece i).part.IsDrawn D₀ Φ O (g i) (ν i))
    (hcap : ∀ b, L.carrier ∩ Y.capRegion c₀ b ⊆ (𝓡∂ 2).boundary Y.sheet.carrier ∧
      ∀ p, Disjoint (Φ p '' O p) (Y.capRegion c₀ b))
    (hpole : ∀ b, ∃ (W : Net.Disc Y.sheet.carrier)
      (P : Piece K.collar L.carrier (Y.capRegion c₀ b) ∅
        (Y.sheet.bdryPt (Y.bdryEquiv (Sum.inr b))) W Net.lineAngles),
      (∀ d, P.part.kind d = .boundaryField (Y.bdryEquiv (Sum.inr b))) ∧
      (∀ d, P.part.plaque d = Y.capDraw b ∘ poleSquare b) ∧
      (∀ e, ∀ s ∈ Icc (0 : ℝ) 1,
        P.part.core e s = K.collar.point (s * legTime b) (K.bottom b (π / 2))) ∧
      ∃ i, L.placed i = ⟨L.carrier, Y.sheet.bdryPt (Y.bdryEquiv (Sum.inr b)),
        Y.capRegion c₀ b, ∅, 2, W, Net.lineAngles, P⟩)
    (hw : 0 < w) (hwδ : 100 * w ≤ δ) (hwc : 25 / 4 * w ≤ c₀)
    {q : Bool → ℝ → ℝ} (hqc : ∀ b, IsLegCot b (q b))
    (hq : ∀ b, ∀ t ∈ Icc (0 : ℝ) (legEnd b), cotAngle (q b t) = (K.band b).angle t (π / 2))
    (χ : boundaryFields k M N V) (χ' : boundaryFields k N M V')
    {colour : ∀ d, (L.drawnNetwork hΦd h).graph.baseColour ((L.drawnNetwork hΦd h).recolourRibbon
        (fun q => Y.newColour V V' (Y.bdryEquiv.symm q))) d false ⟶
      (L.drawnNetwork hΦd h).graph.baseColour ((L.drawnNetwork hΦd h).recolourRibbon
        (fun q => Y.newColour V V' (Y.bdryEquiv.symm q))) d true}
    (hcol : ∀ d, Arrow.mk (colour d) = (((L.drawnNetwork hΦd h).kind d).recolour
      (fun q => Y.newColour V V' (Y.bdryEquiv.symm q)) (Y.sheetField χ χ')).morphism)
    (D' : Double (Y.recolour χ χ').sheet) (b : Bool) :
    IsShownOver ((Y.recolour χ χ').capRegion w b)
      (((L.drawnNetwork hΦd h).recolour _ (Y.sheetField χ χ') colour).strandFigure D'.height,
        ((L.drawnNetwork hΦd h).recolour _ (Y.sheetField χ χ') colour).couponFigure)
      ((Y.recolour χ χ').cap b ∘ capPlanePoint b)
      {e ∈ sideLines r q 0 (pictureColours M.X N.X V V') b | e.1 ∈ capWindow w b}
      {((fun z : unitSquare => capSquare r b z), bif b then Arrow.mk χ.1 else Arrow.mk χ'.1)} := by
  classical
  have hw' : w ∈ Icc (0 : ℝ) (1 / 2) := ⟨hw.le, by linarith [hδ.2, hf.width.2]⟩
  have hwε : w < ε := by linarith [hδ.1, hδ.2]
  obtain ⟨i₀, hpt, hreg, hkind, hplaque, hcore⟩ : ∃ i₀,
      L.point i₀ = Y.sheet.bdryPt (Y.bdryEquiv (Sum.inr b)) ∧ L.region i₀ = Y.capRegion c₀ b ∧
      (∀ d, (L.piece i₀).part.kind d = .boundaryField (Y.bdryEquiv (Sum.inr b))) ∧
      (∀ d, (L.piece i₀).part.plaque d = Y.capDraw b ∘ poleSquare b) ∧
      ∀ e, ∀ s ∈ Icc (0 : ℝ) 1,
        (L.piece i₀).part.core e s = K.collar.point (s * legTime b) (K.bottom b (π / 2)) := by
    obtain ⟨W, P, hk, hp, hc, i, hi⟩ := hpole b
    have key : ∀ {Q : PlacedPiece K.collar}, Q = ⟨L.carrier,
        Y.sheet.bdryPt (Y.bdryEquiv (Sum.inr b)), Y.capRegion c₀ b, ∅, 2, W, Net.lineAngles, P⟩ →
        Q.2.1 = Y.sheet.bdryPt (Y.bdryEquiv (Sum.inr b)) ∧ Q.2.2.1 = Y.capRegion c₀ b ∧
        (∀ d, Q.2.2.2.2.2.2.2.part.kind d = .boundaryField (Y.bdryEquiv (Sum.inr b))) ∧
        (∀ d, Q.2.2.2.2.2.2.2.part.plaque d = Y.capDraw b ∘ poleSquare b) ∧
        ∀ e, ∀ s ∈ Icc (0 : ℝ) 1, Q.2.2.2.2.2.2.2.part.core e s =
          K.collar.point (s * legTime b) (K.bottom b (π / 2)) := by
      rintro _ rfl
      exact ⟨rfl, rfl, hk, hp, hc⟩
    exact ⟨i, key hi⟩
  set col : Y.sheet.Bdry → C := fun q => Y.newColour V V' (Y.bdryEquiv.symm q) with hcolr
  set R := (L.drawnNetwork hΦd h).recolour col (Y.sheetField χ χ') colour with hR
  set crv : Fin 3 → ℝ → ℝ × ℝ := fun j => pictureCurve r q 0 (capSide b j) with hcrv
  obtain ⟨O', hO', hmemO, hsm, hreg'⟩ := (Y.recolour χ χ').exists_regular_capPlanePoint b
  -- the curves of the window
  have hwin : ∀ j, ∀ t ∈ capTimes b w j, t ∈ Icc (0 : ℝ) 1 ∧
      (capPlanePoint b (crv j t)).1 ^ 2 + (capPlanePoint b (crv j t)).2 ^ 2 < 1 ∧
      -w ≤ side b * (capPlanePoint b (crv j t)).2 := fun j t ht =>
    ⟨capTimes_subset hw' j ht,
      (mem_capTimes_iff hr (K.band b) (hq b) hw' j (capTimes_subset hw' j ht)).2 ht⟩
  have hdisc : ∀ j, ∀ t ∈ capTimes b w j, capPlanePoint b (crv j t) ∈ discCap ε b := fun j t ht =>
    ⟨(hwin j t ht).2.1.le, by linarith [(hwin j t ht).2.2]⟩
  have harc : ∀ j, ∀ c d, c < d → Icc c d ⊆ capTimes b w j →
      MapsTo (crv j) (Icc c d) O' ∧ (∀ t ∈ Icc c d, DifferentiableAt ℝ (crv j) t ∧
        deriv (crv j) t ≠ 0) ∧
      InjOn (((Y.recolour χ χ').cap b ∘ capPlanePoint b) ∘ crv j) (Icc c d) :=
    fun j c d _ hs => ⟨fun t ht => hmemO _ (hwin j t (hs ht)).2.1
        (by linarith [(hwin j t (hs ht)).2.2]),
      fun t ht => pictureCurve_regular hr hqc j (hwin j t (hs ht)).1,
      fun s hs' t ht e => injOn_pictureCurve hr (K.band b) (hq b) j (hwin j s (hs hs')).1
        (hwin j t (hs ht)).1 (capPlanePoint_injective b
          (Y.cap_injective b b _ _ (hdisc j s (hs hs')) (hdisc j t (hs ht)) e).2)⟩
  -- the leg
  have hinner : ∀ e, (L.piece i₀).part.IsLeg (Y.bdryEquiv (Sum.inr b)) e ∧
      (∀ p above, ¬ (L.piece i₀).part.IsVertical p above e) := fun e => by
    have hv : ∀ p above, ¬ (L.piece i₀).part.IsVertical p above e := fun p above ⟨d, hd, _⟩ => by
      simp [hkind] at hd
    rcases (L.piece i₀).inner e with ⟨⟨p, above, hp⟩, -⟩ | ⟨b', hb', -⟩ | ⟨-, -, hs⟩
    · exact absurd hp (hv p above)
    · obtain ⟨d, hd, hget⟩ := hb'
      exact ⟨⟨d, hkind d, hget⟩, hv⟩
    · have h0 := (hs 0 (left_mem_Icc.2 zero_le_one)).2
      rw [hcore e 0 (left_mem_Icc.2 zero_le_one), zero_mul,
        K.collar.depth_point le_rfl two_pos.le] at h0
      linarith
  have hlegStrand : ∀ e, ∀ s ∈ Icc (0 : ℝ) 1, R.strand (L.ribbon (.inl ⟨i₀, e⟩)) s =
      ((Y.recolour χ χ').cap b (capPlanePoint b (crv 0 s)), (0 : ℝ)) ∧
      R.framing (L.ribbon (.inl ⟨i₀, e⟩)) s = (0, 1) := fun e s hs => by
    refine ⟨?_, ?_⟩
    · show (L.drawnNetwork hΦd h).strand _ s = _
      rw [L.drawnNetwork_strand_inl, (h i₀).planar e (hinner e).2]
      refine congrArg (fun y => (y, (0 : ℝ))) ((hcore e s hs).trans ?_)
      show _ = Y.cap b (capPlanePoint b (crv 0 s))
      rw [← K.capDraw_legPoint hδ.1 b (CapBand.mul_legTime_mem (b := b) hs).2]
      simp only [hcrv, pictureCurve_leg (K.band b) (hq b) hs, capPlanePoint_capPlaneInv]
      rfl
    · show (L.drawnNetwork hΦd h).framing _ s = _
      rw [L.drawnNetwork_framing_inl, (h i₀).straight e (hinner e).2 fun b' ⟨d, hd, _⟩ => by
        obtain rfl := CouponKind.boundaryField.inj ((hkind d).symm.trans hd)
        exact (Y.bdry_new b).2]
  obtain ⟨d₀, -, -⟩ := (L.piece i₀).boundaryField (Y.bdryEquiv (Sum.inr b)) hpt.symm
  obtain ⟨e₀⟩ : Nonempty (L.piece i₀).part.Inner := by
    obtain ⟨h1, -⟩ := (L.piece i₀).shapes d₀
    rw [hkind] at h1
    have hlen := congrArg List.length h1
    simp only [CouponKind.bottom, List.length_map, List.length_cons, List.length_nil] at hlen
    have h1' : 1 < ((L.piece i₀).part.legs d₀ false).length := by omega
    obtain ⟨e, -⟩ := L.inner_of_boundaryField (hkind d₀) (List.getElem?_eq_getElem h1')
    exact ⟨e⟩
  -- every curve of the window is run along
  have hrun : ∀ j, ∀ t ∈ capTimes b w j, ∃ ρ, ∃ s ∈ Icc (0 : ℝ) 1,
      R.colouring.ribbon ρ = pictureColours M.X N.X V V' (capSide b j) ∧
      R.RunsAlong ρ s ((Y.recolour χ χ').cap b ∘ capPlanePoint b) (crv j) t := fun j t ht => by
    rcases eq_or_ne j 0 with rfl | hj
    · have hlt : t / 2 < 1 := by linarith [ht.2]
      have hsub : Icc (t / 2) 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc (by linarith [ht.1]) le_rfl
      obtain ⟨a1, a2, a3⟩ := harc 0 (t / 2) 1 hlt fun s hs => ⟨by linarith [ht.1, hs.1], hs.2⟩
      obtain ⟨s, hs, hrun⟩ := (Network.exists_runsAlong_of_image_eq (N := R) hO' hsm hreg'
        (L.ribbon (.inl ⟨i₀, e₀⟩)) hlt hsub
        (fun s hs => ⟨congrArg Prod.snd (hlegStrand e₀ s (hsub hs)).1,
          (hlegStrand e₀ s (hsub hs)).2⟩)
        hlt a1 a2 a3 (image_congr fun s hs => congrArg Prod.fst (hlegStrand e₀ s (hsub hs)).1)
        (congrArg Prod.fst (hlegStrand e₀ _ (hsub (left_mem_Icc.2 hlt.le))).1)).2 t
        ⟨by linarith [ht.1], ht.2⟩
      refine ⟨_, s, hsub hs, ?_, hrun⟩
      rw [pictureColours_leg]
      exact recolourRibbon_pole ((L.isBoundaryLeg_iff _ _).2 ⟨i₀, e₀, rfl, (hinner e₀).1⟩)
    · obtain ⟨σ, a, a', c, d, haa', hI, hcd, htimes, himg, hstart, hσc⟩ :=
        K.exists_moduleArc L hf hr hδ hw hwδ hwc hreg hpt hkind hplaque hqc hq hj
      obtain ⟨a1, a2, a3⟩ := harc j c d hcd htimes.ge
      have hst : ∀ s, R.strand (L.ribbon (.inr σ)) s =
          (K.collar.push (L.curve σ s), (0 : ℝ)) := fun s =>
        congrFun (L.drawnNetwork_strand_inr hΦd h σ) s
      obtain ⟨s, hs, hrun⟩ := (Network.exists_runsAlong_of_image_eq (N := R) hO' hsm hreg'
        (L.ribbon (.inr σ)) haa' hI
        (fun s _ => ⟨congrArg Prod.snd (hst s),
          congrFun (L.drawnNetwork_framing_inr hΦd h σ) s⟩)
        hcd a1 a2 a3 ((image_congr fun s _ => congrArg Prod.fst (hst s)).trans himg)
        ((congrArg Prod.fst (hst a)).trans hstart)).2 t (htimes ▸ ht)
      refine ⟨_, s, hI hs, ?_, hrun⟩
      refine (recolourRibbon_of_ne (N₀ := L.drawnNetwork hΦd h) L.isAssembled
        fun b' hb' => ?_).trans
        (hσc.trans (pictureColours_module M.X N.X V V' b hj).symm)
      obtain ⟨i, e, he, -⟩ := (L.isBoundaryLeg_iff _ _).1 hb'
      exact Sum.inr_ne_inl he
  have hcoupon : ∀ u : ℝ × ℝ → Y.sheet.carrier, (∀ z, u z = Y.capDraw b (poleSquare b z)) →
      IsSameCoupon (fun z : unitSquare => Y.cap b (capPlanePoint b (capSquare r b z)))
        fun z : unitSquare => u z := fun u hu => by
    rw [show (fun z : unitSquare => u z) =
        fun z : unitSquare => Y.cap b (capPlanePoint b (capSquare r b z)) from funext fun z => by
      rw [hu, capSquare_eq r q 0 0 b, ← capPlanePoint_pictureBox r q 0 0 b]
      rfl]
    exact IsSameCoupon.refl _
  -- the lines of the window
  rw [show {e ∈ sideLines r q 0 (pictureColours M.X N.X V V') b | e.1 ∈ capWindow w b} =
      ⋃ j, curveLines (crv j) (capTimes b w j) (pictureColours M.X N.X V V' (capSide b j)) by
    rw [sideLines_eq_iUnion, sep_iUnion_curveLines]
    refine iUnion_congr fun j => ?_
    rw [show Icc 0 1 ∩ crv j ⁻¹' capWindow w b = capTimes b w j from Set.ext fun t =>
      ⟨fun ⟨ht, hp⟩ => (mem_capTimes_iff hr (K.band b) (hq b) hw' j ht).1 hp,
        fun ht => ⟨(hwin j t ht).1, (hwin j t ht).2⟩⟩]]
  refine Network.isShownOver_of_runsAlong ?_ ?_ ?_ ?_
  · intro ρ s hs hS hlt
    -- it is enough that the point is on a curve of the window
    suffices hon : ∃ j, ∃ t ∈ capTimes b w j, R.strand ρ s =
        ((Y.recolour χ χ').cap b (capPlanePoint b (crv j t)), (0 : ℝ)) by
      obtain ⟨j, t, ht, he⟩ := hon
      obtain ⟨ρ', s', hs', hcl, hrun⟩ := hrun j t ht
      obtain ⟨rfl, rfl⟩ := R.strand_injective ρ ρ' s hs s' hs' (he.trans hrun.1.symm)
      exact ⟨j, t, ht, hcl, hrun⟩
    obtain ⟨⟨i, e⟩ | σ, rfl⟩ := L.gluing.ribbonEquiv.surjective ρ
    · have hv : ∀ p above, ¬ (L.piece i).part.IsVertical p above e := fun p above hp => by
        refine disjoint_left.1 ((hcap b).2 p) (L.drawnNetwork_vertical_mem hΦd h
          ((L.isVertical_iff p above _).2 ⟨i, e, rfl, hp⟩) hs) ?_
        obtain ⟨z, hz, hze⟩ := hS
        exact ⟨z, ⟨hz.1, by linarith [hz.2]⟩, hze⟩
      have he : R.strand (L.ribbon (.inl ⟨i, e⟩)) s = ((L.piece i).part.core e s, (0 : ℝ)) :=
        (congrFun (L.drawnNetwork_strand_inl hΦd h i e) s).trans
          (congrFun ((h i).planar e hv) s)
      obtain rfl := K.eq_site_of_mem_image L hr hδ hw.le hwδ hwc hreg
        ((L.piece i).part.core_mem_image e hs) (mem_of_eq_of_mem (congrArg Prod.fst he).symm hS)
      refine ⟨0, s, ⟨lt_of_le_of_ne hs.1 fun h0 => ?_, hs.2⟩, (hlegStrand e s hs).1⟩
      subst h0
      have hb : (L.piece i).part.core e 0 ∈ (𝓡∂ 2).boundary Y.sheet.carrier := by
        rw [hcore e 0 hs, zero_mul]
        exact K.collar.mem_boundary_iff.2 ⟨_, rfl⟩
      have key : ∀ y : (Y.recolour χ χ').sheet.carrier × ℝ,
          y = ((L.piece i).part.core e 0, (0 : ℝ)) → y.2 ^ 2 < D'.height y.1 → False := by
        rintro y rfl hy
        simp [(D'.isBoundaryDefining.eq_zero_iff _).2 hb] at hy
      exact key _ he hlt
    · have he : R.strand (L.ribbon (.inr σ)) s = (K.collar.push (L.curve σ s), (0 : ℝ)) :=
        congrFun (L.drawnNetwork_strand_inr hΦd h σ) s
      have hS' : K.collar.push (L.curve σ s) ∈ Y.capRegion w b :=
        mem_of_eq_of_mem (congrArg Prod.fst he).symm hS
      have hd := (K.collar.push_boundary
        (K.boundary_of_push_mem L hr hδ hw.le hwδ hwc (hcap b).1 hs hS' s hs)).1
      obtain ⟨p, ⟨hp, hp2⟩, hpe⟩ := hS'
      obtain ⟨ψ₀, hψ₀, rfl⟩ := K.exists_arch_of_depth_eq_one hr hδ hw.le hwδ hp hp2 (hpe ▸ hd)
      rw [side_mul_capPolar_snd] at hp2
      have hε := hf.width.2
      obtain ⟨j, hj, t, ht, htp⟩ := exists_capTimes_eq (q := q) (b := b) hr hw'
        (χ := ψ₀) ⟨by linarith [hψ₀.1, hδ.2], by linarith [hψ₀.2, hδ.2]⟩ hp2 fun hin => by
          -- a point strictly inside the rectangle is in no ribbon
          obtain ⟨hlo, hhi⟩ := hin
          have hlow := (pole_heights b).2.2.2
          have hmem : ψ₀ ∈ Icc 0 π :=
            ⟨le_trans (Real.arctan_nonneg.2 (by linarith [hlow.1])) hlo.le,
              hhi.le.trans ((Real.arctan_lt_pi_div_two _).le.trans (by linarith [Real.pi_pos]))⟩
          obtain ⟨z, hz, hze⟩ := (line_mem_poleSquare_iff b hr hmem).2 ⟨hlo.le, hhi.le⟩
          obtain ⟨e', top, -, -, hlev⟩ := (L.drawnNetwork hΦd h).strand_plaque
            (L.ribbon (.inr σ)) (L.coupon i₀ d₀) s hs z hz (he.trans (Prod.ext (by
              show _ = L.network.plaque (L.coupon i₀ d₀) z
              rw [L.plaque_coupon, hplaque, Function.comp_apply, hze, ← hpe]
              rfl) rfl))
          have hz1 : side b * poleSquare b z 1 =
              if top then poleTop b else poleBottom b := by
            rw [poleSquare_apply]
            cases b <;> cases top <;> simp [level] at hlev <;>
              simp [hlev, poleTop, poleBottom, side]
          rw [hze] at hz1
          simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, side_mul_capPolar_snd] at hz1
          have hcos := half_le_cos_of_slotAngle (χ := ψ₀)
            ⟨le_trans (Real.arctan_strictMono.monotone (by linarith [hlow.1])) hlo.le, hhi.le⟩
          have htan : r ψ₀ * Real.sin ψ₀ = 2 / 5 * Real.tan ψ₀ := by
            have e1 := congrArg (fun p : ℝ × ℝ => side b * p.2) (line_eq b hr hcos)
            simp only [side_mul_capPolar_snd] at e1
            rw [e1, ← _root_.mul_assoc (side b)]
            cases b <;> simp [side]
          have hψ : ψ₀ = slotAngle (if top then poleTop b else poleBottom b) := by
            rw [slotAngle, ← hz1, htan, ← _root_.mul_assoc, show (5 / 2 * (2 / 5) : ℝ) = 1 by
              norm_num, _root_.one_mul, Real.arctan_tan (by linarith [hmem.1, Real.pi_pos])
              (hhi.trans (Real.arctan_lt_pi_div_two _))]
          rw [hψ] at hlo hhi
          cases b <;> cases top <;>
            simp [poleTop, poleBottom, poleLow] at hlo hhi
      exact ⟨j, t, ht, he.trans (Prod.ext (hpe.symm.trans (congrArg (Y.cap b) htp.symm)) rfl)⟩
  · intro j t ht
    obtain ⟨hS, hin⟩ := hwin j t ht
    refine ⟨⟨_, ⟨hin.1.le, hin.2⟩, rfl⟩, ?_, hrun j t ht⟩
    refine lt_of_le_of_ne (D'.isBoundaryDefining.nonneg _) fun h0 => ?_
    exact hin.1.ne (((Y.recolour χ χ').cap_positive b _ (hdisc j t ht)).1.1
      ((D'.isBoundaryDefining.eq_zero_iff _).1 h0.symm))
  · intro c
    obtain ⟨i, d, rfl⟩ := L.exists_coupon c
    have hpl : ∀ z, R.plaque (L.coupon i d) z = (L.piece i).part.plaque d z := fun z =>
      congrFun (L.plaque_coupon i d) z
    by_cases hi : i = i₀
    · subst hi
      refine Or.inr ⟨fun z hz => ?_, _, mem_singleton _, ?_, ?_⟩
      · obtain ⟨h1, h2⟩ := poleSquare_inside b hz
        exact ⟨_, ⟨h1.le, by linarith [hw]⟩, ((hpl z).trans (congrFun (hplaque d) z)).symm⟩
      · exact ((colour_pole χ χ' (hcol _) ((L.kind_coupon i d).trans (hkind d)))).symm
      · refine hcoupon _ fun z => (hpl z).trans (congrFun (hplaque d) z)
    · exact Or.inl fun z hz hS => hi (K.eq_site_of_mem_image L hr hδ hw.le hwδ hwc hreg
        ((L.piece i).part.plaque_mem_image d hz) (hpl z ▸ hS))
  · rintro _ rfl
    have hpl : ∀ z, R.plaque (L.coupon i₀ d₀) z = Y.capDraw b (poleSquare b z) := fun z =>
      (congrFun (L.plaque_coupon i₀ d₀) z).trans (congrFun (hplaque d₀) z)
    refine ⟨L.coupon i₀ d₀, ?_, fun z hz => ?_, ?_⟩
    · exact ((colour_pole χ χ' (hcol _) ((L.kind_coupon i₀ d₀).trans (hkind d₀)))).symm
    · obtain ⟨h1, h2⟩ := poleSquare_inside b hz
      exact ⟨_, ⟨h1.le, by linarith [hw]⟩, (hpl z).symm⟩
    · exact hcoupon _ hpl

end CapCollar

end IntervalCut

end DefectTQFT.FRS

end
