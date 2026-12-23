/-
An isotopy of the world sheet which clears the surroundings of one bulk field.
-/
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Bulk.FieldShadow
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Bulk.PlainColumn
import Canon.Lemmas.DefectTQFT.FRS.SurfacePairs

/-!
# Clearing one bulk field

In the chart of a bulk insertion of a network of the prescription an isotopy straightens the
middle and the outgoing ribbon at the field and spreads a small neighbourhood of the square over
the rectangle of a new frame, in which the field and the vertical ribbons are as before.

## Main results

* `DefectTQFT.FRS.Network.exists_clearing`: the isotopy and the frame.
-/

open CategoryTheory MonoidalCategory MonObj Set Filter Function
open RibbonGraphB (unitSquare level)
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}

omit [RightRigidCategory C] in
/-- Positive multiples of the vectors of a positive pair form a positive pair. -/
theorem IsPositivePair.pos_smul {p : X.carrier} {u v : TangentSpace (𝓡∂ 2) p} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (h : IsPositivePair X.orientation p u v) :
    IsPositivePair X.orientation p (a • u) (b • v) := by
  obtain ⟨σ, -, hσ⟩ := exists_sign_isPositivePair X.orientation p
  rw [hσ] at h ⊢
  have e : area (tangentCoord (a • u)) (tangentCoord (b • v)) =
      a * b * area (tangentCoord u) (tangentCoord v) := by
    show area (a • tangentCoord u) (b • tangentCoord v) = _
    simp only [area, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [e]
  nlinarith [mul_pos (mul_pos ha hb) h]

omit [RightRigidCategory C] in
/-- A chart read through increasing maps of the axes is a frame. -/
theorem exists_frame_of_chart {b : X.Bulk} {Φ : ℝ × ℝ → X.carrier} {O : Set (ℝ × ℝ)}
    (hO : IsOpen O) (hinj : InjOn Φ O) (hsm : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ Φ O)
    (hint : MapsTo Φ O ((𝓡∂ 2).interior X.carrier))
    (hpos : ∀ q ∈ O, IsPositivePair X.orientation (Φ q)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) Φ q (1, 0)) (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) Φ q (0, 1)))
    (h0 : Φ (0, 0) = X.bulkPt b)
    (hgerm : ∃ a > (0 : ℝ), (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) Φ (0, 0) (0, 1) :
      EuclideanSpace ℝ (Fin 2)) = a • (X.bulkVec b : EuclideanSpace ℝ (Fin 2)))
    {c₁ c₂ : ℝ → ℝ} (hc₁ : ContDiff ℝ ∞ c₁) (hc₂ : ContDiff ℝ ∞ c₂) (hd₁ : ∀ x, 0 < deriv c₁ x)
    (hd₂ : ∀ x, 0 < deriv c₂ x) (hid₁ : ∀ x ∈ Icc (0 : ℝ) 4, c₁ x = x ∧ deriv c₁ x = 1)
    (hid₂ : ∀ y ∈ Icc (0 : ℝ) 2, c₂ y = y ∧ deriv c₂ y = 1)
    (hrect : ∀ q ∈ frameRect, (c₁ q.1, c₂ q.2) ∈ O) :
    ∃ F : BulkFrame X b, (∀ q, F q = Φ (c₁ q.1, c₂ q.2)) ∧ F '' F.dom ⊆ Φ '' O ∧
      ∀ q ∈ Icc (0 : ℝ) 4 ×ˢ Icc (0 : ℝ) 2, F q = Φ q ∧
        ∀ v, F.diff q v = (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) Φ q v : EuclideanSpace ℝ (Fin 2)) := by
  set cc : ℝ × ℝ → ℝ × ℝ := fun q => (c₁ q.1, c₂ q.2) with hcc
  have hccs : ContDiff ℝ ∞ cc := (hc₁.comp contDiff_fst).prodMk (hc₂.comp contDiff_snd)
  have hd : ∀ q, HasFDerivAt cc ((deriv c₁ q.1 • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (deriv c₂ q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)) q := fun q =>
    (((hc₁.differentiable (by simp) q.1).hasDerivAt).comp_hasFDerivAt q hasFDerivAt_fst).prodMk
      (((hc₂.differentiable (by simp) q.2).hasDerivAt).comp_hasFDerivAt q hasFDerivAt_snd)
  have hccinj : Function.Injective cc := fun q q' h => Prod.ext
    ((strictMono_of_deriv_pos hd₁).injective (congrArg Prod.fst h))
    ((strictMono_of_deriv_pos hd₂).injective (congrArg Prod.snd h))
  have hdiff : ∀ q, cc q ∈ O → ∀ v : ℝ × ℝ,
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (fun q => Φ (cc q)) q v : EuclideanSpace ℝ (Fin 2)) =
        mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) Φ (cc q) (deriv c₁ q.1 * v.1, deriv c₂ q.2 * v.2) := by
    intro q hq v
    refine (mfderiv_comp_apply q (g := Φ) (f := cc)
      ((hsm.contMDiffAt (hO.mem_nhds hq)).mdifferentiableAt (by simp))
      (hd q).hasMFDerivAt.mdifferentiableAt v).trans ?_
    rw [(hd q).hasMFDerivAt.mfderiv]
    rfl
  have hid : ∀ q ∈ Icc (0 : ℝ) 4 ×ˢ Icc (0 : ℝ) 2, cc q = q := fun q hq =>
    Prod.ext (hid₁ _ hq.1).1 (hid₂ _ hq.2).1
  have h00 : ((0, 0) : ℝ × ℝ) ∈ Icc (0 : ℝ) 4 ×ˢ Icc (0 : ℝ) 2 := by norm_num
  have hO0 : ((0, 0) : ℝ × ℝ) ∈ O := hid _ h00 ▸ hrect _ (by norm_num [frameRect])
  refine ⟨{
    toFun := fun q => Φ (cc q)
    dom := cc ⁻¹' O
    isOpen_dom := hO.preimage hccs.continuous
    rect_subset := hrect
    contMDiffOn := hsm.comp hccs.contMDiff.contMDiffOn (Subset.refl _)
    injOn := fun q hq q' hq' h => hccinj (hinj hq hq' h)
    mapsTo_interior := fun q hq => hint hq
    positive := fun q hq => ?_
    map_zero := by rw [hid _ h00]; exact h0
    germ := ?_ }, fun q => rfl, image_subset_iff.2 fun q hq => mem_image_of_mem Φ hq,
    fun q hq => ⟨congrArg Φ (hid q hq), fun v => ?_⟩⟩
  · have h := IsPositivePair.pos_smul (hd₁ q.1) (hd₂ q.2) (hpos _ hq)
    convert h using 1
    · refine (hdiff q hq (1, 0)).trans (Eq.trans ?_ (ContinuousLinearMap.map_smul
        (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) Φ (cc q)) (deriv c₁ q.1) ((1, 0) : ℝ × ℝ)))
      exact congrArg _ (Prod.ext rfl (show deriv c₂ q.2 * 0 = deriv c₁ q.1 * 0 by simp))
    · refine (hdiff q hq (0, 1)).trans (Eq.trans ?_ (ContinuousLinearMap.map_smul
        (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) Φ (cc q)) (deriv c₂ q.2) ((0, 1) : ℝ × ℝ)))
      exact congrArg _ (Prod.ext (show deriv c₁ q.1 * 0 = deriv c₂ q.2 * 0 by simp) rfl)
  · obtain ⟨a, ha, e⟩ := hgerm
    refine ⟨a, ha, (hdiff _ (by rw [hid _ h00]; exact hO0) _).trans ?_⟩
    rw [(hid₁ 0 (by norm_num)).2, (hid₂ 0 (by norm_num)).2, hid _ h00]
    simpa using e
  · refine (hdiff q (hrect q ?_) v).trans ?_
    · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hq
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    rw [(hid₁ _ hq.1).2, (hid₂ _ hq.2).2, hid q hq]
    simp

namespace Network

/-- **Clearing one bulk field** in the chart of its insertion. -/
theorem exists_clearing {N : Network X} {h : X.carrier → ℝ} {depth : X.carrier → ℝ}
    {proj : X.carrier → X.carrier} (ha : N.IsAssembled) (hd : IsCollar depth proj)
    (hs : N.IsShiftedBoundary depth proj)
    (hslice : ∀ r, N.IsPlanar r → ∀ s ∈ Icc (0 : ℝ) 1, (N.strand r s).2 = 0) {b : X.Bulk}
    {c : Fin N.graph.coupons} (hk : N.kind c = .bulkField b)
    {Φ : ℝ × ℝ → X.carrier} {O : Set (ℝ × ℝ)} (hO : IsOpen O)
    (hsub : Icc (0 : ℝ) 4 ×ˢ Icc (0 : ℝ) 2 ⊆ O) (hinj : InjOn Φ O)
    (hsm : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ Φ O)
    (hint : MapsTo Φ O ((𝓡∂ 2).interior X.carrier))
    (hpos : ∀ q ∈ O, IsPositivePair X.orientation (Φ q)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) Φ q (1, 0)) (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) Φ q (0, 1)))
    (h0 : Φ (0, 0) = X.bulkPt b)
    (hgerm : ∃ a > (0 : ℝ), (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) Φ (0, 0) (0, 1) :
      EuclideanSpace ℝ (Fin 2)) = a • (X.bulkVec b : EuclideanSpace ℝ (Fin 2)))
    (hpl : ∀ q ∈ unitSquare, N.plaque c q = Φ (4 * q.1, 1 + q.2))
    (hcol : ∀ above r, N.IsVertical b above r →
      IsColumn h (X.bulkPt b) Φ above (N.strand r) (N.framing r)) :
    ∃ (Ψ : Clasper.SupportedIsotopy (𝓡∂ 2) X.carrier) (F : BulkFrame X b)
      (place : ℝ × ℝ → ℝ),
      Ψ.support ⊆ Φ '' O ∧ F '' F.dom ⊆ Φ '' O ∧
      (∀ above r, N.IsVertical b above r →
        ∀ᶠ x in 𝓝 (N.strand r 1).1, ∀ t, Ψ.toFun t x = x) ∧
      (∀ q ∈ unitSquare, N.plaque c q = F (4 * q.1, 1 + q.2)) ∧
      (∀ above r, N.IsVertical b above r →
        IsPlainColumn h F above (N.strand r) (N.framing r)) ∧
      ContDiff ℝ ∞ place ∧
      (∀ q ∈ unitSquare, Ψ.toFun 1 (N.plaque c q) = N.plaque c (place q, q.2)) ∧
      (∀ y ∈ Icc (0 : ℝ) 1, place (0, y) = 0 ∧ place (1, y) = 1 ∧
        StrictMonoOn (fun x => place (x, y)) (Icc 0 1)) ∧
      ∀ q ∈ frameRect, ∃ x, Ψ.toFun 1 x = F q ∧ 1 < depth x ∧
        (∀ c', c' ≠ c → x ∉ N.plaque c' '' unitSquare) ∧
        (x ∈ N.shadow ↔ q ∈ fieldRect ∨ q.1 = 2) := by
  have hfr : fieldRect ⊆ Icc (0 : ℝ) 4 ×ˢ Icc (0 : ℝ) 2 := fun q hq =>
    ⟨hq.1, by linarith [hq.2.1], hq.2.2⟩
  have hslot : ∀ above, ((columnSlot above, 1) : ℝ × ℝ) ∈ Icc (0 : ℝ) 4 ×ˢ Icc (0 : ℝ) 2 :=
    fun above => by cases above <;> norm_num [columnSlot]
  have hend : ∀ above r, N.IsVertical b above r → (N.strand r 1).1 = Φ (columnSlot above, 1) := by
    intro above r hr
    obtain ⟨g, -, -, hg1, hpt, -⟩ := hcol above r hr
    rw [hpt 1 (right_mem_Icc.2 zero_le_one), hg1, _root_.mul_one]
    rfl
  obtain ⟨G₁, G₂, U, hG₁, hG₂, hG₁1, hG₂2, hU, hUrect, hUO, hUprop⟩ :=
    exists_fieldShadow ha hd hs hslice hk hO (hfr.trans hsub) hinj hsm hpos hpl hend
  obtain ⟨ψ, c₁, c₂, hψO, hc₁, hc₂, hd₁, hd₂, hid₁, hid₂, hψslot, hψy, hψx, hψrect⟩ :=
    exists_clearPlane hO hsub hU hUrect hG₁ hG₂ hG₁1 hG₂2
  obtain ⟨F, hF, hFdom, hFid⟩ := exists_frame_of_chart hO hinj hsm hint hpos h0 hgerm hc₁ hc₂
    hd₁ hd₂ hid₁ hid₂ fun q hq => (hψrect q hq).1
  have hbij : ∀ q ∈ O, Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) Φ q) := fun q hq =>
    bijective_of_isPositivePair (hpos q hq)
  obtain ⟨Ψ, hΨsupp, hΨ, hΨi⟩ := ψ.exists_push (I := 𝓡∂ 2) hO
    (fun _ _ => BoundarylessManifold.isInteriorPoint) hsm hinj hbij hψO
  have hplF : ∀ q ∈ unitSquare, N.plaque c q = F (4 * q.1, 1 + q.2) := fun q hq => by
    rw [(hFid _ ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, by linarith [hq.2.1],
      by linarith [hq.2.2]⟩).1]
    exact hpl q hq
  have hsquare : ∀ q ∈ unitSquare, ((4 * q.1, 1 + q.2) : ℝ × ℝ) ∈ fieldRect := fun q hq =>
    ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, by linarith [hq.2.1], by linarith [hq.2.2]⟩
  refine ⟨Ψ, F, fun q => (ψ.toFun 1 (4 * q.1, 1 + q.2)).1 / 4, hΨsupp ▸ image_mono hψO, hFdom,
    fun above r hr => ?_, hplF, fun above r hr => ?_, ?_, fun q hq => ?_, fun y hy => ?_,
    fun q hq => ?_⟩
  · obtain ⟨hopen, -⟩ := Clasper.SupportedIsotopy.isOpen_image_of_bijective_mfderiv (I := 𝓡∂ 2)
      hO (fun _ _ => BoundarylessManifold.isInteriorPoint) hsm hbij
    obtain ⟨V, hV, hVo, hVmem⟩ := eventually_nhds_iff.1 (hψslot above)
    have hVimg : IsOpen (Φ '' (O ∩ V)) :=
      (Clasper.SupportedIsotopy.isOpen_image_of_bijective_mfderiv (I := 𝓡∂ 2) (hO.inter hVo)
        (fun _ _ => BoundarylessManifold.isInteriorPoint) (hsm.mono inter_subset_left)
        fun q hq => hbij q hq.1).1
    rw [hend above r hr]
    filter_upwards [hVimg.mem_nhds ⟨_, ⟨hsub (hslot above), hVmem⟩, rfl⟩]
    rintro _ ⟨q, ⟨hqO, hqV⟩, rfl⟩ t
    rw [hΨ t q hqO, hV q hqV t]
  · refine isPlainColumn_of_isColumn F (N.strand_contMDiffOn r) (N.framing_independent r) ?_
    obtain ⟨g, hg, hg0, hg1, hpt, hst, hside, hν⟩ := hcol above r hr
    have hmem : ∀ s ∈ Icc (0 : ℝ) 1, (((if above then (1 : ℝ) else 3) * g s, g s) : ℝ × ℝ) ∈
        Icc (0 : ℝ) 4 ×ˢ Icc (0 : ℝ) 2 := fun s hsI => by
      have h1 : g s ∈ Icc (0 : ℝ) 1 := ⟨hg0 ▸ hg (left_mem_Icc.2 zero_le_one) hsI hsI.1,
        hg1 ▸ hg hsI (right_mem_Icc.2 zero_le_one) hsI.2⟩
      cases above <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
        simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith [h1.1, h1.2]
    refine ⟨g, hg, hg0, hg1, fun s hsI => (hpt s hsI).trans (hFid _ (hmem s hsI)).1.symm, hst,
      hside, fun s hsI => ?_⟩
    obtain ⟨a', b', e, hrest⟩ := hν s hsI
    refine ⟨a', b', e.trans ?_, hrest⟩
    obtain ⟨-, hd'⟩ := hFid _ (hmem s (Ioo_subset_Icc_self hsI))
    exact congrArg₂ (· + ·) (congrArg _ (hd' (1, 0)).symm) (congrArg _ (hd' (0, 1)).symm)
  · have hψs : ContDiff ℝ ∞ (ψ.toFun 1) := (ψ.contMDiff 1).contDiff
    exact ((contDiff_fst.comp (hψs.comp ((contDiff_const.mul contDiff_fst).prodMk
      (contDiff_const.add contDiff_snd)))).div_const _)
  · have hq' := hsquare q hq
    refine (congrArg (Ψ.toFun 1) (hpl q hq)).trans ((hΨ 1 _ (hsub (hfr hq'))).trans ?_)
    have h1 : 0 ≤ (ψ.toFun 1 (4 * q.1, 1 + q.2)).1 ∧ (ψ.toFun 1 (4 * q.1, 1 + q.2)).1 ≤ 4 := by
      obtain ⟨e0, e4, hm⟩ := hψx _ hq'.2
      exact ⟨e0.ge.trans (hm.monotoneOn (by norm_num) hq'.1 hq'.1.1),
        (hm.monotoneOn hq'.1 (by norm_num) hq'.1.2).trans e4.le⟩
    beta_reduce
    rw [hpl ((ψ.toFun 1 (4 * q.1, 1 + q.2)).1 / 4, q.2)
      ⟨⟨div_nonneg h1.1 (by norm_num), (div_le_one (by norm_num)).2 h1.2⟩, hq.2⟩]
    exact congrArg Φ (Prod.ext (by simp; ring) (hψy _ hq'))
  · have hy' : 1 + y ∈ Icc (1 : ℝ) 2 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    obtain ⟨e0, e4, hm⟩ := hψx _ hy'
    refine ⟨by simp [e0], by simp [e4], fun x hx x' hx' hlt => ?_⟩
    exact div_lt_div_of_pos_right (hm ⟨by linarith [hx.1], by linarith [hx.2]⟩
      ⟨by linarith [hx'.1], by linarith [hx'.2]⟩ (by linarith)) (by norm_num)
  · obtain ⟨hcO, hzU, hzstar⟩ := hψrect q hq
    obtain ⟨hdeep, hmiss, hshadow⟩ := hUprop _ hzU
    refine ⟨_, ?_, hdeep, hmiss, hshadow.trans hzstar⟩
    rw [hΨ 1 _ (hUO hzU), ψ.right_inv, hF]

end Network

end DefectTQFT.FRS

end
