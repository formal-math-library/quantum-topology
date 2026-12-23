/-
Homeomorphisms supported in a disc are isotopic to the identity with support in the disc.
-/
import Canon.Lemmas.MarkedSurface.Moves.Crosscut
import Canon.Lemmas.MarkedSurface.Moves.VertexHalfPlanar
import Canon.Lemmas.MarkedSurface.Moves.ChartHomeomorph
import Canon.Topology.IsotopyClasses
import Canon.Surface.MappingClassGroup

/-!
# Homeomorphisms supported in a disc

The Alexander trick in the forms needed for isotopies of markings: a homeomorphism which moves
only points of a small disc, of a chart or of the interior, or of a half disc at the boundary
which it fixes on the boundary line, is isotopic to the identity through homeomorphisms of the
same kind.

## Main results

* `BordismPresentation.Markings.exists_planeFamily`: the Alexander family in the plane.
* `BordismPresentation.Markings.isotopicThrough_of_planarChart`,
  `BordismPresentation.Markings.isotopicThrough_of_halfPlanarChart`: charts.
* `BordismPresentation.Markings.isotopicThrough_of_isDisk`: embedded discs.
-/

open Set Metric Topology Filter MarkedSurface

noncomputable section

namespace BordismPresentation.Markings

/-- **The Alexander family of a homeomorphism of the plane supported in a disc.**  Every stage is
supported in the disc, and fixes each point all of whose positive multiples are fixed. -/
theorem exists_planeFamily (g : ℂ ≃ₜ ℂ) {r : ℝ} (hg : ∀ z : ℂ, r ≤ ‖z‖ → g z = z) :
    ∃ F : unitInterval → ℂ ≃ₜ ℂ, Continuous (fun p : unitInterval × ℂ => F p.1 p.2) ∧
      (∀ z, F 0 z = z) ∧ (∀ z, F 1 z = g z) ∧ (∀ t z, r ≤ ‖z‖ → F t z = z) ∧
      ∀ z : ℂ, (∀ s : ℝ, 0 < s → g (s • z) = s • z) → ∀ t, F t z = z := by
  set fam : (ℂ ≃ₜ ℂ) → ℝ → ℂ → ℂ := fun k t z => z + t • (k (t⁻¹ • z) - t⁻¹ • z) with hfam
  have hne : ∀ (k : ℂ ≃ₜ ℂ) {t : ℝ}, t ≠ 0 → ∀ z, fam k t z = t • k (t⁻¹ • z) := by
    intro k t ht z
    simp only [hfam, smul_sub, smul_inv_smul₀ ht, add_sub_cancel]
  have hzero : ∀ (k : ℂ ≃ₜ ℂ) z, fam k 0 z = z := fun k z => by simp [hfam]
  have hcont : ∀ k : ℂ ≃ₜ ℂ, (∀ z : ℂ, r ≤ ‖z‖ → k z = z) →
      Continuous fun p : ℝ × ℂ => fam k p.1 p.2 := by
    intro k hk
    obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn
      (f := fun z => k z - z) (k.continuous.sub continuous_id).continuousOn
    have hbd : ∀ z, ‖k z - z‖ ≤ max B 0 := fun z => by
      rcases le_total ‖z‖ r with h | h
      · exact (hB z (mem_closedBall_zero_iff.2 h)).trans (le_max_left _ _)
      · simp [hk z h]
    refine continuous_snd.add ?_
    rw [continuous_iff_continuousAt]
    rintro ⟨t₀, x₀⟩
    rcases eq_or_ne t₀ 0 with rfl | ht
    · show Tendsto (fun p : ℝ × ℂ => p.1 • (k (p.1⁻¹ • p.2) - p.1⁻¹ • p.2)) (𝓝 (0, x₀))
        (𝓝 ((0 : ℝ) • (k ((0 : ℝ)⁻¹ • x₀) - (0 : ℝ)⁻¹ • x₀)))
      rw [zero_smul]
      exact Tendsto.zero_smul_isBoundedUnder_le (continuous_fst.tendsto' _ _ rfl)
        (isBoundedUnder_of ⟨max B 0, fun p => hbd _⟩)
    · have hi : ContinuousAt (fun p : ℝ × ℂ => p.1⁻¹ • p.2) (t₀, x₀) :=
        (ContinuousAt.comp (f := fun p : ℝ × ℂ => p.1) (g := fun t : ℝ => t⁻¹)
          (continuousAt_inv₀ ht) continuousAt_fst).smul continuousAt_snd
      exact continuousAt_fst.smul (((k.continuous.continuousAt).comp hi).sub hi)
  have hg' : ∀ z : ℂ, r ≤ ‖z‖ → g.symm z = z := fun z hz => by rw [g.symm_apply_eq, hg z hz]
  have hinv : ∀ (k k' : ℂ ≃ₜ ℂ), (∀ z, k (k' z) = z) → ∀ t z, fam k t (fam k' t z) = z := by
    intro k k' hkk t z
    rcases eq_or_ne t 0 with rfl | ht
    · rw [hzero, hzero]
    · rw [hne k ht, hne k' ht, inv_smul_smul₀ ht, hkk, smul_inv_smul₀ ht]
  let F : unitInterval → ℂ ≃ₜ ℂ := fun t =>
    { toFun := fam g t
      invFun := fam g.symm t
      left_inv := hinv g.symm g g.symm_apply_apply t
      right_inv := hinv g g.symm g.apply_symm_apply t
      continuous_toFun :=
        (hcont g hg).comp (g := fun p : ℝ × ℂ => fam g p.1 p.2)
          (continuous_const.prodMk continuous_id)
      continuous_invFun :=
        (hcont g.symm hg').comp (g := fun p : ℝ × ℂ => fam g.symm p.1 p.2)
          (continuous_const.prodMk continuous_id) }
  refine ⟨F, (hcont g hg).comp (g := fun p : ℝ × ℂ => fam g p.1 p.2)
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd), hzero g, fun z => ?_,
    fun t z hz => ?_, fun z hz t => ?_⟩
  · show fam g ((1 : unitInterval) : ℝ) z = g z
    rw [hne g (by simp) z]
    simp
  · show fam g t z = z
    rcases eq_or_ne (t : ℝ) 0 with h | h
    · rw [h, hzero]
    · have ht : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm h)
      have h1 : r ≤ ‖(t : ℝ)⁻¹ • z‖ := by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg t.2.1]
        exact hz.trans (le_mul_of_one_le_left (norm_nonneg z) ((one_le_inv₀ ht).2 t.2.2))
      rw [hne g h, hg _ h1, smul_inv_smul₀ h]
  · show fam g t z = z
    rcases eq_or_ne (t : ℝ) 0 with h | h
    · rw [h, hzero]
    · rw [hne g h, hz _ (inv_pos.2 (lt_of_le_of_ne t.2.1 (Ne.symm h))), smul_inv_smul₀ h]

variable {S : Type*} [TopologicalSpace S] [T2Space S]

/-- A family supported in a compact part of a chart implants to an isotopy fixing the rest of the
space and each set on which the family is constant. -/
theorem isotopicThrough_of_chartFamily {Y : Type*} [TopologicalSpace Y]
    (e : OpenPartialHomeomorph S Y) {C : Set Y} (hC : IsCompact C) (hCt : C ⊆ e.target)
    (G : unitInterval → Y ≃ₜ Y) (hG : Continuous fun p : unitInterval × Y => G p.1 p.2)
    (hsupp : ∀ t z, z ∉ C → G t z = z) (h0 : ∀ z, G 0 z = z) {Z : Set S}
    (hZ : ∀ x ∈ Z, x ∈ e.source → ∀ t, G t (e x) = e x) {u : S ≃ₜ S}
    (hu : ∀ x, x ∉ e.symm '' C → u x = x) (hu1 : ∀ x ∈ e.source, u x = e.symm (G 1 (e x))) :
    Homeomorph.IsotopicThrough (Homeomorph.fixing ((e.symm '' C)ᶜ ∪ Z)) u 1 := by
  obtain ⟨h, hh, hh0, hfix, hform⟩ := exists_isotopy_of_chart e hC hCt (fun t => G t)
    (fun t => (G t).symm) hG (fun t => (G t).symm.continuous) (fun t => (G t).symm_apply_apply)
    (fun t => (G t).apply_symm_apply) hsupp h0
  refine (Homeomorph.isotopicThrough_iff.2 ⟨⟨_, hh⟩, fun x => ?_, fun x => ?_, fun t =>
    ⟨h t, ?_, fun x => rfl⟩⟩).symm
  · exact congrArg (fun k : S ≃ₜ S => k x) hh0
  · show h 1 x = u x
    by_cases hx : x ∈ e.symm '' C
    · obtain ⟨z, hz, rfl⟩ := hx
      rw [hform 1 _ (e.map_target (hCt hz)), hu1 _ (e.map_target (hCt hz))]
    · rw [hfix 1 x hx, hu x hx]
  · rintro x (hx | hx)
    · exact hfix t x hx
    · by_cases hxs : x ∈ e.source
      · rw [hform t x hxs, hZ x hx hxs t, e.left_inv hxs]
      · exact hfix t x fun ⟨z, hz, hzx⟩ => hxs (hzx ▸ e.map_target (hCt hz))

/-- A homeomorphism which fixes every point outside a closed disc of a planar chart is isotopic
to the identity through homeomorphisms of this kind. -/
theorem isotopicThrough_of_planarChart (e : OpenPartialHomeomorph S ℂ) {r : ℝ}
    (hr : closedBall 0 r ⊆ e.target) {u : S ≃ₜ S}
    (hu : ∀ x, x ∉ e.symm '' ball 0 r → u x = x) :
    Homeomorph.IsotopicThrough (Homeomorph.fixing (e.symm '' closedBall 0 r)ᶜ) u 1 := by
  have hC := isCompact_closedBall (0 : ℂ) r
  have hKs : e.symm '' closedBall 0 r ⊆ e.source := by
    rintro _ ⟨z, hz, rfl⟩
    exact e.map_target (hr hz)
  have huK : ∀ x, x ∉ e.symm '' closedBall 0 r → u x = x := fun x hx =>
    hu x fun h => hx (image_mono ball_subset_closedBall h)
  have hK : IsCompact (e.symm '' closedBall 0 r) :=
    hC.image_of_continuousOn (e.continuousOn_symm.mono hr)
  obtain ⟨g, hg, hge⟩ := exists_homeomorph_implant_of_chart e.symm hK hKs u huK
  have hgb : ∀ z : ℂ, r ≤ ‖z‖ → g z = z := fun z hz => by
    by_cases hzt : z ∈ e.target
    · obtain ⟨hgt, h⟩ := hge z hzt
      have hzu : u (e.symm z) = e.symm z := hu _ fun ⟨w, hw, hwz⟩ => by
        have := e.symm.injOn (hr (ball_subset_closedBall hw)) hzt hwz
        exact absurd (mem_ball_zero_iff.1 hw) (not_lt.2 (this ▸ hz))
      rw [hzu] at h
      exact e.symm.injOn hgt hzt h
    · refine hg z ?_
      rintro ⟨x, hx, rfl⟩
      exact hzt (e.map_source (hKs hx))
  obtain ⟨F, hF, hF0, hF1, hFr, -⟩ := exists_planeFamily g hgb
  have h := isotopicThrough_of_chartFamily e hC hr F hF
    (fun t z hz => hFr t z (le_of_lt (not_le.1 fun h => hz (mem_closedBall_zero_iff.2 h)))) hF0
    (Z := ∅) (fun x hx => absurd hx (notMem_empty x)) (u := u) huK fun x hx => by
      obtain ⟨hgt, h⟩ := hge (e x) (e.map_source hx)
      rw [e.left_inv hx] at h
      rw [hF1, h]
  rwa [union_empty] at h

/-- The projection of the plane onto the closed upper half plane. -/
def halfProj (z : ℂ) : halfPlane :=
  ⟨(z.re : ℂ) + (max z.im 0 : ℝ) * Complex.I,
    show (0 : ℝ) ≤ ((z.re : ℂ) + (max z.im 0 : ℝ) * Complex.I).im by simp⟩

/-- The projection is continuous. -/
theorem continuous_halfProj : Continuous halfProj := by
  exact Continuous.subtype_mk (by fun_prop) _

/-- On the half plane the projection is the identity. -/
theorem halfProj_of_nonneg {z : ℂ} (hz : 0 ≤ z.im) : (halfProj z : ℂ) = z := by
  simp [halfProj, max_eq_left hz, Complex.re_add_im]

/-- A homeomorphism of the half plane fixed on the line extends by the identity to the plane. -/
theorem exists_plane_extension (g : halfPlane ≃ₜ halfPlane)
    (hg : ∀ w : halfPlane, (w : ℂ).im = 0 → g w = w) :
    ∃ k : ℂ ≃ₜ ℂ, (∀ z : ℂ, z.im ≤ 0 → k z = z) ∧ ∀ w : halfPlane, k w = (g w : ℂ) := by
  set ext : (halfPlane ≃ₜ halfPlane) → ℂ → ℂ := fun k z =>
    (k (halfProj z) : ℂ) + (z - (halfProj z : ℂ)) with hext
  have hpos : ∀ (k : halfPlane ≃ₜ halfPlane) (w : halfPlane), ext k w = (k w : ℂ) := by
    intro k w
    have h : halfProj (w : ℂ) = w := Subtype.ext (halfProj_of_nonneg w.2)
    simp [hext, h]
  have hneg : ∀ k : halfPlane ≃ₜ halfPlane, (∀ w : halfPlane, (w : ℂ).im = 0 → k w = w) →
      ∀ z : ℂ, z.im ≤ 0 → ext k z = z := by
    intro k hk z hz
    have h : k (halfProj z) = halfProj z := hk _ (by simp [halfProj, max_eq_right hz])
    simp [hext, h]
  have hg' : ∀ w : halfPlane, (w : ℂ).im = 0 → g.symm w = w := fun w hw => by
    rw [g.symm_apply_eq, hg w hw]
  have hcont : ∀ k : halfPlane ≃ₜ halfPlane, Continuous (ext k) := fun k =>
    (continuous_subtype_val.comp (k.continuous.comp continuous_halfProj)).add
      (continuous_id.sub (continuous_subtype_val.comp continuous_halfProj))
  have hinv : ∀ k k' : halfPlane ≃ₜ halfPlane, (∀ w : halfPlane, (w : ℂ).im = 0 → k w = w) →
      (∀ w : halfPlane, (w : ℂ).im = 0 → k' w = w) → (∀ w, k (k' w) = w) →
      ∀ z, ext k (ext k' z) = z := by
    intro k k' hk hk' hkk z
    rcases le_total z.im 0 with hz | hz
    · rw [hneg k' hk' z hz, hneg k hk z hz]
    · have h := hpos k' ⟨z, hz⟩
      simp only at h
      rw [h, hpos, hkk]
  exact ⟨⟨⟨ext g, ext g.symm, hinv g.symm g hg' hg g.symm_apply_apply,
    hinv g g.symm hg hg' g.apply_symm_apply⟩, hcont g, hcont g.symm⟩, hneg g hg, hpos g⟩

/-- The closed half discs are compact. -/
theorem isCompact_halfDisc (r : ℝ) : IsCompact {w : halfPlane | ‖(w : ℂ)‖ ≤ r} := by
  have h : IsClosed halfPlane := isClosed_le continuous_const Complex.continuous_im
  have e : {w : halfPlane | ‖(w : ℂ)‖ ≤ r} = Subtype.val ⁻¹' closedBall (0 : ℂ) r := by
    ext w
    simp
  rw [e]
  exact h.isClosedEmbedding_subtypeVal.isCompact_preimage (isCompact_closedBall 0 r)

/-- A homeomorphism which fixes every point outside a half disc of a half-planar chart and every
point of the bounding line is isotopic to the identity through such homeomorphisms. -/
theorem isotopicThrough_of_halfPlanarChart (e : OpenPartialHomeomorph S halfPlane) {r : ℝ}
    (hr : {w : halfPlane | ‖(w : ℂ)‖ ≤ r} ⊆ e.target) {u : S ≃ₜ S}
    (hu : ∀ x, x ∉ e.symm '' {w : halfPlane | ‖(w : ℂ)‖ < r} → u x = x)
    (hline : ∀ x ∈ e.source, (e x : ℂ).im = 0 → u x = x) :
    Homeomorph.IsotopicThrough
      (Homeomorph.fixing ((e.symm '' {w : halfPlane | ‖(w : ℂ)‖ ≤ r})ᶜ ∪
        {x | x ∈ e.source ∧ (e x : ℂ).im = 0})) u 1 := by
  have hC := isCompact_halfDisc r
  set C := {w : halfPlane | ‖(w : ℂ)‖ ≤ r} with hCdef
  have hKs : e.symm '' C ⊆ e.source := by
    rintro _ ⟨z, hz, rfl⟩
    exact e.map_target (hr hz)
  have huK : ∀ x, x ∉ e.symm '' C → u x = x := fun x hx =>
    hu x fun h => hx (by
      obtain ⟨w, hw, rfl⟩ := h
      exact ⟨w, le_of_lt (show ‖(w : ℂ)‖ < r from hw), rfl⟩)
  have hK : IsCompact (e.symm '' C) := hC.image_of_continuousOn (e.continuousOn_symm.mono hr)
  obtain ⟨g, hg, hge⟩ := exists_homeomorph_implant_of_chart e.symm hK hKs u huK
  have hfix : ∀ w : halfPlane, (r ≤ ‖(w : ℂ)‖ ∨ (w : ℂ).im = 0) → g w = w := fun w hw => by
    by_cases hwt : w ∈ e.target
    · obtain ⟨hgt, h⟩ := hge w hwt
      have hux : u (e.symm w) = e.symm w := by
        rcases hw with hw | hw
        · refine hu _ ?_
          rintro ⟨v, hv, hvw⟩
          have hv' : ‖(v : ℂ)‖ < r := hv
          have := e.symm.injOn (hr (le_of_lt hv')) hwt hvw
          exact absurd hv' (not_lt.2 (this ▸ hw))
        · refine hline _ (e.map_target hwt) ?_
          rw [e.right_inv hwt]
          exact hw
      rw [hux] at h
      exact e.symm.injOn hgt hwt h
    · refine hg w ?_
      rintro ⟨x, hx, rfl⟩
      exact hwt (e.map_source (hKs hx))
  obtain ⟨k, hklow, hkpos⟩ := exists_plane_extension g fun w hw => hfix w (Or.inr hw)
  have hkr : ∀ z : ℂ, r ≤ ‖z‖ → k z = z := fun z hz => by
    rcases le_total z.im 0 with h | h
    · exact hklow z h
    · have := hkpos ⟨z, h⟩
      simp only at this
      rw [this, hfix ⟨z, h⟩ (Or.inl hz)]
  obtain ⟨F, hF, hF0, hF1, hFr, hFc⟩ := exists_planeFamily k hkr
  have hFlow : ∀ t (z : ℂ), z.im ≤ 0 → F t z = z := fun t z hz => hFc z (fun s hs => hklow _ (by
    rw [Complex.smul_im, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos hs.le hz)) t
  let G : unitInterval → halfPlane ≃ₜ halfPlane := fun t =>
    (F t).subtype fun z => by
      have h := VertexArcs.image_halfPlane_eq (hFlow t)
      constructor
      · exact fun hz => h.subset (mem_image_of_mem _ hz)
      · intro hz
        obtain ⟨y, hy, hyz⟩ := h.superset hz
        exact (F t).injective hyz ▸ hy
  refine isotopicThrough_of_chartFamily e hC hr G ?_ ?_ (fun w => Subtype.ext (hF0 w)) ?_ huK ?_
  · exact Continuous.subtype_mk
      (hF.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))) _
  · exact fun t w hw => Subtype.ext (hFr t w (le_of_lt (not_le.1 hw)))
  · exact fun x hx _ t => Subtype.ext (hFlow t _ (le_of_eq hx.2))
  · intro x hx
    obtain ⟨hgt, h⟩ := hge (e x) (e.map_source hx)
    rw [e.left_inv hx] at h
    have e1 : G 1 (e x) = g (e x) := Subtype.ext ((hF1 _).trans (hkpos _))
    rw [e1, h]

/-- A homeomorphism which fixes every point outside an embedded disc with open inside, and the
circle, is isotopic to the identity through such homeomorphisms. -/
theorem isotopicThrough_of_isDisk {B C : Set S} (hB : IsDisk B C) (hBo : IsOpen (B \ C))
    {u : S ≃ₜ S} (hu : ∀ x, x ∉ B \ C → u x = x) :
    Homeomorph.IsotopicThrough (Homeomorph.fixing (B \ C)ᶜ) u 1 := by
  obtain ⟨f, hf, rfl, rfl⟩ := hB
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  have hBu : ∀ x, u x ∈ range f ↔ x ∈ range f := fun x => by
    by_cases hx : x ∈ range f \ f '' {z | ‖(z : ℂ)‖ = 1}
    · refine iff_of_true (by_contra fun hxu => ?_) hx.1
      have h := hu (u x) fun h => hxu h.1
      rw [u.injective h] at hxu
      exact hxu hx.1
    · rw [hu x hx]
  set e := hf.toHomeomorph with he
  let k : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1 :=
    (e.trans ((u.subtype fun x => (hBu x).symm))).trans e.symm
  have hfk : ∀ z, f (k z) = u (f z) := fun z =>
    congrArg Subtype.val (e.apply_symm_apply (u.subtype (fun x => (hBu x).symm) (e z)))
  have hk : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → k z = z := fun z hz =>
    hf.injective ((hfk z).trans (hu _ fun h => h.2 ⟨z, hz, rfl⟩))
  obtain ⟨F, hF0, hF1, hFh, hFs⟩ := Homeomorph.exists_isotopy_of_forall_norm_eq_one k hk
  have hFc : Continuous (discExtend f hf F) := continuous_discExtend f hf hBo F.continuous hFs
  have key : ∀ t, ∃ v ∈ Homeomorph.fixing (range f \ f '' {z | ‖(z : ℂ)‖ = 1})ᶜ,
      ∀ x, v x = discExtend f hf F (t, x) := by
    intro t
    obtain ⟨v, hv, hvf⟩ := exists_homeomorph_of_isEmbedding_closedBall f hf hBo
      ((hFh t).homeomorph _) fun z hz => hFs t z hz
    refine ⟨v, fun x hx => hvf x hx, fun x => ?_⟩
    by_cases hx : x ∈ range f
    · obtain ⟨z, rfl⟩ := hx
      rw [hv, discExtend_apply]
      rfl
    · rw [hvf x fun h => hx h.1, discExtend, dif_neg (show x ∉ range f from hx)]
  refine (Homeomorph.isotopicThrough_iff.2 ⟨⟨_, hFc⟩, fun x => ?_, fun x => ?_, key⟩).symm
  · by_cases hx : x ∈ range f
    · obtain ⟨z, rfl⟩ := hx
      show discExtend f hf F (0, f z) = f z
      rw [discExtend_apply, hF0]
    · show discExtend f hf F (0, x) = x
      rw [discExtend, dif_neg (show x ∉ range f from hx)]
  · by_cases hx : x ∈ range f
    · obtain ⟨z, rfl⟩ := hx
      show discExtend f hf F (1, f z) = u (f z)
      rw [discExtend_apply, hF1, hfk]
    · show discExtend f hf F (1, x) = u x
      rw [discExtend, dif_neg (show x ∉ range f from hx), hu x fun h => hx h.1]

end BordismPresentation.Markings
