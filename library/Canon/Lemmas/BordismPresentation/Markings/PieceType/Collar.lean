/-
A piece is the interior of its core.
-/
import Canon.Lemmas.BordismPresentation.Markings.PieceType.Core
import Canon.Lemmas.Surface.InteriorType

/-!
# A piece as the interior of its core

Pushing each outer band radially outwards, from `1 < |w| ≤ 61/50` to `6/5 < |w| ≤ 61/50`, carries
a piece homeomorphically onto the interior of its core.  So the piece is a closed surface of the
genus of the core with one puncture for each outer side.

## Main results

* `BordismPresentation.Markings.interior_core`
* `BordismPresentation.Markings.IsCore.isOfType_piece`
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter Topology

noncomputable section

namespace BordismPresentation.Markings

open Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {X : ESurface I S} {M : Marking X} {U : Set S} {g : ℕ}
  {T : Finset (Side M)}

/-- The circle of an outer side misses the piece. -/
theorem disjoint_sideCurve_of_isOuter (hU : M.IsAdapted U) {s : Side M} (hs : IsOuter U s) :
    Disjoint (sideCurve s) U := by
  rcases sideCurve_mem s with h | ⟨y, -, h⟩
  · exact (curve_subset_or_disjoint hU h).resolve_left hs.2
  · exact disjoint_left.2 fun x hx hxU => notMem_boundary_of_isAdapted hU hxU
      (connectedComponentIn_subset _ _ (h ▸ hx))

/-- A point of the piece on the closed band of an outer side is outside the unit circle. -/
theorem one_lt_norm_of_mem (hU : M.IsAdapted U) {s : Side M} (hs : IsOuter U s) {w : ℂ}
    (hw : w ∈ closedBand) (hx : sideMap s w ∈ U) : 1 < ‖w‖ :=
  hw.1.lt_of_ne fun e => disjoint_left.1 (disjoint_sideCurve_of_isOuter hU hs)
    (sideMap_mem_sideCurve s e.symm) hx

/-- **The interior of the core.** -/
theorem interior_core (hU : M.IsAdapted U) (hT : IsCore M U g T) :
    interior (core M U) = U \ ⋃ s ∈ T, sideMap s '' {w | 1 ≤ ‖w‖ ∧ ‖w‖ ≤ 6 / 5} := by
  have := X.t2Space
  have hplanar : ∀ x ∈ core M U, IsPlanarAt x := fun x hx =>
    isPlanarAt_of_notMem_boundary X (notMem_boundary_of_isAdapted hU (core_subset hx))
  have hcpt : IsCompact {w : ℂ | 1 ≤ ‖w‖ ∧ ‖w‖ ≤ 6 / 5} :=
    isCompact_closedBand.of_isClosed_subset ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)) fun w hw => ⟨hw.1, hw.2.trans (by norm_num)⟩
  refine Subset.antisymm (fun x hx => ⟨core_subset (interior_subset hx), ?_⟩) ?_
  · intro hmem
    obtain ⟨s, hs, w, ⟨hw₁, hw₂⟩, rfl⟩ := mem_iUnion₂.1 hmem
    have hout := (hT.mem_iff s).1 hs
    have hxK := interior_subset hx
    have h₁ := one_lt_norm_of_mem hU hout ⟨hw₁, hw₂.trans (by norm_num)⟩ (core_subset hxK)
    rcases hw₂.lt_or_eq with h₂ | h₂
    · exact (mem_core.1 hxK).2 s hout ⟨w, ⟨h₁, h₂⟩, rfl⟩
    · rw [← image_isPlanarAt_eq_interior hplanar] at hx
      obtain ⟨⟨y, hy⟩, hp, rfl⟩ := hx
      refine not_isPlanarAt_of_mem_closure_compl hy (hplanar _ hy) ?_ hp
      exact closure_mono (fun y hy hc => (mem_core.1 hc).2 s hout hy)
        (sideMap_mem_closure_band s hw₁ h₂.le)
  · refine interior_maximal (fun x hx => mem_core.2 ⟨hx.1, fun s hs ⟨w, hw, hwx⟩ => hx.2
      (mem_iUnion₂.2 ⟨s, (hT.mem_iff s).2 hs, w, ⟨hw.1.le, hw.2.le⟩, hwx⟩)⟩) ?_
    exact (isOpen_of_isAdapted hU).sdiff (T.finite_toSet.isClosed_biUnion fun s _ =>
      (hcpt.image_of_continuousOn ((continuousOn_sideMap s).mono
        fun w hw => ⟨hw.1, hw.2.trans (by norm_num)⟩)).isClosed)

/-! ### Pushing the bands -/

/-- The radial map with radii changed by `ρ`. -/
def radial (ρ : ℝ → ℝ) (w : ℂ) : ℂ := ((ρ ‖w‖ / ‖w‖ : ℝ) : ℂ) * w

/-- The outward change of radii. -/
def outward (r : ℝ) : ℝ := 6 / 5 + (r - 1) / 11

/-- The inward change of radii. -/
def inward (r : ℝ) : ℝ := 1 + 11 * (r - 6 / 5)

/-- The norm after a radial change. -/
theorem norm_radial {ρ : ℝ → ℝ} {w : ℂ} (hw : w ≠ 0) (hρ : 0 ≤ ρ ‖w‖) :
    ‖radial ρ w‖ = ρ ‖w‖ := by
  rw [radial, norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hρ (norm_nonneg w)),
    div_mul_cancel₀ _ (norm_ne_zero_iff.2 hw)]

/-- Radial changes compose. -/
theorem radial_radial {ρ σ : ℝ → ℝ} {w : ℂ} (hw : w ≠ 0) (hρ : 0 < ρ ‖w‖)
    (h : σ (ρ ‖w‖) = ‖w‖) : radial σ (radial ρ w) = w := by
  have hr : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
  rw [radial, norm_radial hw hρ.le, h, radial, ← mul_assoc, ← Complex.ofReal_mul,
    div_mul_div_cancel₀ hρ.ne', div_self hr, Complex.ofReal_one, one_mul]

/-- A radial change is continuous on the closed band. -/
theorem continuousOn_radial {ρ : ℝ → ℝ} (hρ : Continuous ρ) :
    ContinuousOn (radial ρ) closedBand :=
  (Complex.continuous_ofReal.comp_continuousOn (((hρ.comp continuous_norm).continuousOn).div
    continuous_norm.continuousOn fun _ hw => norm_ne_zero_iff.2 (ne_zero_of_mem_closedBand hw))).mul
    continuousOn_id

open scoped Classical in
/-- Apply `κ` in the bands of the sides in `T`. -/
def collarExt (T : Finset (Side M)) (κ : ℂ → ℂ) (x : S) : S :=
  if h : ∃ p : Side M × ℂ, p.1 ∈ T ∧ 1 < ‖p.2‖ ∧ ‖p.2‖ ≤ 61 / 50 ∧ sideMap p.1 p.2 = x then
    sideMap h.choose.1 (κ h.choose.2)
  else x

/-- In a band `collarExt` is the given map. -/
theorem collarExt_sideMap (κ : ℂ → ℂ) {s : Side M} (hs : s ∈ T) {w : ℂ} (h₁ : 1 < ‖w‖)
    (h₂ : ‖w‖ ≤ 61 / 50) : collarExt T κ (sideMap s w) = sideMap s (κ w) := by
  have h : ∃ p : Side M × ℂ, p.1 ∈ T ∧ 1 < ‖p.2‖ ∧ ‖p.2‖ ≤ 61 / 50 ∧
      sideMap p.1 p.2 = sideMap s w := ⟨(s, w), hs, h₁, h₂, rfl⟩
  rw [collarExt, dif_pos h]
  obtain ⟨hs', h₁', h₂', he⟩ := h.choose_spec
  obtain ⟨e₁, e₂⟩ := eq_of_sideMap_eq ⟨h₁'.le, h₂'⟩ ⟨h₁.le, h₂⟩ h₁' he
  rw [e₁, e₂]

/-- Off the bands `collarExt` is the identity. -/
theorem collarExt_of_notMem (κ : ℂ → ℂ) {x : S} (hx : ∀ s ∈ T, ∀ w : ℂ, 1 < ‖w‖ →
    ‖w‖ ≤ 61 / 50 → sideMap s w ≠ x) : collarExt T κ x = x :=
  dif_neg fun ⟨p, hp, h₁, h₂, he⟩ => hx p.1 hp p.2 h₁ h₂ he

/-- `collarExt` is continuous. -/
theorem continuousOn_collarExt (hU : M.IsAdapted U) (hT : ∀ s ∈ T, IsOuter U s) {κ : ℂ → ℂ}
    (hκ : ContinuousOn κ closedBand) (hfix : ∀ w, ‖w‖ = 61 / 50 → κ w = w) {Y : Set S}
    (hY : Y ⊆ U)
    (hmaps : ∀ s ∈ T, ∀ w ∈ closedBand, sideMap s w ∈ Y → κ w ∈ closedBand) :
    ContinuousOn (collarExt T κ) Y := by
  have := X.t2Space
  classical
  let O : Set ℂ := {w | 1 < ‖w‖ ∧ ‖w‖ < 61 / 50}
  let C : Option {s // s ∈ T} → Set S :=
    fun o => o.elim (⋃ s ∈ T, sideMap s '' O)ᶜ fun s => sideMap s.1 '' closedBand
  have hC : ∀ o, IsClosed (C o) := by
    rintro (_ | s)
    · have hO : IsOpen O := (isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)
      have hOb : O ⊆ closedBand := fun w hw => ⟨hw.1.le, hw.2.le⟩
      refine (isOpen_biUnion fun s _ => isOpen_image_of_injOn hO
        ((continuousOn_sideMap s).mono hOb) ((injOn_sideMap s).mono hOb)
        fun w hw => s.1.2.isPlanarAt (sideMap_mem s hw.1 hw.2.le)).isClosed_compl
    · exact (isCompact_closedBand.image_of_continuousOn (continuousOn_sideMap s.1)).isClosed
  have hpiece : ∀ o, ContinuousOn (collarExt T κ) (Y ∩ C o) := by
    rintro (_ | ⟨s, hs⟩)
    · refine continuousOn_id.congr fun x hx => ?_
      by_cases hex : ∀ s ∈ T, ∀ w : ℂ, 1 < ‖w‖ → ‖w‖ ≤ 61 / 50 → sideMap s w ≠ x
      · exact collarExt_of_notMem κ hex
      push Not at hex
      obtain ⟨s, hs, w, h₁, h₂, rfl⟩ := hex
      have hw : ‖w‖ = 61 / 50 := h₂.eq_of_not_lt fun hlt =>
        hx.2 (mem_iUnion₂.2 ⟨s, hs, w, ⟨h₁, hlt⟩, rfl⟩)
      rw [collarExt_sideMap κ hs h₁ h₂, hfix w hw]
      rfl
    · obtain ⟨e, he⟩ := exists_homeomorph_image isCompact_closedBand (continuousOn_sideMap s)
        (injOn_sideMap s)
      rw [continuousOn_iff_continuous_domRestrict]
      let inv : ↥(Y ∩ C (some ⟨s, hs⟩)) → ↥closedBand := fun x => e.symm ⟨x, x.2.2⟩
      have hinv : ∀ x, sideMap s (inv x) = x := fun x => by
        rw [← he]
        exact congrArg Subtype.val (e.apply_symm_apply _)
      have hic : Continuous inv := e.symm.continuous.comp (continuous_subtype_val.subtype_mk _)
      have hκc : ∀ x, κ (inv x) ∈ closedBand := fun x =>
        hmaps s hs _ (inv x).2 ((hinv x).symm ▸ x.2.1)
      refine (((continuousOn_sideMap s).comp_continuous
        ((hκ.domRestrict).comp hic) hκc)).congr fun x => ?_
      have h₁ := one_lt_norm_of_mem hU (hT s hs) (inv x).2 ((hinv x).symm ▸ hY x.2.1)
      show sideMap s (κ (inv x)) = collarExt T κ x
      rw [← collarExt_sideMap κ hs h₁ (inv x).2.2, hinv]
  have hcov : Y ⊆ ⋃ o, Y ∩ C o := fun x hx => by
    by_cases hb : x ∈ ⋃ s ∈ T, sideMap s '' O
    · obtain ⟨s, hs, w, hw, rfl⟩ := mem_iUnion₂.1 hb
      exact mem_iUnion.2 ⟨some ⟨s, hs⟩, hx, w, ⟨hw.1.le, hw.2.le⟩, rfl⟩
    · exact mem_iUnion.2 ⟨none, hx, hb⟩
  rw [continuousOn_iff_continuous_domRestrict]
  refine LocallyFinite.continuous (f := fun o => (Subtype.val ⁻¹' C o : Set Y))
    (locallyFinite_of_finite _) ?_ (fun o => (hC o).preimage continuous_subtype_val) fun o => ?_
  · refine eq_univ_of_forall fun x => ?_
    obtain ⟨o, -, ho⟩ := mem_iUnion.1 (hcov x.2)
    exact mem_iUnion.2 ⟨o, ho⟩
  · exact (hpiece o).comp continuous_subtype_val.continuousOn fun x hx => ⟨x.2, hx⟩

/-- **A piece has the type of its core**, with punctures for boundary circles. -/
theorem IsCore.isOfType_piece (hT : IsCore M U g T) (hU : M.IsAdapted U) :
    IsOfType ↥U g 0 T.card := by
  have := X.t2Space
  have hout : ∀ s ∈ T, IsOuter U s := fun s hs => (hT.mem_iff s).1 hs
  have hK := interior_core hU hT
  set K := interior (core M U) with hKdef
  have hKU : K ⊆ U := interior_subset.trans core_subset
  have hpos : ∀ {w : ℂ}, 1 < ‖w‖ → w ≠ 0 := fun h => norm_pos_iff.1 (one_pos.trans h)
  -- the bands in the interior of the core start at radius `6/5`
  have hband : ∀ {s}, s ∈ T → ∀ {w}, w ∈ closedBand → sideMap s w ∈ K → 6 / 5 < ‖w‖ := by
    intro s hs w hw hx
    rw [hK] at hx
    exact not_le.1 fun hle => hx.2 (mem_iUnion₂.2 ⟨s, hs, w, ⟨hw.1, hle⟩, rfl⟩)
  have hfix : ∀ {ρ : ℝ → ℝ}, ρ (61 / 50) = 61 / 50 → ∀ w, ‖w‖ = 61 / 50 → radial ρ w = w :=
    fun hρ w hw => by rw [radial, hw, hρ, div_self (by norm_num), Complex.ofReal_one, one_mul]
  have hno : ∀ {r : ℝ}, 1 < r → r ≤ 61 / 50 → 6 / 5 < outward r ∧ outward r ≤ 61 / 50 :=
    fun h₁ h₂ => ⟨by rw [outward]; linarith, by rw [outward]; linarith⟩
  have hni : ∀ {r : ℝ}, 6 / 5 < r → r ≤ 61 / 50 → 1 < inward r ∧ inward r ≤ 61 / 50 :=
    fun h₁ h₂ => ⟨by rw [inward]; linarith, by rw [inward]; linarith⟩
  have houtm : ∀ {w : ℂ}, 1 < ‖w‖ → ‖w‖ ≤ 61 / 50 →
      6 / 5 < ‖radial outward w‖ ∧ ‖radial outward w‖ ≤ 61 / 50 := fun {w} h₁ h₂ => by
    have h := hno h₁ h₂
    rw [norm_radial (hpos h₁) (by linarith)]
    exact h
  have hinm : ∀ {w : ℂ}, 6 / 5 < ‖w‖ → ‖w‖ ≤ 61 / 50 →
      1 < ‖radial inward w‖ ∧ ‖radial inward w‖ ≤ 61 / 50 := fun {w} h₁ h₂ => by
    have h := hni h₁ h₂
    rw [norm_radial (hpos (by linarith)) (by linarith)]
    exact h
  have hf : ∀ x ∈ U, collarExt T (radial outward) x ∈ K := fun x hx => by
    rw [hK]
    by_cases hex : ∀ s ∈ T, ∀ w : ℂ, 1 < ‖w‖ → ‖w‖ ≤ 61 / 50 → sideMap s w ≠ x
    · rw [collarExt_of_notMem _ hex]
      refine ⟨hx, fun hmem => ?_⟩
      obtain ⟨s, hs, w, hw, rfl⟩ := mem_iUnion₂.1 hmem
      have hw' : w ∈ closedBand := ⟨hw.1, hw.2.trans (by norm_num)⟩
      exact hex s hs w (one_lt_norm_of_mem hU (hout s hs) hw' hx) hw'.2 rfl
    push Not at hex
    obtain ⟨s, hs, w, h₁, h₂, rfl⟩ := hex
    rw [collarExt_sideMap _ hs h₁ h₂]
    obtain ⟨h₃, h₄⟩ := houtm h₁ h₂
    refine ⟨(hout s hs).1 (sideMap_mem s (by linarith) h₄), fun hmem => ?_⟩
    obtain ⟨t, -, v, hv, hvw⟩ := mem_iUnion₂.1 hmem
    obtain ⟨-, e⟩ := eq_of_sideMap_eq ⟨by linarith, h₄⟩ ⟨hv.1, hv.2.trans (by norm_num)⟩
      (by linarith) hvw.symm
    rw [e] at h₃
    linarith [hv.2]
  have hg : ∀ x ∈ K, collarExt T (radial inward) x ∈ U := fun x hx => by
    by_cases hex : ∀ s ∈ T, ∀ w : ℂ, 1 < ‖w‖ → ‖w‖ ≤ 61 / 50 → sideMap s w ≠ x
    · rw [collarExt_of_notMem _ hex]
      exact hKU hx
    push Not at hex
    obtain ⟨s, hs, w, h₁, h₂, rfl⟩ := hex
    rw [collarExt_sideMap _ hs h₁ h₂]
    obtain ⟨h₃, h₄⟩ := hinm (hband hs ⟨h₁.le, h₂⟩ hx) h₂
    exact (hout s hs).1 (sideMap_mem s h₃ h₄)
  let e : ↥U ≃ₜ ↥K :=
    { toFun := fun x => ⟨collarExt T (radial outward) x, hf x x.2⟩
      invFun := fun x => ⟨collarExt T (radial inward) x, hg x x.2⟩
      left_inv := fun x => Subtype.ext <| by
        by_cases hex : ∀ s ∈ T, ∀ w : ℂ, 1 < ‖w‖ → ‖w‖ ≤ 61 / 50 → sideMap s w ≠ x
        · simp only [collarExt_of_notMem _ hex]
        push Not at hex
        obtain ⟨s, hs, w, h₁, h₂, hwx⟩ := hex
        obtain ⟨h₃, h₄⟩ := houtm h₁ h₂
        show collarExt T (radial inward) (collarExt T (radial outward) x) = x
        rw [← hwx, collarExt_sideMap _ hs h₁ h₂, collarExt_sideMap _ hs (by linarith) h₄,
          radial_radial (hpos h₁) (by have := hno h₁ h₂; linarith)
            (by rw [inward, outward]; ring)]
      right_inv := fun x => Subtype.ext <| by
        by_cases hex : ∀ s ∈ T, ∀ w : ℂ, 1 < ‖w‖ → ‖w‖ ≤ 61 / 50 → sideMap s w ≠ x
        · simp only [collarExt_of_notMem _ hex]
        push Not at hex
        obtain ⟨s, hs, w, h₁, h₂, hwx⟩ := hex
        have h65 := hband hs ⟨h₁.le, h₂⟩ (hwx.symm ▸ x.2)
        obtain ⟨h₃, h₄⟩ := hinm h65 h₂
        show collarExt T (radial outward) (collarExt T (radial inward) x) = x
        rw [← hwx, collarExt_sideMap _ hs h₁ h₂, collarExt_sideMap _ hs h₃ h₄,
          radial_radial (hpos h₁) (by have := hni h65 h₂; linarith)
            (by rw [inward, outward]; ring)]
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        refine continuousOn_iff_continuous_domRestrict.1 (continuousOn_collarExt hU hout
          (continuousOn_radial (by unfold outward; fun_prop)) (hfix (by norm_num [outward]))
          Subset.rfl fun s hs w hw hx => ?_)
        obtain ⟨h₃, h₄⟩ := houtm (one_lt_norm_of_mem hU (hout s hs) hw hx) hw.2
        exact ⟨by linarith, h₄⟩
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        refine continuousOn_iff_continuous_domRestrict.1 (continuousOn_collarExt hU hout
          (continuousOn_radial (by unfold inward; fun_prop)) (hfix (by norm_num [inward]))
          hKU fun s hs w hw hx => ?_)
        obtain ⟨h₃, h₄⟩ := hinm (hband hs hw hx) hw.2
        exact ⟨h₃.le, h₄⟩ }
  have hplanar : ∀ x ∈ core M U, IsPlanarAt x := fun x hx =>
    isPlanarAt_of_notMem_boundary X (notMem_boundary_of_isAdapted hU (core_subset hx))
  have hem : IsEmbedding fun x : {x : ↥(core M U) // IsPlanarAt x} => (x.1 : S) :=
    IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  have hrange : range (fun x : {x : ↥(core M U) // IsPlanarAt x} => (x.1 : S)) = K := by
    rw [hKdef, ← image_isPlanarAt_eq_interior hplanar]
    ext y
    simp
  have h := hT.isOfType.setOf_isPlanarAt.of_homeomorph
    ((hem.toHomeomorph.trans (Homeomorph.setCongr hrange)).trans e.symm)
  simpa using h

end BordismPresentation.Markings
