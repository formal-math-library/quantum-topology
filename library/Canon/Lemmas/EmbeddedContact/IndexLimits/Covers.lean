/-
A surface after a holomorphic cover of degree `k` has `k` times as many intersections.
-/
import Canon.Lemmas.EmbeddedContact.Index.Additive
import Canon.Lemmas.EmbeddedContact.Index.Finite
import Canon.Lemmas.EmbeddedContact.Index.ModelCount

/-!
# Intersection numbers of covers

A holomorphic cover of a part of a Riemann surface keeps the signs of intersections.  So a surface
in `ℝ × M` after a cover with `k` sheets has `k` times the intersection number with any other one.

## Main definitions

* `EmbeddedContact.IsSheetedCover χ S V k`: the map `χ` of `S` to `V` is a holomorphic cover with
  `k` sheets.

## Main results

* `EmbeddedContact.isSheetedCover_zpow`: power functions are covers.
* `EmbeddedContact.HasIntersectionNumber.comp_cover`: the intersection number of a cover.
-/

open Filter Manifold3 Set SignedZeros Topology
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {D C B A : Type*} [TopologicalSpace D] [ChartedSpace ℂ D] [TopologicalSpace C] [ChartedSpace ℂ C]
  [TopologicalSpace B] [ChartedSpace ℂ B] [TopologicalSpace A] [ChartedSpace ℂ A]
  {χ : C → B} {χ' : B → A} {S : Set C} {V : Set B} {W : Set A} {k k' : ℕ}

/-- The map `χ` is a holomorphic cover of the part `V` of a Riemann surface by the open set `S`,
with `k` sheets. -/
structure IsSheetedCover (χ : C → B) (S : Set C) (V : Set B) (k : ℕ) : Prop where
  isOpen : IsOpen S
  mapsTo : MapsTo χ S V
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ χ S
  exists_hasMFDerivAt {w : C} : w ∈ S →
    ∃ a : ℂ, a ≠ 0 ∧ HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) χ w (a • ContinuousLinearMap.id ℝ ℂ)
  isCompact {K : Set B} : K ⊆ V → IsCompact K → IsCompact (S ∩ χ ⁻¹' K)
  exists_finset {y : B} : y ∈ V → ∃ F : Finset C, F.card = k ∧ ∀ w, w ∈ F ↔ w ∈ S ∧ χ w = y

/-- A cover of a cover is a cover. -/
theorem IsSheetedCover.comp (h' : IsSheetedCover χ' V W k') (h : IsSheetedCover χ S V k) :
    IsSheetedCover (χ' ∘ χ) S W (k' * k) where
  isOpen := h.isOpen
  mapsTo := h'.mapsTo.comp h.mapsTo
  contMDiffOn := h'.contMDiffOn.comp h.contMDiffOn h.mapsTo
  exists_hasMFDerivAt {w} hw := by
    obtain ⟨a, ha, h1⟩ := h.exists_hasMFDerivAt hw
    obtain ⟨b, hb, h2⟩ := h'.exists_hasMFDerivAt (h.mapsTo hw)
    refine ⟨b * a, mul_ne_zero hb ha, (h2.comp w h1).congr_mfderiv ?_⟩
    exact ContinuousLinearMap.ext fun x => (mul_assoc b a x).symm
  isCompact {K} hK hKc := by
    convert h.isCompact inter_subset_left (h'.isCompact hK hKc) using 1
    exact ext fun w => ⟨fun hw => ⟨hw.1, h.mapsTo hw.1, hw.2⟩, fun hw => ⟨hw.1, hw.2.2⟩⟩
  exists_finset {y} hy := by
    classical
    obtain ⟨F', hF', hm'⟩ := h'.exists_finset hy
    choose! F hF hm using fun y hy => h.exists_finset (y := y) hy
    refine ⟨F'.biUnion F, ?_, fun w => ?_⟩
    · rw [Finset.card_biUnion fun x hx y hy hxy => Finset.disjoint_left.2 fun w hw hw' => hxy ?_,
        Finset.sum_congr rfl fun x hx => hF x ((hm' x).1 hx).1, Finset.sum_const, hF', smul_eq_mul]
      rw [← ((hm x ((hm' x).1 hx).1 w).1 hw).2, ← ((hm y ((hm' y).1 hy).1 w).1 hw').2]
    · rw [Finset.mem_biUnion]
      constructor
      · rintro ⟨x, hx, hw⟩
        obtain ⟨h1, h2⟩ := (hm' x).1 hx
        obtain ⟨h3, rfl⟩ := (hm x h1 w).1 hw
        exact ⟨h3, h2⟩
      · exact fun hw => ⟨χ w, (hm' _).2 ⟨h.mapsTo hw.1, hw.2⟩,
          (hm _ (h.mapsTo hw.1) w).2 ⟨hw.1, rfl⟩⟩

/-- A map with a continuous inverse is a cover with one sheet. -/
theorem isSheetedCover_of_leftInvOn (hS : IsOpen S) (hχ : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ χ S)
    (hd : ∀ w ∈ S, ∃ a : ℂ, a ≠ 0 ∧
      HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) χ w (a • ContinuousLinearMap.id ℝ ℂ)) {s : B → C}
    (hs : ContinuousOn s (χ '' S)) (h : LeftInvOn s χ S) : IsSheetedCover χ S (χ '' S) 1 where
  isOpen := hS
  mapsTo := mapsTo_image χ S
  contMDiffOn := hχ
  exists_hasMFDerivAt := hd _
  isCompact {K} hK hKc := by
    convert hKc.image_of_continuousOn (hs.mono hK) using 1
    ext w
    constructor
    · exact fun hw => ⟨χ w, hw.2, h hw.1⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨w, hw, rfl⟩ := hK hy
      rw [h hw]
      exact ⟨hw, hy⟩
  exists_finset {y} hy := by
    obtain ⟨w, hw, rfl⟩ := hy
    refine ⟨{w}, rfl, fun w' => Finset.mem_singleton.trans ⟨?_, fun h1 => ?_⟩⟩
    · rintro rfl
      exact ⟨hw, rfl⟩
    · rw [← h h1.1, h1.2, h hw]

/-- The coordinate on a punctured disc is a cover with one sheet. -/
theorem IsPuncturedDisc.isSheetedCover [T2Space C] {φ : C → ℂ} (h : IsPuncturedDisc φ S) :
    IsSheetedCover φ S {ζ | ζ ≠ 0 ∧ ‖ζ‖ < 1} 1 where
  isOpen := h.isOpen
  mapsTo := h.bijOn.mapsTo
  contMDiffOn := h.contMDiffOn
  exists_hasMFDerivAt := h.exists_hasMFDerivAt
  isCompact {K} hK hKc := by
    rcases K.eq_empty_or_nonempty with rfl | hKn
    · simp
    obtain ⟨a, ha, h1⟩ := hKc.exists_isMinOn hKn continuous_norm.continuousOn
    obtain ⟨b, hb, h2⟩ := hKc.exists_isMaxOn hKn continuous_norm.continuousOn
    have h3 := h.isCompact (norm_pos_iff.2 (hK ha).1) (hK hb).2
    convert h3.of_isClosed_subset ((h.contMDiffOn.continuousOn.mono
      fun z hz => hz.1).preimage_isClosed_of_isClosed h3.isClosed hKc.isClosed) inter_subset_left
      using 1
    exact ext fun z => ⟨fun hz => ⟨⟨hz.1, h1 hz.2, h2 hz.2⟩, hz.2⟩, fun hz => ⟨hz.1.1, hz.2⟩⟩
  exists_finset {y} hy := by
    obtain ⟨w, hw, rfl⟩ := h.bijOn.surjOn hy
    refine ⟨{w}, rfl, fun w' => Finset.mem_singleton.trans ⟨?_, fun h1 =>
      h.bijOn.injOn h1.1 hw h1.2⟩⟩
    rintro rfl
    exact ⟨hw, rfl⟩

/-- Power functions are covers of the plane less the origin. -/
theorem isSheetedCover_zpow {j : ℤ} (hj : j ≠ 0) {V : Set ℂ} (hV : IsOpen V) (h0 : (0 : ℂ) ∉ V) :
    IsSheetedCover (fun w : ℂ => w ^ j) {w | w ≠ 0 ∧ w ^ j ∈ V} V j.natAbs where
  isOpen := (continuousOn_id.zpow₀ j fun _ hw => .inl hw).isOpen_inter_preimage
    (isOpen_ne (x := (0 : ℂ))) hV
  mapsTo _ hw := hw.2
  contMDiffOn w hw := by
    have h1 : ContDiffAt ℝ ∞ (fun w : ℂ => w ^ j) w :=
      ((analyticAt_id (𝕜 := ℂ)).zpow hw.1).contDiffAt.restrict_scalars ℝ
    exact h1.contMDiffAt.contMDiffWithinAt
  exists_hasMFDerivAt {w} hw := by
    refine ⟨j * w ^ (j - 1), mul_ne_zero (Int.cast_ne_zero.2 hj) (zpow_ne_zero _ hw.1), ?_⟩
    exact (hasDerivAt_zpow j w (.inl hw.1)).complexToReal_fderiv.hasMFDerivAt
  isCompact {K} hK hKc := by
    have hK0 {ζ : ℂ} (hζ : ζ ∈ K) : ζ ≠ 0 := fun h => h0 (h ▸ hK hζ)
    obtain ⟨R, hR⟩ := hKc.exists_bound_of_continuousOn (f := fun ζ : ℂ => Real.log ‖ζ‖)
      (continuousOn_id.norm.log fun ζ hζ => norm_ne_zero_iff.2 (hK0 hζ))
    let A : Set ℂ := {w | Real.exp (-R) ≤ ‖w‖ ∧ ‖w‖ ≤ Real.exp R}
    have hA : IsCompact A := (isCompact_closedBall (0 : ℂ) (Real.exp R)).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)) fun ζ hζ => mem_closedBall_zero_iff.2 hζ.2
    have hA0 {w : ℂ} (hw : w ∈ A) : w ≠ 0 := norm_pos_iff.1 ((Real.exp_pos _).trans_le hw.1)
    convert hA.of_isClosed_subset ((continuousOn_id.zpow₀ j fun w hw =>
      .inl (hA0 hw)).preimage_isClosed_of_isClosed hA.isClosed hKc.isClosed) inter_subset_left
      using 1
    ext w
    refine ⟨fun hw => ⟨?_, hw.2⟩, fun hw => ⟨⟨hA0 hw.1, hK hw.2⟩, hw.2⟩⟩
    have h1 : |(j : ℝ)| * |Real.log ‖w‖| ≤ R := by
      rw [← abs_mul, ← Real.log_zpow, ← norm_zpow]
      exact hR _ hw.2
    have h2 : (1 : ℝ) ≤ |(j : ℝ)| := by exact_mod_cast Int.one_le_abs hj
    have h3 := abs_le.1 ((le_mul_of_one_le_left (abs_nonneg _) h2).trans h1)
    have h4 := norm_pos_iff.2 hw.1.1
    exact ⟨(Real.le_log_iff_exp_le h4).1 h3.1, (Real.log_le_iff_le_exp h4).1 h3.2⟩
  exists_finset {y} hy := by
    obtain ⟨F, hF, hm⟩ := exists_finset_zpow_eq hj (c := y) fun h => h0 (h ▸ hy)
    refine ⟨F, hF, fun w => (hm w).trans ⟨?_, fun h => h.2⟩⟩
    rintro rfl
    refine ⟨⟨?_, hy⟩, rfl⟩
    rintro rfl
    rw [zero_zpow j hj] at hy
    exact h0 hy

variable [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- A holomorphic map keeps the signs of intersections. -/
theorem intersectionSign_comp {g : D → ℝ × M} {f : B → ℝ × M} {z : D} {w : C} {a : ℂ} (ha : a ≠ 0)
    (hχ : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) χ w (a • ContinuousLinearMap.id ℝ ℂ))
    (hf : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) f (χ w)) :
    intersectionSign α g (f ∘ χ) z w = intersectionSign α g f z (χ w) := by
  have h1 (v : ℂ) : pairDeriv (f ∘ χ) w v = pairDeriv f (χ w) (a * v) := by
    have h2 := hf.hasMFDerivAt.comp w hχ
    rw [pairDeriv_eq_mfderiv h2.mdifferentiableAt, pairDeriv_eq_mfderiv hf]
    exact DFunLike.congr_fun h2.mfderiv v
  obtain ⟨A, hA⟩ := exists_pairDeriv_eq g z
  obtain ⟨B, hB⟩ := exists_pairDeriv_eq f (χ w)
  have h2 := sign_volume_mul (α := α) (g z).2 A B one_ne_zero ha
  simp only [one_mul] at h2
  simp only [intersectionSign, h1, mul_one, hA, hB, h2]

variable [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡 3) M}
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} [T2Space D] [T2Space C] [T2Space B]
  [IsManifold 𝓘(ℂ) ω D] [IsManifold 𝓘(ℂ) ω C] [IsManifold 𝓘(ℂ) ω B]

/-- **Intersection numbers of covers**: a surface after a cover with `k` sheets has `k` times as
many intersections. -/
theorem HasIntersectionNumber.comp_cover (hα : IsContactForm o α)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (hχ : IsSheetedCover χ S V k)
    {U : Set D} (hU : IsOpen U) (hV : IsOpen V) {g : D → ℝ × M} {f : B → ℝ × M}
    (hg : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ g U)
    (hf : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ f V)
    (hc : IsCompact {r ∈ U ×ˢ V | g r.1 = f r.2}) {n : ℤ}
    (hn : HasIntersectionNumber α (U ×ˢ V) g f n) :
    HasIntersectionNumber α (U ×ˢ S) g (f ∘ χ) (k * n) := by
  obtain ⟨K, hK, hZK, hKU⟩ := isOrientedAtlas_pairChart.exists_isCompact_between hc (hU.prod hV)
    fun r hr => hr.1
  obtain ⟨H, hH, rfl, -, hint, htr⟩ := exists_transverse_homotopy hα hU hV hg hf hK hKU
    (fun r hr h => hZK ⟨hKU hr, h⟩) univ_mem
  have hfg : ContinuousOn (fun r : D × B => (g r.1, H 0 r.2)) (U ×ˢ V) :=
    (hg.continuousOn.comp continuousOn_fst fun r hr => hr.1).prodMk
      (hf.continuousOn.comp continuousOn_snd fun r hr => hr.2)
  have hn1 := hn.unique hα he (hU.prod hV) hfg
    ((hasIntersectionNumber_of_approximation hU hV hg hK hKU hH hint htr).mono
      (interior_subset.trans hKU) fun r hr h => hZK ⟨hr, h⟩)
  -- the cover
  let X (r : D × C) : D × B := (r.1, χ r.2)
  have hX : ContinuousOn X (U ×ˢ S) :=
    continuousOn_fst.prodMk (hχ.contMDiffOn.continuousOn.comp continuousOn_snd fun r hr => hr.2)
  let K' : Set (D × C) := (U ×ˢ S) ∩ X ⁻¹' K
  have hK' : IsCompact K' := by
    have h1 : IsCompact ((Prod.fst '' K) ×ˢ (S ∩ χ ⁻¹' (Prod.snd '' K))) :=
      (hK.image continuous_fst).prod (hχ.isCompact (image_subset_iff.2 fun r hr => (hKU hr).2)
        (hK.image continuous_snd))
    have h2 : (Prod.fst '' K) ×ˢ (S ∩ χ ⁻¹' (Prod.snd '' K)) ⊆ U ×ˢ S :=
      prod_mono (image_subset_iff.2 fun r hr => (hKU hr).1) inter_subset_left
    convert h1.of_isClosed_subset ((hX.mono h2).preimage_isClosed_of_isClosed h1.isClosed
      hK.isClosed) inter_subset_left using 1
    exact ext fun r => ⟨fun hr => ⟨⟨⟨_, hr.2, rfl⟩, hr.1.2, _, hr.2, rfl⟩, hr.2⟩,
      fun hr => ⟨h2 hr.1, hr.2⟩⟩
  have hint' {r : D × C} (hr : r ∈ U ×ˢ S) (h : X r ∈ interior K) : r ∈ interior K' :=
    mem_interior.2 ⟨(U ×ˢ S) ∩ X ⁻¹' interior K, inter_subset_inter_right _
      (preimage_mono interior_subset), hX.isOpen_inter_preimage (hU.prod hχ.isOpen) isOpen_interior,
        hr, h⟩
  have hH1 (y : B) (hy : y ∈ V) : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (H 1) y :=
    ((contMDiffOn_of_homotopy hH 1).contMDiffAt (hV.mem_nhds hy)).mdifferentiableAt (by simp)
  have hsign (r : D × C) (hr : r ∈ U ×ˢ S) :
      intersectionSign α g (H 1 ∘ χ) r.1 r.2 = intersectionSign α g (H 1) r.1 (χ r.2) := by
    obtain ⟨a, ha, h1⟩ := hχ.exists_hasMFDerivAt hr.2
    exact intersectionSign_comp ha h1 (hH1 _ (hχ.mapsTo hr.2))
  have hHχ : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      (fun q : ℝ × C => (H q.1 ∘ χ) q.2) (univ ×ˢ S) :=
    hH.comp (f := fun q : ℝ × C => (q.1, χ q.2)) (contMDiffOn_fst.prodMk
      (hχ.contMDiffOn.comp contMDiffOn_snd fun q hq => hq.2)) fun q hq => ⟨hq.1, hχ.mapsTo hq.2⟩
  have hi2 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (r : D × C) (hr : r ∈ K')
      (h : g r.1 = (H t ∘ χ) r.2) : r ∈ interior K' := hint' hr.1 (hint t ht (X r) hr.2 h)
  have ht2 : TransverseOn α g (H 1 ∘ χ) K' := fun r hr h =>
    (hsign r hr.1).trans_ne (htr (X r) hr.2 h)
  have hn2 := (hasIntersectionNumber_of_approximation (H := fun t => H t ∘ χ) hU hχ.isOpen
    hg hK' inter_subset_left hHχ hi2 ht2).mono (interior_subset.trans inter_subset_left)
      fun r hr h => hint' hr (hZK ⟨⟨hr.1, hχ.mapsTo hr.2⟩, h⟩)
  -- the common points
  let Z : Set (D × B) := interior K ∩ {r | g r.1 = H 1 r.2}
  have hZV {r : D × B} (hr : r ∈ Z) : r.2 ∈ V := (hKU (interior_subset hr.1)).2
  have hZ : Z.Finite := (TransverseOn.finite hα hU hV (hg.of_le (by simp))
    ((contMDiffOn_of_homotopy hH 1).of_le (by simp)) hK hKU htr).subset
      (inter_subset_inter_left _ interior_subset)
  choose! F hF hm using fun y hy => hχ.exists_finset (y := y) hy
  have hZ' : interior K' ∩ {r | g r.1 = (H 1 ∘ χ) r.2} =
      ⋃ r ∈ Z, Prod.mk r.1 '' (F r.2 : Set C) := by
    ext r
    simp only [mem_iUnion, exists_prop]
    constructor
    · rintro ⟨h1, h2⟩
      have h3 := interior_subset h1
      exact ⟨X r, ⟨hint 1 (right_mem_Icc.2 zero_le_one) (X r) h3.2 h2, h2⟩, r.2,
        (hm _ (hχ.mapsTo h3.1.2) _).2 ⟨h3.1.2, rfl⟩, rfl⟩
    · rintro ⟨⟨z, y⟩, hr, w, hw, rfl⟩
      obtain ⟨hw', rfl⟩ := (hm y (hZV hr) w).1 hw
      exact ⟨hint' ⟨(hKU (interior_subset hr.1)).1, hw'⟩ hr.1, hr.2⟩
  convert hn2 using 1
  rw [hn1, intersectionCount, intersectionCount, mul_finsum_mem, hZ', finsum_mem_biUnion _ hZ]
  · refine finsum_mem_congr rfl fun r hr => ?_
    rw [finsum_mem_image (Prod.mk_right_injective r.1).injOn, finsum_mem_coe_finset,
      Finset.sum_congr rfl fun w hw => ?_, Finset.sum_const, hF _ (hZV hr), nsmul_eq_mul]
    obtain ⟨h1, h2⟩ := (hm _ (hZV hr) w).1 hw
    exact (hsign (r.1, w) ⟨(hKU (interior_subset hr.1)).1, h1⟩).trans (by rw [h2])
  · exact fun r _ => (F r.2).finite_toSet.image _
  · refine fun r hr r' hr' hrr => disjoint_left.2 ?_
    rintro _ ⟨w, hw, rfl⟩ ⟨w', hw', h1⟩
    obtain ⟨h2, rfl⟩ := Prod.mk.inj h1
    exact hrr (Prod.ext h2.symm
      (((hm _ (hZV hr) _).1 hw).2.symm.trans ((hm _ (hZV hr') _).1 hw').2))

end EmbeddedContact
