/-
Moving the germ of a filling by isotopies of the strands.
-/
import Canon.Bridge.Proofs.Clasper.PureBraid.TangleMotion
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.FillingSurgery
import Canon.Lemmas.Manifold.SupportedFamily

/-!
# Germs after a motion of the strands

A tangle reaches another in degree `l` when every germ of the first gives one of the second which
keeps the classes, and whose fillings come from those of the first by forward surgeries of
degree `l`.  An isotopy of the strands is carried by a motion of space, which changes a filling
only by the maps which present it.

## Main definitions and results

* `FiniteTypeFoundations.Slots.Reaches`: the relation of tangles.
* `FiniteTypeFoundations.Slots.IsLineGerm.comp`: a germ followed by a map of space.
* `FiniteTypeFoundations.Slots.Reaches.of_isIsotopic`: isotopic tangles.
-/

open Set Filter Topology TopManifold AlgebraicTopology SingularHomology
open FiniteTypeFoundations.LocalDegree
open Canon (SlabTangle)
open Canon.SlabTangle (straight)
open scoped ContDiff

noncomputable section

namespace FiniteTypeFoundations.Slots

variable {g f m : ℕ}

/-- Every germ of `γ` gives a germ of `γ'` on a smaller domain which keeps the classes and whose
fillings are reached from those of the first by surgeries of degree `l`. -/
def Reaches (l : ℕ) (γ γ' : SlabTangle m 0) : Prop :=
  ∀ (h : Space → Space) (U : Set Space), IsLineGerm γ h U → ∃ (h' : Space → Space) (U' : Set Space),
    U' ⊆ U ∧ IsLineGerm γ' h' U' ∧ Preserves m h h' U' ∧
      ∀ (g f : ℕ) (M : Cobordism g f) (E : Space → M.carrier) (N : Cobordism g f),
        IsFilling M E m h U N → ∃ N' : Cobordism g f, IsFilling M E m h' U' N' ∧
          Relation.ReflTransGen (surgeryStep l) (Quot.mk _ N : CobordismClass g f) (Quot.mk _ N')

/-- A tangle reaches itself. -/
theorem Reaches.refl (l : ℕ) (γ : SlabTangle m 0) : Reaches l γ γ :=
  fun h U hh => ⟨h, U, Subset.rfl, hh, .refl m h U, fun _ _ _ _ N hN => ⟨N, hN, .refl⟩⟩

/-- Reaching composes. -/
theorem Reaches.trans {l : ℕ} {γ γ' γ'' : SlabTangle m 0} (h₁ : Reaches l γ γ')
    (h₂ : Reaches l γ' γ'') : Reaches l γ γ'' := fun h U hh => by
  obtain ⟨h', U', hU', hh', hp', hN'⟩ := h₁ h U hh
  obtain ⟨h'', U'', hU'', hh'', hp'', hN''⟩ := h₂ h' U' hh'
  refine ⟨h'', U'', hU''.trans hU', hh'', (hp'.mono hU'').trans hp'', fun g f M E N hN => ?_⟩
  obtain ⟨N₁, hN₁, hs₁⟩ := hN' g f M E N hN
  obtain ⟨N₂, hN₂, hs₂⟩ := hN'' g f M E N₁ hN₁
  exact ⟨N₂, hN₂, hs₁.trans hs₂⟩

variable {γ γ' : SlabTangle m 0} {h : Space → Space} {U U' : Set Space}

/-- A point of a strand beyond a given height lies over its place. -/
theorem toFun_eq_straight (γ : SlabTangle m 0) (i : Fin m) {t : ℝ} (ht : 1 ≤ t) :
    γ.toFun i t = (straight m 0).toFun i t :=
  γ.toFun_of_notMem_Ioo i fun hm => absurd hm.2 (not_lt.2 ht)

/-- Distinct strands are disjoint. -/
theorem disjoint_range_toFun (γ : SlabTangle m 0) {i j : Fin m} (hij : i ≠ j) :
    Disjoint (range (γ.toFun i)) (range (γ.toFun j)) :=
  disjoint_left.2 fun _ ⟨_, hs⟩ ⟨_, ht⟩ => hij (γ.eq_of_toFun_eq (hs.trans ht.symm)).1

/-- A map which is continuous on the strands, the identity far out, and carries the strands of
one tangle onto those of another carries each strand onto the strand with the same ends. -/
theorem image_range_toFun {F : Space → Space} (hc : ∀ i, ContinuousOn F (range (γ.toFun i)))
    {C : Set Space} (hC : IsCompact C) (hid : ∀ x ∉ C, F x = x)
    (himg : F '' (⋃ i, range (γ.toFun i)) = ⋃ i, range (γ'.toFun i)) (i : Fin m) :
    F '' range (γ.toFun i) = range (γ'.toFun i) := by
  have hsub : ∀ i, F '' range (γ.toFun i) ⊆ range (γ'.toFun i) := fun i => by
    obtain ⟨r, hr⟩ := hC.isBounded.subset_ball 0
    set t := max 1 (r + 1) with ht
    have htC : (straight m 0).toFun i t ∉ C := fun hm => by
      have h1 : ‖(straight m 0).toFun i t‖ < r := mem_ball_zero_iff.1 (hr hm)
      have h2 : ‖((straight m 0).toFun i t) 2‖ ≤ ‖(straight m 0).toFun i t‖ :=
        PiLp.norm_apply_le _ 2
      simp only [Canon.SlabTangle.straight_toFun, PiLp.toLp_apply, Matrix.cons_val,
        Real.norm_eq_abs] at h1 h2
      linarith [le_abs_self t, le_max_right 1 (r + 1)]
    have hK : IsPreconnected (F '' range (γ.toFun i)) :=
      (isPreconnected_range (γ.smooth i).continuous).image F (hc i)
    have hmem : (straight m 0).toFun i t ∈ F '' range (γ.toFun i) :=
      ⟨_, ⟨t, toFun_eq_straight γ i (le_max_left _ _)⟩, hid _ htC⟩
    intro y hy
    by_contra hyi
    have hcl : IsClosed (⋃ j ∈ {j | j ≠ i}, range (γ'.toFun j)) :=
      (toFinite _).isClosed_biUnion fun j _ => isClosed_range_toFun γ' j
    have hcov : F '' range (γ.toFun i) ⊆
        range (γ'.toFun i) ∪ ⋃ j ∈ {j | j ≠ i}, range (γ'.toFun j) := fun z hz => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 (himg.le (image_mono (subset_iUnion _ i) hz))
      by_cases hji : j = i
      · exact .inl (hji ▸ hj)
      · exact .inr (mem_iUnion₂.2 ⟨j, hji, hj⟩)
    obtain ⟨z, -, hz₁, hz₂⟩ := isPreconnected_closed_iff.1 hK _ _ (isClosed_range_toFun γ' i) hcl
      hcov ⟨_, hmem, ⟨t, toFun_eq_straight γ' i (le_max_left _ _)⟩⟩
      ⟨y, hy, (hcov hy).resolve_left hyi⟩
    obtain ⟨j, hj, hz₂⟩ := mem_iUnion₂.1 hz₂
    exact disjoint_left.1 (disjoint_range_toFun γ' (Ne.symm hj)) hz₁ hz₂
  refine (hsub i).antisymm fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := himg.ge (mem_iUnion.2 ⟨i, hy⟩)
  obtain ⟨j, hj⟩ := mem_iUnion.1 hx
  by_cases hji : j = i
  · exact ⟨x, hji ▸ hj, rfl⟩
  · exact absurd hy (disjoint_left.1 (disjoint_range_toFun γ' hji) (hsub j ⟨x, hj, rfl⟩))

/-- **A germ followed by a map of space** which is a positive smooth embedding near the image and
the identity far out is a germ for the image of the strands. -/
theorem IsLineGerm.comp (hh : IsLineGerm γ h U) (hU : U' ⊆ U) (ho : IsOpen U')
    (hl : lineTubes m 0 ⊆ U') (hc : IsCompact U'ᶜ) {F : Space → Space} {O : Set Space}
    (hO : IsOpen O) (hhO : MapsTo h U' O) (hF : ContDiffOn ℝ ∞ F O) (hFi : InjOn F O)
    (hdet : ∀ y ∈ O, 0 < (fderiv ℝ F y).det) {C : Set Space} (hC : IsCompact C)
    (hid : ∀ y ∉ C, F y = y)
    (himg : F '' (⋃ i, range (γ.toFun i)) = ⋃ i, range (γ'.toFun i)) :
    IsLineGerm γ' (F ∘ h) U' where
  isOpen := ho
  lines_subset := hl
  contDiffOn := hF.comp (hh.contDiffOn.mono hU) hhO
  det_pos x hx := by
    rw [fderiv_comp x ((hF.contDiffAt (hO.mem_nhds (hhO hx))).differentiableAt (by simp))
      ((hh.contDiffOn.contDiffAt (hh.isOpen.mem_nhds (hU hx))).differentiableAt (by simp))]
    have := mul_pos (hdet _ (hhO hx)) (hh.det_pos x (hU hx))
    simpa [ContinuousLinearMap.det] using this
  injOn := hFi.comp (hh.injOn.mono hU) hhO
  eventually_id := by
    obtain ⟨C₀, hC₀, -, hid₀⟩ := hh.eventually_id
    refine ⟨C₀ ∪ C ∪ U'ᶜ, (hC₀.union hC).union hc, fun x hx => not_not.1 fun hn => hx (.inr hn),
      fun x hx => ?_⟩
    show F (h x) = x
    rw [hid₀ x fun hm => hx (.inl (.inl hm)), hid x fun hm => hx (.inl (.inr hm))]
  image_line i := by
    have hOγ : ∀ j, range (γ.toFun j) ⊆ O := fun j y hy => by
      obtain ⟨x, hx, rfl⟩ := (hh.image_line j).ge hy
      exact hhO (hl ((lineTubes_zero_eq_iUnion m).ge (mem_iUnion.2 ⟨j, hx⟩)))
    rw [image_comp, hh.image_line,
      image_range_toFun (fun j => hF.continuousOn.mono (hOγ j)) hC hid himg i]

variable {M N : Cobordism g f} {E : Space → M.carrier}

/-- A homeomorphism of space changes a filling only by the maps which present it. -/
theorem IsFilling.homeomorph (ψ : Space ≃ₜ Space)
    (hψ : ∀ y, Carries spaceClass spaceClass ψ.symm y) (hN : IsFilling M E m h U N) :
    IsFilling M E m (ψ ∘ h) U N := by
  obtain ⟨i, E', hN⟩ := hN
  have e : (ψ ∘ h) '' lineTubes m 0 = ψ '' (h '' lineTubes m 0) := image_comp ψ h _
  have hmem : ∀ {y}, y ∉ (ψ ∘ h) '' lineTubes m 0 → ψ.symm y ∉ h '' lineTubes m 0 :=
    fun hy hm => hy (e ▸ ⟨_, hm, ψ.apply_symm_apply _⟩)
  refine ⟨i, E' ∘ ψ.symm, hN.continuousOn_outside, hN.injOn_outside, ?_, ?_, fun y hy =>
    hN.mem_interior _ (hmem hy), fun y hy => (hψ y).comp (hN.carries _ (hmem hy)), hN.param, ?_,
    fun x hx y hy => ?_⟩
  · exact hN.continuousOn_inside.comp ψ.symm.continuous.continuousOn fun y hy => hmem hy
  · exact fun a ha b hb hab => ψ.symm.injective (hN.injOn_inside (hmem ha) (hmem hb) hab)
  · refine eq_univ_of_forall fun z => ?_
    rcases hN.cover.ge (mem_univ z) with hz | ⟨y, hy, rfl⟩
    · exact .inl hz
    · refine .inr ⟨ψ y, ?_, by simp⟩
      rw [e]
      exact fun hm => hy (ψ.injective.mem_set_image.1 hm)
  · rw [Function.comp_apply, hN.glue x hx _ (hmem hy)]
    refine exists_congr fun v => and_congr_right fun _ => and_congr_right fun _ => ?_
    rw [Function.comp_apply]
    exact ψ.symm_apply_eq

/-- Composing a germ with a homeomorphism of space with compact support keeps the classes. -/
theorem Preserves.of_homeomorph (ψ : Space ≃ₜ Space) {C : Set Space} (hC : IsCompact C)
    (hid : ∀ y ∉ C, ψ y = y) : Preserves m h (ψ ∘ h) U := by
  intro j A hj hA _ D hD u hu
  obtain ⟨Φ, hΦ, h0⟩ := hu
  set ψj := Function.extend j (j ∘ ψ) id
  have hψj : ∀ z, ψj (j z) = j (ψ z) := fun z => hj.injective.extend_apply _ _ z
  have hout : ∀ y ∉ range j, ψj y = y := fun y hy => Function.extend_apply' _ _ _ hy
  have hcont : Continuous ψj := continuous_iff_continuousAt.2 fun y => by
    by_cases hr : y ∈ range j
    · obtain ⟨z, rfl⟩ := hr
      rw [← hj.continuousAt_iff, show ψj ∘ j = j ∘ ψ from funext hψj]
      exact (hj.continuous.comp ψ.continuous).continuousAt
    · refine continuousAt_id.congr ?_
      filter_upwards [(hC.image hj.continuous).isClosed.isOpen_compl.mem_nhds
        fun ⟨z, _, hz⟩ => hr ⟨z, hz⟩] with x hx
      by_cases hxr : x ∈ range j
      · obtain ⟨z, rfl⟩ := hxr
        rw [hψj, hid z fun hz => hx ⟨z, hz, rfl⟩]
        rfl
      · exact (hout x hxr).symm
  have hmaps : MapsTo ψj (A ∪ j '' (h '' lineTubes m 0))ᶜ
      (A ∪ j '' ((ψ ∘ h) '' lineTubes m 0))ᶜ := fun y hy hm => by
    by_cases hr : y ∈ range j
    · obtain ⟨z, rfl⟩ := hr
      rw [hψj] at hm
      rcases hm with hm | hm
      · exact disjoint_left.1 hA hm (mem_range_self _)
      · rw [image_comp] at hm
        exact hy (.inr (mem_image_of_mem j
          (ψ.injective.mem_set_image.1 (hj.injective.mem_set_image.1 hm))))
    · rw [hout y hr] at hm
      exact hy (hm.imp_right fun hm => absurd (image_subset_range _ _ hm) hr)
  let Ψ : C(↥(A ∪ j '' (h '' lineTubes m 0))ᶜ, ↥(A ∪ j '' ((ψ ∘ h) '' lineTubes m 0))ᶜ) :=
    ⟨fun y => ⟨ψj y, hmaps y.2⟩, (hcont.comp continuous_subtype_val).subtype_mk _⟩
  refine ⟨Ψ.comp Φ, fun x => ?_, by rw [integralH1.map_comp_apply, h0, map_zero]⟩
  show ψj (Φ x) = _
  rw [hΦ]
  by_cases hr : (x : Space) ∈ range j
  · obtain ⟨z, hz⟩ := hr
    rw [← hz, hj.injective.extend_apply, hj.injective.extend_apply]
    exact hψj (h z)
  · rw [Function.extend_apply' _ _ _ hr, Function.extend_apply' _ _ _ hr]
    exact hout x hr

/-- **The motion of an isotopy**: a smooth motion of space with compact support carries the strands
of a tangle to those of an isotopic one. -/
theorem exists_motion (hi : γ.IsIsotopic γ') :
    ∃ (Ψ : Space ≃ₜ Space) (C : Set Space), IsCompact C ∧ (∀ y ∉ C, Ψ y = y) ∧
      ContDiff ℝ ∞ Ψ ∧ ContDiff ℝ ∞ Ψ.symm ∧ (∀ y, 0 < (fderiv ℝ Ψ y).det) ∧
      (∀ y, Carries spaceClass spaceClass Ψ.symm y) ∧
      Ψ '' (⋃ i, range (γ.toFun i)) = ⋃ i, range (γ'.toFun i) := by
  obtain ⟨ψ, hsupp, hψ⟩ := hi.exists_supportedIsotopy
  have hfam : ∀ t, Manifold.IsSupportedFamily univ ψ.toFun ∧
      ∀ x ∉ ψ.support, ψ.invFun t x = x := fun t => by
    refine ⟨⟨?_, ψ.map_zero, ⟨ψ.invFun, ?_, fun t x => ⟨ψ.left_inv t x, ψ.right_inv t x⟩⟩,
      ψ.support, ψ.isCompact_support, subset_univ _, ψ.fixed⟩, fun x hx => ψ.inv_fixed t hx⟩
    · have h' : ContMDiff ((modelWithCornersSelf ℝ ℝ).prod (modelWithCornersSelf ℝ Space))
        (modelWithCornersSelf ℝ Space) ∞ fun p : ℝ × Space => ψ.toFun p.1 p.2 := ψ.contMDiff_toFun
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h'
      exact contMDiff_iff_contDiff.1 h'
    · have h' : ContMDiff ((modelWithCornersSelf ℝ ℝ).prod (modelWithCornersSelf ℝ Space))
        (modelWithCornersSelf ℝ Space) ∞ fun p : ℝ × Space => ψ.invFun p.1 p.2 := ψ.contMDiff_invFun
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h'
      exact contMDiff_iff_contDiff.1 h'
  obtain ⟨hfam, hinv⟩ := hfam 1
  let Ψ : Space ≃ₜ Space :=
    { toFun := ψ.toFun 1, invFun := ψ.invFun 1
      left_inv := ψ.left_inv 1, right_inv := ψ.right_inv 1
      continuous_toFun := (ψ.contMDiff 1).continuous
      continuous_invFun := (ψ.contMDiff_inv 1).continuous }
  obtain ⟨Θ', hΘ', hΘinv⟩ := hfam.exists_inverse
  have hsymm : ∀ y, Ψ.symm y = Θ' 1 y := fun y => by
    conv_rhs => rw [← ψ.right_inv 1 y, (hΘinv 1 _).1]
    rfl
  have hcar : ∀ y, Carries spaceClass spaceClass Ψ.symm y := fun y => by
    have h' := (carries_spaceClass_of_hasFDerivAt isOpen_univ (mem_univ y)
      (hΘ'.contDiff 1).continuous.continuousOn
      (fun a _ b _ e => by simpa [← hsymm] using e)
      ((hΘ'.contDiff 1).differentiable (by simp) y).hasFDerivAt).1 (hΘ'.det_fderiv_pos 1 y)
    exact h'.congr (Eventually.of_forall fun z => (hsymm z).symm)
  have himg : ψ.toFun 1 '' (⋃ i, range (γ.toFun i)) = ⋃ i, range (γ'.toFun i) := by
    have key : ∀ i t, ψ.toFun 1 (γ.toFun i t) = γ'.toFun i t := fun i t => by
      by_cases ht : t ∈ Icc (0 : ℝ) 1
      · exact hψ i t ht
      · have hn : t ∉ Ioo (0 : ℝ) 1 := fun hm => ht (Ioo_subset_Icc_self hm)
        rw [γ.toFun_of_notMem_Ioo i hn, γ'.toFun_of_notMem_Ioo i hn]
        refine ψ.fixed 1 _ fun hm => hn ?_
        simpa using (hsupp hm).1
    simp only [image_iUnion, ← range_comp]
    exact iUnion_congr fun i => congrArg range (funext (key i))
  exact ⟨Ψ, ψ.support, ψ.isCompact_support, ψ.fixed 1, hfam.contDiff 1,
    (funext hsymm : ⇑Ψ.symm = Θ' 1) ▸ hΘ'.contDiff 1, hfam.det_fderiv_pos 1, hcar, himg⟩

/-- A germ moved by an isotopy of the strands keeps the classes, and presents the fillings which
it presented. -/
theorem IsLineGerm.exists_of_isIsotopic (hh : IsLineGerm γ h U) (hi : γ.IsIsotopic γ') :
    ∃ h', IsLineGerm γ' h' U ∧ Preserves m h h' U ∧
      ∀ (g f : ℕ) (M : Cobordism g f) (E : Space → M.carrier) (N : Cobordism g f),
        IsFilling M E m h U N → IsFilling M E m h' U N := by
  obtain ⟨Ψ, C, hC, hfix, hΨ, -, hdet, hcar, himg⟩ := exists_motion hi
  exact ⟨Ψ ∘ h, hh.comp Subset.rfl hh.isOpen hh.lines_subset hh.isCompact_compl isOpen_univ
      (mapsTo_univ _ _) hΨ.contDiffOn Ψ.injective.injOn (fun y _ => hdet y) hC hfix himg,
    Preserves.of_homeomorph Ψ hC hfix, fun g f M E N hN => hN.homeomorph Ψ hcar⟩

/-- **Isotopic tangles** reach one another. -/
theorem Reaches.of_isIsotopic {l : ℕ} (hi : γ.IsIsotopic γ') : Reaches l γ γ' := fun _ U hh => by
  obtain ⟨h', hh', hp, hN⟩ := hh.exists_of_isIsotopic hi
  exact ⟨h', U, Subset.rfl, hh', hp, fun g f M E N hf => ⟨N, hN g f M E N hf, .refl⟩⟩

end FiniteTypeFoundations.Slots

end
