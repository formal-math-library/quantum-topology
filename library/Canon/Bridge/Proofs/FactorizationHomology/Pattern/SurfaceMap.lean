/-
The surface of a gluing pattern as glued pieces of the plane.
-/
import Canon.AlgebraicTopology.FactorizationHomology.GluingPattern.Surface
import Canon.Bridge.Proofs.FactorizationHomology.Pattern.Band
import Canon.Bridge.Proofs.FactorizationHomology.Pattern.Basic
import Canon.Other.Proofs.Lemmas.FactorizationHomology.GluingPatternCharts
import Canon.Other.Proofs.Lemmas.Topology.InvarianceOfDomain

/-!
# The surface of a gluing pattern as glued pieces of the plane

The surface of a gluing pattern spread over the plane is homeomorphic to the upper half plane with
legs and bands glued to the legs.  The half plane is drawn as the strip, the legs as the legs and
each band as a bar under its two legs, at the height of its handle.

## Main definitions

* `FactorizationHomology.Bridge.surfaceHomeomorph`: the homeomorphism.

## Main results

* `FactorizationHomology.Bridge.proj_surfaceHomeomorph_discMap`,
  `proj_surfaceHomeomorph_bandMap`: it is the two drawings, over the plane.
-/

open Set Complex Topology

noncomputable section

namespace FactorizationHomology.Bridge

universe u

/-- A point of the complex plane as one of the Euclidean plane. -/
abbrev planePoint : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Complex.orthonormalBasisOneI.repr

theorem planePoint_zero (z : ℂ) : planePoint z 0 = z.re := by
  simp [Complex.orthonormalBasisOneI_repr_apply]

theorem planePoint_one (z : ℂ) : planePoint z 1 = z.im := by
  simp [Complex.orthonormalBasisOneI_repr_apply]

variable {n : ℕ} (P : Surface.GluingPattern n)

/-- The handle of a place, counted from `1`. -/
def owner (k : Fin (2 * n)) : ℝ :=
  ((P.toEquiv.symm k).elim id id : Fin n).1 + 1

/-- The height at which a point of the disc with legs is drawn. -/
def legHeight (z : ℂ) : ℝ :=
  ∑ k : Fin (2 * n),
    if z.re ∈ Ioo (2 * (k : ℝ)) (2 * k + 1) then owner P k * min z.im 0 else 0

theorem legHeight_of_nonneg {z : ℂ} (h : 0 ≤ z.im) : legHeight P z = 0 :=
  Finset.sum_eq_zero fun k _ => by simp [min_eq_right h]

theorem legHeight_of_mem {z : ℂ} {k : Fin (2 * n)}
    (h : z.re ∈ Ioo (2 * (k : ℝ)) (2 * k + 1)) : legHeight P z = owner P k * min z.im 0 := by
  refine (Finset.sum_eq_single k (fun l _ hl => if_neg fun hl' => hl (Fin.ext ?_)) ?_).trans
    (if_pos h)
  · obtain ⟨h₁, h₂⟩ := h
    obtain ⟨h₃, h₄⟩ := hl'
    have e₁ : (2 * (l : ℕ) : ℝ) < (2 * (k : ℕ) + 1 : ℕ) := by push_cast; linarith
    have e₂ : (2 * (k : ℕ) : ℝ) < (2 * (l : ℕ) + 1 : ℕ) := by push_cast; linarith
    norm_cast at e₁ e₂
    omega
  · simp

theorem continuous_legHeight : Continuous fun z : Canon.gluingDisc n => legHeight P z := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  rcases z.2 with hz | hz
  · refine continuousAt_const.congr (f := fun _ => (0 : ℝ)) ?_
    exact ((isOpen_lt continuous_const (continuous_im.comp continuous_subtype_val)).eventually_mem
      (show z ∈ {w : Canon.gluingDisc n | (0 : ℝ) < (w : ℂ).im} from hz)).mono fun w hw =>
        (legHeight_of_nonneg P (le_of_lt hw)).symm
  · obtain ⟨k, hk, -⟩ := mem_iUnion.1 hz
    refine ContinuousAt.congr (f := fun w : Canon.gluingDisc n => owner P k * min (w : ℂ).im 0)
      (by fun_prop) ?_
    exact ((isOpen_Ioo.preimage (continuous_re.comp continuous_subtype_val)).eventually_mem
      (show z ∈ (fun w : Canon.gluingDisc n => (w : ℂ).re) ⁻¹' Ioo (2 * (k : ℝ)) (2 * k + 1)
        from hk)).mono fun w hw => (legHeight_of_mem P hw).symm

/-- The drawing of the disc with legs lies on the surface. -/
theorem discPoint_mem (z : Canon.gluingDisc n) :
    (planePoint (discPlane z), legHeight P z) ∈ GluingPattern.points P := by
  by_cases hy : 0 < (z : ℂ).im
  · refine Or.inl ⟨?_, ?_, legHeight_of_nonneg P hy.le⟩
    · rw [planePoint_one]
      exact div_pos hy (add_pos_of_pos_of_nonneg one_pos (le_max_left _ _))
    · exact (planePoint_one _).trans_lt (discPlane_im_lt_one _)
  · obtain ⟨k, ⟨h₁, h₂⟩, h₃, h₄⟩ := mem_iUnion.1 (z.2.resolve_left hy)
    obtain ⟨e, rfl⟩ := P.toEquiv.surjective k
    refine Or.inr ⟨e.elim id id, ⟨?_, Or.inl ⟨?_, ?_⟩⟩, ?_⟩
    · rw [planePoint_one, discPlane_of_im_nonpos (not_lt.1 hy)]
      linarith
    · rw [planePoint_one]
      exact discPlane_im_lt_one _
    · rw [planePoint_zero, discPlane_of_im_nonpos (not_lt.1 hy)]
      rcases e with i | i
      · exact Or.inl ⟨by simp; linarith, by simp; linarith⟩
      · exact Or.inr ⟨by simp; linarith, by simp; linarith⟩
    · change legHeight P z = _
      rw [legHeight_of_mem P ⟨h₁, h₂⟩, planePoint_one, discPlane_of_im_nonpos (not_lt.1 hy), owner,
        Equiv.symm_apply_apply]

/-- The drawing of the band of the handle `i`. -/
def handlePlane (i : Fin n) : ℂ → ℂ :=
  bandPlane (P.toEquiv (Sum.inl i) : ℕ) (P.toEquiv (Sum.inr i) : ℕ)

theorem place_add_one_le (i : Fin n) :
    ((P.toEquiv (Sum.inl i) : ℕ) : ℝ) + 1 ≤ (P.toEquiv (Sum.inr i) : ℕ) := by
  exact_mod_cast P.lt' i

/-- The drawing of a band lies on the surface. -/
theorem bandPoint_mem (i : Fin n) (w : Canon.handleBand) :
    (planePoint (handlePlane P i w), ((i : ℕ) + 1 : ℝ) * (handlePlane P i w).im) ∈
      GluingPattern.points P := by
  have hneg : (handlePlane P i w).im < 0 := bandPlane_im_neg _ _ w.2
  obtain ⟨h₁, h₂⟩ := bandPlane_mem (place_add_one_le P i) w.2
  refine Or.inr ⟨i, ⟨?_, ?_⟩, ?_⟩
  · rw [planePoint_one]
    exact h₁
  · rw [planePoint_one, planePoint_zero]
    rcases h₂ with h₂ | h₂
    · exact Or.inl ⟨hneg.trans one_pos, h₂⟩
    · exact Or.inr h₂
  · rw [planePoint_one, min_eq_left hneg.le]

/-- The drawing of the glued pieces. -/
def surfaceMap : C((ofPattern P).Surface, GluingPattern.Carrier.{u} P) where
  toFun := Quot.lift
    (Sum.elim (fun z => ULift.up ⟨(planePoint (discPlane z), legHeight P z), discPoint_mem P z⟩)
      fun x => ULift.up ⟨(planePoint (handlePlane P x.1 x.2),
        ((x.1 : ℕ) + 1 : ℝ) * (handlePlane P x.1 x.2).im), bandPoint_mem P x.1 x.2⟩) <| by
    rintro _ _ ⟨i, ⟨w, hw⟩, ⟨z, hz'⟩, rfl, rfl, ⟨hw', hz⟩ | ⟨hw', hz⟩⟩ <;>
      obtain ⟨⟨hu₁, hu₂⟩, hv₁, hv₂⟩ := hw <;> change z = _ at hz
    · have hr : z.re = -w.re + 2 * (P.toEquiv (Sum.inl i) : ℕ) + 1 := by
        simp [hz, Canon.GluingPattern.lowerEnd]; ring
      have hi : z.im = -w.im - 2 := by simp [hz, Canon.GluingPattern.lowerEnd]; ring
      have h : discPlane z = handlePlane P i w := by
        rw [discPlane_of_im_nonpos (by linarith), handlePlane,
          bandPlane_of_le_neg_one _ _ hw'.le]
        exact Complex.ext (by simp [hr]; ring) hi
      refine ULift.ext _ _ (Subtype.ext (Prod.ext (congrArg planePoint h.symm) ?_))
      change ((i : ℕ) + 1 : ℝ) * (handlePlane P i w).im = legHeight P z
      rw [legHeight_of_mem P (k := P.toEquiv (Sum.inl i)) ⟨by linarith, by linarith⟩, owner,
        Equiv.symm_apply_apply, ← h, discPlane_of_im_nonpos (by linarith),
        min_eq_left (by linarith)]
      rfl
    · have hr : z.re = w.re + 2 * (P.toEquiv (Sum.inr i) : ℕ) := by
        simp [hz, Canon.GluingPattern.upperEnd]
      have hi : z.im = w.im - 2 := by simp [hz, Canon.GluingPattern.upperEnd]; ring
      have h : discPlane z = handlePlane P i w := by
        rw [discPlane_of_im_nonpos (by linarith), handlePlane, bandPlane_of_one_le _ _ hw'.le]
        exact Complex.ext (by simp [hr]; ring) hi
      refine ULift.ext _ _ (Subtype.ext (Prod.ext (congrArg planePoint h.symm) ?_))
      change ((i : ℕ) + 1 : ℝ) * (handlePlane P i w).im = legHeight P z
      rw [legHeight_of_mem P (k := P.toEquiv (Sum.inr i)) ⟨by linarith, by linarith⟩, owner,
        Equiv.symm_apply_apply, ← h, discPlane_of_im_nonpos (by linarith),
        min_eq_left (by linarith)]
      rfl
  continuous_toFun := by
    refine continuous_quot_lift _ (continuous_sum_dom.2 ⟨?_, ?_⟩)
    · exact continuous_uliftUp.comp (Continuous.subtype_mk
        (((planePoint.continuous.comp continuous_discPlane).comp continuous_subtype_val).prodMk
          (continuous_legHeight P)) _)
    · refine continuous_prod_of_discrete_left.2 fun i => ?_
      have h : Continuous fun w : Canon.handleBand => handlePlane P i w :=
        (continuous_bandPlane _ _).comp continuous_subtype_val
      exact continuous_uliftUp.comp (Continuous.subtype_mk
        ((planePoint.continuous.comp h).prodMk
          ((continuous_im.comp h).const_mul ((i : ℕ) + 1 : ℝ))) _)

theorem proj_surfaceMap_bandMap (x : Fin n × Canon.handleBand) :
    (GluingPattern.proj.{u} P (surfaceMap.{u} P ((ofPattern P).bandMap x))).val =
      planePoint (handlePlane P x.1 x.2) :=
  rfl

/-- Every point comes from the disc or from the middle of a band. -/
theorem exists_discMap_or_middle (x : (ofPattern P).Surface) :
    (∃ z, (ofPattern P).discMap z = x) ∨
      ∃ (i : Fin n) (w : Canon.handleBand), |(w : ℂ).im| ≤ 1 ∧
        (ofPattern P).bandMap (i, w) = x := by
  rcases (ofPattern P).exists_discMap_or_bandMap x with h | ⟨i, w, rfl⟩
  · exact Or.inl h
  · rcases le_or_gt |(w : ℂ).im| 1 with h | h
    · exact Or.inr ⟨i, w, h, rfl⟩
    · rcases lt_abs.1 h with h | h
      · exact Or.inl ⟨⟨_, (ofPattern P).upperEnd_mem i w.2 h⟩,
          ((ofPattern P).bandMap_eq_discMap_iff.2 (Or.inr ⟨h, rfl⟩)).symm⟩
      · exact Or.inl ⟨⟨_, (ofPattern P).lowerEnd_mem i w.2 (lt_neg.1 h)⟩,
          ((ofPattern P).bandMap_eq_discMap_iff.2 (Or.inl ⟨lt_neg.1 h, rfl⟩)).symm⟩

/-- A point of the middle of a band is drawn at height at most `-1`. -/
theorem handlePlane_im_le {i : Fin n} {w : Canon.handleBand} (h : |(w : ℂ).im| ≤ 1) :
    (handlePlane P i w).im ≤ -1 := by
  have : 0 ≤ (w : ℂ).re * barDepth (w : ℂ).im := mul_nonneg w.2.1.1.le (le_max_left _ _)
  simp only [handlePlane, bandPlane, max_eq_left (show |(w : ℂ).im| - 1 ≤ 0 by linarith)]
  linarith

/-- A leg is drawn above height `-1`. -/
theorem neg_one_lt_discPlane_im (z : Canon.gluingDisc n) : -1 < (discPlane z).im := by
  rcases z.2 with hz | hz
  · exact neg_one_lt_zero.trans
      (div_pos hz (add_pos_of_pos_of_nonneg one_pos (le_max_left _ _)))
  · obtain ⟨k, -, h₃, -⟩ := mem_iUnion.1 hz
    rcases le_or_gt (z : ℂ).im 0 with h | h
    · rw [discPlane_of_im_nonpos h]
      exact h₃
    · exact neg_one_lt_zero.trans
        (div_pos h (add_pos_of_pos_of_nonneg one_pos (le_max_left _ _)))

theorem injective_surfaceMap : Function.Injective (surfaceMap.{u} P) := by
  intro x y h
  have hp : (surfaceMap.{u} P x).down.1 = (surfaceMap.{u} P y).down.1 := by rw [h]
  rcases exists_discMap_or_middle P x with ⟨z, rfl⟩ | ⟨i, w, hw, rfl⟩ <;>
    rcases exists_discMap_or_middle P y with ⟨z', rfl⟩ | ⟨j, w', hw', rfl⟩ <;>
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hp <;> have h₁' := planePoint.injective h₁
  · exact congrArg _ (Subtype.ext (injective_discPlane h₁'))
  · linarith [neg_one_lt_discPlane_im z, handlePlane_im_le P (i := j) hw',
      congrArg Complex.im h₁']
  · linarith [neg_one_lt_discPlane_im z', handlePlane_im_le P (i := i) hw,
      congrArg Complex.im h₁']
  · replace h₂ : ((i : ℕ) + 1 : ℝ) * (handlePlane P i w).im =
        ((j : ℕ) + 1 : ℝ) * (handlePlane P j w').im := h₂
    replace h₁' : handlePlane P i w = handlePlane P j w' := h₁'
    rw [h₁'] at h₂
    have hij : i = j := Fin.ext (Nat.succ_injective (by
      exact_mod_cast mul_right_cancel₀ (bandPlane_im_neg _ _ w'.2).ne h₂))
    subst hij
    rw [show w = w' from Subtype.ext (injOn_bandPlane (place_add_one_le P i) w.2 w'.2 h₁')]

theorem surjective_surfaceMap : Function.Surjective (surfaceMap.{u} P) := by
  rintro ⟨⟨⟨q, s⟩, hm⟩⟩
  have hq : planePoint (⟨q 0, q 1⟩ : ℂ) = q := by
    ext i
    fin_cases i <;> simp [Complex.orthonormalBasisOneI_repr_apply]
  by_cases hstrip : 0 < q 1 ∧ q 1 < 1
  · obtain ⟨hy₀, hy₁⟩ := hstrip
    have hs : s = 0 := by
      rcases hm with ⟨-, -, hs⟩ | ⟨i, -, hs⟩
      · exact hs
      · exact hs.trans (by rw [min_eq_right hy₀.le, mul_zero])
    have hpos : 0 < q 1 / (1 - q 1) := div_pos hy₀ (by linarith)
    refine ⟨(ofPattern P).discMap ⟨⟨2 * q 0 - 1 / 2, q 1 / (1 - q 1)⟩, Or.inl hpos⟩,
      ULift.ext _ _ (Subtype.ext (Prod.ext ((congrArg planePoint ?_).trans hq)
        ((legHeight_of_nonneg P hpos.le).trans hs.symm)))⟩
    refine Complex.ext (by simp [discPlane]) ?_
    simp only [discPlane, max_eq_right hpos.le]
    have : 1 - q 1 ≠ 0 := by linarith
    field_simp
    ring
  rcases hm with ⟨h₁, h₂, -⟩ | ⟨i, ⟨hy, hb⟩, hs⟩
  · exact absurd ⟨h₁, h₂⟩ hstrip
  have hy₀ : q 1 ≤ 0 := by
    rcases hb with ⟨hb, -⟩ | ⟨hb, -⟩
    · exact not_lt.1 fun h => hstrip ⟨h, hb⟩
    · linarith
  change s = _ at hs
  rw [min_eq_left hy₀] at hs
  rcases lt_or_ge (-1) (q 1) with hc | hc
  · obtain ⟨e, he, hk⟩ : ∃ e : Fin n ⊕ Fin n, e.elim id id = i ∧
        q 0 ∈ Ioo ((P.toEquiv e : ℕ) + 1 / 4 : ℝ) ((P.toEquiv e : ℕ) + 3 / 4) := by
      rcases hb with ⟨-, hb | hb⟩ | ⟨hb, -⟩
      exacts [⟨_, rfl, hb⟩, ⟨_, rfl, hb⟩, absurd hb hc.le.not_gt]
    have hre : (2 * q 0 - 1 / 2) ∈
        Ioo (2 * ((P.toEquiv e : ℕ) : ℝ)) (2 * (P.toEquiv e : ℕ) + 1) :=
      ⟨by linarith [hk.1], by linarith [hk.2]⟩
    refine ⟨(ofPattern P).discMap ⟨⟨2 * q 0 - 1 / 2, q 1⟩,
        Or.inr (mem_iUnion.2 ⟨P.toEquiv e, hre, hc, by linarith⟩)⟩,
      ULift.ext _ _ (Subtype.ext (Prod.ext ((congrArg planePoint ?_).trans hq) ?_))⟩
    · rw [discPlane_of_im_nonpos (show (⟨_, q 1⟩ : ℂ).im ≤ 0 from hy₀)]
      exact Complex.ext (by simp) rfl
    · refine (legHeight_of_mem P hre).trans ?_
      change owner P _ * min (q 1) 0 = s
      rw [owner, Equiv.symm_apply_apply, he, min_eq_left hy₀, hs]
  · obtain ⟨w, hw, hw₁, he⟩ := exists_bandPlane_eq (z := ⟨q 0, q 1⟩) (place_add_one_le P i) <| by
      rcases hc.eq_or_lt with hc | hc
      · refine Or.inl ⟨hc, ?_⟩
        rcases hb with ⟨-, hb⟩ | ⟨hb, -⟩
        exacts [hb, absurd hb hc.not_lt]
      · refine Or.inr ⟨⟨hy, hc⟩, ?_⟩
        have := place_add_one_le P i
        rcases hb with ⟨-, hb | hb⟩ | ⟨-, hb⟩
        exacts [⟨hb.1, by linarith [hb.2]⟩, ⟨by linarith [hb.1], hb.2⟩, hb]
    refine ⟨(ofPattern P).bandMap (i, ⟨w, hw⟩),
      ULift.ext _ _ (Subtype.ext (Prod.ext ((congrArg planePoint he).trans hq) ?_))⟩
    change ((i : ℕ) + 1 : ℝ) * (bandPlane _ _ w).im = s
    rw [he, hs]

/-- A continuous injection of an open part of the plane is an open embedding. -/
theorem isOpenEmbedding_planePoint_comp {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : Continuous f) (hi : InjOn f U) : IsOpenEmbedding fun z : U => planePoint (f z) :=
  planePoint.toHomeomorph.isOpenEmbedding.comp <|
    .of_continuous_injective_isOpenMap (hf.comp continuous_subtype_val)
      (fun v w h => Subtype.ext (hi v.2 w.2 h)) fun V hV => by
        rw [← image_image f Subtype.val]
        exact Canon.isOpen_image_of_continuousOn_injOn
          (hU.isOpenEmbedding_subtypeVal.isOpenMap _ hV) hf.continuousOn
          (hi.mono (Subtype.coe_image_subset _ V))

theorem isLocalHomeomorph_surfaceMap : IsLocalHomeomorph (surfaceMap.{u} P) := by
  refine IsLocalHomeomorph.of_comp (g := fun m => (GluingPattern.proj.{u} P m).val) ?_
    ((Homeomorph.isLocalHomeomorph FactorizationHomology.planeHomeomorph.symm).comp
      (GluingPattern.isLocalHomeomorph_proj P)) (surfaceMap P).continuous
  refine isLocalHomeomorph_iff_isOpenEmbedding_restrict.2 fun x => ?_
  have key : ∀ {Y : Type} [TopologicalSpace Y] {g : Y → (ofPattern P).Surface}, IsOpenEmbedding g →
      IsOpenEmbedding (((fun m => (GluingPattern.proj.{u} P m).val) ∘ surfaceMap.{u} P) ∘ g) →
      IsOpenEmbedding ((range g).domRestrict
        ((fun m => (GluingPattern.proj.{u} P m).val) ∘ surfaceMap.{u} P)) := by
    intro Y _ g hg hd
    convert hd.comp hg.isEmbedding.toHomeomorph.symm.isOpenEmbedding using 1
    ext ⟨_, y, rfl⟩
    have : hg.isEmbedding.toHomeomorph.symm ⟨g y, y, rfl⟩ = y := by
      rw [Homeomorph.symm_apply_eq]
      rfl
    simp [this]
  rcases (ofPattern P).exists_discMap_or_bandMap x with ⟨z, rfl⟩ | ⟨i, w, rfl⟩
  · exact ⟨range (ofPattern P).discMap,
      (ofPattern P).isOpenEmbedding_discMap.isOpen_range.mem_nhds ⟨z, rfl⟩,
      key (ofPattern P).isOpenEmbedding_discMap
        (isOpenEmbedding_planePoint_comp (Canon.isOpen_gluingDisc n) continuous_discPlane
          injective_discPlane.injOn)⟩
  · have h : IsOpenEmbedding fun v : Canon.handleBand => planePoint (handlePlane P i v) :=
      isOpenEmbedding_planePoint_comp Canon.isOpen_handleBand (f := handlePlane P i)
        (continuous_bandPlane _ _) (injOn_bandPlane (place_add_one_le P i))
    refine ⟨range fun v => (ofPattern P).bandMap (i, v),
      ((ofPattern P).isOpenEmbedding_band i).isOpen_range.mem_nhds ⟨w, rfl⟩,
      key ((ofPattern P).isOpenEmbedding_band i) ?_⟩
    convert h using 1
    exact funext fun v => proj_surfaceMap_bandMap P (i, v)

/-- The glued pieces of the plane are the surface of the pattern. -/
def surfaceHomeomorph : (ofPattern P).Surface ≃ₜ GluingPattern.Carrier.{u} P :=
  (isLocalHomeomorph_surfaceMap P).toHomeomorphOfBijective
    ⟨injective_surfaceMap P, surjective_surfaceMap P⟩

theorem proj_surfaceHomeomorph_discMap (z : Canon.gluingDisc n) :
    (GluingPattern.proj.{u} P (surfaceHomeomorph.{u} P ((ofPattern P).discMap z))).val =
      planePoint (discPlane z) :=
  rfl

theorem proj_surfaceHomeomorph_bandMap (x : Fin n × Canon.handleBand) :
    (GluingPattern.proj.{u} P (surfaceHomeomorph.{u} P ((ofPattern P).bandMap x))).val =
      planePoint (handlePlane P x.1 x.2) :=
  rfl

end FactorizationHomology.Bridge
