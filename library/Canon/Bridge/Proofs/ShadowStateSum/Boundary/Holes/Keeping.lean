import Canon.Lemmas.BordismPresentation.GenusZero.CircleExtension
import Canon.Lemmas.BordismPresentation.GenusZero.Motion.Translating

/-!
# Homeomorphisms that keep the boundary circles of a holed disc

A disc of radius `R` about `0` with holes of radius `1/2` about finitely many real points has as
symmetries the homeomorphisms that keep each boundary circle, which may move along itself. Each
is the restriction of a homeomorphism of the plane keeping the discs, and isotopies of those
restrict to isotopies of these.

## Main definitions

* `Canon.HoleLayout`: the centres and the radius;
* `Canon.holeModel`, `Canon.circleGroup`: the holed disc and its symmetries;
* `Canon.keepingGroup`: the homeomorphisms of the plane keeping the discs;
* `Canon.keepingRestrict`: restriction.

## Main results

* `Canon.exists_keepingRestrict_eq`: every symmetry is a restriction;
* `Canon.isotopicThrough_keepingRestrict`: isotopies restrict.
-/

open Set Metric
open BordismPresentation.GenusZero (coneMap coneMap_coneMap coneMap_of_mem_sphere
  coneMap_of_translation continuous_coneMap norm_coneMap_sub)

noncomputable section

namespace Canon

variable {ι : Type*}

/-- Holes of radius `1/2` about real points, with collars that are apart and inside the disc of
radius `R`. -/
structure HoleLayout (p : ι → ℂ) (R : ℝ) : Prop where
  sep : ∀ i j, i ≠ j → 3 / 2 ≤ ‖p i - p j‖
  inside : ∀ i, ‖p i‖ + 7 / 10 ≤ R
  real : ∀ i, (p i).im = 0
  pos : 1 / 2 < R

variable (p : ι → ℂ) (R : ℝ)

/-- The disc with its holes. -/
def holeModel : Set ℂ := {z | ‖z‖ ≤ R ∧ ∀ i, 1 / 2 ≤ ‖z - p i‖}

/-- The homeomorphisms of the plane that keep the disc and each of the holes, and their
circles. -/
def keepingGroup : Subgroup (ℂ ≃ₜ ℂ) where
  carrier := {f | (∀ z, (‖f z‖ ≤ R ↔ ‖z‖ ≤ R) ∧ (R ≤ ‖f z‖ ↔ R ≤ ‖z‖)) ∧
    ∀ i z, (‖f z - p i‖ ≤ 1 / 2 ↔ ‖z - p i‖ ≤ 1 / 2) ∧
      (1 / 2 ≤ ‖f z - p i‖ ↔ 1 / 2 ≤ ‖z - p i‖)}
  one_mem' := ⟨fun _ => ⟨Iff.rfl, Iff.rfl⟩, fun _ _ => ⟨Iff.rfl, Iff.rfl⟩⟩
  mul_mem' {f g} hf hg := ⟨fun z => ⟨(hf.1 (g z)).1.trans (hg.1 z).1,
    (hf.1 (g z)).2.trans (hg.1 z).2⟩, fun i z => ⟨(hf.2 i (g z)).1.trans (hg.2 i z).1,
    (hf.2 i (g z)).2.trans (hg.2 i z).2⟩⟩
  inv_mem' {f} hf := by
    refine ⟨fun z => ?_, fun i z => ?_⟩
    · have := hf.1 (f.symm z)
      rw [f.apply_symm_apply] at this
      exact ⟨this.1.symm, this.2.symm⟩
    · have := hf.2 i (f.symm z)
      rw [f.apply_symm_apply] at this
      exact ⟨this.1.symm, this.2.symm⟩

/-- The homeomorphisms of the holed disc that keep each boundary circle. -/
def circleGroup : Subgroup (holeModel p R ≃ₜ holeModel p R) where
  carrier := {φ | ∀ z, (‖(φ z : ℂ)‖ = R ↔ ‖(z : ℂ)‖ = R) ∧
    ∀ i, (‖(φ z : ℂ) - p i‖ = 1 / 2 ↔ ‖(z : ℂ) - p i‖ = 1 / 2)}
  one_mem' _ := ⟨Iff.rfl, fun _ => Iff.rfl⟩
  mul_mem' {f g} hf hg z := ⟨(hf (g z)).1.trans (hg z).1,
    fun i => ((hf (g z)).2 i).trans ((hg z).2 i)⟩
  inv_mem' {f} hf z := by
    have := hf (f.symm z)
    rw [f.apply_symm_apply] at this
    exact ⟨this.1.symm, fun i => (this.2 i).symm⟩

variable {p R}

theorem isCompact_holeModel : IsCompact (holeModel p R) := by
  refine (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset ?_ fun z hz =>
    mem_closedBall_zero_iff.2 hz.1
  simp only [holeModel, ofPred_and, ofPred_forall]
  exact (isClosed_le continuous_norm continuous_const).inter
    (isClosed_iInter fun i => isClosed_le continuous_const (by fun_prop))

/-- Keeping the discs, a homeomorphism keeps the holed disc. -/
theorem apply_mem_holeModel_iff {f : ℂ ≃ₜ ℂ} (hf : f ∈ keepingGroup p R) (z : ℂ) :
    f z ∈ holeModel p R ↔ z ∈ holeModel p R :=
  and_congr (hf.1 z).1 (forall_congr' fun i => (hf.2 i z).2)

/-- The restriction to the holed disc. -/
def keepingRestrict : keepingGroup p R →* (holeModel p R ≃ₜ holeModel p R) where
  toFun f := (f : ℂ ≃ₜ ℂ).subtype fun z => (apply_mem_holeModel_iff f.2 z).symm
  map_one' := Homeomorph.ext fun _ => rfl
  map_mul' _ _ := Homeomorph.ext fun _ => rfl

@[simp]
theorem coe_keepingRestrict (f : keepingGroup p R) (z : holeModel p R) :
    (keepingRestrict f z : ℂ) = (f : ℂ ≃ₜ ℂ) z := rfl

theorem keepingRestrict_mem (f : keepingGroup p R) : keepingRestrict f ∈ circleGroup p R := by
  refine fun z => ⟨?_, fun i => ?_⟩
  · simp only [coe_keepingRestrict, le_antisymm_iff, (f.2.1 z).1, (f.2.1 z).2]
  · simp only [coe_keepingRestrict, le_antisymm_iff, (f.2.2 i z).1, (f.2.2 i z).2]

/-- Homeomorphisms that agree on the holed disc have one restriction. -/
theorem keepingRestrict_eq {f g : keepingGroup p R}
    (h : ∀ z ∈ holeModel p R, (f : ℂ ≃ₜ ℂ) z = (g : ℂ ≃ₜ ℂ) z) :
    keepingRestrict f = keepingRestrict g :=
  Homeomorph.ext fun z => Subtype.ext (h z z.2)

/-- **Isotopies restrict.** -/
theorem isotopicThrough_keepingRestrict {f g : ℂ ≃ₜ ℂ}
    (h : Homeomorph.IsotopicThrough (keepingGroup p R) f g) :
    Homeomorph.IsotopicThrough (circleGroup p R) (keepingRestrict ⟨f, h.mem_left⟩)
      (keepingRestrict ⟨g, h.mem_right⟩) := by
  obtain ⟨F, h0, h1, hF⟩ := Homeomorph.isotopicThrough_iff.1 h
  choose k hk hkF using hF
  refine Homeomorph.isotopicThrough_iff.2
    ⟨⟨fun x => ⟨F (x.1, x.2), by rw [← hkF x.1, apply_mem_holeModel_iff (hk _)]; exact x.2.2⟩,
      by fun_prop⟩, fun z => Subtype.ext (h0 z), fun z => Subtype.ext (h1 z),
    fun t => ⟨keepingRestrict ⟨k t, hk t⟩, keepingRestrict_mem _, fun z => Subtype.ext ?_⟩⟩
  simp [hkF]

/-- A homeomorphism that fixes the discs pointwise keeps them. -/
theorem fixing_heldSet_le_keepingGroup :
    Homeomorph.fixing (BordismPresentation.GenusZero.heldSet p R (1 / 2)) ≤ keepingGroup p R := by
  intro f hf
  have hR : ∀ z, R ≤ ‖z‖ → f z = z := fun z hz =>
    hf z (BordismPresentation.GenusZero.mem_heldSet.2 (.inl hz))
  have hi : ∀ i z, ‖z - p i‖ ≤ 1 / 2 → f z = z := fun i z hz =>
    hf z (BordismPresentation.GenusZero.mem_heldSet.2 (.inr ⟨i, hz⟩))
  refine ⟨fun z => ?_, fun i z => ?_⟩
  · by_cases h : R ≤ ‖z‖
    · rw [hR z h]; exact ⟨Iff.rfl, Iff.rfl⟩
    · have h' : ¬R ≤ ‖f z‖ := fun h' => h (by rwa [f.injective (hR _ h')] at h')
      exact ⟨iff_of_true (not_le.1 h').le (not_le.1 h).le, iff_of_false h' h⟩
  · by_cases h : ‖z - p i‖ ≤ 1 / 2
    · rw [hi i z h]; exact ⟨Iff.rfl, Iff.rfl⟩
    · have h' : ¬‖f z - p i‖ ≤ 1 / 2 := fun h' => h (by rwa [f.injective (hi i _ h')] at h')
      exact ⟨iff_of_false h' h, iff_of_true (not_le.1 h').le (not_le.1 h).le⟩

namespace HoleLayout

variable (hp : HoleLayout p R)
include hp

theorem norm_lt_of_mem_hole {i : ι} {z : ℂ} (hz : ‖z - p i‖ ≤ 1 / 2) : ‖z‖ < R := by
  have h₁ := norm_le_norm_add_norm_sub' z (p i)
  linarith [hp.inside i]

theorem eq_of_mem_holes {i j : ι} {z : ℂ} (hi : ‖z - p i‖ ≤ 1 / 2) (hj : ‖z - p j‖ ≤ 1 / 2) :
    i = j := by
  by_contra hne
  have h := norm_sub_le_norm_sub_add_norm_sub (p i) z (p j)
  rw [norm_sub_rev (p i) z] at h
  linarith [hp.sep i j hne]

/-- The boundary circles lie in the holed disc. -/
theorem sphere_subset_holeModel :
    sphere 0 R ⊆ holeModel p R ∧ ∀ i, sphere (p i) (1 / 2) ⊆ holeModel p R := by
  refine ⟨fun z hz => ?_, fun i z hz => ?_⟩
  · rw [mem_sphere_zero_iff_norm] at hz
    refine ⟨hz.le, fun j => le_of_lt (lt_of_not_ge fun h => ?_)⟩
    exact (hp.norm_lt_of_mem_hole h).ne hz
  · rw [mem_sphere_iff_norm] at hz
    refine ⟨(hp.norm_lt_of_mem_hole hz.le).le, fun j => ?_⟩
    rcases eq_or_ne i j with rfl | hne
    · exact hz.ge
    · exact le_of_lt (lt_of_not_ge fun h => hne (hp.eq_of_mem_holes hz.le h))

variable [Finite ι]

/-- **Every symmetry of the holed disc is a restriction**, continued over the holes and the
outside by cones. -/
theorem exists_keepingRestrict_eq {φ : holeModel p R ≃ₜ holeModel p R}
    (hφ : φ ∈ circleGroup p R) : ∃ G : keepingGroup p R, keepingRestrict G = φ := by
  classical
  have hR : 0 < R := by linarith [hp.pos]
  obtain ⟨hsO, hsI⟩ := hp.sphere_subset_holeModel
  let T : (holeModel p R ≃ₜ holeModel p R) → ℂ → ℂ := fun ψ =>
    let f : ℂ → ℂ := fun z => if hz : z ∈ holeModel p R then (ψ ⟨z, hz⟩ : ℂ) else z
    fun z => if R ≤ ‖z‖ then coneMap 0 0 R f z
      else if hz : ∃ i, ‖z - p i‖ ≤ 1 / 2 then coneMap (p hz.choose) (p hz.choose) (1 / 2) f z
      else f z
  let f : (holeModel p R ≃ₜ holeModel p R) → ℂ → ℂ := fun ψ z =>
    if hz : z ∈ holeModel p R then (ψ ⟨z, hz⟩ : ℂ) else z
  have hf : ∀ ψ (z : ℂ) (hz : z ∈ holeModel p R), f ψ z = ψ ⟨z, hz⟩ := fun ψ z hz => dif_pos hz
  have hfc : ∀ ψ, ContinuousOn (f ψ) (holeModel p R) := fun ψ => by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp ψ.continuous).congr fun z => (hf ψ z z.2).symm
  have hfO : ∀ ψ ∈ circleGroup p R, MapsTo (f ψ) (sphere 0 R) (sphere 0 R) := fun ψ hψ z hz => by
    rw [hf ψ z (hsO hz), mem_sphere_zero_iff_norm, (hψ _).1]
    exact mem_sphere_zero_iff_norm.1 hz
  have hfI : ∀ ψ ∈ circleGroup p R, ∀ i, MapsTo (f ψ) (sphere (p i) (1 / 2))
      (sphere (p i) (1 / 2)) := fun ψ hψ i z hz => by
    rw [hf ψ z (hsI i hz), mem_sphere_iff_norm, (hψ _).2]
    exact mem_sphere_iff_norm.1 hz
  have hTo : ∀ ψ z, R ≤ ‖z‖ → T ψ z = coneMap 0 0 R (f ψ) z := fun ψ z hz => if_pos hz
  have hTi : ∀ ψ i z, ‖z - p i‖ ≤ 1 / 2 → T ψ z = coneMap (p i) (p i) (1 / 2) (f ψ) z :=
    fun ψ i z hz => by
    have hz' : ∃ i, ‖z - p i‖ ≤ 1 / 2 := ⟨i, hz⟩
    simp only [T, if_neg (hp.norm_lt_of_mem_hole hz).not_ge, dif_pos hz',
      hp.eq_of_mem_holes hz'.choose_spec hz]
    rfl
  have hTd : ∀ ψ z, z ∈ holeModel p R → T ψ z = f ψ z := fun ψ z hz => by
    by_cases ho : R ≤ ‖z‖
    · rw [hTo ψ z ho, coneMap_of_mem_sphere hR.ne' (by rw [sub_zero]; linarith [hz.1])]
    by_cases hi : ∃ i, ‖z - p i‖ ≤ 1 / 2
    · obtain ⟨i, hzi⟩ := hi
      rw [hTi ψ i z hzi, coneMap_of_mem_sphere (by norm_num) (le_antisymm hzi (hz.2 i))]
    · simp only [T, if_neg ho, dif_neg hi]
      rfl
  have hcover : ∀ z, z ∈ holeModel p R ∨ R ≤ ‖z‖ ∨ ∃ i, ‖z - p i‖ ≤ 1 / 2 := fun z => by
    by_cases h1 : R ≤ ‖z‖
    · exact .inr (.inl h1)
    by_cases h2 : ∃ i, ‖z - p i‖ ≤ 1 / 2
    · exact .inr (.inr h2)
    push Not at h1 h2
    exact .inl ⟨h1.le, fun i => (h2 i).le⟩
  have hTn : ∀ ψ ∈ circleGroup p R, ∀ z, (R ≤ ‖z‖ → ‖T ψ z‖ = ‖z‖) ∧
      ∀ i, ‖z - p i‖ ≤ 1 / 2 → ‖T ψ z - p i‖ = ‖z - p i‖ := fun ψ hψ z => by
    refine ⟨fun hz => ?_, fun i hz => ?_⟩
    · simpa [hTo ψ z hz] using norm_coneMap_sub hR (hfO ψ hψ) z
    · rw [hTi ψ i z hz]
      exact norm_coneMap_sub (by norm_num) (hfI ψ hψ i) z
  have hinv : ∀ ψ ∈ circleGroup p R, ∀ z, T ψ⁻¹ (T ψ z) = z := by
    intro ψ hψ z
    have hff : ∀ w ∈ holeModel p R, f ψ⁻¹ (f ψ w) = w := fun w hw => by
      rw [hf ψ w hw, hf ψ⁻¹ _ (ψ ⟨w, hw⟩).2]
      exact congrArg Subtype.val (ψ.symm_apply_apply _)
    rcases hcover z with hz | hz | ⟨i, hz⟩
    · rw [hTd ψ z hz, hTd ψ⁻¹ _ (by rw [hf ψ z hz]; exact (ψ ⟨z, hz⟩).2), hff z hz]
    · rw [hTo ψ⁻¹ _ (((hTn ψ hψ z).1 hz).symm ▸ hz), hTo ψ z hz, coneMap_coneMap hR (hfO ψ hψ),
        coneMap_of_translation hR fun w hw => by simp [hff w (hsO hw)]]
      simp
    · rw [hTi ψ⁻¹ i _ (((hTn ψ hψ z).2 i hz).symm ▸ hz), hTi ψ i z hz,
        coneMap_coneMap (by norm_num) (hfI ψ hψ i),
        coneMap_of_translation (by norm_num) fun w hw => by simp [hff w (hsI i hw)]]
      simp
  have hTc : ∀ ψ ∈ circleGroup p R, Continuous (T ψ) := by
    intro ψ hψ
    let S : Option (Option ι) → Set ℂ
      | none => holeModel p R
      | some none => {z | R ≤ ‖z‖}
      | some (some i) => {z | ‖z - p i‖ ≤ 1 / 2}
    refine (locallyFinite_of_finite S).continuous ?_ ?_ ?_
    · refine eq_univ_iff_forall.2 fun z => mem_iUnion.2 ?_
      rcases hcover z with hz | hz | ⟨i, hz⟩
      exacts [⟨none, hz⟩, ⟨some none, hz⟩, ⟨some (some i), hz⟩]
    · rintro (_ | _ | i)
      exacts [isCompact_holeModel.isClosed, isClosed_le continuous_const continuous_norm,
        isClosed_le (by fun_prop) continuous_const]
    · rintro (_ | _ | i)
      · exact (hfc ψ).congr fun z hz => hTd ψ z hz
      · exact (continuous_coneMap hR ((hfc ψ).mono hsO) (hfO ψ hψ)).continuousOn.congr
          fun z hz => hTo ψ z hz
      · exact (continuous_coneMap (by norm_num) ((hfc ψ).mono (hsI i))
          (hfI ψ hψ i)).continuousOn.congr fun z hz => hTi ψ i z hz
  have hmem := inv_mem hφ
  let G : ℂ ≃ₜ ℂ :=
    { toFun := T φ
      invFun := T φ⁻¹
      left_inv := hinv φ hφ
      right_inv := fun z => by
        have := hinv φ⁻¹ hmem z
        rwa [inv_inv] at this
      continuous_toFun := hTc φ hφ
      continuous_invFun := hTc φ⁻¹ hmem }
  have hGd : ∀ z (hz : z ∈ holeModel p R), G z = φ ⟨z, hz⟩ := fun z hz =>
    (hTd φ z hz).trans (hf φ z hz)
  have hG : G ∈ keepingGroup p R := by
    refine ⟨fun z => ?_, fun i z => ?_⟩
    · rcases hcover z with hz | hz | ⟨j, hz⟩
      · have h' := (φ ⟨z, hz⟩).2.1
        rw [hGd z hz]
        refine ⟨iff_of_true h' hz.1, ?_⟩
        rw [h'.ge_iff_eq', hz.1.ge_iff_eq', eq_comm (a := R), eq_comm (a := R)]
        exact (hφ ⟨z, hz⟩).1
      · rw [show ‖G z‖ = ‖z‖ from (hTn φ hφ z).1 hz]
        exact ⟨Iff.rfl, Iff.rfl⟩
      · have h1 := hp.norm_lt_of_mem_hole hz
        have h2 : ‖G z‖ < R := hp.norm_lt_of_mem_hole (((hTn φ hφ z).2 j hz).le.trans hz)
        exact ⟨iff_of_true h2.le h1.le, iff_of_false h2.not_ge h1.not_ge⟩
    · rcases hcover z with hz | hz | ⟨j, hz⟩
      · have h' := (φ ⟨z, hz⟩).2.2 i
        rw [hGd z hz]
        refine ⟨?_, iff_of_true h' (hz.2 i)⟩
        rw [h'.ge_iff_eq', (hz.2 i).ge_iff_eq']
        exact (hφ ⟨z, hz⟩).2 i
      · have h' : R ≤ ‖G z‖ := ((hTn φ hφ z).1 hz).symm ▸ hz
        have a : ∀ w, R ≤ ‖w‖ → ¬‖w - p i‖ ≤ 1 / 2 := fun w hw h =>
          (hp.norm_lt_of_mem_hole h).not_ge hw
        exact ⟨iff_of_false (a _ h') (a _ hz),
          iff_of_true (le_of_not_ge (a _ h')) (le_of_not_ge (a _ hz))⟩
      · have h' := (hTn φ hφ z).2 j hz
        rcases eq_or_ne j i with rfl | hne
        · exact ⟨by rw [show ‖G z - p j‖ = ‖z - p j‖ from h'],
            by rw [show ‖G z - p j‖ = ‖z - p j‖ from h']⟩
        · have a : ∀ w, ‖w - p j‖ ≤ 1 / 2 → ¬‖w - p i‖ ≤ 1 / 2 := fun w hw h =>
            hne (hp.eq_of_mem_holes hw h)
          have b : ‖G z - p j‖ ≤ 1 / 2 := (le_of_eq h').trans hz
          exact ⟨iff_of_false (a _ b) (a _ hz),
            iff_of_true (le_of_not_ge (a _ b)) (le_of_not_ge (a _ hz))⟩
  exact ⟨⟨G, hG⟩, Homeomorph.ext fun z => Subtype.ext (hGd z z.2)⟩

end HoleLayout

end Canon

end
