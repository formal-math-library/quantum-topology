/-
Homeomorphisms of the plane which translate discs about given points onto each other.
-/
import Canon.Lemmas.BordismPresentation.GenusZero.ModelHomeo
import Canon.Lemmas.BordismPresentation.GenusZero.Motion.HeldDiscs

/-!
# Translating small discs

The homeomorphisms of the plane which fix the outside of the disc of radius `R` and carry the
closed discs of radius `d` about the points `p i` onto one another by translations form a group.
It grows as `d` shrinks.  Two members of the group of holes of the model which are isotopic
translating some smaller discs differ by an isotopy of the model.

## Main definitions

* `BordismPresentation.GenusZero.translatingGroup`: the group.
* `BordismPresentation.GenusZero.SmallIsotopic`: isotopy translating some small discs.

## Main results

* `BordismPresentation.GenusZero.apply_eq_of_isotopic_one`: the centres stay in place along an
  isotopy to the identity.
* `BordismPresentation.GenusZero.SmallIsotopic.modelIsotopic`: small discs suffice.
-/

open Set Metric Function unitInterval Homeomorph

noncomputable section

namespace BordismPresentation.GenusZero

variable {ι : Type*} (p : ι → ℂ) (R d : ℝ)

/-- The homeomorphisms which fix the points of norm at least `R` and carry the closed discs of
radius `d` about the `p i` onto one another by translations. -/
def translatingGroup : Subgroup (ℂ ≃ₜ ℂ) where
  carrier := {f | (∀ z, R ≤ ‖z‖ → f z = z) ∧
    ∃ π : Equiv.Perm ι, ∀ i w, ‖w‖ ≤ d → f (p i + w) = p (π i) + w}
  one_mem' := ⟨fun _ _ => rfl, 1, fun _ _ _ => rfl⟩
  mul_mem' {f g} hf hg := by
    obtain ⟨hf0, π, hπ⟩ := hf
    obtain ⟨hg0, ρ, hρ⟩ := hg
    refine ⟨fun z hz => ?_, π * ρ, fun i w hw => ?_⟩
    · rw [Homeomorph.mul_apply, hg0 z hz, hf0 z hz]
    · rw [Homeomorph.mul_apply, hρ i w hw, hπ _ w hw, Equiv.Perm.mul_apply]
  inv_mem' {f} hf := by
    obtain ⟨hf0, π, hπ⟩ := hf
    refine ⟨fun z hz => ?_, π⁻¹, fun i w hw => ?_⟩
    · exact f.symm_apply_eq.2 (hf0 z hz).symm
    · refine f.symm_apply_eq.2 ?_
      rw [hπ _ w hw, show π (π⁻¹ i) = i from π.apply_symm_apply i]

variable {p R d} {f g g' h : ℂ ≃ₜ ℂ}

/-- Translating large discs, one translates small ones. -/
theorem translatingGroup_mono {d' : ℝ} (hd : d' ≤ d) :
    translatingGroup p R d ≤ translatingGroup p R d' :=
  fun _ hf => ⟨hf.1, hf.2.imp fun _ h i w hw => h i w (hw.trans hd)⟩

/-- Holding the discs is translating them. -/
theorem fixing_heldSet_le : fixing (heldSet p R d) ≤ translatingGroup p R d := by
  refine fun f hf => ⟨fun z hz => hf z (mem_heldSet.2 (Or.inl hz)), 1, fun i w hw => ?_⟩
  exact hf _ (mem_heldSet.2 (Or.inr ⟨i, by simpa using hw⟩))

/-- A translating map which fixes the centres holds the discs. -/
theorem mem_fixing_heldSet_of_apply_eq (hd : 0 ≤ d) (hf : f ∈ translatingGroup p R d)
    (h : ∀ i, f (p i) = p i) : f ∈ fixing (heldSet p R d) := by
  obtain ⟨hf0, π, hπ⟩ := hf
  intro z hz
  rcases mem_heldSet.1 hz with hz | ⟨i, hi⟩
  · exact hf0 z hz
  · have he : p (π i) = p i := by
      have := hπ i 0 (by simpa using hd)
      rwa [add_zero, add_zero, h i, eq_comm] at this
    have := hπ i (z - p i) hi
    rwa [he, add_sub_cancel] at this

/-- Along an isotopy to the identity through translating maps the centres stay in place. -/
theorem apply_eq_of_isotopic_one [Finite ι] (hd : 0 ≤ d)
    (h : IsotopicThrough (translatingGroup p R d) f 1) (i : ι) : f (p i) = p i := by
  obtain ⟨F, h0, h1, hF⟩ := isotopicThrough_iff.1 h
  set S : Set ℂ := range p with hS
  have : Finite S := (finite_range p).to_subtype
  have hmem : ∀ t, F (t, p i) ∈ S := fun t => by
    obtain ⟨k, ⟨-, π, hπ⟩, hk⟩ := hF t
    refine ⟨π i, ?_⟩
    rw [← hk, ← add_zero (p i), hπ i 0 (by simpa using hd), add_zero]
  have hc : Continuous fun t : I => (⟨F (t, p i), hmem t⟩ : S) := by fun_prop
  have heq := congrArg Subtype.val (PreconnectedSpace.constant inferInstance hc (x := 0) (y := 1))
  simp only [h0, h1] at heq
  exact heq

/-- An isotopy to the identity through translating maps is one through maps holding the discs. -/
theorem isotopicThrough_fixing_of_translating [Finite ι] (hd : 0 ≤ d)
    (h : IsotopicThrough (translatingGroup p R d) f 1) :
    IsotopicThrough (fixing (heldSet p R d)) f 1 := by
  obtain ⟨F, h0, h1, hF⟩ := isotopicThrough_iff.1 h
  refine isotopicThrough_iff.2 ⟨F, h0, h1, fun t => ?_⟩
  obtain ⟨k, hk, hkF⟩ := hF t
  refine ⟨k, mem_fixing_heldSet_of_apply_eq hd hk fun i => ?_, hkF⟩
  refine apply_eq_of_isotopic_one (R := R) hd ?_ i
  -- the rest of the isotopy
  let τ : I → I := fun s => projIcc 0 1 zero_le_one ((1 - (s : ℝ)) * t + s)
  have hτ : Continuous τ := continuous_projIcc.comp (by fun_prop)
  refine isotopicThrough_iff.2 ⟨⟨fun x => F (τ x.1, x.2), by fun_prop⟩, fun z => ?_, fun z => ?_,
    fun s => hF (τ s)⟩
  · simp [τ, hkF]
  · simp [τ, h1]

variable (p R) in
/-- Isotopy through maps translating some small discs about the `p i`. -/
def SmallIsotopic (g g' : ℂ ≃ₜ ℂ) : Prop :=
  ∃ d, 0 < d ∧ IsotopicThrough (translatingGroup p R d) g g'

/-- An isotopy through a group is one through every larger group. -/
theorem isotopicThrough_mono {G G' : Subgroup (ℂ ≃ₜ ℂ)} (hle : G ≤ G')
    (h : IsotopicThrough G g g') : IsotopicThrough G' g g' := by
  obtain ⟨F, h0, h1, hF⟩ := isotopicThrough_iff.1 h
  exact isotopicThrough_iff.2 ⟨F, h0, h1, fun t => (hF t).imp fun k hk => ⟨hle hk.1, hk.2⟩⟩

/-- Isotopy translating discs of one radius is isotopy translating small discs. -/
theorem SmallIsotopic.of_isotopic (hd : 0 < d) (h : IsotopicThrough (translatingGroup p R d) g g') :
    SmallIsotopic p R g g' :=
  ⟨d, hd, h⟩

/-- A translating map is isotopic to itself. -/
theorem SmallIsotopic.refl (hd : 0 < d) (hg : g ∈ translatingGroup p R d) :
    SmallIsotopic p R g g :=
  ⟨d, hd, IsotopicThrough.refl hg⟩

/-- Isotopy translating small discs is transitive. -/
theorem SmallIsotopic.trans (h₁ : SmallIsotopic p R g g') (h₂ : SmallIsotopic p R g' h) :
    SmallIsotopic p R g h :=
  let ⟨d, hd, i₁⟩ := h₁
  let ⟨e, he, i₂⟩ := h₂
  ⟨min d e, lt_min hd he, (isotopicThrough_mono (translatingGroup_mono (min_le_left _ _)) i₁).trans
    (isotopicThrough_mono (translatingGroup_mono (min_le_right _ _)) i₂)⟩

/-- Isotopies translating small discs compose. -/
theorem SmallIsotopic.mul (h₁ : SmallIsotopic p R f g) (h₂ : SmallIsotopic p R g' h) :
    SmallIsotopic p R (f * g') (g * h) :=
  let ⟨d, hd, i₁⟩ := h₁
  let ⟨e, he, i₂⟩ := h₂
  ⟨min d e, lt_min hd he, (isotopicThrough_mono (translatingGroup_mono (min_le_left _ _)) i₁).mul
    (isotopicThrough_mono (translatingGroup_mono (min_le_right _ _)) i₂)⟩

/-! ### The holes of the model -/

variable {k : ℕ}

/-- The centres of the holes, indexed. -/
def holePoint (k : ℕ) (i : Fin k) : ℂ :=
  holeCentre k i


/-- The complement of the open model is the outside with the closed holes. -/
theorem compl_modelRegion :
    (modelRegion k)ᶜ = heldSet (holePoint k) (nodeRadius k) (1 / 2) := by
  ext z
  rw [mem_compl_iff, mem_modelRegion, mem_heldSet, not_and_or, not_lt]
  simp only [not_forall, not_lt, exists_prop, holePoint, Fin.exists_iff]

/-- The group of the model homeomorphisms. -/
theorem mem_translatingGroup_iff_isModelHomeo :
    g ∈ translatingGroup (holePoint k) (nodeRadius k) (1 / 2) ↔ IsModelHomeo k g := by
  constructor
  · rintro ⟨h0, π, hπ⟩
    refine ⟨h0, π, fun i z hz => ?_⟩
    have := hπ i (z - holeCentre k i) hz
    simp only [holePoint, add_sub_cancel] at this
    rw [this]
    ring
  · rintro ⟨h0, π, hπ⟩
    refine ⟨h0, π, fun i w hw => ?_⟩
    simp only [holePoint]
    rw [hπ i _ (by simpa using hw)]
    ring

/-- Model homeomorphisms isotopic translating small discs differ by an isotopy of the model. -/
theorem SmallIsotopic.modelIsotopic (hk : 2 ≤ k)
    (hg : g ∈ translatingGroup (holePoint k) (nodeRadius k) (1 / 2))
    (hg' : g' ∈ translatingGroup (holePoint k) (nodeRadius k) (1 / 2))
    (h : SmallIsotopic (holePoint k) (nodeRadius k) g g') : ModelIsotopic k g g' := by
  obtain ⟨d, hd, h⟩ := h
  set e := min d (1 / 2) with he
  have he0 : 0 < e := lt_min hd one_half_pos
  have h1 : IsotopicThrough (translatingGroup (holePoint k) (nodeRadius k) e) (g'⁻¹ * g) 1 := by
    have := (IsotopicThrough.refl (inv_mem (translatingGroup_mono (min_le_right d _) hg'))).mul
      (isotopicThrough_mono (translatingGroup_mono (min_le_left d _)) h)
    simpa only [inv_mul_cancel] using this
  have hfix : g'⁻¹ * g ∈ fixing (heldSet (holePoint k) (nodeRadius k) (1 / 2)) :=
    mem_fixing_heldSet_of_apply_eq (by norm_num) (mul_mem (inv_mem hg') hg)
      (apply_eq_of_isotopic_one he0.le h1)
  rw [ModelIsotopic, compl_modelRegion]
  refine isotopicThrough_heldSet_of_le (s := 3 / 5) he0 (min_le_right _ _) (by norm_num)
    (fun i j hij => closedBall_disjoint_closedBall ?_) (fun i => closedBall_subset_ball' ?_)
    hfix (one_mem _) (isotopicThrough_fixing_of_translating he0.le h1)
  · rw [dist_eq_norm]
    linarith [two_le_norm_holeCentre_sub (k := k) (Fin.val_ne_of_ne hij),
      show ‖holePoint k i - holePoint k j‖ = ‖holeCentre k i - holeCentre k j‖ from rfl]
  · rw [dist_zero_right]
    linarith [norm_holeCentre_le i.2, sub_le_nodeRadius hk,
      show ‖holePoint k i‖ = ‖holeCentre k i‖ from rfl]

end BordismPresentation.GenusZero
