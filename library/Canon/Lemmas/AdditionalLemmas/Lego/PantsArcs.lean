/-
Arcs between the holes of the pair of pants.
-/
import Canon.Lemmas.BarNatan.ArcPicture.Regions
import Canon.Lemmas.FurtherTheory.PantsTriangle.NormalForm
import Canon.Lemmas.Jordan.DiscReplace
import Canon.Lemmas.Surface.HalfTwistModel

/-!
# Arcs between the holes of the pair of pants

All arcs between the lowest points of the two holes of the standard pair of pants are alike: a
homeomorphism of the pair of pants which fixes the boundary carries the straight one to any other.
For such an arc does not cut the pair of pants, and arcs in a disc with holes are determined by
their ends and the regions into which they cut it.

## Main results

* `AdditionalLemmas.Lego.exists_homeomorph_pantsArc`: the homeomorphism.
-/

open Set Metric Jordan Surface.Planar

namespace AdditionalLemmas.Lego

/-- The disc of radius `2` about the origin, or of radius `1/2` about a hole, as the image of the
unit disc. -/
private noncomputable def roundDisc : Option pantsHoles → ℂ ≃ₜ ℂ
  | none => Homeomorph.mulLeft₀ 2 two_ne_zero
  | some a => (Homeomorph.mulLeft₀ (1 / 2) (by norm_num)).trans (Homeomorph.addLeft (a : ℂ))

private theorem mem_roundDisc_none {z : ℂ} : z ∈ roundDisc none '' ball 0 1 ↔ ‖z‖ < 2 := by
  rw [Homeomorph.image_eq_preimage_symm, mem_preimage, mem_ball_zero_iff]
  show ‖2⁻¹ * z‖ < 1 ↔ _
  rw [norm_mul, norm_inv, Complex.norm_ofNat]
  constructor <;> intro h <;> linarith

private theorem norm_roundDisc_symm (a : pantsHoles) (z : ℂ) :
    ‖(roundDisc (some a)).symm z‖ = 2 * ‖z - a‖ := by
  show ‖(1 / 2)⁻¹ * (-(a : ℂ) + z)‖ = _
  rw [norm_mul, neg_add_eq_sub]
  norm_num

private theorem range_roundDisc (c : Option pantsHoles) :
    range (fun t : Circle => roundDisc c t) = roundDisc c '' sphere 0 1 := by
  rw [← range_coe_circle, ← range_comp]
  rfl

private theorem inside_roundDisc (c : Option pantsHoles) :
    inside (range fun t : Circle => roundDisc c t) = roundDisc c '' ball 0 1 := by
  rw [range_roundDisc, inside_image, inside_sphere one_pos]

private theorem cell_roundDisc (c : Option pantsHoles) :
    cell (range fun t : Circle => roundDisc c t) = roundDisc c '' closedBall 0 1 := by
  rw [range_roundDisc, cell_image, cell, inside_sphere one_pos, ball_union_sphere]

private theorem mem_roundDisc_some {a : pantsHoles} {z : ℂ} :
    z ∈ roundDisc (some a) '' closedBall 0 1 ↔ ‖z - a‖ ≤ 1 / 2 := by
  rw [Homeomorph.image_eq_preimage_symm, mem_preimage, mem_closedBall_zero_iff, norm_roundDisc_symm]
  constructor <;> intro h <;> linarith

private theorem norm_hole (a : pantsHoles) : ‖(a : ℂ)‖ = 1 := by
  obtain ⟨a, ha⟩ := a
  rcases Finset.mem_insert.1 ha with rfl | ha
  · simp
  · simp [Finset.mem_singleton.1 ha]

private theorem disjoint_roundDisc : Pairwise fun a b : pantsHoles =>
    Disjoint (roundDisc (some a) '' closedBall 0 1) (roundDisc (some b) '' closedBall 0 1) := by
  rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
  refine disjoint_left.2 fun z hz hz' => ?_
  rw [mem_roundDisc_some] at hz hz'
  have h2 : ‖a - b‖ = 2 := by
    simp only [pantsHoles, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      first | exact absurd rfl hab | norm_num
  have h3 : ‖a - b‖ ≤ ‖z - b‖ + ‖z - a‖ := by
    rw [← norm_neg (z - a), neg_sub]
    simpa using norm_add_le (z - b) (a - z)
  simp only at hz hz'
  linarith

/-- The pair of pants without arcs. -/
private theorem isStrings_empty : IsStrings (fun c t => roundDisc c (t : Circle))
    (fun e : Empty => e.elim) (fun e => e.elim) fun e => e.elim where
  continuous c := (roundDisc c).continuous.comp continuous_subtype_val
  injective c := (roundDisc c).injective.comp Subtype.val_injective
  cell_subset a z hz := by
    rw [inside_roundDisc, mem_roundDisc_none]
    rw [cell_roundDisc, mem_roundDisc_some] at hz
    have := norm_add_le (z - a) a
    rw [sub_add_cancel, norm_hole] at this
    linarith
  disjoint_cell a b hab := by
    simp only [cell_roundDisc]
    exact disjoint_roundDisc hab
  isArc e := e.elim
  inner e := e.elim
  disjoint e := e.elim

/-- **Arcs between the holes** of the pair of pants are alike. -/
theorem exists_homeomorph_pantsArc {A : Set ℂ} (hA : IsPantsArc A leftPoint rightPoint) :
    ∃ T : ℂ ≃ₜ ℂ, (∀ z ∉ openHoledDisc 2 pantsHoles, T z = z) ∧
      T '' segment ℝ leftPoint rightPoint = A := by
  let g : Option pantsHoles → Circle → ℂ := fun c t => roundDisc c t
  let x : Option pantsHoles × Circle :=
    (some ⟨-1, by simp [pantsHoles]⟩, ⟨-Complex.I, by simp [Submonoid.unitSphere]⟩)
  let y : Option pantsHoles × Circle :=
    (some ⟨1, by simp [pantsHoles]⟩, ⟨-Complex.I, by simp [Submonoid.unitSphere]⟩)
  have hx : g x.1 x.2 = leftPoint := by
    show -1 + 1 / 2 * -Complex.I = _
    rw [leftPoint]
    ring
  have hy : g y.1 y.2 = rightPoint := by
    show 1 + 1 / 2 * -Complex.I = _
    rw [rightPoint]
    ring
  have hpants : openHoledDisc 2 pantsHoles ⊆ openStringSurface g fun e : Empty => e.elim := by
    rintro z ⟨hz, hz'⟩
    rw [mem_ball_zero_iff] at hz
    refine ⟨(inside_roundDisc none).ge (mem_roundDisc_none.2 hz), ?_⟩
    rintro (h | h)
    · obtain ⟨c | a, hc⟩ := mem_iUnion.1 h
      · exact disjoint_left.1 (disjoint_inside _)
          ((inside_roundDisc none).ge (mem_roundDisc_none.2 hz)) hc
      · exact hz' (mem_iUnion₂.2 ⟨a, a.2, mem_closedBall_iff_norm.2
          (mem_roundDisc_some.1 ((cell_roundDisc (some a)).le hc))⟩)
    · obtain ⟨e, -⟩ := mem_iUnion.1 h
      exact e.elim
  have hfree : ∀ v : Option pantsHoles × Circle, g v.1 v.2 ∉ ⋃ e : Empty, (e.elim : Set ℂ) :=
    fun v h => (mem_iUnion.1 h).choose.elim
  have hsub : ∀ B, IsPantsArc B leftPoint rightPoint →
      B ⊆ openStringSurface g (fun e : Empty => e.elim) ∪ {g x.1 x.2, g y.1 y.2} := by
    intro B hB z hz
    rw [hx, hy]
    by_cases h : z ∈ ({leftPoint, rightPoint} : Set ℂ)
    · exact Or.inr h
    · exact Or.inl (hpants (FurtherTheory.PantsTriangle.mem_of_isPantsArc hB hz
        (fun e => h (Or.inl e)) fun e => h (Or.inr e)))
  have harc : ∀ B, IsPantsArc B leftPoint rightPoint → IsArc B (g x.1 x.2) (g y.1 y.2) :=
    fun B hB => by
      rw [hx, hy]
      exact FurtherTheory.PantsTriangle.isArc_of_isPantsArc hB
  have hstr := fun B hB => isStrings_empty.cons (hfree x) (hfree y) (harc B hB) (hsub B hB)
  have hS := isPantsArc_leftRight
  have hxy : y.1 ∉ ({x.1} : Set _) := fun h => by
    have := congrArg Subtype.val (Option.some.inj (mem_singleton_iff.1 h))
    norm_num at this
  obtain ⟨F, hF, hFg, hFA⟩ := (hstr _ hS).exists_homeomorph_of_regions (hstr _ hA) rfl
    (fun i => ⟨Homeomorph.refl ℂ, fun _ _ => rfl, fun _ => rfl⟩) fun u v h => by
      have hu := fun h' => (connectedComponentIn_nonempty_iff.1 ⟨_, h⟩).2 (Or.inr h')
      have hv := fun h' => (connectedComponentIn_subset _ _ h).2 (Or.inr h')
      have key := fun B hB => isStrings_empty.mem_connectedComponentIn_cons_iff (S := {x.1})
        (fun e => e.elim) rfl hxy (hfree x) (hfree y) (harc B hB) (hsub B hB) (u := u) (v := v)
      have hends : ∀ w : Option pantsHoles × Circle, _ → _ := fun w h' =>
        (hstr _ hS).place_mem_iff.2 ((hstr _ hA).place_mem_iff (x := w).1 h')
      exact (key _ hA (mt (hends u) hu) (mt (hends v) hv)).2 ((key _ hS hu hv).1 h)
  obtain ⟨T, hTF, hT⟩ := exists_homeomorph_replace F disjoint_roundDisc hFg
  refine ⟨T, fun z hz => ?_, ?_⟩
  · by_cases h : ∃ a : pantsHoles, z ∈ roundDisc (some a) '' closedBall 0 1
    · obtain ⟨a, w, hw, rfl⟩ := h
      exact hT a w (mem_closedBall_zero_iff.1 hw)
    · rw [hTF z fun h' => ?_]
      · refine hF z fun h' => hz ⟨mem_ball_zero_iff.2 (mem_roundDisc_none.1
          ((inside_roundDisc none).le h')), fun h'' => ?_⟩
        obtain ⟨a, ha, hza⟩ := mem_iUnion₂.1 h''
        exact h ⟨⟨a, ha⟩, mem_roundDisc_some.2 (mem_closedBall_iff_norm.1 hza)⟩
      · obtain ⟨a, ha⟩ := mem_iUnion.1 h'
        exact h ⟨a, image_mono ball_subset_closedBall ha⟩
  · refine (image_congr fun z hz => hTF z fun h => ?_).trans (hFA none)
    obtain ⟨a, ha⟩ := mem_iUnion.1 h
    have hza : z ∈ inside (range (g (some a))) := (inside_roundDisc (some a)).ge ha
    rcases (hstr _ hS).eq_or_of_mem_rimHole (e := none) (c := some a) hz (Or.inl hza) with
      ⟨rfl, e⟩ | ⟨rfl, e⟩ <;>
    exact disjoint_left.1 (disjoint_inside _) hza (e ▸ mem_range_self _)

end AdditionalLemmas.Lego
