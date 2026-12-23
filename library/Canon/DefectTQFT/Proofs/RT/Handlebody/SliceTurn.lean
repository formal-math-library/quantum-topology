/-
Turns of the handlebody in round slices.
-/
import Canon.DefectTQFT.Proofs.RT.Handlebody.SliceGauge
import Canon.DefectTQFT.Proofs.RT.Handlebody.SpaceMaps
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Turns in round slices

Where a region of space is read as a star-shaped set of slices in which the rounded profile
decreases along the rays, turning the round coordinates by an angle that depends on the place of
the slice and on the radius is a map of space carrying the handlebody onto itself.  Only a compact
set of round coordinates, a union of discs about the axis, is turned.

## Main definitions

* `DefectTQFT.HandlebodyModel.SliceTurn`: the region and its reading.
* `DefectTQFT.HandlebodyModel.SliceTurn.turn`: the turn by an angle function.

## Main results

* `DefectTQFT.HandlebodyModel.SliceTurn.exists_diffeo`: it is a diffeomorphism of the handlebody.
* `DefectTQFT.HandlebodyModel.SliceTurn.turn_of_top_le`: it is a rotation near the axis.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter
open DGGPR.StateSpace.Handlebody (toSpace solid openSolid)
open Canon.HandlebodyProfile (rounded)

noncomputable section

namespace DefectTQFT.HandlebodyModel

/-- The rotation of every slice by an angle depending on the place and the squared radius. -/
def rotateSlices (A : ℝ × ℝ → ℝ) (p : ℝ × ℂ) : ℝ × ℂ :=
  (p.1, Circle.exp (A (p.1, Complex.normSq p.2)) * p.2)

theorem normSq_rotateSlices (A : ℝ × ℝ → ℝ) (p : ℝ × ℂ) :
    Complex.normSq (rotateSlices A p).2 = Complex.normSq p.2 := by
  show Complex.normSq ((Circle.exp _ : ℂ) * p.2) = _
  rw [map_mul, Circle.normSq_coe, one_mul]

theorem rotateSlices_neg (A : ℝ × ℝ → ℝ) (p : ℝ × ℂ) :
    rotateSlices (-A) (rotateSlices A p) = p := by
  refine Prod.ext rfl ?_
  show (Circle.exp ((-A) (p.1, Complex.normSq (rotateSlices A p).2)) : ℂ) *
    ((Circle.exp (A (p.1, Complex.normSq p.2)) : ℂ) * p.2) = p.2
  rw [normSq_rotateSlices, ← mul_assoc, ← Circle.coe_mul, ← Circle.exp_add]
  simp

theorem rotateSlices_of_int {A : ℝ × ℝ → ℝ} {p : ℝ × ℂ} {n : ℤ}
    (h : A (p.1, Complex.normSq p.2) = n * (2 * Real.pi)) : rotateSlices A p = p := by
  refine Prod.ext rfl ?_
  show (Circle.exp (A (p.1, Complex.normSq p.2)) : ℂ) * p.2 = p.2
  rw [h, Circle.exp_int_mul_two_pi, Circle.coe_one, one_mul]

theorem contDiff_rotateSlices {A : ℝ × ℝ → ℝ} (hA : ContDiff ℝ ∞ A) :
    ContDiff ℝ ∞ (rotateSlices A) := by
  have hn : ContDiff ℝ ∞ fun p : ℝ × ℂ => Complex.normSq p.2 := by
    simp only [Complex.normSq_apply]
    exact ((Complex.reCLM.contDiff.comp contDiff_snd).mul
      (Complex.reCLM.contDiff.comp contDiff_snd)).add
      ((Complex.imCLM.contDiff.comp contDiff_snd).mul (Complex.imCLM.contDiff.comp contDiff_snd))
  have e : rotateSlices A = fun p => (p.1,
      Complex.exp ((A (p.1, Complex.normSq p.2) : ℝ) * Complex.I) * p.2) :=
    funext fun p => by simp [rotateSlices, Circle.coe_exp]
  rw [e]
  exact contDiff_fst.prodMk (((Complex.ofRealCLM.contDiff.comp
    (hA.comp (contDiff_fst.prodMk hn))).mul contDiff_const).cexp.mul contDiff_snd)

/-- A region of space read as star-shaped slices along which the rounded profile decreases, with
a compact union of discs in round coordinates above the middle level. -/
structure SliceTurn (g : ℕ) extends SliceField where
  /-- The reading in space. -/
  place : ℝ × ℂ → ℝ × ℝ × ℝ
  /-- The slice coordinates of a point of space. -/
  coord : ℝ × ℝ × ℝ → ℝ × ℂ
  /-- An open set on which they are smooth. -/
  region : Set (ℝ × ℝ × ℝ)
  /-- The round coordinates turned. -/
  discs : Set (ℝ × ℂ)
  isOpen_region : IsOpen region
  contDiffOn_place : ContDiffOn ℝ ∞ place domain
  contDiffOn_coord : ContDiffOn ℝ ∞ coord region
  place_mem : MapsTo place domain region
  coord_place : ∀ p ∈ domain, coord (place p) = p
  place_coord : ∀ q ∈ region, coord q ∈ domain → place (coord q) = q
  field_eq : ∀ p ∈ domain, field p = rounded (g + 1) (Skein.ofCoords3 (place p))
  middle_lt_low : Canon.StandardCollar.level (g + 1) / 2 < low
  isCompact_discs : IsCompact discs
  discs_subset : discs ⊆ toSliceField.roundCoord '' domain
  discs_le : ∀ p ∈ discs,
    Complex.normSq p.2 ≤ (edge - Canon.StandardCollar.level (g + 1) / 2) / coeff
  discs_round : ∀ t (w w' : ℂ), (t, w) ∈ discs → Complex.normSq w' = Complex.normSq w →
    (t, w') ∈ discs

namespace SliceTurn

variable {g : ℕ} (S : SliceTurn g)

/-- The points of space turned. -/
def turned : Set (ℝ × ℝ × ℝ) :=
  S.place '' (S.unround '' S.discs)

/-- The turn in round coordinates, read in space. -/
def turnFormula (A : ℝ × ℝ → ℝ) (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  S.place (S.unround (rotateSlices A (S.roundCoord (S.coord q))))

open Classical in
/-- The turn: the turn in round coordinates on the points turned, and nothing elsewhere. -/
def turn (A : ℝ × ℝ → ℝ) (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  if q ∈ S.turned then S.turnFormula A q else q

theorem unround_mem {p : ℝ × ℂ} (hp : p ∈ S.discs) :
    S.roundCoord (S.unround p) = p ∧ S.unround p ∈ S.domain :=
  SliceField.roundCoord_unround (S.discs_subset hp)

theorem isCompact_turned : IsCompact S.turned := by
  exact (S.isCompact_discs.image_of_continuousOn
    (SliceField.contDiffOn_unround.continuousOn.mono S.discs_subset)).image_of_continuousOn
    (S.contDiffOn_place.continuousOn.mono (by
      rintro _ ⟨p, hp, rfl⟩
      exact (S.unround_mem hp).2))

theorem mem_solid_iff {p : ℝ × ℂ} (hp : p ∈ S.domain) :
    (S.place p ∈ solid g ↔ Complex.normSq (S.roundCoord p).2 ≤
      (S.edge - Canon.StandardCollar.level (g + 1) / 2) / S.coeff) ∧
    (S.place p ∈ openSolid g ↔ Complex.normSq (S.roundCoord p).2 <
      (S.edge - Canon.StandardCollar.level (g + 1) / 2) / S.coeff) := by
  obtain ⟨h1, h2⟩ := SliceField.level_le_iff (S := S.toSliceField) S.middle_lt_low hp
  rw [lt_iff_le_and_ne, h1, ne_eq, h2, S.field_eq p hp]
  exact ⟨Iff.rfl, (lt_iff_le_and_ne (α := ℝ)).trans (and_congr_right' ne_comm)⟩

/-- Membership in the turned set. -/
theorem mem_turned_iff {p : ℝ × ℂ} (hp : p ∈ S.domain) :
    S.place p ∈ S.turned ↔ S.roundCoord p ∈ S.discs := by
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, e⟩
    obtain ⟨e1, e2⟩ := S.unround_mem hx
    have e3 : S.unround x = p := by
      rw [← S.coord_place p hp, ← e, S.coord_place _ e2]
    rw [e3] at e1
    rwa [← e1] at hx
  · intro h
    exact ⟨p, ⟨S.roundCoord p, h, SliceField.unround_roundCoord hp⟩, rfl⟩

theorem turned_subset_solid : S.turned ⊆ solid g := by
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  obtain ⟨e1, e2⟩ := S.unround_mem hx
  rw [(S.mem_solid_iff e2).1, e1]
  exact S.discs_le _ hx

variable {A : ℝ × ℝ → ℝ}

theorem turn_place_of_mem_discs {x : ℝ × ℂ} (hx : x ∈ S.discs) :
    S.turn A (S.place (S.unround x)) = S.place (S.unround (rotateSlices A x)) := by
  obtain ⟨e1, e2⟩ := S.unround_mem hx
  rw [turn, if_pos ⟨_, ⟨x, hx, rfl⟩, rfl⟩, turnFormula, S.coord_place _ e2, e1]

theorem rotateSlices_mem_discs {x : ℝ × ℂ} (hx : x ∈ S.discs) : rotateSlices A x ∈ S.discs :=
  S.discs_round x.1 x.2 (rotateSlices A x).2 hx (normSq_rotateSlices A x)

theorem mapsTo_turn : MapsTo (S.turn A) (solid g) (solid g) := by
  intro q hq
  by_cases h : q ∈ S.turned
  · obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := h
    rw [S.turn_place_of_mem_discs hx]
    exact S.turned_subset_solid ⟨_, ⟨_, S.rotateSlices_mem_discs hx, rfl⟩, rfl⟩
  · rwa [turn, if_neg h]

theorem turn_mem_openSolid_iff (q : ℝ × ℝ × ℝ) : S.turn A q ∈ openSolid g ↔ q ∈ openSolid g := by
  by_cases h : q ∈ S.turned
  · obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := h
    obtain ⟨e1, e2⟩ := S.unround_mem hx
    obtain ⟨e3, e4⟩ := S.unround_mem (S.rotateSlices_mem_discs (A := A) hx)
    rw [S.turn_place_of_mem_discs hx, (S.mem_solid_iff e4).2, e3, (S.mem_solid_iff e2).2, e1,
      normSq_rotateSlices]
  · rw [turn, if_neg h]

theorem turn_turn_neg (q : ℝ × ℝ × ℝ) : S.turn (-A) (S.turn A q) = q := by
  by_cases h : q ∈ S.turned
  · obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := h
    rw [S.turn_place_of_mem_discs hx, S.turn_place_of_mem_discs (S.rotateSlices_mem_discs hx),
      rotateSlices_neg]
  · rw [turn, turn, if_neg h, if_neg h]

variable (hA : ∀ p, p ∉ S.discs →
  Complex.normSq p.2 ≤ (S.edge - Canon.StandardCollar.level (g + 1) / 2) / S.coeff →
  ∃ n : ℤ, A (p.1, Complex.normSq p.2) = n * (2 * Real.pi))

include hA in
/-- On the solid part of the region the turn is the turn in round coordinates. -/
theorem turn_eq_formula {p : ℝ × ℂ} (hp : p ∈ S.domain) (hs : S.place p ∈ solid g) :
    S.turn A (S.place p) = S.turnFormula A (S.place p) := by
  by_cases h : S.place p ∈ S.turned
  · rw [turn, if_pos h]
  · rw [turn, if_neg h, turnFormula, S.coord_place p hp]
    obtain ⟨n, hn⟩ := hA (S.roundCoord p) (fun h' => h ((S.mem_turned_iff hp).2 h'))
      ((S.mem_solid_iff hp).1.1 hs)
    rw [rotateSlices_of_int hn, SliceField.unround_roundCoord hp]

include hA in
theorem contDiffWithinAt_turn (hsm : ContDiff ℝ ∞ A) (q : ℝ × ℝ × ℝ) :
    ContDiffWithinAt ℝ ∞ (S.turn A) (solid g) q := by
  by_cases h : q ∈ S.turned
  · have hq := h
    obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := h
    obtain ⟨e1, e2⟩ := S.unround_mem hx
    obtain ⟨e3, e4⟩ := S.unround_mem (S.rotateSlices_mem_discs (A := A) hx)
    have hreg := S.isOpen_region.mem_nhds (S.place_mem e2)
    have hc : ContDiffAt ℝ ∞ S.coord (S.place (S.unround x)) :=
      S.contDiffOn_coord.contDiffAt hreg
    have hr : ContDiffAt ℝ ∞ (fun q => rotateSlices A (S.roundCoord (S.coord q)))
        (S.place (S.unround x)) := by
      refine ((contDiff_rotateSlices hsm).contDiffAt.comp _
        (ContDiffAt.comp (g := S.roundCoord) _ ?_ hc) :)
      rw [S.coord_place _ e2]
      exact SliceField.contDiffOn_roundCoord.contDiffAt (S.isOpen_domain.mem_nhds e2)
    have hf : ContDiffAt ℝ ∞ (S.turnFormula A) (S.place (S.unround x)) := by
      have hi : rotateSlices A (S.roundCoord (S.coord (S.place (S.unround x)))) =
          rotateSlices A x := by rw [S.coord_place _ e2, e1]
      refine ContDiffAt.comp (g := S.place) _ ?_ (ContDiffAt.comp (g := S.unround) _ ?_ hr)
      · rw [hi]
        exact S.contDiffOn_place.contDiffAt (S.isOpen_domain.mem_nhds e4)
      · rw [hi]
        exact SliceField.contDiffOn_unround.contDiffAt (SliceField.isOpen_image.mem_nhds
          (S.discs_subset (S.rotateSlices_mem_discs hx)))
    refine hf.contDiffWithinAt.congr_of_eventuallyEq ?_ (by rw [turn, if_pos hq])
    have hev : ∀ᶠ v in 𝓝 (S.place (S.unround x)), S.coord v ∈ S.domain :=
      hc.continuousAt.eventually_mem (S.isOpen_domain.mem_nhds (by rwa [S.coord_place _ e2]))
    filter_upwards [nhdsWithin_le_nhds hev, nhdsWithin_le_nhds hreg, self_mem_nhdsWithin]
      with v hv hvr hvs
    have e := S.place_coord v hvr hv
    rw [← e] at hvs ⊢
    exact S.turn_eq_formula hA hv hvs
  · refine (contDiffAt_id.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [S.isCompact_turned.isClosed.isOpen_compl.mem_nhds h] with v hv
    exact if_neg hv

include hA in
/-- **The turn is a diffeomorphism of the handlebody.** -/
theorem exists_diffeo (hsm : ContDiff ℝ ∞ A) {p₀ : ℝ × ℝ × ℝ} (hp₀ : p₀ ∈ openSolid g)
    (hn : p₀ ∉ S.turned) :
    ∃ (Φ : HandlebodyDiffeo g)
      (f : (DGGPR.StateSpace.Handlebody.surface g).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
        (DGGPR.StateSpace.Handlebody.surface g).carrier),
      (DGGPR.StateSpace.Handlebody.bordism g).orientation.Preserves
        (DGGPR.StateSpace.Handlebody.bordism g).orientation Φ ∧
      (∀ w, toSpace g (Φ w) = S.turn A (toSpace g w)) ∧
      ∀ y, Φ ((DGGPR.StateSpace.Handlebody.bordism g).outEnd y) =
        (DGGPR.StateSpace.Handlebody.bordism g).outEnd (f y) := by
  have hneg : ∀ p, p ∉ S.discs →
      Complex.normSq p.2 ≤ (S.edge - Canon.StandardCollar.level (g + 1) / 2) / S.coeff →
      ∃ n : ℤ, (-A) (p.1, Complex.normSq p.2) = n * (2 * Real.pi) := fun p hp hl => by
    obtain ⟨n, hn⟩ := hA p hp hl
    exact ⟨-n, by simp [hn]⟩
  exact exists_diffeo_of_spaceMaps S.mapsTo_turn S.mapsTo_turn
    (fun p _ => S.turn_turn_neg p)
    (fun p _ => by simpa using S.turn_turn_neg (A := -A) p)
    (fun p _ => S.turn_mem_openSolid_iff p) (fun p _ => S.contDiffWithinAt_turn hA hsm p)
    (fun p _ => S.contDiffWithinAt_turn hneg hsm.neg p) hp₀ (by
      filter_upwards [S.isCompact_turned.isClosed.isOpen_compl.mem_nhds hn] with v hv
      exact if_neg hv)

/-- **Where the function is high before and after, the turn is a rotation of the slice.** -/
theorem turn_of_top_le {p : ℝ × ℂ} (hp : p ∈ S.domain) (ht : p ∈ S.discs)
    (h : S.top ≤ S.field p) (hp' : rotateSlices A p ∈ S.domain)
    (h' : S.top ≤ S.field (rotateSlices A p)) :
    S.turn A (S.place p) = S.place (rotateSlices A p) := by
  have hm : S.place p ∈ S.turned :=
    (S.mem_turned_iff hp).2 (by rwa [SliceField.roundCoord_of_ge h])
  rw [turn, if_pos hm, turnFormula, S.coord_place p hp, SliceField.roundCoord_of_ge h]
  conv_lhs => rw [← SliceField.roundCoord_of_ge h', SliceField.unround_roundCoord hp']

/-- Outside the turned places nothing moves. -/
theorem turn_of_notMem {q : ℝ × ℝ × ℝ}
    (h : ∀ p ∈ S.domain, S.roundCoord p ∈ S.discs → S.place p ≠ q) : S.turn A q = q := by
  rw [turn, if_neg]
  rintro ⟨_, ⟨x, hx, rfl⟩, e⟩
  obtain ⟨e1, e2⟩ := S.unround_mem hx
  exact h _ e2 (by rwa [e1]) e

end SliceTurn

end DefectTQFT.HandlebodyModel

end
