/-
The ribbons of a network which is placed on a triangulation.
-/
import Canon.Lemmas.DefectTQFT.FRS.Triangulation.Basic

/-!
# The ribbons of a placed network

In a network which is placed on a triangulation every ribbon ends at a coupon.  The fragment of this
coupon shows which ribbons are those of modules, the vertical ones and those of boundary fields.

## Main results

* `DefectTQFT.FRS.DualTriangulation.Placement.exists_coupon`
* `DefectTQFT.FRS.DualTriangulation.Placement.endsAsModule_iff`
* `DefectTQFT.FRS.DualTriangulation.Placement.isVertical_iff`
* `DefectTQFT.FRS.DualTriangulation.Placement.isBoundaryLeg_iff`
-/

open CategoryTheory MonoidalCategory Set

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {N : Network X}
  {D : Double X} {T : DualTriangulation X}

/-- An end of a ribbon which is not free is at a coupon. -/
theorem Network.exists_mem_legs (N : Network X) {r : Fin N.graph.ribbons} {i : Bool}
    (h : ¬ N.graph.IsFree (r, i)) : ∃ c top, (r, i) ∈ N.graph.legs c top := by
  by_contra! h1
  exact h ⟨N.annular_eq r, h1⟩

namespace DualTriangulation.Placement

variable (P : T.Placement N D)

include P

/-- An end of a ribbon which is not free is at the bottom or at the top of a fragment. -/
theorem exists_coupon {y : T.Band} {i : Bool} (h : ¬ N.graph.IsFree (P.ribbon y, i)) :
    ∃ c S bot top, T.IsFragment (N.kind c) S bot top ∧
      N.LegsAre c (bot.map P.ribbon) (top.map P.ribbon) ∧ y ∈ bif i then bot else top := by
  obtain ⟨c, top', hc⟩ := N.exists_mem_legs h
  obtain ⟨S, bot, top, hF, hL, -⟩ := P.fragment c
  refine ⟨c, S, bot, top, hF, hL, ?_⟩
  cases top' with
  | false =>
    rw [hL.1] at hc
    obtain ⟨r, hr, h1⟩ := List.mem_map.1 hc
    obtain ⟨y', hy, rfl⟩ := List.mem_map.1 hr
    obtain ⟨h2, rfl⟩ := Prod.mk.inj h1
    exact P.ribbon.injective h2 ▸ hy
  | true =>
    rw [hL.2] at hc
    obtain ⟨r, hr, h1⟩ := List.mem_map.1 hc
    obtain ⟨y', hy, rfl⟩ := List.mem_map.1 hr
    obtain ⟨h2, rfl⟩ := Prod.mk.inj h1
    exact P.ribbon.injective h2 ▸ hy

/-- Every ribbon ends at the bottom of a coupon. -/
theorem exists_coupon_bottom (y : T.Band) : ∃ c S bot top, T.IsFragment (N.kind c) S bot top ∧
    N.LegsAre c (bot.map P.ribbon) (top.map P.ribbon) ∧ y ∈ bot :=
  P.exists_coupon (i := true) (by simp [P.free])

/-- The ribbon at a given place of the bottom of a coupon. -/
theorem getElem?_legs {c : Fin N.graph.coupons} {bot top : List T.Band}
    (h : N.LegsAre c (bot.map P.ribbon) (top.map P.ribbon)) (i : ℕ) (y : T.Band) :
    (N.graph.legs c false)[i]? = some (P.ribbon y, true) ↔ bot[i]? = some y := by
  simp [h.1]

/-- The ribbons of modules are those on the boundary edges. -/
theorem endsAsModule_iff {y : T.Band} : N.EndsAsModule (P.ribbon y) ↔ ∃ e, y = .module e := by
  constructor
  · rintro ⟨c, hk, hc⟩
    obtain ⟨S, bot, top, hF, hL, -⟩ := P.fragment c
    rw [P.getElem?_legs hL] at hc
    generalize N.kind c = κ at hF hk
    cases hF <;> simp_all [eq_comm]
  · rintro ⟨e, rfl⟩
    obtain ⟨c, S, bot, top, hF, hL, hy⟩ := P.exists_coupon_bottom (.module e)
    refine ⟨c, ?_, (P.getElem?_legs hL 0 _).2 ?_⟩ <;> generalize N.kind c = κ at hF <;>
      cases hF <;> simp_all

/-- The vertical ribbons. -/
theorem isVertical_iff {y : T.Band} {b : X.Bulk} {above : Bool} :
    N.IsVertical b above (P.ribbon y) ↔ y = .column b above := by
  constructor
  · rintro ⟨c, hk, hc⟩
    obtain ⟨S, bot, top, hF, hL, -⟩ := P.fragment c
    rw [P.getElem?_legs hL] at hc
    rw [hk] at hF
    cases hF
    cases above <;> simp_all [eq_comm]
  · rintro rfl
    obtain ⟨c, S, bot, top, hF, hL, hy⟩ := P.exists_coupon_bottom (.column b above)
    refine ⟨c, ?_, (P.getElem?_legs hL _ _).2 ?_⟩ <;> generalize N.kind c = κ at hF <;>
      cases hF <;> cases above <;> simp_all

/-- The ribbons of boundary fields. -/
theorem isBoundaryLeg_iff {y : T.Band} {b : X.Bdry} :
    N.IsBoundaryLeg b (P.ribbon y) ↔ y = .leg b := by
  constructor
  · rintro ⟨c, hk, hc⟩
    obtain ⟨S, bot, top, hF, hL, -⟩ := P.fragment c
    rw [P.getElem?_legs hL] at hc
    rw [hk] at hF
    cases hF
    simp_all [eq_comm]
  · rintro rfl
    obtain ⟨c, S, bot, top, hF, hL, hy⟩ := P.exists_coupon_bottom (.leg b)
    refine ⟨c, ?_, (P.getElem?_legs hL 1 _).2 ?_⟩ <;> generalize N.kind c = κ at hF <;>
      cases hF <;> simp_all

end DualTriangulation.Placement

end DefectTQFT.FRS
