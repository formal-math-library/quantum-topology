/-
The map of a presentation carried to the sphere off the drawing with bands.
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Sphere.BandLayout
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Sphere.LayoutGraph
import Canon.Lemmas.Manifold3.SurgeryMap
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.LoopPresentation

/-!
# The sphere of a presentation with bands

The drawing of a presentation with a band on each component of the link is a graph in the sphere
that contains the link.  Off it the surgery map leads off the graph of the filling, so the map seen
from the viewer is one of the complement of this graph.

## Main definitions

* `ShortProofs.SurgeryHQFT.bandGraph`: the graph.
* `ShortProofs.SurgeryHQFT.bandPlace`, `bandMap`: its complement to that of the graph of the
  filling, and the map.
-/

open Set CategoryTheory TensorCat DefectTQFT HQFT Braid Braid.ClosedBraid
open FieldTheoryResults.SurgeryHQFT
open scoped Manifold ContDiff Topology

universe w w' v' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {P : Filling S φ}
  (Q : SurgeryPresentation P)

/-- The drawing with bands as a graph in the sphere. -/
abbrev bandGraph : RibbonGraph sphereBare.toCobordism :=
  layoutGraph (bandLayout Q)

/-- The arc of the graph with bands of an arc or a band. -/
abbrev bandGraphArc (b : P.graph.Arc ⊕ Fin Q.components) : (bandGraph Q).Arc :=
  bandArc Q b

/-- The coupons of the presentation in the graph with bands. -/
theorem bandGraph_coupon_old (c : Fin P.graph.coupons) (q : ℝ × ℝ × ℝ) :
    (bandGraph Q).coupon (Fin.castAdd Q.components c) q =
      spaceSphere (drawnCoupon Q.slots (P.firstSlot Q.segments c) (P.graph.size c) q) := by
  show spaceSphere (drawnCoupon Q.slots (bandFirst Q _) (bandSize Q _) q) = _
  rw [bandFirst, bandSize, Fin.append_left, Fin.append_left]

/-- The coupon of a band. -/
theorem bandGraph_coupon_band (c : Fin Q.components) (q : ℝ × ℝ × ℝ) :
    (bandGraph Q).coupon (Fin.natAdd P.graph.coupons c) q =
      spaceSphere (drawnCoupon Q.slots (Q.componentSlot c) 1 q) := by
  show spaceSphere (drawnCoupon Q.slots (bandFirst Q _) (bandSize Q _) q) = _
  rw [bandFirst, bandSize, Fin.append_right, Fin.append_right]

/-- The arcs of the graph with bands. -/
theorem bandGraph_arc (b : P.graph.Arc ⊕ Fin Q.components) (q : ℝ × ℝ × ℝ) :
    (bandGraph Q).arc (bandArc Q b) q =
      spaceSphere (drawnArc Q.word (Sum.elim Q.slot Q.componentSlot b) (bandTurns Q b) q) := by
  show spaceSphere (drawnArc Q.word ((bandLayout Q).slot _) ((bandLayout Q).turns _) q) = _
  rw [bandLayout_slot, bandLayout_turns]

/-- **The link lies in the bands.** -/
theorem link_mem_support (c : Fin Q.components) (s : ℝ) :
    spaceSphere (Q.link c s) ∈ (bandGraph Q).support := by
  have hpi := Real.pi_pos
  set per := period Q c
  have hper : (1 : ℝ) ≤ per := by exact_mod_cast period_pos Q c
  set L : ℝ := per * (2 * Real.pi)
  have hL : 0 < L := by positivity
  set ψ : ℝ := (per : ℝ) * s
  rw [Q.link_eq]
  set θ := ψ - ⌊(ψ + Real.pi / 4) / L⌋ * L
  have hθ : θ ∈ Ico (-(Real.pi / 4)) (L - Real.pi / 4) := by
    have h1 := Int.floor_le ((ψ + Real.pi / 4) / L)
    have h2 := Int.lt_floor_add_one ((ψ + Real.pi / 4) / L)
    rw [le_div_iff₀ hL] at h1
    rw [div_lt_iff₀ hL] at h2
    constructor <;> simp only [θ] <;> nlinarith
  have hpt : spacePoint Q.slots (drawnPoint Q.word (Q.componentSlot c) ψ) ψ =
      spacePoint Q.slots (drawnPoint Q.word (Q.componentSlot c) θ) θ := by
    have e : ψ = θ + ((per * ⌊(ψ + Real.pi / 4) / L⌋ : ℤ) : ℝ) * (2 * Real.pi) := by
      simp only [θ, L]
      push_cast
      ring
    rw [e, Exact.drawnPoint_add_int_mul, spacePoint_add_int_mul, zpow_mul, zpow_natCast,
      Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self (pow_period Q c)]
  show spaceSphere (spacePoint Q.slots (drawnPoint Q.word (Q.componentSlot c) ψ) ψ) ∈ _
  rw [hpt]
  rcases le_or_gt θ (Real.pi / 4) with h | h
  · left
    refine mem_iUnion.2 ⟨Fin.natAdd _ c, (1 / 2, (1 - θ / (Real.pi / 4)) / 2, 0),
      ⟨by norm_num, ⟨?_, ?_⟩, rfl⟩, ?_⟩
    · have : θ / (Real.pi / 4) ≤ 1 := (div_le_one (by positivity)).2 h
      linarith
    · have : -1 ≤ θ / (Real.pi / 4) := (le_div_iff₀ (by positivity)).2 (by linarith [hθ.1])
      linarith
    · have habs : |θ| ≤ Real.pi / 2 := abs_le.2 ⟨by linarith [hθ.1], by linarith⟩
      rw [bandGraph_coupon_band, Exact.drawnPoint_of_abs_le Q.word _ habs]
      refine congrArg spaceSphere ?_
      simp only [drawnCoupon, zero_div, Complex.ofReal_zero, zero_mul, sub_zero]
      rw [show Real.pi / 4 * (1 - 2 * ((1 - θ / (Real.pi / 4)) / 2)) = θ by field_simp; ring]
      norm_num
  · right
    refine mem_iUnion.2 ⟨bandGraphArc Q (.inr c), ?_⟩
    have hend : drawnAngle per 1 = L - Real.pi / 4 := by
      rw [(Exact.drawnAngle_near_ends per).2 1 (by norm_num)]
      ring
    obtain ⟨u, hu, hue⟩ := intermediate_value_Icc (zero_le_one (α := ℝ))
      (Exact.contDiff_drawnAngle per).continuous.continuousOn
      (show θ ∈ Icc (drawnAngle per 0) (drawnAngle per 1) by
        rw [hend, (Exact.drawnAngle_near_ends per).1 0 (by norm_num)]
        exact ⟨by linarith, hθ.2.le⟩)
    refine ⟨(1 / 2, 1 - u, 0), ⟨rfl, ⟨by linarith [hu.2], by linarith [hu.1]⟩, rfl⟩, ?_⟩
    rw [bandGraph_arc]
    show spaceSphere (drawnArc Q.word (Q.componentSlot c) per (1 / 2, 1 - u, 0)) = _
    simp [drawnArc, hue]

/-- The drawn coupons keep off the link. -/
theorem drawnCoupon_ne_link (c : Fin P.graph.coupons) {q : ℝ × ℝ × ℝ} (hq : q ∈ box)
    (i : Fin Q.components) (s : ℝ) :
    Q.link i s ≠ drawnCoupon Q.slots (P.firstSlot Q.segments c) (P.graph.size c) q := fun e => by
  have hpi := Real.pi_pos
  obtain ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩, hz0, hz1⟩ := hq
  have h1 : (1 : ℝ) ≤ P.graph.size c := by exact_mod_cast P.graph.size_pos c
  set p := P.firstSlot Q.segments c with hp
  set r := P.graph.size c with hr
  have hpr : p + r ≤ Q.slots := by
    have := (Q.slot ⟨c, r - 1, Nat.sub_lt (P.graph.size_pos c) one_pos⟩).isLt
    rw [Q.slot_eq] at this
    have := P.graph.size_pos c
    simp only at *
    omega
  have h2 : (p : ℝ) + r ≤ Q.slots := by exact_mod_cast hpr
  rw [Q.link_eq, drawnCoupon, spacePoint, spacePoint] at e
  set ψ := (Function.minimalPeriod (strandPerm Q.word) (Q.componentSlot i) : ℝ) * s
  set φ₀ := Real.pi / 4 * (1 - 2 * q.2.1) with hφ₀
  set a := (p : ℝ) - 3 / 8 + q.1 * ((r : ℝ) - 1 / 4) with ha
  have ha1 : a ≤ (p : ℝ) + r - 5 / 8 := by rw [ha]; nlinarith
  have ha0 : (p : ℝ) - 3 / 8 ≤ a := by rw [ha]; nlinarith
  obtain ⟨e', m, hm⟩ := cyl_eq_cyl
    (show 0 < (pagePos Q.slots (drawnPoint Q.word (Q.componentSlot i) ψ)).1 by
      simp only [pagePos]
      linarith [(Exact.drawnPoint_re_mem Q.word (Q.componentSlot i) ψ).2])
    (show 0 < (pagePos Q.slots ((a : ℂ) - (q.2.2 / 8 : ℝ) * Complex.I)).1 by
      simp [pagePos]
      linarith) e
  simp only [pagePos, Prod.mk.injEq] at e'
  have habs : |φ₀| ≤ Real.pi / 2 := abs_le.2 ⟨by rw [hφ₀]; nlinarith, by rw [hφ₀]; nlinarith⟩
  rw [show ψ = φ₀ + ((m : ℤ) : ℝ) * (2 * Real.pi) by linarith, Exact.drawnPoint_add_int_mul,
    Exact.drawnPoint_of_abs_le Q.word _ habs] at e'
  simp at e'
  set k₀ := (strandPerm Q.word ^ m) (Q.componentSlot i)
  have hlo : p ≤ k₀.val := by
    have : (p : ℝ) < k₀.val + 1 := by linarith [e'.1]
    exact Nat.lt_succ_iff.1 (by exact_mod_cast this)
  have hhi : k₀.val < p + r := by
    have : (k₀.val : ℝ) < p + r := by linarith [e'.1]
    exact_mod_cast this
  refine not_sameCycle_slot Q i ⟨c, k₀.val - p, by omega⟩ ⟨m, Fin.ext ?_⟩
  rw [Q.slot_eq]
  simp only
  show k₀.val = _
  omega

/-- The drawn arcs keep off the link. -/
theorem drawnArc_ne_link (a : P.graph.Arc) {q : ℝ × ℝ × ℝ} (hq : q ∈ box) (i : Fin Q.components)
    (s : ℝ) : Q.link i s ≠ drawnArc Q.word (Q.slot a) (Q.turns a) q := fun e => by
  rw [Q.link_eq] at e
  exact Exact.drawnArc_ne_drawnLoop Q.word (not_sameCycle_slot Q i a) _
    (Exact.box_subset_arcDomain hq) s e.symm

/-- A point of space off the link in the round sphere. -/
theorem stereoInv_mem_complement {p : EuclideanSpace ℝ (Fin 3)} (h : ∀ i s, Q.link i s ≠ p) :
    Knot.stereoInv p ∈ Q.link.toSphere.complement := by
  rw [Knot.Link.mem_complement]
  exact fun i s e => h i s (Knot.stereoInv_injective e)

/-- **Off the drawing with bands the surgery map leads off the graph.** -/
theorem sphereBack_mem {y : SphereCobordism.Sphere} (hy : y ∈ (bandGraph Q).supportᶜ) :
    sphereBack y ∈ Q.link.toSphere.complement ∧ Q.surgery (sphereBack y) ∈ P.graph.supportᶜ := by
  have hc : sphereBack y ∈ Q.link.toSphere.complement := by
    rw [Knot.Link.mem_complement]
    intro i s e
    refine hy ?_
    rw [← sphereSurgery_sphereBack y, ← e]
    exact link_mem_support Q i s
  refine ⟨hc, fun hs => ?_⟩
  have key : ∀ p : EuclideanSpace ℝ (Fin 3), (∀ i s, Q.link i s ≠ p) →
      Q.surgery (sphereBack y) = Q.surgery (Knot.stereoInv p) →
        y = spaceSphere p := fun p hp e => by
    rw [← sphereSurgery_sphereBack y,
      Q.isSurgeryMap.injOn hc (stereoInv_mem_complement Q hp) e]
    rfl
  rcases hs with hs | hs <;> simp only [mem_iUnion, mem_image] at hs
  · obtain ⟨c, ⟨s, t, z⟩, ⟨hs, ht, rfl : z = 0⟩, e⟩ := hs
    have hq : (s, t, (0 : ℝ)) ∈ box := ⟨hs, ht, by norm_num⟩
    refine hy (Or.inl (mem_iUnion.2 ⟨Fin.castAdd _ c, (s, t, 0), ⟨hs, ht, rfl⟩, ?_⟩))
    rw [bandGraph_coupon_old]
    exact (key _ (drawnCoupon_ne_link Q c hq) (e.symm.trans (Q.coupon_eq c _ hq))).symm
  · obtain ⟨a, ⟨s, t, z⟩, ⟨rfl : s = 1 / 2, ht, rfl : z = 0⟩, e⟩ := hs
    have hq : ((1 / 2 : ℝ), t, (0 : ℝ)) ∈ box := ⟨by norm_num, ht, by norm_num⟩
    refine hy (Or.inr (mem_iUnion.2 ⟨bandGraphArc Q (.inl a), (1 / 2, t, 0),
      ⟨rfl, ht, rfl⟩, ?_⟩))
    rw [bandGraph_arc]
    exact (key _ (drawnArc_ne_link Q a hq) (e.symm.trans (Q.arc_eq a _ hq))).symm

/-- The surgery map from the complement of the drawing with bands to that of the graph. -/
def bandPlace : C(↥(bandGraph Q).supportᶜ, ↥P.graph.supportᶜ) :=
  ⟨fun y => ⟨Q.surgery (sphereBack y.1), (sphereBack_mem Q y.2).2⟩,
    Continuous.subtype_mk (Q.isSurgeryMap.continuousOn.comp_continuous
      (sphereBack.continuous.comp continuous_subtype_val) fun y => (sphereBack_mem Q y.2).1) _⟩

/-- **The map on the complement of the drawing with bands**: the one seen from the viewer. -/
def bandMap : C(↥(bandGraph Q).supportᶜ, X) :=
  Q.viewed.comp (bandPlace Q)

/-- The place over a point of space. -/
theorem bandPlace_spaceSphere {p : EuclideanSpace ℝ (Fin 3)}
    (h : spaceSphere p ∈ (bandGraph Q).supportᶜ) :
    (bandPlace Q ⟨spaceSphere p, h⟩ : P.bare.W) = Q.surgery (Knot.stereoInv p) :=
  congrArg Q.surgery (sphereBack_spaceSphere p)

end ShortProofs.SurgeryHQFT

end
