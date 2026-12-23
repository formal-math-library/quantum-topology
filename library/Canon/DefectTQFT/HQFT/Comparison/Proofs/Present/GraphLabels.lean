/-
The labels of a drawn graph read from a map seen from the viewer.
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Present.BraidTurns
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Present.Viewed
import Canon.Lemmas.FurtherProofs.SurgeryHQFT.Proofs.Kink.DrawnStrand

/-!
# The labels of a drawn graph

A map homotopic to that of a filling and constant high above the page gives degrees of the paths
of the free points of a drawing.  Along them the elements of the tracks of coupons and arcs are
differences of potentials, and the degrees of the arcs are values of rings.

## Main definitions

* `FieldTheoryResults.SurgeryHQFT.GraphBraid.viewDegree`: the degrees of paths of free points.
* `FieldTheoryResults.SurgeryHQFT.GraphBraid.couponShift`, `GraphBraid.laneBase`: shifts and bases.

## Main results

* `FieldTheoryResults.SurgeryHQFT.GraphBraid.couponShift_mul_inElem`, `couponShift_mul_outElem`: moved
  elements of inputs and outputs are labels of lanes.
* `FieldTheoryResults.SurgeryHQFT.GraphBraid.ringValue_owner`: rings have the degrees of arcs and
  components.
-/

open Set CategoryTheory TensorCat DefectTQFT HQFT Braid
open DefectTQFT.SurgeryHQFT (PathDegree mapDegree)
open Complex (I)
open scoped Manifold

universe w w' v' v u

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT

attribute [local instance] contractibleSpace_lowDomain contractibleSpace_laneDomain

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {P : Filling S φ}

namespace GraphBraid

variable (Q : GraphBraid P) (hQ : Q.IsExact) (γ : ∀ z, Path x z)
  {g : C(↥P.graph.supportᶜ, X)} (H : P.map.Homotopy g)

variable (g) in
/-- The degrees of the paths of free points under a map of the complement of the graph. -/
def viewDegree : PathDegree (drawnFree Q.word Q.first (Q.first + P.ports)) G :=
  (mapDegree φ γ g).comap (Q.freePlace hQ)

/-- A path of free points has the degree of its image. -/
theorem deg_eq_viewDegree {u v : ↥P.graph.supportᶜ} (q : Path u v)
    {u' v' : drawnFree Q.word Q.first (Q.first + P.ports)} (q' : Path u' v')
    (h : ∀ t, q t = Q.freePlace hQ (q' t)) :
    (mapDegree φ γ g).deg q = (Q.viewDegree hQ γ g).deg q' :=
  (mapDegree φ γ g).deg_eq_of_apply_eq q (q'.map (Q.freePlace hQ).continuous) h

/-- The degrees do not see full turns. -/
theorem viewDegree_shift (j : ℤ) {u v : drawnFree Q.word Q.first (Q.first + P.ports)}
    (q : Path u v) :
    (Q.viewDegree hQ γ g).deg (q.map (drawnShift Q.word Q.first (Q.first + P.ports) j).continuous) =
      (Q.viewDegree hQ γ g).deg q :=
  (mapDegree φ γ g).deg_eq_of_apply_eq _ _ fun _ => Subtype.ext
    (congrArg (fun y => Q.surgery (Knot.stereoInv y)) (spacePoint_add_int_mul _ _ j))

section High

variable (hhigh : ∀ p : EuclideanSpace ℝ (Fin 3), 1 ≤ p 2 →
  ∀ h, g ⟨Q.surgery (Knot.stereoInv p), h⟩ = x)

include hhigh in
/-- The viewer's side is blind. -/
theorem viewDegree_high {u v : drawnFree Q.word Q.first (Q.first + P.ports)} (q : Path u v)
    (h : ∀ t, (q t : ℂ × ℝ).1.im ≤ -1) : (Q.viewDegree hQ γ g).deg q = 1 :=
  mapDegree_eq_one_of_const φ γ g _ (z := x) fun t => hhigh _ (by
    rw [spacePoint_apply_two]
    linarith [h t]) _

end High

/-- The element between the track of an arc and its base seen from the viewer. -/
def arcTie (a : P.graph.Arc) : G :=
  (pathClass φ γ (P.colouring.arcTrack a) * pathClass φ γ (H.evalAt (P.graph.arcBase a)))⁻¹

/-- The element between the track of a coupon and its base seen from the viewer. -/
def couponTie (c : Fin P.graph.coupons) : G :=
  (pathClass φ γ (P.colouring.couponTrack c) * pathClass φ γ (H.evalAt (P.graph.couponBase c)))⁻¹

/-- The degree under the map of the filling. -/
theorem mapDegree_map_eq {u v : ↥P.graph.supportᶜ} (q : Path u v) :
    (mapDegree φ γ P.map).deg q = pathClass φ γ (H.evalAt u) * (mapDegree φ γ g).deg q *
      (pathClass φ γ (H.evalAt v))⁻¹ :=
  eq_mul_inv_of_mul_eq (mapDegree_mul_evalAt φ γ H q)

/-- A point below a real point of the page about the angle `0`, at the height of the copy. -/
def lowReal (r θ : ℝ) (hr : r ≤ Q.slots) (hθ : |θ| ≤ Real.pi / 2) : lowDomain Q.slots :=
  ⟨((r : ℂ) + ((-(1 / 8) : ℝ) : ℂ) * I, θ), by simpa using hr, by simp, hθ⟩

/-- The left end of a coupon on the line of the slots. -/
def couponLeft (c : Fin P.graph.coupons) : ℝ :=
  ((Q.first + P.portStart c : ℕ) : ℝ) - 3 / 8

/-- The length of a coupon. -/
def couponWidth (c : Fin P.graph.coupons) : ℝ :=
  (P.graph.size c : ℝ) - 1 / 4

/-- A coupon is within the page. -/
theorem couponLeft_add_le (c : Fin P.graph.coupons) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    Q.couponLeft c + s * couponWidth (P := P) c ≤ Q.slots := by
  have h1 : (1 : ℝ) ≤ P.graph.size c := by exact_mod_cast P.graph.size_pos c
  have h2 : ((Q.first + P.portStart c + P.graph.size c : ℕ) : ℝ) ≤ Q.slots := by
    exact_mod_cast (show Q.first + P.portStart c + P.graph.size c ≤ Q.slots by
      linarith [portStart_add_size_le P c, Q.first_add_ports])
  rw [Nat.cast_add] at h2
  unfold couponLeft couponWidth
  nlinarith [hs.1, hs.2]

/-- The middle of a coupon. -/
theorem half_mem_Icc : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num

/-- A point between the middle and a port. -/
theorem toPort_mem_Icc {pp : ℝ} (hpp : pp ∈ Icc (0 : ℝ) 1) (t : unitInterval) :
    (1 - (t : ℝ)) / 2 + (t : ℝ) * pp ∈ Icc (0 : ℝ) 1 :=
  ⟨by nlinarith [t.2.1, t.2.2, hpp.1], by nlinarith [t.2.1, t.2.2, hpp.2]⟩

/-- A port is at its slot. -/
theorem couponLeft_add_portPlace (c : Fin P.graph.coupons) (j : Fin (P.graph.size c)) :
    Q.couponLeft c + portPlace (P.graph.size c) j (1 / 2) * couponWidth (P := P) c =
      (Q.first : ℝ) + P.portStart c + (j : ℕ) := by
  have h1 : (1 : ℝ) ≤ P.graph.size c := by exact_mod_cast P.graph.size_pos c
  have h4 : (4 : ℝ) * P.graph.size c - 1 ≠ 0 := by linarith
  simp only [couponLeft, couponWidth, portPlace]
  push_cast
  field_simp
  ring

/-- The points of the parallel copy of a coupon. -/
theorem coupon_point (c : Fin P.graph.coupons) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    P.graph.coupon c (s, t, 1) = Q.surgery (Knot.stereoInv (spacePoint Q.slots
      (((Q.couponLeft c + s * couponWidth (P := P) c : ℝ) : ℂ) + ((-(1 / 8) : ℝ) : ℂ) * I)
      (Real.pi / 4 * (1 - 2 * t)))) := by
  rw [((Q.coupon_eq c).self_of_nhdsSet (s, t, (1 : ℝ)) ⟨hs, ht, by norm_num⟩).2]
  simp [drawnCoupon, couponLeft, couponWidth]
  ring_nf

include hQ in
/-- The points of the parallel copy of an arc. -/
theorem arc_point (a : P.graph.Arc) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    P.graph.arc a (1 / 2, t, 1) = Q.surgery (Knot.stereoInv (spacePoint Q.slots
      (drawnPoint Q.word (Q.slot a) (drawnAngle (Q.turns a) (1 - t)) +
        ((-(1 / 8) : ℝ) : ℂ) * I) (drawnAngle (Q.turns a) (1 - t)))) := by
  have hbox : ((1 / 2 : ℝ), t, (1 : ℝ)) ∈ box := ⟨by norm_num, ht, by norm_num⟩
  rw [((Q.arc_eq a).self_of_nhdsSet _ hbox).2, hQ.2 a _ hbox]
  simp [drawnArc]
  ring_nf

include hQ in
/-- The points of the meridian of an arc. -/
theorem arc_meridian (a : P.graph.Arc) (s : unitInterval) :
    P.graph.arc a (meridianLoop (s : ℝ)) = Q.surgery (Knot.stereoInv (spacePoint Q.slots
      (drawnPoint Q.word (Q.slot a) (drawnAngle (Q.turns a) (1 / 2)) +
        ((1 / 8 : ℝ) : ℂ) * ringOffset (s : ℝ)) (drawnAngle (Q.turns a) (1 / 2)))) := by
  obtain ⟨hs₁, hs₂⟩ := abs_le.1 (Real.abs_sin_le_one (2 * Real.pi * (s : ℝ)))
  obtain ⟨hc₁, hc₂⟩ := abs_le.1 (Real.abs_cos_le_one (2 * Real.pi * (s : ℝ)))
  have hbox : meridianLoop (s : ℝ) ∈ box := by
    refine ⟨⟨?_, ?_⟩, ?_, ⟨hc₁, hc₂⟩⟩
    · simp only [meridianLoop]
      linarith
    · simp only [meridianLoop]
      linarith
    · simp only [meridianLoop]
      norm_num
  rw [((Q.arc_eq a).self_of_nhdsSet _ hbox).2, hQ.2 a _ hbox]
  simp [drawnArc, meridianLoop, ringOffset]
  ring_nf

/-- The angle of an arc at its end. -/
theorem drawnAngle_one (r : ℕ) :
    drawnAngle r 1 = -(Real.pi / 4) + (r : ℝ) * (2 * Real.pi) := by
  rw [drawnAngle, Real.smoothTransition.one_of_one_le (by norm_num)]
  ring

/-- The middle of an arc is on its clear stretch. -/
theorem middle_mem_clearStretch (a : P.graph.Arc) :
    drawnAngle (Q.turns a) (1 / 2) ∈ Q.clearStretch (Sum.inl a) := by
  have h1 : (1 : ℝ) ≤ Q.turns a := by exact_mod_cast Q.turns_pos a
  have h2 := Real.smoothTransition.nonneg (3 * (1 / 2 : ℝ) - 1)
  have h3 := Real.smoothTransition.le_one (3 * (1 / 2 : ℝ) - 1)
  have h4 := mul_le_mul_of_nonneg_left h3
    (show (0 : ℝ) ≤ 2 * Real.pi * ((Q.turns a : ℝ) - 1) from
      mul_nonneg Real.two_pi_pos.le (by linarith))
  have h5 := mul_nonneg (mul_nonneg Real.two_pi_pos.le 
    (show (0 : ℝ) ≤ (Q.turns a : ℝ) - 1 by linarith)) h2
  have := Real.pi_pos
  constructor <;> simp only [drawnAngle] <;> nlinarith

/-- The height of the parallel copy on a lane. -/
theorem eighth_mem_Icc : (1 / 8 : ℝ) ∈ Icc (1 / 20 : ℝ) (1 / 2) := by norm_num

variable (g) in
/-- The potential of the lane of an arc or component. -/
def lanePot (o : P.graph.Arc ⊕ Fin Q.components) : laneDomain → G :=
  lanePotential Q.word Q.first (Q.first + P.ports) (Q.viewDegree hQ γ g) (Q.rootSlot o)

variable (g) in
/-- The potential below the slots. -/
def lowPot : lowDomain Q.slots → G :=
  lowPotential Q.word Q.first (Q.first + P.ports) (Q.viewDegree hQ γ g)

variable (g) in
/-- The label of the lane of an arc or component on a turn, up to its base. -/
def turnJoint (o : P.graph.Arc ⊕ Fin Q.components) (j : ℕ) : G :=
  laneJoint Q.word Q.first (Q.first + P.ports) (Q.viewDegree hQ γ g) (Q.rootSlot o) j

/-- The base of the lane of an arc or component. -/
def laneBase : P.graph.Arc ⊕ Fin Q.components → G :=
  Sum.elim (fun a => Q.lanePot hQ γ g (.inl a) (lanePt (Real.pi / 4) (1 / 8) eighth_mem_Icc) *
    arcTie γ H a) fun _ => 1

/-- The element by which a coupon is moved. -/
def couponShift (c : Fin P.graph.coupons) : G :=
  Q.lowPot hQ γ g (Q.lowReal (Q.couponLeft c + 1 / 2 * couponWidth (P := P) c) 0
      (Q.couponLeft_add_le c half_mem_Icc) (by rw [abs_zero]; positivity)) * couponTie γ H c

/-- The base of a coupon is below its middle. -/
theorem couponBase_eq (c : Fin P.graph.coupons) :
    P.graph.couponBase c = Q.freePlace hQ (lowMap Q.word Q.first (Q.first + P.ports) (Q.lowReal
      (Q.couponLeft c + 1 / 2 * couponWidth (P := P) c) 0 (Q.couponLeft_add_le c half_mem_Icc)
      (by rw [abs_zero]; positivity))) := Subtype.ext (by
  show P.graph.coupon c (1 / 2, 1 / 2, 1) = _
  rw [Q.coupon_point c half_mem_Icc half_mem_Icc]
  show _ = Q.surgery (Knot.stereoInv (spacePoint Q.slots (_ + _) 0))
  norm_num)

/-- A path along low points of the parallel copy of a coupon. -/
theorem deg_low_path {u v : ↥P.graph.supportᶜ} (q : Path u v) {a b : lowDomain Q.slots}
    (p : Path a b)
    (h : ∀ t, (q t : P.bare.W) = Q.surgery (Knot.stereoInv
      (spacePoint Q.slots (p t : ℂ × ℝ).1 (p t : ℂ × ℝ).2))) :
    (mapDegree φ γ g).deg q = (Q.lowPot hQ γ g a)⁻¹ * Q.lowPot hQ γ g b :=
  (Q.deg_eq_viewDegree hQ γ q (p.map (lowMap Q.word Q.first (Q.first + P.ports)).continuous)
    fun t => Subtype.ext (h t)).trans
      (deg_comap_eq_potential (Q.viewDegree hQ γ g) (lowMap Q.word Q.first (Q.first + P.ports))
        (lowBase _) p)

/-- A path along a lane. -/
theorem deg_lane_path {u v : ↥P.graph.supportᶜ} (q : Path u v)
    (o : P.graph.Arc ⊕ Fin Q.components) {a b : laneDomain} (p : Path a b)
    (h : ∀ t, (q t : P.bare.W) = Q.surgery (Knot.stereoInv (spacePoint Q.slots
      (drawnPoint Q.word (Q.rootSlot o) (p t : ℝ × ℝ).1 + ((-(p t : ℝ × ℝ).2 : ℝ) : ℂ) * I)
      (p t : ℝ × ℝ).1))) :
    (mapDegree φ γ g).deg q = (Q.lanePot hQ γ g o a)⁻¹ * Q.lanePot hQ γ g o b :=
  (Q.deg_eq_viewDegree hQ γ q
    (p.map (laneMap Q.word Q.first (Q.first + P.ports) (Q.rootSlot o)).continuous)
    fun t => Subtype.ext (h t)).trans
      (deg_comap_eq_potential (Q.viewDegree hQ γ g)
        (laneMap Q.word Q.first (Q.first + P.ports) (Q.rootSlot o))
        ⟨(0, 1 / 4), mem_univ _, by norm_num, by norm_num⟩ p)

section Tracks

variable (hγ : γ x = Path.refl x)

/-- The straight low path on a coupon from its middle towards a port. -/
def couponLowPath (c : Fin P.graph.coupons) {pp : ℝ} (hpp : pp ∈ Icc (0 : ℝ) 1) (θ : ℝ)
    (hθ : |θ| ≤ Real.pi / 2) :
    Path (Q.lowReal (Q.couponLeft c + 1 / 2 * couponWidth (P := P) c) 0
        (Q.couponLeft_add_le c half_mem_Icc) (by rw [abs_zero]; positivity))
      (Q.lowReal (Q.couponLeft c + pp * couponWidth (P := P) c) θ
        (Q.couponLeft_add_le c hpp) hθ) where
  toFun t := Q.lowReal 
    (Q.couponLeft c + ((1 - (t : ℝ)) / 2 + (t : ℝ) * pp) * couponWidth (P := P) c)
    ((t : ℝ) * θ) (Q.couponLeft_add_le c (toPort_mem_Icc hpp t))
    (by
      rw [abs_mul, abs_of_nonneg t.2.1]
      exact le_trans (mul_le_of_le_one_left (abs_nonneg _) t.2.2) hθ)
  continuous_toFun := by unfold lowReal; fun_prop
  source' := Subtype.ext (by simp [lowReal])
  target' := Subtype.ext (by simp [lowReal])

include hγ in
/-- **A moved element of an input is the label of its lane.** -/
theorem couponShift_mul_inElem (c : Fin P.graph.coupons) (i : Fin (P.graph.size c)) :
    Q.couponShift hQ γ H c * P.colouring.inElem c i =
      Q.turnJoint hQ γ g (.inl ⟨c, i⟩) 0 * Q.laneBase hQ γ H (.inl ⟨c, i⟩) := by
  set a : P.graph.Arc := ⟨c, i⟩
  have hq : |Real.pi / 4| ≤ Real.pi / 2 := by
    rw [abs_of_pos (by positivity)]; linarith [Real.pi_pos]
  have hpp : portPlace (P.graph.size c) i (1 / 2) ∈ Icc (0 : ℝ) 1 := P.graph.portPlace_mem a
  obtain ⟨p, hp, hφ⟩ := P.colouring.inElem_eq c i
  let L := Q.couponLowPath c hpp (Real.pi / 4) hq
  have hend : Q.lowReal _ (Real.pi / 4) (Q.couponLeft_add_le c hpp) hq =
      lowPt (Q.slot a) (Real.pi / 4) (1 / 8) hq eighth_mem_Icc := by
    refine Subtype.ext (Prod.ext ?_ rfl)
    show ((_ : ℝ) : ℂ) + _ = ((Q.slot a : ℕ) : ℂ) + _
    rw [Q.couponLeft_add_portPlace c i, Q.slot_eq]
    push_cast
    rfl
  have h₀ := Q.couponBase_eq hQ c
  have h₁ : P.graph.arcBase a =
      Q.freePlace hQ (lowMap Q.word Q.first (Q.first + P.ports) (Q.lowReal
        (Q.couponLeft c + portPlace (P.graph.size c) i (1 / 2) * couponWidth (P := P) c)
        (Real.pi / 4) (Q.couponLeft_add_le c hpp) hq)) := Subtype.ext (by
    show P.graph.arc a (1 / 2, 1, 1) = _
    rw [hend, Q.arc_point hQ a ⟨zero_le_one, le_rfl⟩, sub_self, drawnAngle_zero,
      Exact.drawnPoint_of_abs_le Q.word _ hq]
    rfl)
  let u : Path (P.graph.couponBase c) (P.graph.arcBase a) :=
    ((L.map (lowMap Q.word Q.first (Q.first + P.ports)).continuous).map
      (Q.freePlace hQ).continuous).cast h₀ h₁
  have hu : ∀ t, (u t : P.bare.W) = Q.surgery (Knot.stereoInv
      (spacePoint Q.slots (L t : ℂ × ℝ).1 (L t : ℂ × ℝ).2)) := fun _ => rfl
  have hdeg : pathClass φ γ p = (mapDegree φ γ P.map).deg u :=
    pathClass_eq_deg_of_liesAlong φ γ hp u fun s => by
      rw [hu, Q.coupon_point c (toPort_mem_Icc hpp s)
        (t := (1 - (s : ℝ)) / 2) ⟨by linarith [s.2.2], by linarith [s.2.1]⟩]
      congr 3
      show (s : ℝ) * (Real.pi / 4) = _
      ring
  have hjoint := lowPotential_mul_inv_lanePotential Q.word Q.first (Q.first + P.ports)
    (Q.viewDegree hQ γ g) (Q.viewDegree_shift hQ γ) (Q.slot a) (Q.slot a) 0 (by simp) hq
    eighth_mem_Icc
  rw [← hφ, pathClass_of_loop φ γ hγ, pathClass_trans, pathClass_trans, pathClass_symm, hdeg,
    mapDegree_map_eq γ H, Q.deg_low_path hQ γ u L hu]
  show Q.lowPot hQ γ g _ * couponTie γ H c * _ = laneJoint _ _ _ _ (Q.slot a) 0 *
    (lanePotential _ _ _ _ (Q.slot a) _ * arcTie γ H a)
  rw [← hjoint, hend]
  simp only [couponTie, arcTie, Nat.cast_zero, zero_mul, add_zero, lowPot]
  group
  rfl

include hγ in
/-- **A moved element of an output is the label of the last turn of its lane.** -/
theorem couponShift_mul_outElem (c : Fin P.graph.coupons) (j : Fin (P.graph.size c)) :
    Q.couponShift hQ γ H c * P.colouring.outElem c j =
      Q.turnJoint hQ γ g (.inl (P.graph.perm.symm ⟨c, j⟩))
          (Q.turns (P.graph.perm.symm ⟨c, j⟩)) *
        Q.laneBase hQ γ H (.inl (P.graph.perm.symm ⟨c, j⟩)) := by
  set a : P.graph.Arc := P.graph.perm.symm ⟨c, j⟩
  set b : P.graph.Arc := ⟨c, j⟩ with hb
  have hab : P.graph.perm a = b := Equiv.apply_symm_apply _ _
  have hq : |-(Real.pi / 4)| ≤ Real.pi / 2 := by
    rw [abs_neg, abs_of_pos (by positivity)]; linarith [Real.pi_pos]
  have hpp : portPlace (P.graph.size c) j (1 / 2) ∈ Icc (0 : ℝ) 1 := P.graph.portPlace_mem b
  have hslot : (strandPerm Q.word ^ Q.turns a) (Q.slot a) = Q.slot b := by rw [Q.turns_end, hab]
  obtain ⟨y, p, q, hp, hq', hφ⟩ := P.colouring.outElem_eq c j
  let L := Q.couponLowPath c hpp (-(Real.pi / 4)) hq
  have hend : Q.lowReal _ (-(Real.pi / 4)) (Q.couponLeft_add_le c hpp) hq =
      lowPt (Q.slot b) (-(Real.pi / 4)) (1 / 8) hq eighth_mem_Icc := by
    refine Subtype.ext (Prod.ext ?_ rfl)
    show ((_ : ℝ) : ℂ) + _ = ((Q.slot b : ℕ) : ℂ) + _
    rw [Q.couponLeft_add_portPlace c j, Q.slot_eq]
    push_cast
    rfl
  have h₀ := Q.couponBase_eq hQ c
  let u : Path (P.graph.couponBase c) (Q.freePlace hQ (lowMap Q.word Q.first (Q.first + P.ports)
      (lowPt (Q.slot b) (-(Real.pi / 4)) (1 / 8) hq eighth_mem_Icc))) :=
    ((L.map (lowMap Q.word Q.first (Q.first + P.ports)).continuous).map
      (Q.freePlace hQ).continuous).cast h₀ (by rw [hend])
  let lane : Path (lanePt (drawnAngle (Q.turns a) 1) (1 / 8) eighth_mem_Icc)
      (lanePt (Real.pi / 4) (1 / 8) eighth_mem_Icc) :=
    ⟨⟨fun t => lanePt (drawnAngle (Q.turns a) (1 - (t : ℝ))) (1 / 8) eighth_mem_Icc, by
      unfold lanePt drawnAngle; fun_prop⟩, by simp, by simp [drawnAngle_zero]⟩
  have h₁ : Q.freePlace hQ (lowMap Q.word Q.first (Q.first + P.ports)
      (lowPt (Q.slot b) (-(Real.pi / 4)) (1 / 8) hq eighth_mem_Icc)) =
      Q.freePlace hQ (laneMap Q.word Q.first (Q.first + P.ports) (Q.slot a)
        (lanePt (drawnAngle (Q.turns a) 1) (1 / 8) eighth_mem_Icc)) := Subtype.ext (by
    show Q.surgery (Knot.stereoInv (spacePoint Q.slots
        (((Q.slot b : ℕ) : ℂ) + ((-(1 / 8) : ℝ) : ℂ) * I) (-(Real.pi / 4)))) =
      Q.surgery (Knot.stereoInv (spacePoint Q.slots
        (drawnPoint Q.word (Q.slot a) (drawnAngle (Q.turns a) 1) + ((-(1 / 8) : ℝ) : ℂ) * I)
        (drawnAngle (Q.turns a) 1)))
    have e := Exact.drawnPoint_add_int_mul Q.word (Q.slot a) (-(Real.pi / 4)) (Q.turns a : ℤ)
    rw [Int.cast_natCast, zpow_natCast, hslot, Exact.drawnPoint_of_abs_le Q.word _ hq] at e
    have e' := spacePoint_add_int_mul (n := Q.slots)
      (((Q.slot b : ℕ) : ℂ) + ((-(1 / 8) : ℝ) : ℂ) * I) (-(Real.pi / 4)) (Q.turns a : ℤ)
    rw [Int.cast_natCast] at e'
    rw [drawnAngle_one, e, e'])
  have h₂ : P.graph.arcBase a = Q.freePlace hQ (laneMap Q.word Q.first (Q.first + P.ports)
      (Q.slot a) (lanePt (Real.pi / 4) (1 / 8) eighth_mem_Icc)) := Subtype.ext (by
    show P.graph.arc a (1 / 2, 1, 1) = _
    rw [Q.arc_point hQ a ⟨zero_le_one, le_rfl⟩, sub_self, drawnAngle_zero]
    rfl)
  let v : Path (Q.freePlace hQ (lowMap Q.word Q.first (Q.first + P.ports)
      (lowPt (Q.slot b) (-(Real.pi / 4)) (1 / 8) hq eighth_mem_Icc))) (P.graph.arcBase a) :=
    ((lane.map (laneMap Q.word Q.first (Q.first + P.ports) (Q.slot a)).continuous).map
      (Q.freePlace hQ).continuous).cast h₁ h₂
  have hu : ∀ t, (u t : P.bare.W) = Q.surgery (Knot.stereoInv
      (spacePoint Q.slots (L t : ℂ × ℝ).1 (L t : ℂ × ℝ).2)) := fun _ => rfl
  have hv : ∀ t, (v t : P.bare.W) = Q.surgery (Knot.stereoInv (spacePoint Q.slots
      (drawnPoint Q.word (Q.rootSlot (.inl a)) (lane t : ℝ × ℝ).1 +
        ((-(lane t : ℝ × ℝ).2 : ℝ) : ℂ) * I) (lane t : ℝ × ℝ).1)) := fun _ => rfl
  have hdp : pathClass φ γ p = (mapDegree φ γ P.map).deg u :=
    pathClass_eq_deg_of_liesAlong φ γ hp u fun s => by
      rw [hu, Q.coupon_point c (toPort_mem_Icc hpp s)
        (t := (1 + (s : ℝ)) / 2) ⟨by linarith [s.2.1], by linarith [s.2.2]⟩]
      congr 3
      show (s : ℝ) * (-(Real.pi / 4)) = _
      ring
  have hdq : pathClass φ γ q = (mapDegree φ γ P.map).deg v :=
    pathClass_eq_deg_of_liesAlong φ γ hq' v fun s => by
      rw [hv, Q.arc_point hQ a s.2]
      rfl
  have hjoint := lowPotential_mul_inv_lanePotential Q.word Q.first (Q.first + P.ports)
    (Q.viewDegree hQ γ g) (Q.viewDegree_shift hQ γ) (Q.slot a) (Q.slot b) (Q.turns a) hslot hq
    eighth_mem_Icc
  rw [← hφ, pathClass_of_loop φ γ hγ, pathClass_trans, pathClass_trans, pathClass_trans,
    pathClass_symm, hdp, hdq, mapDegree_map_eq γ H, mapDegree_map_eq γ H,
    Q.deg_low_path hQ γ u L hu, Q.deg_lane_path hQ γ v (.inl a) lane hv]
  show Q.lowPot hQ γ g _ * couponTie γ H c * _ = laneJoint _ _ _ _ (Q.slot a) (Q.turns a) *
    (lanePotential _ _ _ _ (Q.slot a) _ * arcTie γ H a)
  rw [← hjoint, hend]
  simp only [drawnAngle_one, couponTie, arcTie, lowPot, lanePot, rootSlot, Sum.elim_inl]
  group
  rfl

include hγ in
/-- The degree of an arc is a ring of its lane. -/
theorem ringValue_middle (a : P.graph.Arc) :
    ringValue Q.word Q.first (Q.first + P.ports) (Q.viewDegree hQ γ g)
        (Q.isClearAt_of_mem (.inl a) _ (Q.middle_mem_clearStretch a)) (y := 1 / 8)
        ⟨by norm_num, by norm_num⟩ =
      Q.laneBase hQ γ H (.inl a) * P.colouring.degree a *
        (Q.laneBase hQ γ H (.inl a))⁻¹ := by
  obtain ⟨y, p, l, hp, hl, hφ⟩ := P.colouring.degree_eq a
  set θm := drawnAngle (Q.turns a) (1 / 2) with hθm
  let lane : Path (lanePt (Real.pi / 4) (1 / 8) eighth_mem_Icc)
      (lanePt θm (1 / 8) eighth_mem_Icc) :=
    ⟨⟨fun t => lanePt (drawnAngle (Q.turns a) ((t : ℝ) / 2)) (1 / 8) eighth_mem_Icc, by
      unfold lanePt drawnAngle; fun_prop⟩, by simp [drawnAngle_zero], by simp [hθm]⟩
  have h₀ : P.graph.arcBase a = Q.freePlace hQ (laneMap Q.word Q.first (Q.first + P.ports)
      (Q.slot a) (lanePt (Real.pi / 4) (1 / 8) eighth_mem_Icc)) := Subtype.ext (by
    show P.graph.arc a (1 / 2, 1, 1) = _
    rw [Q.arc_point hQ a ⟨zero_le_one, le_rfl⟩, sub_self, drawnAngle_zero]
    rfl)
  let v : Path (P.graph.arcBase a) (Q.freePlace hQ (laneMap Q.word Q.first (Q.first + P.ports)
      (Q.slot a) (lanePt θm (1 / 8) eighth_mem_Icc))) :=
    ((lane.map (laneMap Q.word Q.first (Q.first + P.ports) (Q.slot a)).continuous).map
      (Q.freePlace hQ).continuous).cast h₀ rfl
  have hv : ∀ t, (v t : P.bare.W) = Q.surgery (Knot.stereoInv (spacePoint Q.slots
      (drawnPoint Q.word (Q.rootSlot (.inl a)) (lane t : ℝ × ℝ).1 +
        ((-(lane t : ℝ × ℝ).2 : ℝ) : ℂ) * I) (lane t : ℝ × ℝ).1)) := fun _ => rfl
  let ring := ringPath Q.word Q.first (Q.first + P.ports) (θ := θm)
    (Q.isClearAt_of_mem (.inl a) _ (Q.middle_mem_clearStretch a)) (y := 1 / 8)
    ⟨by norm_num, by norm_num⟩
  let r := ring.map (Q.freePlace hQ).continuous
  have hdp : pathClass φ γ p = (mapDegree φ γ P.map).deg v :=
    pathClass_eq_deg_of_liesAlong φ γ hp v fun s => by
      rw [hv, Q.arc_point hQ a ⟨by linarith [s.2.2], by linarith [s.2.1]⟩, sub_sub_cancel]
      rfl
  have hdl : pathClass φ γ l = (mapDegree φ γ P.map).deg r :=
    pathClass_eq_deg_of_liesAlong φ γ hl r fun s => (Q.arc_meridian hQ a s).symm
  rw [← hφ, pathClass_of_loop φ γ hγ, pathClass_trans, pathClass_trans, pathClass_trans,
    pathClass_trans, pathClass_symm, pathClass_symm, hdp, hdl, mapDegree_map_eq γ H,
    mapDegree_map_eq γ H, Q.deg_lane_path hQ γ v (.inl a) lane hv,
    Q.deg_eq_viewDegree hQ γ r ring fun _ => rfl]
  simp only [laneBase, arcTie, Sum.elim_inl, ringValue, lanePot, rootSlot]
  group
  rfl

variable (g) in
/-- The degree of a component of the link. -/
def componentDegree (c : Fin Q.components) : G :=
  ringValue Q.word Q.first (Q.first + P.ports) (Q.viewDegree hQ γ g)
    (Q.isClearAt_of_mem (.inr c) (Real.pi / 2) (mem_univ _)) (y := 1 / 20) ⟨le_rfl, by norm_num⟩

include hγ in
/-- **The rings along the clear stretch of an arc or component.** -/
theorem ringValue_owner (o : P.graph.Arc ⊕ Fin Q.components) {θ : ℝ}
    (hθ : θ ∈ Q.clearStretch o) :
    ringValue Q.word Q.first (Q.first + P.ports) (Q.viewDegree hQ γ g)
        (Q.isClearAt_of_mem o θ hθ) (y := 1 / 20) ⟨le_rfl, by norm_num⟩ =
      Q.laneBase hQ γ H o * Sum.elim P.colouring.degree (Q.componentDegree hQ γ g) o *
        (Q.laneBase hQ γ H o)⁻¹ := by
  rcases o with a | c
  · rw [Sum.elim_inl, ← Q.ringValue_middle hQ γ H hγ a]
    exact ringValue_eq _ _ _ _ (Q.convex_clearStretch _)
      (fun t ht => Q.isClearAt_of_mem (.inl a) t ht) hθ (Q.middle_mem_clearStretch a) _ _
  · simp only [laneBase, Sum.elim_inr, one_mul, inv_one, mul_one, componentDegree]
    exact ringValue_eq _ _ _ _ (Q.convex_clearStretch _)
      (fun t ht => Q.isClearAt_of_mem (.inr c) t ht) hθ (mem_univ _) _ _

end Tracks

end GraphBraid

end FieldTheoryResults.SurgeryHQFT

end
