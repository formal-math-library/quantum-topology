/-
The dart map of two crossing families of closed curves on a Riemann surface.
-/
import Canon.Lemmas.FloerAnalysis.HAT.Generators
import Canon.Lemmas.FloerAnalysis.NICE.CellsChart
import Canon.Lemmas.FloerAnalysis.NICE.DartMap

/-!
# The dart map of two crossing curve families

At every crossing we choose a straight chart; its four axis directions are the four darts there
and its four quarters are the corners.  Following a curve to the next crossing exchanges the two
ends of an edge.  The corner reached by `DartMap.next` lies in the same region.

## Main definitions and results

* `FloerAnalysis.Cells.CurvePair.dartMap`: the dart map of the two families.
* `FloerAnalysis.Cells.CurvePair.cornerRegion_next`: a step of `next` stays in one region.
-/

noncomputable section

open Set Filter Metric Topology HeegaardFloer HeegaardFloer.CurveFamily
open scoped Manifold ContDiff ComplexConjugate Real

namespace FloerAnalysis.Cells

/-! ### The four ends at a crossing -/

/-- The direction of the end `j` in a crossing chart. -/
def dir (j : ZMod 4) : ℂ := Complex.I ^ j.val

/-- The family of the end `j`: the ends on the real axis belong to the first. -/
def endFamily (j : ZMod 4) : Bool := decide (j = 1 ∨ j = 3)

/-- Whether the end `j` leaves the crossing forwards along its curve, the second family running
upwards when `σ` holds. -/
def endForward (σ : Bool) (j : ZMod 4) : Bool :=
  if j = 0 then true else if j = 2 then false else if j = 1 then σ else !σ

/-- The end of the family `c` that leaves in the direction `v`. -/
def endOf (σ c v : Bool) : ZMod 4 :=
  if c then (if v = σ then 1 else 3) else if v then 0 else 2

/-- The end with given family and direction has them. -/
theorem endOf_spec (σ c v : Bool) :
    endFamily (endOf σ c v) = c ∧ endForward σ (endOf σ c v) = v := by
  cases σ <;> cases c <;> cases v <;> decide

/-- Family and direction determine an end. -/
theorem endOf_endFamily (σ : Bool) (j : ZMod 4) :
    endOf σ (endFamily j) (endForward σ j) = j := by
  cases σ <;> revert j <;> decide

/-- Neighbouring ends belong to different families. -/
theorem endFamily_add_one (j : ZMod 4) : endFamily (j + 1) = !endFamily j := by
  revert j; decide

/-- A quarter turn multiplies a direction by `i`. -/
theorem dir_add_one (j : ZMod 4) : dir (j + 1) = Complex.I * dir j := by
  rw [dir, dir, ← pow_succ', ZMod.val_add, show (1 : ZMod 4).val = 1 from rfl]
  conv_rhs => rw [← Nat.mod_add_div (j.val + 1) 4, pow_add, pow_mul, Complex.I_pow_four, one_pow,
    mul_one]

/-- Directions are units. -/
theorem conj_dir_mul_dir (j : ZMod 4) : conj (dir j) * dir j = 1 := by
  rw [← Complex.normSq_eq_conj_mul_self]
  simp [dir, map_pow]

/-- A quarter of the unit disc, by the coordinates along its first side. -/
theorem mem_sector_iff_dir {j : ZMod 4} {z : ℂ} :
    z ∈ sector j ↔
      z ∈ ball (0 : ℂ) 1 ∧ 0 < (conj (dir j) * z).re ∧ 0 < (conj (dir j) * z).im := by
  simp [sector, dir, mul_comm]

/-! ### Frames at crossings -/

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}

namespace CurvePair

variable (P : CurvePair S d)

/-- The points common to the two families. -/
def crossings : Set S := P.union false ∩ P.union true

/-- The crossings of the two families. -/
abbrev Crossing : Type _ := ↥P.crossings

/-- A dart is an end at a crossing; it also names the corner that follows it counterclockwise. -/
abbrev Dart : Type _ := P.Crossing × ZMod 4

/-- A straight positive chart at a crossing, with the curves and the angles that meet there. -/
structure Frame (p : S) where
  /-- The curves through the crossing. -/
  index : Bool → Fin d
  /-- The angles of the crossing on them. -/
  angle : Bool → ℝ
  /-- The chart. -/
  chart : OpenPartialHomeomorph S ℂ
  /-- The speed of the parametrisation of the axes. -/
  radius : ℝ
  /-- Whether the second family runs upwards. -/
  sign : Bool
  radius_pos : 0 < radius
  radius_lt_one : radius < 1
  isPositive : IsPositive chart
  target_eq : chart.target = ball 0 1
  symm_zero : chart.symm 0 = p
  path_angle : ∀ c, P.path c (index c) (angle c) = p
  symm_dir : ∀ (j : ZMod 4) (s : ℝ), |s| < 1 → chart.symm ((s : ℂ) * dir j) =
    P.path (endFamily j) (index (endFamily j))
      (angle (endFamily j) + radius * (sgn (endForward sign j) * s))
  mem_union_iff : ∀ z ∈ ball (0 : ℂ) 1,
    (chart.symm z ∈ P.union false ↔ z.im = 0) ∧ (chart.symm z ∈ P.union true ↔ z.re = 0)

variable [RiemannSurface S]

/-- Every crossing has a frame. -/
theorem nonempty_frame (p : P.Crossing) : Nonempty (P.Frame p) := by
  obtain ⟨i, θ, hθ⟩ := P.exists_path_eq p.2.1
  obtain ⟨j, φ, hφ⟩ := P.exists_path_eq p.2.2
  obtain ⟨χ, ρ, σ, hρ, hρ1, hχ, htgt, h0, hre, him, hmem⟩ :=
    P.exists_crossing_chart (hθ.trans hφ.symm)
  refine ⟨⟨fun c => if c then j else i, fun c => if c then φ else θ, χ, ρ, σ, hρ, hρ1, hχ, htgt,
    h0.trans hθ, fun c => by cases c <;> simpa, fun k s hs => ?_, hmem⟩⟩
  have hs' : |-s| < 1 := by rwa [abs_neg]
  rcases Manifold3.quarter_cases k with rfl | rfl | rfl | rfl
  · rw [show endFamily (0 : ZMod 4) = false from rfl, show endForward σ 0 = true from rfl]
    simpa [dir] using hre s hs
  · rw [show endFamily (1 : ZMod 4) = true from rfl, show endForward σ 1 = σ from rfl]
    simpa [dir, show (1 : ZMod 4).val = 1 from rfl] using him s hs
  · rw [show endFamily (2 : ZMod 4) = false from rfl, show endForward σ 2 = false from rfl]
    simpa [dir, show (2 : ZMod 4).val = 2 from rfl] using hre (-s) hs'
  · rw [show endFamily (3 : ZMod 4) = true from rfl, show endForward σ 3 = (!σ) from rfl, sgn_not]
    simpa [dir, show (3 : ZMod 4).val = 3 from rfl, pow_succ] using him (-s) hs'

/-- The chosen frame at a crossing. -/
def frame (p : P.Crossing) : P.Frame p := (P.nonempty_frame p).some

/-- The family of a dart. -/
def family (e : P.Dart) : Bool := endFamily e.2

/-- Whether a dart leaves its crossing forwards along its curve. -/
def forward (e : P.Dart) : Bool := endForward (P.frame e.1).sign e.2

/-- The curve of a dart. -/
def curveIndex (e : P.Dart) : Fin d := (P.frame e.1).index (P.family e)

/-- The angle of a dart on its curve. -/
def angleOf (e : P.Dart) : ℝ := (P.frame e.1).angle (P.family e)

/-- A dart starts at its crossing. -/
theorem path_angleOf (e : P.Dart) :
    P.path (P.family e) (P.curveIndex e) (P.angleOf e) = (e.1 : S) :=
  (P.frame e.1).path_angle _

omit [RiemannSurface S] in
/-- A point of two paths, one of each family, is a crossing. -/
theorem path_mem_crossings_iff {c : Bool} {i : Fin d} {θ : ℝ} :
    P.path c i θ ∈ P.crossings ↔ P.path c i θ ∈ P.union (!c) := by
  cases c <;> simp [crossings, P.path_mem_union]

/-- The crossings are finite in number. -/
theorem finite_crossings_set : P.crossings.Finite :=
  finite_curves_inter (P.isCurveFamily false) (P.isCurveFamily true) P.crosses

instance : Finite P.Crossing := P.finite_crossings_set.to_subtype

/-- The crossings are a closed set. -/
theorem isClosed_crossings : IsClosed P.crossings :=
  (P.isClosed_union false).inter (P.isClosed_union true)

/-! ### The next crossing along a curve -/

/-- The curve length from the angle `θ` of the curve `i` of the family `c` to the next crossing
in the direction `v`. -/
def gap (c : Bool) (i : Fin d) (θ : ℝ) (v : Bool) : ℝ :=
  sInf {u : ℝ | 0 < u ∧ P.path c i (θ + sgn v * u) ∈ P.crossings}

omit [RiemannSurface S] in
/-- Paths have period `2π`. -/
theorem path_congr {c : Bool} {i : Fin d} {θ φ : ℝ} (h : Circle.exp θ = Circle.exp φ) :
    P.path c i θ = P.path c i φ := by
  simp [path, h]

omit [RiemannSurface S] in
/-- The first crossing is found by its two properties. -/
theorem gap_eq_of {c : Bool} {i : Fin d} {θ : ℝ} {v : Bool} {u : ℝ} (hu : 0 < u)
    (hmem : P.path c i (θ + sgn v * u) ∈ P.crossings)
    (hno : ∀ w ∈ Ioo 0 u, P.path c i (θ + sgn v * w) ∉ P.crossings) :
    P.gap c i θ v = u := by
  refine le_antisymm (csInf_le ⟨0, fun w hw => hw.1.le⟩ ⟨hu, hmem⟩)
    (le_csInf ⟨u, hu, hmem⟩ fun w hw => ?_)
  by_contra hlt
  exact hno w ⟨hw.1, not_le.1 hlt⟩ hw.2

/-- Near an angle its point is the only possible crossing of the curve. -/
theorem eventually_not_mem_crossings (c : Bool) (i : Fin d) (θ : ℝ) :
    ∀ᶠ u in 𝓝[≠] θ, P.path c i u ∉ P.crossings := by
  have hopen : ∀ᶠ u in 𝓝 θ, P.path c i u ∉ P.crossings \ {P.path c i θ} :=
    ((P.finite_crossings_set.subset sdiff_subset).isClosed.preimage
      (P.continuous_path c i)).isOpen_compl.mem_nhds (by simp)
  filter_upwards [nhdsWithin_le_nhds hopen, nhdsWithin_le_nhds (Metric.ball_mem_nhds θ Real.pi_pos),
    self_mem_nhdsWithin] with u hu hball hne hmem
  refine hu ⟨hmem, fun heq => hne ?_⟩
  obtain ⟨-, he⟩ := P.eq_of_path_eq (mem_singleton_iff.1 heq)
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 he
  rw [Metric.mem_ball, Real.dist_eq, hn] at hball
  have h1 : |(n : ℝ)| * (2 * π) < π := by
    rw [← abs_of_pos Real.two_pi_pos, ← abs_mul]; simpa using hball
  obtain rfl : n = 0 := by
    by_contra hn0
    have : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
    nlinarith [Real.pi_pos]
  simpa using hn

/-- The first crossing exists as soon as there is one. -/
theorem gap_spec {c : Bool} {i : Fin d} {θ : ℝ} (v : Bool) {φ : ℝ}
    (hφ : P.path c i φ ∈ P.crossings) :
    0 < P.gap c i θ v ∧ P.path c i (θ + sgn v * P.gap c i θ v) ∈ P.crossings ∧
      ∀ w ∈ Ioo 0 (P.gap c i θ v), P.path c i (θ + sgn v * w) ∉ P.crossings := by
  set T := {u : ℝ | 0 < u ∧ P.path c i (θ + sgn v * u) ∈ P.crossings} with hT
  have hne : T.Nonempty := by
    obtain ⟨n, hn⟩ := exists_int_gt (-(sgn v * (φ - θ)) / (2 * π))
    rw [div_lt_iff₀ Real.two_pi_pos] at hn
    refine ⟨sgn v * (φ - θ) + n * (2 * π), by linarith, ?_⟩
    rw [P.path_congr (φ := φ)]
    · exact hφ
    rw [mul_add, ← mul_assoc, sgn_mul_self, one_mul, Circle.exp_eq_exp]
    cases v
    · exact ⟨-n, by simp; ring⟩
    · exact ⟨n, by simp; ring⟩
  have hlim : Tendsto (fun w => θ + sgn v * w) (𝓝[>] (0 : ℝ)) (𝓝[≠] θ) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_nhdsWithin_of_tendsto_nhds
      (((continuous_const.mul continuous_id).const_add θ).tendsto' 0 θ (by simp)), ?_⟩
    exact eventually_nhdsWithin_of_forall fun w hw => by simp [sgn_ne_zero, ne_of_gt (mem_Ioi.1 hw)]
  obtain ⟨ε, hε, hεno⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    (hlim.eventually (P.eventually_not_mem_crossings c i θ))
  have hTε : T = Ici ε ∩ (fun w => θ + sgn v * w) ⁻¹' (P.path c i ⁻¹' P.crossings) := by
    ext w
    refine ⟨fun hw => ⟨not_lt.1 fun h => hεno ⟨hw.1, h⟩ hw.2, hw.2⟩,
      fun hw => ⟨hε.trans_le hw.1, hw.2⟩⟩
  have hcl : IsClosed T := hTε ▸ isClosed_Ici.inter
    ((P.isClosed_crossings.preimage (P.continuous_path c i)).preimage (by fun_prop))
  have hmem : P.gap c i θ v ∈ T := hcl.csInf_mem hne ⟨0, fun w hw => hw.1.le⟩
  exact ⟨hmem.1, hmem.2, fun w hw hmw =>
    (notMem_of_lt_csInf hw.2 ⟨0, fun w hw => hw.1.le⟩) ⟨hw.1, hmw⟩⟩

/-- The dart at the crossing at the angle `θ` of the curve `i` of the family `c` that leaves in
the direction `v`. -/
def endAt (c : Bool) (i : Fin d) (θ : ℝ) (v : Bool) (h : P.path c i θ ∈ P.crossings) : P.Dart :=
  (⟨P.path c i θ, h⟩, endOf (P.frame ⟨P.path c i θ, h⟩).sign c v)

/-- A dart leaves as prescribed. -/
theorem endAt_spec (c : Bool) (i : Fin d) (θ : ℝ) (v : Bool) (h : P.path c i θ ∈ P.crossings) :
    P.family (P.endAt c i θ v h) = c ∧ P.forward (P.endAt c i θ v h) = v ∧
      P.curveIndex (P.endAt c i θ v h) = i ∧
      Circle.exp (P.angleOf (P.endAt c i θ v h)) = Circle.exp θ := by
  have hf : P.family (P.endAt c i θ v h) = c := (endOf_spec _ c v).1
  have h2 := P.path_angleOf (P.endAt c i θ v h)
  rw [hf] at h2
  obtain ⟨hi, he⟩ := P.eq_of_path_eq h2
  exact ⟨hf, (endOf_spec _ c v).2, hi, he⟩

/-- Crossing, family and direction determine a dart. -/
theorem dart_ext {e e' : P.Dart} (h : (e.1 : S) = e'.1) (hc : P.family e = P.family e')
    (hv : P.forward e = P.forward e') : e = e' := by
  obtain ⟨p, j⟩ := e
  obtain ⟨q, k⟩ := e'
  obtain rfl : p = q := Subtype.ext h
  have hj := endOf_endFamily (P.frame p).sign j
  simp only [family] at hc
  simp only [forward] at hv
  rw [hc, hv, endOf_endFamily] at hj
  rw [hj]

/-- The length of the edge of a dart. -/
def len (e : P.Dart) : ℝ := P.gap (P.family e) (P.curveIndex e) (P.angleOf e) (P.forward e)

/-- The angle of the far end of the edge of a dart. -/
def farAngle (e : P.Dart) : ℝ := P.angleOf e + sgn (P.forward e) * P.len e

/-- An edge has positive length, ends at a crossing and has none inside. -/
theorem len_spec (e : P.Dart) :
    0 < P.len e ∧ P.path (P.family e) (P.curveIndex e) (P.farAngle e) ∈ P.crossings ∧
      ∀ w ∈ Ioo 0 (P.len e), P.path (P.family e) (P.curveIndex e)
        (P.angleOf e + sgn (P.forward e) * w) ∉ P.crossings :=
  P.gap_spec _ ((P.path_angleOf e).symm ▸ e.1.2)

/-- The other end of the edge of a dart. -/
def flipDart (e : P.Dart) : P.Dart :=
  P.endAt (P.family e) (P.curveIndex e) (P.farAngle e) (!P.forward e) (P.len_spec e).2.1

/-- The other end of an edge runs back along it. -/
theorem flipDart_spec (e : P.Dart) :
    P.family (P.flipDart e) = P.family e ∧ P.forward (P.flipDart e) = (!P.forward e) ∧
      P.curveIndex (P.flipDart e) = P.curveIndex e ∧
      Circle.exp (P.angleOf (P.flipDart e)) = Circle.exp (P.farAngle e) :=
  P.endAt_spec _ _ _ _ _

/-- An edge measured from its other end. -/
theorem len_flipDart (e : P.Dart) : P.len (P.flipDart e) = P.len e := by
  obtain ⟨hc, hv, hi, he⟩ := P.flipDart_spec e
  obtain ⟨hl, -, hno⟩ := P.len_spec e
  rw [len, hc, hi, hv]
  have key : ∀ w, P.path (P.family e) (P.curveIndex e)
      (P.angleOf (P.flipDart e) + sgn (!P.forward e) * w) =
      P.path (P.family e) (P.curveIndex e)
        (P.angleOf e + sgn (P.forward e) * (P.len e - w)) := fun w => by
    refine P.path_congr ?_
    rw [Circle.exp_add, he, ← Circle.exp_add, farAngle, sgn_not]
    congr 1
    ring
  refine P.gap_eq_of hl ?_ fun w hw => ?_
  · rw [key]; simp [P.path_angleOf]
  · rw [key]
    exact hno _ ⟨by linarith [hw.2], by linarith [hw.1]⟩

/-- Going to the other end of an edge twice returns. -/
theorem flipDart_flipDart (e : P.Dart) : P.flipDart (P.flipDart e) = e := by
  obtain ⟨hc, hv, hi, he⟩ := P.flipDart_spec e
  obtain ⟨hc', hv', hi', he'⟩ := P.flipDart_spec (P.flipDart e)
  refine P.dart_ext ?_ (hc'.trans hc) (by rw [hv', hv, Bool.not_not])
  rw [← P.path_angleOf e, ← P.path_angleOf (P.flipDart (P.flipDart e)), hc', hc, hi', hi]
  refine P.path_congr ?_
  rw [he', farAngle, hv, P.len_flipDart, Circle.exp_add, he, farAngle, ← Circle.exp_add, sgn_not]
  congr 1
  ring

/-- The dart map of the two families: `rot` is the quarter turn counterclockwise in the frames
and `flip` follows the curve to the next crossing. -/
def dartMap : DartMap P.Dart where
  rot := Equiv.prodCongr (Equiv.refl _) (Equiv.addRight 1)
  flip := Function.Involutive.toPerm P.flipDart P.flipDart_flipDart
  colour := P.family
  rot_four e := by
    obtain ⟨p, j⟩ := e
    simp only [Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply, id, Equiv.coe_addRight]
    congr 1
    revert j; decide
  rot_rot_ne e he := by
    obtain ⟨p, j⟩ := e
    simp only [Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply, id, Equiv.coe_addRight,
      Prod.mk.injEq, true_and] at he
    revert j; decide
  flip_flip := P.flipDart_flipDart
  flip_ne e he := by
    have h := (P.flipDart_spec e).2.1
    rw [show P.flipDart e = e from he] at h
    simp at h
  colour_rot e := endFamily_add_one e.2
  colour_flip e := (P.flipDart_spec e).1

@[simp] theorem dartMap_rot (e : P.Dart) : P.dartMap.rot e = (e.1, e.2 + 1) := rfl

@[simp] theorem dartMap_flip (e : P.Dart) : P.dartMap.flip e = P.flipDart e := rfl

@[simp] theorem dartMap_colour (e : P.Dart) : P.dartMap.colour e = P.family e := rfl

/-- The next corner of a region follows the other end of the edge clockwise. -/
theorem dartMap_next (e : P.Dart) :
    P.dartMap.next e = ((P.flipDart e).1, (P.flipDart e).2 - 1) := by
  rw [DartMap.next_apply]
  simp only [dartMap_rot, dartMap_flip, add_assoc]
  rw [show (1 : ZMod 4) + (1 + 1) = -1 from rfl, ← sub_eq_add_neg]

/-! ### Sides and corners -/

/-- The region of a point. -/
def regionOf (q : S) : Set S := connectedComponentIn P.off q

/-- The points off the curves of the regions on the side `v` of a curve at the angle `θ`. -/
def side (c : Bool) (i : Fin d) (θ : ℝ) (v : Bool) : Set S :=
  {q ∈ P.off | ∀ᶠ ε in 𝓝[>] 0, sidePoint (P.curve c i) θ (sgn v * ε) ∈ P.regionOf q}

omit [RiemannSurface S] in
/-- A connected set off the curves that the side points enter fixes the region on that side. -/
theorem side_eq {c : Bool} {i : Fin d} {θ : ℝ} {v : Bool} {H : Set S} (hH : IsPreconnected H)
    (hoff : H ⊆ P.off) {q : S} (hq : q ∈ H)
    (hev : ∀ᶠ ε in 𝓝[>] 0, sidePoint (P.curve c i) θ (sgn v * ε) ∈ H) :
    P.side c i θ v = P.regionOf q := by
  have hsub : H ⊆ P.regionOf q := hH.subset_connectedComponentIn hq hoff
  ext r
  constructor
  · rintro ⟨hr, hrev⟩
    obtain ⟨ε, h1, h2⟩ := (hrev.and hev).exists
    have heq : P.regionOf r = P.regionOf q :=
      (connectedComponentIn_eq h1).trans (connectedComponentIn_eq (hsub h2)).symm
    exact heq ▸ mem_connectedComponentIn hr
  · intro hr
    refine ⟨connectedComponentIn_subset _ _ hr, hev.mono fun ε hε => ?_⟩
    rw [regionOf, ← connectedComponentIn_eq hr]
    exact hsub hε

omit [RiemannSurface S] in
/-- Side points tend to the point of the curve. -/
theorem tendsto_sidePoint (c : Bool) (i : Fin d) (θ : ℝ) (v : Bool) :
    Tendsto (fun ε => sidePoint (P.curve c i) θ (sgn v * ε)) (𝓝[>] 0) (𝓝 (P.path c i θ)) := by
  set e := chartAt ℂ (P.path c i θ)
  have h0 : Tendsto (fun ε : ℝ => e (P.path c i θ) +
      ((sgn v * ε : ℝ) : ℂ) * (Complex.I * velocity (P.curve c i) (Circle.exp θ))) (𝓝[>] 0)
      (𝓝 (e (P.path c i θ))) :=
    tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))
  have h1 := (e.continuousAt_symm (e.map_source (mem_chart_source ℂ _))).tendsto.comp h0
  rw [e.left_inv (mem_chart_source ℂ _)] at h1
  exact h1

/-- The sides of a point on the real axis of a positive chart in which the curve is that axis. -/
theorem eventually_side_of_axis {χ : OpenPartialHomeomorph S ℂ} (hχ : IsPositive χ)
    (htgt : χ.target = ball 0 1) {c : Bool} {i : Fin d} {θ r : ℝ} {u : ℂ} (hu : ‖u‖ = 1)
    (hr : r ≠ 0) (hax : ∀ s : ℝ, |s| < 1 → χ.symm ((s : ℂ) * u) = P.path c i (θ + r * s))
    {s : ℝ} (hs : |s| < 1) (v : Bool) :
    ∀ᶠ ε in 𝓝[>] 0, ∃ z ∈ ball (0 : ℂ) 1,
      χ.symm z = sidePoint (P.curve c i) (θ + r * s) (sgn v * ε) ∧
        0 < sgn v * r⁻¹ * (conj u * z).im := by
  have hmem : ∀ t : ℝ, |t| < 1 → (t : ℂ) * u ∈ χ.target := fun t ht => by
    rw [htgt, mem_ball_zero_iff, norm_mul, hu, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact ht
  have hq : P.curve c i (Circle.exp (θ + r * s)) ∈ χ.source := by
    show P.path c i (θ + r * s) ∈ χ.source
    rw [← hax s hs]
    exact χ.map_target (hmem s hs)
  have hval : χ (P.curve c i (Circle.exp (θ + r * s))) = (s : ℂ) * u := by
    show χ (P.path c i (θ + r * s)) = _
    rw [← hax s hs, χ.right_inv (hmem s hs)]
  have hτ : HasDerivAt (fun φ => χ (P.curve c i (Circle.exp φ))) ((r⁻¹ : ℝ) * u) (θ + r * s) := by
    have h1 : HasDerivAt (fun φ : ℝ => (((φ - θ) * r⁻¹ : ℝ) : ℂ) * u) ((r⁻¹ : ℝ) * u)
        (θ + r * s) := by
      simpa using ((((hasDerivAt_id (θ + r * s)).sub_const θ).mul_const r⁻¹).ofReal_comp).mul_const u
    refine h1.congr_of_eventuallyEq ?_
    have hc : ∀ᶠ φ in 𝓝 (θ + r * s), |(φ - θ) * r⁻¹| < 1 :=
      ContinuousAt.eventually_lt (by fun_prop) continuousAt_const
        (by rwa [add_sub_cancel_left, mul_right_comm, mul_inv_cancel₀ hr, one_mul])
    filter_upwards [hc] with φ hφ
    show χ (P.path c i φ) = _
    have : φ = θ + r * ((φ - θ) * r⁻¹) := by field_simp; ring
    conv_lhs => rw [this, ← hax _ hφ, χ.right_inv (hmem _ hφ)]
  filter_upwards [hχ.eventually_side ((P.isCurveFamily c).contMDiff i)
    ((P.isCurveFamily c).velocity_ne_zero i _) hq hτ v] with ε ⟨hεs, hεpos⟩
  refine ⟨_, htgt ▸ χ.map_source hεs, χ.left_inv hεs, ?_⟩
  have h1 : conj u * u = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hu]
    simp
  rw [hval, map_mul, Complex.conj_ofReal, mul_assoc, mul_sub, mul_left_comm (conj u) (s : ℂ), h1,
    mul_one, Complex.im_ofReal_mul, Complex.sub_im, Complex.ofReal_im, sub_zero,
    ← mul_assoc] at hεpos
  exact hεpos

/-- The middle of the corner of a dart. -/
def cornerPoint (e : P.Dart) : S := (P.frame e.1).chart.symm ((1 + Complex.I) / 2 * dir e.2)

/-- The corner of a dart: the quarter of its frame. -/
def quarter (e : P.Dart) : Set S := (P.frame e.1).chart.symm '' sector e.2

/-- The region of a corner. -/
def cornerRegion (e : P.Dart) : Set S := P.regionOf (P.cornerPoint e)

/-- The middle of a corner lies in the corner. -/
theorem cornerPoint_mem_quarter (e : P.Dart) : P.cornerPoint e ∈ P.quarter e := by
  refine ⟨_, mem_sector_iff_dir.2 ⟨?_, ?_, ?_⟩, rfl⟩
  · rw [mem_ball_zero_iff, norm_mul]
    have h1 : ‖dir e.2‖ = 1 := by simp [dir]
    have h2 : ‖(1 + Complex.I) / 2‖ < 1 := by
      rw [Complex.norm_def, Real.sqrt_lt' one_pos, Complex.normSq_apply]
      norm_num
    rw [h1, mul_one]
    exact h2
  all_goals
    rw [mul_left_comm, conj_dir_mul_dir, mul_one]
    simp

/-- A corner is connected. -/
theorem isPreconnected_quarter (e : P.Dart) : IsPreconnected (P.quarter e) := by
  refine (Manifold3.convex_sector _).isPreconnected.image _ ((P.frame e.1).chart.continuousOn_symm.mono ?_)
  rw [(P.frame e.1).target_eq]
  exact fun z hz => mem_ball_zero_iff.2 hz.1

/-- A corner is off the curves. -/
theorem quarter_subset_off (e : P.Dart) : P.quarter e ⊆ P.off := by
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨h1, h2⟩ := (P.frame e.1).mem_union_iff z (mem_ball_zero_iff.2 hz.1)
  rw [P.mem_off_iff, Bool.forall_bool, h1, h2]
  exact ⟨Manifold3.im_ne_zero_of_mem_sector hz, Manifold3.re_ne_zero_of_mem_sector hz⟩

/-- A corner lies in its region. -/
theorem quarter_subset_cornerRegion (e : P.Dart) : P.quarter e ⊆ P.cornerRegion e :=
  (P.isPreconnected_quarter e).subset_connectedComponentIn (P.cornerPoint_mem_quarter e)
    (P.quarter_subset_off e)

/-- A crossing is in the closure of the region of each of its corners. -/
theorem mem_closure_cornerRegion (e : P.Dart) : (e.1 : S) ∈ closure (P.cornerRegion e) := by
  set F := P.frame e.1
  have h0 : (0 : ℂ) ∈ F.chart.target := by rw [F.target_eq]; exact mem_ball_self one_pos
  have hz : (0 : ℂ) ∈ closure (HeegaardFloer.sector e.2) := by
    refine mem_closure_of_tendsto (b := 𝓝[>] (0 : ℝ))
      (f := fun t : ℝ => (t : ℂ) * ((1 + Complex.I) / 2 * dir e.2))
      (((Complex.continuous_ofReal.mul continuous_const).tendsto' 0 0 (by simp)).mono_left
        nhdsWithin_le_nhds) ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    refine mem_sector_iff_dir.2 ⟨?_, ?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le,
        show ‖dir e.2‖ = 1 by simp [dir], mul_one]
      calc t * ‖(1 + Complex.I) / 2‖ ≤ t * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ ht.1.le
            rw [Complex.norm_def, Real.sqrt_le_one, Complex.normSq_apply]
            norm_num
        _ < 1 := by rw [mul_one]; exact ht.2
    all_goals
      rw [mul_left_comm, mul_left_comm (conj (dir e.2)), conj_dir_mul_dir, mul_one]
      simp [ht.1]
  have h := (F.chart.continuousAt_symm h0).continuousWithinAt.mem_closure_image hz
  rw [F.symm_zero] at h
  exact closure_mono (P.quarter_subset_cornerRegion e) h

variable {P} in
/-- Just off an axis of a frame one is in one of the two quarters beside it. -/
theorem Frame.eventually_mem_sector {p : S} (F : P.Frame p) (j : ZMod 4) {u : ℝ}
    (hu : u ∈ Ioo 0 F.radius) (v : Bool) :
    ∀ᶠ ε in 𝓝[>] 0, sidePoint (P.curve (endFamily j) (F.index (endFamily j)))
        (F.angle (endFamily j) + sgn (endForward F.sign j) * u) (sgn v * ε) ∈
      F.chart.symm '' sector (if v = endForward F.sign j then j else j - 1) := by
  set s := u / F.radius with hsdef
  have hs0 : 0 < s := div_pos hu.1 F.radius_pos
  have hs : |s| < 1 := by rw [abs_of_pos hs0, hsdef, div_lt_one F.radius_pos]; exact hu.2
  have hθ : F.angle (endFamily j) + sgn (endForward F.sign j) * u =
      F.angle (endFamily j) + F.radius * sgn (endForward F.sign j) * s := by
    rw [hsdef]; field_simp [F.radius_pos.ne']
  have hr : F.radius * sgn (endForward F.sign j) ≠ 0 :=
    mul_ne_zero F.radius_pos.ne' (sgn_ne_zero _)
  have hax : ∀ t : ℝ, |t| < 1 → F.chart.symm ((t : ℂ) * dir j) =
      P.path (endFamily j) (F.index (endFamily j))
        (F.angle (endFamily j) + F.radius * sgn (endForward F.sign j) * t) :=
    fun t ht => (F.symm_dir j t ht).trans (by rw [mul_assoc])
  have hdir : ‖dir j‖ = 1 := by simp [dir]
  have hmem : (s : ℂ) * dir j ∈ ball (0 : ℂ) 1 := by
    simpa [hdir, abs_of_pos hs0] using (show s < 1 by rwa [abs_of_pos hs0] at hs)
  have hlim := P.tendsto_sidePoint (endFamily j) (F.index (endFamily j))
    (F.angle (endFamily j) + sgn (endForward F.sign j) * u) v
  rw [hθ] at hlim ⊢
  have hre : ∀ᶠ ε in 𝓝[>] 0, 0 < (conj (dir j) * F.chart (sidePoint
      (P.curve (endFamily j) (F.index (endFamily j)))
      (F.angle (endFamily j) + F.radius * sgn (endForward F.sign j) * s) (sgn v * ε))).re := by
    rw [← hax s hs] at hlim
    have hsrc := F.chart.map_target (F.target_eq.symm ▸ hmem)
    have h1 : ContinuousAt (fun q => (conj (dir j) * F.chart q).re)
        (F.chart.symm ((s : ℂ) * dir j)) :=
      Complex.continuous_re.continuousAt.comp
        ((continuous_const_mul _).continuousAt.comp (F.chart.continuousAt hsrc))
    refine (h1.tendsto.comp hlim).eventually (eventually_gt_nhds ?_)
    rw [F.chart.right_inv (F.target_eq.symm ▸ hmem), mul_left_comm, conj_dir_mul_dir, mul_one]
    simpa using hs0
  filter_upwards [P.eventually_side_of_axis F.isPositive F.target_eq hdir hr hax hs v, hre]
    with ε ⟨z, hz, hzq, hzpos⟩ hzre
  rw [← hzq, F.chart.right_inv (F.target_eq.symm ▸ hz)] at hzre
  rw [← hzq]
  have hz' : 0 < sgn v * sgn (endForward F.sign j) * (conj (dir j) * z).im := by
    have h2 := mul_pos hzpos (mul_pos F.radius_pos F.radius_pos)
    have h3 : sgn v * (F.radius * sgn (endForward F.sign j))⁻¹ * (conj (dir j) * z).im *
        (F.radius * F.radius) =
          sgn v * sgn (endForward F.sign j) * (conj (dir j) * z).im * F.radius := by
      generalize endForward F.sign j = w
      cases w <;> simp <;> field_simp
    rw [h3] at h2
    exact pos_of_mul_pos_left h2 F.radius_pos.le
  split_ifs with hv
  · rw [hv, sgn_mul_self, one_mul] at hz'
    exact ⟨z, mem_sector_iff_dir.2 ⟨hz, hzre, hz'⟩, rfl⟩
  · obtain rfl : v = !(endForward F.sign j) := Bool.eq_not.2 hv
    rw [sgn_not, neg_mul, sgn_mul_self, neg_one_mul] at hz'
    refine ⟨z, mem_sector_iff_dir.2 ⟨hz, ?_⟩, rfl⟩
    have hd : dir j = Complex.I * dir (j - 1) := by
      rw [← dir_add_one, sub_add_cancel]
    have hw : conj (dir j) * z = -(Complex.I * (conj (dir (j - 1)) * z)) := by
      rw [hd, map_mul, Complex.conj_I]; ring
    rw [hw] at hzre hz'
    simp only [Complex.neg_re, Complex.neg_im, Complex.I_mul_re, Complex.I_mul_im, neg_neg]
      at hzre hz'
    exact ⟨by linarith, hzre⟩

/-- Just off an edge near its start one is in one of the two corners beside it. -/
theorem eventually_mem_quarter (e : P.Dart) {u : ℝ} (hu : u ∈ Ioo 0 (P.frame e.1).radius)
    (v : Bool) :
    ∀ᶠ ε in 𝓝[>] 0, sidePoint (P.curve (P.family e) (P.curveIndex e))
        (P.angleOf e + sgn (P.forward e) * u) (sgn v * ε) ∈
      P.quarter (if v = P.forward e then e else (e.1, e.2 - 1)) := by
  filter_upwards [(P.frame e.1).eventually_mem_sector e.2 hu v] with ε hε
  split_ifs with hv
  · rwa [if_pos (show v = endForward (P.frame e.1).sign e.2 from hv)] at hε
  · rwa [if_neg (show ¬ v = endForward (P.frame e.1).sign e.2 from hv)] at hε

/-- Sides are locally constant away from the crossings. -/
theorem eventually_side_eq {c : Bool} {i : Fin d} {θ : ℝ} (h : P.path c i θ ∉ P.crossings)
    (v : Bool) : ∀ᶠ φ in 𝓝 θ, P.side c i φ v = P.side c i θ v := by
  obtain ⟨χ, ρ, hρ, hχ, htgt, -, hax, hmem⟩ :=
    P.exists_edge_chart (mt P.path_mem_crossings_iff.2 h)
  set H := χ.symm '' {z ∈ ball (0 : ℂ) 1 | 0 < sgn v * z.im}
  have hconv : Convex ℝ {z ∈ ball (0 : ℂ) 1 | 0 < sgn v * z.im} :=
    (convex_ball 0 1).inter
      ((convex_halfSpace_gt (IsLinearMap.mk (fun x y => by simp [mul_add])
        (fun a x => by simp; ring)) (0 : ℝ)))
  have hH : IsPreconnected H :=
    hconv.isPreconnected.image _ (χ.continuousOn_symm.mono (htgt ▸ sep_subset _ _))
  have hoff : H ⊆ P.off := by
    rintro _ ⟨z, ⟨hz, hzv⟩, rfl⟩
    obtain ⟨h1, h2⟩ := hmem z hz
    have : χ.symm z ∉ P.union c := fun h => by simp [h1.1 h] at hzv
    rw [P.mem_off_iff]
    intro c'
    cases c <;> cases c' <;> simp_all
  have hq : χ.symm ((sgn v / 2 : ℝ) * Complex.I) ∈ H := by
    refine ⟨_, ⟨?_, ?_⟩, rfl⟩
    · cases v <;> simp <;> norm_num
    · cases v <;> norm_num
  have key : ∀ s : ℝ, |s| < 1 →
      P.side c i (θ + ρ * s) v = P.regionOf (χ.symm ((sgn v / 2 : ℝ) * Complex.I)) := fun s hs => by
    refine P.side_eq hH hoff hq ?_
    filter_upwards [P.eventually_side_of_axis hχ htgt (u := 1) norm_one hρ.ne'
      (fun t ht => by rw [mul_one]; exact hax t ht) hs v] with ε ⟨z, hz, hzq, hzpos⟩
    refine ⟨z, ⟨hz, ?_⟩, hzq⟩
    rw [map_one, one_mul] at hzpos
    have := mul_pos hzpos hρ
    rwa [mul_comm (sgn v * ρ⁻¹) z.im, mul_assoc, mul_assoc (sgn v), inv_mul_cancel₀ hρ.ne',
      mul_one, mul_comm] at this
  filter_upwards [Metric.ball_mem_nhds θ hρ] with φ hφ
  have h1 : φ = θ + ρ * ((φ - θ) / ρ) := by field_simp; ring
  rw [h1, key _ (by rw [abs_div, abs_of_pos hρ, div_lt_one hρ]; simpa [Real.dist_eq] using hφ)]
  have := key 0 (by simp)
  rw [mul_zero, add_zero] at this
  rw [this]

/-- Sides are constant on an interval without crossings. -/
theorem side_eq_of_forall {c : Bool} {i : Fin d} {θ φ : ℝ}
    (h : ∀ u ∈ uIcc θ φ, P.path c i u ∉ P.crossings) (v : Bool) :
    P.side c i θ v = P.side c i φ v := by
  have : PreconnectedSpace (uIcc θ φ) := Subtype.preconnectedSpace isPreconnected_uIcc
  have hlc : IsLocallyConstant fun u : uIcc θ φ => P.side c i u v :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun u =>
      continuous_subtype_val.continuousAt.eventually (P.eventually_side_eq (h _ u.2) v)
  exact hlc.apply_eq_of_preconnectedSpace ⟨θ, left_mem_uIcc⟩ ⟨φ, right_mem_uIcc⟩

/-- Along an edge the side of the direction of a dart is in the region of its corner and the
other side in the region of the corner before it. -/
theorem side_edge (e : P.Dart) {u : ℝ} (hu : u ∈ Ioo 0 (P.len e)) (v : Bool) :
    P.side (P.family e) (P.curveIndex e) (P.angleOf e + sgn (P.forward e) * u) v =
      P.cornerRegion (if v = P.forward e then e else (e.1, e.2 - 1)) := by
  set e' := if v = P.forward e then e else (e.1, e.2 - 1)
  set u₀ := min u ((P.frame e.1).radius / 2)
  have h0 : u₀ ∈ Ioo 0 (P.frame e.1).radius :=
    ⟨lt_min hu.1 (half_pos (P.frame e.1).radius_pos),
      (min_le_right _ _).trans_lt (half_lt_self (P.frame e.1).radius_pos)⟩
  rw [P.side_eq_of_forall (φ := P.angleOf e + sgn (P.forward e) * u₀) (fun x hx => ?_) v,
    P.side_eq (P.isPreconnected_quarter e') (P.quarter_subset_off e')
      (P.cornerPoint_mem_quarter e') (P.eventually_mem_quarter e h0 v)]
  · rfl
  have h1 : sgn (P.forward e) * (x - P.angleOf e) ∈ uIcc u u₀ := by
    rcases Bool.eq_false_or_eq_true (P.forward e) with hf | hf <;>
      simp only [hf, sgn_true, sgn_false, one_mul, neg_one_mul, mem_uIcc] at hx ⊢ <;>
        rcases hx with hx | hx <;>
          first
            | exact Or.inl ⟨by linarith, by linarith⟩
            | exact Or.inr ⟨by linarith, by linarith⟩
  have h2 : uIcc u u₀ ⊆ Ioo 0 (P.len e) :=
    Set.OrdConnected.uIcc_subset ordConnected_Ioo hu ⟨h0.1, (min_le_left _ _).trans_lt hu.2⟩
  have h3 := (P.len_spec e).2.2 _ (h2 h1)
  rwa [← mul_assoc, sgn_mul_self, one_mul, add_sub_cancel] at h3

/-- A step of `next` stays in the region. -/
theorem cornerRegion_next (e : P.Dart) :
    P.cornerRegion (P.dartMap.next e) = P.cornerRegion e := by
  obtain ⟨hc, hv, hi, he⟩ := P.flipDart_spec e
  obtain ⟨hl, -, -⟩ := P.len_spec e
  have h1 := P.side_edge e (u := P.len e / 2) ⟨by linarith, by linarith⟩ (P.forward e)
  have h2 := P.side_edge (P.flipDart e) (u := P.len e / 2)
    ⟨by linarith, by rw [P.len_flipDart]; linarith⟩ (P.forward e)
  rw [if_pos rfl] at h1
  rw [hc, hi, hv, if_neg (by simp)] at h2
  have he' : Circle.exp (P.angleOf (P.flipDart e) + sgn (!P.forward e) * (P.len e / 2)) =
      Circle.exp (P.angleOf e + sgn (P.forward e) * (P.len e / 2)) := by
    rw [Circle.exp_add, he, ← Circle.exp_add, farAngle, sgn_not]
    congr 1
    ring
  rw [P.dartMap_next, ← h2, ← h1]
  simp only [side, sidePoint, he']

end CurvePair

end FloerAnalysis.Cells
