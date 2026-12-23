/-
The developing map of the punctured torus into the Klein model, and its inverse.
-/
import Canon.Lemmas.BorderedFloer.CurvePosition.Tile
import Canon.Lemmas.BorderedFloer.PuncturedTorus.Holonomy
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The developing map

A sheet of the punctured torus, numbered by the free group, and a point of the plane without the
lattice give a point of the disc of the Klein model.  This is a smooth bijection of the universal
cover with the disc, so a point of the disc has a projection to the plane without the lattice,
a smooth covering map.  Closed curves of holonomy `W` in the punctured torus are the projections
of curves in the disc that `W` shifts by one period.

## Main definitions

* `BorderedFloer.CurvePosition.dev`: the developing map.
* `BorderedFloer.CurvePosition.proj`: the projection of the disc to the plane.

## Main results

* `BorderedFloer.CurvePosition.proj_eq_proj_add_iff`: two points project to one point of the torus
  exactly when an element of the free group maps one to the other.
* `BorderedFloer.CurvePosition.exists_lift`: lifts of closed curves.
* `BorderedFloer.CurvePosition.exists_isSheet_proj_comp`: projections of equivariant curves.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace BorderedFloer.CurvePosition

open PuncturedTorus

/-- A point of the plane without the lattice. -/
def Off (x : ℝ × ℝ) : Prop :=
  ∀ q, x ≠ latticePoint q

/-- The displacement of an element of the free group. -/
def displacementHom : FreeGroup (Fin 2) →* Multiplicative (ℤ × ℤ) :=
  FreeGroup.lift ![Multiplicative.ofAdd (1, 0), Multiplicative.ofAdd (0, 1)]

/-- The displacement of an element of the free group, as a lattice vector. -/
def ab (g : FreeGroup (Fin 2)) : ℤ × ℤ :=
  (displacementHom g).toAdd

/-- Displacements add. -/
theorem ab_mul (g h : FreeGroup (Fin 2)) : ab (g * h) = ab g + ab h := by simp [ab]

/-- The displacement of an inverse. -/
theorem ab_inv (g : FreeGroup (Fin 2)) : ab g⁻¹ = -ab g := by simp [ab]

/-- The neutral element does not move. -/
@[simp] theorem ab_one : ab 1 = 0 := by simp [ab]

/-- The displacements of the generators. -/
theorem ab_of : ab (FreeGroup.of 0) = (1, 0) ∧ ab (FreeGroup.of 1) = (0, 1) := by
  simp [ab, displacementHom]

/-- The coordinates of a point relative to a square. -/
def loc (p : ℤ × ℤ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (2 * (x.1 - p.1) - 1, 2 * (x.2 - p.2) - 1)

/-- Coordinates are invariant under translations. -/
theorem loc_add (p q : ℤ × ℤ) (x : ℝ × ℝ) : loc (p + q) (x + latticePoint q) = loc p x := by
  simp [loc, latticePoint]

/-- Coordinates relative to two squares determine the difference of the points. -/
theorem eq_add_of_loc_eq {p q : ℤ × ℤ} {x y : ℝ × ℝ} (h : loc p x = loc q y) :
    x = y + latticePoint (p - q) := by
  obtain ⟨x₁, x₂⟩ := x
  obtain ⟨y₁, y₂⟩ := y
  simp [loc, latticePoint] at h ⊢
  constructor <;> linarith [h.1, h.2]

/-- The developing map: the point of the sheet `g` over `x`. -/
def dev (g : FreeGroup (Fin 2)) (x : ℝ × ℝ) : ℝ × ℝ :=
  act g (straighten (loc (squareOf x) x))

/-- The square with which a chart counts. -/
def baseSquare : Chart → ℤ × ℤ
  | .square p => p
  | .horiz p => p - (0, 1)
  | .vert p => p - (1, 0)

/-- The developing map read in a chart. -/
def devAt (i : Chart) (g : FreeGroup (Fin 2)) (x : ℝ × ℝ) : ℝ × ℝ :=
  act g (straighten (loc (baseSquare i) x))

/-- A point off the lattice lies in the half-open square assigned to it. -/
theorem loc_squareOf_mem {x : ℝ × ℝ} (hx : Off x) : loc (squareOf x) x ∈ halfSquare := by
  have a1 := Int.le_ceil x.1
  have a2 := Int.ceil_lt_add_one x.1
  have b1 := Int.le_ceil x.2
  have b2 := Int.ceil_lt_add_one x.2
  have a1' : (⌈x.1⌉ : ℝ) - 1 < x.1 := by linarith
  have b1' : (⌈x.2⌉ : ℝ) - 1 < x.2 := by linarith
  simp only [halfSquare, closedSquare, loc, squareOf, mem_ofPred_eq]
  push_cast
  refine ⟨⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩, ?_⟩,
    by intro h; linarith, by intro h; linarith⟩
  rintro ⟨hu, hv⟩
  refine hx (⌈x.1⌉, ⌈x.2⌉) (Prod.ext ?_ ?_) <;> simp only [latticePoint]
  · rcases (abs_eq zero_le_one).1 hu with h | h <;> linarith
  · rcases (abs_eq zero_le_one).1 hv with h | h <;> linarith

/-- The half-open square lies in the disc. -/
theorem halfSquare_subset_disc : halfSquare ⊆ disc := fun _ hp =>
  mem_disc_iff.2 (mem_halfSquare_iff.1 hp).1

/-- The developing map takes values in the disc. -/
theorem dev_mem_disc (g : FreeGroup (Fin 2)) {x : ℝ × ℝ} (hx : Off x) : dev g x ∈ disc :=
  act_mem_disc g (halfSquare_subset_disc (straighten_bijOn.mapsTo (loc_squareOf_mem hx)))

/-- The developing map is equivariant. -/
theorem dev_mul_add (h g : FreeGroup (Fin 2)) {x : ℝ × ℝ} (hx : Off x) (q : ℤ × ℤ) :
    dev (h * g) (x + latticePoint q) = act h (dev g x) := by
  rw [dev, squareOf_add, loc_add, act_mul h g
    (halfSquare_subset_disc (straighten_bijOn.mapsTo (loc_squareOf_mem hx)))]
  rfl

/-- A point of a chart is off the lattice. -/
theorem off_of_mem_domain {i : Chart} {x : ℝ × ℝ} (h : x ∈ i.domain) : Off x :=
  Chart.ne_latticePoint_of_mem_hull (Chart.domain_subset_hull i h)

/-- A bound on the four signed sums bounds the sum of absolute values. -/
theorem abs_add_abs_lt {a b r : ℝ} (h1 : a + b < r) (h2 : a - b < r) (h3 : -a + b < r)
    (h4 : -a - b < r) : |a| + |b| < r := by
  rcases abs_cases a with ⟨e, -⟩ | ⟨e, -⟩ <;> rcases abs_cases b with ⟨e', -⟩ | ⟨e', -⟩ <;>
    rw [e, e'] <;> linarith

/-- A chart lies where the map of the square is smooth. -/
theorem loc_baseSquare_mem {i : Chart} {x : ℝ × ℝ} (h : x ∈ i.domain) :
    loc (baseSquare i) x ∈ smoothDomain ∧
      (∀ p, i = .vert p → loc (baseSquare i) x ∈ rhombus) ∧
      (∀ p, i = .horiz p → rot^[3] (loc (baseSquare i) x) ∈ rhombus) := by
  cases i with
  | square p =>
    obtain ⟨h1, h2, h3, h4⟩ := h
    exact ⟨Or.inl ⟨abs_lt.2 ⟨by simp [loc, baseSquare]; linarith, by simp [loc, baseSquare]; linarith⟩,
      abs_lt.2 ⟨by simp [loc, baseSquare]; linarith, by simp [loc, baseSquare]; linarith⟩⟩,
      fun _ e => by simp at e, fun _ e => by simp at e⟩
  | horiz p =>
    obtain ⟨h1, h2, h3, h4⟩ := h
    have hr : rot^[3] (loc (baseSquare (.horiz p)) x) ∈ rhombus := by
      simp [rot, loc, baseSquare, rhombus]
      apply abs_add_abs_lt <;> linarith
    exact ⟨Or.inr ⟨3, hr⟩, fun _ e => by simp at e, fun _ _ => hr⟩
  | vert p =>
    obtain ⟨h1, h2, h3, h4⟩ := h
    have hr : loc (baseSquare (.vert p)) x ∈ rhombus := by
      simp [loc, baseSquare, rhombus]
      apply abs_add_abs_lt <;> linarith
    exact ⟨Or.inr ⟨0, hr⟩, fun _ _ => hr, fun _ e => by simp at e⟩

/-- The square of a point of a chart and the sheets on the two sides of an edge. -/
theorem chart_square_cases {i : Chart} {x : ℝ × ℝ} (h : x ∈ i.domain) :
    (transition (chartAt x) i = 1 ∧ squareOf x = baseSquare i) ∨
    (∃ p, i = .vert p ∧ transition (chartAt x) i = (FreeGroup.of 0)⁻¹ ∧
      squareOf x = baseSquare i + (1, 0)) ∨
    (∃ p, i = .horiz p ∧ transition (chartAt x) i = (FreeGroup.of 1)⁻¹ ∧
      squareOf x = baseSquare i + (0, 1)) := by
  have hc := mem_chartAt_domain (off_of_mem_domain h)
  cases i with
  | square p =>
    obtain ⟨h1, h2, h3, h4⟩ := h
    have e1 : ⌊x.1⌋ = p.1 := Int.floor_eq_iff.2 ⟨h1.le, h2⟩
    have e2 : ⌊x.2⌋ = p.2 := Int.floor_eq_iff.2 ⟨h3.le, h4⟩
    have c1 : ⌈x.1⌉ = p.1 + 1 := Int.ceil_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
    have c2 : ⌈x.2⌉ = p.2 + 1 := Int.ceil_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
    refine Or.inl ⟨?_, by simp [squareOf, c1, c2, baseSquare]⟩
    have : chartAt x = .square p := by
      simp only [PuncturedTorus.chartAt, e1, e2, h1.ne', h3.ne', if_false]
    rw [this, transition_self]
  | vert p =>
    obtain ⟨h1, h2, h3, h4⟩ := h
    have g1 : (p.2 : ℝ) < x.2 := by linarith
    have g2 : x.2 < p.2 + 1 := by linarith
    have e2 : ⌊x.2⌋ = p.2 := Int.floor_eq_iff.2 ⟨g1.le, g2⟩
    have c2 : ⌈x.2⌉ = p.2 + 1 := Int.ceil_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
    rcases lt_trichotomy x.1 p.1 with hx | hx | hx
    · have e1 : ⌊x.1⌋ = p.1 - 1 := Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
      have c1 : ⌈x.1⌉ = p.1 := Int.ceil_eq_iff.2 ⟨by linarith, hx.le⟩
      refine Or.inl ⟨?_, by simp [squareOf, c1, c2, baseSquare, Prod.ext_iff]⟩
      have : chartAt x = .square (p.1 - 1, p.2) := by
        simp only [PuncturedTorus.chartAt, e1, e2]
        rw [if_neg (by push_cast; intro hh; linarith), if_neg g1.ne']
      simp [this, transition, forward, Prod.ext_iff]
    · have e1 : ⌊x.1⌋ = p.1 := by simp [hx]
      have c1 : ⌈x.1⌉ = p.1 := by simp [hx]
      refine Or.inl ⟨?_, by simp [squareOf, c1, c2, baseSquare, Prod.ext_iff]⟩
      have : chartAt x = .vert p := by simp [PuncturedTorus.chartAt, e2, hx]
      rw [this, transition_self]
    · have e1 : ⌊x.1⌋ = p.1 := Int.floor_eq_iff.2 ⟨hx.le, by linarith⟩
      have c1 : ⌈x.1⌉ = p.1 + 1 := Int.ceil_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
      refine Or.inr (Or.inl ⟨p, rfl, ?_, by simp [squareOf, c1, c2, baseSquare]⟩)
      have : chartAt x = .square p := by
        simp only [PuncturedTorus.chartAt, e1, e2, hx.ne', g1.ne', if_false]
      simp [this, transition, forward]
  | horiz p =>
    obtain ⟨h1, h2, h3, h4⟩ := h
    have g1 : (p.1 : ℝ) < x.1 := by linarith
    have g2 : x.1 < p.1 + 1 := by linarith
    have e1 : ⌊x.1⌋ = p.1 := Int.floor_eq_iff.2 ⟨g1.le, g2⟩
    have c1 : ⌈x.1⌉ = p.1 + 1 := Int.ceil_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
    rcases lt_trichotomy x.2 p.2 with hx | hx | hx
    · have e2 : ⌊x.2⌋ = p.2 - 1 := Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
      have c2 : ⌈x.2⌉ = p.2 := Int.ceil_eq_iff.2 ⟨by linarith, hx.le⟩
      refine Or.inl ⟨?_, by simp [squareOf, c1, c2, baseSquare, Prod.ext_iff]⟩
      have : chartAt x = .square (p.1, p.2 - 1) := by
        simp only [PuncturedTorus.chartAt, e1, e2]
        rw [if_neg g1.ne', if_neg (by push_cast; intro hh; linarith)]
      simp [this, transition, forward, Prod.ext_iff]
    · have e2 : ⌊x.2⌋ = p.2 := by simp [hx]
      have c2 : ⌈x.2⌉ = p.2 := by simp [hx]
      refine Or.inl ⟨?_, by simp [squareOf, c1, c2, baseSquare, Prod.ext_iff]⟩
      have : chartAt x = .horiz p := by
        simp [PuncturedTorus.chartAt, e1, hx, g1.ne']
      rw [this, transition_self]
    · have e2 : ⌊x.2⌋ = p.2 := Int.floor_eq_iff.2 ⟨hx.le, by linarith⟩
      have c2 : ⌈x.2⌉ = p.2 + 1 := Int.ceil_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
      refine Or.inr (Or.inr ⟨p, rfl, ?_, by simp [squareOf, c1, c2, baseSquare]⟩)
      have : chartAt x = .square p := by
        simp only [PuncturedTorus.chartAt, e1, e2, hx.ne', g1.ne', if_false]
      simp [this, transition, forward]

/-- The displacement across a chart compensates the change of square. -/
theorem ab_transition_sub_squareOf {i : Chart} {x : ℝ × ℝ} (h : x ∈ i.domain) :
    ab (transition i (chartAt x)) - squareOf x = -baseSquare i := by
  rw [← transition_inv (chartAt x) i, ab_inv]
  rcases chart_square_cases h with ⟨h1, h2⟩ | ⟨p, -, h1, h2⟩ | ⟨p, -, h1, h2⟩ <;>
    rw [h1, h2] <;> simp [ab_inv, ab_of]

/-- The developing map in a chart. -/
theorem dev_eq_devAt {i : Chart} {x : ℝ × ℝ} (h : x ∈ i.domain) (w : FreeGroup (Fin 2)) :
    dev w x = devAt i (w * transition (chartAt x) i) x := by
  have hx := off_of_mem_domain h
  have hS := straighten_bijOn.mapsTo (loc_squareOf_mem hx)
  obtain ⟨-, hv, hh⟩ := loc_baseSquare_mem h
  rcases chart_square_cases h with ⟨h1, h2⟩ | ⟨p, hp, h1, h2⟩ | ⟨p, hp, h1, h2⟩
  · rw [dev, devAt, h1, h2, mul_one]
  · rw [dev, devAt, h1, straighten_glue_right (hv p hp)]
    have e : loc (baseSquare i) x - (2, 0) = loc (squareOf x) x := by
      rw [h2]; simp [loc]; ring
    rw [e, ← act_mul _ _ (halfSquare_subset_disc hS), inv_mul_cancel_right]
  · rw [dev, devAt, h1, straighten_glue_top (hh p hp)]
    have e : loc (baseSquare i) x - (0, 2) = loc (squareOf x) x := by
      rw [h2]; simp [loc]; ring
    rw [e, ← act_mul _ _ (halfSquare_subset_disc hS), inv_mul_cancel_right]

/-- In a chart the developing map takes values in the disc. -/
theorem devAt_mem_disc {i : Chart} (g : FreeGroup (Fin 2)) {x : ℝ × ℝ} (h : x ∈ i.domain) :
    devAt i g x ∈ disc := by
  have := dev_mem_disc (g * transition i (chartAt x)) (off_of_mem_domain h)
  rwa [dev_eq_devAt h, mul_assoc, ← transition_inv (chartAt x) i, inv_mul_cancel, mul_one] at this

/-- The disc is open. -/
theorem isOpen_disc : IsOpen disc :=
  isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const

/-- The derivative of a boost in the Klein model, for one letter. -/
theorem exists_hasFDerivAt_letter (s : Fin 2 × Bool) {p : ℝ × ℝ} (hp : p ∈ disc) :
    ContDiffAt ℝ ∞ (act (FreeGroup.mk [s])) p ∧ ∃ L : ℝ × ℝ →L[ℝ] ℝ × ℝ,
      HasFDerivAt (act (FreeGroup.mk [s])) L p ∧ 0 < cross (L (1, 0)) (L (0, 1)) := by
  set f := letterBoost s
  have e : act (FreeGroup.mk [s]) = fun q => pr (f (1, q)) := funext fun q => by
    rw [act, boost_mk_cons, ← FreeGroup.one_eq_mk, boost_one_apply]
  have ht : 0 < (f (1, p)).1 := by
    have := (timelike_boost (FreeGroup.mk [s]) (mem_disc_iff.1 hp)).1
    rwa [boost_mk_cons, ← FreeGroup.one_eq_mk, boost_one_apply] at this
  set F : Space →L[ℝ] Space := f.toLinearMap.toContinuousLinearMap
  have hA : HasFDerivAt (fun q : ℝ × ℝ => F ((1 : ℝ), q))
      (F.comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ))) p :=
    F.hasFDerivAt.comp p ((hasFDerivAt_const (1 : ℝ) p).prodMk (hasFDerivAt_id p))
  have hsm : ContDiffAt ℝ ∞ (fun q => pr (f (1, q))) p := by
    have hAs : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => F ((1 : ℝ), q)) p :=
      F.contDiff.contDiffAt.comp p (contDiffAt_const.prodMk contDiffAt_id)
    exact (hAs.fst.inv (show (F (1, p)).1 ≠ 0 from ht.ne')).smul hAs.snd
  rw [e]
  have hd := ((hasDerivAt_inv (show (F (1, p)).1 ≠ 0 from ht.ne')).comp_hasFDerivAt p hA.fst).smul
    hA.snd
  refine ⟨hsm, _, hd, ?_⟩
  obtain ⟨a, b⟩ := p
  have ht' := ht.ne'
  rcases letter_cases s with hs | hs | hs | hs <;>
    simp [F, f, hs, letterBoost, cross, gen_zero_apply, gen_one_apply, gen_zero_inv_apply,
      gen_one_inv_apply] at ht ht' ⊢ <;>
    field_simp <;> first
      | nlinarith [ht]
      | exact div_pos (by linarith) (pow_pos (by linarith) 3)

/-- The action is smooth with positive Jacobian on the disc. -/
theorem exists_hasFDerivAt_act (g : FreeGroup (Fin 2)) {p : ℝ × ℝ} (hp : p ∈ disc) :
    ContDiffAt ℝ ∞ (act g) p ∧ ∃ L : ℝ × ℝ →L[ℝ] ℝ × ℝ,
      HasFDerivAt (act g) L p ∧ 0 < cross (L (1, 0)) (L (0, 1)) := by
  rw [← FreeGroup.mk_toWord (x := g)]
  induction g.toWord generalizing p with
  | nil =>
    rw [← FreeGroup.one_eq_mk, show act 1 = id from funext act_one]
    exact ⟨contDiffAt_id, _, hasFDerivAt_id p, by simp [cross]⟩
  | cons s T ih =>
    obtain ⟨h1, L, hL, hpos⟩ := ih hp
    obtain ⟨h2, L', hL', hpos'⟩ := exists_hasFDerivAt_letter s
      (act_mem_disc (FreeGroup.mk T) hp)
    have e : act (FreeGroup.mk (s :: T)) =ᶠ[𝓝 p]
        act (FreeGroup.mk [s]) ∘ act (FreeGroup.mk T) := by
      filter_upwards [isOpen_disc.mem_nhds hp] with q hq
      rw [Function.comp_apply, ← act_mul _ _ hq, FreeGroup.mul_mk, List.singleton_append]
    refine ⟨(h2.comp p h1).congr_of_eventuallyEq e, _, (hL'.comp p hL).congr_of_eventuallyEq e, ?_⟩
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, cross_map]
    exact mul_pos hpos' hpos

/-- In a chart the developing map is smooth with positive Jacobian. -/
theorem exists_hasFDerivAt_devAt {i : Chart} (g : FreeGroup (Fin 2)) {x : ℝ × ℝ}
    (h : x ∈ i.domain) : ContDiffAt ℝ ∞ (devAt i g) x ∧ ∃ L : ℝ × ℝ →L[ℝ] ℝ × ℝ,
      HasFDerivAt (devAt i g) L x ∧ 0 < cross (L (1, 0)) (L (0, 1)) := by
  obtain ⟨hs, L, hL, hpos⟩ := exists_hasFDerivAt_straighten (loc_baseSquare_mem h).1
  have hin : straighten (loc (baseSquare i) x) ∈ disc := by
    have := devAt_mem_disc (1 : FreeGroup (Fin 2)) h
    rwa [devAt, act_one] at this
  obtain ⟨ha, L', hL', hpos'⟩ := exists_hasFDerivAt_act g hin
  have hloc : HasFDerivAt (loc (baseSquare i)) ((2 : ℝ) • ContinuousLinearMap.id ℝ (ℝ × ℝ)) x := by
    have e : loc (baseSquare i) = fun y => ((2 : ℝ) • ContinuousLinearMap.id ℝ (ℝ × ℝ)) y -
        (2 * ((baseSquare i).1 : ℝ) + 1, 2 * ((baseSquare i).2 : ℝ) + 1) := by
      funext y
      simp [loc, Prod.ext_iff]
      constructor <;> ring
    rw [e]
    exact ((2 : ℝ) • ContinuousLinearMap.id ℝ (ℝ × ℝ)).hasFDerivAt.sub_const _
  have hls : ContDiffAt ℝ ∞ (loc (baseSquare i)) x := by
    unfold loc
    fun_prop
  refine ⟨ha.comp x (hs.comp x hls), _, hL'.comp x (hL.comp x hloc), ?_⟩
  simp only [ContinuousLinearMap.comp_apply]
  rw [cross_map, cross_map L]
  exact mul_pos hpos' (mul_pos hpos (by simp [cross]))

/-- A linear map with nonzero determinant is invertible. -/
theorem exists_equiv_of_cross_pos {L : ℝ × ℝ →L[ℝ] ℝ × ℝ} (h : cross (L (1, 0)) (L (0, 1)) ≠ 0) :
    ∃ E : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ, (E : ℝ × ℝ →L[ℝ] ℝ × ℝ) = L := by
  have hinj : Function.Injective L := (injective_iff_map_eq_zero L).2 fun v hv => by
    have h1 := cross_map L v (1, 0)
    have h2 := cross_map L v (0, 1)
    rw [hv] at h1 h2
    simp [cross] at h1 h2
    exact Prod.ext (h2.resolve_left h) (h1.resolve_left h)
  exact ⟨(LinearEquiv.ofBijective L.toLinearMap
    ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩).toContinuousLinearEquiv, by ext <;> rfl⟩

/-- The action of a timelike vector's multiple. -/
theorem smul_mem_square {a : ℝ} (ha : 0 < a) {x : Space} (hx : x ∈ square) : a • x ∈ square := by
  obtain ⟨⟨h0, h1⟩, h2, h3, h4, h5⟩ := hx
  refine ⟨⟨by simpa using mul_pos ha h0, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [form_smul_left, form_smul_right]; positivity
  all_goals simp; nlinarith

/-- The developing map is injective on the universal cover. -/
theorem dev_injective {g h : FreeGroup (Fin 2)} {x y : ℝ × ℝ} (hx : Off x) (hy : Off y)
    (e : dev g x = dev h y) : g = h ∧ x = y + latticePoint (squareOf x - squareOf y) := by
  have hX := straighten_bijOn.mapsTo (loc_squareOf_mem hx)
  have hY := straighten_bijOn.mapsTo (loc_squareOf_mem hy)
  set X := straighten (loc (squareOf x) x)
  set Y := straighten (loc (squareOf y) y)
  have hXY : act (h⁻¹ * g) X = Y := by
    rw [act_mul _ _ (halfSquare_subset_disc hX), show act g X = act h Y from e,
      ← act_mul _ _ (halfSquare_subset_disc hY), inv_mul_cancel, act_one]
  have ht := timelike_boost (h⁻¹ * g) (mem_disc_iff.1 (halfSquare_subset_disc hX))
  have hmem : boost (h⁻¹ * g) ((1, X) : Space) ∈ square := by
    rw [← smul_pr ht.1.ne', show pr (boost (h⁻¹ * g) (1, X)) = Y from hXY]
    exact smul_mem_square ht.1 (mem_halfSquare_iff.1 hY)
  have hgh : h⁻¹ * g = 1 := eq_one_of_mem_square (mem_halfSquare_iff.1 hX) hmem
  rw [hgh, act_one] at hXY
  exact ⟨(inv_mul_eq_one.1 hgh).symm,
    eq_add_of_loc_eq (straighten_bijOn.injOn (loc_squareOf_mem hx) (loc_squareOf_mem hy) hXY)⟩

/-- Every point of the disc is developed, with the square matching the displacement. -/
theorem exists_dev_eq {z : ℝ × ℝ} (hz : z ∈ disc) :
    ∃ x, ∃ g, Off x ∧ squareOf x = ab g ∧ dev g x = z := by
  obtain ⟨g, hg⟩ := exists_mem_square (mem_disc_iff.1 hz)
  have hY : act g⁻¹ z ∈ halfSquare := by
    have ht := timelike_boost g⁻¹ (mem_disc_iff.1 hz)
    rw [mem_halfSquare_iff]
    have e : (boost g⁻¹ (1, z)).1⁻¹ • boost g⁻¹ (1, z) = ((1, act g⁻¹ z) : Space) := by
      conv_lhs => arg 2; rw [← smul_pr ht.1.ne']
      rw [smul_smul, inv_mul_cancel₀ ht.1.ne', one_smul]
      rfl
    exact e ▸ smul_mem_square (inv_pos.2 ht.1) hg
  obtain ⟨p, hp, hpe⟩ := straighten_bijOn.surjOn hY
  obtain ⟨⟨hp1, hp2, hp3⟩, hp4, hp5⟩ := hp
  set x : ℝ × ℝ := (((ab g).1 : ℝ) + (p.1 + 1) / 2, ((ab g).2 : ℝ) + (p.2 + 1) / 2) with hxdef
  have l1 := lt_of_le_of_ne (abs_le.1 hp1).1 (Ne.symm hp4)
  have l2 := lt_of_le_of_ne (abs_le.1 hp2).1 (Ne.symm hp5)
  have hsq : squareOf x = ab g := by
    have c1 : ⌈x.1⌉ = (ab g).1 + 1 := Int.ceil_eq_iff.2
      ⟨by simp [hxdef]; linarith, by simp [hxdef]; linarith [(abs_le.1 hp1).2]⟩
    have c2 : ⌈x.2⌉ = (ab g).2 + 1 := Int.ceil_eq_iff.2
      ⟨by simp [hxdef]; linarith, by simp [hxdef]; linarith [(abs_le.1 hp2).2]⟩
    simp [squareOf, c1, c2]
  refine ⟨x, g, fun q hq => ?_, hsq, ?_⟩
  · have e1 : squareOf x = q - (1, 1) := by
      rw [hq]; simp [squareOf, latticePoint, Prod.ext_iff]
    rw [hsq] at e1
    have hq1 : x.1 = ((ab g).1 : ℝ) + 1 := by rw [hq, e1]; simp [latticePoint]
    have hq2 : x.2 = ((ab g).2 : ℝ) + 1 := by rw [hq, e1]; simp [latticePoint]
    simp only [hxdef] at hq1 hq2
    exact hp3 ⟨by rw [show p.1 = 1 by linarith]; norm_num,
      by rw [show p.2 = 1 by linarith]; norm_num⟩
  · have hl : loc (squareOf x) x = p := by
      rw [loc, hsq]
      simp [hxdef, Prod.ext_iff]
      constructor <;> ring
    rw [dev, hl, hpe, ← act_mul _ _ hz, mul_inv_cancel, act_one]

open Classical in
/-- The projection of the disc to the plane without the lattice. -/
def proj (z : ℝ × ℝ) : ℝ × ℝ :=
  if h : z ∈ disc then (exists_dev_eq h).choose else 0

/-- The projection undoes the developing map up to a translation. -/
theorem proj_dev (g : FreeGroup (Fin 2)) {x : ℝ × ℝ} (hx : Off x) :
    proj (dev g x) = x + latticePoint (ab g - squareOf x) := by
  have h := dev_mem_disc g hx
  rw [proj, dif_pos h]
  obtain ⟨g', hy, hsq, he⟩ := (exists_dev_eq h).choose_spec
  obtain ⟨e, e'⟩ := dev_injective hy hx he
  rw [hsq, e] at e'
  exact e'

/-- The projection avoids the lattice. -/
theorem off_proj {z : ℝ × ℝ} (h : z ∈ disc) : Off (proj z) := by
  rw [proj, dif_pos h]
  exact (exists_dev_eq h).choose_spec.choose_spec.1

/-- The projection is equivariant. -/
theorem proj_act (h : FreeGroup (Fin 2)) {z : ℝ × ℝ} (hz : z ∈ disc) :
    proj (act h z) = proj z + latticePoint (ab h) := by
  obtain ⟨x, g, hx, hsq, rfl⟩ := exists_dev_eq hz
  have e := dev_mul_add h g hx 0
  rw [show latticePoint 0 = 0 from latticePoint_zero, add_zero] at e
  rw [← e, proj_dev _ hx, proj_dev _ hx, ab_mul, hsq, sub_self, latticePoint_zero, add_zero,
    add_sub_cancel_right]

/-- Two points of the disc lie over translates of one point exactly when an element of the free
group maps one to the other. -/
theorem proj_eq_proj_add_iff {z z' : ℝ × ℝ} (hz : z ∈ disc) (hz' : z' ∈ disc) (q : ℤ × ℤ) :
    proj z = proj z' + latticePoint q ↔ ∃ g, z = act g z' ∧ ab g = q := by
  constructor
  · intro e
    obtain ⟨x, g, hx, hsq, rfl⟩ := exists_dev_eq hz
    obtain ⟨y, g', hy, hsq', rfl⟩ := exists_dev_eq hz'
    rw [proj_dev _ hx, proj_dev _ hy, hsq, hsq', sub_self, sub_self, latticePoint_zero,
      add_zero, add_zero] at e
    refine ⟨g * g'⁻¹, ?_, ?_⟩
    · rw [← dev_mul_add (g * g'⁻¹) g' hy q, ← e, inv_mul_cancel_right]
    · have := congrArg squareOf e
      rw [squareOf_add, hsq, hsq'] at this
      rw [ab_mul, ab_inv, this]
      abel
  · rintro ⟨g, rfl, rfl⟩
    exact proj_act g hz'

/-- Only the neutral element fixes a point of the disc. -/
theorem eq_one_of_act_eq {g : FreeGroup (Fin 2)} {z : ℝ × ℝ} (hz : z ∈ disc) (h : act g z = z) :
    g = 1 := by
  obtain ⟨x, g', hx, -, rfl⟩ := exists_dev_eq hz
  have e := dev_mul_add g g' hx 0
  rw [latticePoint_zero, add_zero, h] at e
  exact mul_eq_right.1 (dev_injective hx hx e).1

/-- The projection is smooth, with positive Jacobian. -/
theorem exists_hasFDerivAt_proj {z : ℝ × ℝ} (hz : z ∈ disc) :
    ContDiffAt ℝ ∞ proj z ∧
      ∃ L : ℝ × ℝ →L[ℝ] ℝ × ℝ, HasFDerivAt proj L z ∧ 0 < cross (L (1, 0)) (L (0, 1)) := by
  obtain ⟨x, g, hx, -, rfl⟩ := exists_dev_eq hz
  have hi := mem_chartAt_domain hx
  set i := chartAt x
  obtain ⟨hs, L, hL, hpos⟩ := exists_hasFDerivAt_devAt g hi
  obtain ⟨E, hE⟩ := exists_equiv_of_cross_pos hpos.ne'
  have hL' : HasFDerivAt (devAt i g) (E : ℝ × ℝ →L[ℝ] ℝ × ℝ) x := hE ▸ hL
  have e0 : dev g x = devAt i g x := by rw [dev_eq_devAt hi]; simp [i]
  set P := hs.toOpenPartialHomeomorph (devAt i g) hL' (by simp) with hP
  have hPx : x ∈ P.source := hs.mem_toOpenPartialHomeomorph_source hL' (by simp)
  have hPsymm : P.symm (devAt i g x) = x := P.left_inv hPx
  have htgt : devAt i g x ∈ P.target := P.map_source hPx
  set c : ℝ × ℝ := latticePoint (ab g - baseSquare i)
  have hev : proj =ᶠ[𝓝 (devAt i g x)] fun w => P.symm w + c := by
    have hdom : ∀ᶠ w in 𝓝 (devAt i g x), P.symm w ∈ i.domain :=
      (P.continuousAt_symm htgt).preimage_mem_nhds
        (by rw [hPsymm]; exact (Chart.isOpen_domain i).mem_nhds hi)
    filter_upwards [hdom, P.open_target.mem_nhds htgt] with w hw hwt
    set y := P.symm w
    have hw' : devAt i g y = w := P.right_inv hwt
    have e1 : dev (g * transition i (chartAt y)) y = w := by
      rw [dev_eq_devAt hw, mul_assoc, ← transition_inv (chartAt y) i, inv_mul_cancel, mul_one, hw']
    rw [← e1, proj_dev _ (off_of_mem_domain hw), ab_mul, add_sub_assoc,
      ab_transition_sub_squareOf hw, ← sub_eq_add_neg]
  have hd : HasFDerivAt P.symm (E.symm : ℝ × ℝ →L[ℝ] ℝ × ℝ) (devAt i g x) :=
    P.hasFDerivAt_symm htgt (by rw [hPsymm]; exact hL')
  have hc : ContDiffAt ℝ ∞ P.symm (devAt i g x) :=
    P.contDiffAt_symm htgt (by rw [hPsymm]; exact hL') (by rw [hPsymm]; exact hs)
  rw [e0]
  refine ⟨(hc.add contDiffAt_const).congr_of_eventuallyEq hev, _,
    (hd.add_const c).congr_of_eventuallyEq hev, ?_⟩
  have h1 := cross_map L (E.symm (1, 0)) (E.symm (0, 1))
  rw [← hE] at h1 hpos
  simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply] at h1 hpos ⊢
  by_contra hle
  rw [not_lt] at hle
  simp [cross] at h1 hle hpos
  nlinarith

/-- A lift along a sheet is continuous, and smooth where the map is. -/
theorem eventually_dev_eq_devAt {A : Type*} [TopologicalSpace A] {γ : A → ℝ × ℝ}
    {v : A → FreeGroup (Fin 2)} (h : IsSheet γ v) (hc : Continuous γ) (ha : ∀ a, Off (γ a))
    (a : A) : ∀ᶠ b in 𝓝 a, γ b ∈ (chartAt (γ a)).domain ∧
      v b * transition (chartAt (γ b)) (chartAt (γ a)) = v a ∧
      dev (v b) (γ b) = devAt (chartAt (γ a)) (v a) (γ b) := by
  have hi := mem_chartAt_domain (ha a)
  filter_upwards [h a _ hi, hc.continuousAt.preimage_mem_nhds
    ((Chart.isOpen_domain _).mem_nhds hi)] with b hb hb'
  rw [transition_self, mul_one] at hb
  exact ⟨hb', hb, by rw [dev_eq_devAt hb', hb]⟩

/-- A lift along a sheet is continuous. -/
theorem continuous_dev_comp {A : Type*} [TopologicalSpace A] {γ : A → ℝ × ℝ}
    {v : A → FreeGroup (Fin 2)} (h : IsSheet γ v) (hc : Continuous γ) (ha : ∀ a, Off (γ a)) :
    Continuous fun a => dev (v a) (γ a) := by
  refine continuous_iff_continuousAt.2 fun a => ?_
  obtain ⟨hs, -⟩ := exists_hasFDerivAt_devAt (v a) (mem_chartAt_domain (ha a))
  exact (hs.continuousAt.comp hc.continuousAt).congr
    ((eventually_dev_eq_devAt h hc ha a).mono fun b hb => hb.2.2.symm)

/-- A curve in the disc that `W` shifts by one period. -/
def IsEquivariantCurve (W : FreeGroup (Fin 2)) (L : ℝ → ℝ × ℝ) : Prop :=
  Continuous L ∧ (∀ t, L t ∈ disc) ∧ ∀ t, L (t + 1) = act W (L t)

/-- A closed curve has, for every element of its holonomy, a lift to the disc shifted by it. -/
theorem exists_lift {γ : ℝ → ℝ × ℝ} (hγ : IsClosedCurve γ) {W : FreeGroup (Fin 2)}
    (hW : holonomy γ = ConjClasses.mk W) :
    ∃ (L : ℝ → ℝ × ℝ) (c : ℤ × ℤ), IsEquivariantCurve W L ∧
      (∀ t, proj (L t) = γ t + latticePoint c) := by
  obtain ⟨w, hw⟩ := exists_isSheet_of_isClosedCurve hγ
  obtain ⟨p, hp⟩ := hγ.2.1
  rw [holonomy_eq hw hγ, ConjClasses.mk_eq_mk_iff_isConj] at hW
  obtain ⟨a, ha⟩ := isConj_iff.1 hW
  have hoff : ∀ t, Off (γ t) := hγ.2.2
  have hw' : IsSheet γ fun t => a * w t := fun s i hi => (hw s i hi).mono fun b hb => by
    rw [mul_assoc, hb, mul_assoc]
  set L := fun t => dev (a * w t) (γ t)
  have hLc : Continuous L := continuous_dev_comp hw' hγ.1 hoff
  have hconst : IsLocallyConstant fun t => ab (a * w t) - squareOf (γ t) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun t => ?_
    filter_upwards [eventually_dev_eq_devAt hw' hγ.1 hoff t] with b hb
    obtain ⟨hb1, hb2, -⟩ := hb
    have h2 := ab_transition_sub_squareOf (mem_chartAt_domain (hoff t))
    have h3 := ab_transition_sub_squareOf hb1
    rw [transition_self, ab_one, zero_sub, neg_inj] at h2
    rw [← transition_inv, ab_inv] at h3
    have h4 := congrArg ab hb2
    rw [ab_mul] at h4
    rw [h2, ← h4]
    linear_combination (norm := abel) h3
  refine ⟨L, ab (a * w 0) - squareOf (γ 0),
    ⟨hLc, fun t => dev_mem_disc _ (hoff t), fun t => ?_⟩, fun t => ?_⟩
  · simp only [L]
    rw [← dev_mul_add W (a * w t) (hoff t) p, hp, hw.apply_add_one hγ, ← ha]
    group
  · simp only [L]
    rw [proj_dev _ (hoff t), hconst.apply_eq_of_preconnectedSpace t 0]

/-- The projection of an equivariant curve is a closed curve whose lift it is. -/
theorem exists_isSheet_proj_comp {W : FreeGroup (Fin 2)} {L : ℝ → ℝ × ℝ}
    (hL : IsEquivariantCurve W L) :
    IsClosedCurve (fun t => proj (L t)) ∧ holonomy (fun t => proj (L t)) = ConjClasses.mk W := by
  have hcl : IsClosedCurve fun t => proj (L t) := by
    refine ⟨continuous_iff_continuousAt.2 fun t =>
      ((exists_hasFDerivAt_proj (hL.2.1 t)).1.continuousAt.comp hL.1.continuousAt),
      ⟨ab W, fun t => ?_⟩, fun t => off_proj (hL.2.1 t)⟩
    simp only
    rw [hL.2.2, proj_act _ (hL.2.1 t)]
  obtain ⟨w, hw⟩ := exists_isSheet_of_isClosedCurve hcl
  refine ⟨hcl, ?_⟩
  set γ := fun t => proj (L t)
  set L' := fun t => dev (w t) (γ t)
  have hL'c : Continuous L' := continuous_dev_comp hw hcl.1 hcl.2.2
  have hg : ∀ t, ∃ g, L' t = act g (L t) := fun t => by
    have e := proj_dev (w t) (x := γ t) (hcl.2.2 t)
    obtain ⟨g, hg, -⟩ := (proj_eq_proj_add_iff (dev_mem_disc _ (hcl.2.2 t)) (hL.2.1 t)
      (ab (w t) - squareOf (γ t))).1 e
    exact ⟨g, hg⟩
  choose g hg using hg
  have hloc : IsLocallyConstant g := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun t => ?_
    have hz := hL.2.1 t
    obtain ⟨x, h, hx, hsq, hLt⟩ := exists_dev_eq hz
    have hi := mem_chartAt_domain hx
    set i := chartAt x
    have hi' : γ t = x := by
      simp only [γ]
      rw [← hLt, proj_dev _ hx, hsq, sub_self, latticePoint_zero, add_zero]
    obtain ⟨hs, D, hD, hpos⟩ := exists_hasFDerivAt_devAt h hi
    obtain ⟨E, hE⟩ := exists_equiv_of_cross_pos hpos.ne'
    have hD' : HasFDerivAt (devAt i h) (E : ℝ × ℝ →L[ℝ] ℝ × ℝ) x := hE ▸ hD
    set P := hs.toOpenPartialHomeomorph (devAt i h) hD' (by simp) with hP
    have hPx : x ∈ P.source := hs.mem_toOpenPartialHomeomorph_source hD' (by simp)
    have hx0 : devAt i h x = L t := by rw [← hLt, dev_eq_devAt hi]; simp [i]
    have hsymm : P.symm (L t) = x := hx0 ▸ P.left_inv hPx
    have htgt : L t ∈ P.target := hx0 ▸ P.map_source hPx
    have hdom : ∀ᶠ b in 𝓝 t, P.symm (L b) ∈ i.domain ∧ L b ∈ P.target :=
      Filter.Eventually.and
        (((P.continuousAt_symm htgt).comp hL.1.continuousAt).preimage_mem_nhds
          (by rw [Function.comp_apply, hsymm]; exact (Chart.isOpen_domain i).mem_nhds hi))
        (hL.1.continuousAt.preimage_mem_nhds (P.open_target.mem_nhds htgt))
    have key : ∀ b, P.symm (L b) ∈ i.domain → L b ∈ P.target → g b = w b *
        (h * transition i (chartAt (γ b)))⁻¹ ∧ γ b ∈ i.domain := by
      intro b hb1 hb2
      set y := P.symm (L b)
      have e1 : dev (h * transition i (chartAt y)) y = L b := by
        rw [dev_eq_devAt hb1, mul_assoc, ← transition_inv (chartAt y) i, inv_mul_cancel, mul_one]
        exact P.right_inv hb2
      have e2 : γ b = y := by
        simp only [γ]
        rw [← e1, proj_dev _ (off_of_mem_domain hb1), ab_mul, add_sub_assoc,
          ab_transition_sub_squareOf hb1]
        have h0 : ab h - baseSquare i = 0 := by
          have := ab_transition_sub_squareOf hi
          rw [hsq, show transition i (chartAt x) = 1 from transition_self i, ab_one, zero_sub,
            neg_inj] at this
          rw [this, sub_self]
        rw [← sub_eq_add_neg, h0, latticePoint_zero, add_zero]
      refine ⟨?_, e2 ▸ hb1⟩
      have h5 := hg b
      simp only [L'] at h5
      rw [e2, ← e1] at h5
      have h6 := dev_mul_add (g b) (h * transition i (chartAt y)) (off_of_mem_domain hb1) 0
      rw [latticePoint_zero, add_zero] at h6
      have h7 := (dev_injective (off_of_mem_domain hb1) (off_of_mem_domain hb1)
        (h5.trans h6.symm)).1
      rw [e2, h7]
      group
    obtain ⟨hk, -⟩ := key t (by rw [hsymm]; exact hi) htgt
    filter_upwards [hdom, hw t i (hi' ▸ hi)] with b hb hwb
    obtain ⟨hk', -⟩ := key b hb.1 hb.2
    rw [hk', hk, mul_inv_rev, mul_inv_rev, transition_inv, transition_inv, ← mul_assoc,
      ← mul_assoc, hwb]
  have hg0 : ∀ t, g t = g 0 := fun t => hloc.apply_eq_of_preconnectedSpace t 0
  rw [holonomy_eq hw hcl, ConjClasses.mk_eq_mk_iff_isConj]
  refine (isConj_iff.2 ⟨g 0, ?_⟩).symm
  have h1 := hg 1
  have h0 := hg 0
  rw [hg0 1, show L 1 = act W (L 0) by rw [← hL.2.2, zero_add]] at h1
  simp only [L'] at h0 h1
  have hoff := hcl.2.2 0
  obtain ⟨p, hp⟩ := hcl.2.1
  have h2 := dev_mul_add (g 0 * W * (g 0)⁻¹) (w 0) hoff p
  rw [act_mul _ _ (dev_mem_disc _ hoff)] at h2
  rw [h0, ← act_mul (g 0)⁻¹ _ (hL.2.1 0), inv_mul_cancel, act_one,
    act_mul _ _ (hL.2.1 0), ← h1, ← hp, zero_add] at h2
  have h3 := (dev_injective (hcl.2.2 1) (hcl.2.2 1) h2).1
  rw [← h3]
  group

end BorderedFloer.CurvePosition
