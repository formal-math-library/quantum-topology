/-
The edge in the strip of the uncut sheet, straightened in discs.
-/
import Canon.Lemmas.DefectTQFT.FRS.Existence.InteriorPiece
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Band.UncutOff

/-!
# The edge in the strip

A set which near the strip is the boundary and what the push moves onto the graph of a height is,
in coordinates sheared along the graph, the edge of the half plane and a straight line.

## Main definitions

* `DefectTQFT.FRS.stripRegion c f b right l u`: the moved points over a range of the coordinates.
* `DefectTQFT.FRS.edgeShear h q s`: the sheared coordinates.

## Main results

* `DefectTQFT.FRS.IsChordCollar.mem_iff`: the points of the set in the strip.
* `DefectTQFT.FRS.IsChordCollar.exists_edgeDisc`: the discs, with the straight star.
-/

open CategoryTheory MonoidalCategory Set Filter Metric
open scoped Manifold ContDiff Topology Real

noncomputable section

universe w v u

namespace DefectTQFT.FRS

open CapModel (side_mul_self)
open Net (Plane Disc polar dir)

/-- Coordinates sheared along the graph of `h`: the first runs in the direction `s` from `q`. -/
def edgeShear (h : ℝ → ℝ) (q s : ℝ) (z : Plane) : Plane :=
  !₂[q + s * z 0, h (q + s * z 0) + 20 * z 1]

theorem contDiff_edgeShear {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (q s : ℝ) :
    ContDiff ℝ ∞ (edgeShear h q s) := by
  refine (contDiff_piLp 2).2 fun i => ?_
  fin_cases i
  · show ContDiff ℝ ∞ fun z : Plane => q + s * z 0
    fun_prop
  · show ContDiff ℝ ∞ fun z : Plane => h (q + s * z 0) + 20 * z 1
    exact (hh.comp (by fun_prop)).add (by fun_prop)

/-- The inverse of the sheared coordinates. -/
def edgeUnshear (h : ℝ → ℝ) (q s : ℝ) (z : Plane) : Plane :=
  !₂[s * (z 0 - q), (z 1 - h (z 0)) / 20]

theorem edgeUnshear_edgeShear (h : ℝ → ℝ) (q : ℝ) {s : ℝ} (hs : s * s = 1) :
    Function.LeftInverse (edgeUnshear h q s) (edgeShear h q s) := fun z => by
  ext i
  fin_cases i
  · simp [edgeUnshear, edgeShear]
    linear_combination z 0 * hs
  · simp [edgeUnshear, edgeShear]

theorem contDiff_edgeUnshear {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (q s : ℝ) :
    ContDiff ℝ ∞ (edgeUnshear h q s) := by
  refine (contDiff_piLp 2).2 fun i => ?_
  fin_cases i
  · show ContDiff ℝ ∞ fun z : Plane => s * (z 0 - q)
    fun_prop
  · show ContDiff ℝ ∞ fun z : Plane => (z 1 - h (z 0)) / 20
    exact ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) (1 : Fin 2)).contDiff.sub
      (hh.comp (PiLp.proj 2 (fun _ : Fin 2 => ℝ) (0 : Fin 2)).contDiff)).div_const 20

/-- The moved points with sideways coordinates in a range, seen from one end. -/
def stripRegion {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
    (c : BoundaryCollar X) (f : ℝ × ℝ → X) (b : ℝ) (right : Bool) (l u : ℝ) : Set X :=
  c.unpush ∘ stripDraw f b right '' {z | z 0 ∈ Icc l u ∧ |z 1| ≤ 80}

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A] {X : WorldSheet k A} {f : ℝ × ℝ → X.carrier} {ε : ℝ} {M N : Mod C A}
  {c : BoundaryCollar X.carrier} {r : ℝ → ℝ} {a φ₁ b : ℝ}

/-- A plane point seen from one end, seen from the other. -/
theorem side_smul_mem_stripWindow {right : Bool} {z : Plane} (hz : z ∈ stripWindow) :
    side right • z ∈ stripWindow := by
  simp only [stripWindow, mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_side, one_mul]
  exact hz

namespace IsChordCollar

variable (hc : IsChordCollar f c r a φ₁) (hr : IsLineRadius r) (hφ₁ : φ₁ ∈ Ioo 0 ε)
  (hf : IsIntervalCollar X f ε M N) (hb : b ∈ Ioc 0 (φ₁ / 100))

include hφ₁ hf hb in
/-- The drawings from the two ends agree only at points of opposite coordinates. -/
theorem smul_eq_of_stripDraw_eq {right right' : Bool} {z z' : Plane} (hz : z ∈ stripWindow)
    (hz' : z' ∈ stripWindow) (h : stripDraw f b right z = stripDraw f b right' z') :
    side right • z = side right' • z' := by
  rw [stripDraw_eq_true, stripDraw_eq_true f b right'] at h
  exact (stripDrawing hφ₁ hf hb true).1.injOn (side_smul_mem_stripWindow hz)
    (side_smul_mem_stripWindow hz') h

include hc hr hφ₁ hf hb in
/-- The moved points of the regions are near the interval. -/
theorem stripRegion_subset (right : Bool) {l u : ℝ} (hl : -10 ≤ l) (hu : u ≤ 10) :
    stripRegion c f b right l u ⊆ f '' {z ∈ unitDisc | |z.2| ≤ φ₁ / 8} := by
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨-, -, ⟨y, hy, hy2, he⟩, -⟩ := hc.depth_stripDraw hr hφ₁ hf hb right
    (abs_le.2 ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩) hz.2
  exact ⟨y, ⟨hy, hy2⟩, he⟩

include hc hr hφ₁ hf hb in
/-- Regions over ranges apart are apart. -/
theorem disjoint_stripRegion {right right' : Bool} {l u l' u' : ℝ} (hl : -10 ≤ l) (hu : u ≤ 10)
    (hl' : -10 ≤ l') (hu' : u' ≤ 10)
    (h : ∀ t ∈ Icc l u, ∀ t' ∈ Icc l' u', side right * t ≠ side right' * t') :
    Disjoint (stripRegion c f b right l u) (stripRegion c f b right' l' u') := by
  refine disjoint_left.2 ?_
  rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', he⟩
  have h0 : |z 0| ≤ 10 := abs_le.2 ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩
  have h0' : |z' 0| ≤ 10 := abs_le.2 ⟨by linarith [hz'.1.1], by linarith [hz'.1.2]⟩
  have he' := congrArg c.push he
  simp only [Function.comp_apply] at he'
  rw [c.push_unpush (hc.depth_stripDraw hr hφ₁ hf hb right' h0' hz'.2).1,
    c.push_unpush (hc.depth_stripDraw hr hφ₁ hf hb right h0 hz.2).1] at he'
  have := congrArg (fun w : Plane => w 0) (smul_eq_of_stripDraw_eq hφ₁ hf hb
    (show z' ∈ stripWindow from ⟨by linarith, by linarith [hz'.2]⟩)
    (show z ∈ stripWindow from ⟨by linarith, by linarith [hz.2]⟩) he')
  exact h _ hz.1 _ hz'.1 (by simpa using this.symm)

/-- A point whose push is drawn in a range is in its region. -/
theorem mem_stripRegion {right : Bool} {l u : ℝ} {x : X.carrier} {z : Plane}
    (he : c.push x = stripDraw f b right z) (hz : z 0 ∈ Icc l u) (h1 : |z 1| ≤ 80) :
    x ∈ stripRegion c f b right l u :=
  ⟨z, ⟨hz, h1⟩, by rw [Function.comp_apply, ← he, c.unpush_push]⟩

variable {e : ℝ → ℝ} {G : Set X.carrier}
  (hG : ∀ z ∈ unitDisc, |z.2| ≤ φ₁ / 8 → (f z ∈ G ↔ f z ∈ (𝓡∂ 2).boundary X.carrier ∨
    ∃ u ∈ Icc (10 : ℝ) 30, c.push (f z) = f (stripPoint b (u, e u))))
  (he : IsEdgeHeight e)

include hc hr hφ₁ hf hb hG he in
/-- **The set in the strip**: the boundary and what is moved onto the graph. -/
theorem mem_iff {right : Bool} {x : X.carrier} {z : Plane}
    (hpush : c.push x = stripDraw f b right z) (h0 : |z 0| ≤ 10) (h1 : |z 1| ≤ 80) :
    (x ∈ G ↔ |z 0| = 10 ∨ z 1 = edgeHeightFrom e right (z 0)) ∧
      (x ∈ (𝓡∂ 2).boundary X.carrier ↔ |z 0| = 10) := by
  obtain ⟨-, -, ⟨y, hy, hy2, hye⟩, hbd⟩ := hc.depth_stripDraw hr hφ₁ hf hb right h0 h1
  have hx : c.unpush (stripDraw f b right z) = x := by rw [← hpush, c.unpush_push]
  rw [hx] at hye hbd
  refine ⟨?_, hbd⟩
  have hiff := hG y hy hy2
  rw [hye, hbd] at hiff
  rw [hiff]
  refine or_congr Iff.rfl ?_
  have hz : z ∈ stripWindow := ⟨by linarith, by linarith⟩
  constructor
  · rintro ⟨u, hu, hpu⟩
    obtain ⟨h1e, h2e⟩ := he.mem u
    have hw : (!₂[u - 20, e u - 20] : Plane) ∈ stripWindow :=
      ⟨by show |u - 20| < 13; rw [abs_lt]; constructor <;> linarith [hu.1, hu.2],
        by show |e u - 20| < 81; rw [abs_lt]; constructor <;> linarith⟩
    have heq : stripDraw f b right z = stripDraw f b true !₂[u - 20, e u - 20] := by
      rw [← hpush, hpu]
      simp [stripDraw, side]
    have hsm := smul_eq_of_stripDraw_eq hφ₁ hf hb hz hw heq
    have e0 : side right * z 0 = u - 20 := by
      simpa [show side true = 1 from rfl] using congrArg (fun w : Plane => w 0) hsm
    have e1 : side right * z 1 = e u - 20 := by
      simpa [show side true = 1 from rfl] using congrArg (fun w : Plane => w 1) hsm
    rw [edgeHeightFrom, show 20 + side right * z 0 = u by linarith, ← e1, ← _root_.mul_assoc,
      side_mul_self, _root_.one_mul]
  · intro hz1
    refine ⟨20 + side right * z 0, ?_, ?_⟩
    · have h0' : |side right * z 0| ≤ 10 := by rwa [abs_mul, abs_side, _root_.one_mul]
      obtain ⟨h2, h3⟩ := abs_le.1 h0'
      exact ⟨by linarith, by linarith⟩
    · rw [hpush, stripDraw, hz1, edgeHeightFrom, ← _root_.mul_assoc, side_mul_self,
        _root_.one_mul, add_sub_cancel]

include hc hr hφ₁ hf hb hG he in
/-- **Discs in which the set is straight**, with their stars. -/
theorem exists_edgeDisc (right : Bool) {q s p₀ : ℝ} (hs : s * s = 1)
    (hp : p₀ = 0 ∨ 5 / 2 < p₀)
    (hedge : ∀ t, |t - p₀| < 13 / 5 → 0 ≤ t → |q + s * t| ≤ 10 ∧ (|q + s * t| = 10 ↔ t = 0))
    {n : ℕ} (hn : 0 < n) (ang : Fin n → ℝ) (hang : ∀ j, p₀ = 0 → 0 ≤ Real.cos (ang j))
    (hsep : Function.Injective fun j => dir (ang j))
    (hrays : ∀ z ∈ closedBall (!₂[p₀, 0] : Plane) (5 / 2) ∩ Net.upper,
      z ∈ Net.rays !₂[p₀, 0] (fun j (_ : ℝ) => ang j) (5 / 2) ↔
        |q + s * z 0| = 10 ∨ z 1 = 0) :
    ∃ W : Disc X.carrier, W.centre = !₂[p₀, 0] ∧ W.radius = 5 / 2 ∧
      Net.IsStar G W (fun j (_ : ℝ) => ang j) ∧
      ∀ z ∈ closedBall (!₂[p₀, 0] : Plane) (5 / 2) ∩ Net.upper,
        c.push (W.coord.symm z) =
            stripDraw f b right (edgeShear (edgeHeightFrom e right) q s z) ∧
          |edgeShear (edgeHeightFrom e right) q s z 0| ≤ 10 ∧
          |edgeShear (edgeHeightFrom e right) q s z 1| ≤ 80 := by
  set H := edgeShear (edgeHeightFrom e right) q s with hH
  have hmaps : ∀ z : Plane, dist z !₂[p₀, 0] < 13 / 5 → 0 ≤ z 0 →
      |H z 0| ≤ 10 ∧ |H z 1| ≤ 80 ∧ (|H z 0| = 10 ↔ z 0 = 0) := fun z hz h0 => by
    have d0 := (PiLp.dist_apply_le (p := 2) z (!₂[p₀, 0] : Plane) 0).trans_lt hz
    have d1 := (PiLp.dist_apply_le (p := 2) z (!₂[p₀, 0] : Plane) 1).trans_lt hz
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.dist_eq, sub_zero] at d0 d1
    obtain ⟨h2, h3⟩ := hedge (z 0) d0 h0
    refine ⟨h2, ?_, h3⟩
    have h4 := abs_lt.1 (he.abs_from_lt right (q + s * z 0))
    have h5 := abs_lt.1 d1
    show |edgeHeightFrom e right (q + s * z 0) + 20 * z 1| ≤ 80
    rw [abs_le]
    constructor <;> linarith [h4.1, h4.2, h5.1, h5.2]
  have hHs := contDiff_edgeShear (he.contDiff_from right) q s
  have hl := edgeUnshear_edgeShear (edgeHeightFrom e right) q hs
  obtain ⟨W, hWc, hWR, hWsymm⟩ := hc.exists_pushedDisc hr hφ₁ hf hb right hHs hl.injective
    (injective_fderiv_of_leftInverse hHs (contDiff_edgeUnshear (he.contDiff_from right) q s) hl)
    (p := !₂[p₀, 0]) (R := 5 / 2) (R' := 13 / 5) (by norm_num) (by norm_num)
    (by simpa using hp) hmaps
  have hgood : ∀ z ∈ closedBall (!₂[p₀, 0] : Plane) (5 / 2) ∩ Net.upper,
      c.push (W.coord.symm z) = stripDraw f b right (H z) ∧ |H z 0| ≤ 10 ∧ |H z 1| ≤ 80 := by
    intro z hz
    obtain ⟨h2, h3, -⟩ := hmaps z (lt_of_le_of_lt hz.1 (by norm_num)) hz.2
    rw [hWsymm z hz, c.push_unpush (hc.depth_stripDraw hr hφ₁ hf hb right h2 h3).1]
    exact ⟨rfl, h2, h3⟩
  refine ⟨W, hWc, hWR, ⟨hn, fun _ => continuous_const, fun _ => contDiffOn_const,
    fun _ _ => hsep, ?_⟩, hgood⟩
  have hcz : ∀ z ∈ closedBall (!₂[p₀, 0] : Plane) (5 / 2) ∩ Net.upper,
      (W.coord.symm z ∈ G ↔ |q + s * z 0| = 10 ∨ z 1 = 0) := fun z hz => by
    obtain ⟨h1, h2, h3⟩ := hgood z hz
    rw [(hc.mem_iff hr hφ₁ hf hb hG he h1 h2 h3).1]
    show |q + s * z 0| = 10 ∨ edgeHeightFrom e right (q + s * z 0) + 20 * z 1 =
      edgeHeightFrom e right (q + s * z 0) ↔ _
    simp
  have hup : closedBall W.centre W.radius ∩ Net.upper =
      closedBall (!₂[p₀, 0] : Plane) (5 / 2) ∩ Net.upper := by rw [hWc, hWR]
  ext z
  rw [hWc, hWR]
  constructor
  · rintro ⟨x, ⟨hxG, hxW⟩, rfl⟩
    have hz : W.coord x ∈ closedBall (!₂[p₀, 0] : Plane) (5 / 2) ∩ Net.upper :=
      hup ▸ (show W.coord x ∈ closedBall W.centre W.radius ∩ Net.upper from
        ⟨hxW.2, W.coord_nonneg hxW.1⟩)
    refine (hrays _ hz).2 ((hcz _ hz).1 ?_)
    rwa [W.coord.left_inv (W.coord_source.symm ▸ hxW.1)]
  · intro hz
    have hzm : z ∈ closedBall (!₂[p₀, 0] : Plane) (5 / 2) ∩ Net.upper := by
      refine ⟨?_, ?_⟩
      · rcases mem_insert_iff.1 hz with rfl | hz'
        · exact mem_closedBall_self (by norm_num)
        · obtain ⟨j, ρ, hρ, rfl⟩ := mem_iUnion.1 hz'
          rw [mem_closedBall, Net.dist_polar, abs_of_nonneg hρ.1]
          exact hρ.2
      · by_contra hneg
        have hlt : z 0 < 0 := not_le.1 hneg
        rcases mem_insert_iff.1 hz with rfl | hz'
        · rcases hp with h | h <;> simp [h] at hlt
          linarith
        · obtain ⟨j, ρ, hρ, rfl⟩ := mem_iUnion.1 hz'
          simp only [polar, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            Matrix.cons_val_zero] at hlt
          have hd := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos (ang j)) hρ.1
          rcases hp with h | h
          · simp only [Net.dir_zero_apply, h, _root_.zero_add] at hlt
            exact absurd hlt (not_lt.2 (mul_nonneg hρ.1 (hang j h)))
          · simp only [Net.dir_zero_apply] at hlt
            linarith [hρ.2]
    have hzt : z ∈ closedBall W.centre W.radius ∩ Net.upper := hup.symm ▸ hzm
    refine ⟨W.coord.symm z, ⟨(hcz z hzm).2 ((hrays z hzm).1 hz), ?_⟩,
      W.coord.right_inv (W.subset_target hzt)⟩
    rw [W.carrier_eq_image]
    exact mem_image_of_mem _ hzt

end IsChordCollar

end DefectTQFT.FRS

end
