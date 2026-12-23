import Canon.Geometry.Manifold.RiemannSurface.Moduli
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Conformal sewing of Riemann surfaces

Two Riemann surfaces `X` and `Y`, each with a puncture carrying a local coordinate whose chart
covers the closed disc around the puncture (`BoundaryCoordinates`), are sewn as follows: the open
discs around the two punctures are removed and the two boundary circles are identified by the rule
`z z' = 1`.  The result `BoundaryCoordinates.ConformalSewing c i d j` is a topological space with
the charts of `X` and of `Y`, read through two partial homeomorphisms `toLeft` and `toRight` from
the sewn surface to `X` and to `Y` that are defined across the seam.  These charts are
holomorphically compatible and the space is Hausdorff, so the result is a Riemann surface,
`BoundaryCoordinates.ConformalSewing.sewnSurface`.
-/

open Set Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace BoundaryCoordinates

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [TopologicalSpace Y]
  [ChartedSpace ℂ Y] {n m : ℕ}

/-- `X` with the open disc `|z i| > 1` around the `i`-th puncture removed: in the stored coordinate
`w i = 1 / z i` this disc is `|w i| < 1`.  The other punctures of `c` stay. -/
def discCompl (c : BoundaryCoordinates X n) (i : Fin n) : Set X :=
  ((c.coord i).symm '' ball 0 1)ᶜ

/-- The rule `z z' = 1` in the stored coordinates `w = 1 / z` and `w' = 1 / z'`: the point with
coordinate `w` is glued to the point with coordinate `w' = 1 / w`. -/
def sewingRule (w : ℂ) : ℂ := w⁻¹

theorem sewingRule_sewingRule (w : ℂ) : sewingRule (sewingRule w) = w := inv_inv w

theorem norm_sewingRule (w : ℂ) : ‖sewingRule w‖ = ‖w‖⁻¹ := norm_inv w

theorem continuousOn_sewingRule : ContinuousOn sewingRule {0}ᶜ :=
  continuousOn_inv₀

theorem contDiffOn_sewingRule : ContDiffOn ℂ ω sewingRule {0}ᶜ :=
  contDiffOn_inv ℂ

theorem sewingRule_ne_zero {w : ℂ} (hw : w ≠ 0) : sewingRule w ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_sewingRule]
  exact inv_ne_zero (norm_ne_zero_iff.2 hw)

theorem norm_sewingRule_of_norm_eq_one {w : ℂ} (hw : ‖w‖ = 1) : ‖sewingRule w‖ = 1 := by
  rw [norm_sewingRule, hw, inv_one]

theorem norm_sewingRule_le_one {w : ℂ} (hw : 1 ≤ ‖w‖) : ‖sewingRule w‖ ≤ 1 := by
  rw [norm_sewingRule]
  exact inv_le_one_of_one_le₀ hw

theorem one_le_norm_sewingRule {w : ℂ} (hw : w ≠ 0) (hw1 : ‖w‖ ≤ 1) : 1 ≤ ‖sewingRule w‖ := by
  rw [norm_sewingRule]
  exact (one_le_inv₀ (norm_pos_iff.2 hw)).2 hw1

theorem mem_target_of_norm_le_one (c : BoundaryCoordinates X n) (i : Fin n) {w : ℂ}
    (hw : ‖w‖ ≤ 1) : w ∈ (c.coord i).target :=
  c.closedBall_subset i (mem_closedBall_zero_iff.2 hw)

theorem symm_mem_discCompl_iff (c : BoundaryCoordinates X n) (i : Fin n) {w : ℂ}
    (hw : w ∈ (c.coord i).target) : (c.coord i).symm w ∈ c.discCompl i ↔ 1 ≤ ‖w‖ := by
  rw [discCompl, mem_compl_iff, ← not_lt, not_iff_not]
  constructor
  · rintro ⟨v, hv, hvw⟩
    have hv' : v ∈ (c.coord i).target :=
      c.mem_target_of_norm_le_one i (mem_ball_zero_iff.1 hv).le
    rw [← (c.coord i).symm.injOn hv' hw hvw]
    exact mem_ball_zero_iff.1 hv
  · exact fun h => ⟨w, mem_ball_zero_iff.2 h, rfl⟩

theorem mem_discCompl_iff_of_mem_source (c : BoundaryCoordinates X n) (i : Fin n) {x : X}
    (hx : x ∈ (c.coord i).source) : x ∈ c.discCompl i ↔ 1 ≤ ‖c.coord i x‖ := by
  rw [← c.symm_mem_discCompl_iff i ((c.coord i).map_source hx), (c.coord i).left_inv hx]

theorem mem_source_of_notMem_discCompl (c : BoundaryCoordinates X n) (i : Fin n) {x : X}
    (hx : x ∉ c.discCompl i) : x ∈ (c.coord i).source := by
  rw [discCompl, mem_compl_iff, not_not] at hx
  obtain ⟨v, hv, rfl⟩ := hx
  exact (c.coord i).map_target (c.mem_target_of_norm_le_one i (mem_ball_zero_iff.1 hv).le)

theorem isClosed_discCompl (c : BoundaryCoordinates X n) (i : Fin n) :
    IsClosed (c.discCompl i) :=
  ((c.coord i).symm.isOpen_image_of_subset_source isOpen_ball fun _ hw =>
    c.mem_target_of_norm_le_one i (mem_ball_zero_iff.1 hw).le).isClosed_compl

/-- The closed coordinate disc `|w i| ≤ 1` at the `i`-th puncture is a closed subset of a
Hausdorff surface. -/
theorem isClosed_symm_image_closedBall [T2Space X] (c : BoundaryCoordinates X n) (i : Fin n) :
    IsClosed ((c.coord i).symm '' closedBall 0 1) :=
  ((isCompact_closedBall 0 1).image_of_continuousOn
    ((c.coord i).continuousOn_symm.mono (c.closedBall_subset i))).isClosed

/-- A point outside the coordinate chart at the `i`-th puncture is outside the closed coordinate
disc `|w i| ≤ 1`. -/
theorem notMem_symm_image_closedBall (c : BoundaryCoordinates X n) (i : Fin n) {x : X}
    (hx : x ∉ (c.coord i).source) : x ∉ (c.coord i).symm '' closedBall 0 1 := by
  rintro ⟨w, hw, rfl⟩
  exact hx ((c.coord i).map_target (c.closedBall_subset i hw))

theorem symm_one_mem_discCompl (c : BoundaryCoordinates X n) (i : Fin n) :
    (c.coord i).symm 1 ∈ c.discCompl i :=
  (c.symm_mem_discCompl_iff i (c.mem_target_of_norm_le_one i norm_one.le)).2 norm_one.ge

theorem boundaryParam_mem_discCompl (c : BoundaryCoordinates X n) (i : Fin n) (ζ : Circle) :
    c.boundaryParam i ζ ∈ c.discCompl i := by
  have h : ‖(ζ : ℂ)⁻¹‖ = 1 := by rw [norm_inv, Circle.norm_coe, inv_one]
  exact (c.symm_mem_discCompl_iff i (c.mem_target_of_norm_le_one i h.le)).2 h.ge

/-- The identification of the two boundary circles: the point of the circle `|w i| = 1` of `X`
with coordinate `w` is related to the point of the circle `|w' j| = 1` of `Y` with coordinate
`sewingRule w`. -/
def ConformalSewing.Rel (c : BoundaryCoordinates X n) (i : Fin n) (d : BoundaryCoordinates Y m)
    (j : Fin m) : c.discCompl i ⊕ d.discCompl j → c.discCompl i ⊕ d.discCompl j → Prop
  | .inl x, .inr y =>
    ∃ w : ℂ, ‖w‖ = 1 ∧ x.1 = (c.coord i).symm w ∧ y.1 = (d.coord j).symm (sewingRule w)
  | _, _ => False

/-- The points of the conformal sewing of `X` and `Y` along the `i`-th puncture of `c` and the
`j`-th puncture of `d`: the two surfaces with the open discs around these punctures removed, the
two boundary circles being identified by `ConformalSewing.Rel`. -/
def ConformalSewing (c : BoundaryCoordinates X n) (i : Fin n) (d : BoundaryCoordinates Y m)
    (j : Fin m) : Type _ :=
  Quot (ConformalSewing.Rel c i d j)

namespace ConformalSewing

variable {c : BoundaryCoordinates X n} {i : Fin n} {d : BoundaryCoordinates Y m} {j : Fin m}

/-- The sewn surface carries the quotient topology of the disjoint union of its two pieces. -/
instance : TopologicalSpace (ConformalSewing c i d j) :=
  inferInstanceAs (TopologicalSpace (Quot _))

/-- A point of `X` outside the removed disc, as a point of the sewn surface. -/
def inl (x : c.discCompl i) : ConformalSewing c i d j := Quot.mk _ (.inl x)

/-- A point of `Y` outside the removed disc, as a point of the sewn surface. -/
def inr (y : d.discCompl j) : ConformalSewing c i d j := Quot.mk _ (.inr y)

theorem continuous_inl : Continuous (inl : c.discCompl i → ConformalSewing c i d j) :=
  continuous_quot_mk.comp _root_.continuous_inl

theorem continuous_inr : Continuous (inr : d.discCompl j → ConformalSewing c i d j) :=
  continuous_quot_mk.comp _root_.continuous_inr

theorem rel_left_unique {a a' b : c.discCompl i ⊕ d.discCompl j}
    (h : Rel c i d j a b) (h' : Rel c i d j a' b) : a = a' := by
  rcases a with x | y <;> rcases a' with x' | y' <;> rcases b with x'' | y'' <;>
    try exact h.elim
  all_goals try exact h'.elim
  obtain ⟨w, hw, hx, hy⟩ := h
  obtain ⟨w', hw', hx', hy'⟩ := h'
  have h1 : sewingRule w = sewingRule w' :=
    (d.coord j).symm.injOn
      (d.mem_target_of_norm_le_one j (norm_sewingRule_of_norm_eq_one hw).le)
      (d.mem_target_of_norm_le_one j (norm_sewingRule_of_norm_eq_one hw').le) (hy.symm.trans hy')
  have h2 : w = w' := by rw [← sewingRule_sewingRule w, h1, sewingRule_sewingRule]
  exact congrArg Sum.inl (Subtype.ext (hx.trans (h2 ▸ hx'.symm)))

theorem rel_right_unique {a b b' : c.discCompl i ⊕ d.discCompl j}
    (h : Rel c i d j a b) (h' : Rel c i d j a b') : b = b' := by
  rcases a with x | y <;> rcases b with x' | y' <;> rcases b' with x'' | y'' <;>
    try exact h.elim
  all_goals try exact h'.elim
  obtain ⟨w, hw, hx, hy⟩ := h
  obtain ⟨w', hw', hx', hy'⟩ := h'
  have h2 : w = w' :=
    (c.coord i).symm.injOn (c.mem_target_of_norm_le_one i hw.le)
      (c.mem_target_of_norm_le_one i hw'.le) (hx.symm.trans hx')
  exact congrArg Sum.inr (Subtype.ext (hy.trans (h2 ▸ hy'.symm)))

theorem not_rel_comp {a b e : c.discCompl i ⊕ d.discCompl j}
    (h : Rel c i d j a b) (h' : Rel c i d j b e) : False := by
  rcases a with x | y <;> rcases b with x' | y' <;> first | exact h.elim | exact h'.elim

theorem mk_eq_mk_iff {a b : c.discCompl i ⊕ d.discCompl j} :
    (Quot.mk _ a : ConformalSewing c i d j) = Quot.mk _ b ↔
      a = b ∨ Rel c i d j a b ∨ Rel c i d j b a := by
  refine ⟨fun h => ?_, ?_⟩
  · have key : ∀ a b, Relation.EqvGen (Rel c i d j) a b →
        a = b ∨ Rel c i d j a b ∨ Rel c i d j b a := by
      intro a b hab
      induction hab with
      | rel a b h => exact Or.inr (Or.inl h)
      | refl a => exact Or.inl rfl
      | symm a b _ ih => exact ih.imp Eq.symm Or.symm
      | trans a b e _ _ ih₁ ih₂ =>
        rcases ih₁ with rfl | h₁ | h₁
        · exact ih₂
        · rcases ih₂ with rfl | h₂ | h₂
          · exact Or.inr (Or.inl h₁)
          · exact (not_rel_comp h₁ h₂).elim
          · exact Or.inl (rel_left_unique h₁ h₂)
        · rcases ih₂ with rfl | h₂ | h₂
          · exact Or.inr (Or.inr h₁)
          · exact Or.inl (rel_right_unique h₁ h₂)
          · exact (not_rel_comp h₂ h₁).elim
    exact key _ _ (Quot.eqvGen_exact h)
  · rintro (rfl | h | h)
    · rfl
    · exact Quot.sound h
    · exact (Quot.sound h).symm

theorem inl_eq_inr_iff {x : c.discCompl i} {y : d.discCompl j} :
    (inl x : ConformalSewing c i d j) = inr y ↔
      ∃ w : ℂ, ‖w‖ = 1 ∧ x.1 = (c.coord i).symm w ∧ y.1 = (d.coord j).symm (sewingRule w) := by
  refine mk_eq_mk_iff.trans ⟨?_, fun h => Or.inr (Or.inl h)⟩
  rintro (h | h | h)
  · exact (Sum.inl_ne_inr h).elim
  · exact h
  · exact h.elim

theorem inl_injective : Function.Injective (inl : c.discCompl i → ConformalSewing c i d j) := by
  intro x x' h
  rcases mk_eq_mk_iff.1 h with h | h | h
  · exact Sum.inl_injective h
  · exact h.elim
  · exact h.elim

theorem inr_injective : Function.Injective (inr : d.discCompl j → ConformalSewing c i d j) := by
  intro y y' h
  rcases mk_eq_mk_iff.1 h with h | h | h
  · exact Sum.inr_injective h
  · exact h.elim
  · exact h.elim

theorem rel_swap {a b : c.discCompl i ⊕ d.discCompl j} (h : Rel c i d j a b) :
    Rel d j c i b.swap a.swap := by
  rcases a with x | y <;> rcases b with x' | y' <;> try exact h.elim
  obtain ⟨w, hw, hx, hy⟩ := h
  exact ⟨sewingRule w, norm_sewingRule_of_norm_eq_one hw, hy,
    by rw [sewingRule_sewingRule]; exact hx⟩

/-- Sewing `X` to `Y` and sewing `Y` to `X` give the same space, the two pieces exchanged. -/
def swap : ConformalSewing c i d j ≃ₜ ConformalSewing d j c i where
  toFun := Quot.lift (fun a => Quot.mk _ a.swap) fun _ _ h => (Quot.sound (rel_swap h)).symm
  invFun := Quot.lift (fun a => Quot.mk _ a.swap) fun _ _ h => (Quot.sound (rel_swap h)).symm
  left_inv z := Quot.inductionOn z fun a => congrArg (Quot.mk _) a.swap_swap
  right_inv z := Quot.inductionOn z fun a => congrArg (Quot.mk _) a.swap_swap
  continuous_toFun := continuous_quot_lift _ (continuous_quot_mk.comp continuous_sum_swap)
  continuous_invFun := continuous_quot_lift _ (continuous_quot_mk.comp continuous_sum_swap)

theorem rel_elim {a b : c.discCompl i ⊕ d.discCompl j} (h : Rel c i d j a b) :
    Sum.elim (fun x : c.discCompl i => x.1)
        (fun y : d.discCompl j => (c.coord i).symm (sewingRule (d.coord j y.1))) a =
      Sum.elim (fun x : c.discCompl i => x.1)
        (fun y : d.discCompl j => (c.coord i).symm (sewingRule (d.coord j y.1))) b := by
  rcases a with x | y <;> rcases b with x' | y' <;> try exact h.elim
  obtain ⟨w, hw, hx, hy⟩ := h
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [hx, hy, (d.coord j).right_inv
    (d.mem_target_of_norm_le_one j (norm_sewingRule_of_norm_eq_one hw).le), sewingRule_sewingRule]

/-- The sewn surface read in `X`: a point of `X` is itself, and a point `y` of `Y` inside the
coordinate chart of `Y` is the point of `X` whose coordinate is `sewingRule` of that of `y`. -/
def toLeftFun : ConformalSewing c i d j → X :=
  Quot.lift (Sum.elim (fun x => x.1) fun y => (c.coord i).symm (sewingRule (d.coord j y.1)))
    fun _ _ h => rel_elim h

open Classical in
/-- The inverse of `toLeftFun`: a point of `X` outside the removed disc is itself, and a point of
the removed disc is the point of `Y` whose coordinate is `sewingRule` of its own, when that is a
point of the sewn surface (a point of the boundary circle of `Y` otherwise). -/
def toLeftInv (x : X) : ConformalSewing c i d j :=
  if hx : x ∈ c.discCompl i then inl ⟨x, hx⟩
  else if hy : (d.coord j).symm (sewingRule (c.coord i x)) ∈ d.discCompl j then inr ⟨_, hy⟩
  else inr ⟨_, d.symm_one_mem_discCompl j⟩

/-- The part of the sewn surface that `toLeftFun` reads faithfully: all of the piece of `X`, and
the points of the piece of `Y` inside the coordinate chart of `Y`. -/
def toLeftSource : Set (ConformalSewing c i d j) :=
  range inl ∪ inr '' {y | y.1 ∈ (d.coord j).source}

/-- The image of `toLeftSource` in `X`: all of `X` but the puncture and the points of the removed
disc whose coordinate `w` has `sewingRule w` outside the coordinate chart of `Y`. -/
def toLeftTarget (c : BoundaryCoordinates X n) (i : Fin n) (d : BoundaryCoordinates Y m)
    (j : Fin m) : Set X :=
  ((c.coord i).symm '' {w | w = 0 ∨ sewingRule w ∉ (d.coord j).target})ᶜ

theorem norm_lt_one_of_mem {w : ℂ} (hw : w = 0 ∨ sewingRule w ∉ (d.coord j).target) :
    ‖w‖ < 1 := by
  rcases hw with rfl | hw
  · simp
  · by_contra h
    exact hw (d.mem_target_of_norm_le_one j (norm_sewingRule_le_one (not_lt.1 h)))

theorem discCompl_subset_toLeftTarget : c.discCompl i ⊆ toLeftTarget c i d j := by
  rintro x hx ⟨w, hw, rfl⟩
  exact hx ⟨w, mem_ball_zero_iff.2 (norm_lt_one_of_mem hw), rfl⟩

theorem exists_of_mem_toLeftTarget {x : X} (hx : x ∈ toLeftTarget c i d j)
    (hx' : x ∉ c.discCompl i) :
    c.coord i x ≠ 0 ∧ ‖c.coord i x‖ < 1 ∧ sewingRule (c.coord i x) ∈ (d.coord j).target ∧
      (d.coord j).symm (sewingRule (c.coord i x)) ∈ d.discCompl j := by
  have hs := c.mem_source_of_notMem_discCompl i hx'
  have h1 : ‖c.coord i x‖ < 1 :=
    not_le.1 fun h => hx' ((c.mem_discCompl_iff_of_mem_source i hs).2 h)
  have h2 : ¬ (c.coord i x = 0 ∨ sewingRule (c.coord i x) ∉ (d.coord j).target) := fun h =>
    hx ⟨c.coord i x, h, (c.coord i).left_inv hs⟩
  rw [not_or, not_not] at h2
  exact ⟨h2.1, h1, h2.2, (d.symm_mem_discCompl_iff j h2.2).2 (one_le_norm_sewingRule h2.1 h1.le)⟩

theorem toLeftFun_mem_target {z : ConformalSewing c i d j} (hz : z ∈ toLeftSource) :
    toLeftFun z ∈ toLeftTarget c i d j := by
  rcases hz with ⟨x, rfl⟩ | ⟨y, hy, rfl⟩
  · exact discCompl_subset_toLeftTarget x.2
  · rintro ⟨w, hw, hwy⟩
    have hy1 : 1 ≤ ‖d.coord j y.1‖ := (d.mem_discCompl_iff_of_mem_source j hy).1 y.2
    have hw' : w = sewingRule (d.coord j y.1) :=
      (c.coord i).symm.injOn (c.mem_target_of_norm_le_one i (norm_lt_one_of_mem hw).le)
        (c.mem_target_of_norm_le_one i (norm_sewingRule_le_one hy1)) hwy
    rcases hw with rfl | hw
    · exact sewingRule_ne_zero (norm_pos_iff.1 (zero_lt_one.trans_le hy1)) hw'.symm
    · rw [hw', sewingRule_sewingRule] at hw
      exact hw ((d.coord j).map_source hy)

theorem toLeftInv_of_mem {x : X} (hx : x ∈ c.discCompl i) :
    (toLeftInv x : ConformalSewing c i d j) = inl ⟨x, hx⟩ :=
  dif_pos hx

theorem toLeftInv_of_notMem {x : X} (hx : x ∈ toLeftTarget c i d j) (hx' : x ∉ c.discCompl i) :
    (toLeftInv x : ConformalSewing c i d j) =
      inr ⟨_, (exists_of_mem_toLeftTarget hx hx').2.2.2⟩ := by
  rw [toLeftInv, dif_neg hx', dif_pos]

theorem toLeftInv_mem_source {x : X} (hx : x ∈ toLeftTarget c i d j) :
    (toLeftInv x : ConformalSewing c i d j) ∈ toLeftSource := by
  by_cases hx' : x ∈ c.discCompl i
  · rw [toLeftInv_of_mem hx']
    exact Or.inl ⟨_, rfl⟩
  · rw [toLeftInv_of_notMem hx hx']
    exact Or.inr ⟨_, (d.coord j).map_target (exists_of_mem_toLeftTarget hx hx').2.2.1, rfl⟩

theorem toLeftInv_toLeftFun {z : ConformalSewing c i d j} (hz : z ∈ toLeftSource) :
    toLeftInv (toLeftFun z) = z := by
  rcases hz with ⟨x, rfl⟩ | ⟨y, hy, rfl⟩
  · exact toLeftInv_of_mem x.2
  · have hy1 : 1 ≤ ‖d.coord j y.1‖ := (d.mem_discCompl_iff_of_mem_source j hy).1 y.2
    have ht : sewingRule (d.coord j y.1) ∈ (c.coord i).target :=
      c.mem_target_of_norm_le_one i (norm_sewingRule_le_one hy1)
    by_cases hx' : toLeftFun (inr y : ConformalSewing c i d j) ∈ c.discCompl i
    · rw [toLeftInv_of_mem hx']
      refine inl_eq_inr_iff.2 ⟨sewingRule (d.coord j y.1), ?_, rfl, ?_⟩
      · exact le_antisymm (norm_sewingRule_le_one hy1) ((c.symm_mem_discCompl_iff i ht).1 hx')
      · rw [sewingRule_sewingRule, (d.coord j).left_inv hy]
    · rw [toLeftInv_of_notMem (toLeftFun_mem_target (Or.inr ⟨y, hy, rfl⟩)) hx']
      refine congrArg inr (Subtype.ext ?_)
      show (d.coord j).symm (sewingRule (c.coord i
        ((c.coord i).symm (sewingRule (d.coord j y.1))))) = y.1
      rw [(c.coord i).right_inv ht, sewingRule_sewingRule, (d.coord j).left_inv hy]

theorem toLeftFun_toLeftInv {x : X} (hx : x ∈ toLeftTarget c i d j) :
    toLeftFun (toLeftInv x : ConformalSewing c i d j) = x := by
  by_cases hx' : x ∈ c.discCompl i
  · rw [toLeftInv_of_mem hx']
    rfl
  · rw [toLeftInv_of_notMem hx hx']
    obtain ⟨-, -, h3, -⟩ := exists_of_mem_toLeftTarget (d := d) (j := j) hx hx'
    show (c.coord i).symm (sewingRule (d.coord j
      ((d.coord j).symm (sewingRule (c.coord i x))))) = x
    rw [(d.coord j).right_inv h3, sewingRule_sewingRule,
      (c.coord i).left_inv (c.mem_source_of_notMem_discCompl i hx')]

theorem inr_mem_toLeftSource_iff {y : d.discCompl j} :
    (inr y : ConformalSewing c i d j) ∈ toLeftSource ↔ y.1 ∈ (d.coord j).source := by
  constructor
  · rintro (⟨x, hx⟩ | ⟨y', hy', h⟩)
    · obtain ⟨w, hw, -, hy⟩ := inl_eq_inr_iff.1 hx
      rw [hy]
      exact (d.coord j).map_target
        (d.mem_target_of_norm_le_one j (norm_sewingRule_of_norm_eq_one hw).le)
    · rwa [← inr_injective h]
  · exact fun h => Or.inr ⟨y, h, rfl⟩

theorem isOpen_toLeftSource : IsOpen (toLeftSource : Set (ConformalSewing c i d j)) := by
  refine isQuotientMap_quot_mk.isOpen_preimage.1 (isOpen_sum_iff.2 ⟨?_, ?_⟩)
  · convert isOpen_univ
    exact eq_univ_of_forall fun x => Or.inl ⟨x, rfl⟩
  · have h : Sum.inr ⁻¹' (Quot.mk (Rel c i d j) ⁻¹' toLeftSource) =
        Subtype.val ⁻¹' (d.coord j).source := by
      ext y
      exact inr_mem_toLeftSource_iff
    rw [h]
    exact (d.coord j).open_source.preimage continuous_subtype_val

theorem isOpen_toLeftTarget [T2Space X] : IsOpen (toLeftTarget c i d j) := by
  have hZ : IsClosed {w : ℂ | w = 0 ∨ sewingRule w ∉ (d.coord j).target} := by
    have h : {w : ℂ | w = 0 ∨ sewingRule w ∉ (d.coord j).target} =
        ({0}ᶜ ∩ sewingRule ⁻¹' (d.coord j).target)ᶜ := by
      ext w
      simp only [mem_compl_iff, mem_inter_iff, mem_singleton_iff, mem_preimage, not_and_or,
        not_not]
      rfl
    rw [h]
    exact (continuousOn_sewingRule.isOpen_inter_preimage isOpen_compl_singleton
      (d.coord j).open_target).isClosed_compl
  have hsub : {w : ℂ | w = 0 ∨ sewingRule w ∉ (d.coord j).target} ⊆ closedBall 0 1 := fun w hw =>
    mem_closedBall_zero_iff.2 (norm_lt_one_of_mem hw).le
  exact (((isCompact_closedBall 0 1).of_isClosed_subset hZ hsub).image_of_continuousOn
    ((c.coord i).continuousOn_symm.mono (hsub.trans (c.closedBall_subset i)))).isClosed.isOpen_compl

theorem continuousOn_toLeftFun :
    ContinuousOn (toLeftFun : ConformalSewing c i d j → X) toLeftSource := by
  refine (Topology.IsQuotientMap.continuousOn_isOpen_iff
    (f := Quot.mk (Rel c i d j)) isQuotientMap_quot_mk isOpen_toLeftSource).2
    ((isOpen_toLeftSource.preimage continuous_quot_mk).continuousOn_iff.2 ?_)
  rintro (x | y) ha
  · exact (Topology.IsOpenEmbedding.inl.continuousAt_iff
      (g := toLeftFun ∘ Quot.mk (Rel c i d j))).1 continuous_subtype_val.continuousAt
  · have hy : y.1 ∈ (d.coord j).source := inr_mem_toLeftSource_iff.1 ha
    have hy1 : 1 ≤ ‖d.coord j y.1‖ := (d.mem_discCompl_iff_of_mem_source j hy).1 y.2
    refine (Topology.IsOpenEmbedding.inr.continuousAt_iff
      (g := toLeftFun ∘ Quot.mk (Rel c i d j))).1 ?_
    have h1 : ContinuousAt (fun y : d.discCompl j => d.coord j y.1) y :=
      ((d.coord j).continuousAt hy).comp continuous_subtype_val.continuousAt
    have h2 : ContinuousAt sewingRule (d.coord j y.1) :=
      continuousOn_sewingRule.continuousAt
        (isOpen_compl_singleton.mem_nhds (norm_pos_iff.1 (zero_lt_one.trans_le hy1)))
    have h3 : ContinuousAt (c.coord i).symm (sewingRule (d.coord j y.1)) :=
      (c.coord i).symm.continuousAt (c.mem_target_of_norm_le_one i (norm_sewingRule_le_one hy1))
    exact ContinuousAt.comp (g := (c.coord i).symm ∘ sewingRule)
      (f := fun y : d.discCompl j => d.coord j y.1) (h3.comp h2) h1

theorem exists_of_mem_toLeftTarget_inter {x : X}
    (hx : x ∈ toLeftTarget c i d j ∩ (c.coord i).symm '' closedBall 0 1) :
    x ∈ (c.coord i).source ∧ c.coord i x ≠ 0 ∧ ‖c.coord i x‖ ≤ 1 ∧
      sewingRule (c.coord i x) ∈ (d.coord j).target ∧
        (d.coord j).symm (sewingRule (c.coord i x)) ∈ d.discCompl j := by
  obtain ⟨hxT, w, hw, rfl⟩ := hx
  have hwt : w ∈ (c.coord i).target := c.closedBall_subset i hw
  have h2 : ¬ (w = 0 ∨ sewingRule w ∉ (d.coord j).target) := fun h => hxT ⟨w, h, rfl⟩
  rw [not_or, not_not] at h2
  rw [(c.coord i).right_inv hwt]
  exact ⟨(c.coord i).map_target hwt, h2.1, mem_closedBall_zero_iff.1 hw, h2.2,
    (d.symm_mem_discCompl_iff j h2.2).2
      (one_le_norm_sewingRule h2.1 (mem_closedBall_zero_iff.1 hw))⟩

theorem toLeftInv_of_mem_inter {x : X}
    (hx : x ∈ toLeftTarget c i d j ∩ (c.coord i).symm '' closedBall 0 1) :
    (toLeftInv x : ConformalSewing c i d j) =
      inr ⟨_, (exists_of_mem_toLeftTarget_inter hx).2.2.2.2⟩ := by
  obtain ⟨hs, -, h1, -, -⟩ := exists_of_mem_toLeftTarget_inter hx
  by_cases hx' : x ∈ c.discCompl i
  · rw [toLeftInv_of_mem hx']
    exact inl_eq_inr_iff.2 ⟨c.coord i x,
      le_antisymm h1 ((c.mem_discCompl_iff_of_mem_source i hs).1 hx'),
      ((c.coord i).left_inv hs).symm, rfl⟩
  · exact toLeftInv_of_notMem hx.1 hx'

theorem continuousOn_toLeftInv [T2Space X] :
    ContinuousOn (toLeftInv : X → ConformalSewing c i d j) (toLeftTarget c i d j) := by
  have hK : IsClosed ((c.coord i).symm '' closedBall 0 1) :=
    ((isCompact_closedBall 0 1).image_of_continuousOn
      ((c.coord i).continuousOn_symm.mono (c.closedBall_subset i))).isClosed
  have h₁ : ContinuousOn (toLeftInv : X → ConformalSewing c i d j) (c.discCompl i) :=
    continuousOn_iff_continuous_domRestrict.2
      (continuous_inl.congr fun x => (toLeftInv_of_mem x.2).symm)
  have h₂ : ContinuousOn (toLeftInv : X → ConformalSewing c i d j)
      (toLeftTarget c i d j ∩ (c.coord i).symm '' closedBall 0 1) := by
    have hg : ContinuousOn (fun x => (d.coord j).symm (sewingRule (c.coord i x)))
        (toLeftTarget c i d j ∩ (c.coord i).symm '' closedBall 0 1) := by
      refine (d.coord j).continuousOn_symm.comp (continuousOn_sewingRule.comp
        ((c.coord i).continuousOn.mono fun x hx => (exists_of_mem_toLeftTarget_inter hx).1)
        fun x hx => (exists_of_mem_toLeftTarget_inter hx).2.1)
        fun x hx => (exists_of_mem_toLeftTarget_inter hx).2.2.2.1
    refine continuousOn_iff_continuous_domRestrict.2 ((continuous_inr.comp
      ((continuousOn_iff_continuous_domRestrict.1 hg).subtype_mk fun x =>
        (exists_of_mem_toLeftTarget_inter x.2).2.2.2.2)).congr fun x => ?_)
    exact (toLeftInv_of_mem_inter x.2).symm
  have hsub : toLeftTarget c i d j ⊆
      c.discCompl i ∪ (toLeftTarget c i d j ∩ (c.coord i).symm '' closedBall 0 1) := by
    intro x hx
    by_cases h : x ∈ c.discCompl i
    · exact Or.inl h
    · rw [discCompl, mem_compl_iff, not_not] at h
      exact Or.inr ⟨hx, image_mono ball_subset_closedBall h⟩
  intro x hx
  refine ContinuousWithinAt.mono (ContinuousWithinAt.union ?_ ?_) hsub
  · by_cases h : x ∈ c.discCompl i
    · exact h₁ x h
    · exact continuousWithinAt_of_notMem_closure (by rwa [(c.isClosed_discCompl i).closure_eq])
  · by_cases h : x ∈ (c.coord i).symm '' closedBall 0 1
    · exact h₂ x ⟨hx, h⟩
    · exact continuousWithinAt_of_notMem_closure fun h' =>
        h (closure_minimal inter_subset_right hK h')

/-- The sewn surface around the piece of `X`, as an open part of `X`: the partial homeomorphism
`toLeftFun` from `toLeftSource` onto `toLeftTarget`.  It extends the inclusion of the piece of `X`
across the seam. -/
def toLeft [T2Space X] : OpenPartialHomeomorph (ConformalSewing c i d j) X where
  toFun := toLeftFun
  invFun := toLeftInv
  source := toLeftSource
  target := toLeftTarget c i d j
  map_source' _ := toLeftFun_mem_target
  map_target' _ := toLeftInv_mem_source
  left_inv' _ := toLeftInv_toLeftFun
  right_inv' _ := toLeftFun_toLeftInv
  open_source := isOpen_toLeftSource
  open_target := isOpen_toLeftTarget
  continuousOn_toFun := continuousOn_toLeftFun
  continuousOn_invFun := continuousOn_toLeftInv

/-- The sewn surface around the piece of `Y`, as an open part of `Y`. -/
def toRight [T2Space Y] : OpenPartialHomeomorph (ConformalSewing c i d j) Y :=
  swap.toOpenPartialHomeomorph ≫ₕ toLeft

theorem toLeft_apply_inl [T2Space X] (x : c.discCompl i) :
    (toLeft : OpenPartialHomeomorph (ConformalSewing c i d j) X) (inl x) = x.1 :=
  rfl

theorem toLeft_apply_inr [T2Space X] (y : d.discCompl j) :
    (toLeft : OpenPartialHomeomorph (ConformalSewing c i d j) X) (inr y) =
      (c.coord i).symm (sewingRule (d.coord j y.1)) :=
  rfl

theorem toRight_apply_inl [T2Space Y] (x : c.discCompl i) :
    (toRight : OpenPartialHomeomorph (ConformalSewing c i d j) Y) (inl x) =
      (d.coord j).symm (sewingRule (c.coord i x.1)) :=
  rfl

theorem toRight_apply_inr [T2Space Y] (y : d.discCompl j) :
    (toRight : OpenPartialHomeomorph (ConformalSewing c i d j) Y) (inr y) = y.1 :=
  rfl

theorem toLeft_source_union_toRight_source [T2Space X] [T2Space Y] :
    (toLeft : OpenPartialHomeomorph (ConformalSewing c i d j) X).source ∪
      (toRight : OpenPartialHomeomorph (ConformalSewing c i d j) Y).source = univ := by
  refine eq_univ_of_forall fun z => Quot.inductionOn z ?_
  rintro (x | y)
  · exact Or.inl (Or.inl ⟨x, rfl⟩)
  · exact Or.inr ⟨mem_univ _, Or.inl ⟨y, rfl⟩⟩

open Classical in
/-- The charts of the sewn surface: those of `X`, read through `toLeft`, and those of `Y`, read
through `toRight`; both maps are defined on a neighbourhood of the seam, where they differ by
`z' = 1 / z`. -/
instance sewnCharts [RiemannSurface X] [RiemannSurface Y] :
    ChartedSpace ℂ (ConformalSewing c i d j) where
  atlas := (fun e => toLeft ≫ₕ e) '' atlas ℂ X ∪ (fun e => toRight ≫ₕ e) '' atlas ℂ Y
  chartAt z :=
    if z ∈ (toLeft : OpenPartialHomeomorph (ConformalSewing c i d j) X).source then
      toLeft ≫ₕ chartAt ℂ (toLeft z)
    else toRight ≫ₕ chartAt ℂ (toRight z)
  mem_chart_source z := by
    by_cases h : z ∈ (toLeft : OpenPartialHomeomorph (ConformalSewing c i d j) X).source
    · rw [if_pos h, OpenPartialHomeomorph.trans_source]
      exact ⟨h, mem_chart_source ℂ (toLeft z)⟩
    · rw [if_neg h, OpenPartialHomeomorph.trans_source]
      have hz : z ∈ (toLeft : OpenPartialHomeomorph (ConformalSewing c i d j) X).source ∪
          (toRight : OpenPartialHomeomorph (ConformalSewing c i d j) Y).source := by
        rw [toLeft_source_union_toRight_source]
        exact mem_univ z
      exact ⟨hz.resolve_left h, mem_chart_source ℂ (toRight z)⟩
  chart_mem_atlas z := by
    by_cases h : z ∈ (toLeft : OpenPartialHomeomorph (ConformalSewing c i d j) X).source
    · rw [if_pos h]
      exact Or.inl ⟨chartAt ℂ (toLeft z), chart_mem_atlas ℂ _, rfl⟩
    · rw [if_neg h]
      exact Or.inr ⟨chartAt ℂ (toRight z), chart_mem_atlas ℂ _, rfl⟩

section Charts

variable {M N Z : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [TopologicalSpace N]
  [ChartedSpace ℂ N] [TopologicalSpace Z]

/-- The change between two charts of the maximal atlas of an analytic manifold modelled on `ℂ`
is analytic on its source. -/
private theorem contDiffOn_symm_trans [IsManifold 𝓘(ℂ) ω M] {e e' : OpenPartialHomeomorph M ℂ}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω M) (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω M) :
    ContDiffOn ℂ ω (e.symm ≫ₕ e') (e.symm ≫ₕ e').source := by
  have h := IsManifold.compatible_of_mem_maximalAtlas he he'
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at h
  simpa [contDiffPregroupoid] using h.1

/-- Two charts of `M` read through the same partial homeomorphism `P` into `M` change
analytically. -/
private theorem contDiffOn_same [IsManifold 𝓘(ℂ) ω M] (P : OpenPartialHomeomorph Z M)
    {e₁ e₂ : OpenPartialHomeomorph M ℂ} (he₁ : e₁ ∈ atlas ℂ M) (he₂ : e₂ ∈ atlas ℂ M) :
    ContDiffOn ℂ ω ((P ≫ₕ e₁).symm ≫ₕ (P ≫ₕ e₂)) ((P ≫ₕ e₁).symm ≫ₕ (P ≫ₕ e₂)).source := by
  have h := contDiffOn_symm_trans (IsManifold.subset_maximalAtlas he₁)
    (IsManifold.subset_maximalAtlas he₂)
  refine (h.mono ?_).congr ?_
  · intro u hu
    simp only [mfld_simps] at hu ⊢
    obtain ⟨⟨hu1, hu2⟩, -, hu4⟩ := hu
    rw [P.right_inv hu2] at hu4
    exact ⟨hu1, hu4⟩
  · intro u hu
    simp only [mfld_simps] at hu ⊢
    rw [P.right_inv hu.1.2]

/-- A chart of `M` read through `P` and a chart of `N` read through `Q` change analytically, when
on the overlap of their sources `Q` is `P` followed by a coordinate `a` of `M`, the sewing rule
and the inverse of a coordinate `b` of `N`. -/
private theorem contDiffOn_cross [IsManifold 𝓘(ℂ) ω M] [IsManifold 𝓘(ℂ) ω N]
    (P : OpenPartialHomeomorph Z M) (Q : OpenPartialHomeomorph Z N)
    {a : OpenPartialHomeomorph M ℂ} {b : OpenPartialHomeomorph N ℂ}
    (ha : a ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω M) (hb : b ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω N)
    (hPQ : ∀ z ∈ P.source ∩ Q.source, P z ∈ a.source ∧ a (P z) ≠ 0 ∧
      sewingRule (a (P z)) ∈ b.target ∧ Q z = b.symm (sewingRule (a (P z))))
    {e₁ : OpenPartialHomeomorph M ℂ} {e₂ : OpenPartialHomeomorph N ℂ} (he₁ : e₁ ∈ atlas ℂ M)
    (he₂ : e₂ ∈ atlas ℂ N) :
    ContDiffOn ℂ ω ((P ≫ₕ e₁).symm ≫ₕ (Q ≫ₕ e₂)) ((P ≫ₕ e₁).symm ≫ₕ (Q ≫ₕ e₂)).source := by
  have h₁ := contDiffOn_symm_trans (IsManifold.subset_maximalAtlas he₁) ha
  have h₂ := contDiffOn_symm_trans hb (IsManifold.subset_maximalAtlas he₂)
  have key : ∀ u ∈ ((P ≫ₕ e₁).symm ≫ₕ (Q ≫ₕ e₂)).source,
      u ∈ (e₁.symm ≫ₕ a).source ∧ (e₁.symm ≫ₕ a) u ≠ 0 ∧
        sewingRule ((e₁.symm ≫ₕ a) u) ∈ (b.symm ≫ₕ e₂).source ∧
          ((P ≫ₕ e₁).symm ≫ₕ (Q ≫ₕ e₂)) u = (b.symm ≫ₕ e₂) (sewingRule ((e₁.symm ≫ₕ a) u)) := by
    intro u hu
    simp only [mfld_simps] at hu ⊢
    obtain ⟨⟨hu1, hu2⟩, hu3, hu4⟩ := hu
    obtain ⟨k1, k2, k3, k4⟩ := hPQ (P.symm (e₁.symm u)) ⟨P.map_target hu2, hu3⟩
    rw [P.right_inv hu2] at k1 k2 k3 k4
    rw [k4] at hu4
    exact ⟨⟨hu1, k1⟩, k2, ⟨k3, hu4⟩, by rw [k4]⟩
  have hcomp : ContDiffOn ℂ ω ((b.symm ≫ₕ e₂) ∘ sewingRule ∘ (e₁.symm ≫ₕ a))
      ((P ≫ₕ e₁).symm ≫ₕ (Q ≫ₕ e₂)).source :=
    h₂.comp (contDiffOn_sewingRule.comp (h₁.mono fun u hu => (key u hu).1)
      fun u hu => (key u hu).2.1) fun u hu => (key u hu).2.2.1
  exact hcomp.congr fun u hu => (key u hu).2.2.2

end Charts

variable (c i d j)

variable {c i d j} in
/-- On the overlap of the two sides of the sewn surface, the reading in `Y` is the reading in `X`
followed by the coordinate of the puncture of `X`, the sewing rule `w ↦ 1 / w` and the inverse of
the coordinate of the puncture of `Y`. -/
theorem toRight_eq_symm_inv_coord [T2Space X] [T2Space Y] {z : ConformalSewing c i d j}
    (hz : z ∈ (toLeft : OpenPartialHomeomorph (ConformalSewing c i d j) X).source ∩
      (toRight : OpenPartialHomeomorph (ConformalSewing c i d j) Y).source) :
    toLeft z ∈ (c.coord i).source ∧ c.coord i (toLeft z) ≠ 0 ∧
      sewingRule (c.coord i (toLeft z)) ∈ (d.coord j).target ∧
        toRight z = (d.coord j).symm (sewingRule (c.coord i (toLeft z))) := by
  revert hz
  refine Quot.inductionOn z ?_
  rintro (x | y) hz
  · have hx : x.1 ∈ (c.coord i).source :=
      inr_mem_toLeftSource_iff.1 (show (inr x : ConformalSewing d j c i) ∈ toLeftSource from hz.2.2)
    have h1 : 1 ≤ ‖c.coord i x.1‖ := (c.mem_discCompl_iff_of_mem_source i hx).1 x.2
    exact ⟨hx, norm_pos_iff.1 (zero_lt_one.trans_le h1),
      d.mem_target_of_norm_le_one j (norm_sewingRule_le_one h1), rfl⟩
  · have hy : y.1 ∈ (d.coord j).source :=
      inr_mem_toLeftSource_iff.1 (show (inr y : ConformalSewing c i d j) ∈ toLeftSource from hz.1)
    have h1 : 1 ≤ ‖d.coord j y.1‖ := (d.mem_discCompl_iff_of_mem_source j hy).1 y.2
    have ht : sewingRule (d.coord j y.1) ∈ (c.coord i).target :=
      c.mem_target_of_norm_le_one i (norm_sewingRule_le_one h1)
    change (c.coord i).symm (sewingRule (d.coord j y.1)) ∈ (c.coord i).source ∧
      c.coord i ((c.coord i).symm (sewingRule (d.coord j y.1))) ≠ 0 ∧
      sewingRule (c.coord i ((c.coord i).symm (sewingRule (d.coord j y.1)))) ∈
        (d.coord j).target ∧
      y.1 = (d.coord j).symm
        (sewingRule (c.coord i ((c.coord i).symm (sewingRule (d.coord j y.1)))))
    rw [(c.coord i).right_inv ht, sewingRule_sewingRule, (d.coord j).left_inv hy]
    exact ⟨(c.coord i).map_target ht,
      sewingRule_ne_zero (norm_pos_iff.1 (zero_lt_one.trans_le h1)),
      (d.coord j).map_source hy, rfl⟩

variable {c i d j} in
/-- On the overlap of the two sides of the sewn surface, the reading in `X` is the reading in `Y`
followed by the coordinate of the puncture of `Y`, the sewing rule `w ↦ 1 / w` and the inverse of
the coordinate of the puncture of `X`. -/
theorem toLeft_eq_symm_inv_coord [T2Space X] [T2Space Y] {z : ConformalSewing c i d j}
    (hz : z ∈ (toLeft : OpenPartialHomeomorph (ConformalSewing c i d j) X).source ∩
      (toRight : OpenPartialHomeomorph (ConformalSewing c i d j) Y).source) :
    toRight z ∈ (d.coord j).source ∧ d.coord j (toRight z) ≠ 0 ∧
      sewingRule (d.coord j (toRight z)) ∈ (c.coord i).target ∧
        toLeft z = (c.coord i).symm (sewingRule (d.coord j (toRight z))) := by
  obtain ⟨h1, h2, h3, h4⟩ := toRight_eq_symm_inv_coord hz
  rw [h4, (d.coord j).right_inv h3, sewingRule_sewingRule]
  exact ⟨(d.coord j).map_target h3, sewingRule_ne_zero h2, (c.coord i).map_source h1,
    ((c.coord i).left_inv h1).symm⟩

/-- The changes of charts of the sewn surface are holomorphic. -/
theorem isManifold [RiemannSurface X] [RiemannSurface Y] :
    IsManifold 𝓘(ℂ) ω (ConformalSewing c i d j) := by
  refine isManifold_of_contDiffOn 𝓘(ℂ) ω _ fun e e' he he' => ?_
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
    Function.id_comp, range_id, preimage_id, inter_univ]
  rcases he with ⟨e₁, he₁, rfl⟩ | ⟨e₁, he₁, rfl⟩ <;>
    rcases he' with ⟨e₂, he₂, rfl⟩ | ⟨e₂, he₂, rfl⟩
  · exact contDiffOn_same toLeft he₁ he₂
  · exact contDiffOn_cross toLeft toRight (c.coord_mem i) (d.coord_mem j)
      (fun z hz => toRight_eq_symm_inv_coord hz) he₁ he₂
  · exact contDiffOn_cross toRight toLeft (d.coord_mem j) (c.coord_mem i)
      (fun z hz => toLeft_eq_symm_inv_coord ⟨hz.2, hz.1⟩) he₁ he₂
  · exact contDiffOn_same toRight he₁ he₂

variable {c i d j} in
/-- A point of the piece of `X` that is glued to a point of the piece of `Y` lies on the boundary
circle, hence in the closed coordinate disc `|w i| ≤ 1`. -/
theorem mem_symm_image_closedBall_of_inl_eq_inr {x : c.discCompl i} {y : d.discCompl j}
    (h : (inl x : ConformalSewing c i d j) = inr y) :
    x.1 ∈ (c.coord i).symm '' closedBall 0 1 := by
  obtain ⟨w, hw, hx, -⟩ := inl_eq_inr_iff.1 h
  exact ⟨w, mem_closedBall_zero_iff.2 hw.le, hx.symm⟩

/-- The part of the piece of `X` off the closed coordinate disc `|w i| ≤ 1` is open in the sewn
surface: it does not meet the seam. -/
theorem isOpen_image_inl_compl [T2Space X] :
    IsOpen ((inl : c.discCompl i → ConformalSewing c i d j) ''
      {x | x.1 ∉ (c.coord i).symm '' closedBall 0 1}) := by
  refine isQuotientMap_quot_mk.isOpen_preimage.1 (isOpen_sum_iff.2 ⟨?_, ?_⟩)
  · convert (c.isClosed_symm_image_closedBall i).isOpen_compl.preimage continuous_subtype_val
      using 1
    ext x
    constructor
    · rintro ⟨x', hx', h⟩
      rw [← inl_injective h]
      exact hx'
    · exact fun hx => ⟨x, hx, rfl⟩
  · convert isOpen_empty
    refine eq_empty_of_forall_notMem fun y hy => ?_
    obtain ⟨x, hx, h⟩ := hy
    exact hx (mem_symm_image_closedBall_of_inl_eq_inr h)

/-- A point of the piece of `X` outside the coordinate chart at its puncture and a point of the
piece of `Y` outside the coordinate chart at its puncture have disjoint open neighbourhoods in the
sewn surface. -/
theorem exists_isOpen_disjoint_inl_inr [T2Space X] [T2Space Y] {x : c.discCompl i}
    {y : d.discCompl j} (hx : x.1 ∉ (c.coord i).source) (hy : y.1 ∉ (d.coord j).source) :
    ∃ u v : Set (ConformalSewing c i d j),
      IsOpen u ∧ IsOpen v ∧ inl x ∈ u ∧ inr y ∈ v ∧ Disjoint u v := by
  refine ⟨inl '' {x | x.1 ∉ (c.coord i).symm '' closedBall 0 1},
    swap ⁻¹' ((inl : d.discCompl j → ConformalSewing d j c i) ''
      {y | y.1 ∉ (d.coord j).symm '' closedBall 0 1}),
    isOpen_image_inl_compl c i d j, (isOpen_image_inl_compl d j c i).preimage swap.continuous,
    ⟨x, c.notMem_symm_image_closedBall i hx, rfl⟩,
    ⟨y, d.notMem_symm_image_closedBall j hy, rfl⟩, ?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨x', -, rfl⟩ ⟨y', hy', h⟩
  exact hy' (mem_symm_image_closedBall_of_inl_eq_inr (c := d) (i := j) (d := c) (j := i) h)

variable {c i d j} in
/-- A point of the sewn surface off the domain of `toLeft` is a point of the piece of `Y` outside
the coordinate chart at the puncture of `Y`. -/
theorem exists_eq_inr_of_notMem_toLeft_source [T2Space X] {z : ConformalSewing c i d j}
    (hz : z ∉ (toLeft : OpenPartialHomeomorph (ConformalSewing c i d j) X).source) :
    ∃ y : d.discCompl j, z = inr y ∧ y.1 ∉ (d.coord j).source := by
  induction z using Quot.inductionOn with
  | _ a =>
    rcases a with x | y
    · exact absurd (Or.inl ⟨x, rfl⟩) hz
    · exact ⟨y, rfl, fun hy => hz (inr_mem_toLeftSource_iff.2 hy)⟩

variable {c i d j} in
/-- A point of the sewn surface off the domain of `toRight` is a point of the piece of `X` outside
the coordinate chart at the puncture of `X`. -/
theorem exists_eq_inl_of_notMem_toRight_source [T2Space Y] {z : ConformalSewing c i d j}
    (hz : z ∉ (toRight : OpenPartialHomeomorph (ConformalSewing c i d j) Y).source) :
    ∃ x : c.discCompl i, z = inl x ∧ x.1 ∉ (c.coord i).source := by
  induction z using Quot.inductionOn with
  | _ a =>
    rcases a with x | y
    · exact ⟨x, rfl, fun hx => hz ⟨mem_univ _, Or.inr ⟨x, hx, rfl⟩⟩⟩
    · exact absurd ⟨mem_univ _, Or.inl ⟨y, rfl⟩⟩ hz

/-- Two distinct points in the domain of an open partial homeomorphism to a Hausdorff space have
disjoint open neighbourhoods. -/
private theorem exists_isOpen_disjoint_of_mem_source {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] [T2Space β] (e : OpenPartialHomeomorph α β) {x y : α}
    (hx : x ∈ e.source) (hy : y ∈ e.source) (hxy : x ≠ y) :
    ∃ u v : Set α, IsOpen u ∧ IsOpen v ∧ x ∈ u ∧ y ∈ v ∧ Disjoint u v := by
  obtain ⟨u, v, hu, hv, hxu, hyv, huv⟩ := t2_separation fun h => hxy (e.injOn hx hy h)
  exact ⟨e.source ∩ e ⁻¹' u, e.source ∩ e ⁻¹' v, e.isOpen_inter_preimage hu,
    e.isOpen_inter_preimage hv, ⟨hx, hxu⟩, ⟨hy, hyv⟩,
    (huv.preimage e).mono inter_subset_right inter_subset_right⟩

/-- Two distinct points of the sewn surface have disjoint neighbourhoods. -/
theorem t2Space [T2Space X] [T2Space Y] : T2Space (ConformalSewing c i d j) := by
  refine ⟨fun z z' hne => ?_⟩
  by_cases hL : z ∈ (toLeft : OpenPartialHomeomorph (ConformalSewing c i d j) X).source ∧
      z' ∈ (toLeft : OpenPartialHomeomorph (ConformalSewing c i d j) X).source
  · exact exists_isOpen_disjoint_of_mem_source toLeft hL.1 hL.2 hne
  by_cases hR : z ∈ (toRight : OpenPartialHomeomorph (ConformalSewing c i d j) Y).source ∧
      z' ∈ (toRight : OpenPartialHomeomorph (ConformalSewing c i d j) Y).source
  · exact exists_isOpen_disjoint_of_mem_source toRight hR.1 hR.2 hne
  by_cases hz : z ∈ (toLeft : OpenPartialHomeomorph (ConformalSewing c i d j) X).source
  · obtain ⟨y, rfl, hy⟩ := exists_eq_inr_of_notMem_toLeft_source fun h => hL ⟨hz, h⟩
    obtain ⟨x, rfl, hx⟩ := exists_eq_inl_of_notMem_toRight_source
      fun h => hR ⟨h, mem_univ _, Or.inl ⟨y, rfl⟩⟩
    exact exists_isOpen_disjoint_inl_inr c i d j hx hy
  · obtain ⟨y, rfl, hy⟩ := exists_eq_inr_of_notMem_toLeft_source hz
    obtain ⟨x, rfl, hx⟩ := exists_eq_inl_of_notMem_toRight_source
      fun h => hR ⟨⟨mem_univ _, Or.inl ⟨y, rfl⟩⟩, h⟩
    obtain ⟨u, v, hu, hv, hxu, hyv, huv⟩ := exists_isOpen_disjoint_inl_inr c i d j hx hy
    exact ⟨v, u, hv, hu, hyv, hxu, huv.symm⟩


/-- The conformal sewing of the Riemann surfaces `X` and `Y` along the `i`-th puncture of `c` and
the `j`-th puncture of `d`, as a Riemann surface: the space `ConformalSewing c i d j`, obtained
from `X` minus the disc `|z| > 1` around the first puncture and `Y` minus the disc `|z'| > 1`
around the second by gluing the boundary circles `|z| = 1` and `|z'| = 1` through `z z' = 1`, with
the complex structure `sewnCharts` made of the charts of the two pieces, which makes it a
Hausdorff complex manifold of dimension one.

See more: standard textbooks
Convention: a puncture with its coordinate is an index of `BoundaryCoordinates`, which stores `w = 1 / z`; punctures of `c` and `d` other than the two sewn ones stay points of the surface. -/
def sewnSurface [RiemannSurface X] [RiemannSurface Y] :
    {C : ChartedSpace ℂ (ConformalSewing c i d j) //
      @RiemannSurface (ConformalSewing c i d j) _ C} :=
  ⟨sewnCharts, { toIsManifold := isManifold c i d j, toT2Space := t2Space c i d j }⟩

end ConformalSewing

end BoundaryCoordinates
