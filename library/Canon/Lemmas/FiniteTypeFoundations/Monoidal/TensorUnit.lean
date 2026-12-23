/-
The cube is a unit for the sum along the side.
-/
import Canon.Lemmas.FiniteTypeFoundations.Examples.CubeCobordism
import Canon.Lemmas.FiniteTypeFoundations.Monoidal.TensorAssoc
import Canon.Lemmas.FiniteTypeFoundations.Topology.AbsorbProduct

/-!
# The cube is a unit for the sum along the side

A cube attached along the right face of the side of a cobordism is a product attached along a
square in the boundary, and is absorbed in a band next to the face.  The band lies off the
handles, so on the boundary only a horizontal move off the handles is left.

## Main results

* `FiniteTypeFoundations.Cobordism.IsTensor.mk_eq_of_cube_right`.
* `FiniteTypeFoundations.CobordismClass.tensor_cube`, `LagrangianClass.tensor_cube`.
-/

open Set Topology TopManifold
open scoped unitInterval

noncomputable section

namespace FiniteTypeFoundations

variable {g f : ℕ}

namespace TensorUnit

/-- The first coordinate of the points of `F_n` with stretched coordinate `n + 11/24`: beyond it
there are no handles. -/
def bandEnd (n : ℕ) : ℝ :=
  2 * ((n : ℝ) + 11 / 24) / ((n : ℝ) + 1) - 1

theorem bandEnd_mem (n : ℕ) : -1 ≤ bandEnd n ∧ bandEnd n < 1 := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  constructor
  · have : 0 ≤ 2 * ((n : ℝ) + 11 / 24) / ((n : ℝ) + 1) := by positivity
    unfold bandEnd; linarith
  · rw [bandEnd, sub_lt_iff_lt_add, div_lt_iff₀ (by positivity)]
    linarith

theorem stretched_of_bandEnd_le {n : ℕ} {X : ℝ} (h : bandEnd n ≤ X) :
    (n : ℝ) + 11 / 24 ≤ ((n : ℝ) + 1) / 2 * (X + 1) := by
  rw [bandEnd, sub_le_iff_le_add, div_le_iff₀ (by positivity)] at h
  linarith

theorem offHandles_of_bandEnd_le {n : ℕ} {X : ℝ} (h : bandEnd n ≤ X) : OffHandles n X := fun j => by
  have : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
  exact lt_of_lt_of_le (by linarith [stretched_of_bandEnd_le h]) (le_abs_self _)

/-- The band of `F_n` is flat. -/
theorem apply_two_of_bandEnd_lt {n : ℕ} {q : standardSurface n} (h : bandEnd n < (q : Space) 0) :
    (q : Space) 2 = 0 := by
  rcases q.2.2.2.2 with ⟨h0, -⟩ | ⟨i, hi⟩
  · exact h0
  · exact absurd (abs_handleCoord_le hi.le) (offHandles_of_bandEnd_le h.le i).not_ge

theorem band_mem {n : ℕ} {X Y : ℝ} (h : bandEnd n ≤ X) (hX : X ≤ 1) (hY : |Y| ≤ 1) :
    (!₂[X, Y, 0] : Space) ∈ standardSurface n := by
  refine ⟨abs_le.2 ⟨(bandEnd_mem n).1.trans h, hX⟩, hY, le_rfl, Or.inl ⟨rfl, fun i => ?_⟩⟩
  by_contra hc
  exact (offHandles_of_bandEnd_le h i).not_ge
    (abs_handleCoord_le (q := (!₂[X, Y, 0] : Space)) (not_le.1 hc).le)

/-- The left end of the band at height `z`. -/
def bandStart (g f : ℕ) (z : ℝ) : ℝ :=
  (1 + z) / 2 * bandEnd g + (1 - z) / 2 * bandEnd f

@[fun_prop]
theorem continuous_bandStart (g f : ℕ) : Continuous (bandStart g f) := by
  unfold bandStart; fun_prop

theorem bandStart_one (g f : ℕ) : bandStart g f 1 = bandEnd g := by simp [bandStart]

theorem bandStart_neg_one (g f : ℕ) : bandStart g f (-1) = bandEnd f := by simp [bandStart]

theorem bandStart_mem {z : ℝ} (hz : |z| ≤ 1) : -1 ≤ bandStart g f z ∧ bandStart g f z < 1 := by
  obtain ⟨z0, z1⟩ := abs_le.1 hz
  obtain ⟨g0, g1⟩ := bandEnd_mem g
  obtain ⟨f0, f1⟩ := bandEnd_mem f
  unfold bandStart
  constructor
  · nlinarith
  · rcases le_total 0 z with h | h <;> nlinarith

theorem neg_one_lt_bandStart {z : ℝ} (hz : |z| ≤ 1) : -1 < bandStart g f z := by
  have key : ∀ n : ℕ, -1 < bandEnd n := fun n => by
    have : 0 < 2 * ((n : ℝ) + 11 / 24) / ((n : ℝ) + 1) := by positivity
    unfold bandEnd; linarith
  obtain ⟨z0, z1⟩ := abs_le.1 hz
  have := key g
  have := key f
  unfold bandStart
  rcases le_total 0 z with h | h <;> nlinarith

theorem band_mem_modelSurface {x y z : ℝ} (hz : |z| ≤ 1) (hy : |y| ≤ 1)
    (hx : bandStart g f z ≤ x) (hx1 : x ≤ 1) (h : x = 1 ∨ |y| = 1 ∨ |z| = 1) :
    (!₂[x, y, z] : Space) ∈ modelSurface g f := by
  have hxa : |x| ≤ 1 := abs_le.2 ⟨(bandStart_mem hz).1.trans hx, hx1⟩
  rcases h with h | h | h
  · exact Or.inl (Or.inr ⟨le_antisymm (max_le hxa hy) (by simp [h]), hz⟩)
  · exact Or.inl (Or.inr ⟨le_antisymm (max_le hxa hy) (by simp [h]), hz⟩)
  · rcases (abs_eq zero_le_one).1 h with rfl | rfl
    · rw [bandStart_one] at hx
      exact Or.inl (Or.inl ⟨_, band_mem hx hx1 hy,
        space_ext (by simp [vertical]) (by simp [vertical]) (by simp [vertical])⟩)
    · rw [bandStart_neg_one] at hx
      exact Or.inr ⟨_, band_mem hx hx1 hy,
        space_ext (by simp [vertical]) (by simp [vertical]) (by simp [vertical])⟩

/-- The points of the model left of the band. -/
def outside (g f : ℕ) : Set (modelSurface g f) :=
  modelTop g f '' {x | (x : Space) 0 ≤ bandEnd g} ∪
    modelSide g f '' {y | (y : Space) 0 ≤ bandStart g f ((y : Space) 2)} ∪
      modelBottom g f '' {x | (x : Space) 0 ≤ bandEnd f}

theorem isCompact_outside (g f : ℕ) : IsCompact (outside g f) := by
  have h0 : ∀ n : ℕ, CompactSpace (standardSurface n) := fun n =>
    isCompact_iff_compactSpace.1 (isCompact_standardSurface n)
  have : CompactSpace sideFaces := isCompact_iff_compactSpace.1 isCompact_sideFaces
  exact ((((isClosed_le (by fun_prop) continuous_const).isCompact).image
    (modelTop g f).continuous).union
    (((isClosed_le (by fun_prop) (by fun_prop)).isCompact).image
      (modelSide g f).continuous)).union
    (((isClosed_le (by fun_prop) continuous_const).isCompact).image (modelBottom g f).continuous)

theorem coords_of_notMem_outside {p : modelSurface g f} (h : p ∉ outside g f) :
    |(p : Space) 1| ≤ 1 ∧ |(p : Space) 2| ≤ 1 ∧
      bandStart g f ((p : Space) 2) < (p : Space) 0 ∧ (p : Space) 0 ≤ 1 ∧
      ((p : Space) 0 = 1 ∨ |(p : Space) 1| = 1 ∨ |(p : Space) 2| = 1) := by
  rcases modelSurface_cases' p with ⟨x, rfl⟩ | ⟨y, rfl⟩ | ⟨x, rfl⟩
  · have hlt : bandEnd g < (x : Space) 0 :=
      not_le.1 fun hle => h (Or.inl (Or.inl ⟨x, hle, rfl⟩))
    obtain ⟨c0, c1, c2⟩ := coe_modelTop (f := f) x
    rw [apply_two_of_bandEnd_lt hlt, zero_add] at c2
    rw [c0, c1, c2, bandStart_one]
    exact ⟨x.2.2.1, by norm_num, hlt, (abs_le.1 x.2.1).2, Or.inr (Or.inr (by norm_num))⟩
  · have hlt : bandStart g f ((y : Space) 2) < (y : Space) 0 :=
      not_le.1 fun hle => h (Or.inl (Or.inr ⟨y, hle, rfl⟩))
    refine ⟨(le_max_right _ _).trans y.2.1.le, y.2.2, hlt,
      (abs_le.1 ((le_max_left _ _).trans y.2.1.le)).2, ?_⟩
    show (y : Space) 0 = 1 ∨ |(y : Space) 1| = 1 ∨ _
    rcases max_choice |(y : Space) 0| |(y : Space) 1| with c | c <;> rw [y.2.1] at c
    · have := (bandStart_mem (g := g) (f := f) y.2.2).1
      rcases (abs_eq zero_le_one).1 c.symm with c | c
      · exact Or.inl c
      · linarith
    · exact Or.inr (Or.inl c.symm)
  · have hlt : bandEnd f < (x : Space) 0 := not_le.1 fun hle => h (Or.inr ⟨x, hle, rfl⟩)
    obtain ⟨c0, c1, c2⟩ := coe_modelBottom (g := g) x
    rw [apply_two_of_bandEnd_lt hlt, zero_sub] at c2
    rw [c0, c1, c2, bandStart_neg_one]
    exact ⟨x.2.2.1, by norm_num, hlt, (abs_le.1 x.2.1).2, Or.inr (Or.inr (by norm_num))⟩

theorem le_bandStart_of_mem_outside {p : modelSurface g f} (h : p ∈ outside g f)
    (h2 : |(p : Space) 2| ≤ 1)
    (hc : (p : Space) 0 = 1 ∨ |(p : Space) 1| = 1 ∨ |(p : Space) 2| = 1) :
    (p : Space) 0 ≤ bandStart g f ((p : Space) 2) := by
  rcases h with (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩) | ⟨x, hx, rfl⟩
  · obtain ⟨c0, -, c2⟩ := coe_modelTop (f := f) x
    rw [c2] at h2
    have hz : (x : Space) 2 = 0 := le_antisymm (by linarith [(abs_le.1 h2).2]) x.2.2.2.1
    rw [c0, c2, hz, zero_add, bandStart_one]
    exact hx
  · exact hy
  · obtain ⟨c0, c1, c2⟩ := coe_modelBottom (g := g) x
    have hx' : (x : Space) 0 ≤ bandEnd f := hx
    have hz : (x : Space) 2 = 0 := by
      rw [c0, c1, c2] at hc
      rcases hc with hc | hc | hc
      · exact absurd (hc ▸ hx') (not_le.2 (bandEnd_mem f).2)
      · exact apply_two_of_mem_boundary ((boundary_standardSurface f).symm.subset
          (show max |(x : Space) 0| |(x : Space) 1| = 1 from
            le_antisymm (max_le x.2.1 x.2.2.1) (by simp [hc])))
      · have h3 := apply_two_le_third x.2
        rcases (abs_eq zero_le_one).1 hc with hc | hc <;> linarith [x.2.2.2.1]
    rw [c0, c2, hz, zero_sub, bandStart_neg_one]
    exact hx'

/-- The pieces of a cobordism with a cube on its right: the part left of the band, the band and
the cube. -/
def sumRow (g f : ℕ) : RowCoords where
  coord := ![⟨fun p => sideLeftCoord g f 0 0 (-1 + (p.1 + 1) / 2 * (bandStart g f p.2 + 1)) p.2,
      by unfold sideLeftCoord; fun_prop⟩,
    ⟨fun p => sideLeftCoord g f 0 0
        (bandStart g f p.2 + (p.1 + 1) / 2 * (1 - bandStart g f p.2)) p.2,
      by unfold sideLeftCoord; fun_prop⟩,
    ⟨fun p => sideRightCoord g f 0 0 p.1 p.2, by unfold sideRightCoord; fun_prop⟩]
  strictMono i z hz := by
    obtain ⟨h0, h1⟩ := bandStart_mem (g := g) (f := f) hz
    fin_cases i
    · refine fun x y hxy => strictMono_sideLeftCoord hz ?_
      have := neg_one_lt_bandStart (g := g) (f := f) hz
      show -1 + (x + 1) / 2 * _ < -1 + (y + 1) / 2 * _
      nlinarith
    · exact fun x y hxy => strictMono_sideLeftCoord hz
        (show bandStart g f z + (x + 1) / 2 * _ < bandStart g f z + (y + 1) / 2 * _ by nlinarith)
    · exact strictMono_sideRightCoord hz
  left_end z := by simp [sideLeftCoord_neg_one]
  right_end z := by simp [sideRightCoord_one]
  meet₀ z := by
    show sideLeftCoord g f 0 0 _ z = sideLeftCoord g f 0 0 _ z
    congr 1; ring
  meet₁ z := by
    show sideLeftCoord g f 0 0 _ z = sideRightCoord g f 0 0 _ z
    rw [← sideLeftCoord_one_eq]
    congr 1; ring

/-- The same pieces in the cobordism itself, once the cube is absorbed in the band. -/
def absorbedRow (g f : ℕ) : RowCoords where
  coord := ![⟨fun p => -1 + (p.1 + 1) / 2 * (bandStart g f p.2 + 1), by fun_prop⟩,
    ⟨fun p => bandStart g f p.2 + (p.1 + 1) / 2 * ((1 - bandStart g f p.2) / 2), by fun_prop⟩,
    ⟨fun p => (bandStart g f p.2 + 1) / 2 + (p.1 + 1) / 2 * ((1 - bandStart g f p.2) / 2),
      by fun_prop⟩]
  strictMono i z hz := by
    have h0 := neg_one_lt_bandStart (g := g) (f := f) hz
    have h1 := (bandStart_mem (g := g) (f := f) hz).2
    fin_cases i <;> intro x y hxy
    · show -1 + (x + 1) / 2 * _ < -1 + (y + 1) / 2 * _
      nlinarith
    · show bandStart g f z + (x + 1) / 2 * _ < bandStart g f z + (y + 1) / 2 * _
      nlinarith
    · show _ + (x + 1) / 2 * _ < _ + (y + 1) / 2 * _
      nlinarith
  left_end z := by simp
  right_end z := by simp; ring
  meet₀ z := by simp
  meet₁ z := by simp; ring

theorem sumRow_eq_or_offHandles {x z : ℝ} (hx : |x| ≤ 1) (hz : z = 1 ∨ z = -1) (i : Fin 3) :
    let n := if z = 1 then g else f
    (sumRow g f).coord i (x, z) = (absorbedRow g f).coord i (x, z) ∨ ∀ t : I,
      OffHandles n ((t : ℝ) * (absorbedRow g f).coord i (x, z) +
        (1 - (t : ℝ)) * (sumRow g f).coord i (x, z)) := by
  intro n
  obtain ⟨hx0, hx1⟩ := abs_le.1 hx
  obtain ⟨hn0, hn1⟩ := bandEnd_mem n
  have ha : bandStart g f z = bandEnd n := by
    rcases hz with rfl | rfl <;> simp [n, bandStart]
    norm_num
  have hL : ∀ y, sideLeftCoord g f 0 0 y z = leftCoord n 0 y := by
    rcases hz with rfl | rfl <;> intro y <;> simp [n, sideLeftCoord]
    norm_num
  have hR : ∀ y, sideRightCoord g f 0 0 y z = rightCoord n 0 y := by
    rcases hz with rfl | rfl <;> intro y <;> simp [n, sideRightCoord]
    norm_num
  have hid : ∀ y, y ≤ bandEnd n → leftCoord n 0 y = y := fun y hy => by
    have hy' : ((n : ℝ) + 1) / 2 * (y + 1) ≤ n + 11 / 24 := by
      rw [bandEnd, le_sub_iff_add_le, le_div_iff₀ (by positivity)] at hy
      linarith
    rw [leftCoord, leftStretch_of_le hy', Nat.cast_zero, add_zero]
    field_simp
    ring
  have hle : ∀ y, bandEnd n ≤ y → bandEnd n ≤ leftCoord n 0 y := fun y hy =>
    (hid _ le_rfl).symm.le.trans ((strictMono_leftCoord n 0).monotone hy)
  have hconv : ∀ (u v : ℝ) (t : I), bandEnd n ≤ u → bandEnd n ≤ v →
      bandEnd n ≤ (t : ℝ) * u + (1 - (t : ℝ)) * v := fun u v t hu hv => by
    nlinarith [t.2.1, t.2.2]
  fin_cases i
  · left
    show sideLeftCoord g f 0 0 _ z = _
    rw [hL]
    exact hid _ (by rw [ha]; nlinarith)
  · refine Or.inr fun t => offHandles_of_bandEnd_le (hconv _ _ t ?_ ?_)
    · show bandEnd n ≤ bandStart g f z + _
      rw [ha]; nlinarith
    · show bandEnd n ≤ sideLeftCoord g f 0 0 _ z
      rw [hL, ha]
      exact hle _ (by nlinarith)
  · refine Or.inr fun t => offHandles_of_bandEnd_le (hconv _ _ t ?_ ?_)
    · show bandEnd n ≤ (bandStart g f z + 1) / 2 + _
      rw [ha]; nlinarith
    · show bandEnd n ≤ sideRightCoord g f 0 0 x z
      rw [hR]
      refine (hle 1 hn1.le).trans ?_
      rw [leftCoord_one_eq]
      exact (strictMono_rightCoord n 0).monotone hx0
/-- The point `(u, v)` of the square. -/
def squareMk (u v : ℝ) (hu : |u| ≤ 1) (hv : |v| ≤ 1) : standardSurface 0 :=
  ⟨!₂[u, v, 0], hu, hv, le_rfl, Or.inl ⟨rfl, fun i => i.elim0⟩⟩

theorem standardSurface_zero_apply_two (y : standardSurface 0) : (y : Space) 2 = 0 :=
  y.2.2.2.2.elim (fun h => h.1) fun ⟨i, _⟩ => i.elim0

theorem abs_apply_of_mem_boundary (y : boundary 2 (standardSurface 0)) :
    |(y.1 : Space) 0| = 1 ∨ |(y.1 : Space) 1| = 1 := by
  have hy : max |(y.1 : Space) 0| |(y.1 : Space) 1| = 1 :=
    (boundary_standardSurface 0).subset y.2
  rcases max_choice |(y.1 : Space) 0| |(y.1 : Space) 1| with c | c <;> rw [hy] at c
  exacts [Or.inl c.symm, Or.inr c.symm]

theorem cubePoint_mem (q : standardSurface 0 × I) :
    (!₂[2 * (q.2 : ℝ) - 1, (q.1 : Space) 0, (q.1 : Space) 1] : Space) ∈ standardCube :=
  ⟨abs_le.2 ⟨by show -1 ≤ 2 * (q.2 : ℝ) - 1; linarith [q.2.2.1],
    by show 2 * (q.2 : ℝ) - 1 ≤ 1; linarith [q.2.2.2]⟩, q.1.2.1, q.1.2.2.1⟩

/-- The product of the square and the interval, as the cube along its first axis. -/
def cubeProduct : C(standardSurface 0 × I, standardCube) :=
  ⟨fun q => ⟨_, cubePoint_mem q⟩, Continuous.subtype_mk (by fun_prop) _⟩

theorem injective_cubeProduct : Function.Injective cubeProduct := fun p q e => by
  have e' := congrArg Subtype.val e
  refine Prod.ext (Subtype.ext (space_ext (congrArg (fun s : Space => s 1) e' :)
    (congrArg (fun s : Space => s 2) e' :)
    ((standardSurface_zero_apply_two _).trans (standardSurface_zero_apply_two _).symm)))
    (Subtype.ext ?_)
  have e0 : 2 * (p.2 : ℝ) - 1 = 2 * (q.2 : ℝ) - 1 := (congrArg (fun s : Space => s 0) e' :)
  linarith

theorem bandPoint_mem (q : boundary 2 (standardSurface 0) × I) :
    (!₂[1 - (q.2 : ℝ) * (1 - bandStart g f ((q.1.1 : Space) 1)), (q.1.1 : Space) 0,
      (q.1.1 : Space) 1] : Space) ∈ modelSurface g f := by
  obtain ⟨h0, h1⟩ := bandStart_mem (g := g) (f := f) q.1.1.2.2.1
  refine band_mem_modelSurface q.1.1.2.2.1 q.1.1.2.1 ?_ ?_
    (Or.inr (abs_apply_of_mem_boundary q.1))
  · nlinarith [q.2.2.2]
  · nlinarith [q.2.2.1]

/-- The band, as a collar of the right face in the model. -/
def bandCollar (g f : ℕ) : C(boundary 2 (standardSurface 0) × I, modelSurface g f) :=
  ⟨fun q => ⟨_, bandPoint_mem q⟩, Continuous.subtype_mk (by fun_prop) _⟩

theorem injective_bandCollar : Function.Injective (bandCollar g f) := fun p q e => by
  have e' := congrArg Subtype.val e
  have ey : p.1 = q.1 := Subtype.ext (Subtype.ext (space_ext
    (congrArg (fun s : Space => s 1) e' :) (congrArg (fun s : Space => s 2) e' :)
    ((standardSurface_zero_apply_two _).trans (standardSurface_zero_apply_two _).symm)))
  refine Prod.ext ey (Subtype.ext ?_)
  have e2 : 1 - (p.2 : ℝ) * (1 - bandStart g f ((p.1.1 : Space) 1)) =
      1 - (q.2 : ℝ) * (1 - bandStart g f ((q.1.1 : Space) 1)) :=
    (congrArg (fun s : Space => s 0) e' :)
  rw [ey] at e2
  have := (bandStart_mem (g := g) (f := f) q.1.1.2.2.1).2
  exact mul_right_cancel₀ (sub_ne_zero.2 this.ne') (by linarith)

/-- The right face of the side in the model. -/
def faceIncl (g f : ℕ) : C(standardSurface 0, modelSurface g f) :=
  (modelSide g f).comp
    ⟨fun y => rightFace ⟨_, abs_le.1 y.2.1⟩ ⟨_, abs_le.1 y.2.2.1⟩,
      Continuous.subtype_mk (by fun_prop) _⟩

theorem injective_faceIncl : Function.Injective (faceIncl g f) := fun x y e => by
  have e' := congrArg Subtype.val e
  exact Subtype.ext (space_ext (congrArg (fun s : Space => s 1) e' :)
    (congrArg (fun s : Space => s 2) e' :)
    ((standardSurface_zero_apply_two _).trans (standardSurface_zero_apply_two _).symm))

theorem apply_two_eq_zero_of_bandCollar {p : boundary 2 (standardSurface 0) × I}
    {x : standardSurface 0} (e : bandCollar g f p = faceIncl g f x) : p.2 = 0 := by
  have e' : 1 - (p.2 : ℝ) * (1 - bandStart g f ((p.1.1 : Space) 1)) = 1 :=
    congrArg (fun s : modelSurface g f => (s : Space) 0) e
  have := (bandStart_mem (g := g) (f := f) p.1.1.2.2.1).2
  exact Subtype.ext ((mul_eq_zero.1 (by linarith :
    (p.2 : ℝ) * (1 - bandStart g f ((p.1.1 : Space) 1)) = 0)).resolve_right
      (sub_ne_zero.2 this.ne'))

theorem exists_preimage_of_notMem_outside {p : modelSurface g f} (hp : p ∉ outside g f) :
    p ∈ range (faceIncl g f) ∪ range (bandCollar g f) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := coords_of_notMem_outside hp
  have ha := (bandStart_mem (g := g) (f := f) h2).2
  by_cases hp0 : (p : Space) 0 = 1
  · exact Or.inl ⟨squareMk _ _ h1 h2, Subtype.ext (space_ext hp0.symm rfl rfl)⟩
  · refine Or.inr ⟨(⟨squareMk _ _ h1 h2, (boundary_standardSurface 0).superset ?_⟩,
      ⟨(1 - (p : Space) 0) / (1 - bandStart g f ((p : Space) 2)), ?_, ?_⟩),
      Subtype.ext (space_ext ?_ rfl rfl)⟩
    · show max |(p : Space) 1| |(p : Space) 2| = 1
      rcases h5.resolve_left hp0 with c | c
      · rw [c, max_eq_left h2]
      · rw [c, max_eq_right h1]
    · exact div_nonneg (by linarith) (by linarith)
    · exact (div_le_one (by linarith)).2 (by linarith)
    · show 1 - (1 - (p : Space) 0) / (1 - bandStart g f ((p : Space) 2)) *
        (1 - bandStart g f ((p : Space) 2)) = _
      rw [div_mul_cancel₀ _ (by linarith : (1 - bandStart g f ((p : Space) 2)) ≠ 0)]
      ring

theorem eq_one_of_bandCollar_mem_outside {p : boundary 2 (standardSurface 0) × I}
    (h : bandCollar g f p ∈ outside g f) : p.2 = 1 := by
  have h' : 1 - (p.2 : ℝ) * (1 - bandStart g f ((p.1.1 : Space) 1)) ≤
      bandStart g f ((p.1.1 : Space) 1) :=
    le_bandStart_of_mem_outside h p.1.1.2.2.1 (Or.inr (abs_apply_of_mem_boundary p.1))
  have ha : bandStart g f ((p.1.1 : Space) 1) < 1 := (bandStart_mem p.1.1.2.2.1).2
  have hle : (1 - (p.2 : ℝ)) * (1 - bandStart g f ((p.1.1 : Space) 1)) ≤ 0 := by linarith
  refine Subtype.ext (show (p.2 : ℝ) = 1 from le_antisymm p.2.2.2 (not_lt.1 fun hb => ?_))
  exact (mul_pos (sub_pos.2 hb) (sub_pos.2 ha)).not_ge hle

theorem faceIncl_notMem_outside (x : standardSurface 0) : faceIncl g f x ∉ outside g f :=
  fun h => (le_bandStart_of_mem_outside h x.2.2.1 (Or.inl rfl)).not_gt (bandStart_mem x.2.2.1).2

/-- The left face of the cube, as the bottom of the product. -/
theorem side_leftFace (y z : Icc (-1 : ℝ) 1) :
    (cubeCobordism.side (leftFace y z) : standardCube) =
      cubeProduct (squareMk y z (abs_le.2 y.2) (abs_le.2 z.2), 0) :=
  Subtype.ext (space_ext (show (-1 : ℝ) = 2 * ((0 : I) : ℝ) - 1 by simp) rfl rfl)

/-- **The absorbed cube.** `M` with a cube on its right is `M`, by a homeomorphism which is the
identity left of the band, stretches the left half of the band over the band and sends the right
half to the cube. -/
theorem exists_absorb (M : Cobordism g f) {Q : Type} [TopologicalSpace Q] [T2Space Q]
    {i : C(M.carrier, Q)} {j : C(standardCube, Q)} (hi : IsEmbedding i) (hj : IsEmbedding j)
    (hc : range i ∪ range j = univ)
    (hm : ∀ a b, i a = j b ↔ ∃ y z, a = M.side (rightFace y z) ∧
      b = cubeCobordism.side (leftFace y z)) :
    ∃ H : M.carrier ≃ₜ Q, (∀ p ∈ outside g f, H (M.param p) = i (M.param p)) ∧
      (∀ p p' : modelSurface g f, p ∉ outside g f →
        (p : Space) 0 = (bandStart g f ((p : Space) 2) + (p' : Space) 0) / 2 →
        (p' : Space) 0 ≤ 1 → (p' : Space) 1 = (p : Space) 1 → (p' : Space) 2 = (p : Space) 2 →
        H (M.param p) = i (M.param p')) ∧
      ∀ (p : modelSurface g f) (c : standardCube), p ∉ outside g f →
        (p : Space) 0 = (bandStart g f ((p : Space) 2) + 1) / 2 +
          ((c : Space) 0 + 1) / 2 * ((1 - bandStart g f ((p : Space) 2)) / 2) →
        (c : Space) 1 = (p : Space) 1 → (c : Space) 2 = (p : Space) 2 →
        H (M.param p) = j c := by
  have := M.compactSpace
  have := M.isTopologicalManifold.t2Space
  have : CompactSpace (standardSurface 0) :=
    isCompact_iff_compactSpace.1 (isCompact_standardSurface 0)
  obtain ⟨H, hHα, hH₁, hH₂, hHZ, -⟩ := exists_homeomorph_absorb
    (isTopologicalManifold_standardSurface 0) M.isTopologicalManifold
    (α := M.param.comp (faceIncl g f)) (M.isEmbedding_param.injective.comp injective_faceIncl)
    (fun x => M.param_mem_boundary _) (M.param.comp (bandCollar g f))
    (M.isEmbedding_param.injective.comp injective_bandCollar) (fun p => M.param_mem_boundary _)
    (fun y => congrArg M.param (Subtype.ext (space_ext
      (show 1 - ((0 : I) : ℝ) * _ = 1 by simp) rfl rfl)))
    (fun p x e => apply_two_eq_zero_of_bandCollar (M.isEmbedding_param.injective e))
    (Z := M.param '' outside g f)
    ((isCompact_outside g f).image M.param.continuous).isClosed
    (by rintro _ ⟨p, -, rfl⟩; exact M.param_mem_boundary _)
    (fun w hw => by
      obtain ⟨p, rfl⟩ := M.range_param.symm.subset hw
      by_cases hp : p ∈ outside g f
      · exact Or.inr ⟨p, hp, rfl⟩
      · rcases exists_preimage_of_notMem_outside hp with ⟨x, rfl⟩ | ⟨x, rfl⟩
        exacts [Or.inl (Or.inl ⟨x, rfl⟩), Or.inl (Or.inr ⟨x, rfl⟩)])
    (fun p ⟨s, hs, e⟩ => eq_one_of_bandCollar_mem_outside
      (M.isEmbedding_param.injective e ▸ hs))
    (fun x ⟨s, hs, e⟩ => faceIncl_notMem_outside x (M.isEmbedding_param.injective e ▸ hs))
    (K := ∅) isClosed_empty (empty_disjoint _)
    (j.comp cubeProduct) i (hj.injective.comp injective_cubeProduct) hi.injective
    (eq_univ_of_forall fun w => by
      rcases hc.symm.subset (mem_univ w) with ⟨x, rfl⟩ | ⟨⟨c, hc0, hc1, hc2⟩, rfl⟩
      · exact Or.inr ⟨x, rfl⟩
      · refine Or.inl ⟨(squareMk _ _ hc1 hc2, ⟨(c 0 + 1) / 2, ?_, ?_⟩), congrArg j
          (Subtype.ext (space_ext (show 2 * ((c 0 + 1) / 2) - 1 = c 0 by ring) rfl rfl))⟩
        · linarith [(abs_le.1 hc0).1]
        · linarith [(abs_le.1 hc0).2])
    (fun x => by
      refine ((hm _ _).2 ⟨⟨_, abs_le.1 x.2.1⟩, ⟨_, abs_le.1 x.2.2.1⟩, rfl, ?_⟩).symm
      rw [side_leftFace]
      exact congrArg cubeProduct (Prod.ext (Subtype.ext (space_ext rfl rfl
        (standardSurface_zero_apply_two x))) rfl))
    (fun p x e => by
      obtain ⟨u, v, e1, e2⟩ := (hm x _).1 e.symm
      obtain ⟨e3, e4⟩ := Prod.mk_inj.1 (injective_cubeProduct (e2.trans (side_leftFace u v)))
      refine ⟨e4, e1.trans (congrArg M.param ?_)⟩
      rw [e3]
      exact Subtype.ext (space_ext rfl rfl rfl))
  refine ⟨H, fun p hp => hHZ _ ⟨p, hp, rfl⟩, fun p p' hp e hp'1 e1 e2 => ?_,
    fun p c hp e e1 e2 => ?_⟩
  all_goals obtain ⟨h1, h2, h3, h4, h5⟩ := coords_of_notMem_outside hp
  all_goals
    have ha : bandStart g f ((p : Space) 2) < 1 := (bandStart_mem h2).2
  · have hp0 : (p : Space) 0 ≠ 1 := fun h => by linarith
    let y : boundary 2 (standardSurface 0) := ⟨squareMk _ _ h1 h2,
      (boundary_standardSurface 0).superset (by
        show max |(p : Space) 1| |(p : Space) 2| = 1
        rcases h5.resolve_left hp0 with c | c
        · rw [c, max_eq_left h2]
        · rw [c, max_eq_right h1])⟩
    let b : ℝ := (1 - (p : Space) 0) / (1 - bandStart g f ((p : Space) 2))
    have hb : b * (1 - bandStart g f ((p : Space) 2)) = 1 - (p : Space) 0 :=
      div_mul_cancel₀ _ (sub_ne_zero.2 ha.ne')
    have hb2 : 1 / 2 ≤ b := by
      rw [le_div_iff₀ (by linarith)]; linarith
    have hb1 : b ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    have eb : M.param p = M.param (bandCollar g f (y, ⟨b, by linarith, hb1⟩)) :=
      congrArg M.param (Subtype.ext (space_ext (show (p : Space) 0 = 1 - b * (1 - _) by
        show _ = 1 - b * (1 - bandStart g f ((p : Space) 2)); linarith) rfl rfl))
    rw [eb]
    refine (hH₂ y _ hb2).trans (congrArg i (congrArg M.param (Subtype.ext (space_ext ?_
      e1.symm e2.symm))))
    show 1 - ((projIcc 0 1 zero_le_one (2 * b - 1) : I) : ℝ) *
      (1 - bandStart g f ((p : Space) 2)) = _
    rw [projIcc_of_mem _ ⟨by linarith, by linarith⟩]
    linarith
  · obtain ⟨hx0, hx1⟩ := abs_le.1 c.2.1
    by_cases hp0 : (p : Space) 0 = 1
    · have eα : M.param p = M.param (faceIncl g f (squareMk _ _ h1 h2)) :=
        congrArg M.param (Subtype.ext (space_ext hp0 rfl rfl))
      rw [eα]
      refine (hHα _).trans (congrArg j (Subtype.ext (space_ext ?_ e1.symm e2.symm)))
      show 2 * ((1 : I) : ℝ) - 1 = (c : Space) 0
      rw [hp0] at e
      have hzero : (1 - (c : Space) 0) * (1 - bandStart g f ((p : Space) 2)) = 0 := by linarith
      rcases mul_eq_zero.1 hzero with h | h
      · simp; linarith
      · linarith
    · let y : boundary 2 (standardSurface 0) := ⟨squareMk _ _ h1 h2,
        (boundary_standardSurface 0).superset (by
          show max |(p : Space) 1| |(p : Space) 2| = 1
          rcases h5.resolve_left hp0 with c | c
          · rw [c, max_eq_left h2]
          · rw [c, max_eq_right h1])⟩
      let b : I := ⟨(1 - (c : Space) 0) / 4, by linarith, by linarith⟩
      have eb : M.param p = M.param (bandCollar g f (y, b)) :=
        congrArg M.param (Subtype.ext (space_ext
          (show (p : Space) 0 = 1 - (1 - (c : Space) 0) / 4 *
            (1 - bandStart g f ((p : Space) 2)) by rw [e]; ring) rfl rfl))
      rw [eb]
      refine (hH₁ y b (show (1 - (c : Space) 0) / 4 ≤ 1 / 2 by linarith)).trans
        (congrArg j (Subtype.ext (space_ext ?_ e1.symm e2.symm)))
      show 2 * ((projIcc 0 1 zero_le_one (1 - 2 * ((1 - (c : Space) 0) / 4)) : I) : ℝ) - 1 = _
      rw [projIcc_of_mem _ ⟨by linarith, by linarith⟩]
      ring

/-- A point right of the band start lies in one of the two halves of the band. -/
theorem exists_half {a X : ℝ} (ha : a < 1) (h0 : a ≤ X) (h1 : X ≤ 1) :
    (∃ x, |x| ≤ 1 ∧ X = a + (x + 1) / 2 * ((1 - a) / 2)) ∨
      ∃ x, |x| ≤ 1 ∧ X = (a + 1) / 2 + (x + 1) / 2 * ((1 - a) / 2) := by
  let u := (X - a) / (1 - a)
  have hu : u * (1 - a) = X - a := div_mul_cancel₀ _ (sub_ne_zero.2 ha.ne')
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (by linarith)
  have hu1 : u ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  rcases le_total u (1 / 2) with h | h
  · exact Or.inl ⟨4 * u - 1, abs_le.2 ⟨by linarith, by linarith⟩, by linarith⟩
  · exact Or.inr ⟨4 * u - 3, abs_le.2 ⟨by linarith, by linarith⟩, by linarith⟩

/-- A point of the interval left of the band start, in the coordinate of the first piece. -/
theorem exists_first {a X : ℝ} (ha : -1 < a) (h0 : -1 ≤ X) (h1 : X ≤ a) :
    ∃ x, |x| ≤ 1 ∧ X = -1 + (x + 1) / 2 * (a + 1) := by
  have ha : 0 < a + 1 := by linarith
  refine ⟨2 * (X + 1) / (a + 1) - 1, abs_le.2 ⟨?_, ?_⟩, by field_simp; ring⟩
  · linarith [div_nonneg (by linarith : (0 : ℝ) ≤ 2 * (X + 1)) ha.le]
  · linarith [(div_le_iff₀ ha).2 (by linarith : 2 * (X + 1) ≤ 2 * (a + 1))]

theorem bandCoord_mem {a x : ℝ} (h1 : a < 1) (hx : |x| ≤ 1) :
    a ≤ a + (x + 1) / 2 * (1 - a) ∧ a + (x + 1) / 2 * (1 - a) ≤ 1 := by
  obtain ⟨hx0, hx1⟩ := abs_le.1 hx
  constructor <;> nlinarith

end TensorUnit

namespace Cobordism

open TensorUnit

/-- **The cube is a unit on the right.** -/
theorem IsTensor.mk_eq_of_cube_right {M : Cobordism g f} {P : Cobordism (g + 0) (f + 0)}
    (hP : IsTensor M cubeCobordism P) :
    (Quot.mk _ P : CobordismClass g f) = Quot.mk _ M := by
  obtain ⟨i, j, hi, hj, hc, hm, t1, t2, b1, b2, s1, s2⟩ := hP
  have := P.isTopologicalManifold.t2Space
  obtain ⟨H, hout, hband, hcube⟩ := exists_absorb M (j := j) hi hj hc hm
  refine mk_eq_of_rowMove (Nat.add_zero g) (Nat.add_zero f) (sumRow g f) (absorbedRow g f)
    (fun k x hx => ?_) (fun k x hx => ?_) H.symm (fun q' => ?_) (fun p' => ?_) fun q' => ?_
  · simpa using sumRow_eq_or_offHandles (g := g) (f := f) hx (Or.inl rfl) k
  · have := sumRow_eq_or_offHandles (g := g) (f := f) hx (Or.inr rfl) k
    rwa [if_neg (by norm_num)] at this
  · obtain ⟨c0, c1, c2⟩ := coe_modelTop (f := f) q'
    obtain ⟨g0, g1⟩ := bandEnd_mem g
    by_cases hin : (q' : Space) 0 ≤ bandEnd g
    · obtain ⟨x, hx, e⟩ := exists_first
        (bandStart_one g f ▸ neg_one_lt_bandStart (g := g) (f := f) (by norm_num))
        (abs_le.1 q'.2.1).1 hin
      refine ⟨0, x, hx, ?_, fun q e0 e1 e2 => H.symm_apply_eq.2 ?_⟩
      · show _ = -1 + (x + 1) / 2 * (bandStart g f 1 + 1)
        rw [bandStart_one, e]
      change (q : Space) 0 =
        sideLeftCoord g f 0 0 (-1 + (x + 1) / 2 * (bandStart g f 1 + 1)) 1 at e0
      rw [bandStart_one, ← e] at e0
      rw [show q = sumLeft g 0 q' from Subtype.ext (space_ext
        (e0.trans (by simp [sideLeftCoord, sumLeft, leftPoint])) e1 e2), t1]
      exact (hout (modelTop g f q') (Or.inl (Or.inl ⟨q', hin, rfl⟩))).symm
    have hflat := apply_two_of_bandEnd_lt (not_le.1 hin)
    rw [hflat, zero_add] at c2
    have hp : modelTop g f q' ∉ outside g f := fun h => by
      have h' := le_bandStart_of_mem_outside h (by rw [c2]; norm_num)
        (Or.inr (Or.inr (by rw [c2]; norm_num)))
      rw [c0, c2, bandStart_one] at h'
      exact hin h'
    rcases exists_half g1 (not_le.1 hin).le (abs_le.1 q'.2.1).2 with ⟨x, hx, e⟩ | ⟨x, hx, e⟩
    · refine ⟨1, x, hx, ?_, fun q e0 e1 e2 => H.symm_apply_eq.2 ?_⟩
      · show _ = bandStart g f 1 + (x + 1) / 2 * ((1 - bandStart g f 1) / 2)
        rw [bandStart_one, e]
      change (q : Space) 0 =
        sideLeftCoord g f 0 0 (bandStart g f 1 + (x + 1) / 2 * (1 - bandStart g f 1)) 1 at e0
      rw [bandStart_one] at e0
      obtain ⟨hX0, hX1⟩ := bandCoord_mem g1 hx
      let y : standardSurface g := ⟨_, band_mem hX0 hX1 q'.2.2.1⟩
      rw [show q = sumLeft g 0 y from Subtype.ext (space_ext
        (e0.trans (by simp [sideLeftCoord, sumLeft, leftPoint, y])) e1 (e2.trans hflat)), t1]
      obtain ⟨d0, d1, d2⟩ := coe_modelTop (f := f) y
      refine (hband (modelTop g f q') (modelTop g f y) hp ?_ (d0.trans_le hX1) (d1.trans c1.symm)
        (d2.trans (by rw [c2]; simp [y]))).symm
      rw [c0, c2, d0, bandStart_one, e]
      show _ = (bandEnd g + (bandEnd g + (x + 1) / 2 * (1 - bandEnd g))) / 2
      ring
    · refine ⟨2, x, hx, ?_, fun q e0 e1 e2 => H.symm_apply_eq.2 ?_⟩
      · show _ = (bandStart g f 1 + 1) / 2 + (x + 1) / 2 * ((1 - bandStart g f 1) / 2)
        rw [bandStart_one, e]
      change (q : Space) 0 = sideRightCoord g f 0 0 x 1 at e0
      rw [show q = sumRight g 0 (squareMk x _ hx q'.2.2.1) from Subtype.ext (space_ext
        (e0.trans (by simp [sideRightCoord, sumRight, rightPoint, squareMk])) e1
        (e2.trans hflat)), t2]
      obtain ⟨d0, d1, d2⟩ := coe_modelTop (f := 0) (squareMk x _ hx q'.2.2.1)
      refine (hcube (modelTop g f q') _ hp ?_ (d1.trans c1.symm)
        (d2.trans (by rw [c2]; simp [squareMk]))).symm
      rw [c0, c2, bandStart_one]
      refine e.trans ?_
      congr 4
      exact d0.symm
  · have hz := p'.2.2
    have hxy : |(p' : Space) 0| ≤ 1 := (le_max_left _ _).trans p'.2.1.le
    obtain ⟨a0, a1⟩ := bandStart_mem (g := g) (f := f) hz
    by_cases hin : (p' : Space) 0 ≤ bandStart g f ((p' : Space) 2)
    · obtain ⟨x, hx, e⟩ := exists_first (neg_one_lt_bandStart hz) (abs_le.1 hxy).1 hin
      refine ⟨0, x, hx, e, fun p e0 e1 e2 => H.symm_apply_eq.2 ?_⟩
      change (p : Space) 0 = sideLeftCoord g f 0 0
        (-1 + (x + 1) / 2 * (bandStart g f ((p' : Space) 2) + 1)) ((p' : Space) 2) at e0
      rw [← e] at e0
      rw [s1 p p' e0 e1 e2]
      exact (hout (modelSide g f p') (Or.inl (Or.inr ⟨p', hin, rfl⟩))).symm
    have hp : modelSide g f p' ∉ outside g f := fun h => hin (le_bandStart_of_mem_outside h hz (by
      rcases max_choice |(p' : Space) 0| |(p' : Space) 1| with c | c <;> rw [p'.2.1] at c
      · rcases (abs_eq zero_le_one).1 c.symm with c | c
        · exact Or.inl c
        · exact absurd (c.le.trans a0) hin
      · exact Or.inr (Or.inl c.symm)))
    rcases exists_half a1 (not_le.1 hin).le (abs_le.1 hxy).2 with ⟨x, hx, e⟩ | ⟨x, hx, e⟩
    · refine ⟨1, x, hx, e, fun p e0 e1 e2 => H.symm_apply_eq.2 ?_⟩
      change (p : Space) 0 = sideLeftCoord g f 0 0 (bandStart g f ((p' : Space) 2) +
        (x + 1) / 2 * (1 - bandStart g f ((p' : Space) 2))) ((p' : Space) 2) at e0
      obtain ⟨hX0, hX1⟩ := bandCoord_mem a1 hx
      have hw := side_mem_of_coord (F := fun u => sideLeftCoord g f 0 0 u ((p' : Space) 2))
        (strictMono_sideLeftCoord hz) (abs_sideLeftCoord_le (by simp) hz)
        (abs_sideLeftCoord_le (by simp) hz) (abs_le.2 ⟨a0.trans hX0, hX1⟩) e0
      rw [e1, e2] at hw
      rw [s1 p ⟨_, hw⟩ e0 e1 e2]
      refine (hband (modelSide g f p') (modelSide g f ⟨_, hw⟩) hp ?_ hX1 rfl rfl).symm
      show (p' : Space) 0 = (bandStart g f ((p' : Space) 2) + (bandStart g f ((p' : Space) 2) +
        (x + 1) / 2 * (1 - bandStart g f ((p' : Space) 2)))) / 2
      rw [e]; ring
    · refine ⟨2, x, hx, e, fun p e0 e1 e2 => H.symm_apply_eq.2 ?_⟩
      change (p : Space) 0 = sideRightCoord g f 0 0 x ((p' : Space) 2) at e0
      have hw := side_mem_of_coord (F := fun u => sideRightCoord g f 0 0 u ((p' : Space) 2))
        (strictMono_sideRightCoord hz) (abs_sideRightCoord_le (by simp) hz)
        (abs_sideRightCoord_le (by simp) hz) hx e0
      rw [e1, e2] at hw
      rw [s2 p ⟨_, hw⟩ e0 e1 e2]
      exact (hcube (modelSide g f p') ⟨!₂[x, (p' : Space) 1, (p' : Space) 2], hx,
        (le_max_right _ _).trans p'.2.1.le, hz⟩ hp e rfl rfl).symm
  · obtain ⟨c0, c1, c2⟩ := coe_modelBottom (g := g) q'
    obtain ⟨f0, f1⟩ := bandEnd_mem f
    by_cases hin : (q' : Space) 0 ≤ bandEnd f
    · obtain ⟨x, hx, e⟩ := exists_first
        (bandStart_neg_one g f ▸ neg_one_lt_bandStart (g := g) (f := f) (by norm_num))
        (abs_le.1 q'.2.1).1 hin
      refine ⟨0, x, hx, ?_, fun q e0 e1 e2 => H.symm_apply_eq.2 ?_⟩
      · show _ = -1 + (x + 1) / 2 * (bandStart g f (-1) + 1)
        rw [bandStart_neg_one, e]
      change (q : Space) 0 =
        sideLeftCoord g f 0 0 (-1 + (x + 1) / 2 * (bandStart g f (-1) + 1)) (-1) at e0
      rw [bandStart_neg_one, ← e] at e0
      rw [show q = sumLeft f 0 q' from Subtype.ext (space_ext
        (e0.trans (by simp [sideLeftCoord, sumLeft, leftPoint])) e1 e2), b1]
      exact (hout (modelBottom g f q') (Or.inr ⟨q', hin, rfl⟩)).symm
    have hflat := apply_two_of_bandEnd_lt (not_le.1 hin)
    rw [hflat, zero_sub] at c2
    have hp : modelBottom g f q' ∉ outside g f := fun h => by
      have h' := le_bandStart_of_mem_outside h (by rw [c2]; norm_num)
        (Or.inr (Or.inr (by rw [c2]; norm_num)))
      rw [c0, c2, bandStart_neg_one] at h'
      exact hin h'
    rcases exists_half f1 (not_le.1 hin).le (abs_le.1 q'.2.1).2 with ⟨x, hx, e⟩ | ⟨x, hx, e⟩
    · refine ⟨1, x, hx, ?_, fun q e0 e1 e2 => H.symm_apply_eq.2 ?_⟩
      · show _ = bandStart g f (-1) + (x + 1) / 2 * ((1 - bandStart g f (-1)) / 2)
        rw [bandStart_neg_one, e]
      change (q : Space) 0 = sideLeftCoord g f 0 0
        (bandStart g f (-1) + (x + 1) / 2 * (1 - bandStart g f (-1))) (-1) at e0
      rw [bandStart_neg_one] at e0
      obtain ⟨hX0, hX1⟩ := bandCoord_mem f1 hx
      let y : standardSurface f := ⟨_, band_mem hX0 hX1 q'.2.2.1⟩
      rw [show q = sumLeft f 0 y from Subtype.ext (space_ext
        (e0.trans (by simp [sideLeftCoord, sumLeft, leftPoint, y])) e1 (e2.trans hflat)), b1]
      obtain ⟨d0, d1, d2⟩ := coe_modelBottom (g := g) y
      refine (hband (modelBottom g f q') (modelBottom g f y) hp ?_ (d0.trans_le hX1)
        (d1.trans c1.symm) (d2.trans (by rw [c2]; simp [y]))).symm
      rw [c0, c2, d0, bandStart_neg_one, e]
      show _ = (bandEnd f + (bandEnd f + (x + 1) / 2 * (1 - bandEnd f))) / 2
      ring
    · refine ⟨2, x, hx, ?_, fun q e0 e1 e2 => H.symm_apply_eq.2 ?_⟩
      · show _ = (bandStart g f (-1) + 1) / 2 + (x + 1) / 2 * ((1 - bandStart g f (-1)) / 2)
        rw [bandStart_neg_one, e]
      change (q : Space) 0 = sideRightCoord g f 0 0 x (-1) at e0
      rw [show q = sumRight f 0 (squareMk x _ hx q'.2.2.1) from Subtype.ext (space_ext
        (e0.trans (by simp [sideRightCoord, sumRight, rightPoint, squareMk])) e1
        (e2.trans hflat)), b2]
      obtain ⟨d0, d1, d2⟩ := coe_modelBottom (g := 0) (squareMk x _ hx q'.2.2.1)
      refine (hcube (modelBottom g f q') _ hp ?_ (d1.trans c1.symm)
        (d2.trans (by rw [c2]; simp [squareMk]))).symm
      rw [c0, c2, bandStart_neg_one]
      refine e.trans ?_
      congr 4
      exact d0.symm

end Cobordism

/-- A cube on the right does not change the class. -/
theorem CobordismClass.tensor_cube (c : CobordismClass g f) :
    c.tensor (Quot.mk _ cubeCobordism) = c := by
  induction c using Quot.ind with
  | _ M =>
    obtain ⟨P, hP⟩ := Cobordism.exists_isTensor M cubeCobordism
    exact (CobordismClass.tensor_mk hP).trans hP.mk_eq_of_cube_right

/-- A cube on the right does not change the Lagrangian class. -/
theorem LagrangianClass.tensor_cube (c : LagrangianClass g f) : c.tensor cubeClass = c :=
  Subtype.ext (CobordismClass.tensor_cube c.1)

end FiniteTypeFoundations

end
