/-
Coordinates of nearby configurations of points on the torus, closed or punctured.
-/
import Canon.Lemmas.BraidGroup.PuncturedTorus.Cocycle
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Algebra.Group.Basic

/-!
# Coordinates of nearby configurations on the torus

A point of the torus `(ℝ/ℤ)²` has coordinates in `[0, 1)²` (`lift₀`), and a displacement has a
representative in `[-1/2, 1/2)²` (`disp₀`), continuous near `0`. For a tuple `f` of distinct points
(other than `0`, if `hole` holds) the coordinates satisfy `IsSquare hole`, and for all tuples `g`
near `f` the coordinates `nearCoord f g` of `g` near those of `f` are `Close` to them
(`eventually_close`).
Hence small motions satisfy the cocycle identity (`MoveRel.eventually_tupleMotion_mul`).
-/

open Filter Topology

namespace PuncturedTorusBraid

/-- The representative in `[0, 1)` of a point of the circle. -/
noncomputable def lift₀ (x : UnitAddCircle) : ℝ :=
  AddCircle.equivIco 1 0 x

/-- The representative in `[-1/2, 1/2)` of a point of the circle. -/
noncomputable def disp₀ (x : UnitAddCircle) : ℝ :=
  AddCircle.equivIco 1 (-1 / 2) x

/-- The representative in `[0, 1)` is a representative. -/
@[simp] theorem coe_lift₀ (x : UnitAddCircle) : ((lift₀ x : ℝ) : UnitAddCircle) = x :=
  AddCircle.coe_equivIco

/-- The representative in `[-1/2, 1/2)` is a representative. -/
@[simp] theorem coe_disp₀ (x : UnitAddCircle) : ((disp₀ x : ℝ) : UnitAddCircle) = x :=
  AddCircle.coe_equivIco

/-- The range of `lift₀`. -/
theorem lift₀_mem (x : UnitAddCircle) : 0 ≤ lift₀ x ∧ lift₀ x < 1 := by
  have := (AddCircle.equivIco (1 : ℝ) 0 x).2
  simpa [lift₀] using this

/-- The representative in `[0, 1)` of a number is its fractional part. -/
theorem lift₀_coe (r : ℝ) : lift₀ (r : UnitAddCircle) = Int.fract r := by
  simp [lift₀, AddCircle.coe_equivIco_mk_apply]

/-- The representative in `[-1/2, 1/2)` of a number in that interval is the number. -/
theorem disp₀_coe {r : ℝ} (h₁ : -1 / 2 ≤ r) (h₂ : r < 1 / 2) :
    disp₀ (r : UnitAddCircle) = r :=
  AddCircle.equivIco_coe_of_mem (p := (1 : ℝ)) ⟨h₁, by linarith⟩

/-- The representative of `0`. -/
@[simp] theorem disp₀_zero : disp₀ 0 = 0 := by
  simpa using disp₀_coe (r := 0) (by norm_num) (by norm_num)

/-- The representative in `[-1/2, 1/2)` is continuous at `0`. -/
theorem continuousAt_disp₀ : ContinuousAt disp₀ 0 := by
  refine (continuous_subtype_val.continuousAt).comp (AddCircle.continuousAt_equivIco 1 (-1 / 2) ?_)
  intro h
  have : disp₀ ((-1 / 2 : ℝ) : UnitAddCircle) = disp₀ 0 := congrArg disp₀ h.symm
  rw [disp₀_coe le_rfl (by norm_num), disp₀_zero] at this
  norm_num at this

variable {m : ℕ}

/-- The coordinates in the square of a tuple of points. -/
noncomputable def coord (f : Fin (m + 1) → UnitAddCircle × UnitAddCircle) :
    Fin (m + 1) → ℝ × ℝ :=
  fun i => (lift₀ (f i).1, lift₀ (f i).2)

/-- The short displacements from one tuple of points to another. -/
noncomputable def dispVec (f g : Fin (m + 1) → UnitAddCircle × UnitAddCircle) :
    Fin (m + 1) → ℝ × ℝ :=
  fun i => (disp₀ ((g i).1 - (f i).1), disp₀ ((g i).2 - (f i).2))

/-- The coordinates of a tuple of points near those of another one. -/
noncomputable def nearCoord (f g : Fin (m + 1) → UnitAddCircle × UnitAddCircle) :
    Fin (m + 1) → ℝ × ℝ :=
  coord f + dispVec f g

variable {hole : Prop} {f : Fin (m + 1) → UnitAddCircle × UnitAddCircle}

/-- A tuple has no displacement from itself. -/
@[simp] theorem dispVec_self (f : Fin (m + 1) → UnitAddCircle × UnitAddCircle) :
    dispVec f f = 0 := by
  funext i
  simp [dispVec]

/-- The coordinates near those of a tuple of the tuple itself. -/
@[simp] theorem nearCoord_self (f : Fin (m + 1) → UnitAddCircle × UnitAddCircle) :
    nearCoord f f = coord f := by
  simp [nearCoord]

/-- Coordinates of distinct points, other than `0` if `hole` holds, are coordinates in the
square. -/
theorem isSquare_coord (hf : Function.Injective f) (h0 : hole → ∀ i, f i ≠ 0) :
    IsSquare hole (coord f) where
  mem_x i := lift₀_mem _
  mem_y i := lift₀_mem _
  ne_corner hp i h1 h2 := by
    refine h0 hp i (Prod.ext ?_ ?_)
    · rw [← coe_lift₀ (f i).1]; exact congrArg ((↑) : ℝ → UnitAddCircle) h1
    · rw [← coe_lift₀ (f i).2]; exact congrArg ((↑) : ℝ → UnitAddCircle) h2
  injective i j h := by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    refine hf (Prod.ext ?_ ?_)
    · rw [← coe_lift₀ (f i).1, ← coe_lift₀ (f j).1]; exact congrArg ((↑) : ℝ → UnitAddCircle) h1
    · rw [← coe_lift₀ (f i).2, ← coe_lift₀ (f j).2]; exact congrArg ((↑) : ℝ → UnitAddCircle) h2

/-- Moving nearby coordinates into the square gives the coordinates of the nearby points. -/
theorem wrap_nearCoord (f g : Fin (m + 1) → UnitAddCircle × UnitAddCircle) :
    wrap (nearCoord f g) = coord g := by
  funext i
  simp only [wrap, nearCoord, coord, dispVec, Pi.add_apply, Prod.fst_add, Prod.snd_add,
    ← lift₀_coe]
  simp

/-- The displacements of nearby tuples tend to zero. -/
theorem tendsto_dispVec (f : Fin (m + 1) → UnitAddCircle × UnitAddCircle) :
    Tendsto (dispVec f) (𝓝 f) (𝓝 0) := by
  refine tendsto_pi_nhds.2 fun i => ?_
  have hcomp : ∀ p : UnitAddCircle × UnitAddCircle → UnitAddCircle, Continuous p →
      Tendsto (fun g : Fin (m + 1) → UnitAddCircle × UnitAddCircle =>
        disp₀ (p (g i) - p (f i))) (𝓝 f) (𝓝 0) := fun p hp => by
    have h : Tendsto (fun g : Fin (m + 1) → UnitAddCircle × UnitAddCircle => p (g i) - p (f i))
        (𝓝 f) (𝓝 0) := by
      have hc : Continuous fun g : Fin (m + 1) → UnitAddCircle × UnitAddCircle =>
          p (g i) - p (f i) := (hp.comp (continuous_apply i)).sub continuous_const
      simpa using hc.tendsto f
    have hd := continuousAt_disp₀.tendsto.comp h
    rw [disp₀_zero] at hd
    exact hd
  exact (hcomp _ continuous_fst).prodMk_nhds (hcomp _ continuous_snd)

/-- Nearby tuples have close coordinates. -/
theorem eventually_close (hf : Function.Injective f) :
    ∀ᶠ g in 𝓝 f, Close (coord f) (nearCoord f g) := by
  have ha : IsSquare False (coord f) := isSquare_coord hf False.elim
  have ht : Tendsto (nearCoord f) (𝓝 f) (𝓝 (coord f)) := by
    have h := (tendsto_const_nhds (x := coord f)).add (tendsto_dispVec f)
    rw [add_zero] at h
    exact h
  have hx : ∀ i, Tendsto (fun g => (nearCoord f g i).1) (𝓝 f) (𝓝 (coord f i).1) := fun i =>
    (continuous_fst.tendsto _).comp (tendsto_pi_nhds.1 ht i)
  have hy : ∀ i, Tendsto (fun g => (nearCoord f g i).2) (𝓝 f) (𝓝 (coord f i).2) := fun i =>
    (continuous_snd.tendsto _).comp (tendsto_pi_nhds.1 ht i)
  have H : ∀ᶠ g in 𝓝 f, ∀ i, ∀ j,
      ((coord f i).1 < (coord f j).1 → (nearCoord f g i).1 < (nearCoord f g j).1) ∧
      ((coord f i).2 < (coord f j).2 → (nearCoord f g i).2 < (nearCoord f g j).2) ∧
      ((-1 < (nearCoord f g i).1 ∧ (nearCoord f g i).1 < 1) ∧
        (-1 < (nearCoord f g i).2 ∧ (nearCoord f g i).2 < 1)) ∧
      ((coord f i).1 ≠ 0 → 0 < (nearCoord f g i).1) ∧
      ((coord f i).2 ≠ 0 → 0 < (nearCoord f g i).2) ∧
      (nearCoord f g j).1 < (nearCoord f g i).1 + 1 ∧
      (nearCoord f g j).2 < (nearCoord f g i).2 + 1 := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    refine .and ?_ (.and ?_ (.and (.and (.and ?_ ?_) (.and ?_ ?_))
      (.and ?_ (.and ?_ (.and ?_ ?_)))))
    · by_cases h : (coord f i).1 < (coord f j).1
      · exact ((hx i).eventually_lt (hx j) h).mono fun g hg _ => hg
      · exact Eventually.of_forall fun g hg => absurd hg h
    · by_cases h : (coord f i).2 < (coord f j).2
      · exact ((hy i).eventually_lt (hy j) h).mono fun g hg _ => hg
      · exact Eventually.of_forall fun g hg => absurd hg h
    · exact (hx i).eventually_const_lt (by linarith [(ha.mem_x i).1])
    · exact (hx i).eventually_lt_const (ha.mem_x i).2
    · exact (hy i).eventually_const_lt (by linarith [(ha.mem_y i).1])
    · exact (hy i).eventually_lt_const (ha.mem_y i).2
    · by_cases h : (coord f i).1 = 0
      · exact Eventually.of_forall fun g hg => absurd h hg
      · exact ((hx i).eventually_const_lt (lt_of_le_of_ne (ha.mem_x i).1 (Ne.symm h))).mono
          fun g hg _ => hg
    · by_cases h : (coord f i).2 = 0
      · exact Eventually.of_forall fun g hg => absurd h hg
      · exact ((hy i).eventually_const_lt (lt_of_le_of_ne (ha.mem_y i).1 (Ne.symm h))).mono
          fun g hg _ => hg
    · exact (hx j).eventually_lt ((hx i).add_const 1)
        (by linarith [(ha.mem_x i).1, (ha.mem_x j).2])
    · exact (hy j).eventually_lt ((hy i).add_const 1)
        (by linarith [(ha.mem_y i).1, (ha.mem_y j).2])
  filter_upwards [H] with g hg
  exact ⟨fun i j => (hg i j).1, fun i j => (hg i j).2.1, fun i => (hg i i).2.2.1.1,
    fun i => (hg i i).2.2.1.2, fun i => (hg i i).2.2.2.1, fun i => (hg i i).2.2.2.2.1,
    fun i j => (hg i j).2.2.2.2.2.1, fun i j => (hg i j).2.2.2.2.2.2⟩

/-- Nearby tuples have small displacements. -/
theorem eventually_dispVec_small (f : Fin (m + 1) → UnitAddCircle × UnitAddCircle) :
    ∀ᶠ g in 𝓝 f, ∀ i, |(dispVec f g i).1| < 1 / 8 ∧ |(dispVec f g i).2| < 1 / 8 := by
  refine eventually_all.2 fun i => ?_
  have ht := tendsto_pi_nhds.1 (tendsto_dispVec f) i
  have h1 : Tendsto (fun g => |(dispVec f g i).1|) (𝓝 f) (𝓝 0) := by
    simpa using ((continuous_fst.tendsto _).comp ht).abs
  have h2 : Tendsto (fun g => |(dispVec f g i).2|) (𝓝 f) (𝓝 0) := by
    simpa using ((continuous_snd.tendsto _).comp ht).abs
  exact (h1.eventually_lt_const (by norm_num)).and (h2.eventually_lt_const (by norm_num))

/-- The difference of two small displacements from one point is the displacement between their
end points. -/
theorem disp₀_sub (x y z : UnitAddCircle) (hy : |disp₀ (y - x)| < 1 / 8)
    (hz : |disp₀ (z - x)| < 1 / 8) : disp₀ (z - y) = disp₀ (z - x) - disp₀ (y - x) := by
  have h : ((disp₀ (z - x) - disp₀ (y - x) : ℝ) : UnitAddCircle) = z - y := by
    rw [AddCircle.coe_sub, coe_disp₀, coe_disp₀]
    abel
  rw [abs_lt] at hy hz
  conv_lhs => rw [← h]
  exact disp₀_coe (by linarith) (by linarith)

/-- The coordinates near those of a nearby tuple are the rebased ones. -/
theorem rebase_nearCoord {g h : Fin (m + 1) → UnitAddCircle × UnitAddCircle}
    (hg : ∀ i, |(dispVec f g i).1| < 1 / 8 ∧ |(dispVec f g i).2| < 1 / 8)
    (hh : ∀ i, |(dispVec f h i).1| < 1 / 8 ∧ |(dispVec f h i).2| < 1 / 8)
    (hc : Close (coord f) (nearCoord f g)) :
    rebase (nearCoord f g) (nearCoord f h) = nearCoord g h := by
  funext i
  have hw := congrFun (wrap_nearCoord f g) i
  simp only [wrap, Prod.ext_iff, fract_eq_ite (hc.mem_x i), fract_eq_ite (hc.mem_y i)] at hw
  have e1 := disp₀_sub _ _ _ (hg i).1 (hh i).1
  have e2 := disp₀_sub _ _ _ (hg i).2 (hh i).2
  refine Prod.ext ?_ ?_
  · show (nearCoord f h i).1 + (if (nearCoord f g i).1 < 0 then (1 : ℝ) else 0) =
      (coord g i).1 + disp₀ ((h i).1 - (g i).1)
    rw [e1, ← hw.1]
    have ex : (nearCoord f g i).1 = (coord f i).1 + disp₀ ((g i).1 - (f i).1) := rfl
    have ey : (nearCoord f h i).1 = (coord f i).1 + disp₀ ((h i).1 - (f i).1) := rfl
    split_ifs <;> linarith
  · show (nearCoord f h i).2 + (if (nearCoord f g i).2 < 0 then (1 : ℝ) else 0) =
      (coord g i).2 + disp₀ ((h i).2 - (g i).2)
    rw [e2, ← hw.2]
    have ex : (nearCoord f g i).2 = (coord f i).2 + disp₀ ((g i).2 - (f i).2) := rfl
    have ey : (nearCoord f h i).2 = (coord f i).2 + disp₀ ((h i).2 - (f i).2) := rfl
    split_ifs <;> linarith

namespace MoveRel

variable {G : Type*} [Group G] {T : Fin m → G} {P : G} {H : Fin (m + 1) → G}
  (hM : MoveRel hole T P H)
include hM

/-- The product of elementary moves of the short motion between two tuples. -/
noncomputable def tupleMotion (f g : Fin (m + 1) → UnitAddCircle × UnitAddCircle) : G :=
  hM.motion (coord f) (nearCoord f g)

/-- The short motion of a tuple to itself. -/
theorem tupleMotion_self (hf : Function.Injective f) :
    hM.tupleMotion f f = 1 := by
  rw [tupleMotion, nearCoord_self, hM.motion_self (isSquare_coord hf False.elim)]

/-- Short motions of tuples satisfy the cocycle identity. -/
theorem eventually_tupleMotion_mul (hf : Function.Injective f) (h0 : hole → ∀ i, f i ≠ 0) :
    ∀ᶠ g in 𝓝 f, Function.Injective g → ∀ᶠ h in 𝓝 g,
      hM.tupleMotion f h = hM.tupleMotion f g * hM.tupleMotion g h := by
  filter_upwards [eventually_close hf, eventually_dispVec_small f,
    ((eventually_close hf).and (eventually_dispVec_small f)).eventually_nhds] with
    g hg hg' hnear hgi
  filter_upwards [hnear, eventually_close hgi] with h hh hgh
  have e := rebase_nearCoord hg' hh.2 hg
  have key := hM.motion_mul (isSquare_coord hf h0) hg hh.1 (by
    rw [wrap_nearCoord, e]; exact hgh)
  rw [wrap_nearCoord, e] at key
  exact key.symm

/-- Renumbering the points does not change short motions. -/
theorem eventually_tupleMotion_comp (hf : Function.Injective f) :
    ∀ᶠ g in 𝓝 f, ∀ σ : Equiv.Perm (Fin (m + 1)),
      hM.tupleMotion (f ∘ σ) (g ∘ σ) = hM.tupleMotion f g := by
  filter_upwards [eventually_close hf] with g hg σ
  exact hM.motion_comp (isSquare_coord hf False.elim) hg σ

end MoveRel

end PuncturedTorusBraid
