import Canon.Lemmas.FurtherTheory.StolzTeichner.CubeToSphere

/-!
# The collapse of a cube to a sphere, in all dimensions

The circle coordinate in each direction collapses the `n`-cube to the `n`-sphere. The points of the
open cube correspond to the finite points of the sphere.

## Main definitions and results

* `ComplementaryLemmas.place`: the number in the interval with a given circle coordinate.
* `ComplementaryLemmas.cubeCollapse`: the collapse, with `ComplementaryLemmas.cubeCollapse_eq_coe_iff` and
  `ComplementaryLemmas.continuous_cubeCollapse`.
-/

open OnePoint SymmetricSpectrum FurtherTheory.StableConjugation
open scoped unitInterval

noncomputable section

namespace ComplementaryLemmas

/-- The number in the interval with a given circle coordinate. -/
def place (a : ℝ) : I := (circleCoord_surjective ((fun _ => a : Fin 1 → ℝ) : sphere 1)).choose

theorem circleCoord_eq_iff (t : I) (a : ℝ) :
    circleCoord.1 t = ((fun _ => a : Fin 1 → ℝ) : sphere 1) ↔ t = place a := by
  have h := (circleCoord_surjective ((fun _ => a : Fin 1 → ℝ) : sphere 1)).choose_spec
  refine ⟨fun ht => simplexPoint_injective ?_, fun ht => ht ▸ h⟩
  obtain ⟨h1, e1⟩ := (circleCoord_eq_coe_iff t a).1 ht
  obtain ⟨h2, e2⟩ := (circleCoord_eq_coe_iff (place a) a).1 h
  exact congrArg Subtype.val (stdSimplex.openHomeomorphReal.injective (e1.trans e2.symm))

theorem place_injective : Function.Injective place := fun a b h => by
  have h1 := (circleCoord_eq_iff (place a) a).2 rfl
  have h2 := (circleCoord_eq_iff (place a) b).2 h
  exact congrFun (coe_injective (h1.symm.trans h2)) 0

theorem place_ne_zero (a : ℝ) : place a ≠ 0 := fun h =>
  infty_ne_coe _ (circleCoord.2.1.symm.trans ((circleCoord_eq_iff 0 a).2 h.symm))

theorem place_ne_one (a : ℝ) : place a ≠ 1 := fun h =>
  infty_ne_coe _ (circleCoord.2.2.symm.trans ((circleCoord_eq_iff 1 a).2 h.symm))

theorem place_pos (a : ℝ) : 0 < (place a : ℝ) :=
  (place a).2.1.lt_of_ne' fun h => place_ne_zero a (Subtype.ext h)

theorem place_lt_one (a : ℝ) : (place a : ℝ) < 1 :=
  (place a).2.2.lt_of_ne fun h => place_ne_one a (Subtype.ext h)

/-- Every number in the open interval has a circle coordinate. -/
theorem exists_place_eq {t : I} (h0 : t ≠ 0) (h1 : t ≠ 1) : ∃ a, place a = t := by
  have h : (fun _ => t : Fin 1 → I) ∉ Cube.boundary (Fin 1) := by
    rintro ⟨_, h | h⟩
    exacts [h0 h, h1 h]
  rw [mem_boundary_iff, not_not] at h
  exact ⟨_, ((circleCoord_eq_iff t _).1 ((circleCoord_eq_coe_iff t _).2 ⟨h 0, rfl⟩)).symm⟩

variable {n : ℕ}

open Classical in
/-- The collapse of the cube to the sphere by the circle coordinate in each direction. -/
def cubeCollapse (u : Fin n → I) : OnePoint (Fin n → ℝ) :=
  if h : ∃ x : Fin n → ℝ, ∀ i, u i = place (x i) then (h.choose : Fin n → ℝ) else ∞

theorem cubeCollapse_eq_coe_iff (u : Fin n → I) (x : Fin n → ℝ) :
    cubeCollapse u = x ↔ ∀ i, u i = place (x i) := by
  rw [cubeCollapse]
  split_ifs with h
  · rw [coe_injective.eq_iff]
    refine ⟨fun e i => e ▸ h.choose_spec i, fun e => funext fun i =>
      place_injective ((h.choose_spec i).symm.trans (e i))⟩
  · exact iff_of_false (infty_ne_coe _) fun e => h ⟨x, e⟩

/-- The collapse of a cube of positive dimension. -/
theorem cubeCollapse_eq_cubeToSphere {d : ℕ} (u : Fin (d + 1) → I) :
    cubeCollapse u = cubeToSphere d u := by
  have h (x : Fin (d + 1) → ℝ) : cubeCollapse u = x ↔ cubeToSphere d u = x := by
    simp only [cubeCollapse_eq_coe_iff, cubeToSphere_eq_coe_iff, circleCoord_eq_iff]
  generalize cubeCollapse u = a at h
  generalize cubeToSphere d u = b at h
  induction a using OnePoint.rec with
  | coe x => exact ((h x).1 rfl).symm
  | infty =>
    induction b using OnePoint.rec with
    | coe x => exact (h x).2 rfl
    | infty => rfl

theorem continuous_cubeCollapse : Continuous (cubeCollapse (n := n)) := by
  cases n with
  | zero => exact continuous_of_discreteTopology
  | succ d =>
    exact (cubeToSphere d).continuous.congr fun u => (cubeCollapse_eq_cubeToSphere u).symm

end ComplementaryLemmas
