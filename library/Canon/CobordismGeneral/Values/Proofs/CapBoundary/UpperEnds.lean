import Canon.CobordismGeneral.Values.Proofs.CapBoundary.Upper

/-!
# The start of the two hemispheres

At the start both hemispheres carry the values of the unit sphere: the projections of the unit
vectors on the tangent space, with the point as direction.  These do not notice the reflection
followed by the flip.

## Main definitions

* `CobordismGeneral.Values.sphereIncl`, `sphereCoords`: `ℝⁿ⁺²` among positions and last times.
* `CobordismGeneral.Values.sphereTuple`: the projections of the unit vectors.

## Main results

* `CobordismGeneral.Values.value_hemisphereMember_zero`, `value_upperMember_zero`: the start.
-/

open CategoryTheory Set Function Canon.Bordism Matrix
open CobordismLow.Opens (value mapValue)
open CobordismGeneral.Slices (slicedType)
open scoped unitInterval

noncomputable section

namespace CobordismGeneral.Values

variable {n : ℕ}

/-- Flipping commutes with pushing the values along a linear map. -/
theorem flipLast_map (L : Ambient (n + 1) →ₗ[ℝ] Ambient (n + 1))
    (x : (slicedType (n + 1)).Value) :
    flipLast ((slicedType (n + 1)).map L x) = (slicedType (n + 1)).map L (flipLast x) :=
  Prod.ext (funext fun _ ↦ (L.map_smul _ _).symm) rfl

variable {a : SimplexCategory}

/-- Vectors of `ℝⁿ⁺²` as positions and a last time. -/
def sphereIncl (n : ℕ) : (Fin (n + 1 + 1) → ℝ) →ₗ[ℝ] Ambient (n + 1) :=
  (inclLinear (n + 1) (n + 1)).toLinearMap.comp
    ((LinearMap.funLeft ℝ ℝ Fin.castSucc).prod
      ((LinearMap.single ℝ (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)).comp
        (LinearMap.proj (Fin.last (n + 1)))))

/-- The first positions and the last time. -/
def sphereCoords (e : Ambient (n + 1)) : Fin (n + 1 + 1) → ℝ :=
  Fin.snoc (fun a : Fin (n + 1) ↦ e.1 a) (e.2 (Fin.last n))

/-- An included vector, by its components. -/
theorem sphereIncl_apply (v : Fin (n + 1 + 1) → ℝ) :
    sphereIncl n v = inclLinear (n + 1) (n + 1)
      (fun a ↦ v a.castSucc, Pi.single (Fin.last n) (v (Fin.last (n + 1)))) :=
  rfl

/-- The coordinates of an included vector are the vector. -/
theorem sphereCoords_sphereIncl (v : Fin (n + 1 + 1) → ℝ) :
    sphereCoords (sphereIncl n v) = v := by
  have h := projLinear_inclLinear
    ((fun a : Fin (n + 1) ↦ v a.castSucc, Pi.single (Fin.last n) (v (Fin.last (n + 1)))) :
      (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ))
  rw [← sphereIncl_apply] at h
  funext j
  induction j using Fin.lastCases with
  | last =>
    simp only [sphereCoords, Fin.snoc_last]
    exact (congrFun (congrArg Prod.snd h) (Fin.last n)).trans (Pi.single_eq_same _ _)
  | cast a =>
    simp only [sphereCoords, Fin.snoc_castSucc]
    exact congrFun (congrArg Prod.fst h) a

/-- The heights of an included vector depend only on its heights. -/
theorem inclLinear_fst_congr {N : ℕ} (x : Fin N → ℝ) (t t' : Fin (n + 1) → ℝ) :
    (inclLinear (n + 1) N (x, t)).1 = (inclLinear (n + 1) N (x, t')).1 := by
  funext i
  by_cases h : i < N <;> simp [inclLinear, h]

/-- Reflecting the last time negates the last coordinate. -/
theorem sphereCoords_reflectTimes (e : Ambient (n + 1)) :
    sphereCoords (reflectTimes (Fin.last n) e) =
      fun j ↦ timeSign (Fin.last (n + 1)) j * sphereCoords e j := by
  funext j
  induction j using Fin.lastCases with
  | last => simp [sphereCoords]
  | cast a => simp [sphereCoords, timeSign_of_ne _ (Fin.castSucc_ne_last a)]

/-- Reflecting an included vector negates its last coordinate. -/
theorem reflectTimes_sphereIncl (v : Fin (n + 1 + 1) → ℝ) :
    reflectTimes (Fin.last n) (sphereIncl n v) =
      sphereIncl n (fun j ↦ timeSign (Fin.last (n + 1)) j * v j) := by
  simp only [sphereIncl_apply, timeSign_self, timeSign_of_ne _ (Fin.castSucc_ne_last _), one_mul]
  refine Prod.ext (inclLinear_fst_congr _ _ _) (funext fun r ↦ ?_)
  change timeSign (Fin.last n) r * (Pi.single (Fin.last n) (v (Fin.last (n + 1))) :
    Fin (n + 1) → ℝ) r = (Pi.single (Fin.last n) (-1 * v (Fin.last (n + 1))) : Fin (n + 1) → ℝ) r
  rcases eq_or_ne r (Fin.last n) with rfl | hr
  · simp
  · simp [Pi.single_eq_of_ne hr]

/-- The projections of the unit vectors on the hyperplane orthogonal to a unit vector. -/
def sphereTuple (z : Fin (n + 1 + 1) → ℝ) (j : Fin (n + 1 + 1)) : Ambient (n + 1) :=
  sphereIncl n (Pi.single j 1 - z j • z)

/-- The projections are kept by the reflection and the flip. -/
theorem flip_reflect_sphereTuple (z : Fin (n + 1 + 1) → ℝ) (j : Fin (n + 1 + 1)) :
    timeSign (Fin.last (n + 1)) j • reflectTimes (Fin.last n)
      (sphereTuple (fun i ↦ timeSign (Fin.last (n + 1)) i * z i) j) = sphereTuple z j := by
  rw [sphereTuple, sphereTuple, reflectTimes_sphereIncl, ← map_smul]
  refine congrArg _ (funext fun i ↦ ?_)
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  rcases eq_or_ne i j with rfl | hij
  · linear_combination (Pi.single (M := fun _ ↦ ℝ) i (1 : ℝ) i -
      timeSign (Fin.last (n + 1)) i * timeSign (Fin.last (n + 1)) i * (z i * z i)) *
        timeSign_mul_self (Fin.last (n + 1)) i -
      (z i * z i) * timeSign_mul_self (Fin.last (n + 1)) i
  · rw [Pi.single_eq_of_ne hij]
    linear_combination (-(timeSign (Fin.last (n + 1)) j * timeSign (Fin.last (n + 1)) j *
      (z j * z i))) * timeSign_mul_self (Fin.last (n + 1)) i -
        (z j * z i) * timeSign_mul_self (Fin.last (n + 1)) j

/-- A point of the hemisphere is its vector among positions and last times. -/
theorem point_hemisphere (u : Fin (n + 1) → ℝ) (τ : I) :
    (hemispherePatches n).point (0 : Fin 1) (u, τ) = sphereIncl n (bentDirection u 0) := by
  rw [bentDirection_zero]
  change inclLinear (n + 1) (n + 1) (capPosition (u, 1), capTimes (u, 1)) = _
  rw [sphereIncl_apply]
  refine congrArg _ (Prod.ext (funext fun i ↦ ?_) ?_)
  · simp [capPosition]
  · simp [capTimes]

/-- The rescaled derivative of stereographic coordinates on the tangential parts gives the
projections. -/
theorem deriv_bentPart_zero (u : Fin (n + 1) → ℝ) (j : Fin (n + 1 + 1)) :
    bentScale u 0 • inclLinear (n + 1) (n + 1)
        ((capPatches n).deriv (0 : Fin 1) (u, 1) (bentPart u 0 j)) =
      sphereTuple (bentDirection u 0) j := by
  have h : (1 : ℝ) + squareSum u ≠ 0 := by linarith [squareSum_nonneg u]
  rw [sphereTuple, sphereIncl_apply, ← map_smul]
  refine congrArg _ ?_
  rw [deriv_cap, Set.Icc.coe_one]
  induction j using Fin.lastCases with
  | cast a =>
    have hd : u ⬝ᵥ bentPart u 0 a.castSucc =
        u a * (1 - stereoFactor u * squareSum u) := by
      simp only [bentPart, Fin.snoc_castSucc, dotProduct_sub, dotProduct_single, dotProduct_smul,
        smul_eq_mul, squareSum]
      ring
    refine Prod.ext (funext fun i ↦ ?_) (funext fun r ↦ ?_)
    · simp only [hd]
      simp [bentPart, bentDirection, bentScale, bentMix, stereoFactor, capScale,
        Pi.single_apply, Fin.castSucc_inj]
      field_simp
      ring
    · simp only [hd]
      rcases eq_or_ne r (Fin.last n) with rfl | hr
      · simp [bentDirection, bentScale, bentMix, stereoFactor, capSlope,
          (Fin.castSucc_ne_last a).symm]
        field_simp
        ring
      · simp [Pi.single_eq_of_ne hr]
  | last =>
    have hd : u ⬝ᵥ bentPart u 0 (Fin.last (n + 1)) = stereoFactor u * squareSum u := by
      simp [bentPart, bentMix, dotProduct_smul, squareSum]
    refine Prod.ext (funext fun i ↦ ?_) (funext fun r ↦ ?_)
    · simp only [hd]
      simp [bentPart, bentDirection, bentScale, bentMix, stereoFactor, capScale]
      field_simp
      ring
    · simp only [hd]
      rcases eq_or_ne r (Fin.last n) with rfl | hr
      · simp [bentDirection, bentScale, bentMix, stereoFactor, capSlope]
        field_simp
        ring
      · simp [Pi.single_eq_of_ne hr]

/-- **At the start the lower hemisphere has the values of the sphere.** -/
theorem value_hemisphereMember_zero (g : C(Canon.TopologicalSimplex a.len, I))
    (p : (hemisphereMember (n := n) g).family.total) (hg : g p.1.2 = 0) :
    (value (hemisphereMember g) p).1 = sphereTuple (sphereCoords p.1.1) ∧
      (value (hemisphereMember g) p).2.1 = sphereCoords p.1.1 := by
  obtain ⟨i, u, hu, he⟩ := ((isPlaced_hemisphere n).mem_total_family_iff g p.1).1 p.2
  obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  rw [value_hemisphereMember g p hu he, ← he, point_hemisphere, sphereCoords_sphereIncl, hg]
  refine ⟨funext fun j ↦ ?_, ?_⟩
  · exact deriv_bentPart_zero u j
  · rfl

/-- **At the start the upper hemisphere has the values of the sphere.** -/
theorem value_upperMember_zero (g : C(Canon.TopologicalSimplex a.len, I))
    (p : (upperMember (n := n) g).family.total) (hg : g p.1.2 = 0) :
    (value (upperMember g) p).1 = sphereTuple (sphereCoords p.1.1) ∧
      (value (upperMember g) p).2.1 = sphereCoords p.1.1 := by
  obtain ⟨h₁, h₂⟩ := value_hemisphereMember_zero g
    ⟨_, (mem_total_reverseFamily (Fin.last n)).1 p.2⟩ hg
  have hz : sphereCoords (reversePoint (Fin.last n) p.1).1 =
      fun j ↦ timeSign (Fin.last (n + 1)) j * sphereCoords p.1.1 j :=
    sphereCoords_reflectTimes p.1.1
  refine ⟨funext fun j ↦ ?_, funext fun j ↦ ?_⟩
  · refine (congrArg (fun v ↦ timeSign (Fin.last (n + 1)) j •
      reflectTimes (Fin.last n) v) ((congrFun h₁ j).trans (congrArg (sphereTuple · j) hz))).trans ?_
    exact flip_reflect_sphereTuple _ j
  · refine (congrArg (timeSign (Fin.last (n + 1)) j * ·)
      ((congrFun h₂ j).trans (congrFun hz j))).trans ?_
    rw [← mul_assoc, timeSign_mul_self, one_mul]

end CobordismGeneral.Values
