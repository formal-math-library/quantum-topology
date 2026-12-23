import Canon.CobordismGeneral.Values.Proofs.CapBoundary.ShearedBounds
import Canon.CobordismGeneral.Values.Proofs.CapBoundary.TimeLift
import Canon.CobordismGeneral.Values.Proofs.CapBoundary.Collar

/-!
# The sheared cap

The time before the last of the moving cap and of the hemisphere with its path of values is zero,
so half of the first position is written there.  The lower and, reflected, the upper hemisphere
share what this needs.

## Main definitions

* `CobordismGeneral.Values.IsCapLike`: what the two families share.
* `CobordismGeneral.Values.shearBox`: the sheared box.

## Main results

* `CobordismGeneral.Values.isCapLike_capMember`, `isCapLike_hemisphereMember`.
* `CobordismGeneral.Values.IsCapLike.isLiftable`: the shear is allowed.
-/

open CategoryTheory Set Function Canon.Bordism
open Canon (TopologicalSimplex)
open CobordismLow (Patches MovingGrid)
open CobordismLow.Opens (value mapValue)
open CobordismGeneral.Slices (slicedType)
open scoped unitInterval

noncomputable section

namespace CobordismGeneral.Values

variable {j : ℕ} {a b : SimplexCategory}

/-- Families over the intervals of the cap whose earlier times are zero and whose first position
is below two, independent of the last time where that is about zero and the position small. -/
structure IsCapLike (τ : BordismFamily (j + 2) 1 (boxLen (j + 1)) a.len) : Prop where
  /-- The left ends are those of the cap. -/
  lo_eq : ∀ i v s, (τ.intervals i).lo v s = capLo i v
  /-- The right ends are those of the cap. -/
  hi_eq : ∀ i v s, (τ.intervals i).hi v s = capLo i v + 1
  /-- The times before the last are zero. -/
  time_eq_zero : ∀ p ∈ τ.total, ∀ i : Fin (j + 1), p.1.2 i.castSucc = 0
  /-- The first position is below two. -/
  abs_lt : ∀ p ∈ τ.total, |p.1.1 0| < 2
  /-- Over the upper interval of the last time a small first position is independent of it. -/
  band : ∀ p ∈ τ.total, -(1 / 2) ≤ p.1.2 (Fin.last (j + 1)) → |p.1.1 0| ≤ 1 / 4 → ∀ x y : ℝ,
    ∃ e ∈ verticalTangent τ.total p, e.1 0 = x ∧ e.2 (cutDir j) = 0 ∧
      e.2 (Fin.last (j + 1)) = y

/-- Families of patches with the parametrisation of the moving cap are cap-like. -/
theorem isCapLike_patchField {D : FieldType (j + 2)} {A : Patches I (j + 2) 1}
    (hA : A.IsPlaced (capGrid (j + 1))) {v : Fin A.num → (Fin (j + 2) → ℝ) × I → D.Value}
    (hv : ∀ i, ContinuousOn (v i) (A.dom i))
    (hv' : ∀ i, ∀ q ∈ A.dom i, D.IsAdmissible
      ((LinearMap.range (A.deriv i q).toLinearMap).map (inclLinear (j + 2) A.coords).toLinearMap)
        (v i q))
    (g : C(TopologicalSimplex a.len, I))
    (hpt : ∀ i q, q ∈ A.dom i → ∃ u : (Fin (j + 2) → ℝ) × I,
      capHeight (u.2 : ℝ) (squareSum u.1) < 1 / 2 ∧
      A.point i q = inclLinear (j + 2) (j + 2) ((capPatches (j + 1)).param (0 : Fin 1) u) ∧
      (LinearMap.range (A.deriv i q).toLinearMap).map (inclLinear (j + 2) A.coords).toLinearMap =
        (LinearMap.range ((capPatches (j + 1)).deriv (0 : Fin 1) u).toLinearMap).map
          (inclLinear (j + 2) (j + 2)).toLinearMap) :
    IsCapLike (patchField hA hv hv' g).family := by
  have key : ∀ p ∈ (patchField hA hv hv' g).family.total, ∃ u : (Fin (j + 2) → ℝ) × I,
      capHeight (u.2 : ℝ) (squareSum u.1) < 1 / 2 ∧
      p.1 = inclLinear (j + 2) (j + 2) (capPosition u, capTimes u) ∧
      verticalTangent (patchField hA hv hv' g).family.total p =
        (LinearMap.range ((capPatches (j + 1)).deriv (0 : Fin 1) u).toLinearMap).map
          (inclLinear (j + 2) (j + 2)).toLinearMap := fun p hp ↦ by
    obtain ⟨i, w, hw, he⟩ := (hA.mem_total_family_iff g p).1 hp
    obtain ⟨u, hu, hp', htan⟩ := hpt i _ hw
    refine ⟨u, hu, he.symm.trans hp', Eq.trans ?_ htan⟩
    exact (congrArg (fun M ↦ verticalTangent M p) (hA.total_family g)).trans
      (hA.verticalTangent_piece g _ trivial hw he)
  have hfst : ∀ (x : Fin (j + 2) → ℝ) (t : Fin (j + 2) → ℝ),
      (inclLinear (j + 2) (j + 2) (x, t)).1 0 = x 0 := fun x t ↦ by
    simp [inclLinear]
  refine ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun p hp i ↦ ?_, fun p hp ↦ ?_,
    fun p hp hl hx x y ↦ ?_⟩
  · obtain ⟨u, -, he, -⟩ := key p hp
    rw [he]
    exact capTimes_castSucc u i
  · obtain ⟨u, hu, he, -⟩ := key p hp
    rw [he, hfst]
    exact abs_capPosition_lt_two hu 0
  · obtain ⟨u, hu, he, htan⟩ := key p hp
    rw [he] at hl hx
    rw [hfst] at hx
    replace hl : -(1 / 2) ≤ capHeight (u.2 : ℝ) (squareSum u.1) :=
      hl.trans (capTimes_last u).le
    obtain ⟨w, hwx, hwy⟩ := exists_deriv_cap_eq hl hu hx x y
    rw [htan]
    refine ⟨_, Submodule.mem_map_of_mem ⟨w, rfl⟩, ?_, ?_, ?_⟩
    · exact (hfst _ _).trans hwx
    · change ((capPatches (j + 1)).deriv (0 : Fin 1) u w).2 (cutDir j) = 0
      rw [deriv_cap]
      exact Pi.single_eq_of_ne (Fin.castSucc_ne_last _) _
    · exact hwy

/-- The moving cap is cap-like. -/
theorem isCapLike_capMember (g : C(TopologicalSimplex a.len, I)) :
    IsCapLike (capMember (n := j + 1) g).family :=
  isCapLike_patchField (isPlaced_cap (j + 1)) _ _ g fun i q hq ↦ by
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact ⟨q, hq, rfl, rfl⟩

/-- The hemisphere is cap-like. -/
theorem isCapLike_hemisphereMember (g : C(TopologicalSimplex a.len, I)) :
    IsCapLike (hemisphereMember (n := j + 1) g).family :=
  isCapLike_patchField (isPlaced_hemisphere (j + 1)) _ _ g fun i q hq ↦ by
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact ⟨(q.1, 1), hq, rfl, rfl⟩

/-- The factor of the shear. -/
def halfShear (l : ℕ) : C(TopologicalSimplex l, ℝ) := ContinuousMap.const _ (1 / 2)

/-- The factor pulled back along a map of simplices is the factor. -/
theorem halfShear_comp (f : b ⟶ a) :
    (halfShear a.len).comp (TopologicalSimplex.map f) = halfShear b.len :=
  rfl

/-- The intervals of the cap avoid the times of size below one. -/
theorem capLo_gap (i : Fin (j + 1)) {t : ℝ} (ht : |t| < 1) :
    t ∈ Ioo (capLo i.castSucc 0) (capLo i.castSucc 1 + 1) ∧
      ∀ v : ℕ, t ∉ Icc (capLo i.castSucc v) (capLo i.castSucc v + 1) := by
  obtain ⟨h₁, h₂⟩ := _root_.abs_lt.1 ht
  simp only [capLo, Fin.lastCases_castSucc]
  refine ⟨⟨?_, ?_⟩, fun v h ↦ ?_⟩
  · norm_num; linarith
  · norm_num; linarith
  · obtain ⟨h₃, h₄⟩ := h
    rcases Nat.eq_zero_or_pos v with rfl | hv
    · norm_num at h₄; linarith
    · have : (1 : ℝ) ≤ v := by exact_mod_cast hv
      linarith

variable {τ : BordismFamily (j + 2) 1 (boxLen (j + 1)) a.len}

/-- An earlier direction is a direction before the last. -/
theorem exists_castSucc_of_lt {i : Fin (j + 2)} (h : i ≤ cutDir j) :
    ∃ i' : Fin (j + 1), i = i'.castSucc :=
  ⟨⟨i, Nat.lt_succ_of_le (show (i : ℕ) ≤ j from h)⟩, rfl⟩

/-- **A cap-like family may be sheared over its own intervals.** -/
theorem IsCapLike.isLiftable (h : IsCapLike τ) :
    IsLiftable (cutDir j) τ τ.intervals (halfShear a.len) := by
  refine IsLiftable.self one_pos (fun p hp ↦ h.time_eq_zero p hp _) (fun p hp ↦ ?_)
    (fun s t ht ↦ ?_) fun i hi p hp v ↦ ?_
  · have := h.abs_lt p hp
    rw [abs_mul, show halfShear a.len p.2 = 1 / 2 from rfl]
    norm_num
    linarith
  · simp only [h.lo_eq, h.hi_eq]
    exact ⟨(capLo_gap (Fin.last j) ht).1, fun v ↦ (capLo_gap (Fin.last j) ht).2 v⟩
  · obtain ⟨i', rfl⟩ := exists_castSucc_of_lt hi.le
    rw [h.time_eq_zero p hp i', h.lo_eq, h.hi_eq]
    exact (capLo_gap i' (by simp)).2 v

variable {D : FieldType (j + 2)}

/-- **The sheared box** of a cap-like family with a field. -/
def shearBox (τ : StructuredFamily (fieldStructure D) 1 (boxLen (j + 1)) a)
    (h : IsCapLike τ.family) : StructuredFamily (fieldStructure D) 1 (boxLen (j + 1)) a :=
  liftStructured τ h.isLiftable

/-- The tilt commutes with shearing a time before the last. -/
theorem tiltValue_map_liftTime (ε : ℝ) (hε : ε ≠ 0) (t : ℝ)
    (w : Fin (j + 2) → Ambient (j + 2)) :
    tiltValue ε hε ((frameType (j + 2) (j + 2)).map
        (liftTime (cutDir j) t : Ambient (j + 2) →ₗ[ℝ] Ambient (j + 2)) w) =
      (slicedType (j + 2)).map (liftTime (cutDir j) t : Ambient (j + 2) →ₗ[ℝ] Ambient (j + 2))
        (tiltValue ε hε w) := by
  have hlast : ∀ e : Ambient (j + 2), (liftTime (cutDir j) t e).2 (Fin.last (j + 1)) =
      e.2 (Fin.last (j + 1)) := fun e ↦ liftTime_snd_of_ne _ _ _ cutDir_ne_levelDir.symm
  refine Prod.ext (funext fun i ↦ ?_) (Subtype.ext (funext fun i ↦ ?_))
  · change (Fin.snoc (fun i ↦ liftTime (cutDir j) t (w i))
        (-ε⁻¹ • ∑ i, (liftTime (cutDir j) t (w i)).2 (Fin.last (j + 1)) •
          liftTime (cutDir j) t (w i)) : Fin (j + 2 + 1) → Ambient (j + 2)) i =
      liftTime (cutDir j) t ((Fin.snoc w (-ε⁻¹ • ∑ i, (w i).2 (Fin.last (j + 1)) • w i) :
        Fin (j + 2 + 1) → Ambient (j + 2)) i)
    induction i using Fin.lastCases with
    | last => simp [hlast, map_sum]
    | cast i => simp
  · change tiltVector ε (fun i ↦ liftTime (cutDir j) t (w i)) i = tiltVector ε w i
    induction i using Fin.lastCases with
    | last => simp
    | cast i => simp [hlast]

end CobordismGeneral.Values
