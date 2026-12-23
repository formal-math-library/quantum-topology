import Canon.CobordismGeneral.Values.Proofs.CapBoundary.SphereEdge

/-!
# The halves of the cut sphere

Below one half of the time of the cut the cut sphere is the start of the lower hemisphere, above
minus one half that of the upper one: both are reindexings of it along the parts of the row.
Reindexed at a vertex of a direction of the cube, or at an outer vertex of the row, the cut sphere
has no point left.

## Main definitions

* `CobordismGeneral.Values.lowerMaps`, `upperMaps`: the parts of the row.

## Main results

* `CobordismGeneral.Values.reindex_lowerMaps_sphereEdge`: the lower half.
* `CobordismGeneral.Values.reindex_upperMaps_sphereEdge`: the upper half.
* `CobordismGeneral.Values.total_reindex_sphereEdge_cube`, `total_reindex_sphereEdge_row`: no
  point at the vertices.
-/

open CategoryTheory Set Function Canon.Bordism Matrix
open CobordismLow.Opens (value basePoint)
open CobordismGeneral.Slices (slicedType)
open scoped unitInterval

noncomputable section

namespace CobordismGeneral.Values

variable {n : ℕ} {a : SimplexCategory}

/-- The point of the sphere under stereographic coordinates is a unit vector. -/
theorem dotProduct_bentDirection_zero (y : Fin (n + 1) → ℝ) :
    bentDirection y 0 ⬝ᵥ bentDirection y 0 = 1 := by
  have h : (1 : ℝ) + squareSum y ≠ 0 := by linarith [squareSum_nonneg y]
  rw [bentDirection_zero, dotProduct, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Pi.smul_apply, smul_eq_mul]
  rw [show ∑ i, capScale 1 (squareSum y) * y i * (capScale 1 (squareSum y) * y i) =
    capScale 1 (squareSum y) ^ 2 * squareSum y by
      rw [squareSum, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring]
  simp only [capScale, capHeight]
  field_simp
  ring

/-- A point of the sphere below the upper pole has stereographic coordinates. -/
theorem exists_bentDirection_eq {z : Fin (n + 1 + 1) → ℝ} (hz : z ⬝ᵥ z = 1)
    (h : z (Fin.last (n + 1)) < 1) : ∃ y : Fin (n + 1) → ℝ, bentDirection y 0 = z := by
  set t := z (Fin.last (n + 1))
  have ht : (1 : ℝ) - t ≠ 0 := by linarith
  refine ⟨(1 - t)⁻¹ • Fin.init z, ?_⟩
  have hsum : squareSum (Fin.init z) = 1 - t * t := by
    rw [dotProduct, Fin.sum_univ_castSucc] at hz
    change ∑ i : Fin (n + 1), z i.castSucc * z i.castSucc = _
    linarith
  have hS : squareSum ((1 - t)⁻¹ • Fin.init z) = (1 + t) / (1 - t) := by
    rw [squareSum, smul_dotProduct, dotProduct_smul, ← squareSum, hsum]
    simp only [smul_eq_mul]
    field_simp
    ring
  have h1 : (1 : ℝ) + (1 + t) / (1 - t) = 2 / (1 - t) := by field_simp; ring
  conv_rhs => rw [← Fin.snoc_init_self z]
  rw [bentDirection_zero, hS]
  refine congrArg₂ Fin.snoc ?_ ?_
  · rw [smul_smul, show capScale 1 ((1 + t) / (1 - t)) * (1 - t)⁻¹ = 1 by
      rw [capScale, h1]; field_simp; ring, one_smul]
  · change capHeight 1 ((1 + t) / (1 - t)) = t
    rw [capHeight, h1]
    field_simp
    ring

/-- **The hemisphere is the sphere below one half.** -/
theorem mem_total_hemisphereMember (g : C(Canon.TopologicalSimplex a.len, I))
    (p : Point (n + 1) a.len) :
    p ∈ (hemisphereMember (n := n) g).family.total ↔
      ∃ b : Fin (n + 1 + 1) → ℝ, b ⬝ᵥ b = 1 ∧ b (Fin.last (n + 1)) < 1 / 2 ∧
        p.1 = sphereIncl n b := by
  refine ((isPlaced_hemisphere n).mem_total_family_iff g p).trans ⟨?_, ?_⟩
  · rintro ⟨i, u, hu, he⟩
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    refine ⟨bentDirection u 0, dotProduct_bentDirection_zero u, ?_,
      he.symm.trans (point_hemisphere u (g p.2))⟩
    rw [bentDirection_zero, Fin.snoc_last]
    exact hu
  · rintro ⟨b, hb, hlt, hp⟩
    obtain ⟨y, rfl⟩ := exists_bentDirection_eq hb (by linarith)
    rw [bentDirection_zero, Fin.snoc_last] at hlt
    exact ⟨(0 : Fin 1), y, hlt, (point_hemisphere y (g p.2)).trans hp.symm⟩

/-- The last time of an included vector. -/
theorem sphereIncl_snd_last (b : Fin (n + 1 + 1) → ℝ) :
    (sphereIncl n b).2 (Fin.last n) = b (Fin.last (n + 1)) := by
  simp [sphereIncl_apply, inclLinear]

/-- **The upper hemisphere is the sphere above minus one half.** -/
theorem mem_total_upperMember (g : C(Canon.TopologicalSimplex a.len, I))
    (p : Point (n + 1) a.len) :
    p ∈ (upperMember (n := n) g).family.total ↔
      ∃ b : Fin (n + 1 + 1) → ℝ, b ⬝ᵥ b = 1 ∧ -(1 / 2) < b (Fin.last (n + 1)) ∧
        p.1 = sphereIncl n b := by
  have hflip : ∀ b : Fin (n + 1 + 1) → ℝ,
      (fun j ↦ timeSign (Fin.last (n + 1)) j * b j) ⬝ᵥ
        (fun j ↦ timeSign (Fin.last (n + 1)) j * b j) = b ⬝ᵥ b := fun b ↦
    Finset.sum_congr rfl fun j _ ↦ by
      rw [mul_mul_mul_comm, timeSign_mul_self, one_mul]
  refine (mem_total_reverseFamily (Fin.last n)).trans
    ((mem_total_hemisphereMember _ _).trans ⟨?_, ?_⟩)
  · rintro ⟨b, hb, hlt, he⟩
    refine ⟨_, (hflip b).trans hb, ?_, ?_⟩
    · rw [timeSign_self]
      linarith
    · have e := congrArg (reflectTimes (Fin.last n)) he
      rwa [reflectTimes_sphereIncl, show (reversePoint (Fin.last n) p).1 =
        reflectTimes (Fin.last n) p.1 from rfl, reflectTimes_reflectTimes] at e
  · rintro ⟨b, hb, hlt, he⟩
    refine ⟨_, (hflip b).trans hb, ?_,
      (congrArg (reflectTimes (Fin.last n)) he).trans (reflectTimes_sphereIncl b)⟩
    rw [timeSign_self]
    linarith

/-- The value of the cut sphere at a point is given by its coordinates. -/
theorem value_sphereEdge_coords (p : (sphereEdge n).family.total) :
    (value (sphereEdge n) p).1 = sphereTuple (sphereCoords p.1.1) ∧
      (value (sphereEdge n) p).2.1 = sphereCoords p.1.1 := by
  obtain ⟨b, hb, he⟩ := mem_total_sphereEdge.1 p.2
  rw [value_sphereEdge p hb he, he, sphereCoords_sphereIncl]
  exact ⟨rfl, rfl⟩

/-- A point of a reindexing of the cut sphere lies on the sphere, over the box. -/
theorem exists_of_mem_total_reindex_sphereEdge {m : ℕ} {k' : Fin (n + 1) → ℕ}
    {φ : Fin 1 → Option (Fin m)}
    {γ : ∀ r, Fin (k' r + 1) →o Fin (collarLen n r.castSucc + 1)} {f : a ⟶ SimplexCategory.mk 0}
    {p : Point (n + 1) a.len} (hp : p ∈ ((sphereEdge n).reindex φ γ f).family.total) :
    ∃ b : Fin (n + 1 + 1) → ℝ, b ⬝ᵥ b = 1 ∧ p.1 = sphereIncl n b ∧
      timeParam p ∈ (((sphereEdge n).reindex φ γ f).family.intervals).box := by
  obtain ⟨c, hbox, d, -, hd⟩ := mem_iUnion.1 hp
  obtain ⟨b, hb, he⟩ :=
    mem_total_sphereEdge.1 ((sphereEdge n).family.mem_total_of_mem_part hd)
  exact ⟨b, hb, he, hbox⟩

/-- A unit vector has entries between `-1` and `1`. -/
theorem mem_Icc_of_mem_sphere {b : Fin (n + 1 + 1) → ℝ} (hb : b ⬝ᵥ b = 1) (j : Fin (n + 1 + 1)) :
    b j ∈ Icc (-1 : ℝ) 1 := by
  have h : b j * b j ≤ b ⬝ᵥ b :=
    Finset.single_le_sum (fun i _ ↦ mul_self_nonneg (b i)) (Finset.mem_univ j)
  constructor <;> nlinarith

/-- **At a vertex of a direction of the cube no point is left.** -/
theorem total_reindex_sphereEdge_cube {m : ℕ} {k' : Fin (n + 1) → ℕ}
    (φ : Fin 1 → Option (Fin m))
    (γ : ∀ r, Fin (k' r + 1) →o Fin (collarLen n r.castSucc + 1)) (f : a ⟶ SimplexCategory.mk 0)
    (r : Fin n) (hr : γ r.castSucc 0 = γ r.castSucc (Fin.last _)) :
    ((sphereEdge n).reindex φ γ f).family.total = ∅ := by
  refine eq_empty_of_forall_notMem fun p hp ↦ ?_
  obtain ⟨b, -, he, hbox⟩ := exists_of_mem_total_reindex_sphereEdge hp
  obtain ⟨h₁, h₂⟩ := hbox r.castSucc
  change collarLo 1 r.castSucc.castSucc (γ r.castSucc 0) < p.1.2 r.castSucc at h₁
  change p.1.2 r.castSucc < collarHi 1 r.castSucc.castSucc (γ r.castSucc (Fin.last _)) at h₂
  rw [← hr] at h₂
  simp [he, sphereIncl_apply, inclLinear, collarLo, collarHi] at h₁ h₂
  obtain ⟨j, hj⟩ : ∃ j : ℕ, ((γ r.castSucc 0 : Fin _) : ℕ) = j := ⟨_, rfl⟩
  rw [hj] at h₁ h₂
  rcases Nat.eq_zero_or_pos j with rfl | h
  · norm_num at h₂
  · have : (1 : ℝ) ≤ j := by exact_mod_cast h
    linarith

/-- **At an outer vertex of the row no point is left.** -/
theorem total_reindex_sphereEdge_row {m : ℕ} {k' : Fin (n + 1) → ℕ}
    (φ : Fin 1 → Option (Fin m))
    (γ : ∀ r, Fin (k' r + 1) →o Fin (collarLen n r.castSucc + 1)) (f : a ⟶ SimplexCategory.mk 0)
    (hr : γ (Fin.last n) 0 = γ (Fin.last n) (Fin.last _))
    (h : (γ (Fin.last n) 0 : ℕ) ≠ 1) :
    ((sphereEdge n).reindex φ γ f).family.total = ∅ := by
  refine eq_empty_of_forall_notMem fun p hp ↦ ?_
  obtain ⟨b, hb, he, hbox⟩ := exists_of_mem_total_reindex_sphereEdge hp
  obtain ⟨h₁, h₂⟩ := hbox (Fin.last n)
  change collarLo 1 (cutDir n) (γ (Fin.last n) 0) < p.1.2 (Fin.last n) at h₁
  change p.1.2 (Fin.last n) < collarHi 1 (cutDir n) (γ (Fin.last n) (Fin.last _)) at h₂
  rw [← hr] at h₂
  obtain ⟨j, hj⟩ : ∃ j : ℕ, ((γ (Fin.last n) 0 : Fin _) : ℕ) = j := ⟨_, rfl⟩
  rw [hj] at h
  simp [he, sphereIncl_snd_last, collarLo, collarHi] at h₁ h₂
  rw [hj] at h₁ h₂
  obtain ⟨hb₁, hb₂⟩ := mem_Icc_of_mem_sphere hb (Fin.last (n + 1))
  rcases Nat.eq_zero_or_pos j with rfl | h'
  · norm_num at h₂
    linarith
  · have : (2 : ℝ) ≤ j := by exact_mod_cast (show 2 ≤ j by omega)
    linarith

/-- The cut has at least one edge in each direction. -/
theorem one_le_collarLen (r : Fin (n + 1)) : 1 ≤ collarLen n r.castSucc := by
  induction r using Fin.lastCases <;> simp [collarLen]

/-- The entries below the middle of the cut. -/
def lowerMaps (n : ℕ) (r : Fin (n + 1)) :
    Fin (boxLen n r + 1) →o Fin (collarLen n r.castSucc + 1) :=
  ⟨fun j ↦ ⟨j, by
      have : 1 ≤ collarLen n r.castSucc := one_le_collarLen r
      have : (j : ℕ) < 1 + 1 := j.2
      omega⟩, fun _ _ h ↦ h⟩

/-- The entries above the middle of the cut. -/
def upperMaps (n : ℕ) (r : Fin (n + 1)) :
    Fin (boxLen n r + 1) →o Fin (collarLen n r.castSucc + 1) :=
  ⟨fun j ↦ ⟨collarLen n r.castSucc - 1 + j, by
      have : 1 ≤ collarLen n r.castSucc := one_le_collarLen r
      have : (j : ℕ) < 1 + 1 := j.2
      omega⟩, fun i j (h : (i : ℕ) ≤ j) ↦ Nat.add_le_add_left h _⟩

/-- The entry of a lower map. -/
@[simp]
theorem lowerMaps_val (r : Fin (n + 1)) (j : Fin (boxLen n r + 1)) :
    (lowerMaps n r j : ℕ) = j := rfl

/-- The intervals below the middle. -/
theorem lower_intervals (r : Fin (n + 1)) (j : Fin (boxLen n r + 1)) :
    collarLo 1 r.castSucc (lowerMaps n r j) = capLo r j ∧
      collarHi 1 r.castSucc (lowerMaps n r j) = capLo r j + 1 := by
  induction r using Fin.lastCases <;> constructor <;> simp [collarLo, collarHi, capLo] <;> ring

/-- The intervals above the middle are those below it negated, in the direction of the cut. -/
theorem upper_intervals_last (j : Fin 2) :
    collarLo 1 (cutDir n) (upperMaps n (Fin.last n) j) =
        -(capLo (Fin.last n) (j.rev : Fin 2) + 1) ∧
      collarHi 1 (cutDir n) (upperMaps n (Fin.last n) j) =
        -capLo (Fin.last n) (j.rev : Fin 2) := by
  have e : ((upperMaps n (Fin.last n) j : Fin _) : ℕ) = 1 + j := by
    change collarLen n (cutDir n) - 1 + (j : ℕ) = _
    simp [collarLen]
  simp only [collarLo, collarHi, capLo, cutDir, Fin.lastCases_castSucc, Fin.lastCases_last]
  rw [e]
  fin_cases j <;> norm_num

/-- The intervals above the middle in the other directions. -/
theorem upper_intervals_cast (r : Fin n) (j : Fin 2) :
    collarLo 1 r.castSucc.castSucc (upperMaps n r.castSucc j) = capLo r.castSucc j ∧
      collarHi 1 r.castSucc.castSucc (upperMaps n r.castSucc j) = capLo r.castSucc j + 1 := by
  have e : ((upperMaps n r.castSucc j : Fin _) : ℕ) = j := by
    change collarLen n r.castSucc.castSucc - 1 + (j : ℕ) = _
    simp [collarLen]
  simp only [collarLo, collarHi, capLo, Fin.lastCases_castSucc]
  rw [e]
  constructor <;> ring

/-- With one label the union of the parts is the part. -/
theorem mem_total_iff_mem_part {k : Fin (n + 1) → ℕ} (τ : BordismFamily (n + 1) 1 k a.len)
    (q : Point (n + 1) a.len) : q ∈ τ.total ↔ q ∈ τ.part 0 :=
  ⟨fun h ↦ by obtain ⟨c, hc⟩ := mem_iUnion.1 h; rwa [Subsingleton.elim c 0] at hc,
    fun h ↦ τ.mem_total_of_mem_part h⟩

/-- **Below the middle of the row the cut sphere is the start of the lower hemisphere.** -/
theorem reindex_lowerMaps_sphereEdge :
    (sphereEdge n).reindex some (lowerMaps n) (𝟙 (SimplexCategory.mk 0)) =
      hemisphereMember (ContinuousMap.const _ 0) := by
  have hI : ((sphereEdge n).reindex some (lowerMaps n)
      (𝟙 (SimplexCategory.mk 0))).family.intervals = (hemisphereMember (n := n)
        (a := SimplexCategory.mk 0) (ContinuousMap.const _ 0)).family.intervals :=
    funext fun r ↦ IntervalFamily.ext
      (funext fun j ↦ funext fun _ ↦ (lower_intervals r j).1)
      (funext fun j ↦ funext fun _ ↦ (lower_intervals r j).2)
  refine StructuredFamily.eq_of_value_eq
    (BordismFamily.ext hI (funext fun β ↦ Set.ext fun p ↦ ?_)) fun p hp hp' ↦ ?_
  · obtain rfl : β = 0 := Subsingleton.elim _ _
    rw [← mem_total_iff_mem_part (hemisphereMember (ContinuousMap.const _ 0)).family]
    refine ⟨fun h ↦ (mem_total_hemisphereMember _ p).2 ?_, fun h ↦ ?_⟩
    · obtain ⟨b, hb, he, hbox⟩ := exists_of_mem_total_reindex_sphereEdge
        (BordismFamily.mem_total_of_mem_part _ h)
      rw [hI] at hbox
      refine ⟨b, hb, ?_, he⟩
      have h' : p.1.2 (Fin.last n) < capLo (Fin.last n) 1 + 1 := (hbox (Fin.last n)).2
      rw [he, sphereIncl_snd_last] at h'
      simp [capLo] at h'
      linarith
    · refine ⟨?_, 0, rfl, ?_⟩
      · change timeParam p ∈
          (((sphereEdge n).reindex some (lowerMaps n) (𝟙 _)).family.intervals).box
        rw [hI]
        exact ((hemisphereMember (n := n) (ContinuousMap.const _ 0)).family.isBordismFamily 0
          ).mem_box p ((mem_total_iff_mem_part _ p).1 h)
      · obtain ⟨b, hb, -, he⟩ := (mem_total_hemisphereMember _ p).1 h
        exact (mem_total_iff_mem_part _ _).1 (mem_total_sphereEdge.2 ⟨b, hb, he⟩)
  · obtain ⟨h₁, h₂⟩ := value_sphereEdge_coords
      (basePoint (sphereEdge n) some (lowerMaps n) (𝟙 (SimplexCategory.mk 0)) ⟨p, hp⟩)
    obtain ⟨k₁, k₂⟩ := value_hemisphereMember_zero (ContinuousMap.const _ 0) ⟨p, hp'⟩ rfl
    exact Prod.ext (h₁.trans k₁.symm) (Subtype.ext (h₂.trans k₂.symm))

/-- **Above the middle of the row the cut sphere is the start of the upper hemisphere.** -/
theorem reindex_upperMaps_sphereEdge :
    (sphereEdge n).reindex some (upperMaps n) (𝟙 (SimplexCategory.mk 0)) =
      upperMember (ContinuousMap.const _ 0) := by
  have hI : ((sphereEdge n).reindex some (upperMaps n)
      (𝟙 (SimplexCategory.mk 0))).family.intervals = (upperMember (n := n)
        (a := SimplexCategory.mk 0) (ContinuousMap.const _ 0)).family.intervals :=
    funext fun r ↦ by
      change _ = reverseGrid (Fin.last n) ((capGrid n).grid (ContinuousMap.const _ 0)) r
      induction r using Fin.lastCases with
      | last =>
        rw [reverseGrid_self]
        exact IntervalFamily.ext
          (funext fun j ↦ funext fun _ ↦ (upper_intervals_last j).1)
          (funext fun j ↦ funext fun _ ↦ (upper_intervals_last j).2)
      | cast r =>
        rw [reverseGrid_of_ne _ _ (Fin.castSucc_ne_last r)]
        exact IntervalFamily.ext
          (funext fun j ↦ funext fun _ ↦ (upper_intervals_cast r j).1)
          (funext fun j ↦ funext fun _ ↦ (upper_intervals_cast r j).2)
  refine StructuredFamily.eq_of_value_eq
    (BordismFamily.ext hI (funext fun β ↦ Set.ext fun p ↦ ?_)) fun p hp hp' ↦ ?_
  · obtain rfl : β = 0 := Subsingleton.elim _ _
    rw [← mem_total_iff_mem_part (upperMember (ContinuousMap.const _ 0)).family]
    refine ⟨fun h ↦ (mem_total_upperMember _ p).2 ?_, fun h ↦ ?_⟩
    · obtain ⟨b, hb, he, hbox⟩ := exists_of_mem_total_reindex_sphereEdge
        (BordismFamily.mem_total_of_mem_part _ h)
      rw [hI] at hbox
      refine ⟨b, hb, ?_, he⟩
      have h' := ((timeParam_mem_box_reverseGrid (Fin.last n) _ p).1 hbox (Fin.last n)).2
      change timeSign (Fin.last n) (Fin.last n) * p.1.2 (Fin.last n) <
        capLo (Fin.last n) 1 + 1 at h'
      rw [he, sphereIncl_snd_last, timeSign_self] at h'
      simp [capLo] at h'
      linarith
    · refine ⟨?_, 0, rfl, ?_⟩
      · change timeParam p ∈
          (((sphereEdge n).reindex some (upperMaps n) (𝟙 _)).family.intervals).box
        rw [hI]
        exact ((upperMember (n := n) (ContinuousMap.const _ 0)).family.isBordismFamily 0
          ).mem_box p ((mem_total_iff_mem_part _ p).1 h)
      · obtain ⟨b, hb, -, he⟩ := (mem_total_upperMember _ p).1 h
        exact (mem_total_iff_mem_part _ _).1 (mem_total_sphereEdge.2 ⟨b, hb, he⟩)
  · obtain ⟨h₁, h₂⟩ := value_sphereEdge_coords
      (basePoint (sphereEdge n) some (upperMaps n) (𝟙 (SimplexCategory.mk 0)) ⟨p, hp⟩)
    obtain ⟨k₁, k₂⟩ := value_upperMember_zero (ContinuousMap.const _ 0) ⟨p, hp'⟩ rfl
    exact Prod.ext (h₁.trans k₁.symm) (Subtype.ext (h₂.trans k₂.symm))

end CobordismGeneral.Values
