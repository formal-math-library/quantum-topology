/-
The piecewise linear motions between the regions.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.PlaneCorners
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.PlaneStage
import Canon.Lemmas.Brouwer.InvarianceOfDomain

/-!
# The motion from the reference to a region

The regions of `g` slots differ in their two apexes only.  A move of the upper apex over the fan
of the corners followed by one of the lower apex, through the half turn, takes every triangle
linearly to the triangle with the new apex, and the same with the apexes exchanged takes it back.
So the straight points of the regions correspond, and so do interiors and slits.

## Main definitions

* `FieldTheoryResults.Orbifold.planeMap`: the two moves.

## Main results

* `FieldTheoryResults.Orbifold.planeMap_triangle`: it moves the two apexes.
* `FieldTheoryResults.Orbifold.mem_regionInside_iff`: the insides correspond.
-/

open Set Filter Topology
open DefectTQFT.SurgeryHQFT.OpenBook DefectTQFT.SurgeryHQFT.OpenBook.Model
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (slots)

noncomputable section

namespace FieldTheoryResults.Orbifold

open FieldTheoryResults.Orbifold.Fan (IsFan hat move)

variable {n g a : ℕ} {S T S' T' : ℂ}

/-- **The two moves**: of the apex above from `S` to `T`, then, through the half turn, of the
turned apex below from `S'` to `T'`. -/
def planeMap (g : ℕ) (S T S' T' p : ℂ) : ℂ :=
  refl g (move S' corner (2 * g + 1) T' 0 0 (refl g (move S corner (2 * g + 1) T 0 0 p)))

theorem move_of_hat_nonpos {p : ℂ} (hp : hat S corner (2 * g + 1) 0 p ≤ 0) :
    move S corner (2 * g + 1) T 0 0 p = p := by
  rw [move, Fan.softPos_zero, max_eq_left hp, zero_smul, add_zero]

/-- The half turn of a triangle. -/
theorem refl_triangle (A : ℂ) {i : ℕ} (hi : i < 2 * g + 1) {α β γ : ℝ} (hsum : α + β + γ = 1) :
    refl g (α • A + β • corner i + γ • corner (i + 1)) = α • refl g A +
      γ • corner (2 * g + 1 - (i + 1)) + β • corner (2 * g + 1 - (i + 1) + 1) := by
  rw [refl_comb hsum, refl_corner hi.le, refl_corner (show i + 1 ≤ 2 * g + 1 by omega),
    show 2 * g + 1 - (i + 1) + 1 = 2 * g + 1 - i by omega]
  abel

/-- **A turned triangle is under the fan.** -/
theorem hat_refl_triangle (hS : IsFan S corner (2 * g + 1)) (hT : IsFan T corner (2 * g + 1))
    {i : ℕ} (hi : i < 2 * g + 1) {α β γ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hsum : α + β + γ = 1) :
    hat S corner (2 * g + 1) 0 (refl g (α • T + β • corner i + γ • corner (i + 1))) ≤ 0 ∧
      (0 < α → hat S corner (2 * g + 1) 0
        (refl g (α • T + β • corner i + γ • corner (i + 1))) < 0) := by
  rw [refl_triangle T hi hsum]
  set j := 2 * g + 1 - (i + 1) with hj
  have h := hT.below (i + 1) hi
  have e : corner j = refl g (corner (i + 1)) := (refl_corner hi).symm
  have hre : (α • refl g T + γ • corner j + β • corner (j + 1)).re -
      ((α + γ) • corner j + β • corner (j + 1)).re = α * ((corner (i + 1)).re - T.re) := by
    simp [e, refl_re]
    ring
  have him : ((α + γ) • corner j + β • corner (j + 1)).im -
      (α • refl g T + γ • corner j + β • corner (j + 1)).im =
        α * (T.im - (corner (i + 1)).im) := by
    simp [e, refl_im]
    ring
  have key := hS.hat_below (p := α • refl g T + γ • corner j + β • corner (j + 1))
    (show j < 2 * g + 1 by omega) (b := α + γ) (c := β) (by linarith) hβ (by linarith)
    (by rw [hre, him, abs_mul, abs_of_nonneg hα]; exact mul_le_mul_of_nonneg_left h.le hα)
  refine ⟨key.1, fun hpos => key.2 ?_⟩
  rw [hre, him, abs_mul, abs_of_nonneg hα]
  exact mul_lt_mul_of_pos_left h hpos

/-- **The two moves move the two apexes.** -/
theorem planeMap_triangle (hS : IsFan S corner (2 * g + 1)) (hT : IsFan T corner (2 * g + 1))
    (hS' : IsFan S' corner (2 * g + 1)) (b : Bool) {i : ℕ} (hi : i < 2 * g + 1) {α β γ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hsum : α + β + γ = 1) :
    planeMap g S T S' T'
        (α • (if b then S else refl g S') + β • corner i + γ • corner (i + 1)) =
      α • (if b then T else refl g T') + β • corner i + γ • corner (i + 1) := by
  cases b
  · simp only [Bool.false_eq_true, if_false]
    set j := 2 * g + 1 - (i + 1) with hj
    have e : refl g (α • S' + γ • corner j + β • corner (j + 1)) =
        α • refl g S' + β • corner i + γ • corner (i + 1) := by
      rw [refl_triangle S' (show j < 2 * g + 1 by omega) (by linarith),
        show 2 * g + 1 - (j + 1) = i by omega]
    have hj' : j < 2 * g + 1 := by omega
    have h := hat_refl_triangle hS hS' hj' hα hγ hβ (by linarith)
    rw [planeMap, ← e, move_of_hat_nonpos h.1, refl_refl,
      hS'.move_triangle T' hj' hα hγ hβ (by linarith),
      refl_triangle T' hj' (by linarith), show 2 * g + 1 - (j + 1) = i by omega]
  · simp only [if_true]
    rw [planeMap, hS.move_triangle T hi hα hβ hγ hsum,
      move_of_hat_nonpos (hat_refl_triangle hS' hT hi hα hβ hγ hsum).1, refl_refl]

theorem continuous_planeMap : Continuous (planeMap g S T S' T') := by
  have h : ∀ A B : ℂ, Continuous (move A corner (2 * g + 1) B 0 0) := fun A B =>
    Fan.continuous_move continuous_const continuous_const continuous_id continuous_const
  have hr : Continuous (refl g) := continuous_const.sub continuous_id
  exact hr.comp ((h S' T').comp (hr.comp (h S T)))

/-! ### The straight points of the regions -/

/-- The upper apex at the reference. -/
def refTop (g : ℕ) : ℂ :=
  apexAt (g + 2) 1 true

theorem shift_one : shift 1 = 0 := by simp [shift]

theorem isFan_refTop : IsFan (refTop g) corner (2 * g + 1) :=
  isFan_corner le_rfl (by omega)

/-- The turned lower apex. -/
theorem isFan_refl_apexAt (ha : 1 ≤ a) (hn : a + g < n) :
    IsFan (refl g (apexAt n a false)) corner (2 * g + 1) :=
  isFan_of_high (apexAt_high ha hn).2.2

/-- The apexes of a region, from the two fans. -/
theorem apexAt_eq (b : Bool) : apexAt n a b =
    if b then apexAt n a true else refl g (refl g (apexAt n a false)) := by
  cases b <;> simp [refl_refl]

theorem apexAt_ref_eq (b : Bool) :
    apexAt (g + 2) 1 b = if b then refTop g else refl g (refTop g) := by
  cases b <;> simp [refTop, refl_apexAt_ref]

/-- The weights of a point of a triangle, by the apex and the two corners. -/
theorem triWeight_mem (x : RegionIndex g) (q : stdSimplex ℝ (Fin 3)) :
    0 ≤ q (triOrder x 0) ∧ 0 ≤ q (triOrder x 1) ∧ 0 ≤ q (triOrder x 2) :=
  ⟨stdSimplex.zero_le q _, stdSimplex.zero_le q _, stdSimplex.zero_le q _⟩

/-- **The motion from the reference**, for apexes on the way. -/
theorem planeMap_regionPoint (h₀ : 1 + g ≤ g + 2) (hT : IsFan T corner (2 * g + 1))
    (x : RegionIndex g) (q : stdSimplex ℝ (Fin 3)) :
    planeMap g (refTop g) T (refTop g) T' (regionPoint h₀ x q) =
      q (triOrder x 0) • (if triUp x then T else refl g T') +
        q (triOrder x 1) • corner (triPiece x) + q (triOrder x 2) • corner (triPiece x + 1) := by
  obtain ⟨hα, hβ, hγ⟩ := triWeight_mem x q
  rw [regionPoint_eq h₀ le_rfl (by omega), shift_one, zero_add, apexAt_ref_eq]
  exact planeMap_triangle isFan_refTop hT isFan_refTop _ (triPiece_lt x) hα hβ hγ
    (sum_triOrder x q)

/-- To the region from the slot `a`. -/
theorem planeMap_forward (h₀ : 1 + g ≤ g + 2) (h : a + g ≤ n) (ha : 1 ≤ a) (hn : a + g < n)
    (x : RegionIndex g) (q : stdSimplex ℝ (Fin 3)) :
    shift a + planeMap g (refTop g) (apexAt n a true) (refTop g) (refl g (apexAt n a false))
      (regionPoint h₀ x q) = regionPoint h x q := by
  rw [planeMap_regionPoint h₀ (isFan_corner ha hn), ← apexAt_eq, regionPoint_eq h ha hn]

/-- And back. -/
theorem planeMap_backward (h₀ : 1 + g ≤ g + 2) (h : a + g ≤ n) (ha : 1 ≤ a) (hn : a + g < n)
    (x : RegionIndex g) (q : stdSimplex ℝ (Fin 3)) :
    planeMap g (apexAt n a true) (refTop g) (refl g (apexAt n a false)) (refTop g)
      (regionPoint h x q - shift a) = regionPoint h₀ x q := by
  obtain ⟨hα, hβ, hγ⟩ := triWeight_mem x q
  rw [regionPoint_eq h ha hn, add_sub_cancel_left, apexAt_eq (g := g) (triUp x),
    planeMap_triangle (isFan_corner ha hn) isFan_refTop (isFan_refl_apexAt ha hn) _
      (triPiece_lt x) hα hβ hγ (sum_triOrder x q),
    regionPoint_eq h₀ le_rfl (by omega), shift_one, zero_add, apexAt_ref_eq]

/-- A continuous map with a continuous left inverse on a set takes its interior inside. -/
theorem mem_interior_of_leftInvOn {f f' : ℂ → ℂ} {S S' : Set ℂ} (hf : Continuous f)
    (h : MapsTo f S S') (h' : LeftInvOn f' f S) {z : ℂ} (hz : z ∈ interior S) :
    f z ∈ interior S' :=
  interior_maximal (image_subset_iff.2 fun _ hy => h (interior_subset hy))
    (Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl isOpen_interior hf.continuousOn
      (h'.injOn.mono interior_subset)) (mem_image_of_mem f hz)

/-- The interiors of the regions correspond. -/
theorem mem_interior_regionSet_iff (h₀ : 1 + g ≤ g + 2) (h : a + g ≤ n) (ha : 1 ≤ a)
    (hn : a + g < n) (x : RegionIndex g) (q : stdSimplex ℝ (Fin 3)) :
    regionPoint h x q ∈ interior (regionSet h) ↔
      regionPoint h₀ x q ∈ interior (regionSet h₀) := by
  set f := fun p => shift a +
    planeMap g (refTop g) (apexAt n a true) (refTop g) (refl g (apexAt n a false)) p
  set f' := fun p => planeMap g (apexAt n a true) (refTop g) (refl g (apexAt n a false))
    (refTop g) (p - shift a)
  have hf : ∀ x q, f (regionPoint h₀ x q) = regionPoint h x q := planeMap_forward h₀ h ha hn
  have hf' : ∀ x q, f' (regionPoint h x q) = regionPoint h₀ x q := planeMap_backward h₀ h ha hn
  constructor <;> intro hz
  · rw [← hf' x q]
    refine mem_interior_of_leftInvOn (f := f') (f' := f)
      (continuous_planeMap.comp (continuous_id.sub continuous_const)) ?_ ?_ hz
    · intro p hp
      obtain ⟨y, r, rfl⟩ := mem_iUnion.1 hp
      exact mem_iUnion.2 ⟨y, r, (hf' y r).symm⟩
    · intro p hp
      obtain ⟨y, r, rfl⟩ := mem_iUnion.1 hp
      rw [hf', hf]
  · rw [← hf x q]
    refine mem_interior_of_leftInvOn (f := f) (f' := f')
      (continuous_const.add continuous_planeMap) ?_ ?_ hz
    · intro p hp
      obtain ⟨y, r, rfl⟩ := mem_iUnion.1 hp
      exact mem_iUnion.2 ⟨y, r, (hf y r).symm⟩
    · intro p hp
      obtain ⟨y, r, rfl⟩ := mem_iUnion.1 hp
      rw [hf, hf']

/-- The points of the two corners' edge of a triangle that are on slits. -/
theorem exists_mem_slit_iff (h : a + g ≤ n) (ha : 1 ≤ a) (hn : a + g < n) (x : RegionIndex g)
    (q : stdSimplex ℝ (Fin 3)) :
    (∃ k, regionPoint h x q ∈
      segment ℝ (position (slots n) (.leftEnd k)) (position (slots n) (.rightEnd k))) ↔
    q (triOrder x 0) = 0 ∧
      (q (triOrder x 1) = 0 ∨ q (triOrder x 2) = 0 ∨ Odd (triPiece x)) := by
  refine ⟨fun ⟨k, hk⟩ => regionPoint_mem_slit h ha hn hk, fun ⟨h0, hc⟩ => ?_⟩
  have hsum := sum_triOrder x q
  rw [regionPoint_eq h ha hn, h0, zero_smul, zero_add]
  rw [h0, zero_add] at hsum
  obtain ⟨-, hβ, hγ⟩ := triWeight_mem x q
  have hL : ∀ k (hk : k ≤ g), shift a + corner (2 * k + 1) =
      position (slots n) (.leftEnd ⟨a + k, by omega⟩) := fun k _ => by
    rw [corner_two_mul_add_one]
    simp [position, slots, shift]
    ring
  have hR : ∀ k (hk : k ≤ g), shift a + corner (2 * k) =
      position (slots n) (.rightEnd ⟨a + k - 1, by omega⟩) := fun k _ => by
    rw [corner_two_mul]
    simp [position, slots, shift, Nat.cast_sub (show 1 ≤ a + k by omega)]
    ring
  have hend : ∀ j ≤ 2 * g + 1, ∃ k, shift a + corner j ∈
      segment ℝ (position (slots n) (.leftEnd k)) (position (slots n) (.rightEnd k)) := by
    intro j hj
    rcases Nat.even_or_odd' j with ⟨k, rfl | rfl⟩
    · exact ⟨_, by rw [hR k (by omega)]; exact right_mem_segment ℝ _ _⟩
    · exact ⟨_, by rw [hL k (by omega)]; exact left_mem_segment ℝ _ _⟩
  have hlt := triPiece_lt x
  rcases hc with h1 | h2 | hodd
  · rw [h1, zero_add] at hsum
    simp only [h1, hsum, zero_smul, one_smul, zero_add]
    exact hend _ (by omega)
  · rw [h2, add_zero] at hsum
    simp only [h2, hsum, zero_smul, one_smul, add_zero]
    exact hend _ hlt.le
  · obtain ⟨k, hk⟩ := hodd
    refine ⟨⟨a + k, by omega⟩, q (triOrder x 1), q (triOrder x 2), hβ, hγ, hsum, ?_⟩
    have e : (⟨a + k, by omega⟩ : Fin n) = ⟨a + (k + 1) - 1, by omega⟩ := Fin.ext (by simp)
    rw [← hL k (by omega), e, ← hR (k + 1) (by omega), hk,
      show 2 * k + 1 + 1 = 2 * (k + 1) by ring]
    simp only [Complex.real_smul]
    have hs : (q (triOrder x 1) : ℂ) + q (triOrder x 2) = 1 := by exact_mod_cast hsum
    linear_combination shift a * hs

/-- The interior of a region is inside the hexagon. -/
theorem hexSize_lt_one_of_mem_interior (h : a + g ≤ n) {z : ℂ}
    (hz : z ∈ interior (regionSet h)) : hexSize n (z - mid n) < 1 := by
  set v := z - mid n
  have hlim : Tendsto (fun u : ℝ => z + u • v) (𝓝 0) (𝓝 z) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
    (hlim.eventually (mem_interior_iff_mem_nhds.1 hz))
  obtain ⟨x, q, e⟩ := mem_iUnion.1
    (hball (y := ε / 2) (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]; linarith))
  have h' : hexSize n (z + (ε / 2) • v - mid n) ≤ 1 := e ▸ regionPoint_mem_hexagon h x q
  rw [show z + (ε / 2) • v - (mid n : ℂ) = (1 + ε / 2) • v by
    simp [v, Complex.real_smul]; ring, hexSize_smul _ (by linarith)] at h'
  nlinarith

/-- **The insides of the regions correspond.** -/
theorem mem_regionInside_iff (h₀ : 1 + g ≤ g + 2) (h : a + g ≤ n) (ha : 1 ≤ a) (hn : a + g < n)
    (x : RegionIndex g) (q : stdSimplex ℝ (Fin 3)) :
    regionPoint h x q ∈ regionInside h ↔ regionPoint h₀ x q ∈ regionInside h₀ := by
  simp only [regionInside, Cell.straightDomain, mem_inter_iff, mem_ofPred_eq, ← not_exists,
    exists_mem_slit_iff h ha hn, exists_mem_slit_iff h₀ le_rfl (show 1 + g < g + 2 by omega),
    mem_interior_regionSet_iff h₀ h ha hn]
  constructor
  · rintro ⟨hi, -, hs⟩
    exact ⟨hi, hexSize_lt_one_of_mem_interior h₀ hi, hs⟩
  · rintro ⟨hi, -, hs⟩
    exact ⟨hi, hexSize_lt_one_of_mem_interior h
      ((mem_interior_regionSet_iff h₀ h ha hn x q).2 hi), hs⟩

/-- The height of the reference region. -/
theorem abs_im_regionPoint_le (h₀ : 1 + g ≤ g + 2) (x : RegionIndex g)
    (q : stdSimplex ℝ (Fin 3)) : |(regionPoint h₀ x q).im| ≤ (refTop g).im := by
  obtain ⟨hα, hβ, hγ⟩ := triWeight_mem x q
  have hT : (refTop g).im = peak (g + 2) := by simp [refTop, apexAt]
  have hp := one_lt_peak (g + 2)
  have h1 := (corner_bounds (triPiece_lt x).le).2.2
  have h2 := (corner_bounds (triPiece_lt x)).2.2
  have hA : |(apexAt (g + 2) 1 (triUp x)).im| ≤ (refTop g).im := by
    rw [hT]
    cases triUp x <;> simp [apexAt, abs_of_pos (show 0 < peak (g + 2) by linarith)]
  rw [regionPoint_eq h₀ le_rfl (by omega), shift_one, zero_add, Complex.add_im, Complex.add_im,
    Complex.smul_im, Complex.smul_im, Complex.smul_im]
  simp only [smul_eq_mul]
  refine (abs_add_three _ _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hα, abs_of_nonneg hβ, abs_of_nonneg hγ]
  have hs := sum_triOrder x q
  nlinarith [mul_le_mul_of_nonneg_left hA hα,
    mul_le_mul_of_nonneg_left (show |(corner (triPiece x)).im| ≤ (refTop g).im by linarith) hβ,
    mul_le_mul_of_nonneg_left (show |(corner (triPiece x + 1)).im| ≤ (refTop g).im by linarith) hγ]

end FieldTheoryResults.Orbifold

end
