/-
Minimal vertex solutions in the two parts of the library.
-/
import Canon.Bridge.Proofs.NormalSurface.DiscTypes
import Canon.NormalSurface.Cone
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic

/-!
# Minimal vertex solutions in the two parts of the library

The Haken cone of a complex and the normal cone of the other part of the library correspond under the bijection
of disc types.  A natural vector that spans an extreme ray and is least among the nonzero natural
vectors on it spans a face and divides every integral point of the ray.

## Main results

* `TriangulationB.arcCount_discTypeEquiv`
* `TriangulationB.mem_hakenCone_iff_mem_normalCone`
* `TriangulationB.isMinimalVertexSolution_of_toOther`
-/

open Set

namespace TriangulationB

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The arcs at a corner of a face are counted alike in the two parts of the library. -/
theorem arcCount_discTypeEquiv {R : Type*} [AddCommMonoid R] (T : TriangulationB X) (e : X ≃ₜ Y)
    (x : (T.toOther e).NormalDiscType → R)
    (s : {s : Finset (Fin T.numVertices) // s ∈ T.complex ∧ s.card = 4})
    (F : Finset (Fin T.numVertices)) {u : Fin T.numVertices} (hu : u ∈ F) :
    NormalSurface.arcCount T.complex (x ∘ T.discTypeEquiv e) s F u =
      (T.toOther e).arcCount x s.1 F u := by
  classical
  have hcond : ∀ D : Finset (Fin T.numVertices),
      (D ∩ F = {u} ∨ F \ D = {u}) ↔ (D ∩ F = {u} ∨ D ∩ F = F.erase u) := by
    intro D
    refine or_congr_right ⟨fun h => ?_, fun h => ?_⟩
    · ext v
      by_cases hvF : v ∈ F <;> simp [hvF]
      have := Finset.ext_iff.mp h v
      simp [hvF] at this
      tauto
    · ext v
      by_cases hvF : v ∈ F
      · have := Finset.ext_iff.mp h v
        simp [hvF] at this ⊢
        tauto
      · simp [hvF, show v ≠ u from fun e => hvF (e ▸ hu)]
  refine Finset.sum_bij_ne_zero (fun k _ _ => T.discTypeEquiv e (s, k)) ?_ ?_ ?_ ?_
  · intro k _ hk
    split_ifs at hk with h
    · exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, rfl, by rw [part_discTypeEquiv]; exact (hcond _).mp h⟩
    · exact absurd rfl hk
  · intro k _ _ k' _ _ h
    exact congrArg Prod.snd ((T.discTypeEquiv e).injective h)
  · intro d hd hd0
    obtain ⟨⟨s', k⟩, rfl⟩ := (T.discTypeEquiv e).surjective d
    obtain ⟨-, hs, hc⟩ := Finset.mem_filter.mp hd
    obtain rfl : s' = s := Subtype.ext hs
    rw [part_discTypeEquiv] at hc
    exact ⟨k, Finset.mem_univ _, by rw [if_pos ((hcond _).mpr hc)]; exact hd0, rfl⟩
  · intro k _ hk
    split_ifs at hk with h
    · exact if_pos h
    · exact absurd rfl hk

/-- The Haken cone is the normal cone of the other part of the library, read through the bijection of disc
types. -/
theorem mem_hakenCone_iff_mem_normalCone (T : TriangulationB X) (e : X ≃ₜ Y)
    (x : (T.toOther e).NormalDiscType → ℝ) :
    x ∘ T.discTypeEquiv e ∈ NormalSurface.hakenCone T.complex ↔
      x ∈ (T.toOther e).normalCone := by
  refine and_congr ?_ ⟨fun h s hs s' hs' F hF hFs hFs' u hu => ?_,
    fun h s s' F hF hFs hFs' u hu => ?_⟩
  · exact ((T.discTypeEquiv e).surjective.forall (p := fun d => 0 ≤ x d)).symm
  · have h₁ := (mem_simplicesOfDim_toOther T e).mp hs
    have h₂ := (mem_simplicesOfDim_toOther T e).mp hs'
    rw [← arcCount_discTypeEquiv T e x ⟨s, h₁⟩ F hu, ← arcCount_discTypeEquiv T e x ⟨s', h₂⟩ F hu]
    exact h ⟨s, h₁⟩ ⟨s', h₂⟩ F ((mem_simplicesOfDim_toOther T e).mp hF).2 hFs hFs' u hu
  · rw [arcCount_discTypeEquiv T e x s F hu, arcCount_discTypeEquiv T e x s' F hu]
    exact h s.1 ((mem_simplicesOfDim_toOther T e).mpr s.2) s'.1
      ((mem_simplicesOfDim_toOther T e).mpr s'.2) F
      ((mem_simplicesOfDim_toOther T e).mpr
        ⟨T.down_closed s.1 s.2.1 F hFs (Finset.card_pos.mp (by omega)), hF⟩) hFs hFs' u hu

/-- A minimal vertex solution of the other part of the library gives one of the Haken cone. -/
theorem isMinimalVertexSolution_of_toOther {T : TriangulationB X} {e : X ≃ₜ Y}
    {v : (T.toOther e).NormalDiscType → ℕ} (hv : (T.toOther e).IsMinimalVertexSolution v) :
    NormalSurface.IsMinimalVertexSolution (NormalSurface.hakenCone T.complex)
      (fun i => (v (T.discTypeEquiv e i) : ℤ)) := by
  obtain ⟨⟨hv0, hvC, hext⟩, hmin⟩ := hv
  set w : {s : Finset (Fin T.numVertices) // s ∈ T.complex ∧ s.card = 4} × Fin 7 → ℝ :=
    (fun d => (v d : ℝ)) ∘ T.discTypeEquiv e with hw
  have hwC : w ∈ NormalSurface.hakenCone T.complex :=
    (mem_hakenCone_iff_mem_normalCone T e _).mpr hvC
  obtain ⟨d₀, hd₀⟩ := Function.ne_iff.mp hv0
  have hw₀ : (0 : ℝ) < w ((T.discTypeEquiv e).symm d₀) := by
    rw [hw, Function.comp_apply, Equiv.apply_symm_apply]
    exact_mod_cast Nat.pos_of_ne_zero hd₀
  -- the ray consists of the multiples by nonnegative numbers
  have hray : ∀ y, y ∈ PointedCone.hull ℝ {w} ↔ ∃ r : ℝ, 0 ≤ r ∧ r • w = y := by
    intro y
    rw [PointedCone.hull, Submodule.mem_span_singleton]
    exact ⟨fun ⟨⟨r, hr⟩, h⟩ => ⟨r, hr, h⟩, fun ⟨r, hr, h⟩ => ⟨⟨r, hr⟩, h⟩⟩
  have hw' : (fun i => (((fun i => (v (T.discTypeEquiv e i) : ℤ)) i : ℤ) : ℝ)) = w := by
    funext i
    simp [hw]
  refine ⟨fun h => hd₀ ?_, ?_, ?_⟩
  · have := congrFun h ((T.discTypeEquiv e).symm d₀)
    simpa using this
  · rw [hw']
    refine ⟨fun y hy => ?_, fun {x y a} hx hy ha hxy => ?_⟩
    · obtain ⟨r, hr, rfl⟩ := (hray y).mp hy
      exact PointedCone.smul_mem _ hr hwC
    obtain ⟨r, hr, hsum⟩ := (hray _).mp hxy
    have hcoord : ∀ i, a * x i + y i = r * w i := fun i => (congrFun hsum i).symm
    rcases hr.eq_or_lt with rfl | hr'
    · have hx0 : x = 0 := funext fun i => by
        have h1 := hcoord i
        have h2 := hx.1 i
        have h3 := hy.1 i
        rw [zero_mul] at h1
        show x i = 0
        nlinarith
      exact hx0 ▸ Submodule.zero_mem _
    have hback : ∀ z : _ → ℝ, (z ∘ (T.discTypeEquiv e).symm) ∘ T.discTypeEquiv e = z := fun z =>
      funext fun i => congrArg z ((T.discTypeEquiv e).symm_apply_apply i)
    have h1 : ((a / r) • x) ∈ NormalSurface.hakenCone T.complex :=
      PointedCone.smul_mem _ (div_pos ha hr').le hx
    have h2 : ((1 / r) • y) ∈ NormalSurface.hakenCone T.complex :=
      PointedCone.smul_mem _ (one_div_pos.mpr hr').le hy
    rw [← hback ((a / r) • x), mem_hakenCone_iff_mem_normalCone] at h1
    rw [← hback ((1 / r) • y), mem_hakenCone_iff_mem_normalCone] at h2
    obtain ⟨c, hc⟩ := hext _ h1 _ h2 (funext fun d => by
      obtain ⟨i, rfl⟩ := (T.discTypeEquiv e).surjective d
      simp only [Pi.add_apply, Function.comp_apply, Equiv.symm_apply_apply, Pi.smul_apply,
        smul_eq_mul]
      have h := hcoord i
      simp only [hw, Function.comp_apply] at h
      field_simp
      linarith)
    have hxc : ∀ i, a / r * x i = c * w i := fun i => by
      have := congrFun hc (T.discTypeEquiv e i)
      simpa [hw] using this
    have hc0 : 0 ≤ c := by
      have h := hxc ((T.discTypeEquiv e).symm d₀)
      have h2 : 0 ≤ a / r * x ((T.discTypeEquiv e).symm d₀) :=
        mul_nonneg (div_pos ha hr').le (hx.1 _)
      nlinarith
    refine (hray x).mpr ⟨c * r / a, by positivity, funext fun i => ?_⟩
    have := hxc i
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp at this ⊢
    linarith
  · intro u hu
    rw [hw'] at hu
    obtain ⟨r, hr, hru⟩ := (hray _).mp hu
    refine ⟨⌊r⌋₊, ?_⟩
    by_contra hne
    -- otherwise the fractional part gives a smaller vector on the ray
    set q : (T.toOther e).NormalDiscType → ℕ := fun d =>
      (u ((T.discTypeEquiv e).symm d) - ⌊r⌋₊ * (v d : ℤ)).toNat with hq
    have hui : ∀ i, (u i : ℝ) = r * w i := fun i => (congrFun hru i).symm
    have hnn : ∀ i, 0 ≤ u i - ⌊r⌋₊ * (v (T.discTypeEquiv e i) : ℤ) := fun i => by
      have h := hui i
      simp only [hw, Function.comp_apply] at h
      have h2 : ((⌊r⌋₊ : ℕ) : ℝ) * v (T.discTypeEquiv e i) ≤ r * v (T.discTypeEquiv e i) :=
        mul_le_mul_of_nonneg_right (Nat.floor_le hr) (Nat.cast_nonneg _)
      rw [← h] at h2
      have h3 : (((⌊r⌋₊ : ℤ) * (v (T.discTypeEquiv e i) : ℤ) : ℤ) : ℝ) ≤ (u i : ℝ) := by
        push_cast
        exact h2
      linarith [Int.cast_le.mp h3]
    have hqv : ∀ d, (q d : ℝ) = (r - ⌊r⌋₊) * v d := fun d => by
      obtain ⟨i, rfl⟩ := (T.discTypeEquiv e).surjective d
      have h : ((q (T.discTypeEquiv e i) : ℤ)) = u i - ⌊r⌋₊ * (v (T.discTypeEquiv e i) : ℤ) := by
        simp only [hq, Equiv.symm_apply_apply]
        exact Int.toNat_of_nonneg (hnn i)
      have h' := congrArg (fun z : ℤ => (z : ℝ)) h
      simp only [Int.cast_natCast, Int.cast_sub, Int.cast_mul] at h'
      rw [h', hui i, hw]
      simp only [Function.comp_apply]
      ring
    have hq0 : q ≠ 0 := fun h0 => hne (funext fun i => by
      have h := congrFun h0 (T.discTypeEquiv e i)
      simp only [hq, Pi.zero_apply, Equiv.symm_apply_apply, Int.toNat_eq_zero] at h
      simp only [Pi.smul_apply, nsmul_eq_mul]
      linarith [hnn i])
    have h1 := hmin q hq0 ⟨r - ⌊r⌋₊, funext hqv⟩ d₀
    have h2 : (q d₀ : ℝ) < v d₀ := by
      rw [hqv]
      have := Nat.lt_floor_add_one r
      exact mul_lt_of_lt_one_left (by exact_mod_cast Nat.pos_of_ne_zero hd₀) (by linarith)
    exact absurd (Nat.cast_lt.mp h2) (by omega)

end TriangulationB
