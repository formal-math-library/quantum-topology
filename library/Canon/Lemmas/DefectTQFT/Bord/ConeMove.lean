/-
Scaled balls in the cone on a labelled complex.
-/
import Canon.Lemmas.DefectTQFT.Bord.ConeSpace
import Canon.Lemmas.DefectTQFT.Bord.CoordinateChange

/-!
# Scaled balls in a cone

A ball in the cone on a labelled complex that is scaled in each coordinate is carried to the unit
ball by an isomorphism of a larger open ball which moves nothing near the boundary.  It is a
composite of maps that change one coordinate each.

## Main definitions and results

* `DefectTQFT.ConeMove.stretch`: the change of one coordinate.
* `DefectTQFT.StratifiedComplex.exists_move`: scaled balls are carried to the unit ball.
-/

open Set Topology Filter Function

noncomputable section

universe u

namespace DefectTQFT.ConeMove

/-- The piecewise linear function of `s` that is `s / r` for `s / r + a ≤ 1` and `s` for
`R ≤ s + a`. -/
def stretch (r R a s : ℝ) : ℝ := min (s / r) (max s (((R - 1) * s + (R - a)) / R))

/-- The inverse of `DefectTQFT.ConeMove.stretch`. -/
def shrink (r R a s : ℝ) : ℝ := max (r * s) (min s ((R * s - (R - a)) / (R - 1)))

variable {r R a s t : ℝ}

theorem stretch_cases : stretch r R a s = r⁻¹ * s ∨ stretch r R a s = s ∨
    stretch r R a s = R⁻¹ * ((R - 1) * s + (R - a)) := by
  rw [stretch, div_eq_inv_mul, div_eq_inv_mul]
  exact (min_choice _ _).imp_right fun h => (max_choice _ _).imp h.trans h.trans

theorem shrink_cases : shrink r R a s = r * s ∨ shrink r R a s = s ∨
    shrink r R a s = (R - 1)⁻¹ * (R * s - (R - a)) := by
  rw [shrink, div_eq_inv_mul]
  exact (max_choice _ _).imp_right fun h => (min_choice _ _).imp h.trans h.trans

theorem le_stretch_iff (hr : 0 < r) (hR : 1 < R) : t ≤ stretch r R a s ↔ shrink r R a t ≤ s := by
  rw [stretch, shrink, le_min_iff, le_max_iff, max_le_iff, min_le_iff, le_div_iff₀ hr,
    le_div_iff₀ (zero_lt_one.trans hR), div_le_iff₀ (sub_pos.2 hR), mul_comm t r, mul_comm t R,
    sub_le_iff_le_add, mul_comm s]

theorem stretch_le_iff (hr : 0 < r) (hR : 1 < R) : stretch r R a s ≤ t ↔ s ≤ shrink r R a t := by
  rw [stretch, shrink, min_le_iff, max_le_iff, le_max_iff, le_min_iff, div_le_iff₀ hr,
    div_le_iff₀ (zero_lt_one.trans hR), le_div_iff₀ (sub_pos.2 hR), mul_comm t r, mul_comm t R,
    le_sub_iff_add_le, mul_comm s]

theorem shrink_stretch (hr : 0 < r) (hR : 1 < R) : shrink r R a (stretch r R a s) = s :=
  ((le_stretch_iff hr hR).1 le_rfl).antisymm ((stretch_le_iff hr hR).1 le_rfl)

theorem stretch_shrink (hr : 0 < r) (hR : 1 < R) : stretch r R a (shrink r R a s) = s :=
  ((stretch_le_iff hr hR).2 le_rfl).antisymm ((le_stretch_iff hr hR).2 le_rfl)

theorem stretch_mono (hr : 0 < r) (hR : 1 < R) : Monotone (stretch r R a) := fun _ _ h =>
  (stretch_le_iff hr hR).2 (h.trans (shrink_stretch hr hR).ge)

theorem stretch_eq_self (hr : 0 < r) (hr1 : r ≤ 1) (hR : 1 < R) (hs : 0 ≤ s) (h : R ≤ s + a) :
    stretch r R a s = s := by
  have h1 : s ≤ s / r := by rw [le_div_iff₀ hr]; nlinarith
  have h2 : ((R - 1) * s + (R - a)) / R ≤ s := by
    rw [div_le_iff₀ (by linarith)]; linarith
  rw [stretch, max_eq_left h2, min_eq_right h1]

theorem stretch_mul (hr : 0 < r) (hR : 1 < R) (hs : 0 ≤ s) (ha : 0 ≤ a) (h : s + a ≤ 1) :
    stretch r R a (r * s) = s := by
  have h1 : s ≤ ((R - 1) * (r * s) + (R - a)) / R := by
    rw [le_div_iff₀ (by linarith)]
    nlinarith [mul_nonneg (sub_nonneg.2 hR.le) (mul_nonneg hr.le hs)]
  rw [stretch, mul_div_cancel_left₀ s hr.ne', min_eq_left (h1.trans (le_max_right _ _))]

theorem stretch_nonneg (hr : 0 < r) (hs : 0 ≤ s) : 0 ≤ stretch r R a s :=
  le_min (div_nonneg hs hr.le) (hs.trans (le_max_left _ _))

theorem stretch_eq_zero_iff (hr : 0 < r) (hs : 0 ≤ s) : stretch r R a s = 0 ↔ s = 0 := by
  refine ⟨fun h => ?_, ?_⟩
  · by_contra h0
    have h1 : 0 < s := hs.lt_of_ne' h0
    exact (lt_min (div_pos h1 hr) (h1.trans_le (le_max_left _ _))).ne' h
  · rintro rfl
    rw [stretch, zero_div]
    exact min_eq_left (le_max_left _ _)

theorem stretch_add_lt {b ε : ℝ} (hR : 1 < R) (hb : b ≤ a) (hε : s + b < ε) (hRε : R < ε) :
    stretch r R a s + b < ε := by
  refine (add_le_add_left (min_le_right _ _) b).trans_lt ?_
  rcases le_total R (s + a) with h | h
  · have h2 : ((R - 1) * s + (R - a)) / R ≤ s := by
      rw [div_le_iff₀ (by linarith)]; linarith
    rwa [max_eq_left h2]
  · have h2 : ((R - 1) * s + (R - a)) / R ≤ R - a := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    rw [← lt_sub_iff_add_lt]
    exact max_lt (by linarith) (by linarith)

theorem continuous_stretch {X : Type*} [TopologicalSpace X] {f g : X → ℝ} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun x => stretch r R (f x) (g x) := by
  unfold stretch
  fun_prop

theorem continuous_shrink {X : Type*} [TopologicalSpace X] {f g : X → ℝ} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun x => shrink r R (f x) (g x) := by
  unfold shrink
  fun_prop

theorem shrink_nonneg (hr : 0 < r) (hs : 0 ≤ s) : 0 ≤ shrink r R a s :=
  (mul_nonneg hr.le hs).trans (le_max_left _ _)

theorem shrink_eq_zero_iff (hr : 0 < r) (hR : 1 < R) (hs : 0 ≤ s) :
    shrink r R a s = 0 ↔ s = 0 := by
  rw [← stretch_eq_zero_iff hr (shrink_nonneg hr hs), stretch_shrink hr hR]

theorem shrink_le_self (hr1 : r ≤ 1) (hs : 0 ≤ s) : shrink r R a s ≤ s :=
  max_le (mul_le_of_le_one_left hs hr1) (min_le_left _ _)

end DefectTQFT.ConeMove

namespace DefectTQFT.StratifiedComplex

open ConeMove

variable {n c : ℕ} {L : Fin (n + 1) → Type u}

/-- One coordinate of a scaled ball is scaled back. -/
theorem exists_moveOne (K : StratifiedComplex L (c + 1)) {v : ℕ} (hv : v ∈ K.vertexFinset)
    {r : ℕ → ℝ} (h0 : ∀ u, 0 < r u) (h1 : ∀ u, r u ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ Φ : K.cone (Iio (1 + ε)) ≃ₜ K.cone (Iio (1 + ε)),
      (K.coneCoordinates _).IsStratifiedEmbedding (K.coneCoordinates _) Φ ∧
        (∀ y : K.cone (Iio (1 + ε)), y.1 ∉ K.cone (Iio (1 + ε / 2)) → Φ y = y) ∧
          ∀ y z : K.cone (Iio (1 + ε)), y.1 ∈ K.cone (Iic 1) → (∀ u, z.1 u = r u * y.1 u) →
            (Φ z).1 = update z.1 v (y.1 v) := by
  classical
  set R := 1 + ε / 2 with hR
  have hR1 : 1 < R := by linarith
  let a : (ℕ → ℝ) →ₗ[ℝ] ℝ :=
    ∑ u ∈ K.vertexFinset.erase v, (r u)⁻¹ • (LinearMap.proj u : (ℕ → ℝ) →ₗ[ℝ] ℝ)
  have ha (z : ℕ → ℝ) : a z = ∑ u ∈ K.vertexFinset.erase v, (r u)⁻¹ * z u := by
    simp [a, LinearMap.sum_apply]
  have hae {z z' : ℕ → ℝ} (h : ∀ u ∈ K.vertexFinset, u ≠ v → z u = z' u) : a z = a z' := by
    rw [ha, ha]
    exact Finset.sum_congr rfl fun u hu => by
      rw [h u (Finset.mem_of_mem_erase hu) (Finset.ne_of_mem_erase hu)]
  have hav (z : ℕ → ℝ) (s : ℝ) : a (update z v s) = a z := hae fun u _ hu => update_of_ne hu _ _
  have hac : Continuous fun z : K.cone (Iio (1 + ε)) => a z.1 := by
    simp only [ha]
    exact continuous_finsetSum _ fun u _ =>
      continuous_const.mul ((continuous_apply u).comp continuous_subtype_val)
  have hvc : Continuous fun z : K.cone (Iio (1 + ε)) => z.1 v :=
    (continuous_apply v).comp continuous_subtype_val
  have hsum (z : ℕ → ℝ) (s : ℝ) : ∑ u ∈ K.vertexFinset, update z v s u =
      s + ∑ u ∈ K.vertexFinset.erase v, z u := by
    rw [← Finset.add_sum_erase _ _ hv, update_self]
    exact congrArg _ (Finset.sum_congr rfl fun u hu => update_of_ne (Finset.ne_of_mem_erase hu) _ _)
  have hle {z : ℕ → ℝ} (hz : ∀ u, 0 ≤ z u) : ∑ u ∈ K.vertexFinset.erase v, z u ≤ a z := by
    rw [ha]
    exact Finset.sum_le_sum fun u _ => le_mul_of_one_le_left (hz u) ((one_le_inv₀ (h0 u)).2 (h1 u))
  have hne {z : ℕ → ℝ} {s : ℝ} (hs : s = 0 ↔ z v = 0) (u : ℕ) : update z v s u ≠ 0 ↔ z u ≠ 0 := by
    by_cases hu : u = v
    · simp [hu, hs]
    · simp [hu]
  have hmem {J : Set ℝ} {z : ℕ → ℝ} (hz : z ∈ K.cone J) {s : ℝ} (hs : 0 ≤ s)
      (hs0 : s = 0 ↔ z v = 0) {J' : Set ℝ} (hJ : s + ∑ u ∈ K.vertexFinset.erase v, z u ∈ J') :
      update z v s ∈ K.cone J' := by
    refine mem_cone_of_ne_zero_iff hz (fun u => ?_) (hne hs0) ((hsum z s).symm ▸ hJ)
    by_cases hu : u = v
    · simpa [hu] using hs
    · simpa [hu] using nonneg_of_mem_cone hz u
  have hlt (z : K.cone (Iio (1 + ε))) :
      z.1 v + ∑ u ∈ K.vertexFinset.erase v, z.1 u < 1 + ε := by
    rw [Finset.add_sum_erase _ _ hv]
    exact (mem_cone_iff z.2).1 z.2
  let Φ : K.cone (Iio (1 + ε)) ≃ₜ K.cone (Iio (1 + ε)) :=
    { toFun z := ⟨update z.1 v (stretch (r v) R (a z.1) (z.1 v)),
        have h := nonneg_of_mem_cone z.2
        hmem z.2 (stretch_nonneg (h0 v) (h v)) (stretch_eq_zero_iff (h0 v) (h v))
          (stretch_add_lt hR1 (hle h) (hlt z) (by linarith))⟩
      invFun z := ⟨update z.1 v (shrink (r v) R (a z.1) (z.1 v)),
        have h := nonneg_of_mem_cone z.2
        hmem z.2 (shrink_nonneg (h0 v) (h v)) (shrink_eq_zero_iff (h0 v) hR1 (h v))
          (((add_le_add_iff_right _).2 (shrink_le_self (h1 v) (h v))).trans_lt (hlt z))⟩
      left_inv z := Subtype.ext (by simp [hav, shrink_stretch (h0 v) hR1])
      right_inv z := Subtype.ext (by simp [hav, stretch_shrink (h0 v) hR1])
      continuous_toFun := .subtype_mk (continuous_subtype_val.update v
        (continuous_stretch hac hvc)) _
      continuous_invFun := .subtype_mk (continuous_subtype_val.update v
        (continuous_shrink hac hvc)) _ }
  refine ⟨Φ, ?_, fun y hy => ?_, fun y z hy hz => ?_⟩
  · have hvN : v ≠ K.nextVertex := (lt_nextVertex hv).ne
    let p (u : ℕ) : (ℕ → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj u
    have hDv (z) : (K.coneCoordinates (Iio (1 + ε))).val z v = z.1 v := update_of_ne hvN _ _
    have hDN (z) : (K.coneCoordinates (Iio (1 + ε))).val z K.nextVertex = 1 := update_self _ _ _
    have hDa (z) : a ((K.coneCoordinates (Iio (1 + ε))).val z) = a z.1 :=
      hae fun u hu _ => update_of_ne (lt_nextVertex hu).ne _ _
    let b : (ℕ → ℝ) →ₗ[ℝ] ℝ := R⁻¹ • ((R - 1) • p v + (R • p K.nextVertex - a))
    let b' : (ℕ → ℝ) →ₗ[ℝ] ℝ := (R - 1)⁻¹ • (R • p v - (R • p K.nextVertex - a))
    refine Coordinates.isStratifiedEmbedding_of_update (v := v) Φ
      (g := fun z => stretch (r v) R (a z.1) (z.1 v))
      (g' := fun z => shrink (r v) R (a z.1) (z.1 v))
      (fun z => update_comm hvN _ _ _) (fun z => update_comm hvN _ _ _)
      (A := {((r v)⁻¹ • p v).toAffineMap, (p v).toAffineMap, b.toAffineMap})
      (A' := {(r v • p v).toAffineMap, (p v).toAffineMap, b'.toAffineMap})
      (fun z => ?_) (fun z => ?_) (fun z => ?_) (fun z => ?_) (fun x y h hxy => ?_) ?_
    · rcases stretch_cases (r := r v) (R := R) (a := a z.1) (s := z.1 v) with h | h | h
      · exact ⟨_, Finset.mem_insert_self _ _, by simp [h, p, hDv]⟩
      · exact ⟨(p v).toAffineMap, by simp, by simp [h, p, hDv]⟩
      · exact ⟨b.toAffineMap, by simp, by simp [h, b, p, hDv, hDN, hDa, mul_add]⟩
    · rcases shrink_cases (r := r v) (R := R) (a := a z.1) (s := z.1 v) with h | h | h
      · exact ⟨_, Finset.mem_insert_self _ _, by simp [h, p, hDv]⟩
      · exact ⟨(p v).toAffineMap, by simp, by simp [h, p, hDv]⟩
      · exact ⟨b'.toAffineMap, by simp, by simp [h, b', p, hDv, hDN, hDa]⟩
    · exact congrArg K.label (Finset.filter_congr fun u _ =>
        hne (stretch_eq_zero_iff (h0 v) (nonneg_of_mem_cone z.2 v)) u)
    · rw [hDv]
      exact stretch_eq_zero_iff (h0 v) (nonneg_of_mem_cone z.2 v)
    · rw [hDv, hDv] at hxy
      have h2 : a x.1 = a y.1 := by rw [← hDa, ← hDa]; exact hae fun u _ hu => h u hu
      rw [h2]
      exact stretch_mono (h0 v) hR1 hxy
    · exact Pi.single_eq_of_ne hvN.symm _
  · have h := nonneg_of_mem_cone y.2
    refine Subtype.ext (update_eq_self_iff.2 (stretch_eq_self (h0 v) (h1 v) hR1 (h v) ?_))
    refine le_trans ?_ (add_le_add_right (hle h) (y.1 v))
    rw [Finset.add_sum_erase _ _ hv]
    by_contra hlt
    exact hy (mem_cone_of_ne_zero_iff y.2 h (fun u => Iff.rfl) (not_le.1 hlt))
  · have h := nonneg_of_mem_cone hy
    have hz' : a z.1 = ∑ u ∈ K.vertexFinset.erase v, y.1 u := by
      rw [ha]
      exact Finset.sum_congr rfl fun u _ => by rw [hz, inv_mul_cancel_left₀ (h0 u).ne']
    have hs := (mem_cone_iff hy).1 hy
    rw [← Finset.add_sum_erase _ _ hv, ← hz'] at hs
    refine congrArg (update z.1 v) ?_
    rw [hz]
    exact stretch_mul (h0 v) hR1 (h v) (hz' ▸ Finset.sum_nonneg fun u _ => h u) hs

/-- **Scaling a ball in a cone.**  A ball of the cone on `K` that is scaled in each coordinate is
taken to the unit ball by an isomorphism of a larger open ball that is the identity near its
boundary. -/
theorem exists_move (K : StratifiedComplex L (c + 1)) {r : ℕ → ℝ} (h0 : ∀ v, 0 < r v)
    (h1 : ∀ v, r v ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ Φ : K.cone (Iio (1 + ε)) ≃ₜ K.cone (Iio (1 + ε)),
      (K.coneCoordinates _).IsStratifiedEmbedding (K.coneCoordinates _) Φ ∧
        (∃ R < 1 + ε, ∀ y : K.cone (Iio (1 + ε)), y.1 ∉ K.cone (Iio R) → Φ y = y) ∧
          ∀ y y' : K.cone (Iio (1 + ε)), y.1 ∈ K.cone (Iic 1) → (∀ v, y'.1 v = r v * y.1 v) →
            Φ y' = y := by
  classical
  have key (I : Finset ℕ) (hI : I ⊆ K.vertexFinset) :
      ∃ Φ : K.cone (Iio (1 + ε)) ≃ₜ K.cone (Iio (1 + ε)),
        (K.coneCoordinates _).IsStratifiedEmbedding (K.coneCoordinates _) Φ ∧
          (∀ y : K.cone (Iio (1 + ε)), y.1 ∉ K.cone (Iio (1 + ε / 2)) → Φ y = y) ∧
            ∀ y z : K.cone (Iio (1 + ε)), y.1 ∈ K.cone (Iic 1) →
              (∀ v, z.1 v = (if v ∈ I then r v else 1) * y.1 v) → Φ z = y := by
    induction I using Finset.induction_on with
    | empty =>
      refine ⟨.refl _, ⟨.id, fun x => Coordinates.keepsAt_of_val_eq (.of_forall fun _ => ⟨rfl, rfl⟩)
        fun _ _ _ _ _ _ => rfl, fun x => PL.isAffineSelectionAt_of_eventually_eq_affine
          (AffineMap.id ℝ _) (.of_forall fun _ => rfl)⟩, fun _ _ => rfl, fun y z _ hz =>
            Subtype.ext (funext fun v => by simp [hz])⟩
    | insert v I hv ih =>
      obtain ⟨Φ, h, hΦ, hs⟩ := ih ((Finset.subset_insert v I).trans hI)
      obtain ⟨Ψ, h', hΨ, hs'⟩ := K.exists_moveOne (hI (Finset.mem_insert_self v I))
        (r := fun u => if u ∈ insert v I then r u else 1) (fun u => by split_ifs <;> simp [h0])
        (fun u => by split_ifs <;> simp [h1]) hε
      refine ⟨Ψ.trans Φ, h.comp h', fun y hy => ?_, fun y z hy hz => ?_⟩
      · rw [Homeomorph.trans_apply, hΨ y hy, hΦ y hy]
      · refine hs y _ hy fun u => ?_
        refine (congrFun (hs' y z hy hz) u).trans ?_
        by_cases hu : u = v
        · simp [hu, hv]
        · simp [hu, hz]
  obtain ⟨Φ, h, hΦ, hs⟩ := key _ subset_rfl
  refine ⟨Φ, h, ⟨1 + ε / 2, by linarith, hΦ⟩, fun y y' hy hy' => hs y y' hy fun v => ?_⟩
  by_cases hv : v ∈ K.vertexFinset
  · rw [hy', if_pos hv]
  · rw [hy', eq_zero_of_mem_cone hy hv, mul_zero, mul_zero]

end DefectTQFT.StratifiedComplex
