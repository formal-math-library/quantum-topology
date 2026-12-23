/-
The regrouped homeomorphism as a homeomorphism of a disc times a torus.
-/
import Canon.Lemmas.BlobComplex.KirbySiebenmann.Regrouping.Periodic
import Canon.Lemmas.BlobComplex.KirbySiebenmann.SlowRun

/-!
# Regrouping in the torus

The regrouped homeomorphism of `ℝ⁵` is scaled so that it is the identity outside the unit disc and
has period one. It is then a piecewise-linear homeomorphism of `D² × T³`. An isotopy from one of its
covers to the identity is run slowly, and scaled back.

## Main results

* `KirbySiebenmann.IsStretching.exists_mem_torusGroup`.
-/

open Set Topology PLBlob

noncomputable section

namespace KirbySiebenmann

variable {ι : Type*}

/-- The coordinates are multiplied by `c` and shifted by `b`. -/
def scaling (c : ι → ℝˣ) (b : ι → ℝ) : (ι → ℝ) ≃ₜ (ι → ℝ) := Homeomorph.addRight b * stretch c

@[simp] theorem scaling_apply (c : ι → ℝˣ) (b x : ι → ℝ) (i : ι) :
    scaling c b x i = c i * x i + b i := rfl

theorem isAffineSelectionAt_mul {f g : (ι → ℝ) ≃ₜ (ι → ℝ)}
    (hf : ∀ x, PL.IsAffineSelectionAt id f x) (hg : ∀ x, PL.IsAffineSelectionAt id g x)
    (x : ι → ℝ) : PL.IsAffineSelectionAt id (f * g : (ι → ℝ) ≃ₜ (ι → ℝ)) x :=
  (hf (g x)).comp (f' := g) (hg x) g.continuous.continuousAt

theorem isAffineSelectionAt_scaling (c : ι → ℝˣ) (b x : ι → ℝ) :
    PL.IsAffineSelectionAt id (scaling c b) x :=
  isAffineSelectionAt_mul (fun _ => PL.isAffineSelectionAt_of_eventually_eq_affine
    (AffineMap.id ℝ _ + AffineMap.const ℝ _ b) (.of_forall fun _ => rfl))
    (isAffineSelectionAt_stretch c) x

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {W : Set ((Fin 5 → ℝ) × V)}

/-- A homeomorphism from `W` to the flat space that is periodic and the identity far out is at
bounded distance from the projection. -/
theorem IsFlatOutside.isFlattening (hW : IsFlatOutside W) {L : ℕ} (hL : 0 < L)
    {h : PLHomeo W (univ : Set (Fin 5 → ℝ))}
    (hper : ∀ (p q : W) (i : Fin 5) (n : ℤ), i = 2 ∨ i = 3 →
      q.1 = p.1 + (Pi.single i (n * L : ℝ), 0) → (h q).1 = (h p).1 + Pi.single i (n * L : ℝ))
    (hfar : ∃ R : ℝ, ∀ p : W, IsFar R p.1.1 → (h p).1 = p.1.1) : IsFlattening h := by
  refine ⟨hfar, ?_⟩
  obtain ⟨R, hR⟩ := hfar
  have hc : Continuous fun y : Fin 5 → ℝ => y - (h.symm ⟨y, mem_univ y⟩).1.1 :=
    continuous_id.sub (continuous_fst.comp (continuous_subtype_val.comp
      (h.symm.continuous.comp (continuous_id.subtype_mk _))))
  obtain ⟨M, hM⟩ := (isCompact_closedBall 0 (max (max R 1) L)).exists_bound_of_continuousOn
    hc.continuousOn
  have hmove (p : W) (i : Fin 5) (hi : i = 2 ∨ i = 3) (n : ℤ) :
      ∃ q : W, q.1 = p.1 + (Pi.single i (n * L : ℝ), 0) ∧
        (h q).1 = (h p).1 + Pi.single i (n * L : ℝ) :=
    ⟨⟨_, hW.add_mem p.1 p.2 i (n * L) hi⟩, by simp, hper _ _ i n hi (by simp)⟩
  refine ⟨max M 0, fun p => ?_⟩
  by_cases hy : IsFar (max R 1) (h p).1
  · have h1 (r : ℝ) (hr : r ≤ max R 1) : IsFar r (h p).1 := hy.imp hr.trans (.imp hr.trans hr.trans)
    have h2 : (⟨((h p).1, 0), (hW.mem_iff _ _ (h1 1 (le_max_right ..))).2 rfl⟩ : W) = p :=
      h.injective (Subtype.ext (hR _ (h1 R (le_max_left ..))))
    rw [show p.1.1 = (h p).1 from congrArg (fun q : W => q.1.1) h2.symm, sub_self, norm_zero]
    exact le_max_right ..
  · simp only [IsFar, not_or, not_le] at hy
    obtain ⟨q, hq, hhq⟩ := hmove p 2 (.inl rfl) (-⌊(h p).1 2 / L⌋)
    obtain ⟨r, hr, hhr⟩ := hmove q 3 (.inr rfl) (-⌊(h p).1 3 / L⌋)
    have hr' := hM (h r).1 ?_
    · rw [show h.symm ⟨(h r).1, mem_univ _⟩ = r from h.symm_apply_apply r, hhr, hr, hhq, hq] at hr'
      simpa using hr'.trans (le_max_left M 0)
    · have h3 (t : ℝ) : |t + (-⌊t / L⌋ : ℤ) * L| ≤ max (max R 1) L := by
        have hL' : (0 : ℝ) < L := by exact_mod_cast hL
        have h4 := Int.floor_le (t / L)
        have h5 := (Int.lt_floor_add_one (t / L)).le
        rw [le_div_iff₀ hL'] at h4
        rw [div_le_iff₀ hL'] at h5
        refine le_max_of_le_right (abs_le.2 ⟨?_, ?_⟩) <;> push_cast <;> linarith
      have h4 (t : ℝ) (ht : |t| < max R 1) : |t| ≤ max (max R 1) L := ht.le.trans (le_max_left ..)
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by positivity), hhr, hhq]
      intro i
      fin_cases i
      · simpa using h4 _ hy.1
      · simpa using h4 _ hy.2.1
      · simpa using h3 ((h p).1 2)
      · simpa using h3 ((h p).1 3)
      · simpa using h4 _ hy.2.2

/-- **Regrouping.**  If the lower flat part of `W` can be stretched over everything below the upper
flat part, then there is a piecewise-linear homeomorphism of `D² × T³` with the following property:
if one of its `2`-power covers is isotopic to the identity, then `W` is flat. -/
theorem IsStretching.exists_mem_torusGroup (hW : IsFlatOutside W) {φ : PLHomeo W W} {R : ℝ}
    (hφ : IsStretching φ R) :
    ∃ f ∈ torusGroup ({2, 3, 4} : Set (Fin 5)), ∀ k : ℕ,
      IsIsotopic ({2, 3, 4} : Set (Fin 5)) 1 (toCover (twice ^ k) f) →
        ∃ h : PLHomeo W (univ : Set (Fin 5 → ℝ)), IsFlattening h := by
  obtain ⟨N, C₀, F, hN, hF, hF23, hF4, hFfar, hlevel, hbelow⟩ := hφ.exists_periodic hW
  obtain ⟨C, hC, hC₀⟩ : ∃ C : ℝ, 0 < C ∧ C₀ ≤ C :=
    ⟨max C₀ 1, lt_max_of_lt_right one_pos, le_max_left ..⟩
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (2 * N : ℝ) ≠ 0 := by positivity
  have h2C : (2 * C : ℝ) ≠ 0 := by positivity
  let c : Fin 5 → ℝˣ := ![.mk0 _ h2C, .mk0 _ h2C, 1, 1, .mk0 _ hN0]
  let A := scaling c ![-C, -C, 0, 0, 0]
  have hA (x : Fin 5 → ℝ) (v : Fin 5 → ℤ) (h0 : v 0 = 0) (h1 : v 1 = 0) :
      A (x + fun i => (v i : ℝ)) = A x + Pi.single 2 (v 2 : ℝ) + Pi.single 3 (v 3 : ℝ) +
        Pi.single 4 (((2 * v 4 : ℤ) : ℝ) * N) := by
    funext i
    fin_cases i <;> simp [A, c, h0, h1]
    ring
  have hFv (y : Fin 5 → ℝ) (a b d : ℤ) :
      F (y + Pi.single 2 (a : ℝ) + Pi.single 3 (b : ℝ) + Pi.single 4 (((2 * d : ℤ) : ℝ) * N)) =
        F y + Pi.single 2 (a : ℝ) + Pi.single 3 (b : ℝ) + Pi.single 4 (((2 * d : ℤ) : ℝ) * N) := by
    rw [hF4, hF23 _ 3 b (.inr rfl), hF23 _ 2 a (.inl rfl)]
  refine ⟨A⁻¹ * F * A, ⟨isAffineSelectionAt_mul (isAffineSelectionAt_mul
    (isAffineSelectionAt_symm (isAffineSelectionAt_scaling _ _)) hF)
    (isAffineSelectionAt_scaling _ _), fun v x hv => ?_, fun x i hi hx => ?_⟩, fun k hk => ?_⟩
  · have h0 : v 0 = 0 := hv 0 (by simp)
    have h1 : v 1 = 0 := hv 1 (by simp)
    refine A.injective ?_
    show A (A.symm (F (A _))) = A (A.symm (F (A x)) + _)
    rw [hA _ v h0 h1, A.apply_symm_apply, hA _ v h0 h1, A.apply_symm_apply, hFv]
  · refine A.injective ?_
    show A (A.symm (F (A x))) = A x
    rw [A.apply_symm_apply]
    have hz {z : ℝ} (hz : z ∉ Ioo (0 : ℝ) 1) : C₀ ≤ |2 * C * z + -C| := by
      rcases not_and_or.1 hz with h | h
      · exact hC₀.trans (le_abs.2 (.inr (by nlinarith)))
      · exact hC₀.trans (le_abs.2 (.inl (by nlinarith)))
    have h01 : i = 0 ∨ i = 1 := by
      revert hi
      fin_cases i <;> simp
    obtain rfl | rfl := h01
    · exact hFfar _ (.inl (hz hx))
    · exact hFfar _ (.inr (hz hx))
  · obtain ⟨n, G, hG, hGv, hGi, hGf, hGn⟩ := hk.exists_slow (i₀ := 4)
    let D := A * stretch (twice ^ k)
    have h2 : (0 : ℝ) < 2 ^ k := by positivity
    have h2' : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
    have hD0 (x : Fin 5 → ℝ) (i : Fin 5) (hi : i = 0 ∨ i = 1) :
        D x i = 2 * C * (2 ^ k * x i) + -C := by
      obtain rfl | rfl := hi <;> simp [D, A, c, twice]
    have hD4 (x : Fin 5 → ℝ) : D x 4 = 2 * N * (2 ^ k * x 4) := by simp [D, A, c, twice]
    have hD23 (x : Fin 5 → ℝ) (i : Fin 5) (m : ℤ) (hi : i = 2 ∨ i = 3) :
        D (x + Pi.single i (m : ℝ)) = D x + Pi.single i (m * (2 ^ k : ℕ) : ℝ) := by
      funext j
      obtain rfl | rfl := hi <;> fin_cases j <;> simp [D, A, c, twice] <;> ring
    have hDPL (x : Fin 5 → ℝ) : PL.IsAffineSelectionAt id D x :=
      isAffineSelectionAt_mul (isAffineSelectionAt_scaling _ _) (isAffineSelectionAt_stretch _) x
    have hGPL (x : Fin 5 → ℝ) : PL.IsAffineSelectionAt id (D * G * D⁻¹ : (Fin 5 → ℝ) ≃ₜ _) x :=
      isAffineSelectionAt_mul (isAffineSelectionAt_mul hDPL hG) (isAffineSelectionAt_symm hDPL) x
    have hDG (x : Fin 5 → ℝ) : (D * G * D⁻¹ : (Fin 5 → ℝ) ≃ₜ _) (D x) = D (G x) :=
      congrArg (fun z => D (G z)) (D.symm_apply_apply x)
    have hGF (y : Fin 5 → ℝ) (hy : -2 ≤ y 4) : (D * G * D⁻¹ : (Fin 5 → ℝ) ≃ₜ _) y = F y := by
      obtain ⟨x, rfl⟩ := D.surjective y
      have hx : -1 ≤ x 4 := by
        rw [hD4] at hy
        have := mul_le_mul hN' h2' zero_le_one (by positivity)
        exact le_of_mul_le_mul_left (a := (2 * N * 2 ^ k : ℝ)) (by linarith) (by positivity)
      rw [hDG, hGf x hx]
      exact (congrArg A ((stretch (twice ^ k)).apply_symm_apply _)).trans (A.apply_symm_apply _)
    have hGL (y : Fin 5 → ℝ) (i : Fin 5) (m : ℤ) (hi : i = 2 ∨ i = 3) :
        (D * G * D⁻¹ : (Fin 5 → ℝ) ≃ₜ _) (y + Pi.single i (m * (2 ^ k : ℕ) : ℝ)) =
          (D * G * D⁻¹ : (Fin 5 → ℝ) ≃ₜ _) y + Pi.single i (m * (2 ^ k : ℕ) : ℝ) := by
      obtain ⟨x, rfl⟩ := D.surjective y
      have hv : (fun j => ((Pi.single i m : Fin 5 → ℤ) j : ℝ)) = Pi.single i (m : ℝ) :=
        funext fun j => by simp [Pi.single_apply]
      have hm := hGv (Pi.single i m) x fun j hj => Pi.single_eq_of_ne (by rintro rfl; aesop) _
      rw [hv] at hm
      rw [← hD23 x i m hi, hDG, hDG, hm, hD23 _ i m hi]
    have hGfar (y : Fin 5 → ℝ) (hy : max (2 * C * 2 ^ k) (n * (2 * N * 2 ^ k)) ≤ |y 0| ∨
        max (2 * C * 2 ^ k) (n * (2 * N * 2 ^ k)) ≤ |y 1| ∨
        y 4 ≤ -max (2 * C * 2 ^ k) (n * (2 * N * 2 ^ k))) :
        (D * G * D⁻¹ : (Fin 5 → ℝ) ≃ₜ _) y = y := by
      obtain ⟨x, rfl⟩ := D.surjective y
      rw [hDG]
      have hz (i : Fin 5) (hi : i = 0 ∨ i = 1) (h : 2 * C * 2 ^ k ≤ |D x i|) :
          x i ∉ Ioo (0 : ℝ) 1 := by
        rintro ⟨h0, h1⟩
        rw [hD0 x i hi] at h
        have h3 := mul_pos hC h2
        have h4 := mul_lt_mul_of_pos_left h1 h3
        have h5 := mul_pos h3 h0
        have h6 := mul_le_mul_of_nonneg_left h2' hC.le
        rcases le_abs.1 h with h | h <;> linarith
      rcases hy with h | h | h
      · rw [hGi x 0 (by simp) (hz 0 (.inl rfl) ((le_max_left ..).trans h))]
      · rw [hGi x 1 (by simp) (hz 1 (.inr rfl) ((le_max_left ..).trans h))]
      · rw [hD4, le_neg] at h
        have h' := (le_max_right ..).trans h
        rw [hGn x (le_of_mul_le_mul_left (a := (2 * N * 2 ^ k : ℝ)) (by linarith) (by positivity))]
    obtain ⟨h, hper, hfar⟩ := hφ.exists_homeo hW hlevel hbelow hGPL hGF hGL hGfar
    exact ⟨h, hW.isFlattening (by positivity) hper hfar⟩

end KirbySiebenmann
