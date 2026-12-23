/-
The bounded map of two tori in the class of a homeomorphism with bounded periods.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.TorusHomotopy
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Homotopy.Basic

/-!
# A homeomorphism with bounded periods

In flat coordinates a homeomorphism between two tori lifts to a map of the plane whose periods form
an invertible linear map `A` over the Gaussian integers.  If its entries are bounded, the bijection
that is `A` in the coordinates has boundedly many pieces, and the straight line of lifts is a
homotopy from it to the homeomorphism.

## Main results

* `LowDimensionalTopology.Tower.exists_pieces_homotopic_of_periods`
-/

open Set Diagram Complex

noncomputable section

namespace LowDimensionalTopology.Tower

/-- The periods of lifts of two maps inverse to one another are inverse linear maps. -/
theorem periodMap_comp_eq_id {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {N : ℕ}
    {T : Set W} {c : ℂ → W} {d : W → ℂ} (hT : IsTorusChart N T c d) {F G : C(ℂ, ℂ)}
    (hGF : ∀ z, c (G (F z)) = c z) {A A' : ℂ →L[ℝ] ℂ}
    (hF : ∀ z (a b : ℤ), F (z + (a + b * I)) = F z + A (a + b * I))
    (hG : ∀ z (a b : ℤ), G (z + (a + b * I)) = G z + A' (a + b * I))
    (hA : ∀ a b : ℤ, ∃ m n : ℤ, A (a + b * I) = m + n * I) (z : ℂ) : A' (A z) = z := by
  have key : ∀ a b : ℤ, A' (A (a + b * I)) = a + b * I := fun a b => by
    obtain ⟨m, n, hmn⟩ := hA a b
    have h := hT.sub_eq_sub (u := fun z => G (F z)) (v := id) (by fun_prop) continuous_id
      (fun z => hGF z) (0 + (a + b * I)) 0
    simp only [hF, id] at h
    rw [hmn] at h ⊢
    rw [hG] at h
    linear_combination h
  have h1 : A' (A 1) = 1 := by simpa using key 1 0
  have hI : A' (A I) = I := by simpa using key 0 1
  have hz : z.re • (1 : ℂ) + z.im • I = z := by simp [Complex.real_smul, Complex.re_add_im]
  rw [← hz]
  simp only [map_add, map_smul, h1, hI]

/-- **A homeomorphism with bounded periods is homotopic on the torus to a bounded bijection.** -/
theorem exists_pieces_homotopic_of_periods {N B : ℕ} {T : Set (EuclideanSpace ℝ (Fin 3))}
    {c c' : ℂ → EuclideanSpace ℝ (Fin 3)} {d d' : EuclideanSpace ℝ (Fin 3) → ℂ}
    (hT : IsTorusChart N T c d) (H : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3))
    (hT' : IsTorusChart N (H '' T) c' d')
    (hper : ∀ F : C(ℂ, ℂ), (∀ z, c' (F z) = H (c z)) → ∀ w ∈ ({1, I} : Set ℂ),
      |(F w - F 0).re| ≤ B ∧ |(F w - F 0).im| ≤ B) :
    ∃ (g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (hc : ContinuousOn g T)
      (hb : BijOn g T (H '' T)), HasPiecesOn (iteratedExp 2 (N + B + 10)) g T ∧
      (⟨hb.mapsTo.restrict, hc.mapsToRestrict hb.mapsTo⟩ : C(T, ↥(H '' T))).Homotopic
        (H.image T : C(T, ↥(H '' T))) := by
  obtain ⟨F, hF, -⟩ := hT'.exists_lift (γ := fun z => H (c z))
    (H.continuous.comp hT.continuous) fun z => mem_image_of_mem H (hT.apply_mem z)
  obtain ⟨G, hG, -⟩ := hT.exists_lift (γ := fun z => H.symm (c' z))
    (H.symm.continuous.comp hT'.continuous) fun z => by
      obtain ⟨x, hx, he⟩ := hT'.apply_mem z
      rwa [← he, H.symm_apply_apply]
  obtain ⟨A, hAF, hA, hAv⟩ := hT'.exists_periodMap
    (γ := fun z => H (c z)) (fun z a b => congrArg H (hT.apply_add z a b)) hF
  obtain ⟨A', hAG, hA', -⟩ := hT.exists_periodMap
    (γ := fun z => H.symm (c' z)) (fun z a b => congrArg H.symm (hT'.apply_add z a b)) hG
  have hleft : ∀ z, A' (A z) = z :=
    periodMap_comp_eq_id hT (fun z => by rw [hG, hF, H.symm_apply_apply]) hAF hAG hA
  have hright : ∀ z, A (A' z) = z :=
    periodMap_comp_eq_id hT' (fun z => by rw [hF, hG, H.apply_symm_apply]) hAG hAF hA'
  let g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x => c' (A (d x))
  -- the straight line of lifts
  let K : ℝ × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun p => c' (A (d p.2) + p.1 • (F (d p.2) - A (d p.2)))
  have hKc : ∀ s z, K (s, c z) = c' (A z + s • (F z - A z)) := fun s z => by
    obtain ⟨a, b, hab⟩ := (hT.eq_iff _ _).1 (hT.section_spec _ (hT.apply_mem z)).1
    obtain ⟨m, n, hmn⟩ := hA a b
    simp only [K]
    rw [show d (c z) = z + (a + b * I) by rw [← hab]; ring, hAF, map_add, hmn,
      show A z + (↑m + ↑n * I) + s • (F z + (↑m + ↑n * I) - (A z + (↑m + ↑n * I))) =
        A z + s • (F z - A z) + (m + n * I) by simp [Complex.real_smul]; ring]
    exact hT'.apply_add _ _ _
  have hgc : ∀ z, g (c z) = c' (A z) := fun z => by simpa [K, g] using hKc 0 z
  have hKcont : ContinuousOn K (Icc 0 1 ×ˢ T) := by
    rw [show Icc (0 : ℝ) 1 ×ˢ T =
      Prod.map id c '' (Icc 0 1 ×ˢ (Icc 0 1 ×ℂ Icc 0 1)) by rw [prodMap_image_prod,
        hT.image_square, image_id]]
    refine continuousOn_image_of_comp (isCompact_Icc.prod (isCompact_Icc.reProdIm isCompact_Icc))
      (continuous_id.prodMap hT.continuous).continuousOn ?_
    rw [show K ∘ Prod.map id c = fun q => c' (A q.2 + q.1 • (F q.2 - A q.2)) from
      funext fun q => hKc q.1 q.2]
    exact (hT'.continuous.comp (by fun_prop)).continuousOn
  have hgcont : ContinuousOn g T := hT.continuousOn_of_comp (by
    rw [show g ∘ c = fun z => c' (A z) from funext hgc]
    exact hT'.continuous.comp A.continuous)
  have hgb : BijOn g T (H '' T) := by
    refine ⟨fun x _ => hT'.apply_mem _, fun x hx y hy hxy => ?_, fun x hx => ?_⟩
    · rw [← hT.range_eq] at hx hy
      obtain ⟨z, rfl⟩ := hx
      obtain ⟨w, rfl⟩ := hy
      rw [hgc, hgc] at hxy
      obtain ⟨a, b, hab⟩ := (hT'.eq_iff _ _).1 hxy
      obtain ⟨m, n, hmn⟩ := hA' a b
      refine (hT.eq_iff z w).2 ⟨m, n, ?_⟩
      rw [← hmn, ← hab, map_sub, hleft, hleft]
    · rw [← hT'.range_eq] at hx
      obtain ⟨w, rfl⟩ := hx
      exact ⟨c (A' w), hT.apply_mem _, by rw [hgc, hright]⟩
  refine ⟨g, hgcont, hgb, ?_, ?_⟩
  · have hmaps : MapsTo (A ∘ d) T
        {z | |z.re| ≤ ((2 * B : ℕ) : ℝ) ∧ |z.im| ≤ ((2 * B : ℕ) : ℝ)} := fun x hx => by
      obtain ⟨h1, h2⟩ := hper F hF 1 (by simp)
      obtain ⟨h3, h4⟩ := hper F hF I (by simp)
      obtain ⟨⟨z1, z2⟩, z3, z4⟩ := (hT.section_spec x hx).2
      simp only [Function.comp_apply, mem_ofPred_eq]
      rw [hAv]
      simp only [Complex.real_smul, Complex.add_re, Complex.add_im, Complex.re_ofReal_mul,
        Complex.im_ofReal_mul]
      push_cast
      constructor <;> refine (abs_add_le _ _).trans ?_ <;>
        rw [abs_mul, abs_mul, abs_of_nonneg z1, abs_of_nonneg z3] <;>
        nlinarith [mul_le_mul z2 h1 (abs_nonneg _) zero_le_one,
          mul_le_mul z2 h2 (abs_nonneg _) zero_le_one, mul_le_mul z4 h3 (abs_nonneg _) zero_le_one,
          mul_le_mul z4 h4 (abs_nonneg _) zero_le_one]
    refine ((hT'.hasPiecesOn_box (2 * B)).comp ((hasPiecesOn_affine A.toLinearMap.toAffineMap
      univ).comp hT.piecesSection (mapsTo_univ _ _)) hmaps).mono ?_
    have hx : 10 ≤ N + B + 10 := by omega
    have hN : N ≤ N + B + 10 := by omega
    have hB : B + 3 ≤ N + B + 10 := by omega
    revert hx hN hB
    generalize N + B + 10 = x
    intro hx hN hB
    calc (2 * (2 * B + 1) + 1) ^ 2 * (N * 1) * (1 * N)
        ≤ (4 * x) ^ 2 * (x * 1) * (1 * x) := by gcongr; omega
      _ = 2 ^ 4 * x ^ 4 := by ring
      _ ≤ 2 ^ 4 * (2 ^ x) ^ 4 := by gcongr; exact Nat.lt_two_pow_self.le
      _ = 2 ^ (4 + x * 4) := by rw [← pow_mul, ← pow_add]
      _ ≤ 2 ^ 2 ^ x := Nat.pow_le_pow_right (by norm_num) (by
        obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le hx
        have := (Nat.lt_two_pow_self : y < 2 ^ y)
        rw [pow_add]
        norm_num
        omega)
      _ = iteratedExp 2 x := by simp [iteratedExp_succ]
  · have hmem : ∀ p : unitInterval × T,
        ((p.1 : ℝ), (p.2 : EuclideanSpace ℝ (Fin 3))) ∈ Icc (0 : ℝ) 1 ×ˢ T :=
      fun p => ⟨p.1.2, p.2.2⟩
    refine ⟨⟨⟨fun p => ⟨K (p.1, p.2), hT'.apply_mem _⟩, Continuous.subtype_mk
      (hKcont.comp_continuous (by fun_prop) hmem) _⟩, fun x => ?_, fun x => ?_⟩⟩
    · refine Subtype.ext ?_
      show c' _ = g x
      simp [g]
    · refine Subtype.ext ?_
      show c' _ = H x
      simp [hF, (hT.section_spec _ x.2).1]

end LowDimensionalTopology.Tower
