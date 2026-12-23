/-
Lists of tetrahedra fitted to given hulls.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Triangulated
import Canon.Lemmas.LowDimensionalTopology.Tower.PlacedOrder

/-!
# Lists fitted to hulls

A polyhedron has a list of tetrahedra placed linearly in which finitely many given hulls of four
points are unions of closed faces: with a point, a hull holds the face of the point.  The list is
found by making the absolute values of functions that decide the hulls affine on each tetrahedron.

## Main results

* `LowDimensionalTopology.Tower.exists_fitted_list`: the list.
-/

open Set Function Manifold3 NormalSurfaces NormalSurfaces.Retriangulate

noncomputable section

namespace LowDimensionalTopology.Tower

/-- A function whose absolute value is affine on a convex set has one weak sign there. -/
theorem nonneg_or_nonpos_of_abs_affine {E : Type*} [AddCommGroup E] [Module ℝ E]
    (ψ A : E →ᵃ[ℝ] ℝ) {C : Set E} (hC : Convex ℝ C) (hA : ∀ x ∈ C, |ψ x| = A x) :
    (∀ x ∈ C, 0 ≤ ψ x) ∨ ∀ x ∈ C, ψ x ≤ 0 := by
  by_contra! h
  obtain ⟨⟨x, hx, hxneg⟩, y, hy, hypos⟩ := h
  have hd : 0 < ψ y - ψ x := by linarith
  set u := -ψ x / (ψ y - ψ x) with hu
  have hu0 : 0 < u := div_pos (by linarith) hd
  have hu1 : u < 1 := (div_lt_one hd).2 (by linarith)
  have hz := hA _ (hC.lineMap_mem hx hy ⟨hu0.le, hu1.le⟩)
  rw [AffineMap.apply_lineMap, AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring,
    AffineMap.lineMap_apply_ring, ← hA x hx, ← hA y hy] at hz
  have hzero : (1 - u) * ψ x + u * ψ y = 0 := by
    rw [hu]
    field_simp
    ring
  rw [hzero, abs_zero] at hz
  nlinarith [abs_pos.2 hxneg.ne, abs_pos.2 hypos.ne']

/-- Values of one weak sign at the weights of a point decide those at the weights on its
support. -/
theorem sign_sum_mul {ι : Type*} [Fintype ι] {c y y' : ι → ℝ} (hc : (∀ b, 0 ≤ c b) ∨ ∀ b, c b ≤ 0)
    (hy : ∀ b, 0 ≤ y b) (hy' : ∀ b, 0 ≤ y' b) (hsupp : ∀ b, y b = 0 → y' b = 0) :
    SignType.sign (∑ b, y' b * c b) = SignType.sign (∑ b, y b * c b) ∨
      SignType.sign (∑ b, y' b * c b) = 0 := by
  rcases hc with hc | hc
  · have h₀ : 0 ≤ ∑ b, y b * c b := Finset.sum_nonneg fun b _ => mul_nonneg (hy b) (hc b)
    have h₁ : 0 ≤ ∑ b, y' b * c b := Finset.sum_nonneg fun b _ => mul_nonneg (hy' b) (hc b)
    rcases h₀.lt_or_eq with h₀ | h₀
    · rcases h₁.lt_or_eq with h₁ | h₁
      · exact .inl (by rw [sign_pos h₀, sign_pos h₁])
      · exact .inr (by rw [← h₁, sign_zero])
    · refine .inr (sign_eq_zero_iff.2 (Finset.sum_eq_zero fun b _ => ?_))
      rcases mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun b _ =>
        mul_nonneg (hy b) (hc b)).1 h₀.symm b (Finset.mem_univ b)) with h | h
      · rw [hsupp b h, zero_mul]
      · rw [h, mul_zero]
  · have hn : ∀ {z : ι → ℝ}, (∀ b, 0 ≤ z b) → ∀ b, z b * c b ≤ 0 := fun hz b =>
      mul_nonpos_of_nonneg_of_nonpos (hz b) (hc b)
    have h₀ : ∑ b, y b * c b ≤ 0 := Finset.sum_nonpos fun b _ => hn hy b
    have h₁ : ∑ b, y' b * c b ≤ 0 := Finset.sum_nonpos fun b _ => hn hy' b
    rcases h₀.lt_or_eq with h₀ | h₀
    · rcases h₁.lt_or_eq with h₁ | h₁
      · exact .inl (by rw [sign_neg h₀, sign_neg h₁])
      · exact .inr (by rw [h₁, sign_zero])
    · refine .inr (sign_eq_zero_iff.2 (Finset.sum_eq_zero fun b _ => ?_))
      rcases mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonpos fun b _ => hn hy b).1 h₀ b
        (Finset.mem_univ b)) with h | h
      · rw [hsupp b h, zero_mul]
      · rw [h, mul_zero]

open scoped Classical in
/-- **A list fitted to hulls.** -/
theorem exists_fitted_list {t m : ℕ} {X : Set (EuclideanSpace ℝ (Fin 3))}
    (hX : IsPolyhedronWith t X) (hreg : X ⊆ closure (interior X))
    (𝒮 : Finset (Finset (EuclideanSpace ℝ (Fin 3)))) (hm : 𝒮.card ≤ m)
    (h𝒮 : ∀ S ∈ 𝒮, S.card ≤ 4) :
    ∃ (d : ℕ × List (List ℕ)) (P : (Fin (d.1 + 1) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)),
      IsTetrahedronList d ∧
      (tetraList d).length ≤ (128 * t + 128 * (m * 2 ^ (128 * m)) + 2) ^ 12 ∧
      d.1 ≤ 4 * (128 * t + 128 * (m * 2 ^ (128 * m)) + 2) ^ 12 ∧
      InjOn P (tetrahedraSpace d) ∧ P '' tetrahedraSpace d = X ∧
      (∀ u ∈ tetrahedraSpace d, ∀ v ∈ tetrahedraSpace d,
        (∀ i, u i = 0 → v i = 0) → P u ∈ frontier X → P v ∈ frontier X) ∧
      ∀ S ∈ 𝒮, ∀ u ∈ tetrahedraSpace d, ∀ v ∈ tetrahedraSpace d, (∀ i, u i = 0 → v i = 0) →
        P u ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 3))) →
        P v ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 3))) := by
  choose ψ hψ using fun S : 𝒮 => exists_hull_coords (h𝒮 S S.2)
  let ι := ↥𝒮 × Fin (2 ^ 4 * (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) + 1))
  let f : EuclideanSpace ℝ (Fin 3) → ι → ℝ := fun x k => |ψ k.1 k.2 x|
  let e : Fin (2 ^ Fintype.card ι) ≃ (ι → Bool) :=
    (Fintype.equivFinOfCardEq (by simp)).symm
  have hf : HasPiecesOn (2 ^ Fintype.card ι) f X := by
    refine ⟨fun j => AffineMap.pi fun k => if e j k then ψ k.1 k.2 else -ψ k.1 k.2,
      fun x _ => ⟨e.symm fun k => decide (0 ≤ ψ k.1 k.2 x), funext fun k => ?_⟩⟩
    simp only [AffineMap.pi_apply, Equiv.apply_symm_apply, f]
    split_ifs with h <;> simp only [decide_eq_true_eq] at h
    · exact abs_of_nonneg h
    · exact abs_of_neg (lt_of_not_ge h)
  have hfc : Continuous f := continuous_pi fun k =>
    (ψ k.1 k.2).continuous_of_finiteDimensional.abs
  obtain ⟨d, V, P, hlist, hlen, hlab, -, hV, hspace, hinj, himage, hfaces, haff⟩ :=
    exists_triangulated_piece hX hf hfc.continuousOn hreg
  have hι : Fintype.card ι ≤ 64 * m := by
    simp only [ι, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, finrank_euclideanSpace_fin]
    omega
  have hN : 128 * t + 2 * (Module.finrank ℝ (ι → ℝ) * (2 ^ Fintype.card ι) ^ 2) + 2 ≤
      128 * t + 128 * (m * 2 ^ (128 * m)) + 2 := by
    rw [Module.finrank_fintype_fun_eq_card, ← pow_mul]
    have := Nat.mul_le_mul hι (Nat.pow_le_pow_right (show 0 < 2 by norm_num)
      (show Fintype.card ι * 2 ≤ 128 * m by omega))
    nlinarith
  refine ⟨d, P, hlist, hlen.trans (Nat.pow_le_pow_left hN _),
    hlab.trans (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hN _)), hinj, himage, hfaces,
    fun S hS u hu v hv huv huS => ?_⟩
  rw [hspace] at hu
  obtain ⟨s, y, hy, rfl⟩ := mem_iUnion.1 hu
  obtain ⟨y', hy', rfl⟩ := exists_placeMap_eq hV (z := v)
    (Conjugacy.mem_tetrahedraSpace.1 hv).choose_spec.2.1 fun k hk => by
      by_contra hr
      exact hk (huv k (placeMap_apply_of_notMem _ _ fun b hb => hr ⟨b, hb⟩))
  refine hψ ⟨S, hS⟩ _ huS _ fun k => ?_
  set C := P '' (placeMap V s '' stdSimplex ℝ (Fin 4))
  have hC : Convex ℝ C := ((convex_stdSimplex ℝ _).linear_image _).linear_image _
  obtain ⟨A, hA⟩ := haff s
  have hweak := nonneg_or_nonpos_of_abs_affine (ψ ⟨S, hS⟩ k)
    ((LinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) ((⟨S, hS⟩, k) : ι)).toAffineMap.comp A) hC
    fun x hx => by simpa [f] using congrFun (hA hx) ((⟨S, hS⟩, k) : ι)
  let c : Fin 4 → ℝ := fun b => ψ ⟨S, hS⟩ k (P (placeMap V s (Pi.single b 1)))
  have hcC : ∀ b, P (placeMap V s (Pi.single b 1)) ∈ C := fun b =>
    mem_image_of_mem _ (mem_image_of_mem _ (single_mem_stdSimplex ℝ b))
  have hval : ∀ z ∈ stdSimplex ℝ (Fin 4),
      ψ ⟨S, hS⟩ k (P (placeMap V s z)) = ∑ b, z b * c b := fun z hz => by
    have e₁ : P (placeMap V s z) = ∑ b, z b • P (placeMap V s (Pi.single b 1)) := by
      conv_lhs => rw [pi_eq_sum_univ' z]
      simp
    have e₂ : ∀ x, ψ ⟨S, hS⟩ k x = (ψ ⟨S, hS⟩ k).linear x + ψ ⟨S, hS⟩ k 0 :=
      fun x => congrFun (ψ ⟨S, hS⟩ k).decomp x
    simp only [c]
    have e₃ : ∀ b, z b * ψ ⟨S, hS⟩ k (P (placeMap V s (Pi.single b 1))) =
        z b * (ψ ⟨S, hS⟩ k).linear (P (placeMap V s (Pi.single b 1))) + z b * ψ ⟨S, hS⟩ k 0 :=
      fun b => by rw [e₂, mul_add]
    rw [e₁, e₂, map_sum]
    simp only [map_smul, smul_eq_mul, e₃, Finset.sum_add_distrib, ← Finset.sum_mul, hz.2, one_mul]
  simp only [signsAt]
  rw [hval y hy, hval y' hy']
  exact sign_sum_mul (hweak.imp (fun h b => h _ (hcC b)) fun h b => h _ (hcC b)) hy.1 hy'.1
    fun b hb => by
      simpa [placeMap_apply_label hV] using huv (V s b) (by simp [placeMap_apply_label hV, hb])

end LowDimensionalTopology.Tower
