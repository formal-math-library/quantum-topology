/-
Elements of a side that conjugate one circle to another come from the torus.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Peripheral.Sides

/-!
# Peripheral arcs of a split

When the periods of the torus are malnormal and no strand comes from the surface, an element of
the first piece that conjugates one circle of the surface to another or its inverse is a power of
the circle, or one strand of that piece times such a power, and the sign is positive.

## Main results

* `CyclicSurgery.Split.exists_vertical_of_conj`: on either side.
* `CyclicSurgery.Split.exists_strandOne_of_conj`: in the first piece.
* `CyclicSurgery.Split.sideStrand_notMem_range`: strands between circles that are not conjugate.
-/

open Set Topology

noncomputable section

namespace CyclicSurgery.Split

variable {M : Type*} [TopologicalSpace M] (S : Split M) [PathConnectedSpace S.surface]
  (x₀ : S.surface)

/-- A based circle in the manifold is its period carried along the torus. -/
theorem map_val_loop (i : ℕ) :
    FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(S.surface, M)) x₀
        (S.loop x₀ i) =
      S.globalClass x₀ (0, 1) (0, ((i + 1 : ℕ) : ℤ)) * S.periodHom x₀ (.ofAdd (1, 0)) *
        (S.globalClass x₀ (0, 1) (0, ((i + 1 : ℕ) : ℤ)))⁻¹ := by
  have hA := S.surface_subset_side true
  have h := (congrArg (S.sideHom x₀ true) (S.map_loop x₀ hA i
      ((S.mapsTo_segment_circle (i + 1)).mono_right hA))).trans
    (S.map_planeClass x₀ hA (0, ((i + 1 : ℕ) : ℤ)) (1, ((i + 1 : ℕ) : ℤ))
      ((S.mapsTo_segment_circle (i + 1)).mono_right hA))
  rw [show S.sideHom x₀ true (FundamentalGroup.map ⟨Set.inclusion hA, continuous_inclusion hA⟩ x₀
    (S.loop x₀ i)) = _ from S.sideHom_sideIncl x₀ true (S.loop x₀ i)] at h
  rw [h, S.globalClass_inv x₀]
  have e := S.globalClass_add x₀ (0, 1) (0, ((i + 1 : ℕ) : ℤ)) 1 0
  simp only [Prod.mk_add_mk, zero_add, mul_zero, add_zero] at e
  conv_rhs => rw [← e]
  show _ = _ * S.globalClass x₀ (0, 1) ((0, 1) + ((1 : ℤ), 2 * (S.num : ℤ) * 0)) * _
  simp only [Prod.mk_add_mk, zero_add, mul_zero, add_zero]
  rw [S.globalClass_mul, S.globalClass_mul]

/-- The period `(m, n)` carried to two circles is the vertical segment between them times the
power `m` of the first. -/
theorem globalClass_mul_periodHom_mul (p q : ℤ) (m n : ℤ) :
    S.globalClass x₀ (0, 1) (0, q) * S.periodHom x₀ (.ofAdd (m, n)) *
        (S.globalClass x₀ (0, 1) (0, p))⁻¹ =
      S.globalClass x₀ (0, p) (0, q + 2 * S.num * n) *
        (S.globalClass x₀ (0, 1) (0, p) * S.periodHom x₀ (.ofAdd (1, 0)) ^ m *
          (S.globalClass x₀ (0, 1) (0, p))⁻¹) := by
  have hv : S.globalClass x₀ (0, p) (0, q + 2 * S.num * n) =
      S.globalClass x₀ (0, 1) (0, q) * S.periodHom x₀ (.ofAdd (0, n)) *
        (S.globalClass x₀ (0, 1) (0, p))⁻¹ := by
    rw [← S.globalClass_add x₀ (0, 1) (0, q) 0 n, S.globalClass_inv x₀]
    show _ = _ * S.globalClass x₀ (0, 1) ((0, 1) + (0, 2 * (S.num : ℤ) * n)) * _
    rw [S.globalClass_mul, S.globalClass_mul]
    simp
  rw [hv, ← map_zpow, show (Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ))) ^ m =
    Multiplicative.ofAdd (m, 0) from Multiplicative.toAdd.injective (by simp)]
  simp only [mul_assoc, inv_mul_cancel_left]
  rw [← mul_assoc (S.periodHom x₀ _) (S.periodHom x₀ _), ← map_mul,
    show (Multiplicative.ofAdd ((0 : ℤ), n)) * Multiplicative.ofAdd (m, 0) =
      Multiplicative.ofAdd (m, n) from Multiplicative.toAdd.injective (by simp)]

omit [PathConnectedSpace S.surface] in
/-- A strand is outside the surface when the circles on its two ends are not conjugate in it. -/
theorem sideStrand_notMem_range [PathConnectedSpace S.surface] (hinj : Function.Injective
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(S.surface, M)) x₀))
    (hnc : ∀ l d, d * S.loop x₀ l * d⁻¹ ≠ S.loop x₀ (l + 1)) {k : ℕ} (hk : 0 < k) :
    S.sideStrand x₀ k ∉ (S.sideIncl x₀ (decide (Odd k))).range := by
  obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
  rintro ⟨d, hd⟩
  refine hnc l d (S.injective_sideIncl x₀ hinj (decide (Odd (l + 1))) ?_)
  rw [map_mul, map_mul, map_inv, hd]
  exact S.strand_mul_loop_mul_inv x₀ (S.surface_subset_side _) l (S.annulus_subset_side (l + 1))

variable (hM : TopManifold.IsTopologicalManifold 3 M)
  (h₁ : IsPathConnected S.pieceOne) (h₂ : IsPathConnected S.pieceTwo)
  (hflat : ∀ n ∈ S.surface, n ∉ range S.collar →
    ∃ Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2) × ℝ), n ∈ Φ.source ∧
      ∀ y ∈ Φ.source, (y ∈ S.pieceOne ↔ 0 ≤ (Φ y).2) ∧ (y ∈ S.pieceTwo ↔ (Φ y).2 ≤ 0))
  (hinj : Function.Injective
    (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(S.surface, M)) x₀))
  (hs : ∀ k, 0 < k → S.sideStrand x₀ k ∉ (S.sideIncl x₀ (decide (Odd k))).range)
  (hmal : ∀ h, h * S.periodHom x₀ (.ofAdd (1, 0)) * h⁻¹ ∈ (S.periodHom x₀).range →
    h ∈ (S.periodHom x₀).range)
  (htwo : S.periodHom x₀ (.ofAdd (2, 0)) ≠ 1)

include hM h₁ h₂ hflat hinj hs hmal htwo in
/-- An element of a side that conjugates a circle to another or its inverse keeps the sign and
is, up to a power of the circle, a vertical segment that crosses at most one annulus, one of that
side. -/
theorem exists_vertical_of_conj {b : Bool} (g : S.SideGroup x₀ b) {i i' : ℕ} {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1)
    (h : g * S.sideIncl x₀ b (S.loop x₀ i) * g⁻¹ = S.sideIncl x₀ b (S.loop x₀ i') ^ ε) :
    ε = 1 ∧ ∃ m n : ℤ,
      S.sideHom x₀ b (g * (S.sideIncl x₀ b (S.loop x₀ i) ^ m)⁻¹) =
        S.globalClass x₀ (0, ((i + 1 : ℕ) : ℤ)) (0, ((i' + 1 : ℕ) : ℤ) + 2 * S.num * n) ∧
      (((i' + 1 : ℕ) : ℤ) + 2 * S.num * n = ((i + 1 : ℕ) : ℤ) ∨
        (((i' + 1 : ℕ) : ℤ) + 2 * S.num * n = ((i + 1 : ℕ) : ℤ) + 1 ∧
          b = decide (Odd ((i + 1 : ℕ) : ℤ))) ∨
        (((i + 1 : ℕ) : ℤ) = ((i' + 1 : ℕ) : ℤ) + 2 * S.num * n + 1 ∧
          b = decide (Odd (((i' + 1 : ℕ) : ℤ) + 2 * S.num * n)))) := by
  have h' := congrArg (S.sideHom x₀ b) h
  simp only [map_mul, map_inv, map_zpow, S.sideHom_sideIncl, S.map_val_loop x₀, conj_zpow] at h'
  set t := S.periodHom x₀ (.ofAdd (1, 0))
  set c := S.globalClass x₀ (0, 1) (0, ((i + 1 : ℕ) : ℤ))
  set c' := S.globalClass x₀ (0, 1) (0, ((i' + 1 : ℕ) : ℤ))
  set G := S.sideHom x₀ b g
  have hh : (c'⁻¹ * G * c) * t * (c'⁻¹ * G * c)⁻¹ = t ^ ε := by
    calc (c'⁻¹ * G * c) * t * (c'⁻¹ * G * c)⁻¹ = c'⁻¹ * (G * (c * t * c⁻¹) * G⁻¹) * c' := by group
      _ = t ^ ε := by rw [h']; group
  obtain ⟨v, hv⟩ := hmal _ (hh ▸ zpow_mem (MonoidHom.mem_range.2 ⟨_, rfl⟩) ε)
  have ht : t = t ^ ε := by
    rw [← hv, ← map_inv, ← map_mul, ← map_mul, mul_comm v, mul_inv_cancel_right] at hh
    exact hh
  have hε1 : ε = 1 := by
    refine hε.resolve_right fun he => htwo ?_
    rw [show Multiplicative.ofAdd ((2 : ℤ), (0 : ℤ)) =
      Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ)) * Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ)) from rfl,
      map_mul]
    calc t * t = t * t ^ ε := by rw [← ht]
      _ = 1 := by rw [he, zpow_neg_one, mul_inv_cancel]
  obtain ⟨⟨m, n⟩, rfl⟩ := Multiplicative.ofAdd.surjective v
  have hG : G = c' * S.periodHom x₀ (.ofAdd (m, n)) * c⁻¹ := by rw [hv]; group
  rw [S.globalClass_mul_periodHom_mul x₀] at hG
  have heq : S.sideHom x₀ b (g * (S.sideIncl x₀ b (S.loop x₀ i) ^ m)⁻¹) =
      S.globalClass x₀ (0, ((i + 1 : ℕ) : ℤ)) (0, ((i' + 1 : ℕ) : ℤ) + 2 * S.num * n) := by
    rw [map_mul, map_inv, map_zpow, S.sideHom_sideIncl, S.map_val_loop x₀, conj_zpow]
    exact mul_inv_eq_iff_eq_mul.2 hG
  exact ⟨hε1, m, n, heq, S.eq_of_vertical_mem_range x₀ hM h₁ h₂ hflat hinj hs ⟨_, heq⟩⟩

include hM h₁ h₂ hflat hinj hs hmal htwo in
/-- **Peripheral arcs in the first piece.** -/
theorem exists_strandOne_of_conj
    (g : FundamentalGroup S.pieceOne (Set.inclusion inter_subset_left x₀)) {i i' : ℕ}
    (hi : i < 2 * S.num) (hi' : i' < 2 * S.num) {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (h : g * S.surfaceHomOne x₀ (S.loop x₀ i) * g⁻¹ = S.surfaceHomOne x₀ (S.loop x₀ i') ^ ε) :
    ε = 1 ∧ ∃ m : ℤ,
      (i' = i ∧ g = S.surfaceHomOne x₀ (S.loop x₀ i) ^ m) ∨
      (∃ j, i = 2 * j ∧ i' = 2 * j + 1 ∧
        g = S.strandOne x₀ j * S.surfaceHomOne x₀ (S.loop x₀ i) ^ m) ∨
      ∃ j, i = 2 * j + 1 ∧ i' = 2 * j ∧
        g = (S.strandOne x₀ j)⁻¹ * S.surfaceHomOne x₀ (S.loop x₀ i) ^ m := by
  obtain ⟨hε1, m, n, heq, hpos⟩ :=
    S.exists_vertical_of_conj x₀ hM h₁ h₂ hflat hinj hs hmal htwo (b := true) g hε h
  change S.pieceHomOne x₀ (g * (S.surfaceHomOne x₀ (S.loop x₀ i) ^ m)⁻¹) = _ at heq
  have hpinj := (S.injective_pieceHom x₀ hM h₁ h₂ hflat hinj).1
  have hstrand : ∀ j, S.pieceHomOne x₀ (S.strandOne x₀ j) =
      S.globalClass x₀ (0, ((2 * j + 1 : ℕ) : ℤ)) (0, ((2 * j + 1 + 1 : ℕ) : ℤ)) := fun j =>
    S.map_planeClass x₀ inter_subset_left _ _ fun _ hz =>
      S.annulus_subset_pieceOne (odd_two_mul_add_one j) (S.mapsTo_segment_strand _ hz)
  have hn : n = 0 ∧ (i' = i ∨ (i' = i + 1 ∧ Even i) ∨ (i = i' + 1 ∧ Even i')) := by
    have hpos' := hpos.imp_right fun h => h.imp (And.imp_right fun e => of_decide_eq_true e.symm)
      (And.imp_right fun e => of_decide_eq_true e.symm)
    have hbd : 2 * (S.num : ℤ) * |n| < 4 * S.num := by
      rw [← abs_of_pos (show (0 : ℤ) < 2 * S.num by have := S.num_pos; omega), ← abs_mul]
      have := S.num_pos
      rw [abs_lt]
      rcases hpos' with hp | ⟨hp, -⟩ | ⟨hp, -⟩ <;>
        constructor <;> omega
    have hn' : |n| < 2 := by nlinarith [S.num_pos]
    rw [abs_lt] at hn'
    simp only [Int.odd_iff] at hpos'
    simp only [Nat.even_iff]
    obtain rfl | rfl | rfl : n = -1 ∨ n = 0 ∨ n = 1 := by omega
    all_goals omega
  obtain ⟨rfl, hcases⟩ := hn
  refine ⟨hε1, m, ?_⟩
  rw [mul_zero, add_zero] at heq
  rcases hcases with rfl | ⟨rfl, hev⟩ | ⟨rfl, hev⟩
  · refine Or.inl ⟨rfl, mul_inv_eq_one.1 ((map_eq_one_iff _ hpinj).1 ?_)⟩
    rw [heq, S.globalClass_self]
  · obtain ⟨j, rfl⟩ := hev.two_dvd
    refine Or.inr (Or.inl ⟨j, rfl, rfl, mul_inv_eq_iff_eq_mul.1 (hpinj ?_)⟩)
    rw [heq, hstrand]
  · obtain ⟨j, rfl⟩ := hev.two_dvd
    refine Or.inr (Or.inr ⟨j, rfl, rfl, mul_inv_eq_iff_eq_mul.1 (hpinj ?_)⟩)
    rw [heq, map_inv, hstrand, S.globalClass_inv]

end CyclicSurgery.Split

end
