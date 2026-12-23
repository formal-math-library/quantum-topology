/-
A bounded map of two polyhedral tori in the class of a homeomorphism of space, from their charts.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.CanonicalSlopes.Homotopy
import Canon.Lemmas.LowDimensionalTopology.MoveBound.TowerArith
import Canon.Lemmas.LowDimensionalTopology.Tower.SidePeriods.Bound
import Canon.Diagram.MoveBound.Proofs.Tower.CanonicalSlopes.Sides
import Canon.Lemmas.LowDimensionalTopology.Tower.SidePeriods.Slopes
import Canon.Lemmas.LowDimensionalTopology.Tower.SidePeriods.Transport

/-!
# The periods of a homeomorphism of space on a polyhedral torus

A polyhedral torus in space has a slope on each of its two sides, of bounded size and with
determinant one.  A homeomorphism of space carries sides to sides, so slopes to slopes up to sign.
Hence its periods in flat coordinates are bounded, and on the torus it is homotopic to a bounded
bijection.

## Main results

* `LowDimensionalTopology.Tower.exists_pieces_homotopic_of_charts`
-/

open Set Diagram Complex

noncomputable section

namespace LowDimensionalTopology.Tower

/-- A side with a slope has a slope of bounded size. -/
theorem abs_slope_le {t N : ℕ} {T X : Set (EuclideanSpace ℝ (Fin 3))}
    {c : ℂ → EuclideanSpace ℝ (Fin 3)} {d : EuclideanSpace ℝ (Fin 3) → ℂ}
    (hT : IsPolyhedronWith t T) (hc : IsTorusChart N T c d) {c' : C(ℂ, T)}
    (hcc : ∀ z, (c' z : EuclideanSpace ℝ (Fin 3)) = c z) (hX : IsClosed X) (hTX : T ⊆ X)
    (hfr : frontier X ⊆ T) {u : ℤ × ℤ} (hu : sidePeriods c' X = range fun k : ℤ => k • u)
    (hu0 : u ≠ 0) :
    |u.1| ≤ (iteratedExp 4 (t + N + 10) : ℕ) ∧ |u.2| ≤ (iteratedExp 4 (t + N + 10) : ℕ) := by
  obtain ⟨v, hv, hv0, h₁, h₂⟩ :=
    exists_small_mem_sidePeriods hT hc hcc hX hTX hfr (hu ▸ ⟨1, one_zsmul u⟩) hu0
  obtain ⟨n, rfl⟩ := hu ▸ hv
  have hn : 1 ≤ |n| := abs_pos.2 fun h : n = 0 => hv0 (by simp [h])
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, abs_mul] at h₁ h₂
  exact ⟨(le_mul_of_one_le_left (abs_nonneg _) hn).trans h₁,
    (le_mul_of_one_le_left (abs_nonneg _) hn).trans h₂⟩

/-- **The slopes of a polyhedral torus are bounded.** -/
theorem exists_slopes_le {t N : ℕ} {T : Set (EuclideanSpace ℝ (Fin 3))}
    {c : ℂ → EuclideanSpace ℝ (Fin 3)} {d : EuclideanSpace ℝ (Fin 3) → ℂ}
    (hT : IsPolyhedronWith t T) (hom : Nonempty (T ≃ₜ Circle × Circle))
    (hc : IsTorusChart N T c d) {c' : C(ℂ, T)} (hc' : IsLatticeCover c')
    (hcc : ∀ z, (c' z : EuclideanSpace ℝ (Fin 3)) = c z) :
    ∃ u w : ℤ × ℤ, |u.1 * w.2 - u.2 * w.1| = 1 ∧
      sidePeriods c' (innerSide T) = range (fun k : ℤ => k • u) ∧
      sidePeriods c' (outerSide T) = range (fun k : ℤ => k • w) ∧
      ∀ k ∈ [u.1, u.2, w.1, w.2], |k| ≤ (iteratedExp 4 (t + N + 10) : ℕ) := by
  obtain ⟨u, w, hdet, hu, hw⟩ := hc'.exists_slopes (isCompact_innerSide hT.isCompact)
    (isClosed_outerSide hT.isClosed) (innerSide_union_outerSide T) (innerSide_inter_outerSide T)
    (hT.nonempty_innerSide_sdiff hom)
  have h₁ := abs_slope_le hT hc hcc (isClosed_innerSide hT.isClosed) subset_union_left
    (frontier_innerSide_subset hT.isClosed) hu fun h => by simp [h] at hdet
  have h₂ := abs_slope_le hT hc hcc (isClosed_outerSide hT.isClosed) subset_union_left
    (frontier_outerSide_subset hT.isClosed) hw fun h => by simp [h] at hdet
  exact ⟨u, w, hdet, hu, hw, by simp [h₁, h₂]⟩

/-- An integer pair with bounded values on a bounded basis is bounded. -/
theorem abs_le_of_apply_basis {m u w : ℤ × ℤ} {r s M : ℤ} (hdet : |u.1 * w.2 - u.2 * w.1| = 1)
    (hu₁ : |u.1| ≤ M) (hu₂ : |u.2| ≤ M) (hw₁ : |w.1| ≤ M) (hw₂ : |w.2| ≤ M) (hr : |r| ≤ M)
    (hs : |s| ≤ M) (h₁ : m.1 * u.1 + m.2 * u.2 = r) (h₂ : m.1 * w.1 + m.2 * w.2 = s) :
    |m.1| ≤ 2 * M ^ 2 ∧ |m.2| ≤ 2 * M ^ 2 := by
  have hM : 0 ≤ M := (abs_nonneg r).trans hr
  have key : ∀ k a b a' b' : ℤ, k * (u.1 * w.2 - u.2 * w.1) = a * b - a' * b' → |a| ≤ M →
      |b| ≤ M → |a'| ≤ M → |b'| ≤ M → |k| ≤ 2 * M ^ 2 := fun k a b a' b' h ha hb ha' hb' => by
    have := congrArg abs h
    rw [abs_mul, hdet, mul_one] at this
    rw [this]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    nlinarith [mul_le_mul ha hb (abs_nonneg _) hM, mul_le_mul ha' hb' (abs_nonneg _) hM]
  exact ⟨key m.1 r w.2 s u.2 (by rw [← h₁, ← h₂]; ring) hr hw₂ hs hu₂,
    key m.2 u.1 s w.1 r (by rw [← h₁, ← h₂]; ring) hu₁ hs hw₁ hr⟩

/-- A lift of a map that takes bounded slopes to bounded slopes, up to sign, has bounded
periods. -/
theorem abs_lift_sub_le {M : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {k : C(ℂ, X)} {k' : C(ℂ, Y)} (hk : IsLatticeCover k) (hk' : IsLatticeCover k') (h : C(X, Y))
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {N : ℕ} {S : Set V} {c' : ℂ → V}
    {d' : V → ℂ} {γ : ℂ → V} (hγ : ∀ z (a b : ℤ), γ (z + (a + b * I)) = γ z)
    (hc' : IsTorusChart N S c' d') {F : C(ℂ, ℂ)} (hF : ∀ z, c' (F z) = γ z)
    (hFh : ∀ z, k' (F z) = h (k z)) {u w u' w' : ℤ × ℤ} {g₁ g₂ : C(Y, Circle)} {p q : ℤ}
    (hdet' : |u'.1 * w'.2 - u'.2 * w'.1| = 1)
    (hle : |u.1| ≤ (M : ℤ) ∧ |u.2| ≤ (M : ℤ) ∧ |w.1| ≤ (M : ℤ) ∧ |w.2| ≤ (M : ℤ))
    (hle' : |u'.1| ≤ (M : ℤ) ∧ |u'.2| ≤ (M : ℤ) ∧ |w'.1| ≤ (M : ℤ) ∧ |w'.2| ≤ (M : ℤ))
    (hp : |p| = 1) (hq : |q| = 1) (hg₁ : periods k' g₁ = u') (hg₂ : periods k' g₂ = w')
    (hp' : periods k (g₁.comp h) = p • u) (hq' : periods k (g₂.comp h) = q • w) :
    ∀ z ∈ ({1, I} : Set ℂ), |(F z - F 0).re| ≤ ((2 * M ^ 2 : ℕ) : ℝ) ∧
      |(F z - F 0).im| ≤ ((2 * M ^ 2 : ℕ) : ℝ) := by
  obtain ⟨A, hAF, hA, -⟩ := hc'.exists_periodMap hγ hF
  obtain ⟨m₁, m₂, hm⟩ := hA 1 0
  obtain ⟨n₁, n₂, hn⟩ := hA 0 1
  simp only [Int.cast_one, Int.cast_zero, zero_mul, add_zero, zero_add, one_mul] at hm hn
  have hlin : ∀ a b : ℤ, A (a + b * I) =
      ((a * m₁ + b * n₁ : ℤ) : ℂ) + ((a * m₂ + b * n₂ : ℤ) : ℂ) * I := fun a b => by
    rw [show (a : ℂ) + b * I = (a : ℝ) • (1 : ℂ) + (b : ℝ) • I by simp [Complex.real_smul],
      map_add, map_smul, map_smul, hm, hn]
    simp [Complex.real_smul]
    ring
  have hstep : ∀ z (a b : ℤ), F (z + (a + b * I)) =
      F z + (((a * m₁ + b * n₁ : ℤ) : ℂ) + ((a * m₂ + b * n₂ : ℤ) : ℂ) * I) :=
    fun z a b => by rw [hAF, hlin]
  have hper := hk.periods_comp hk' h hFh (m := (m₁, m₂)) (n := (n₁, n₂)) hstep
  rw [hper, hg₁, Prod.ext_iff] at hp'
  rw [hper, hg₂, Prod.ext_iff] at hq'
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hp' hq'
  have hsgn : ∀ {p x : ℤ}, |p| = 1 → |x| ≤ (M : ℤ) → |p * x| ≤ (M : ℤ) := fun hp hx => by
    rwa [abs_mul, hp, one_mul]
  obtain ⟨hM₁, hM₂⟩ := abs_le_of_apply_basis (m := (m₁, m₂)) hdet' hle'.1 hle'.2.1 hle'.2.2.1
    hle'.2.2.2 (hsgn hp hle.1) (hsgn hq hle.2.2.1) hp'.1 hq'.1
  obtain ⟨hN₁, hN₂⟩ := abs_le_of_apply_basis (m := (n₁, n₂)) hdet' hle'.1 hle'.2.1 hle'.2.2.1
    hle'.2.2.2 (hsgn hp hle.2.1) (hsgn hq hle.2.2.2) hp'.2 hq'.2
  have hcast : ∀ {x : ℤ}, |x| ≤ 2 * (M : ℤ) ^ 2 → |(x : ℝ)| ≤ ((2 * M ^ 2 : ℕ) : ℝ) := fun h =>
    by exact_mod_cast h
  rintro z (rfl | rfl)
  · have := hstep 0 1 0
    simp only [Int.cast_one, Int.cast_zero, zero_mul, add_zero, zero_add, one_mul] at this
    rw [this, add_sub_cancel_left]
    exact ⟨by simpa using hcast hM₁, by simpa using hcast hM₂⟩
  · have := hstep 0 0 1
    simp only [Int.cast_one, Int.cast_zero, zero_mul, zero_add, one_mul] at this
    rw [this, add_sub_cancel_left]
    exact ⟨by simpa using hcast hN₁, by simpa using hcast hN₂⟩

/-- **A homeomorphism of space between charted polyhedral tori is homotopic on the torus to a
bounded bijection.** -/
theorem exists_pieces_homotopic_of_charts {t N : ℕ} {T : Set (EuclideanSpace ℝ (Fin 3))}
    (H : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3))
    {c c' : ℂ → EuclideanSpace ℝ (Fin 3)} {d d' : EuclideanSpace ℝ (Fin 3) → ℂ}
    (hT : IsPolyhedronWith t T) (hT' : IsPolyhedronWith t (H '' T))
    (hom : Nonempty (T ≃ₜ Circle × Circle)) (hc : IsTorusChart N T c d)
    (hc' : IsTorusChart N (H '' T) c' d') :
    ∃ (g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (hc : ContinuousOn g T)
      (hb : BijOn g T (H '' T)), HasPiecesOn (iteratedExp 8 (t + N + 10)) g T ∧
      (⟨hb.mapsTo.restrict, hc.mapsToRestrict hb.mapsTo⟩ : C(T, ↥(H '' T))).Homotopic
        (H.image T : C(T, ↥(H '' T))) := by
  set M := iteratedExp 4 (t + N + 10)
  obtain ⟨k, hk, hkc⟩ := hc.exists_isLatticeCover
  obtain ⟨k', hk', hkc'⟩ := hc'.exists_isLatticeCover
  obtain ⟨u, w, hdet, hu, hw, hle⟩ := exists_slopes_le hT hom hc hk hkc
  obtain ⟨u', w', hdet', hu', hw', hle'⟩ :=
    exists_slopes_le hT' (hom.map fun φ => (H.image T).symm.trans φ) hc' hk' hkc'
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hle hle'
  rw [← image_innerSide] at hu'
  rw [← image_outerSide] at hw'
  obtain ⟨g₁, p, hp, hg₁, hp'⟩ := hk.exists_unit_periods_comp H hk'
    (fun h => by simp [h] at hdet) hu hu'
  obtain ⟨g₂, q, hq, hg₂, hq'⟩ := hk.exists_unit_periods_comp H hk'
    (fun h => by simp [h] at hdet) hw hw'
  obtain ⟨g, hg, hb, hpieces, hhom⟩ := exists_pieces_homotopic_of_periods (B := 2 * M ^ 2)
    hc H hc' fun F hF => abs_lift_sub_le hk hk' (H.image T : C(T, ↥(H '' T)))
      (fun z a b => congrArg H (hc.apply_add z a b)) hc' hF
      (fun z => Subtype.ext ((hkc' _).trans ((hF z).trans (congrArg H (hkc z)).symm)))
      hdet' hle hle' hp hq hg₁ hg₂ hp' hq'
  refine ⟨g, hg, hb, hpieces.mono ?_, hhom⟩
  set x := t + N + 10
  have hx : 10 ≤ x := Nat.le_add_left _ _
  have hM : 2 * M ^ 2 ≤ iteratedExp 5 x := by
    have h4 : 4 ≤ iteratedExp 3 x := le_trans (by omega) (self_le_iteratedExp 3 x)
    rw [show M = 2 ^ iteratedExp 3 x from iteratedExp_succ 3 x, iteratedExp_succ 4, ← pow_mul,
      ← pow_succ', iteratedExp_succ 3]
    refine Nat.pow_le_pow_right two_pos ?_
    obtain ⟨y, hy⟩ := Nat.exists_eq_add_of_le h4
    rw [hy, pow_add]
    have := (Nat.lt_two_pow_self : y < 2 ^ y)
    omega
  calc iteratedExp 2 (N + 2 * M ^ 2 + 10) ≤ iteratedExp 2 (iteratedExp 6 x) := by
        refine iteratedExp_mono_right 2 (le_trans ?_ (two_mul_iteratedExp_le 5 (by omega)))
        have := self_le_iteratedExp 5 x
        omega
    _ = iteratedExp 8 x := (iteratedExp_add 2 6 x).symm

end LowDimensionalTopology.Tower
