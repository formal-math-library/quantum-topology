/-
The dual of the boundary of a simplex triangulates the decorated dual.
-/
import Canon.Lemmas.DefectTQFT.Bord.ManifoldData.Triangulation
import Canon.Lemmas.DefectTQFT.Bord.NearbyPoints
import Canon.Lemmas.DefectTQFT.Orbifold.FlagPermutation
import Canon.Lemmas.DefectTQFT.SmoothBord.ArgmaxStrata.Coordinates
import Canon.Lemmas.DefectTQFT.SmoothBord.ArgmaxStrata.ListingCoordinates
import Canon.Lemmas.DefectTQFT.SmoothBord.BoundaryDualSphere

/-!
# The triangulation of a decorated dual

The dual of the boundary of a simplex is a complex, the barycentric subdivision, and a decorated
sphere, whose strata are the sets of directions in which given vertices are the furthest. The
homeomorphism between them is a triangulation: it keeps labels and orientations.

## Main result

* `DefectTQFT.StratifiedComplex.exists_isDecoratedTriangulation_boundaryDual`
-/

open Filter Finset OrientedStratified SignedModel Topology
open scoped InnerProductSpace

noncomputable section

universe u

namespace DefectTQFT.StratifiedComplex

variable {n : ℕ} {L : Fin (n + 1) → Type u} {s : ℤˣ} {a : ∀ i, L i}

/-- In the listing of the vertices by the flag of a top simplex, the coordinates of the simplex are
the quotients of the linear coordinates. -/
theorem quotients_eq_simplexCoords {p : Fin (n + 2) → Euc (n + 1)} {w : (boundaryDual s a 0).Space}
    {x : Euc (n + 1)} {r : ℝ} (hr : 0 < r)
    (h : ∀ v v' : Fin (n + 2), ⟪p v, x⟫_ℝ - ⟪p v', x⟫_ℝ = r * (level w v - level w v'))
    {u : Finset ℕ} {j c : ℕ} (hu : u.card = j + 1) (hw : (boundaryDual s a 0).support w.1 = u)
    (hc : 0 < c) (hcj : c + j = n + 1) {τ : Equiv.Perm (Fin (n + 2))}
    (hτ : ∀ (t : Fin (j + 1)) (i : Fin (n + 2)),
      (τ i : ℕ) ∈ Finset.equivBitIndices (u.orderEmbOfFin hu t) ↔ (i : ℕ) < c + t)
    {T : Euc (n + 1) →L[ℝ] Euc (n + 1)}
    (hT : ∀ y (i : Fin n), n ≤ i + j →
        T y i.castSucc = ⟪p (τ i.succ.castSucc), y⟫_ℝ - ⟪p (τ i.succ.succ), y⟫_ℝ)
    (hTn : ∀ y, T y (Fin.last n) = ⟪p (τ 0), y⟫_ℝ - ⟪p (τ (Fin.last (n + 1))), y⟫_ℝ) :
    T x (Fin.last n) = r ∧ quotients j T x = simplexCoords hu w.1 := by
  have h0 : T x (Fin.last n) = r := by
    have hch := isNatChain_support w
    rw [hw] at hch
    have h1 : level w (τ 0) = 1 := (level_eq_one_iff w).2 (by
      rw [hw, ← hch.equivBitIndices_orderEmbOfFin_zero hu, hτ]
      simpa using hc)
    have h2 : level w (τ (Fin.last (n + 1))) = 0 :=
      (level_perm hu hw hτ _).trans (sum_eq_zero fun t _ => if_neg (by simp; omega))
    rw [hTn, h, h1, h2, sub_zero, mul_one]
  refine ⟨h0, funext fun i => ?_⟩
  have h1 := hT x ⟨i + n - j, by omega⟩ (by simp; omega)
  rw [h, level_perm hu hw hτ, level_perm hu hw hτ, ← sum_sub_distrib,
    sum_eq_single i.succ (fun t _ ht => ?_) (by simp), if_pos (by simp; omega),
    if_neg (by simp; omega), sub_zero] at h1
  · rw [quotients, h0, div_eq_iff hr.ne', mul_comm]
    exact h1
  · have : (t : ℕ) ≠ i + 1 := fun h => ht (Fin.ext h)
    by_cases hti : (t : ℕ) ≤ i
    · rw [if_neg (by simp; omega), if_neg (by simp; omega), sub_zero]
    · rw [if_pos (by simp; omega), if_pos (by simp; omega), sub_self]

/-- **The dual of the boundary of a simplex triangulates the decorated dual of its faces** in the
unit sphere, when the simplex has the orientation `s ^ (n + 1)`. -/
theorem exists_isDecoratedTriangulation_boundaryDual (s : ℤˣ) (a : ∀ i, L i)
    {p : Fin (n + 2) → Euc (n + 1)} (hp : AffineIndependent ℝ p)
    (hε : 0 < sign (s ^ (n + 1)) *
      (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.det (PL.simplexFrame p)) :
    ∃ h : (boundaryDual s a 0).Space ≃ₜ UnitSphere n,
      (boundaryDual s a 0).IsDecoratedTriangulation (dualSphere s a hp) h := by
  obtain ⟨h, hh⟩ := exists_homeomorph_level (s := s) (a := a) hp
  choose r hr hrh using hh
  have hlab (w) : (boundaryDual s a 0).labelAt w = some ((dualSphere s a hp).label (h w)) :=
    labelAt_of_level (hr w) (hrh w)
  refine ⟨h, hlab, fun {j u} hu hT {w} hw => ?_⟩
  have hch : IsNatChain (properFaces (n + 2)) u := hw ▸ isNatChain_support w
  have hc0 := (card_dualCell_of_isNatChain hch).1
  have hcn := (card_dualCell_of_isNatChain hch).2
  have hcj : (dualCell (natChainOf u)).card + j = n + 1 := by
    obtain ⟨x, hx, hxu⟩ := hT
    obtain rfl := Option.some.inj ((if_pos hch).symm.trans hx)
    simp only at hxu
    omega
  obtain ⟨τ, hτs, hτm, hτ⟩ := hch.exists_perm hu (by omega)
  have hj : j ≤ n := by omega
  obtain ⟨T, hTd, hT1, hT2, hT3⟩ := exists_listing_coordinates hj s p τ
  have hq {w'} (hw' : (boundaryDual s a 0).support w'.1 = u) :=
    quotients_eq_simplexCoords (hr w') (hrh w') hu hw' hc0 hcj hτ hT2 hT3
  have hσ : 0 < sign ((boundaryDual s a 0).orient u) * T.det := by
    have ho : (boundaryDual s a 0).orient u =
        -(s ^ (n + (dualCell (natChainOf u)).card) * Equiv.Perm.sign τ) := by
      rw [← hτs]
      exact if_pos hT
    have hs : s ^ (n + (dualCell (natChainOf u)).card) * s ^ (j + 1) = 1 := by
      rw [← pow_add, show n + (dualCell (natChainOf u)).card + (j + 1) = 2 * (n + 1) by omega,
        pow_mul, Int.units_sq, one_pow]
    have hs' := congrArg (fun ε : ℤˣ => ((ε : ℤ) : ℝ)) hs
    have hτ' := congrArg (fun ε : ℤˣ => ((ε : ℤ) : ℝ)) (Int.units_mul_self (Equiv.Perm.sign τ))
    rw [ho, hTd, det_signedDiff]
    convert hε using 1
    simp only [sign, Units.val_neg, Units.val_mul, Units.val_one, Int.cast_neg, Int.cast_mul,
      Int.cast_one] at hs' hτ' ⊢
    generalize (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.det (PL.simplexFrame p) = D
    linear_combination (((Equiv.Perm.sign τ : ℤ) : ℝ) * ((Equiv.Perm.sign τ : ℤ) : ℝ) *
      (((s ^ (n + 1) : ℤˣ) : ℤ) : ℝ) * D) * hs' + ((((s ^ (n + 1) : ℤˣ) : ℤ) : ℝ) * D) * hτ'
  have hev : ∀ᶠ y in 𝓝 (h w), y ∈ (dualSphere s a hp).stratum j →
      simplexCoords hu (h.symm y).1 = id (quotients j T y) := by
    have h1 := (h.symm.continuous.tendsto' (h w) w (h.symm_apply_apply w)).eventually
      (eventually_support_subset w)
    filter_upwards [h1] with y hy hyj
    have hyu : (boundaryDual s a 0).support (h.symm y).1 = u := by
      have h2 := card_largest_of_level (hr _) (hrh (h.symm y))
      rw [h.apply_symm_apply] at h2
      have h3 := (mem_stratumOf_largestSkeleton
        (isTransverseAt_inner_sphere hp y).card_largest_le).1 hyj
      have h4 := (boundaryDual s a 0).card_le (if_pos (isNatChain_support (h.symm y)))
      refine (eq_of_subset_of_card_le (hw ▸ hy) ?_).symm
      simp only at h2 h3 h4
      omega
    have := (hq hyu).2
    rw [h.apply_symm_apply] at this
    exact this.symm
  have he (i : ℕ) (hi : i ≤ n - j) : (Fin.ofNat (n + 2) i : ℕ) = i := Nat.mod_eq_of_lt (by omega)
  have hd (v : Fin (n + 2)) : v ∈ largest (fun v => ⟪p v, (h w : Euc (n + 1))⟫_ℝ) ↔
      ∃ i ≤ n - j, τ (Fin.ofNat (n + 2) i) = v := by
    obtain ⟨i, rfl⟩ := τ.surjective v
    rw [mem_largest_iff_of_level (hr w) (hrh w), hw, ← hch.equivBitIndices_orderEmbOfFin_zero hu,
      hτ, Fin.val_zero, add_zero]
    constructor
    · exact fun hi => ⟨i, by omega, by simp⟩
    · rintro ⟨i', hi', h⟩
      rw [← τ.injective h, he i' hi']
      omega
  have key := (hasTopCoordinates_quotients (isTransverseAt_inner_sphere hp)
    (isTransverseAt_inner hp) hσ hj (s := s) (fun i hi i' hi' hii => hτm ?_ ?_ ?_) hd
      (fun y i hi => ?_) ((hq hw).1.symm ▸ hr w)).change (hasLocalDegree_id _) hev
  · rwa [mul_one] at key
  · rw [Set.mem_ofPred_eq, he i hi]
    have := Set.mem_Iic.1 hi
    omega
  · rw [Set.mem_ofPred_eq, he i' hi']
    have := Set.mem_Iic.1 hi'
    omega
  · rwa [Fin.lt_def, he i hi, he i' hi']
  · rw [hT1 y i hi, show Fin.ofNat (n + 2) (i + 1) = i.succ from Fin.ext (he _ (by omega))]
    rfl

end DefectTQFT.StratifiedComplex

end
