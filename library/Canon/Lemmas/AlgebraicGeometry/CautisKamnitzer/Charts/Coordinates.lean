/-
Weights of chart coordinates, and chains of length one.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Charts.Weight

/-!
# Coordinates on charts

The entry `(x, r)` of a frame matrix of a universal chain at `s` has weight `e x - e (s r)`.
Functions of weight other than zero vanish at fixed points.  Chains of length one in `ℂ²` serve
as examples.

## Main results

* `CautisKamnitzer.Chain.frameMatrix_mem_piece`
* `CautisKamnitzer.Chain.IsUniversalFor.apply_eq_zero_of_fixed`
* `CautisKamnitzer.exists_chain_line`
-/

noncomputable section

open LaurentPolynomial LaurentCoaction Submodule Matrix

/-- A member of two different pieces is zero. -/
theorem LaurentCoaction.eq_zero_of_mem_piece_of_ne {k R : Type*} [CommRing k] [CommRing R]
    [Algebra k R] {ρ : R →ₐ[k] R[T;T⁻¹]} {r : R} {i j : ℤ} (hi : r ∈ piece ρ i)
    (hj : r ∈ piece ρ j) (h : i ≠ j) : r = 0 := by
  have := congrArg (fun f : R[T;T⁻¹] => f.coeff i)
    (((mem_piece ρ).1 hi).symm.trans ((mem_piece ρ).1 hj))
  simpa [coeff_C_mul_T, h] using this

namespace CautisKamnitzer

namespace Chain

variable {A R : Type} [CommRing A] [Algebra ℂ A] [CommRing R] [Algebra ℂ R] {N n : ℕ}
  {e : Fin 2 × Fin N → ℤ} {d : ℤ} {U : Chain R N n} {ρ : R →ₐ[ℂ] R[T;T⁻¹]}

/-- **The weights of the coordinates.** -/
theorem frameMatrix_mem_piece (he : IsWeight e d)
    (hρ : U.map ρ.toRingHom = (U.map C).scale (he.isShiftCompatible (unitT R)))
    {i : Fin (n + 1)} {s : Fin (i : ℕ) → Fin 2 × Fin N}
    {M : Matrix (Fin 2 × Fin N) (Fin (i : ℕ)) R} (hM : (U.space i).IsFrameMatrix s M)
    (x : Fin 2 × Fin N) (r : Fin (i : ℕ)) : M x r ∈ piece ρ (e x - e (s r)) := by
  have h1 : ((U.map ρ.toRingHom).space i).IsFrameMatrix s (M.map ρ.toRingHom) :=
    hM.coordMap ρ.toRingHom
  have hcol := h1.col_mem r
  rw [hρ] at hcol
  obtain ⟨v, hv, hev⟩ := hcol
  have hv' : M.map (C : R →+* R[T;T⁻¹]) *ᵥ (v ∘ s) = v :=
    (hM.coordMap (C : R →+* R[T;T⁻¹])).mem_iff.1 hv
  have hx (y : Fin 2 × Fin N) : T (e y) * v y = ρ (M y r) := by
    have := congrFun hev y
    rwa [LinearEquiv.coe_coe, scaleEquiv_apply, coe_unitT_zpow] at this
  have hvs : v ∘ s = Pi.single r (T (-e (s r)) : R[T;T⁻¹]) := funext fun r' => by
    have h := hx (s r')
    rw [show M (s r') r = (1 : Matrix (Fin (i : ℕ)) (Fin (i : ℕ)) R) r' r from
      congrFun (congrFun hM.1 r') r] at h
    rcases eq_or_ne r' r with rfl | hne
    · rw [one_apply_eq, map_one] at h
      rw [Pi.single_eq_same, Function.comp_apply, ← one_mul (v _), ← T_zero,
        ← neg_add_cancel (e (s r')), T_add, mul_assoc, h, mul_one]
    · rw [one_apply_ne hne, map_zero] at h
      rw [Pi.single_eq_of_ne hne, Function.comp_apply]
      exact (IsUnit.mul_right_eq_zero (isUnit_T (e (s r')))).1 h
  rw [mem_piece, ← hx x, ← congrFun hv' x, hvs, mulVec_single]
  simp only [Matrix.map_apply, col_apply, Pi.smul_apply, MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op]
  rw [mul_comm (C (M x r)) (T _), ← mul_assoc, ← T_add, ← sub_eq_add_neg, mul_comm]

omit [Algebra ℂ A] in
/-- Scaling all coordinates by the same unit changes nothing. -/
theorem scale_const {c u : Aˣ} (hu : IsShiftCompatible (fun _ : Fin 2 × Fin N => u) c)
    (L : Chain A N n) : L.scale hu = L := by
  refine ext_member fun k _ => le_antisymm ?_ fun v hv => ?_
  · rintro _ ⟨v, hv, rfl⟩
    exact Submodule.smul_mem _ (u : A) hv
  · exact ⟨((u⁻¹ : Aˣ) : A) • v, Submodule.smul_mem _ _ hv,
      funext fun x => Units.mul_inv_cancel_left u (v x)⟩

namespace IsUniversalFor

variable {S : Finset (Frame N n)}

/-- **Functions of weight other than zero vanish at fixed points.** -/
theorem apply_eq_zero_of_fixed (hU : U.IsUniversalFor S) (he : IsWeight e d)
    (hρ : U.map ρ.toRingHom = (U.map C).scale (he.isShiftCompatible (unitT R)))
    (φ : R →ₐ[ℂ] A)
    (hfix : ((U.map φ.toRingHom).map C).scale (he.isShiftCompatible (unitT A)) =
      (U.map φ.toRingHom).map C)
    {k : ℤ} (hk : k ≠ 0) {f : R} (hf : f ∈ piece ρ k) : φ f = 0 := by
  let g : R[T;T⁻¹] →+* A[T;T⁻¹] := eval₂ (C.comp φ.toRingHom) (unitT A)
  have hC : g.comp C = C.comp φ.toRingHom := RingHom.ext fun x => eval₂_C _ _ x
  have hT : Units.map (g : R[T;T⁻¹] →* A[T;T⁻¹]) (unitT R) = unitT A := Units.ext <| by
    show eval₂ (C.comp φ.toRingHom) (unitT A) (unitT R : R[T;T⁻¹]) = _
    rw [coe_unitT, eval₂_T, zpow_one]
  let ψ : R →ₐ[ℂ] A[T;T⁻¹] :=
    { g.comp ρ.toRingHom with
      commutes' := fun a => by
        show eval₂ (C.comp φ.toRingHom) (unitT A) (ρ (algebraMap ℂ R a)) = _
        rw [ρ.commutes, LaurentPolynomial.algebraMap_apply, eval₂_C]
        show C (φ (algebraMap ℂ R a)) = _
        rw [φ.commutes]
        rfl }
  let ψ₀ : R →ₐ[ℂ] A[T;T⁻¹] := (IsScalarTower.toAlgHom ℂ A A[T;T⁻¹]).comp φ
  have h : ψ = ψ₀ := hU.algHom_ext <| by
    show U.map (g.comp ρ.toRingHom) = U.map ((C : A →+* A[T;T⁻¹]).comp φ.toRingHom)
    rw [← map_map, hρ, scale_zpow_map he, map_map, hC, ← map_map,
      scale_congr _ (he.isShiftCompatible (unitT A))
        (funext fun i => congrArg (fun y => y ^ e i) hT), hfix]
  have h1 : C (φ f) * T k = C (φ f) := by
    have := DFunLike.congr_fun h f
    change g (ρ f) = C (φ f) at this
    rwa [(mem_piece ρ).1 hf, show g (C f * T k) = C (φ f) * T k by
      simp only [g, eval₂_C_mul_T, coe_unitT_zpow]; rfl] at this
  have h2 := congrArg (fun p : A[T;T⁻¹] => p.coeff k) h1
  rw [show C (φ f) = C (φ f) * T 0 by rw [T_zero, mul_one]] at h2
  simpa [coeff_C_mul_T, hk] using h2

/-- If all coordinates have one weight, all functions have weight zero. -/
theorem mem_piece_zero (hU : U.IsUniversalFor S) (he : IsWeight e d) (hc : ∀ x y, e x = e y)
    (hρ : U.map ρ.toRingHom = (U.map C).scale (he.isShiftCompatible (unitT R))) (f : R) :
    f ∈ piece ρ 0 := by
  have h : ρ = IsScalarTower.toAlgHom ℂ R R[T;T⁻¹] := hU.algHom_ext <| by
    rw [hρ]
    rcases isEmpty_or_nonempty (Fin 2 × Fin N) with _ | ⟨⟨x⟩⟩
    · exact Chain.ext (funext fun i => Subsingleton.elim _ _)
    · exact (scale_congr _ (c' := unitT R ^ d) (fun b j h => he.isShiftCompatible _ b j h)
        rfl _).trans <| (scale_congr _ (u' := fun _ => unitT R ^ e x) (c' := 1)
          (fun _ _ _ => (one_mul _).symm) (funext fun y => by rw [hc y x]) _).trans
        (scale_const _ _)
  rw [mem_piece, h, T_zero, mul_one]
  rfl

end IsUniversalFor

end Chain

/-- A vector with a coordinate one spans a chain of length one in `ℂ²`, framed where the vector
is one and only where it does not vanish. -/
theorem exists_chain_line (v : Fin 2 × Fin 1 → ℂ) {s : Chain.Frame 1 1} (hv : ∀ r, v (s 1 r) = 1) :
    ∃ L : Chain ℂ 1 1, (∀ t, (∀ r, v (t 1 r) = 1) → L.IsFramedBy t) ∧
      (∀ M, (L.space 1).IsFrameMatrix (s 1) M → ∀ x r, M x r = v x) ∧
        ∀ t, (∀ r, v (t 1 r) = 0) → ¬ L.IsFramedBy t := by
  let M : ∀ i : Fin 2, Matrix (Fin 2 × Fin 1) (Fin (i : ℕ)) ℂ := fun _ => Matrix.of fun x _ => v x
  have hs : shift ℂ 1 = 0 := LinearMap.ext fun u => funext fun p => by
    simp [shift]
  have hdata (s : Chain.Frame 1 1) (hv : ∀ r, v (s 1 r) = 1) : Chain.IsChartData s M := by
    refine ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩
    · ext r r'
      obtain rfl : i = 1 := Fin.ext (by
        have h1 := r.2
        have h2 := i.2
        show (i : ℕ) = 1
        omega)
      obtain rfl : r = r' := Fin.ext (by
        have h1 : (r : ℕ) < 1 := r.2
        have h2 : (r' : ℕ) < 1 := r'.2
        omega)
      simpa [M] using hv r
    · obtain rfl := Fin.fin_one_eq_zero i
      exact Matrix.ext fun _ r => r.elim0
    · obtain rfl := Fin.fin_one_eq_zero i
      ext x r
      simp [shiftCols, hs, Matrix.mul_apply]
  have h := hdata s hv
  refine ⟨Chain.ofData h, fun t ht i => ⟨_, Chain.isFrameMatrix_range (hdata t ht) i⟩,
    fun M' hM' x r => congrFun (congrFun (hM'.unique (Chain.isFrameMatrix_ofData h 1)) x) r,
    fun t ht hL => ?_⟩
  obtain ⟨M', hM'⟩ := hL 1
  have r : Fin ((1 : Fin 2) : ℕ) := ⟨0, Nat.one_pos⟩
  have hcol := (Chain.isFrameMatrix_ofData h 1).mem_iff.1 (hM'.col_mem r)
  have h1 := congrFun hcol (t 1 r)
  simp only [mulVec, dotProduct, M, Matrix.of_apply, ht, zero_mul, Finset.sum_const_zero] at h1
  have h2 := congrFun (congrFun hM'.1 r) r
  rw [one_apply_eq] at h2
  exact one_ne_zero (h2.symm.trans h1.symm)

/-- **No coordinate of a chart of chains of length one in `ℂ²` is zero.** -/
theorem Chain.IsUniversalFor.frameMatrix_ne_zero {R : Type} [CommRing R] [Algebra ℂ R]
    {U : Chain R 1 1} {S : Finset (Frame 1 1)} (hU : U.IsUniversalFor S) {s : Frame 1 1}
    {M : Matrix (Fin 2 × Fin 1) (Fin ((1 : Fin 2) : ℕ)) R}
    (hM : (U.space 1).IsFrameMatrix (s 1) M) (x : Fin 2 × Fin 1) (r) : M x r ≠ 0 := fun h0 => by
  obtain ⟨L, hL, hLM, -⟩ := exists_chain_line (fun _ => 1) (s := s) fun _ => rfl
  obtain ⟨φ, hφ, -⟩ := hU.2 ℂ L fun t _ => hL t fun _ => rfl
  have h : (L.space 1).IsFrameMatrix (s 1) (M.map φ.toRingHom) := hφ ▸ hM.coordMap φ.toRingHom
  have h1 := hLM _ h x r
  rw [Matrix.map_apply, h0, map_zero] at h1
  exact zero_ne_one h1

end CautisKamnitzer

end
