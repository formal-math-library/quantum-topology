/-
The space of the torus for the Clifford splitting, over a field at any root of unity of order 4r.
-/
import Canon.Export.TQFT.CliffordSplitting
import Canon.Lemmas.WRT.CliffordShear
import Canon.Lemmas.Skein.MeridianRecursion
import Canon.Lemmas.Skein.TorusGenerators

/-!
# The space of the torus at a primitive `4r`-th root of unity

Let `s` be a Heegaard splitting of genus one with the first solid torus and the collar of the
Clifford torus, and `K` a field.  Where `A⁴ ≠ 1`, the meridian and the longitude generate the
skein algebra of the torus, and the space `WRT.BHMVSpace s K A` is cyclic on the vector of the
empty link, so a subspace that holds this vector and is kept by the two operators is the whole
space.  At a primitive `4r`-th root of unity the Chebyshev polynomial `S_{r - 1}` of the longitude
kills the vector of the empty link, so the colours below `r - 1` span.

## Main results

* `Export.CliffordTorus.adjoin_meridian_longitude_eq_top`: the two curves generate.
* `Export.CliffordTorus.eq_top_of_invariant`: the vector of the empty link is cyclic for them.
* `Export.CliffordTorus.colour_eq_zero`: the colour `r - 1` is zero.
* `Export.CliffordTorus.span_colour_eq_top`: the colours below `r - 1` span.
-/

noncomputable section

open scoped Manifold ContDiff
open Polynomial Skein Set

namespace Export.CliffordTorus

open WRT
open WRT.BHMVSpace (collarAction hopfPairing)

section Scalars

variable {K : Type*} [CommRing K]

/-- `(q - p) S_n(-(q + p)) = (-1)^n (q^(n+1) - p^(n+1))` for `q p = 1`. -/
theorem sub_mul_eval_S {q p : K} (h : q * p = 1) (n : ℕ) :
    (q - p) * (Chebyshev.S K n).eval (-(q + p)) = (-1) ^ n * (q ^ (n + 1) - p ^ (n + 1)) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    simp only [Nat.cast_one, Chebyshev.S_one, eval_X]
    ring
  | more n ih0 ih1 =>
    rw [show ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 by push_cast; rfl, Chebyshev.S_add_two,
      eval_sub, eval_mul, eval_X, mul_sub, mul_left_comm,
      show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; rfl, ih1, ih0]
    linear_combination ((-1 : K) ^ n * (q ^ (n + 1) - p ^ (n + 1))) * h

end Scalars

/-- A splitting along the Clifford torus has the first solid torus and the collar of that torus. -/
theorem eq_of_isCliffordSplitting {s : HeegaardSplitting Surface.torusOrientation 1}
    (h : IsCliffordSplitting s) : s.lower = Clifford.lower ∧ s.bicollar = Clifford.bicollar := by
  refine ⟨TopologicalSpace.Opens.ext (Set.ext fun x => h.mem_lower_iff x), ?_⟩
  funext ⟨⟨u, w⟩, t⟩
  refine Subtype.ext ((h.bicollar_apply u w t).trans ?_)
  ext i
  fin_cases i <;> simp [Clifford.bicollar, Complex.spherePair, Clifford.weight]

section Ring

variable {K : Type*} [CommRing K] {A : Kˣ}

variable (s : HeegaardSplitting Surface.torusOrientation 1)

/-- The vector of the colour `n` of the longitude. -/
def colour (A : Kˣ) (n : ℤ) : BHMVSpace s K A :=
  skeinOperator s K A
    (aeval (R := K) (A := SkeinAlgebra Surface.torusOrientation K A)
      (curveClass Surface.torusOrientation K A (torusCurve 1 0)) (Chebyshev.S K n))
    (BHMVSpace.ofLink s K A ∅)

variable (hl : s.lower = Clifford.lower) (hb : s.bicollar = Clifford.bicollar)
include hl hb

/-- The meridian multiplies each colour of natural index by its eigenvalue. -/
theorem meridian_colour_natCast (m : ℕ) :
    skeinOperator s K A (curveClass Surface.torusOrientation K A (torusCurve 0 1))
        (colour s A m) =
      (-(((A ^ (2 * ((m : ℤ) + 1)) : Kˣ) : K) + ((A ^ (-(2 * ((m : ℤ) + 1))) : Kˣ) : K))) •
        colour s A m := by
  obtain ⟨ρ, hρ⟩ := s.exists_algHom_skeinOperator K A
  have hlong : torusCurve (-1) 0 = torusCurve 1 0 := by simpa using torusCurve_neg_neg 1 0
  set ℓ := curveClass Surface.torusOrientation K A (torusCurve 1 0) with hℓ
  let c := fun m : ℤ => curveClass Surface.torusOrientation K A (torusCurve m 1)
  have h₁ : ∀ m : ℤ, c m * ℓ = (A : K) • c (m - 1) + ((A⁻¹ : Kˣ) : K) • c (m + 1) := by
    intro m
    have h := curveClass_torusCurve_mul_of_det_eq_one K A (p := m) (q := 1) (r := -1) (s := 0)
      (by ring)
    simpa [c, hℓ, hlong, ← sub_eq_add_neg] using h
  have h₂ : ∀ m : ℤ, ℓ * c m = (A : K) • c (m + 1) + ((A⁻¹ : Kˣ) : K) • c (m - 1) := by
    intro m
    have h := curveClass_torusCurve_mul_of_det_eq_one K A (p := 1) (q := 0) (r := m) (s := 1)
      (by ring)
    have e : torusCurve (1 - m) (-1) = torusCurve (m - 1) 1 := by
      simpa using torusCurve_neg_neg (m - 1) 1
    simpa [c, hℓ, e, add_comm 1 m] using h
  have h0 : ρ (c 0) (BHMVSpace.ofLink s K A ∅) =
      -(((A : K) * (A : K) + ((A⁻¹ : Kˣ) : K) * ((A⁻¹ : Kˣ) : K)) •
        BHMVSpace.ofLink s K A ∅) :=
    (LinearMap.congr_fun (hρ _) _).trans (Clifford.skeinOperator_meridian_mk_empty s hl hb A)
  have h1 : ρ (c 1) (BHMVSpace.ofLink s K A ∅) =
      -(((A⁻¹ : Kˣ) : K) ^ 3 • ρ ℓ (BHMVSpace.ofLink s K A ∅)) := by
    rw [hρ, hρ]
    refine (Clifford.skeinOperator_torusCurve_one_mk_empty s hl hb A 1).trans ?_
    rw [← neg_smul, zpow_neg_one, inv_neg, Units.val_neg, ← inv_pow, Units.val_pow_eq_pow_val]
    rfl
  simp only [colour, ← hρ]
  show ρ (c 0) (ρ (aeval ℓ (Chebyshev.S K m)) (BHMVSpace.ofLink s K A ∅)) = _
  rw [MeridianRecursion.apply_aeval_S_of_unit ρ A h₁ h₂ h0 h1 m, ← neg_smul]
  congr 2
  rw [zpow_neg, ← inv_zpow, show (2 * ((m : ℤ) + 1)) = ((2 * (m + 1) : ℕ) : ℤ) by push_cast; rfl,
    zpow_natCast, zpow_natCast, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, ← pow_mul,
    ← pow_mul]

omit hl hb in
/-- The colour `-m - 2` is the negative of the colour `m`. -/
theorem colour_neg_sub_two (m : ℤ) : colour s A (-m - 2) = -colour s A m := by
  obtain ⟨ρ, hρ⟩ := s.exists_algHom_skeinOperator K A
  rw [colour, colour, ← hρ, ← hρ, Chebyshev.S_neg_sub_two, map_neg, map_neg, LinearMap.neg_apply]

omit hl hb in
/-- The colour `-1` is zero. -/
theorem colour_neg_one : colour s A (-1) = 0 := by
  obtain ⟨ρ, hρ⟩ := s.exists_algHom_skeinOperator K A
  rw [colour, ← hρ, Chebyshev.S_neg_one, map_zero, map_zero, LinearMap.zero_apply]

/-- The meridian multiplies each colour by its eigenvalue. -/
theorem meridian_colour (n : ℤ) :
    skeinOperator s K A (curveClass Surface.torusOrientation K A (torusCurve 0 1))
        (colour s A n) =
      (-(((A ^ (2 * (n + 1)) : Kˣ) : K) + ((A ^ (-(2 * (n + 1))) : Kˣ) : K))) •
        colour s A n := by
  rcases le_or_gt 0 n with h | h
  · lift n to ℕ using h
    exact meridian_colour_natCast s hl hb n
  rcases eq_or_lt_of_le (show n ≤ -1 by omega) with rfl | h
  · rw [colour_neg_one, map_zero, smul_zero]
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -(m : ℤ) - 2 := ⟨(-n - 2).toNat, by omega⟩
    rw [colour_neg_sub_two, map_neg, meridian_colour_natCast s hl hb, smul_neg,
      show 2 * (-(m : ℤ) - 2 + 1) = -(2 * ((m : ℤ) + 1)) by ring, neg_neg,
      add_comm ((A ^ (2 * ((m : ℤ) + 1)) : Kˣ) : K)]

omit hl hb in
/-- The longitude raises and lowers the colour. -/
theorem longitude_colour (n : ℤ) :
    skeinOperator s K A (curveClass Surface.torusOrientation K A (torusCurve 1 0))
        (colour s A n) = colour s A (n + 1) + colour s A (n - 1) := by
  obtain ⟨ρ, hρ⟩ := s.exists_algHom_skeinOperator K A
  simp only [colour, ← hρ]
  rw [Chebyshev.S_add_one K n, map_sub, map_mul, aeval_X, map_sub, map_mul,
    LinearMap.sub_apply, Module.End.mul_apply, sub_add_cancel]

omit hl hb in
/-- The colour `0` is the vector of the empty link. -/
theorem colour_zero : colour s A 0 = BHMVSpace.ofLink s K A ∅ := by
  obtain ⟨ρ, hρ⟩ := s.exists_algHom_skeinOperator K A
  rw [colour, ← hρ, Chebyshev.S_zero, map_one, map_one, Module.End.one_apply]

/-- The pairing with the empty link of the second solid torus turns the longitude into the value
of a circle. -/
theorem exists_sphereClass :
    ∃ ψ : BHMVSpace s K A →ₗ[K] SkeinModule s.orientation K A,
      (∀ v, ψ (skeinOperator s K A (curveClass Surface.torusOrientation K A (torusCurve 1 0)) v) =
        (-((A : K) * A + ((A⁻¹ : Kˣ) : K) * ((A⁻¹ : Kˣ) : K))) • ψ v) ∧
      ∀ v, (∀ x, ψ (skeinOperator s K A x v) = 0) → v = 0 := by
  have := s.compactSpace
  let φ := (hopfPairing s K A).flip (SkeinModule.mk s.upperOrientation K A ∅)
  have hφ : BHMVSpace.kernel s K A ≤ LinearMap.ker φ := fun u hu =>
    LinearMap.congr_fun (LinearMap.mem_ker.1 hu) _
  refine ⟨(BHMVSpace.kernel s K A).liftQ φ hφ, fun v => ?_, fun v hv => ?_⟩
  · obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective (BHMVSpace.kernel s K A) v
    have hab : -Real.log (7 / 5) < Real.log 3 := by
      have h1 := Real.log_pos (show (1 : ℝ) < 3 by norm_num)
      have h2 := Real.log_pos (show (1 : ℝ) < 7 / 5 by norm_num)
      linarith
    have hL := coe_ofSet_torusCurve_prod_Icc (isCoprime_one_left : IsCoprime 1 (0 : ℤ)) hab
    rw [curveClass_torusCurve_eq_mk K A (isCoprime_one_left : IsCoprime 1 (0 : ℤ)) hab hL]
    obtain ⟨U, hU⟩ := s.isSplittingCollar.exists_coe_eq_upperCollar_image s.preserves_upper
      (FramedLink.ofSet (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
        (torusCurve 1 0 ×ˢ Icc (-Real.log (7 / 5)) (Real.log 3)))
    have hmk : SkeinModule.mk s.upperOrientation K A U =
        -(((A : K) * (A : K) + ((A⁻¹ : Kˣ) : K) * ((A⁻¹ : Kˣ) : K)) •
          SkeinModule.mk s.upperOrientation K A ∅) := by
      have key : ∀ (W : TopologicalSpace.Opens (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
          W = Clifford.upper → ∀ (o : Manifold.Orientation (𝓡 3) W) (U : FramedLink (𝓡 3) W),
          Subtype.val '' (U : Set W) =
            (fun q : (Circle × Circle) × ℝ => Clifford.bicollar (q.1, upperCollar q.2)) ''
              (torusCurve 1 0 ×ˢ Icc (-Real.log (7 / 5)) (Real.log 3)) →
          SkeinModule.mk o K A U =
            -(((A : K) * (A : K) + ((A⁻¹ : Kˣ) : K) * ((A⁻¹ : Kˣ) : K)) •
              SkeinModule.mk o K A ∅) := by
        rintro W rfl o U hUW
        exact Clifford.mk_upper_longitude o A hUW
      refine key _ (Clifford.upper_eq s hl hb) _ U ?_
      rw [hU, hb, hL]
    show φ (collarAction s K A _ u) = _ • φ u
    refine (s.isSplittingCollar.isCollarAction_adjoint_empty s.preserves_lower s.preserves_upper
      s.coe_collar (s.isCollarAction_collarAction K A) (s.isUnionPairing_hopfPairing K A) hU
      u).trans ?_
    rw [hmk, map_neg, map_smul, neg_smul]
    rfl
  · obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective (BHMVSpace.kernel s K A) v
    exact Clifford.mk_eq_zero_of_forall_collarAction s hl hb A fun x => hv x

end Ring

variable {K : Type*} [Field K] {A : Kˣ}

/-- Where `A⁴ ≠ 1` the meridian and the longitude generate the skein algebra of the torus. -/
theorem adjoin_meridian_longitude_eq_top (hA : (A : K) ^ 4 ≠ 1) :
    Algebra.adjoin K ({curveClass Surface.torusOrientation K A (torusCurve 0 1),
      curveClass Surface.torusOrientation K A (torusCurve 1 0)} :
        Set (SkeinAlgebra Surface.torusOrientation K A)) = ⊤ := by
  rw [← torusThreaded_of_isCoprime K A (isCoprime_zero_left.2 isUnit_one),
    ← torusThreaded_of_isCoprime K A (isCoprime_one_left : IsCoprime 1 (0 : ℤ))]
  set S := Algebra.adjoin K ({torusThreaded K A (0, 1), torusThreaded K A (1, 0)} :
    Set (SkeinAlgebra Surface.torusOrientation K A))
  rw [eq_top_iff, ← adjoin_torusThreaded_eq_top K A, Algebra.adjoin_le_iff]
  have hM : torusThreaded K A (0, 1) ∈ S := Algebra.subset_adjoin (Set.mem_insert _ _)
  have hC : torusThreaded K A (1, 0) ∈ S :=
    Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl)
  have hab : (A : K) * ((A⁻¹ : Kˣ) : K) = 1 := Units.mul_inv A
  have hd : (A : K) * A - ((A⁻¹ : Kˣ) : K) * ((A⁻¹ : Kˣ) : K) ≠ 0 := fun h => hA (by
    linear_combination ((A : K) ^ 2) * h + ((A : K) * ((A⁻¹ : Kˣ) : K) + 1) * hab)
  have e1 : torusThreaded K A (1, 0) * torusThreaded K A (0, 1) =
      (A : K) • torusThreaded K A (1, 1) +
        ((A⁻¹ : Kˣ) : K) • torusThreaded K A (1, -1) := by
    rw [torusThreaded_mul_eq]
    norm_num
  have e2 : torusThreaded K A (0, 1) * torusThreaded K A (1, 0) =
      ((A⁻¹ : Kˣ) : K) • torusThreaded K A (1, 1) + (A : K) • torusThreaded K A (1, -1) := by
    rw [torusThreaded_mul_eq, ← torusThreaded_neg K A (1, -1)]
    norm_num
  have h11 : torusThreaded K A (1, 1) = ((A : K) * A -
      ((A⁻¹ : Kˣ) : K) * ((A⁻¹ : Kˣ) : K))⁻¹ •
      ((A : K) • (torusThreaded K A (1, 0) * torusThreaded K A (0, 1)) -
        ((A⁻¹ : Kˣ) : K) • (torusThreaded K A (0, 1) * torusThreaded K A (1, 0))) := by
    rw [eq_inv_smul_iff₀ hd, e1, e2]
    match_scalars <;> ring
  rintro y (rfl | rfl | rfl)
  · exact hM
  · exact hC
  · rw [h11]
    exact S.smul_mem (S.sub_mem (S.smul_mem (S.mul_mem hC hM) _)
      (S.smul_mem (S.mul_mem hM hC) _)) _

variable (s : HeegaardSplitting Surface.torusOrientation 1) (hl : s.lower = Clifford.lower)
  (hb : s.bicollar = Clifford.bicollar)
include hl hb

omit hl hb in
/-- A subspace that the meridian and the longitude keep is kept by every skein. -/
theorem skeinOperator_mem (hA : (A : K) ^ 4 ≠ 1) {W : Submodule K (BHMVSpace s K A)}
    (hM : ∀ w ∈ W, skeinOperator s K A
      (curveClass Surface.torusOrientation K A (torusCurve 0 1)) w ∈ W)
    (hL : ∀ w ∈ W, skeinOperator s K A
      (curveClass Surface.torusOrientation K A (torusCurve 1 0)) w ∈ W)
    (x : SkeinAlgebra Surface.torusOrientation K A) : ∀ w ∈ W, skeinOperator s K A x w ∈ W := by
  obtain ⟨ρ, hρ⟩ := s.exists_algHom_skeinOperator K A
  simp only [← hρ] at hM hL ⊢
  have hx : x ∈ Algebra.adjoin K ({curveClass Surface.torusOrientation K A (torusCurve 0 1),
      curveClass Surface.torusOrientation K A (torusCurve 1 0)} :
        Set (SkeinAlgebra Surface.torusOrientation K A)) := by
    rw [adjoin_meridian_longitude_eq_top hA]
    exact Algebra.mem_top
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with rfl | rfl
    · exact hM
    · exact hL
  | algebraMap r =>
    intro w hw
    rw [AlgHom.commutes, Module.algebraMap_end_apply]
    exact W.smul_mem _ hw
  | add y z _ _ ihy ihz =>
    intro w hw
    rw [map_add, LinearMap.add_apply]
    exact W.add_mem (ihy w hw) (ihz w hw)
  | mul y z _ _ ihy ihz =>
    intro w hw
    rw [map_mul, Module.End.mul_apply]
    exact ihy _ (ihz w hw)

/-- A subspace that holds the vector of the empty link and is kept by the meridian and the
longitude is the whole space. -/
theorem eq_top_of_invariant (hA : (A : K) ^ 4 ≠ 1) {W : Submodule K (BHMVSpace s K A)}
    (hv : BHMVSpace.ofLink s K A ∅ ∈ W)
    (hM : ∀ w ∈ W, skeinOperator s K A
      (curveClass Surface.torusOrientation K A (torusCurve 0 1)) w ∈ W)
    (hL : ∀ w ∈ W, skeinOperator s K A
      (curveClass Surface.torusOrientation K A (torusCurve 1 0)) w ∈ W) : W = ⊤ := by
  refine eq_top_iff.2 fun v _ => ?_
  obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective (BHMVSpace.kernel s K A) v
  obtain ⟨x, rfl⟩ := Clifford.exists_collarAction_empty_eq s hl hb A u
  exact skeinOperator_mem s hA hM hL x _ hv

variable {r : ℕ} (hr : 2 ≤ r) (hA : IsPrimitiveRoot (A : K) (4 * r))
include hr hA

/-- The colour `r - 1` is zero at a primitive `4r`-th root of unity. -/
theorem colour_eq_zero : colour s A ((r : ℤ) - 1) = 0 := by
  have hA4 : (A : K) ^ 4 ≠ 1 := hA.pow_ne_one_of_pos_of_lt (by norm_num) (by omega)
  have h4r : A ^ (4 * r) = 1 := (IsPrimitiveRoot.coe_units_iff.1 hA).pow_eq_one
  have h2r : (A : K) ^ (2 * r) = -1 := by
    have h := hA.pow (by omega) (show 4 * r = 2 * r * 2 by ring)
    exact h.eq_neg_one_of_two_right
  have h2 : (2 : K) ≠ 0 := by
    intro h
    refine hA.pow_ne_one_of_pos_of_lt (l := 2 * r) (by omega) (by omega) ?_
    rw [h2r]
    linear_combination -h
  obtain ⟨ψ, hψL, hψ⟩ := exists_sphereClass s hl hb (A := A)
  obtain ⟨ρ, hρ⟩ := s.exists_algHom_skeinOperator K A
  set δ : K := -((A : K) * A + ((A⁻¹ : Kˣ) : K) * ((A⁻¹ : Kˣ) : K)) with hδ
  have hcol : ∀ n : ℤ, ψ (colour s A n) =
      (Chebyshev.S K n).eval δ • ψ (BHMVSpace.ofLink s K A ∅) := fun n => by
    rw [colour, ← hρ]
    exact MeridianRecursion.map_apply_aeval ρ ψ (fun u => by rw [hρ]; exact hψL u) _ _
  have hval : (Chebyshev.S K ((r : ℤ) - 1)).eval δ = 0 := by
    obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
    rw [show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by push_cast; ring]
    have hab : (A : K) * ((A⁻¹ : Kˣ) : K) = 1 := Units.mul_inv A
    have e := sub_mul_eval_S (q := (A : K) * A)
      (p := ((A⁻¹ : Kˣ) : K) * ((A⁻¹ : Kˣ) : K))
      (by linear_combination ((A : K) * ((A⁻¹ : Kˣ) : K) + 1) * hab) m
    have hp : (((A⁻¹ : Kˣ) : K) * ((A⁻¹ : Kˣ) : K)) ^ (m + 1) = -1 := by
      rw [← sq, ← pow_mul, Units.val_inv_eq_inv_val, inv_pow, h2r, inv_neg, inv_one]
    rw [← sq (A : K), ← pow_mul, h2r, hp, sub_self, mul_zero, mul_eq_zero] at e
    rw [hδ, ← sq (A : K)]
    refine e.resolve_left fun h => hA4 ?_
    linear_combination ((A : K) ^ 2) * h + ((A : K) * ((A⁻¹ : Kˣ) : K) + 1) * hab
  set c : ℤ := (r : ℤ) - 1 with hc
  set d : ℤ → BHMVSpace s K A := fun n => colour s A n + colour s A (2 * c - n) with hd
  have hdrec : ∀ n, skeinOperator s K A
      (curveClass Surface.torusOrientation K A (torusCurve 1 0)) (d n) = d (n + 1) + d (n - 1) := by
    intro n
    simp only [hd]
    rw [map_add, longitude_colour, longitude_colour,
      show 2 * c - (n + 1) = 2 * c - n - 1 by ring, show 2 * c - (n - 1) = 2 * c - n + 1 by ring]
    abel
  set N := Submodule.span K (Set.range d)
  have hN : ∀ x, ∀ v ∈ N, skeinOperator s K A x v ∈ N := by
    refine skeinOperator_mem s hA4 (fun v hv => ?_) fun v hv => ?_
    · refine (Submodule.span_le (p := N.comap _)).2 ?_ hv
      rintro _ ⟨n, rfl⟩
      have hper : ∀ k : ℤ, A ^ (k + ((4 * r : ℕ) : ℤ)) = A ^ k := fun k => by
        rw [zpow_add, zpow_natCast, h4r, mul_one]
      have e1 : A ^ (2 * (2 * c - n + 1)) = A ^ (-(2 * (n + 1))) := by
        rw [← hper (-(2 * (n + 1)))]
        congr 1
        rw [hc]; push_cast; ring
      have e2 : A ^ (-(2 * (2 * c - n + 1))) = A ^ (2 * (n + 1)) := by
        rw [zpow_neg, e1, zpow_neg, inv_inv]
      simp only [hd, SetLike.mem_coe, Submodule.mem_comap]
      rw [map_add, meridian_colour s hl hb, meridian_colour s hl hb, e1, e2,
        add_comm ((A ^ (-(2 * (n + 1))) : Kˣ) : K), ← smul_add]
      exact N.smul_mem _ (Submodule.subset_span ⟨n, rfl⟩)
    · refine (Submodule.span_le (p := N.comap _)).2 ?_ hv
      rintro _ ⟨n, rfl⟩
      refine Submodule.mem_comap.2 ?_
      rw [hdrec]
      exact N.add_mem (Submodule.subset_span ⟨_, rfl⟩) (Submodule.subset_span ⟨_, rfl⟩)
  have h0 : ψ (d c) = 0 := by
    simp only [hd]
    rw [map_add, show 2 * c - c = c by ring, hcol, hval, zero_smul, add_zero]
  have h1 : ψ (d (c + 1)) = 0 := by
    simp only [hd]
    rw [show 2 * c - (c + 1) = c - 1 by ring, ← longitude_colour, hψL, hcol, hval, zero_smul,
      smul_zero]
  have hψd : ∀ n, ψ (d n) = 0 := fun n => by
    have h := MeridianRecursion.eq_zero_of_rec
      (L := δ • (1 : Module.End K (SkeinModule s.orientation K A)))
      (d := fun m => ψ (d (m + c))) (fun m => by
        show δ • ψ (d (m + c)) = _
        rw [← hψL, hdrec, map_add, add_right_comm m c 1, show m + c - 1 = m - 1 + c by ring])
      (by simpa using h0) (by simpa [add_comm] using h1) (n - c)
    simpa using h
  have hNψ : N ≤ LinearMap.ker ψ := Submodule.span_le.2 (by
    rintro _ ⟨n, rfl⟩
    exact hψd n)
  have hzero : d c = 0 := hψ _ fun x => hNψ (hN x _ (Submodule.subset_span ⟨c, rfl⟩))
  simp only [hd] at hzero
  rw [show 2 * c - c = c by ring, ← two_smul K] at hzero
  exact (smul_eq_zero.1 hzero).resolve_left h2

/-- The colours `0, …, r - 2` span the space of the torus. -/
theorem span_colour_eq_top :
    Submodule.span K (Set.range fun i : Fin (r - 1) => colour s A (i : ℕ)) = ⊤ := by
  set W := Submodule.span K (Set.range fun i : Fin (r - 1) => colour s A (i : ℕ))
  have hcol : ∀ j : ℤ, -1 ≤ j → j ≤ (r : ℤ) - 1 → colour s A j ∈ W := by
    intro j h1 h2
    rcases eq_or_lt_of_le h1 with rfl | h1
    · rw [colour_neg_one]
      exact zero_mem _
    rcases eq_or_lt_of_le h2 with rfl | h2
    · rw [colour_eq_zero s hl hb hr hA]
      exact zero_mem _
    · lift j to ℕ using (by omega)
      exact Submodule.subset_span ⟨⟨j, by omega⟩, rfl⟩
  refine eq_top_of_invariant s hl hb (hA.pow_ne_one_of_pos_of_lt (by norm_num) (by omega))
    ?_ (fun w hw => ?_) fun w hw => ?_
  · rw [← colour_zero s]
    exact hcol 0 (by omega) (by omega)
  · refine (Submodule.span_le (p := W.comap _)).2 ?_ hw
    rintro _ ⟨i, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap]
    rw [meridian_colour s hl hb]
    exact W.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)
  · refine (Submodule.span_le (p := W.comap _)).2 ?_ hw
    rintro _ ⟨i, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap]
    rw [longitude_colour]
    exact add_mem (hcol _ (by omega) (by omega)) (hcol _ (by omega) (by omega))

end Export.CliffordTorus

end
