/-
The states of SU(N) in the sectors of the space of the torus.
-/
import Canon.Lemmas.DAHA.TypeA.RootOfUnity.CyclicTuples
import Canon.Lemmas.DAHA.TypeA.RootOfUnity.LabelPoints

/-!
# Sectors of the space of the torus

The states of `SU(N)` at level `k` are the diagrams with fewer than `N` rows and at most `k`
columns.  In the space of the torus of `GL_N` a state has the Macdonald polynomial with any number
of full columns; the number of boxes modulo `N (k + β N)` is the sector.  These maps carry the
matrix `S` of `SU(N)` to the Fourier transform of the space of the torus followed by that of the
sectors, and `T` to the twist with a factor `z^(-c²)` in the sector `c`.

## Main definitions

* `DAHA.TypeA.sectorMap`: the map from the states to a sector.

## Main results

* `DAHA.TypeA.sectorMap_coord_label`: the coordinates of a state.
* `DAHA.TypeA.sectorMap_refinedS`: the matrix `S`.
-/

noncomputable section

open Finset

namespace DAHA.TypeA

variable {n k β : ℕ} {r v z : ℂˣ}

/-- The part in the sector `c` of a polynomial `Q` of degree `d`: its products with full columns
whose degree is `c` modulo `N (k + β N)`. -/
def sectorVector (k β : ℕ) (r v : ℂˣ) (d : ℕ) (Q : symmetricLaurent ℂ n)
    (c : ZMod ((n + 1) * (k + β * (n + 1)))) : TorusSpace n r v :=
  ∑ s ∈ range (k + β * (n + 1)),
    if ((d + s * (n + 1) : ℕ) : ZMod ((n + 1) * (k + β * (n + 1)))) = c then
      Submodule.Quotient.mk (fullColumn ℂ n ^ s * Q) else 0

variable {B : Finset YoungDiagram}

/-- The map from the states of `SU(N)` to the sector `c` of the space of the torus. -/
def sectorMap (k β : ℕ) (r v : ℂˣ) (Q : B → symmetricLaurent ℂ n)
    (c : ZMod ((n + 1) * (k + β * (n + 1)))) : (B → ℂ) →ₗ[ℂ] TorusSpace n r v :=
  Fintype.linearCombination ℂ fun i => sectorVector k β r v i.1.card (Q i) c

variable {Q : B → symmetricLaurent ℂ n}

section Coordinates

variable [NeZero (k + β * (n + 1))] (hL : IsRefinedLevel n k β r v)
  (hB : ∀ i, i ∈ B ↔ i.colLen 0 ≤ n ∧ i.rowLen 0 ≤ k)
  (hQ : ∀ i : B, IsMacdonaldSpecialization r v i (Q i : Laurent ℂ n))
  {e : TorusSpace n r v ≃ₗ[ℂ] ({S // S ∈ admissibleSets n (k + β * (n + 1)) β} → ℂ)}
  (he : ∀ g, e (Submodule.Quotient.mk g) = pointCoefficient r v β (k + β * (n + 1)) g)
  (S : {S // S ∈ admissibleSets n (k + β * (n + 1)) β})
include hL hB hQ he

/-- The coordinates of the image of a state. -/
theorem sectorMap_coord (c : ZMod ((n + 1) * (k + β * (n + 1)))) (u : B → ℂ) :
    e (sectorMap k β r v Q c u) S = ∑ i : B, ∑ s ∈ range (k + β * (n + 1)),
      if ((i.1.card + s * (n + 1) : ℕ) : ZMod ((n + 1) * (k + β * (n + 1)))) = c ∧
        (univ.image fun j => partitionPoint n (k + β * (n + 1)) β i j -
          (s : ZMod (k + β * (n + 1)))) = S.1 then u i * evalRho v (Q i : Laurent ℂ n) else 0 := by
  simp only [sectorMap, Fintype.linearCombination_apply, sectorVector, map_sum, map_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun s _ => ?_
  have hi := (hB i).1 i.2
  rw [apply_ite e, map_zero, he, ite_and, ite_apply, Pi.zero_apply,
    pointCoefficient_fullColumn_pow_mul hL (by omega) (by omega) (hQ i)]
  split_ifs <;> simp

/-- The coordinate of a state at the residues of a label with full columns. -/
theorem sectorMap_coord_label (i : B) {s : ℕ} (hs : s < k + β * (n + 1))
    (hS : (univ.image fun j => partitionPoint n (k + β * (n + 1)) β i j -
          (s : ZMod (k + β * (n + 1)))) = S.1) (u : B → ℂ) :
    e (sectorMap k β r v Q ((i.1.card + s * (n + 1) : ℕ) : ZMod _) u) S =
      u i * evalRho v (Q i : Laurent ℂ n) := by
  have hi := (hB i).1 i.2
  rw [sectorMap_coord hL hB hQ he, Finset.sum_eq_single i, Finset.sum_eq_single s,
    if_pos ⟨rfl, hS⟩]
  · intro t ht hts
    rw [if_neg]
    rintro ⟨h1, h2⟩
    exact hts (label_eq_of_residues hL.beta_pos hi.1 hi.2 hi.1 hi.2 (mem_range.1 ht) hs
      (h2.trans hS.symm) h1).2
  · exact fun h => absurd (mem_range.2 hs) h
  · intro j _ hji
    refine sum_eq_zero fun t ht => if_neg ?_
    rintro ⟨h1, h2⟩
    have hj := (hB j).1 j.2
    exact hji (Subtype.ext (label_eq_of_residues hL.beta_pos hj.1 hj.2 hi.1 hi.2
      (mem_range.1 ht) hs (h2.trans hS.symm) h1).1)
  · exact fun h => absurd (mem_univ i) h

end Coordinates

/-- A power of `z` with a residue as factor of the exponent. -/
theorem zpow_mul_val {L : ℕ} [NeZero L] (hz : (z ^ 2) ^ L = 1) (c m : ℤ) :
    z ^ (2 * c * ((m : ZMod L).val : ℤ)) = z ^ (2 * c * m) := by
  have h := congrArg (· ^ c) (pow_val_eq_zpow hz m)
  simp only [← zpow_natCast, ← zpow_mul, Nat.cast_ofNat] at h
  rwa [mul_right_comm, mul_right_comm 2 c m]

/-- The exponent of `z` of a label with full columns in its sector. -/
theorem zpow_label [NeZero ((n + 1) * (k + β * (n + 1)))] (hz : z ^ (n + 1) = r)
    (hζ : (z ^ 2) ^ ((n + 1) * (k + β * (n + 1))) = 1) {m s : ℕ} {c : ℤ}
    (h : ((m + s * (n + 1) : ℕ) : ZMod ((n + 1) * (k + β * (n + 1)))) = c) (d : ℤ) :
    z ^ (-(2 * c * d)) * (r ^ 2) ^ (s * d) = z ^ (-(2 * m * d)) := by
  have h1 := zpow_mul_val hζ d ((m + s * (n + 1) : ℕ) : ℤ)
  rw [Int.cast_natCast, h, zpow_mul_val hζ] at h1
  rw [mul_right_comm, zpow_neg, h1, ← hz, ← zpow_neg]
  simp only [← zpow_natCast, ← zpow_mul, ← zpow_add]
  congr 1
  push_cast
  ring

/-- The sum of the Fourier transforms of the parts of a polynomial in the sectors. -/
theorem sum_fourier_sectorVector [NeZero ((n + 1) * (k + β * (n + 1)))]
    (hζ : (z ^ 2) ^ ((n + 1) * (k + β * (n + 1))) = 1) (F : Module.End ℂ (TorusSpace n r v))
    (d : ℕ) (f : symmetricLaurent ℂ n) (c : ℤ) :
    ∑ x : ZMod ((n + 1) * (k + β * (n + 1))), ((z ^ (-(2 * c * x.val)) : ℂˣ) : ℂ) •
        F (sectorVector k β r v d f x) =
      ∑ s ∈ range (k + β * (n + 1)), ((z ^ (-(2 * c * (d + s * (n + 1) : ℕ))) : ℂˣ) : ℂ) •
        F (Submodule.Quotient.mk (fullColumn ℂ n ^ s * f)) := by
  simp only [sectorVector, map_sum, smul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_eq_single ((d + s * (n + 1) : ℕ) : ZMod ((n + 1) * (k + β * (n + 1)))), if_pos rfl]
  · have h := zpow_mul_val hζ c ((d + s * (n + 1) : ℕ) : ℤ)
    rw [Int.cast_natCast] at h
    rw [zpow_neg, zpow_neg, h]
  · intro x _ hx
    rw [if_neg hx.symm, map_zero, smul_zero]
  · exact fun h => absurd (mem_univ _) h

section Fourier

variable [NeZero (k + β * (n + 1))] [NeZero ((n + 1) * (k + β * (n + 1)))]
  (hL : IsRefinedLevel n k β r v)
  {E : (Fin (n + 1) → ZMod (k + β * (n + 1))) → Laurent ℂ n}
  (hE : ∀ p, IsAdmissiblePoint β p → IsPointEigenvector (r ^ 2) v p (E p))
  {F : Module.End ℂ (TorusSpace n r v)} (hF : InducesOnTorus (fourierMap (r ^ 2) v β E) F)
include hL hE hF

section

variable {e : TorusSpace n r v ≃ₗ[ℂ] ({S // S ∈ admissibleSets n (k + β * (n + 1)) β} → ℂ)}
  (he : ∀ g, e (Submodule.Quotient.mk g) = pointCoefficient r v β (k + β * (n + 1)) g)
  (S : {S // S ∈ admissibleSets n (k + β * (n + 1)) β})
include he

omit [NeZero ((n + 1) * (k + β * (n + 1)))] in
/-- The coordinates of a Fourier transform at a set of residues. -/
theorem fourier_coord {p : Fin (n + 1) → ZMod (k + β * (n + 1))} (hp : univ.image p = S.1)
    (f : symmetricLaurent ℂ n) :
    e (F (Submodule.Quotient.mk f)) S = setWeight (r ^ 2) β n S.1 *
      evalPoint (pointCoord (r ^ 2) v p) (invertVars (f : Laurent ℂ n)) := by
  classical
  obtain ⟨g, hg, hgF⟩ := hF f
  have hf := mem_symmetricLaurent.1 f.2
  obtain ⟨p₀, hp₀, hS⟩ := mem_image.1 S.2
  have hp₀' := (mem_filter.1 hp₀).2
  obtain rfl : S = ⟨univ.image p₀, image_mem_admissibleSets hp₀'⟩ := Subtype.ext hS.symm
  rw [hgF, he, pointCoefficient_fourierMap hE hL.beta_pos hL.isPrimitiveRoot_sq hf hg hp₀',
    evalPoint_eq_of_image_eq (hp₀'.injective hL.beta_pos) hp.symm
      fun i => simpleSwap_invertVars hf i]

/-- The coordinates of the sum of the Fourier transforms: a geometric sum. -/
theorem coord_sum_fourier_sectorVector (hz : z ^ (n + 1) = r)
    (hζ : (z ^ 2) ^ ((n + 1) * (k + β * (n + 1))) = 1) {μ : YoungDiagram}
    (hμ : μ.colLen 0 ≤ n + 1) (hS : univ.image (partitionPoint n (k + β * (n + 1)) β μ) = S.1)
    (d : ℕ) (f : symmetricLaurent ℂ n) (c : ℤ) :
    e (∑ x : ZMod ((n + 1) * (k + β * (n + 1))), ((z ^ (-(2 * c * x.val)) : ℂˣ) : ℂ) •
        F (sectorVector k β r v d f x)) S =
      setWeight (r ^ 2) β n S.1 * ((z ^ (-(2 * c * d)) : ℂˣ) : ℂ) *
        evalPoint (pointCoord (r ^ 2) v (partitionPoint n (k + β * (n + 1)) β μ))
          (invertVars (f : Laurent ℂ n)) *
        ∑ s ∈ range (k + β * (n + 1)), (((r ^ 2) ^ ((μ.card : ℤ) - c) : ℂˣ) : ℂ) ^ s := by
  rw [sum_fourier_sectorVector hζ, map_sum, Finset.sum_apply, mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [map_smul, Pi.smul_apply, fourier_coord hL hE hF he S hS, smul_eq_mul]
  have h1 : ((fullColumn ℂ n ^ s * f : symmetricLaurent ℂ n) : Laurent ℂ n) =
    leadingProd ℂ n (n + 1) ^ s * f := by simp [fullColumn]
  have h2 : z ^ (-(2 * c * ((d + s * (n + 1) : ℕ) : ℤ))) * ((r ^ 2) ^ μ.card) ^ s =
      z ^ (-(2 * c * d)) * ((r ^ 2) ^ ((μ.card : ℤ) - c)) ^ s := by
    subst hz
    simp only [← zpow_natCast, ← zpow_mul, ← zpow_add]
    congr 1
    push_cast
    ring
  have h3 := congrArg Units.val h2
  rw [h1, map_mul, map_pow, map_mul, map_pow, evalPoint_invertVars_leadingProd hL hμ]
  push_cast at h3 ⊢
  linear_combination (setWeight (r ^ 2) β n S.1 * evalPoint (pointCoord (r ^ 2) v
    (partitionPoint n (k + β * (n + 1)) β μ)) (invertVars (f : Laurent ℂ n))) * h3

end

/-- **The matrix `S` in the sectors**: the Fourier transform of the space of the torus followed by
that of the sectors. -/
theorem sectorMap_refinedS (hz : z ^ (n + 1) = r)
    (hζ : IsPrimitiveRoot (z ^ 2) ((n + 1) * (k + β * (n + 1))))
    (hB : ∀ i, i ∈ B ↔ i.colLen 0 ≤ n ∧ i.rowLen 0 ≤ k)
    (hQ : ∀ i : B, IsMacdonaldSpecialization r v i (Q i : Laurent ℂ n)) {S : Matrix B B ℂ}
    (hS : ∀ i j, S i j = refinedSMatrix hQ (Or.inr hz) 1 i j / macdonaldNormRatio n β (r ^ 2) i)
    (u : B → ℂ) (c : ℤ) :
    sectorMap k β r v Q c (S.mulVec u) =
      (((k + β * (n + 1) : ℕ) : ℂ) *
          pointWeight (r ^ 2) β (rhoPoint n (k + β * (n + 1)) β))⁻¹ •
        ∑ x : ZMod ((n + 1) * (k + β * (n + 1))), ((z ^ (-(2 * c * x.val)) : ℂˣ) : ℂ) •
          F (sectorMap k β r v Q x u) := by
  classical
  have hq := hL.isPrimitiveRoot_sq
  set κ := (((k + β * (n + 1) : ℕ) : ℂ) *
    pointWeight (r ^ 2) β (rhoPoint n (k + β * (n + 1)) β))⁻¹ with hκ
  refine LinearMap.congr_fun (f := (sectorMap k β r v Q c).comp S.mulVecLin) (g := κ •
    ∑ x : ZMod ((n + 1) * (k + β * (n + 1))), ((z ^ (-(2 * c * x.val)) : ℂˣ) : ℂ) •
      F.comp (sectorMap k β r v Q x)) ?_ u |>.trans ?_
  swap
  · simp [LinearMap.sum_apply]
  refine (Pi.basisFun ℂ B).ext fun j => ?_
  obtain ⟨e, he⟩ := exists_torusEquiv hL.beta_pos hL.lt_order hq hL.sq_root hE
  refine e.injective (funext fun S' => ?_)
  obtain ⟨μ, hμ, hgap, -, hμS⟩ := Window.exists_image_eq hL.beta_pos hL.lt_order S'.2
  have hcol : ∀ x, sectorMap k β r v Q x (Pi.single j 1) =
      sectorVector k β r v j.1.card (Q j) x := fun x => by
    rw [sectorMap, Fintype.linearCombination_apply_single, one_smul]
  simp only [Pi.basisFun_apply, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    hcol, Matrix.mulVecLin_apply, map_smul, Pi.smul_apply]
  rw [coord_sum_fourier_sectorVector hL hE hF he S' hz hζ.pow_eq_one hμ hμS]
  by_cases hc : (r ^ 2) ^ ((μ.card : ℤ) - c) = 1
  · have hcμ : (c : ZMod (k + β * (n + 1))) = μ.card := by
      rw [hq.zpow_eq_one_iff_dvd] at hc
      rw [← Int.cast_natCast, ZMod.intCast_eq_intCast_iff_dvd_sub]
      exact hc
    obtain ⟨i, hi, hik, s, hs, hiS, hic⟩ := exists_label_of_residues hL.beta_pos hμ (by omega) hcμ
    set i' : B := ⟨i, (hB i).2 ⟨hi, hik⟩⟩ with hi'
    have hQj := (hQ j).mem_degreePart
    have h1 := zpow_label hz hζ.pow_eq_one hic j.1.card
    have h2 : evalPoint (pointCoord (r ^ 2) v (partitionPoint n (k + β * (n + 1)) β μ))
        (invertVars (Q j : Laurent ℂ n)) = (((r ^ 2) ^ (s * (j.1.card : ℤ)) : ℂˣ) : ℂ) *
          evalPoint (pointCoord (r ^ 2) v (partitionPoint n (k + β * (n + 1)) β i))
            (invertVars (Q j : Laurent ℂ n)) := by
      rw [← evalPoint_invertVars_sub hq.pow_eq_one _ s hQj]
      exact evalPoint_eq_of_image_eq (partitionPoint_injective hL (by omega)) hiS.symm
        fun i => simpleSwap_invertVars (mem_symmetricLaurent.1 (Q j).2) i
    have h3 : S i' j = evalRho v (Q i' : Laurent ℂ n) * (((z ^ (-(2 * i.card * (j.1.card : ℤ))) :
        ℂˣ) : ℂ) * evalPoint (pointCoord (r ^ 2) v (partitionPoint n (k + β * (n + 1)) β i))
          (invertVars (Q j : Laurent ℂ n))) / macdonaldNormRatio n β (r ^ 2) i := by
      rw [hS, refinedSMatrix, valueAtWeight_vacuum (mem_symmetricLaurent.1 (Q i').2),
        valueAtWeight_of_mem_degreePart hL _ hQj, Units.val_one, one_mul]
    have h4 := setWeight_label hL (hi.trans n.le_succ) (hik.trans (Nat.le_add_left _ _)) (hQ i') s
    have h5 : ((k + β * (n + 1) : ℕ) : ℂ) *
        pointWeight (r ^ 2) β (rhoPoint n (k + β * (n + 1)) β) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.2 (NeZero.ne _)) (pointWeight_rhoPoint_ne_zero hL.lt_order hq)
    have h6 := congrArg Units.val h1
    rw [← hic, sectorMap_coord_label hL hB hQ he S' i' hs (hiS.trans hμS), ← hμS, ← hiS, h4, hc,
      h2, Matrix.mulVec_single_one, Matrix.col_apply, h3, smul_eq_mul, hκ,
      eq_inv_mul_iff_mul_eq₀ h5]
    simp only [Units.val_one, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one]
    rw [Units.val_mul] at h6
    rw [← h6]
    ring
  · have hx : ∑ s ∈ range (k + β * (n + 1)),
        (((r ^ 2) ^ ((μ.card : ℤ) - c) : ℂˣ) : ℂ) ^ s = 0 := by
      have hp : ((r ^ 2) ^ ((μ.card : ℤ) - c)) ^ (k + β * (n + 1)) = 1 := by
        rw [← zpow_natCast ((r ^ 2) ^ _), zpow_comm, zpow_natCast, hq.pow_eq_one, one_zpow]
      have h := mul_geom_sum (((r ^ 2) ^ ((μ.card : ℤ) - c) : ℂˣ) : ℂ) (k + β * (n + 1))
      rw [← Units.val_pow_eq_pow_val, hp, Units.val_one, sub_self] at h
      exact (mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 fun h1 => hc (Units.ext h1))
    rw [hx, mul_zero, smul_zero, sectorMap_coord hL hB hQ he]
    refine sum_eq_zero fun i _ => sum_eq_zero fun s _ => if_neg ?_
    rintro ⟨h1, h2⟩
    have hi := (hB i).1 i.2
    refine hc (hq.zpow_eq_one_iff_dvd _ |>.2 ?_)
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub, Int.cast_natCast, ← card_eq_of_residues hL hμ
      (by omega) (hi.1.trans n.le_succ) (hi.2.trans (Nat.le_add_left _ _)) (h2.trans hμS.symm)]
    have h3 := congrArg (ZMod.castHom (Dvd.intro_left _ rfl) (ZMod (k + β * (n + 1)))) h1
    simpa using h3.symm

end Fourier

end DAHA.TypeA

end
