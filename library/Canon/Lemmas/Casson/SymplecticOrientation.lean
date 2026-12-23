/-
The irreducible locus of a surface group is oriented by the top power of the Goldman pairing.
-/
import Canon.Lemmas.SU2Rep.GoldmanNondegenerate
import Canon.Casson.Heegaard
import Canon.Lemmas.LinearAlgebra.SymplecticBasis
import Canon.Lemmas.SU2Rep.LocusOrientation

/-!
# Existence of the symplectic orientations

For a number `s` equal to `1` or `-1` the pair sum of the matrix `s * ω (f i) (f j)` of a frame of
crossed homomorphisms is a frame determinant.  So the irreducible locus of a surface group has an
orientation in which trace functions are positive coordinates as soon as their derivatives along a
family that is symplectic for `s * ω` have positive determinant, and there are such trace
functions at every class.  Both signs are treated, as the convention for the symplectic
orientation fixes one of them.

## Main results

* `Casson.isFrameDet_pairSum_goldmanForm`: the pair sum is a frame determinant.
* `Casson.exists_orientation_symplectic`: existence of the orientation of `s * ω`.
* `Casson.exists_isSymplecticOrientation`: the symplectic orientation of Casson's conventions.
-/

open Matrix
open scoped Manifold

namespace Casson

open SU2Rep

variable {Γ : Type*} [Group Γ] {g n : ℕ} {a b : Fin g → Γ}

/-- The pair sum of the values of `s * ω` on a frame. -/
noncomputable def goldmanFrameDet (s : ℝ) (a b : Fin g → Γ)
    (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) (f : Fin n → Γ → Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  (Matrix.of fun i j : Fin n => s * goldmanForm a b ρ (f i) (f j)).pairSum

/-- The Goldman pairing of a crossed homomorphism with itself vanishes. -/
theorem goldmanForm_self_eq_zero (hab : IsStandardGenerators a b)
    {ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ} {u : Γ → Matrix (Fin 2) (Fin 2) ℂ}
    (hu : u ∈ cocycles ρ) : goldmanForm a b ρ u u = 0 := by
  have h := foxSum_cup_antisymm ρ a b hab.prod_ofFn_eq_one hu.2 hu.2
  rw [← goldmanForm_eq_foxSum] at h
  linarith

/-- The values of the pairing on combinations of a frame. -/
theorem transpose_mul_goldmanForm_mul (s : ℝ) (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ)
    (f : Fin n → Γ → Matrix (Fin 2) (Fin 2) ℂ) (P : Matrix (Fin n) (Fin n) ℝ) :
    (Matrix.of fun i j => s * goldmanForm a b ρ (∑ k, P k i • f k) (∑ l, P l j • f l)) =
      Pᵀ * (Matrix.of fun i j => s * goldmanForm a b ρ (f i) (f j)) * P := by
  ext i j
  simp only [of_apply, ← goldmanFormBilin_apply, Matrix.mul_apply, Matrix.transpose_apply,
    map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

/-- The value of the pairing on a combination of a frame with itself, as a quadratic form. -/
theorem dotProduct_goldmanForm_mulVec (s : ℝ) (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ)
    (f : Fin n → Γ → Matrix (Fin 2) (Fin 2) ℂ) (v w : Fin n → ℝ) :
    v ⬝ᵥ (Matrix.of fun i j => s * goldmanForm a b ρ (f i) (f j)) *ᵥ w =
      s * goldmanForm a b ρ (∑ i, v i • f i) (∑ j, w j • f j) := by
  simp only [← goldmanFormBilin_apply, map_sum, map_smul, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum, dotProduct, Matrix.mulVec, of_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

/-- A frame that is independent modulo principal crossed homomorphisms spans the crossed
homomorphisms modulo the principal ones. -/
theorem exists_sum_smul_sub_mem_coboundaries (hΓ : HasTangentCharts Γ n)
    {ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ} (hρ : IsIrreducible ρ)
    {f : Fin n → Γ → Matrix (Fin 2) (Fin 2) ℂ} (hf : ∀ j, f j ∈ cocycles ρ)
    (hind : ∀ c : Fin n → ℝ, ∑ j, c j • f j ∈ coboundaries ρ → c = 0)
    {v : Γ → Matrix (Fin 2) (Fin 2) ℂ} (hv : v ∈ cocycles ρ) :
    ∃ c : Fin n → ℝ, v - ∑ j, c j • f j ∈ coboundaries ρ := by
  have := hΓ.hasTraceCharts
  have hmem := mk_mem_irreducibleLocus_iff.2 hρ
  set w := chartWords (n := n) (⟨RepSpace.mk ρ, hmem⟩ : irreducibleLocus Γ)
  let L : (Fin n → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (traceTangent ρ w).comp (Fintype.linearCombination ℝ f)
  have hsum : ∀ c : Fin n → ℝ, ∑ j, c j • f j ∈ cocycles ρ := fun c =>
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hf j)
  have hL : ∀ c, L c = traceTangent ρ w (∑ j, c j • f j) := fun c => by
    simp [L, Fintype.linearCombination_apply]
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro c hc
    rw [LinearMap.mem_ker, hL] at hc
    exact hind c ((hΓ.tangentOfCocycle_eq_zero_iff hmem (hsum c)).1 hc)
  obtain ⟨c, hc⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1 hinj
    (traceTangent ρ w v)
  refine ⟨c, (hΓ.tangentOfCocycle_eq_zero_iff hmem (Submodule.sub_mem _ hv (hsum c))).1 ?_⟩
  change traceTangent ρ w (v - ∑ j, c j • f j) = 0
  rw [map_sub, ← hL, hc, sub_self]

/-- The matrix of the pairing on an independent frame is invertible. -/
theorem det_goldmanForm_ne_zero (hab : IsStandardGenerators a b) {s : ℝ} (hs : s ≠ 0)
    (hΓ : HasTangentCharts Γ n) {ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ} (hρ : IsIrreducible ρ)
    {f : Fin n → Γ → Matrix (Fin 2) (Fin 2) ℂ} (hf : ∀ j, f j ∈ cocycles ρ)
    (hind : ∀ c : Fin n → ℝ, ∑ j, c j • f j ∈ coboundaries ρ → c = 0) :
    (Matrix.of fun i j => s * goldmanForm a b ρ (f i) (f j)).det ≠ 0 := by
  intro h0
  obtain ⟨v, hv, hv0⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
  refine hv (hind v ?_)
  have hu : ∑ i, v i • f i ∈ cocycles ρ :=
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hf i)
  refine mem_coboundaries_of_forall_goldmanForm_eq_zero hab hu fun w hw => ?_
  obtain ⟨c, hc⟩ := exists_sum_smul_sub_mem_coboundaries hΓ hρ hf hind hw
  have h1 := dotProduct_goldmanForm_mulVec (a := a) (b := b) s ρ f v c
  rw [dotProduct_mulVec, hv0, zero_dotProduct] at h1
  have h2 := (mul_eq_zero.1 h1.symm).resolve_left hs
  have hcsum : ∑ j, c j • f j ∈ cocycles ρ :=
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hf j)
  have h3 := goldmanForm_add_coboundary hab.prod_ofFn_eq_one hu hcsum
    (coboundaries ρ).zero_mem hc
  rw [add_zero, add_sub_cancel, h2] at h3
  exact h3

/-- The pair sum of the pairing is a frame determinant. -/
theorem isFrameDet_pairSum_goldmanForm (hab : IsStandardGenerators a b) {s : ℝ} (hs : s ≠ 0)
    (hn : Even n) (hΓ : HasTangentCharts Γ n) : IsFrameDet Γ n (goldmanFrameDet s a b) where
  change ρ _ f f' P hf hf' hP := by
    have hsum : ∀ j, ∑ i, P i j • f i ∈ cocycles ρ := fun j =>
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hf i)
    have key : (Matrix.of fun i j => s * goldmanForm a b ρ (f' i) (f' j)) =
        Pᵀ * (Matrix.of fun i j => s * goldmanForm a b ρ (f i) (f j)) * P := by
      rw [← transpose_mul_goldmanForm_mul]
      ext i j
      have h := goldmanForm_add_coboundary hab.prod_ofFn_eq_one (hsum i) (hsum j) (hP i) (hP j)
      rw [add_sub_cancel, add_sub_cancel] at h
      simp only [of_apply, h]
    rw [goldmanFrameDet, goldmanFrameDet, key, Matrix.pairSum_transpose_mul_mul hn]
  ne_zero ρ hρ f hf hind := by
    have hdet := det_goldmanForm_ne_zero (a := a) (b := b) hab hs hΓ hρ hf hind
    intro h0
    have h1 := Matrix.pairSum_sq_eq_det_mul _ (fun v => by
      rw [dotProduct_goldmanForm_mulVec, goldmanForm_self_eq_zero hab
        (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hf i)), mul_zero]) hdet
    rw [show (Matrix.of fun i j => s * goldmanForm a b ρ (f i) (f j)).pairSum = 0 from h0] at h1
    exact mul_ne_zero hdet (pow_ne_zero 2 (Matrix.pairSum_pairsMatrix_pos hn).ne')
      (h1.symm.trans (zero_pow two_ne_zero))
  continuous σ f hσ hf := by
    have hc : ∀ i j w z, Continuous fun y => cupForm (σ y) (f y i) (f y j) w z := fun i j w z =>
      (Complex.continuous_re.comp (Continuous.matrix_trace
        ((hf i w).mul (((hσ w).mul (hf j z)).mul (continuous_star.comp (hσ w)))))).neg
    unfold goldmanFrameDet Matrix.pairSum
    refine continuous_finsetSum _ fun π _ => continuous_const.mul
      (continuous_finsetProd _ fun i _ => continuous_const.mul ?_)
    unfold goldmanForm
    exact continuous_finsetSum _ fun k _ =>
      (((hc _ _ _ _).sub (hc _ _ _ _)).add (hc _ _ _ _)).sub (hc _ _ _ _)

open IsCassonOrientation in
/-- **The orientations of the Goldman pairing.**  For `s` equal to `1` or `-1` the irreducible
locus of a surface group has an orientation for which trace functions are positive coordinates at
the class of `ρ` when their derivatives along a symplectic family for `s * ω` have positive
determinant, and at every class some trace functions are so. -/
theorem exists_orientation_symplectic (hab : IsStandardGenerators a b) {s : ℝ} (hs : s ≠ 0)
    [HasTraceCharts Γ (6 * g - 6)] :
    ∃ o : Manifold.Orientation (𝓡 (6 * g - 6)) (irreducibleLocus Γ),
      ∀ (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) (hρ : RepSpace.mk ρ ∈ irreducibleLocus Γ),
        (∃ (γ : Fin (6 * g - 6) → Γ) (f : Fin (6 * g - 6) → cocycles ρ),
          (Matrix.of fun i j => s * goldmanPairing hab ρ (f i) (f j)) =
              symplecticMatrix (6 * g - 6) ∧
            0 < Matrix.det (Matrix.of fun i j => traceDeriv ρ (γ i) (f j))) ∧
        ∀ (γ : Fin (6 * g - 6) → Γ) (f : Fin (6 * g - 6) → cocycles ρ),
          (Matrix.of fun i j => s * goldmanPairing hab ρ (f i) (f j)) =
              symplecticMatrix (6 * g - 6) →
            0 < Matrix.det (Matrix.of fun i j => traceDeriv ρ (γ i) (f j)) →
            o.PreservesAt (Manifold.Orientation.euclidean (6 * g - 6)) (traceCoord γ)
              ⟨RepSpace.mk ρ, hρ⟩ := by
  classical
  set n := 6 * g - 6 with hn'
  have hn : Even n := by
    rw [hn', Nat.even_iff]
    omega
  have hΓ := hab.hasTangentCharts
  have hD := isFrameDet_pairSum_goldmanForm hab hs hn hΓ
  obtain ⟨o, ho⟩ := hΓ.exists_orientation_of_isFrameDet hD
  refine ⟨o, fun ρ hρ => ⟨?_, fun γ f hf hT => ?_⟩⟩
  · obtain ⟨f, hf, hd⟩ := hΓ.exists_dualFrame hρ
    have hirr := mk_mem_irreducibleLocus_iff.1 hρ
    set w := chartWords (n := n) (⟨RepSpace.mk ρ, hρ⟩ : irreducibleLocus Γ)
    have hone : traceTangentDet ρ w f = 1 := HasTangentCharts.traceTangentDet_dualFrame hd
    have hdet := det_goldmanForm_ne_zero hab hs hΓ hirr hf fun c hc =>
      HasTangentCharts.eq_zero_of_sum_smul_mem_coboundaries (by rw [hone]; exact one_ne_zero) hc
    obtain ⟨-, P, hP, hP0⟩ := Matrix.exists_transpose_mul_mul_eq_pairsMatrix _ (fun v => by
      rw [dotProduct_goldmanForm_mulVec, goldmanForm_self_eq_zero hab
        (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hf i)), mul_zero]) hdet
    let f' : Fin n → cocycles ρ := fun j => ⟨∑ i, P i j • f i,
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hf i)⟩
    have hsymp : (Matrix.of fun i j => s * goldmanPairing hab ρ (f' i) (f' j)) =
        symplecticMatrix n := (transpose_mul_goldmanForm_mul s ρ f P).trans hP
    have hTf : ∀ π : Equiv.Perm (Fin n),
        (Matrix.of fun i j => traceDeriv ρ (w (π i)) (f' j)) = P.submatrix π id := fun π => by
      ext i j
      change traceTangent ρ (w ∘ π) (∑ k, P k j • f k) i = _
      rw [map_sum]
      simp only [map_smul]
      have e : ∀ k, traceTangent ρ (w ∘ π) (f k) i = if π i = k then 1 else 0 := fun k => by
        change traceTangent ρ w (f k) (π i) = _
        rw [hd k]
        simp [eq_comm]
      simp [e]
    rcases lt_or_gt_of_ne hP0 with hlt | hgt
    · have h2 : 2 ≤ n := by
        rcases Nat.eq_zero_or_pos n with h | h
        · exfalso
          have : IsEmpty (Fin n) := by rw [h]; exact Fin.isEmpty
          rw [Matrix.det_isEmpty] at hlt
          norm_num at hlt
        · obtain ⟨t, ht⟩ := hn
          omega
      have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
      refine ⟨w ∘ Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩, f', hsymp, ?_⟩
      simp only [Function.comp_apply]
      rw [hTf, Matrix.det_permute, Equiv.Perm.sign_swap hne]
      simpa using hlt
    · refine ⟨w, f', hsymp, ?_⟩
      have h := hTf 1
      simp only [Equiv.Perm.one_apply] at h
      rw [h]
      simpa using hgt
  · refine ho ρ hρ γ (fun j => (f j).1) (fun j => (f j).2) (mul_pos ?_ hT)
    change 0 < (Matrix.of fun i j => s * goldmanPairing hab ρ (f i) (f j)).pairSum
    rw [hf]
    exact Matrix.pairSum_pairsMatrix_pos hn

open IsCassonOrientation in
/-- **The symplectic orientation exists.**  The irreducible locus of a surface group has a
symplectic orientation in the sense of Casson's conventions. -/
theorem exists_isSymplecticOrientation (hab : IsStandardGenerators a b)
    [HasTraceCharts Γ (6 * g - 6)] :
    ∃ o : Manifold.Orientation (𝓡 (6 * g - 6)) (irreducibleLocus Γ),
      IsSymplecticOrientation a b o := by
  obtain ⟨o, ho⟩ := exists_orientation_symplectic hab one_ne_zero
  simp only [one_mul] at ho
  refine ⟨o, hab, fun ρ hρ => ?_⟩
  obtain ⟨⟨γ, f, h1, h2⟩, h⟩ := ho ρ hρ
  exact ⟨⟨γ, f, h1, h2⟩, fun γ ⟨f, h1, h2⟩ => h γ f h1 h2⟩

end Casson
