import Canon.DefectTQFT.Bord.Complex
import Canon.Lemmas.DefectTQFT.Bord.IsoComp
import Canon.Lemmas.DefectTQFT.Bord.Retriangulation
import Canon.Lemmas.DefectTQFT.PL.AffinePiece
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# An isomorphism of complexes in affine coordinates on a piece of a tetrahedron

An isomorphism of three-dimensional complexes is, on a nonempty open set of each tetrahedron, an
affine map into one tetrahedron, and in barycentric coordinates its matrix has the determinant
that the signs of the two tetrahedra ask for.

## Main results

* `DefectTQFT.RTDefect.det_eq_det_sub`: the determinant of a matrix with row sums one.
* `DefectTQFT.RTDefect.exists_affine_piece_iso`
-/

noncomputable section

open Set Filter Topology Matrix
open scoped Finset

universe u

namespace DefectTQFT.RTDefect

open StratifiedComplex

/-- The barycentric coordinates of a point of three-space with respect to the standard simplex. -/
def coords (t : EuclideanSpace ℝ (Fin 3)) : Fin 4 → ℝ :=
  Fin.cons (1 - ∑ i, t i) fun i => t i

theorem sum_coords (t : EuclideanSpace ℝ (Fin 3)) : ∑ i, coords t i = 1 := by
  simp [coords, Fin.sum_univ_succ]

theorem continuous_coords : Continuous coords :=
  continuous_pi fun i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [coords, Fin.cons_zero]
      fun_prop
    · simp only [coords, Fin.cons_succ]
      fun_prop

/-- The determinant of a matrix with row sums one is that of its linear part. -/
theorem det_eq_det_sub (N : Matrix (Fin 4) (Fin 4) ℝ) (hN : ∀ i, ∑ j, N i j = 1) :
    N.det = (Matrix.of fun i j : Fin 3 => N i.succ j.succ - N 0 j.succ).det := by
  let B : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j =>
    if i = 0 then (if j = 0 then 1 else 0)
    else (if j = i then 1 else 0) - if j = 0 then 1 else 0
  let N' : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j =>
    if i = 0 then (if j = 0 then 1 else N 0 j) else if j = 0 then 0 else N i j - N 0 j
  have hB : B.det = 1 := by
    simp [B, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succ_ne_zero,
      show ((1 : Fin 4) = 0) = False from eq_false (by decide),
      show ((2 : Fin 4) = 0) = False from eq_false (by decide),
      show ((3 : Fin 4) = 0) = False from eq_false (by decide)]
  have h : B * N = N' * B := by
    ext i j
    have h0 := hN 0
    have hi := hN i
    simp only [Fin.sum_univ_four] at h0 hi
    simp only [Matrix.mul_apply, Fin.sum_univ_four, B, N', Matrix.of_apply]
    fin_cases i <;> fin_cases j <;>
      simp at h0 hi ⊢ <;> linarith
  have hdet := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_mul, hB, one_mul, mul_one] at hdet
  rw [hdet, Matrix.det_succ_column_zero]
  simp [N', Fin.succ_ne_zero, Matrix.submatrix]

variable {L : Fin 4 → Type u} {P Q : StratifiedComplex L 0}

/-- An isomorphism is affine on an open piece of every tetrahedron, with values in one
tetrahedron, and there its matrix in barycentric coordinates has the determinant of the sign of
the two tetrahedra. -/
theorem exists_affine_piece_iso (e : Iso P Q) {a : Fin 4 → ℕ} (ha : StrictMono a)
    (hs : Finset.univ.image a ∈ P.faces) :
    ∃ (b : Fin 4 → ℕ) (N : Matrix (Fin 4) (Fin 4) ℝ) (U : Set (EuclideanSpace ℝ (Fin 3))),
      StrictMono b ∧ Finset.univ.image b ∈ Q.faces ∧ IsOpen U ∧ U.Nonempty ∧
      (∀ t ∈ U, ∀ i, 0 < coords t i) ∧ (∀ i, ∑ j, N i j = 1) ∧
      0 < ((P.orient (Finset.univ.image a) : ℤ) : ℝ) *
        ((Q.orient (Finset.univ.image b) : ℤ) : ℝ) * N.det ∧
      ∀ t ∈ U, ∀ z : P.Space, (∀ i, z.1 (a i) = coords t i) →
        ∀ j, 0 < (coords t ᵥ* N) j ∧ (e.toHomeomorph z).1 (b j) = (coords t ᵥ* N) j := by
  classical
  set s := Finset.univ.image a with hsdef
  have hscard : s.card = 4 := by
    rw [hsdef, Finset.card_image_of_injective _ ha.injective, Finset.card_univ, Fintype.card_fin]
  have hsord : ⇑(s.orderEmbOfFin hscard) = a :=
    (Finset.orderEmbOfFin_unique hscard (fun i => Finset.mem_image_of_mem a (Finset.mem_univ i))
      ha).symm
  -- the tetrahedron as the standard simplex
  let A : (Fin 4 → ℝ) →ₗ[ℝ] ℕ → ℝ :=
    Fintype.linearCombination ℝ fun i => (Pi.single (a i) 1 : ℕ → ℝ)
  have hAa : ∀ w i, A w (a i) = w i := fun w i => by
    simp [A, Fintype.linearCombination_apply, Pi.single_apply, ha.injective.eq_iff]
  have hA0 : ∀ w, ∀ v ∉ s, A w v = 0 := fun w v hv => by
    rw [Fintype.linearCombination_apply, Finset.sum_apply]
    exact Finset.sum_eq_zero fun i _ => by
      rw [Pi.smul_apply, Pi.single_eq_of_ne fun h : v = a i => hv (by
        rw [h]
        exact Finset.mem_image_of_mem a (Finset.mem_univ i)), smul_zero]
  have hAmem : ∀ w : stdSimplex ℝ (Fin 4), A w.1 ∈ P.points := fun w => by
    refine mem_points_of_mem_faces hs (fun v => ?_) (hA0 w.1) ?_
    · by_cases hv : v ∈ s
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
        rw [hAa]
        exact w.2.1 i
      · rw [hA0 w.1 v hv]
    · rw [hsdef, Finset.sum_image fun _ _ _ _ h => ha.injective h]
      simp only [hAa]
      exact w.2.2
  let ψ : stdSimplex ℝ (Fin 4) → P.Space := fun w => ⟨A w.1, hAmem w⟩
  have hψ : Continuous ψ :=
    (A.continuous_of_finiteDimensional.comp continuous_subtype_val).subtype_mk _
  obtain ⟨r, u, hdet, hr⟩ := exists_affine_piece (by norm_num)
    (fun w => (e.toHomeomorph (ψ w)).1) Q.vertexFinset
    (fun w v hv => (e.toHomeomorph (ψ w)).2.2.1 v hv)
    (continuous_subtype_val.comp (e.toHomeomorph.continuous.comp hψ)) fun w =>
      (e.isPL _).comp (PL.isAffineSelectionAt_of_eventually_eq_affine A.toAffineMap
        (Eventually.of_forall fun _ => rfl)) hψ.continuousAt
  let R : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j => (r i).1 j
  let f : Fin 4 → ℕ → ℝ := fun i => (e.toHomeomorph (ψ (r i))).1
  have hR : IsUnit R.det := isUnit_iff_ne_zero.2 hdet
  have hmean : ∀ w ∈ stdSimplex ℝ (Fin 4), ∃ x : stdSimplex ℝ (Fin 4), (∀ i, 0 < x.1 i) ∧
      x.1 = w ᵥ* R ∧ (e.toHomeomorph (ψ x)).1 = ∑ i, w i • f i ∧
      Q.support (e.toHomeomorph (ψ x)).1 = u := fun w hw => by
    obtain ⟨x, h0, hx, hF, hu⟩ := hr w hw
    refine ⟨x, h0, ?_, hF, Finset.ext fun v => ?_⟩
    · rw [hx]
      funext j
      simp [Matrix.vecMul, dotProduct, R, Finset.sum_apply]
    · rw [← ne_zero_iff_mem_support]
      exact hu v
  have hvert : ∀ i, ψ (r i) ∈ {z | Q.support (e.toHomeomorph z).1 = u} ∧ ∀ j, 0 < (r i).1 j :=
    fun i => by
      obtain ⟨x, h0, hx, -, hu⟩ := hmean _ (single_mem_stdSimplex ℝ i)
      obtain rfl : x = r i := Subtype.ext (hx.trans (funext fun j => by simp [R]))
      exact ⟨hu, h0⟩
  have hf0 : ∀ i, ∀ v ∉ u, f i v = 0 := fun i v hv =>
    eq_zero_of_support_subset _ (le_of_eq (hvert i).1) hv
  -- the images of the corners are independent
  have hψinj : Function.Injective ψ := fun x y h => Subtype.ext (funext fun i => by
    rw [← hAa x.1, ← hAa y.1]
    exact congrFun (congrArg Subtype.val h) (a i))
  have hli : LinearIndependent ℝ f := by
    rw [Fintype.linearIndependent_iff]
    intro β hβ
    have h := sum_smul_eq_zero_of_affine (K := Q) (by norm_num)
      (fun i => e.toHomeomorph (ψ (r i))) (fun i => A (r i).1) (fun w hw w' hw' h => ?_) hβ
    · have h' : β ᵥ* R = 0 := funext fun j => by
        have h1 := congrFun h (a j)
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hAa, Pi.zero_apply] at h1
        simpa [Matrix.vecMul, dotProduct, R] using h1
      exact fun i => congrFun (Matrix.eq_zero_of_vecMul_eq_zero hdet h') i
    · obtain ⟨x, -, hx, hF, -⟩ := hmean w hw
      obtain ⟨x', -, hx', hF', -⟩ := hmean w' hw'
      have hxx : x = x' := hψinj (e.toHomeomorph.injective (Subtype.ext (hF.trans (h.trans hF'.symm))))
      have key : ∀ c : Fin 4 → ℝ, ∑ i, c i • A (r i).1 = A (c ᵥ* R) := fun c => by
        rw [Matrix.vecMul_eq_sum, map_sum]
        simp only [map_smul]
        rfl
      rw [key, key, ← hx, ← hx', hxx]
  have hus : Q.label u = P.label s := by
    have h : Q.label (Q.support (e.toHomeomorph (ψ (r 0))).1) = P.label (P.support (ψ (r 0)).1) :=
      e.labelAt_eq _
    rw [show P.support (ψ (r 0)).1 = s from Finset.ext fun v => ?_] at h
    · rwa [show Q.support (e.toHomeomorph (ψ (r 0))).1 = u from (hvert 0).1] at h
    · rw [← ne_zero_iff_mem_support]
      refine ⟨fun hv => by_contra fun hvs => hv (hA0 _ v hvs), fun hv => ?_⟩
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
      rw [show (ψ (r 0)).1 (a i) = (r 0).1 i from hAa _ i]
      exact ((hvert 0).2 i).ne'
  obtain ⟨σ, hσ⟩ := Option.isSome_iff_exists.1 (mem_faces.1 hs)
  have hσ3 : (σ.1 : ℕ) = 3 := by have := P.card_le hσ; have := σ.1.is_le; omega
  have hucard : u.card = 4 :=
    le_antisymm (by have := Q.card_le (hus.trans hσ); omega)
      (card_le_of_linearIndependent hf0 hli)
  set b : Fin 4 → ℕ := ⇑(u.orderEmbOfFin hucard) with hbdef
  have hbu : Finset.univ.image b = u := Finset.image_orderEmbOfFin_univ u hucard
  let M : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j => f i (b j)
  have hM : ∀ i, ∑ j, M i j = 1 := fun i => by
    have h := StratifiedComplex.sum_eq_one Q (e.toHomeomorph (ψ (r i)))
      (subset_vertexFinset (mem_faces.2 (by rw [hus]; exact hs))) (le_of_eq (hvert i).1)
    rw [← hbu, Finset.sum_image fun _ _ _ _ h => (u.orderEmbOfFin hucard).injective h] at h
    exact h
  let N := R⁻¹ * M
  have hR1 : R *ᵥ (fun _ => 1) = fun _ => 1 := funext fun i => by
    simpa [Matrix.mulVec, dotProduct, R] using (r i).2.2
  have hM1 : M *ᵥ (fun _ => 1) = fun _ => 1 := funext fun i => by
    simpa [Matrix.mulVec, dotProduct] using hM i
  have hRinv : R⁻¹ *ᵥ (fun _ => (1 : ℝ)) = fun _ => 1 := by
    conv_lhs => rw [← hR1, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul R hR, Matrix.one_mulVec]
  refine ⟨b, N, {t | ∀ i, 0 < coords t i ∧ 0 < (coords t ᵥ* R⁻¹) i},
    (u.orderEmbOfFin hucard).strictMono, hbu ▸ mem_faces.2 (by rw [hus]; exact hs), ?_, ?_,
    fun t ht i => (ht i).1, fun i => ?_, ?_, ?_⟩
  · simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun i =>
      (isOpen_lt continuous_const ((continuous_apply i).comp continuous_coords)).inter
        (isOpen_lt continuous_const
          ((continuous_apply i).comp (continuous_coords.matrix_vecMul continuous_const)))
  · let c : Fin 4 → ℝ := fun _ => 1 / 4
    obtain ⟨x, hx0, hx, -, -⟩ := hmean c ⟨fun _ => by simp [c], by simp [c]⟩
    refine ⟨WithLp.toLp 2 fun i => x.1 i.succ, fun i => ?_⟩
    have hxc : coords (WithLp.toLp 2 fun i => x.1 i.succ) = x.1 := funext fun i => by
      refine Fin.cases ?_ (fun j => by simp [coords]) i
      have := x.2.2
      simp only [Fin.sum_univ_four] at this
      simp [coords, Fin.sum_univ_three]
      linarith
    rw [hxc]
    refine ⟨hx0 i, ?_⟩
    rw [hx, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv R hR, Matrix.vecMul_one]
    norm_num [c]
  · have h := congrFun (show N *ᵥ (fun _ => 1) = fun _ => 1 by
      rw [← Matrix.mulVec_mulVec, hM1, hRinv]) i
    simpa [Matrix.mulVec, dotProduct] using h
  · have h := e.orientation_eq s u 4 hscard hucard (fun i => ψ (r i)) ⟨σ, hσ, by omega⟩
      ⟨σ, hus.trans hσ, by omega⟩
      (fun i v hv => by_contra fun hvs => (mem_support.1 hv).2 (hA0 _ v hvs))
      (fun i => le_of_eq (hvert i).1) (fun w hw => ?_) ?_ ?_
    · have h1 : frameDet s hscard (fun i => (ψ (r i)).1) = R.det := by
        simp only [frameDet, hsord]
        congr 1
        ext i j
        exact hAa _ j
      have h2 : frameDet u hucard (fun i => (e.toHomeomorph (ψ (r i))).1) = M.det := rfl
      rw [h1, h2] at h
      rw [hbu, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
      have hd2 : 0 < R.det ^ 2 := by positivity
      have := div_pos h hd2
      refine this.trans_eq ?_
      have := hR.ne_zero
      field_simp
    · obtain ⟨x, -, hx, hF, -⟩ := hmean w hw
      refine ⟨ψ x, ?_, hF⟩
      rw [show (ψ x).1 = A (w ᵥ* R) from congrArg A hx, Matrix.vecMul_eq_sum, map_sum]
      simp only [map_smul]
      rfl
    · simp only [frameDet, hsord]
      convert hdet using 2
      ext i j
      exact hAa _ j
    · exact frameDet_ne_zero hucard hf0 hli
  · intro t ht z hz j
    let w := coords t ᵥ* R⁻¹
    have hw : w ∈ stdSimplex ℝ (Fin 4) := ⟨fun i => (ht i).2.le, by
      have h1 : w ⬝ᵥ (fun _ => (1 : ℝ)) = coords t ⬝ᵥ (fun _ => 1) := by
        rw [← Matrix.dotProduct_mulVec, hRinv]
      simpa [dotProduct, sum_coords] using h1⟩
    obtain ⟨x, hx0, hx, hF, hu⟩ := hmean w hw
    have hxt : x.1 = coords t := by
      rw [hx, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul R hR, Matrix.vecMul_one]
    have hz0 : ∀ v ∉ s, z.1 v = 0 := fun v hv => by
      by_cases hvV : v ∈ P.vertexFinset
      · have h1 := z.2.2.2.2
        rw [← Finset.sum_sdiff (subset_vertexFinset hs), hsdef,
          Finset.sum_image fun _ _ _ _ h => ha.injective h] at h1
        simp only [hz, sum_coords, add_eq_right] at h1
        exact (Finset.sum_eq_zero_iff_of_nonneg fun i _ => z.2.1 i).1 h1 v
          (Finset.mem_sdiff.2 ⟨hvV, hsdef ▸ hv⟩)
      · exact z.2.2.1 v hvV
    obtain rfl : z = ψ x := Subtype.ext (funext fun v => by
      by_cases hv : v ∈ s
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
        rw [hz, show (ψ x).1 (a i) = x.1 i from hAa _ i, hxt]
      · rw [hz0 v hv, show (ψ x).1 v = 0 from hA0 _ v hv])
    have hval : (e.toHomeomorph (ψ x)).1 (b j) = (coords t ᵥ* N) j := by
      rw [hF, show coords t ᵥ* N = w ᵥ* M by rw [← Matrix.vecMul_vecMul]]
      simp [Matrix.vecMul, dotProduct, M, Finset.sum_apply]
    refine ⟨?_, hval⟩
    rw [← hval]
    exact ((e.toHomeomorph (ψ x)).2.1 _).lt_of_ne'
      ((ne_zero_iff_mem_support _ _).2 (hu ▸ Finset.orderEmbOfFin_mem u hucard j))

end DefectTQFT.RTDefect

end
