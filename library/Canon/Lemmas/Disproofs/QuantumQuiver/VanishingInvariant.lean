/-
A function in the graded algebra of a multiplicative quiver variety that vanishes in the reduction.
-/
import Canon.Lemmas.ChainFactorization.QuiverMomentMap
import Canon.Lemmas.Disproofs.QuantumQuiver.TwoArrows
import Canon.Lemmas.ShortProofs.QuiverFinite.OverFrobenius
import Canon.Lemmas.ShortProofs.QuiverReduction.FrobeniusSections
import Canon.Lemmas.ShortProofs.QuiverReductionTests.SheafEmpty

/-!
# A function that quantum Frobenius takes into the moment ideal

Take two arrows from a line to a plane, `ξ = (q ^ 8, 1)` and `θ = (2, -1)`.  The scalars satisfy the
product condition under which the moment ideal is not everything, and the fibre has stable points.
The trace of the loop made of one arrow and of the reverse of the other is an invariant function,
not zero on the fibre, so an element of the graded algebra `S` of the variety; but its image under
quantum Frobenius lies in the moment ideal.  So `S` does not embed in the graded algebra `R` of the
reduction.  The function vanishes at every stable point.

## Main results

* `Disproofs.QuantumQuiver.loopTrace_mem_momentIdeal`: the quantum trace is in the ideal.
* `Disproofs.QuantumQuiver.frobenius_loopTrace_mem`: so is the image of the classical one.
* `Disproofs.QuantumQuiver.exists_semiInvariant_frobenius_mem`: the example.
-/

noncomputable section

open QuantumGroup SourceTargetQuiver QuiverFrobenius ShortProofs.QuiverSections Matrix

namespace Disproofs.QuantumQuiver

section Quiver

variable {Q : SourceTargetQuiver.{0, 0}} [DecidableEq Q.I₀] [LinearOrder Q.I₁] [Fintype Q.I₁]
  {d : Q.I₀ → ℕ}

/-- Quantum Frobenius on the coordinates of an arrow between different vertices. -/
theorem frobeniusEmbedding_arrow {q : ℂˣ} {ℓ : ℕ} (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ)
    (hq : IsPrimitiveRoot (q : ℂ) ℓ) {e : Q.I₁} (he : Q.s e ≠ Q.t e) (i j) :
    frobeniusEmbedding Q d hℓ hℓ1 hq (FramedCoordinateRing.gen ℂ Q d (.inl e) i j) =
      ((q : ℂ) - ↑q⁻¹) ^ ℓ • DetLocalizedQuantumQuiverAlgebra.gen q Q d (.inl e) i j ^ ℓ := by
  rw [frobeniusEmbedding_gen]
  simp only [powerMatrices, frobMatrix, dif_neg he, Matrix.of_apply, map_smul, map_pow,
    DetLocalizedQuantumQuiverAlgebra.localizationEquiv_gen]

/-- Quantum Frobenius on the coordinates of the reverse of an arrow between different vertices. -/
theorem frobeniusEmbedding_reverse {q : ℂˣ} {ℓ : ℕ} (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ)
    (hq : IsPrimitiveRoot (q : ℂ) ℓ) {e : Q.I₁} (he : Q.s e ≠ Q.t e) (i j) :
    frobeniusEmbedding Q d hℓ hℓ1 hq (FramedCoordinateRing.gen ℂ Q d (.inr e) i j) =
      DetLocalizedQuantumQuiverAlgebra.gen q Q d (.inr e) i j ^ ℓ := by
  rw [frobeniusEmbedding_gen]
  simp only [powerMatrices, frobMatrix, dif_neg he, Matrix.of_apply, map_pow,
    DetLocalizedQuantumQuiverAlgebra.localizationEquiv_gen]

/-- Matrices whose moment factors are all one are a point at which the moment map is one. -/
theorem exists_point_of_factors_eq_one (M : Q.MatrixFamily d ℂ)
    (h : ∀ e, sourceFactor (1 : ℂ) M e = 1 ∧ targetFactor (1 : ℂ) M e = 1) :
    ∃ x : FramedCoordinateRing ℂ Q d →ₐ[ℂ] ℂ,
      (∀ a i j, x (FramedCoordinateRing.gen ℂ Q d a i j) = M a i j) ∧
        ∀ v, (FramedCoordinateRing.momentMap ℂ Q d v).map x = 1 := by
  have hM : ∀ a i j, M a i j ∈ Subalgebra.center ℂ ℂ := fun a i j =>
    Subalgebra.mem_center_iff.2 fun _ => mul_comm _ _
  let x := framedLift M hM (fun e => (h e).1 ▸ isUnit_one) (fun e => (h e).2 ▸ isUnit_one)
  have hx : ∀ a i j, x (FramedCoordinateRing.gen ℂ Q d a i j) = M a i j := fun a i j =>
    (framedLift_toFramed M hM _ _ (QuiverCoordinateRing.gen ℂ Q d a i j)).trans
      (centralLift_gen M hM a i j)
  have hG : (fun a => (FramedCoordinateRing.gen ℂ Q d a).map x) = M :=
    funext fun a => Matrix.ext (hx a)
  refine ⟨x, hx, fun v => ?_⟩
  have hinv : ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) (FramedCoordinateRing ℂ Q d)), IsUnit A →
      A.map x = 1 → A⁻¹.map x = 1 := fun A hA h1 => by
    have h2 := congrArg x.mapMatrix
      (Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hA))
    rwa [map_mul, map_one, AlgHom.mapMatrix_apply, AlgHom.mapMatrix_apply, h1, mul_one] at h2
  have hs : ∀ e, (sourceFactor (1 : ℂ) (FramedCoordinateRing.gen ℂ Q d) e)⁻¹.map x = 1 := fun e =>
    hinv _ (ShortProofs.QuiverFinite.isUnit_framedFactors e).1
      (by rw [map_sourceFactor, hG, (h e).1])
  have ht : ∀ e, (targetFactor (1 : ℂ) (FramedCoordinateRing.gen ℂ Q d) e)⁻¹.map x = 1 := fun e =>
    hinv _ (ShortProofs.QuiverFinite.isUnit_framedFactors e).2
      (by rw [map_targetFactor, hG, (h e).2])
  rw [FramedCoordinateRing.momentMap, map_momentProduct, hG]
  simp only [hs, ht, momentProduct]
  refine List.prod_eq_one fun N hN => ?_
  obtain ⟨e, -, rfl⟩ := List.mem_map.1 hN
  have hv : ∀ {y : Q.I₀} (hy : y = v),
      atVertexMatrix (d := d) hy (1 : Matrix (Fin (d y)) (Fin (d y)) ℂ) = 1 := by
    rintro y rfl
    rfl
  simp only [arrowMoment, (h e).1, (h e).2]
  split_ifs <;> simp only [hv, mul_one]

end Quiver

/-- The entries of the product of the moment factors of two arrows from a line to a plane. -/
theorem factors_sub_one_apply {B : Type*} [Ring B] [Algebra ℂ B] (c : ℂ)
    (x y : Matrix (Fin 1) (Fin 2) B) (D E : Matrix (Fin 2) (Fin 1) B) (i j : Fin 2) :
    ((1 + c • (E * y)) * (1 + c • (D * x)) - (1 : ℂ) • 1 : Matrix (Fin 2) (Fin 2) B) i j =
      c • (E i 0 * y 0 j + D i 0 * x 0 j +
        c • (E i 0 * (y 0 0 * D 0 0 + y 0 1 * D 1 0) * x 0 j)) := by
  have h : ((1 + c • (E * y)) * (1 + c • (D * x)) - (1 : ℂ) • 1 : Matrix (Fin 2) (Fin 2) B) =
      c • (E * y + D * x + c • (E * (y * D) * x)) := by
    simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, one_smul,
      Matrix.mul_assoc, smul_add]
    abel
  rw [h]
  simp [Matrix.mul_apply, Fin.sum_univ_two]

section Quiver

variable (q : ℂˣ)

/-- The matrix of an arrow of two arrows from a line to a plane, in the quantum algebra. -/
abbrev arrowMatrix (e : Fin 2) :
    Matrix (Fin 1) (Fin 2) (DetLocalizedQuantumQuiverAlgebra q (parallelArrows 2) ![1, 2]) :=
  DetLocalizedQuantumQuiverAlgebra.gen q (parallelArrows 2) ![1, 2] (.inl e)

/-- The matrix of the reverse of an arrow. -/
abbrev reverseMatrix (e : Fin 2) :
    Matrix (Fin 2) (Fin 1) (DetLocalizedQuantumQuiverAlgebra q (parallelArrows 2) ![1, 2]) :=
  DetLocalizedQuantumQuiverAlgebra.gen q (parallelArrows 2) ![1, 2] (.inr e)

/-- The relations hold for the generators. -/
theorem linePlaneRelations : LinePlaneRelations q (arrowMatrix q 0 0) (arrowMatrix q 1 0)
    (fun i => reverseMatrix q 0 i 0) fun i => reverseMatrix q 1 i 0 := by
  have hL := DetLocalizedQuantumQuiverAlgebra.isLocalizedFamily_gen (q := q)
    (Q := parallelArrows 2) (d := ![1, 2])
  exact linePlaneRelations_of_pairs (hL.edge (0 : Fin 2) (by simp)) (hL.edge (1 : Fin 2) (by simp))
    (hL.braid (.inl (0 : Fin 2)) (.inl (1 : Fin 2)) (by simp))
    (hL.braid (.inl (0 : Fin 2)) (.inr (1 : Fin 2)) (by simp))
    (hL.braid (.inr (0 : Fin 2)) (.inr (1 : Fin 2)) (by simp))

/-- The moment map at the plane. -/
theorem momentMap_plane :
    DetLocalizedQuantumQuiverAlgebra.momentMap q (parallelArrows 2) ![1, 2] (1 : Fin 2) =
      (1 + ((q : ℂ) - ↑q⁻¹) • (reverseMatrix q 1 * arrowMatrix q 1)) *
        (1 + ((q : ℂ) - ↑q⁻¹) • (reverseMatrix q 0 * arrowMatrix q 0)) := by
  have hs : (Finset.univ : Finset (Fin 2)).sort.reverse = [1, 0] := by
    simp [Fin.sort_univ, List.finRange]
  refine (DetLocalizedQuantumQuiverAlgebra.momentMap_eq (Q := parallelArrows 2) (d := ![1, 2]) q
    (1 : Fin 2)).trans ?_
  unfold momentProduct
  refine (congrArg (fun l : List (Fin 2) => (l.map _).prod) hs).trans ?_
  change _ * (_ * 1) = _
  rw [mul_one]
  congr 1

variable {q}

/-- **The quantum trace of the loop made of the first arrow and of the reverse of the second lies in
the moment ideal** as soon as the scalar at the plane is one. -/
theorem loopTrace_mem_momentIdeal (hq : (q : ℂ) ^ 2 ≠ 1) {ξ : Fin 2 → ℂ} (hξ : ξ 1 = 1) :
    (arrowMatrix q 0 * reverseMatrix q 1) 0 0 ∈
      DetLocalizedQuantumQuiverAlgebra.momentIdeal q (parallelArrows 2) ![1, 2] ξ := by
  have hq0 : (q : ℂ) ≠ 0 := q.ne_zero
  have hc : (q : ℂ) - (q : ℂ)⁻¹ ≠ 0 := fun h => hq (by field_simp at h; linear_combination h)
  have hM : ∀ i j, reverseMatrix q 1 i 0 * arrowMatrix q 1 0 j +
      reverseMatrix q 0 i 0 * arrowMatrix q 0 0 j + ((q : ℂ) - (q : ℂ)⁻¹) •
        (reverseMatrix q 1 i 0 * (arrowMatrix q 1 0 0 * reverseMatrix q 0 0 0 +
          arrowMatrix q 1 0 1 * reverseMatrix q 0 1 0) * arrowMatrix q 0 0 j) ∈
      DetLocalizedQuantumQuiverAlgebra.momentIdeal q (parallelArrows 2) ![1, 2] ξ := fun i j => by
    have h := Submodule.smul_of_tower_mem (DetLocalizedQuantumQuiverAlgebra.momentIdeal q
      (parallelArrows 2) ![1, 2] ξ) ((q : ℂ) - ↑q⁻¹)⁻¹
      (Submodule.subset_span ⟨(1 : Fin 2), i, j, rfl⟩)
    rw [momentMap_plane, hξ] at h
    erw [factors_sub_one_apply, inv_smul_smul₀ (by rwa [Units.val_inv_eq_inv_val])] at h
    rwa [Units.val_inv_eq_inv_val] at h
  rw [Matrix.mul_apply, Fin.sum_univ_two, (linePlaneRelations q).trace_eq]
  refine Submodule.sub_mem _ ?_ ?_
  · refine Submodule.smul_of_tower_mem _ _ (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ =>
      Submodule.smul_of_tower_mem _ _ (hM j j)))
  · refine Submodule.smul_of_tower_mem _ _ (Submodule.sum_mem _ fun j _ =>
      Submodule.smul_of_tower_mem _ _ (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (hM i j))))

/-- The trace of the loop made of the first arrow and of the reverse of the second. -/
abbrev loopTrace : FramedCoordinateRing ℂ (parallelArrows 2) ![1, 2] :=
  ∑ j : Fin 2,
    FramedCoordinateRing.gen ℂ (parallelArrows 2) ![1, 2] (.inl (0 : Fin 2)) (0 : Fin 1) j *
      FramedCoordinateRing.gen ℂ (parallelArrows 2) ![1, 2] (.inr (1 : Fin 2)) j (0 : Fin 1)

variable {ℓ : ℕ}

/-- **Quantum Frobenius takes this trace into the moment ideal.** -/
theorem frobenius_loopTrace_mem (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ) (hq : IsPrimitiveRoot (q : ℂ) ℓ)
    {ξ : Fin 2 → ℂ} (hξ : ξ 1 = 1) :
    frobeniusEmbedding (parallelArrows 2) ![1, 2] hℓ hℓ1 hq loopTrace ∈
      DetLocalizedQuantumQuiverAlgebra.momentIdeal q (parallelArrows 2) ![1, 2] ξ := by
  have hX : ∀ j : Fin 2, frobeniusEmbedding (parallelArrows 2) ![1, 2] hℓ hℓ1 hq
      (FramedCoordinateRing.gen ℂ (parallelArrows 2) ![1, 2] (.inl (0 : Fin 2)) (0 : Fin 1) j) =
        ((q : ℂ) - ↑q⁻¹) ^ ℓ • arrowMatrix q 0 0 j ^ ℓ :=
    frobeniusEmbedding_arrow (Q := parallelArrows 2) (d := ![1, 2]) hℓ hℓ1 hq (by simp) (0 : Fin 1)
  have hE : ∀ j : Fin 2, frobeniusEmbedding (parallelArrows 2) ![1, 2] hℓ hℓ1 hq
      (FramedCoordinateRing.gen ℂ (parallelArrows 2) ![1, 2] (.inr (1 : Fin 2)) j (0 : Fin 1)) =
        reverseMatrix q 1 j 0 ^ ℓ :=
    fun j => frobeniusEmbedding_reverse (Q := parallelArrows 2) (d := ![1, 2]) hℓ hℓ1 hq (by simp) j
      (0 : Fin 1)
  obtain ⟨b, hb⟩ := (linePlaneRelations q).exists_sum_pow_eq hℓ hq.pow_eq_one
  have h2 : (q : ℂ) ^ 2 ≠ 1 := fun h => by
    have h3 := Nat.le_of_dvd two_pos (hq.dvd_of_pow_eq_one 2 h)
    obtain ⟨k, hk⟩ := hℓ
    lia
  have hs := loopTrace_mem_momentIdeal h2 hξ
  rw [Matrix.mul_apply, Fin.sum_univ_two] at hs
  rw [map_sum, Fin.sum_univ_two, map_mul, map_mul, hX, hX, hE, hE, smul_mul_assoc, smul_mul_assoc,
    ← smul_add, hb]
  exact Submodule.smul_of_tower_mem _ _ (Submodule.smul_mem _ _ hs)

/-- This trace is invariant, so it lies in degree zero of the graded algebra of the variety. -/
theorem loopTrace_mem_semiInvariants (I : Ideal (FramedCoordinateRing ℂ (parallelArrows 2) ![1, 2]))
    (θ : Fin 2 → ℤ) :
    loopTrace ∈ (FramedCoordinateRing.action (parallelArrows 2) ![1, 2]).semiInvariants I θ 0 := by
  have hnat := isNaturalAction_framedAction (Q := parallelArrows 2) (d := ![1, 2])
  have hmul := fun v g => GlModuleAlgebra.atVertex_act_ι_mul
    (FramedCoordinateRing.action (parallelArrows 2) ![1, 2]) v g
  refine fun v => ⟨fun μ => ?_, fun p => ⟨?_, ?_⟩⟩
  · rw [map_sum, Fin.sum_univ_two, hmul, hmul]
    erw [hnat.act_h, hnat.act_h, hnat.act_h, hnat.act_h]
    simp only [smul_mul_assoc, mul_smul_comm, Nat.cast_zero, zero_mul, zero_smul, sub_zero,
      ← add_smul, ← Int.cast_add]
    erw [sub_add_sub_cancel, sub_add_sub_cancel, sub_self]
    simp
  · obtain rfl | rfl : v = (0 : Fin 2) ∨ v = (1 : Fin 2) := by fin_cases v <;> simp
    · exact p.elim0
    · obtain rfl : p = (0 : Fin 1) := @Subsingleton.elim (Fin 1) _ p 0
      rw [map_sum, Fin.sum_univ_two, hmul, hmul]
      erw [hnat.act_e, hnat.act_e, hnat.act_e, hnat.act_e]
      simp
  · obtain rfl | rfl : v = (0 : Fin 2) ∨ v = (1 : Fin 2) := by fin_cases v <;> simp
    · exact p.elim0
    · obtain rfl : p = (0 : Fin 1) := @Subsingleton.elim (Fin 1) _ p 0
      rw [map_sum, Fin.sum_univ_two, hmul, hmul]
      erw [hnat.act_f, hnat.act_f, hnat.act_f, hnat.act_f]
      simp

/-- Matrices of the arrows `a` and of their reverses `b`, one of the two zero for each arrow, are a
point of the fibre over one. -/
theorem exists_linePlane_point {ξ : Fin 2 → ℂˣ} (hξ : ∀ v, ξ v ^ ℓ = 1) (a b : Fin 2 → Fin 2 → ℂ)
    (h : ∀ e, a e = 0 ∨ b e = 0) :
    ∃ x : FramedCoordinateRing ℂ (parallelArrows 2) ![1, 2] →ₐ[ℂ] ℂ,
      (∀ z ∈ reductionFibre (Q := parallelArrows 2) (d := ![1, 2]) ℓ ξ, x z = 0) ∧
      (∀ e j : Fin 2, x (FramedCoordinateRing.gen ℂ (parallelArrows 2) ![1, 2] (.inl e)
        (0 : Fin 1) j) = a e j) ∧
      ∀ e j : Fin 2, x (FramedCoordinateRing.gen ℂ (parallelArrows 2) ![1, 2] (.inr e) j
        (0 : Fin 1)) = b e j := by
  let M : (parallelArrows 2).MatrixFamily ![1, 2] ℂ := fun x => match x with
    | .inl e => (Matrix.of fun _ j => a e j : Matrix (Fin 1) (Fin 2) ℂ)
    | .inr e => (Matrix.of fun j _ => b e j : Matrix (Fin 2) (Fin 1) ℂ)
  have h1 : ∀ e : Fin 2, (Matrix.of fun _ j => a e j : Matrix (Fin 1) (Fin 2) ℂ) *
      (Matrix.of fun j _ => b e j : Matrix (Fin 2) (Fin 1) ℂ) = 0 := fun e => by
    ext i j
    rcases h e with h | h <;> simp [Matrix.mul_apply, h]
  have h2 : ∀ e : Fin 2, (Matrix.of fun j _ => b e j : Matrix (Fin 2) (Fin 1) ℂ) *
      (Matrix.of fun _ j => a e j : Matrix (Fin 1) (Fin 2) ℂ) = 0 := fun e => by
    ext i j
    rcases h e with h | h <;> simp [Matrix.mul_apply, h]
  obtain ⟨x, hx, hm⟩ := exists_point_of_factors_eq_one M fun e => by
    rw [sourceFactor, targetFactor, dif_neg (by simp), dif_neg (by simp)]
    have h0 : ∀ n, (1 + (1 : ℂ) • (0 : Matrix (Fin n) (Fin n) ℂ)) = 1 := by simp
    exact ⟨(congrArg (fun N => 1 + (1 : ℂ) • N) (h1 e)).trans (h0 1),
      (congrArg (fun N => 1 + (1 : ℂ) • N) (h2 e)).trans (h0 2)⟩
  refine ⟨x, fun z hz => ?_, fun e j => hx (.inl e) (0 : Fin 1) j,
    fun e j => hx (.inr e) j (0 : Fin 1)⟩
  refine Submodule.span_le (p := RingHom.ker x) |>.2 ?_ hz
  rintro _ ⟨v, i, j, rfl⟩
  have hv : (ξ v : ℂ) ^ ℓ = 1 := by simpa using congrArg Units.val (hξ v)
  have e := congrFun (congrFun (hm v) i) j
  rw [Matrix.map_apply] at e
  change x _ = 0
  rw [Matrix.sub_apply, map_sub, Matrix.smul_apply, map_smul, e]
  simp [hv, Matrix.one_apply]

/-- **The graded algebra `S` of the variety need not embed in the graded algebra `R` of the
reduction**, even when the scalars satisfy the product condition and there are stable points: some
element of degree zero of `S`, not zero in it, is zero in `R`. -/
theorem exists_semiInvariant_frobenius_mem (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ)
    (hq : IsPrimitiveRoot (q : ℂ) ℓ) :
    let Q := parallelArrows 2
    let d : Fin 2 → ℕ := ![1, 2]
    let ξ : Fin 2 → ℂˣ := ![q ^ 8, 1]
    let θ : Fin 2 → ℤ := ![2, -1]
    let I := reductionFibre (Q := Q) (d := d) ℓ ξ
    ∏ v, ξ v ^ d v = q ^ (2 * ∑ e, d (Q.s e) * d (Q.t e)) ∧
      (∃ x : FramedCoordinateRing ℂ Q d →ₐ[ℂ] ℂ, (∀ z ∈ I, x z = 0) ∧
        FramedCoordinateRing.IsStablePoint θ x) ∧
      ∃ z ∈ (FramedCoordinateRing.action Q d).semiInvariants I θ 0,
        frobeniusEmbedding Q d hℓ hℓ1 hq z ∈
          reductionIdeal (Q := Q) (d := d) q ξ ∧ z ∉ I := by
  intro Q d ξ θ I
  have hξ : ∀ v, ξ v ^ ℓ = 1 := by
    have h : q ^ ℓ = 1 := Units.ext (by simpa using hq.pow_eq_one)
    simp [Fin.forall_fin_two, ξ, ← pow_mul, mul_comm 8, pow_mul q ℓ, h]
  refine ⟨?_, ?_, loopTrace, loopTrace_mem_semiInvariants I θ,
    frobenius_loopTrace_mem hℓ hℓ1 hq (ξ := fun v => (ξ v : ℂ)) (by simp [ξ]), fun hz => ?_⟩
  · simp [Q, d, ξ, Fin.prod_univ_two]
  · obtain ⟨x, hx, ha, hb⟩ := exists_linePlane_point hξ ![![1, 0], ![0, 1]] 0 (by simp)
    refine ⟨x, hx, (Fin.sum_univ_two fun v => θ v * (d v : ℤ)).trans (by simp [θ, d]),
      ⟨(0 : Fin 2), one_ne_zero⟩, fun U hU h0 h1 => ?_⟩
    let U₀ : Submodule ℂ (Fin 1 → ℂ) := U (0 : Fin 2)
    let U₁ : Submodule ℂ (Fin 2 → ℂ) := U (1 : Fin 2)
    have hrow : U₀ = ⊤ → ∀ e : Fin 2, (![![1, 0], ![0, 1]] : Fin 2 → Fin 2 → ℂ) e ∈ U₁ :=
      fun h e => by
        let X : Matrix (Fin 1) (Fin 2) ℂ := (FramedCoordinateRing.gen ℂ Q d (.inl e)).map x
        have h2 : Matrix.vecMul (fun _ => 1) X ∈ U₁ :=
          hU (.inl e) (fun _ : Fin 1 => (1 : ℂ)) (h ▸ Submodule.mem_top : _ ∈ U₀)
        have h3 : Matrix.vecMul (fun _ => 1) X = (![![1, 0], ![0, 1]] : Fin 2 → Fin 2 → ℂ) e :=
          funext fun j => (by simp [Matrix.vecMul, dotProduct] : _ = X 0 j).trans (ha e j)
        rwa [h3] at h2
    have htop : U₀ = ⊤ → U₁ = ⊤ := fun h => by
      refine eq_top_iff.2 fun v _ => ?_
      have h2 := U₁.add_mem (U₁.smul_mem (v 0) (hrow h 0)) (U₁.smul_mem (v 1) (hrow h 1))
      convert h2 using 1
      funext j
      fin_cases j <;> simp
    refine (Fin.sum_univ_two fun v => θ v * (Module.finrank ℂ (U v) : ℤ)).trans_lt ?_
    change 2 * (Module.finrank ℂ U₀ : ℤ) + -1 * (Module.finrank ℂ U₁ : ℤ) < 0
    rcases ShortProofs.QuiverReductionTests.line_eq_bot_or_top U₀ with h | h
    · have h2 : U₁ ≠ ⊥ := fun h2 => by
        obtain ⟨v, hv⟩ := h0
        fin_cases v
        exacts [hv h, hv h2]
      have h3 := Submodule.one_le_finrank_iff.2 h2
      rw [h, finrank_bot]
      lia
    · obtain ⟨v, hv⟩ := h1
      fin_cases v
      exacts [absurd h hv, absurd (htop h) hv]
  · obtain ⟨x, hx, ha, hb⟩ := exists_linePlane_point hξ ![![1, 0], 0] ![0, ![1, 0]]
      (by simp [Fin.forall_fin_two])
    have h := hx _ hz
    simp only [loopTrace, Fin.sum_univ_two, map_add, map_mul, ha, hb] at h
    simp at h

end Quiver

end Disproofs.QuantumQuiver

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
