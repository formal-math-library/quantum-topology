import Canon.Lemmas.FiniteTypeFoundations.MoritaCore.HandleTwist
import Canon.Lemmas.FiniteTypeFoundations.MoritaDecomposition.SecondJohnsonQuotient
import Canon.Lemmas.GroupTheory.LowerCentralCommutator

/-!
# Displacements in the term `2` of the lower central series

An endomorphism which moves every element within the term `2` of the lower central series moves
it by a homomorphism modulo the term `3`.  For a conjugate of the twist of the first handles of
a free group this homomorphism is a commutator with the relator of these handles, and the value
there of the functional of Morita's quotient is computed.

## Main results

* `FiniteTypeFoundations.mk_displacement_mul`, `FiniteTypeFoundations.mk_displacement_comp`;
* `FiniteTypeFoundations.moritaQuotient_conj_handleTwist`: the value on a conjugate of a twist.
-/

open scoped commutatorElement Matrix
open Matrix

noncomputable section

namespace FiniteTypeFoundations

section Displacement

variable {G : Type*} [Group G]

/-- The projection to the quotient by the term `3`. -/
abbrev mk₃ : G →* G ⧸ (⊤ : Subgroup G).lowerCentralSeries 3 :=
  QuotientGroup.mk' _

/-- The term `2` is central modulo the term `3`. -/
theorem commute_mk_of_mem_two {z : G} (hz : z ∈ (⊤ : Subgroup G).lowerCentralSeries 2) (y : G) :
    Commute (mk₃ z) (mk₃ y) :=
  Group.LowerCentralGraded.commute_mk (k := 3) (j := 0) hz (Subgroup.mem_top y) le_rfl

variable {θ θ' : G →* G} (hθ : ∀ x, θ x * x⁻¹ ∈ (⊤ : Subgroup G).lowerCentralSeries 2)

include hθ in
/-- The displacement is multiplicative modulo the term `3`. -/
theorem mk_displacement_mul (x y : G) :
    mk₃ (θ (x * y) * (x * y)⁻¹) = mk₃ (θ x * x⁻¹) * mk₃ (θ y * y⁻¹) := by
  have e : θ (x * y) * (x * y)⁻¹ = θ x * x⁻¹ * (x * (θ y * y⁻¹) * x⁻¹) := by
    rw [map_mul]
    group
  rw [e, map_mul, map_mul mk₃ (x * (θ y * y⁻¹)), map_mul mk₃ x,
    ← (commute_mk_of_mem_two (hθ y) x).eq, mul_assoc (mk₃ (θ y * y⁻¹)), ← map_mul mk₃ x,
    mul_inv_cancel, map_one, mul_one]

include hθ in
/-- The displacement as a homomorphism to the quotient by the term `3`. -/
theorem exists_displacementHom :
    ∃ T : G →* G ⧸ (⊤ : Subgroup G).lowerCentralSeries 3, ∀ x, T x = mk₃ (θ x * x⁻¹) :=
  ⟨MonoidHom.mk' _ (mk_displacement_mul hθ), fun _ => rfl⟩

include hθ in
/-- Commutators are not moved modulo the term `3`. -/
theorem mk_displacement_eq_one {z : G} (hz : z ∈ (⊤ : Subgroup G).lowerCentralSeries 1) :
    mk₃ (θ z * z⁻¹) = 1 := by
  obtain ⟨T, hT⟩ := exists_displacementHom hθ
  rw [← hT]
  refine (Subgroup.commutator_le (H₃ := T.ker)).2 (fun a _ b _ => ?_) hz
  rw [MonoidHom.mem_ker, map_commutatorElement, hT, hT]
  exact commutatorElement_eq_one_iff_commute.2 (commute_mk_of_mem_two (hθ a) _)

include hθ in
/-- The displacement of a composite is the product of the displacements modulo the term `3`. -/
theorem mk_displacement_comp (hθ' : ∀ x, θ' x * x⁻¹ ∈ (⊤ : Subgroup G).lowerCentralSeries 2)
    (x : G) : mk₃ (θ (θ' x) * x⁻¹) = mk₃ (θ x * x⁻¹) * mk₃ (θ' x * x⁻¹) := by
  have h1 := mk_displacement_eq_one hθ
    ((⊤ : Subgroup G).lowerCentralSeries_antitone one_le_two (hθ' x))
  rw [map_mul, map_inv, mul_inv_eq_one] at h1
  have e : θ (θ' x) * x⁻¹ = θ (θ' x * x⁻¹) * (θ x * x⁻¹) := by
    rw [map_mul, map_inv]
    group
  rw [e, map_mul, h1, (commute_mk_of_mem_two (hθ' x) _).eq]

end Displacement

/-- An endomorphism of a free group which moves the generators within the term `2` moves
everything within it. -/
theorem displacement_mem {ι : Type*} {θ : FreeGroup ι →* FreeGroup ι}
    (h : ∀ a, θ (FreeGroup.of a) * (FreeGroup.of a)⁻¹ ∈
      (⊤ : Subgroup (FreeGroup ι)).lowerCentralSeries 2) (x : FreeGroup ι) :
    θ x * x⁻¹ ∈ (⊤ : Subgroup (FreeGroup ι)).lowerCentralSeries 2 := by
  let q := QuotientGroup.mk' ((⊤ : Subgroup (FreeGroup ι)).lowerCentralSeries 2)
  have e : q.comp θ = q := FreeGroup.ext_hom _ _ fun a => mul_inv_eq_one.1 (by
    rw [MonoidHom.comp_apply, ← map_inv, ← map_mul]
    exact (QuotientGroup.eq_one_iff _).2 (h a))
  refine (QuotientGroup.eq_one_iff _).1 ?_
  change q (θ x * x⁻¹) = 1
  rw [map_mul, map_inv, mul_inv_eq_one]
  exact DFunLike.congr_fun e x

section Twist

open MoritaCore
open Surface.Johnson (wordStabilizer)

variable {n m : ℕ}

/-- The relator of a surface is a product of commutators. -/
theorem surfaceRelator_eq (n : ℕ) : Surface.surfaceRelator n =
    (List.ofFn fun j : Fin n => ⁅(FreeGroup.of (Sum.inl j) : FreeGroup (Fin n ⊕ Fin n)),
      FreeGroup.of (Sum.inr j)⁆).prod := by
  simp [Surface.surfaceRelator, commutatorElement_def]

/-- The rational weight of a generator is a coordinate of the class. -/
theorem toAdd_weightSum_single {g : ℕ} (p : Fin g ⊕ Fin g) (w : FreeGroup (Fin g ⊕ Fin g)) :
    Multiplicative.toAdd (weightSum (Pi.single p (1 : ℚ)) w) = (cl w p : ℚ) := by
  induction w using FreeGroup.induction_on with
  | C1 => simp
  | of a => simp [Pi.single_apply, eq_comm]
  | inv_of a h => simp [h]
  | mul x y hx hy => simp [hx, hy]

/-- The projection of the handles to the first ones. -/
def firstProjection (n m : ℕ) :
    FreeGroup (Fin (n + m) ⊕ Fin (n + m)) →* FreeGroup (Fin (n + m) ⊕ Fin (n + m)) :=
  (FreeGroup.map (inclusion n m)).comp (FreeGroup.lift
    (Sum.elim (Fin.addCases (fun i => FreeGroup.of (Sum.inl i)) fun _ => 1)
      (Fin.addCases (fun i => FreeGroup.of (Sum.inr i)) fun _ => 1)))

/-- The matrix of the inclusion of the first handles. -/
def firstColumns (n m : ℕ) : Matrix (Fin (n + m) ⊕ Fin (n + m)) (Fin n ⊕ Fin n) ℤ :=
  (1 : Matrix (Fin (n + m) ⊕ Fin (n + m)) (Fin (n + m) ⊕ Fin (n + m)) ℤ).submatrix id
    (inclusion n m)

/-- A first generator is not a last one. -/
theorem castAdd_ne_natAdd (i : Fin n) (j : Fin m) : Fin.castAdd m i ≠ Fin.natAdd n j :=
  fun h => by have := congrArg Fin.val h; simp at this; omega

/-- Rows at the first handles. -/
theorem transpose_firstColumns_mul {ι : Type*}
    (A : Matrix (Fin (n + m) ⊕ Fin (n + m)) ι ℤ) :
    (firstColumns n m)ᵀ * A = A.submatrix (inclusion n m) id := by
  ext i j
  simp [firstColumns, Matrix.mul_apply, Matrix.one_apply]

/-- Columns at the first handles. -/
theorem mul_firstColumns {ι : Type*} (A : Matrix ι (Fin (n + m) ⊕ Fin (n + m)) ℤ) :
    A * firstColumns n m = A.submatrix id (inclusion n m) := by
  ext i j
  simp [firstColumns, Matrix.mul_apply, Matrix.one_apply]

/-- The classes of the projection. -/
theorem cl_firstProjection (x : FreeGroup (Fin (n + m) ⊕ Fin (n + m))) :
    cl (firstProjection n m x) = (firstColumns n m * (firstColumns n m)ᵀ) *ᵥ cl x := by
  rw [eq_sum_of_additive (fun y => cl (firstProjection n m y)) (fun y z => by simp) x]
  funext p
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_comm]
  congr 1
  rcases a with j | j <;> refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;>
    rcases p with q | q <;>
    simp [firstProjection, firstColumns, inclusion, Matrix.mul_apply, Fintype.sum_sum_type,
      Matrix.one_apply, Pi.single_apply, castAdd_ne_natAdd,
      eq_comm (a := Sum.inl q), eq_comm (a := Sum.inr q)]

/-- The first columns are symplectic. -/
theorem transpose_firstColumns_mul_omegaMatrix :
    (firstColumns n m)ᵀ * omegaMatrix (n + m) = omegaMatrix n * (firstColumns n m)ᵀ := by
  rw [transpose_firstColumns_mul]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    refine Fin.addCases (fun k => ?_) (fun k => ?_) j <;>
    simp [firstColumns, inclusion, omegaMatrix, Matrix.mul_apply, Matrix.J, apply_ite Neg.neg,
      Fintype.sum_sum_type, Matrix.one_apply, castAdd_ne_natAdd]

/-- The twist of the first handles moves every word by the commutator of their relator with its
projection to these handles, modulo the term `3`. -/
theorem mk_handleTwist_displacement (x : FreeGroup (Fin (n + m) ⊕ Fin (n + m))) :
    (handleTwist n m : Aut (n + m)) x * x⁻¹ ∈
        (⊤ : Subgroup (FreeGroup (Fin (n + m) ⊕ Fin (n + m)))).lowerCentralSeries 2 ∧
      QuotientGroup.mk' ((⊤ : Subgroup (FreeGroup (Fin (n + m) ⊕ Fin (n + m)))).lowerCentralSeries
          3) ((handleTwist n m : Aut (n + m)) x * x⁻¹) =
        QuotientGroup.mk' _ ⁅FreeGroup.map (inclusion n m) (Surface.surfaceRelator n),
          firstProjection n m x⁆ := by
  set z := FreeGroup.map (inclusion n m) (Surface.surfaceRelator n) with hzdef
  have hz : z ∈
      (⊤ : Subgroup (FreeGroup (Fin (n + m) ⊕ Fin (n + m)))).lowerCentralSeries 1 := by
    rw [hzdef, surfaceRelator_eq, map_list_prod]
    refine list_prod_mem fun w hw => ?_
    simp only [List.map_ofFn, List.mem_ofFn, Function.comp_apply, map_commutatorElement] at hw
    obtain ⟨j, rfl⟩ := hw
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  have hgen : ∀ a, (handleTwist n m : Aut (n + m)) (FreeGroup.of a) * (FreeGroup.of a)⁻¹ =
      ⁅z, firstProjection n m (FreeGroup.of a)⁆ := fun a => by
    rw [show (handleTwist n m : Aut (n + m)) =
      addHandlesAut n m (MulAut.conj (Surface.surfaceRelator n)) from rfl, addHandlesAut_of]
    rcases a with j | j <;> refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;>
      simp [addImages, firstProjection, inclusion, commutatorElement_def, hzdef, mul_assoc]
  have hmem : ∀ x, (handleTwist n m : Aut (n + m)) x * x⁻¹ ∈
      (⊤ : Subgroup (FreeGroup (Fin (n + m) ⊕ Fin (n + m)))).lowerCentralSeries 2 :=
    displacement_mem (θ := (handleTwist n m : Aut (n + m)).toMonoidHom) fun a => by
      rw [MulEquiv.coe_toMonoidHom, hgen]
      exact Subgroup.commutator_mem_commutator hz (Subgroup.mem_top _)
  refine ⟨hmem x, ?_⟩
  obtain ⟨T, hT⟩ := exists_displacementHom
    (θ := (handleTwist n m : Aut (n + m)).toMonoidHom) hmem
  have hq : ∀ y w, QuotientGroup.mk' ((⊤ : Subgroup (FreeGroup (Fin (n + m) ⊕
        Fin (n + m)))).lowerCentralSeries 3) ⁅z, y * w⁆ =
      QuotientGroup.mk' _ ⁅z, y⁆ * QuotientGroup.mk' _ ⁅z, w⁆ := fun y w =>
    Group.LowerCentralGraded.mk_commutator_mul_right (j := 0) hz (Subgroup.mem_top y)
      (Subgroup.mem_top w)
  let R := MonoidHom.mk' (fun y => QuotientGroup.mk'
    ((⊤ : Subgroup (FreeGroup (Fin (n + m) ⊕ Fin (n + m)))).lowerCentralSeries 3)
    ⁅z, firstProjection n m y⁆) fun y w => by rw [map_mul (firstProjection n m), hq]
  refine (hT x).symm.trans (DFunLike.congr_fun (f := T) (g := R)
    (FreeGroup.ext_hom _ _ fun a => ?_) x)
  rw [hT, MulEquiv.coe_toMonoidHom, hgen]
  rfl

/-- **The value on a conjugate of the twist of the first handles.** -/
theorem moritaQuotient_conj_handleTwist
    (Θ : Matrix (Fin (n + m) ⊕ Fin (n + m)) (Fin (n + m) ⊕ Fin (n + m)) ℚ)
    (G : wordStabilizer (n + m)) :
    let W := ((classMatrix (G : Aut (n + m))).submatrix id (inclusion n m)).map
      ((↑) : ℤ → ℚ)
    moritaQuotient Θ (fun a => ((G * handleTwist n m * G⁻¹ : wordStabilizer (n + m)) :
        Aut (n + m)) (FreeGroup.of a) * (FreeGroup.of a)⁻¹) =
      (n * (2 * n + 1) : ℚ) / 12 -
        (systemBivector W * symmetrization Θ *
          (systemBivector W * symmetrization Θ)).trace / 2 := by
  intro W
  set Mg := classMatrix (G : Aut (n + m)) with hMg
  set Mi := classMatrix (G : Aut (n + m))⁻¹ with hMi
  set F := firstColumns n m with hF
  have hsymp : Mgᵀ * omegaMatrix (n + m) * Mg = omegaMatrix (n + m) := by
    simpa [omegaMatrix] using SymplecticGroup.mem_iff'.1 (classMatrix_mem_symplecticGroup G)
  have hinv : Mg * Mi = 1 := by rw [hMg, hMi, ← classMatrix_mul, mul_inv_cancel, classMatrix_one]
  have hWint : W = (Mg * F).map ((↑) : ℤ → ℚ) :=
    congrArg (fun A : Matrix _ _ ℤ => A.map ((↑) : ℤ → ℚ))
      (by rw [hF, mul_firstColumns])
  have homega : ∀ k, omega k = (omegaMatrix k).map ((↑) : ℤ → ℚ) := fun k => by
    ext i j
    simp only [omega, omegaMatrix, Matrix.map_apply, Matrix.neg_apply, Int.cast_neg, Matrix.J]
    rcases i with i | i <;> rcases j with j | j <;>
      simp [Matrix.one_apply, apply_ite ((↑) : ℤ → ℚ)]
  have hcast : ∀ {a b c : Type} [Fintype b] (A : Matrix a b ℤ) (B : Matrix b c ℤ),
      (A * B).map ((↑) : ℤ → ℚ) =
        (A.map ((↑) : ℤ → ℚ) : Matrix a b ℚ) * (B.map ((↑) : ℤ → ℚ) : Matrix b c ℚ) := fun A B =>
    Matrix.map_mul (f := Int.castRingHom ℚ)
  have hFF : Fᵀ * F = 1 := by
    rw [hF, transpose_firstColumns_mul]
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [firstColumns, inclusion, Matrix.one_apply, Fin.ext_iff]
  have hW : Wᵀ * omega (n + m) * W = omega n := by
    have e : (Mg * F)ᵀ * omegaMatrix (n + m) * (Mg * F) = omegaMatrix n := by
      calc (Mg * F)ᵀ * omegaMatrix (n + m) * (Mg * F)
          = Fᵀ * (Mgᵀ * omegaMatrix (n + m) * Mg) * F := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = omegaMatrix n := by
            rw [hsymp, hF, transpose_firstColumns_mul_omegaMatrix, ← hF, Matrix.mul_assoc, hFF,
              Matrix.mul_one]
    rw [hWint, homega, homega, ← e]
    generalize Mg * F = A
    rw [hcast, hcast, Matrix.transpose_map]
  let u : Fin n → FreeGroup (Fin (n + m) ⊕ Fin (n + m)) := fun j =>
    (G : Aut (n + m)) (FreeGroup.of (inclusion n m (Sum.inl j)))
  let v : Fin n → FreeGroup (Fin (n + m) ⊕ Fin (n + m)) := fun j =>
    (G : Aut (n + m)) (FreeGroup.of (inclusion n m (Sum.inr j)))
  let y : Fin (n + m) ⊕ Fin (n + m) → FreeGroup (Fin (n + m) ⊕ Fin (n + m)) := fun i =>
    (G : Aut (n + m)) (firstProjection n m ((G : Aut (n + m))⁻¹ (FreeGroup.of i)))
  have hprod : (G : Aut (n + m)) (FreeGroup.map (inclusion n m) (Surface.surfaceRelator n)) =
      (List.ofFn fun j => ⁅u j, v j⁆).prod := by
    rw [surfaceRelator_eq, map_list_prod, map_list_prod, List.map_ofFn, List.map_ofFn]
    simp [u, v, Function.comp_def, map_commutatorElement]
  rw [moritaQuotient_congr Θ (D' := fun i => ⁅(List.ofFn fun j => ⁅u j, v j⁆).prod, y i⁆)
    (fun i => ?_) (fun i => ?_)]
  · refine moritaQuotient_twist Θ W hW u v y (fun p j => ?_) (fun p j => ?_) fun p i => ?_
    · rw [toAdd_weightSum_single]
      rfl
    · rw [toAdd_weightSum_single]
      rfl
    · have hy : cl (y i) = (Mg * (F * Fᵀ) * Mi) *ᵥ Pi.single i 1 := by
        simp only [y, cl_apply, cl_firstProjection, cl_of, ← Matrix.mulVec_mulVec, hMg, hMi, hF]
      have key : -(Mg * F * omegaMatrix n * (Mg * F)ᵀ * omegaMatrix (n + m)) =
          Mg * (F * Fᵀ) * Mi := by
        have e : (Mg * F)ᵀ * omegaMatrix (n + m) = omegaMatrix n * Fᵀ * Mi := by
          calc (Mg * F)ᵀ * omegaMatrix (n + m)
              = Fᵀ * (Mgᵀ * omegaMatrix (n + m) * (Mg * Mi)) := by
                rw [hinv, Matrix.mul_one, Matrix.transpose_mul, Matrix.mul_assoc]
            _ = omegaMatrix n * Fᵀ * Mi := by
                rw [← Matrix.mul_assoc (Mgᵀ * omegaMatrix (n + m)), hsymp, ← Matrix.mul_assoc,
                  hF, transpose_firstColumns_mul_omegaMatrix]
        have hsq : omegaMatrix n * omegaMatrix n = -1 := by
          simp [omegaMatrix, Matrix.J_squared]
        calc -(Mg * F * omegaMatrix n * (Mg * F)ᵀ * omegaMatrix (n + m))
            = -(Mg * F * (omegaMatrix n * omegaMatrix n) * Fᵀ * Mi) := by
              rw [Matrix.mul_assoc _ (Mg * F)ᵀ, e]
              simp only [Matrix.mul_assoc]
          _ = Mg * (F * Fᵀ) * Mi := by
              rw [hsq]
              simp [Matrix.mul_assoc]
      rw [toAdd_weightSum_single, hy, Matrix.mulVec_single_one, Matrix.col_apply, ← key,
        systemBivector, hWint, homega, homega, Matrix.neg_apply, Matrix.neg_apply, Int.cast_neg,
        ← Matrix.map_apply (f := ((↑) : ℤ → ℚ)), hcast, hcast, hcast, Matrix.transpose_map]
  · exact Subgroup.commutator_mem_commutator (list_prod_mem fun w hw => by
      simp only [List.mem_ofFn] at hw
      obtain ⟨j, rfl⟩ := hw
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))
      (Subgroup.mem_top _)
  · refine (QuotientGroup.eq).1 ?_
    change QuotientGroup.mk' _ _ = QuotientGroup.mk' _ _
    set x := (G : Aut (n + m))⁻¹ (FreeGroup.of i) with hx
    have e : ((G * handleTwist n m * G⁻¹ : wordStabilizer (n + m)) : Aut (n + m))
        (FreeGroup.of i) * (FreeGroup.of i)⁻¹ =
          (G : Aut (n + m)) ((handleTwist n m : Aut (n + m)) x * x⁻¹) := by
      simp [hx, MulAut.mul_apply]
    rw [e, ← hprod]
    simp only [y, ← hx, ← map_commutatorElement]
    have hq := congrArg (QuotientGroup.map _ _ (G : Aut (n + m)).toMonoidHom
      (Group.lowerCentralSeries_le_comap _ 3)) (mk_handleTwist_displacement x).2
    exact hq.symm

end Twist

end FiniteTypeFoundations
