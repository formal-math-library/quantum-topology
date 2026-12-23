/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.ConjugationTwisting.RepresentationClass
import Canon.Lemmas.KTheory.EquivariantTrace
import Canon.Lemmas.KTheory.FHT.RepresentationClass
import Canon.Lemmas.KTheory.PauliTwisting
import Canon.Lemmas.KTheory.ScalarTwisting
import Canon.Lemmas.KTheory.UnitClass
import Canon.Lemmas.FurtherNotions.RepresentationClass.PointClass

/-!
# Tests for `Canon.KTheory.ConjugationTwisting.RepresentationClass`

The twisted group of a point is the Grothendieck group of the twisted representations: these are the
representations of the extension that have a class, each has only one, the classes are additive,
determined by the character and generate the group.  Without a twisting the class of a
representation is its value in the representation ring.

A bundle of matrix algebras has the class of its section one, and the Pauli matrices leave no
twisted representation of dimension one.
-/

noncomputable section

namespace KTheory.RepresentationClassTests

open CompactOperatorBundle

section general

variable {G Y H Q : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] [Unique Y] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] [TopologicalSpace Q] [MulAction G Q]
  {σ : CompactOperatorBundle G Y H Q} {p : Q} {k : ℕ}
  {V : σ.FrameExtension p →* Matrix (Fin k) (Fin k) ℂ} {c : σ.twistedK}

/-- A homomorphism that has a class is a twisted representation: the pairs `(1, a)` of the
extension act on it as the scalars `a`. -/
theorem eq_smul_one_of_isRepresentationClass (h : σ.IsRepresentationClass p V c)
    {z : σ.FrameExtension p} (hz : σ.frameHom p z = 1) {a : ℂ}
    (ha : σ.frameRep p z = a • (1 : H →L[ℂ] H)) : V z = a • 1 := by
  obtain ⟨e, T, -, -, hT, -, hV⟩ := h
  refine Matrix.toLin'.injective (LinearMap.ext fun v => hT (funext fun i => ?_))
  rw [Matrix.toLin'_apply, hV, hz, map_one, Finset.sum_eq_single i
    (fun j _ hj => by rw [Matrix.one_apply_ne hj.symm, zero_smul])
    (fun hi => absurd (Finset.mem_univ i) hi), Matrix.one_apply_eq, one_smul, ha]
  simp

variable [T2Space G]

/-- **The twisted representations are the representations with a class**: a representation of the
extension has exactly one class if it is continuous and the scalars act on it as scalars, and none
otherwise. -/
theorem existsUnique_isRepresentationClass_iff :
    (∃! c, σ.IsRepresentationClass p V c) ↔ Continuous V ∧
      ∀ z (a : ℂ), σ.frameHom p z = 1 → σ.frameRep p z = a • (1 : H →L[ℂ] H) → V z = a • 1 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨c, h, -⟩ := h
    exact ⟨(FurtherNotions.RepresentationClass.continuous_and_isTwisted h).1, fun z a hz ha =>
      eq_smul_one_of_isRepresentationClass h hz ha⟩
  · exact FurtherNotions.RepresentationClass.existsUnique_isRepresentationClass_iff.2
      ⟨h.1, fun z hz => h.2 z _ hz (σ.frameRep_eq_frameScalar_smul_one p hz)⟩

variable {l : ℕ} {W : σ.FrameExtension p →* Matrix (Fin l) (Fin l) ℂ} {c' : σ.twistedK}

/-- **Two twisted representations have the same class if and only if they have the same
character.** -/
theorem isRepresentationClass_eq_iff (hV : σ.IsRepresentationClass p V c)
    (hW : σ.IsRepresentationClass p W c') : c = c' ↔ ∀ z, (V z).trace = (W z).trace := by
  have hVt := FurtherNotions.RepresentationClass.continuous_and_isTwisted hV
  have hWt := FurtherNotions.RepresentationClass.continuous_and_isTwisted hW
  have hV := (FurtherNotions.RepresentationClass.isRepresentationClass_iff_twistedKEquivClasses
    hVt.1 hVt.2).1 hV
  have hW := (FurtherNotions.RepresentationClass.isRepresentationClass_iff_twistedKEquivClasses
    hWt.1 hWt.2).1 hW
  rw [← (FurtherNotions.RepresentationClass.twistedKEquivClasses σ p).injective.eq_iff, Subtype.ext_iff,
    hV, hW]
  refine ⟨fun h z => ?_, fun h => equivariantK0.eq_of_character_eq fun z => ?_⟩
  · have h := congrArg (equivariantK0.character z) h
    rwa [equivariantK0.character_of_ofRep, equivariantK0.character_of_ofRep] at h
  · rw [equivariantK0.character_of_ofRep, equivariantK0.character_of_ofRep, h]

/-- **The class of a direct sum is the sum of the classes.** -/
theorem isRepresentationClass_add {U : σ.FrameExtension p →* Matrix (Fin (k + l)) (Fin (k + l)) ℂ}
    (hV : σ.IsRepresentationClass p V c) (hW : σ.IsRepresentationClass p W c')
    (hU : ∀ z, U z = (Matrix.fromBlocks (V z) 0 0 (W z)).reindex finSumFinEquiv finSumFinEquiv) :
    σ.IsRepresentationClass p U (c + c') := by
  have hVt := FurtherNotions.RepresentationClass.continuous_and_isTwisted hV
  have hWt := FurtherNotions.RepresentationClass.continuous_and_isTwisted hW
  have hV := (FurtherNotions.RepresentationClass.isRepresentationClass_iff_twistedKEquivClasses
    hVt.1 hVt.2).1 hV
  have hW := (FurtherNotions.RepresentationClass.isRepresentationClass_iff_twistedKEquivClasses
    hWt.1 hWt.2).1 hW
  have hUc : Continuous U := by
    rw [show (U : σ.FrameExtension p → _) = _ from funext hU]
    exact (hVt.1.matrix_fromBlocks continuous_const continuous_const hWt.1).matrix_reindex _ _
  refine (FurtherNotions.RepresentationClass.isRepresentationClass_iff_twistedKEquivClasses
    hUc fun z hz => ?_).2 ?_
  · have h : Matrix.fromBlocks (V z) 0 0 (W z) = σ.frameScalar p z • 1 := by
      rw [hVt.2 z hz, hWt.2 z hz, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, smul_zero,
        smul_zero]
    rw [hU, h, Matrix.reindex_apply]
    exact congrArg (fun A : Matrix (Fin (k + l)) (Fin (k + l)) ℂ => σ.frameScalar p z • A)
      (Matrix.submatrix_one_equiv _)
  · rw [map_add, AddSubgroup.coe_add, hV, hW]
    refine equivariantK0.eq_of_character_eq fun z => ?_
    rw [map_add, equivariantK0.character_of_ofRep, equivariantK0.character_of_ofRep,
      equivariantK0.character_of_ofRep, hU]
    exact ((Fintype.sum_equiv finSumFinEquiv.symm _
      (Matrix.fromBlocks (V z) 0 0 (W z)).diag fun _ => rfl).trans (Fintype.sum_sum_type _)).symm

/-- **The classes of the twisted representations generate the twisted group.** -/
theorem closure_isRepresentationClass : AddSubgroup.closure {c : σ.twistedK |
    ∃ (k : ℕ) (V : σ.FrameExtension p →* Matrix (Fin k) (Fin k) ℂ),
      σ.IsRepresentationClass p V c} = ⊤ := by
  let Φ := FurtherNotions.RepresentationClass.twistedKEquivClasses σ p
  refine top_unique fun c _ => ?_
  rw [← Φ.symm_apply_apply c]
  obtain ⟨x, hx⟩ := Φ c
  induction hx using AddSubgroup.closure_induction with
  | mem x h =>
    obtain ⟨k, V, hV, ht, rfl⟩ := h
    refine AddSubgroup.subset_closure ⟨k, V,
      (FurtherNotions.RepresentationClass.isRepresentationClass_iff_twistedKEquivClasses hV ht).2 ?_⟩
    exact (congrArg Subtype.val (Φ.apply_symm_apply _)).trans
      (idemClass_matrix (EquivariantIdempotent.ofRep 1 V hV))
  | zero => exact (map_zero Φ.symm).symm ▸ zero_mem _
  | add x y hx hy h h' => exact (map_add Φ.symm ⟨x, hx⟩ ⟨y, hy⟩).symm ▸ add_mem h h'
  | neg x hx h => exact (map_neg Φ.symm ⟨x, hx⟩).symm ▸ neg_mem h

end general

/-- **Example.**  For a bundle of matrix algebras the operators of the extension form a twisted
representation, and its class is that of the section `1`. -/
theorem isRepresentationClass_frameRep {G Y Q : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
    [Unique Y] [TopologicalSpace Q] [MulAction G Q] {k : ℕ} [NeZero k]
    (σ : CompactOperatorBundle G Y (EuclideanSpace ℂ (Fin k)) Q) (p : Q) (h : σ.IsSection 1) :
    σ.IsRepresentationClass p
      ((Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℂ)).symm.toMulEquiv.toMonoidHom.comp
        (σ.frameRep p))
      ⟨σ.oneClass h, of_idempotentOfSection_mem_twistedK _ _ _ _⟩ := by
  have hs : Subsingleton (Fin 1) := inferInstance
  refine ⟨σ.oneIdempotent h, LinearMap.pi fun _ => (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap,
    fun i j => ?_, rfl, fun v w hvw => ?_, ?_, fun z v i => ?_⟩
  · rfl
  · exact (WithLp.toLp_injective 2) (congrFun hvw (0 : Fin 1))
  · refine (Set.range_eq_univ.2 fun x => ⟨WithLp.ofLp (x (0 : Fin 1)), funext fun i => ?_⟩).trans
      (Set.range_eq_univ.2 fun x => ⟨x, funext fun i => ?_⟩).symm
    · exact congrArg x (hs.elim 0 i)
    · exact Fintype.sum_eq_single (f := fun j => (((σ.oneIdempotent h).matrix i j).snd.1 p (x j)))
        i fun j hj => absurd (hs.elim j i) hj
  · refine (?_ : _ = _).trans (Fintype.sum_eq_single i fun j hj => absurd (hs.elim j i) hj).symm
    refine .trans ?_ (congrArg (· • σ.frameRep p z (WithLp.toLp 2 v)) (Matrix.one_apply_eq i)).symm
    rw [one_smul]
    refine (Matrix.toEuclideanCLM_toLp _ v).symm.trans ?_
    exact congrArg (fun A => A (WithLp.toLp 2 v))
      ((Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℂ)).apply_symm_apply (σ.frameRep p z))

/-- **At an untwisted point the class of `V` is `V`**: for a twisting by `ℂ` the extension consists
of the pairs `(g, a)` with `a` of absolute value one, and the trace of `V` at such a pair is the
product of `a` with the character at `g` of the value of the class at the point. -/
theorem trace_eq_mul_character_restrictPoint {G Y Q : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [TopologicalSpace Y] [MulAction G Y]
    [ContinuousSMul G Y] [Unique Y] [TopologicalSpace Q] [MulAction G Q]
    {σ : CompactOperatorBundle G Y ℂ Q} {p : Q} {k : ℕ}
    {V : σ.FrameExtension p →* Matrix (Fin k) (Fin k) ℂ} {c : σ.twistedK}
    (h : σ.IsRepresentationClass p V c) (z : σ.FrameExtension p) :
    (V z).trace = σ.frameRep p z 1 * equivariantK0.character (σ.frameHom p z)
      (σ.restrictPoint p (fun _ => Subsingleton.elim _ _) c.1) := by
  obtain ⟨e, T, he, hc, hT, hr, hV⟩ := h
  let A : Matrix (Fin e.rank) (Fin e.rank) ℂ := e.matrix.map (σ.valueAt p)
  have hA : ∀ i j, A i j = (e.matrix i j).snd.1 p 1 := fun i j => by
    refine (σ.valueAt_apply p (e.matrix i j)).trans ?_
    rw [he, zero_add]
  have hAA : A * A = A := by rw [← Matrix.map_mul, e.isIdempotentElem.eq]
  have hop : ∀ x : Fin e.rank → ℂ, matrixOperator p e.matrix x = A.mulVec x := fun x =>
    funext fun i => by
      rw [matrixOperator_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [operatorAt_apply, he, map_zero, zero_add, clm_apply_eq_mul]
      exact congrArg (· * x j) (hA i j).symm
  rw [matrixOperator_idempotent e p he] at hr
  obtain ⟨S, hS⟩ := exists_coordinates (matrixOperator p e.matrix) T hT hr
  let B := LinearMap.toMatrix' T
  let C := LinearMap.toMatrix' (S : (Fin e.rank → ℂ) →ₗ[ℂ] Fin k → ℂ)
  have hST : ∀ w, S (T w) = w := fun w => hT (by
    obtain ⟨x, hx⟩ : T w ∈ Set.range (matrixOperator p e.matrix) := hr ▸ ⟨w, rfl⟩
    rw [hS, ← hx, hop, hop, Matrix.mulVec_mulVec, hAA])
  have hBC : B * C = A := by
    refine Matrix.toLin'.injective (LinearMap.ext fun x => ?_)
    rw [← LinearMap.toMatrix'_comp, Matrix.toLin'_toMatrix', Matrix.toLin'_apply, ← hop, ← hS]
    rfl
  have hCB : C * B = 1 := by
    rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]
    exact congrArg _ (LinearMap.ext hST)
  have hB : σ.frameRep p z 1 • (e.rep (σ.frameHom p z) * B) = B * V z := by
    refine Matrix.toLin'.injective (LinearMap.ext fun w => funext fun i => ?_)
    have h : T ((V z).mulVec w) i =
        σ.frameRep p z 1 * (e.rep (σ.frameHom p z)).mulVec (T w) i := by
      rw [hV z w i, Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [clm_apply_eq_mul (σ.frameRep p z) (T w j), smul_eq_mul, mul_left_comm]
    rw [map_smul, Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix']
    exact h.symm
  have hc' : equivariantK0.character (σ.frameHom p z) (σ.restrictPoint p
      (fun _ => Subsingleton.elim _ _) c.1) = (e.rep (σ.frameHom p z) * A).trace :=
    (congrArg _ ((congrArg _ hc).trans (equivariantK0.map_of _ _ e))).trans
      (equivariantK0.character_of _ _)
  rw [hc', ← hBC, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← smul_eq_mul, ← Matrix.trace_smul,
    ← Matrix.mul_smul, hB, ← Matrix.mul_assoc, hCB, Matrix.one_mul]

/-- Two operators of the four-group anticommute. -/
theorem pauli_anticommute :
    (pauliProjectiveRep.1 (-1, 1)).1 * (pauliProjectiveRep.1 (1, -1)).1 =
      -((pauliProjectiveRep.1 (1, -1)).1 * (pauliProjectiveRep.1 (-1, 1)).1) := by
  change Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) _ *
    Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) _ =
      -(Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) _ *
        Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) _)
  rw [← map_mul, ← map_mul, ← map_neg]
  congr 1
  simp only [signPower_one, signPower_neg_one, Matrix.one_mul, Matrix.mul_one,
    pauliZ_mul_pauliX, neg_neg]

/-- **Non-example.**  The twisting of the four-group by the Pauli matrices has no twisted
representation of dimension one: two elements of the extension anticommute. -/
theorem not_isRepresentationClass_pauli {Y : Type*} [TopologicalSpace Y]
    [MulAction (ℤˣ × ℤˣ) Y] [ContinuousSMul (ℤˣ × ℤˣ) Y] [Unique Y]
    (p : pauliProjectiveRep.Frames Y)
    (V : (pauliTwisting Y).FrameExtension p →* Matrix (Fin 1) (Fin 1) ℂ)
    (c : (pauliTwisting Y).twistedK) : ¬ (pauliTwisting Y).IsRepresentationClass p V c := fun h => by
  let σ := pauliTwisting Y
  obtain ⟨w, hw⟩ := pauliProjectiveRep.exists_star_mul_mul_eq_smul
    pauliProjectiveRep.continuous_conj_of_discreteTopology p
  have hfix : ∀ g : ℤˣ × ℤˣ, g • σ.proj p = σ.proj p := fun _ => Subsingleton.elim _ _
  obtain ⟨a, ha⟩ := σ.surjective_frameHom p hfix (-1, 1)
  obtain ⟨b, hb⟩ := σ.surjective_frameHom p hfix (1, -1)
  obtain ⟨x, hx⟩ := hw _ _ (σ.frameHom_smul p a)
  obtain ⟨y, hy⟩ := hw _ _ (σ.frameHom_smul p b)
  rw [ha] at hx
  rw [hb] at hy
  have hw' : w.1 * star w.1 = 1 := Unitary.mul_star_self_of_mem w.2
  have hmul : ∀ A B : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      star w.1 * A * w.1 * (star w.1 * B * w.1) = star w.1 * (A * B) * w.1 := fun A B => by
    simp only [mul_assoc]
    rw [← mul_assoc w.1 (star w.1), hw', one_mul]
  have hu : ∀ (u v : unitary (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) (t : ℂ),
      star w.1 * u.1 * w.1 = t • v.1 → t ≠ 0 := fun u v t h ht => by
    have h' := (star w * u * w).2.1
    rw [show (star w * u * w).1 = 0 from h.trans (ht ▸ zero_smul ℂ v.1), mul_zero] at h'
    exact zero_ne_one h'
  have hab : σ.frameRep p (a * b) = (-1 : ℂ) • σ.frameRep p (b * a) := by
    have h₁ := (hmul _ _).trans (congrArg (star w.1 * · * w.1) pauli_anticommute)
    rw [mul_neg, neg_mul, ← hmul, hx, hy, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm y x,
      ← smul_neg] at h₁
    rw [map_mul, map_mul, neg_one_smul]
    exact smul_right_injective _ (mul_ne_zero (hu _ _ _ hx) (hu _ _ _ hy)) h₁
  have hV : V (a * b) = V (b * a) := by
    rw [map_mul, map_mul]
    ext i j
    simp [Matrix.mul_apply, Subsingleton.elim i 0, Subsingleton.elim j 0, mul_comm]
  have hk := eq_smul_one_of_isRepresentationClass h (z := a * b * (b * a)⁻¹) (a := -1)
    (by rw [map_mul, map_inv, map_mul, map_mul, mul_comm (σ.frameHom p b), mul_inv_cancel])
    (by rw [map_mul, hab, smul_mul_assoc, ← map_mul, mul_inv_cancel, map_one])
  rw [map_mul, hV, ← map_mul, mul_inv_cancel, map_one] at hk
  have h1 := congrFun (congrFun hk 0) 0
  norm_num at h1

end KTheory.RepresentationClassTests

end
