/-
The pinning of the real split `SL₂` and its positive part.
-/
import Canon.AlgebraicGeometry.Group.Reductive.TitsLift
import Canon.AlgebraicGeometry.Group.Reductive.TotallyPositivePart
import Canon.Lemmas.AlgebraicGroup.SLTwoSplit
import Mathlib.Tactic

/-!
# The real split `SL₂`

The upper triangular pinning of `SL₂` over `ℝ` with the lower unitriangular opposite subgroup;
the real points are the matrices of `SL(2, ℝ)`, the only reduced word of the longest element is
the simple reflection, and the totally positive elements of the torus and of the unipotent group
are computed.
-/

noncomputable section

namespace HopfAlgebra.SLTwo

open Matrix HopfAlgebra HopfAlgebra.SplitReductiveGroup RootPairing
open scoped MatrixGroups

/-- The coordinate ring of `SL₂` over `ℝ`. -/
abbrev RealCoord : Type := Coord ℝ

/-- `SL₂` over `ℝ` as a split group. -/
abbrev slTwo : SplitReductiveGroup ℝ RealCoord (Fin 2) ℤ ℤ := G ℝ

/-- The root datum of `SL₂` is reduced. -/
instance rootDatum_isReduced : rootDatum.IsReduced :=
  ⟨fun i j _ => by fin_cases i <;> fin_cases j <;> simp [rootDatum_root]⟩

/-- The root datum of the split group `SL₂` is reduced. -/
instance slTwo_isReduced : slTwo.rootDatum.IsReduced := rootDatum_isReduced

/-- The upper triangular pinning of `SL₂`. -/
def pinning : slTwo.Pinning where
  base := base
  rootHom _ := upperAlg ℝ
  isRootHom i := by
    have h : (i : Fin 2) = 0 := Finset.mem_singleton.mp i.2
    rw [h]
    exact isRootHom_upper ℝ

/-- The simple root of `SL₂`. -/
def simple : pinning.base.support := ⟨0, Finset.mem_singleton_self 0⟩

/-- The lower unitriangular one-parameter subgroup. -/
def opposite : pinning.base.support → (RealCoord →ₐ[ℝ] Polynomial ℝ) := fun _ => lowerAlg ℝ

/-- The lower unitriangular subgroup is opposite to the pinning. -/
theorem isOpposite : pinning.IsOpposite opposite := fun i => by
  obtain rfl : i = simple := Subtype.ext (Finset.mem_singleton.mp i.2)
  refine ⟨?_, ?_⟩
  · exact isRootHom_lower ℝ
  · exact mul_inv_eq_iff_eq_mul.mp (coroot_rel_upper ℝ (universalUnit ℝ))

/-! ### The real points -/

/-- The real point of a matrix of determinant one. -/
def pt : SL(2, ℝ) →* Points ℝ RealCoord ℝ := toHom ℝ ℝ

/-- The matrix of the point of a matrix is that matrix. -/
theorem ptMat_pt (g : SL(2, ℝ)) : ptMat ℝ (pt g) = g.1 := ptMat_toHom ℝ ℝ g

/-- A matrix is determined by its point. -/
theorem pt_injective : Function.Injective pt := fun a b h =>
  Subtype.ext (by rw [← ptMat_pt, ← ptMat_pt, h])

/-- Every real point of `SL₂` is a matrix of determinant one. -/
theorem pt_surjective : Function.Surjective pt := fun P => by
  have hd : (ptMat ℝ P).det = 1 := by
    have h := congrArg P.val.ofConv (det_M ℝ)
    rwa [AlgHom.map_det, map_one] at h
  exact ⟨⟨ptMat ℝ P, hd⟩, ptMat_injective ℝ (ptMat_pt _)⟩

/-- The matrix `(1 t; 0 1)`. -/
def unitri (t : ℝ) : SL(2, ℝ) := ⟨!![1, t; 0, 1], by simp [det_fin_two]⟩

/-- The matrix `(1 0; t 1)`. -/
def lowerTri (t : ℝ) : SL(2, ℝ) := ⟨!![1, 0; t, 1], by simp [det_fin_two]⟩

/-- The matrix `diag(a, a⁻¹)`. -/
def d2 (a : ℝ) (ha : a ≠ 0) : SL(2, ℝ) :=
  ⟨!![a, 0; 0, a⁻¹], by simp [det_fin_two, ha]⟩

/-- The lift `(0 -1; 1 0)` of the longest element. -/
def weyl : SL(2, ℝ) := ⟨!![0, -1; 1, 0], by simp [det_fin_two]⟩

/-- The entries of `unitri t`. -/
@[simp] theorem coe_unitri (t : ℝ) : (unitri t : Matrix (Fin 2) (Fin 2) ℝ) = !![1, t; 0, 1] := rfl

/-- The entries of `lowerTri t`. -/
@[simp] theorem coe_lowerTri (t : ℝ) :
    (lowerTri t : Matrix (Fin 2) (Fin 2) ℝ) = !![1, 0; t, 1] := rfl

/-- The entries of `d2 a`. -/
@[simp] theorem coe_d2 (a : ℝ) (ha : a ≠ 0) :
    (d2 a ha : Matrix (Fin 2) (Fin 2) ℝ) = !![a, 0; 0, a⁻¹] := rfl

/-- The entries of `weyl`. -/
@[simp] theorem coe_weyl : (weyl : Matrix (Fin 2) (Fin 2) ℝ) = !![0, -1; 1, 0] := rfl

/-- The upper root homomorphism takes the values `unitri t`. -/
theorem rootPoint_upper (t : ℝ) : rootPoint (upperAlg ℝ) t = pt (unitri t) :=
  ptMat_injective ℝ (by rw [ptMat_upper, ptMat_pt]; rfl)

/-- The lower root homomorphism takes the values `lowerTri t`. -/
theorem rootPoint_lower (t : ℝ) : rootPoint (lowerAlg ℝ) t = pt (lowerTri t) :=
  ptMat_injective ℝ (by rw [ptMat_lower, ptMat_pt]; rfl)

/-- The parameters of upper unitriangular matrices add. -/
theorem unitri_mul (a b : ℝ) : unitri a * unitri b = unitri (a + b) :=
  Subtype.ext (by
    rw [Matrix.SpecialLinearGroup.coe_mul]
    simp [Matrix.mul_fin_two, add_comm])

/-- The parameter zero gives the identity. -/
theorem unitri_zero : unitri 0 = 1 :=
  Subtype.ext (by simp [Matrix.one_fin_two])

/-- Specialisation of the torus parameter at `s` and of the variable at `x`. -/
def specialise (s : ℝˣ) (x : ℝ) : Polynomial (AddMonoidAlgebra ℝ ℤ) →ₐ[ℝ] ℝ :=
  Polynomial.aevalTower (AddMonoidAlgebra.lift ℝ ℝ ℤ ((Units.coeHom ℝ).comp (zpowersHom ℝˣ s))) x

/-- The specialisation sends the variable to `x`. -/
theorem specialise_X (s : ℝˣ) (x : ℝ) : specialise s x Polynomial.X = x :=
  Polynomial.aevalTower_X _ _

/-- The specialisation sends a character to that power of `s`. -/
theorem specialise_torus (s : ℝˣ) (x : ℝ) (n : ℤ) :
    specialise s x (universalTorusPoint ℝ ℤ (Multiplicative.ofAdd n)) = ((s ^ n : ℝˣ) : ℝ) := by
  simp [specialise, universalTorusPoint, AddMonoidAlgebra.of_apply, zpowersHom_apply,
    AddMonoidAlgebra.lift_single]
  rw [lift_T]
  simp [zpowersHom_apply]

/-- A map of coefficient algebras takes the point of a parameter to that of its image. -/
theorem pointsMap_rootPoint' {R S : Type} [CommRing R] [Algebra ℝ R] [CommRing S] [Algebra ℝ S]
    (φ : R →ₐ[ℝ] S) (v : RealCoord →ₐ[ℝ] Polynomial ℝ) (q : R) :
    pointsMap ℝ RealCoord φ (rootPoint v q) = rootPoint v (φ q) :=
  ptMat_injective S (by
    rw [ptMat_pointsMap, ptMat_rootPoint, ptMat_rootPoint]
    ext i j
    exact (Polynomial.aeval_algHom_apply φ q _).symm)

/-- A root homomorphism of the positive root has upper unitriangular values. -/
theorem rootPoint_positive (v : RealCoord →ₐ[ℝ] Polynomial ℝ)
    (hv : IsRootHom (slTwo.torus : RealCoord →ₐ[ℝ] AddMonoidAlgebra ℝ ℤ) 2 v) (x : ℝ) :
    ∃ t, rootPoint v x = pt (unitri t) := by
  set P : Fin 2 → Fin 2 → Polynomial ℝ := fun i j => v (gen ℝ i j)
  have hval : ∀ (y : ℝ) i j, ptMat ℝ (rootPoint v y) i j = (P i j).eval y := fun y i j => by
    rw [ptMat_rootPoint]
    simp [P, Polynomial.coe_aeval_eq_eval]
  have h0 : rootPoint v (0 : ℝ) = 1 := by
    have h := congrArg (pointsMap ℝ RealCoord (MvPolynomial.aeval fun _ : Fin 2 => (0 : ℝ))) hv.2.1
    rw [map_mul, pointsMap_rootPoint', pointsMap_rootPoint', pointsMap_rootPoint', map_add,
      MvPolynomial.aeval_X, MvPolynomial.aeval_X, add_zero] at h
    exact mul_eq_left.mp h.symm
  have key : ∀ (s : ℝˣ) (y : ℝ) i j, (P i j).eval ((s : ℝ) ^ 2 * y) =
      ![(s : ℝ), (s : ℝ)⁻¹] i * (P i j).eval y * ![(s : ℝ)⁻¹, (s : ℝ)] j := by
    intro s y i j
    have h := congrArg (pointsMap ℝ RealCoord (specialise s y)) (mul_inv_eq_iff_eq_mul.mp hv.2.2)
    rw [map_mul, map_mul, pointsMap_rootPoint', pointsMap_rootPoint', map_mul, specialise_torus,
      specialise_X] at h
    have h' := congrArg (ptMat ℝ) h
    rw [map_mul, map_mul, ptMat_pointsMap] at h'
    have eT : (ptMat _ (torusPoint (slTwo.torus : RealCoord →ₐ[ℝ] AddMonoidAlgebra ℝ ℤ)
        (universalTorusPoint ℝ ℤ))).map (specialise s y) = !![(s : ℝ), 0; 0, (s : ℝ)⁻¹] := by
      rw [show (slTwo.torus : RealCoord →ₐ[ℝ] AddMonoidAlgebra ℝ ℤ) = torusAlg ℝ from rfl,
        ptMat_torus]
      ext a b
      fin_cases a <;> fin_cases b <;> simp [specialise_torus, ← ofAdd_neg]
    rw [eT] at h'
    have e00 := congrFun (congrFun h' 0) 0
    have e01 := congrFun (congrFun h' 0) 1
    have e10 := congrFun (congrFun h' 1) 0
    have e11 := congrFun (congrFun h' 1) 1
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hval,
      Units.val_pow_eq_pow_val, zpow_ofNat,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, zero_mul, mul_zero, add_zero, zero_add] at e00 e01 e10 e11
    have hs := s.ne_zero
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
    · rw [e00]; field_simp
    · rw [e01]; field_simp
    · rw [e10]; field_simp
    · rw [e11]; field_simp
  have hdiag : ∀ i, (P i i).eval x = 1 := by
    intro i
    have hq : (P i i).comp (Polynomial.X ^ 2 * Polynomial.C x) - Polynomial.C ((P i i).eval x) =
        0 := by
      refine Polynomial.eq_zero_of_infinite_isRoot _
        ((Set.Ioi_infinite (0 : ℝ)).mono fun s hs => ?_)
      have h := key (Units.mk0 s (Set.mem_Ioi.mp hs).ne') x i i
      have hs' := (Set.mem_Ioi.mp hs).ne'
      fin_cases i <;> simp [mul_comm x] at h ⊢ <;>
        rw [h] <;> field_simp <;> ring
    have h := congrArg (Polynomial.eval 0) hq
    simp at h
    rw [sub_eq_zero] at h
    rw [← h, ← hval, h0, map_one]
    simp
  have hlow : (P 1 0).eval x = 0 := by
    have hq : (P 1 0).comp (Polynomial.X ^ 2 * Polynomial.C x) * Polynomial.X ^ 2 -
        Polynomial.C ((P 1 0).eval x) = 0 := by
      refine Polynomial.eq_zero_of_infinite_isRoot _
        ((Set.Ioi_infinite (0 : ℝ)).mono fun s hs => ?_)
      have h := key (Units.mk0 s (Set.mem_Ioi.mp hs).ne') x 1 0
      have hs' := (Set.mem_Ioi.mp hs).ne'
      simp [mul_comm x] at h ⊢
      rw [h]
      field_simp
      ring
    have h := congrArg (Polynomial.eval 0) hq
    simpa using h
  refine ⟨(P 0 1).eval x, ptMat_injective ℝ ?_⟩
  rw [ptMat_pt]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hval, hdiag, hlow]


/-- The closure of the root subgroups of the positive root is the group of the `(1 t; 0 1)`. -/
theorem mem_closure_positiveRoot_iff (P : Points ℝ RealCoord ℝ) :
    P ∈ Subgroup.closure {g | ∃ i, pinning.base.IsPos i ∧ ∃ v : RealCoord →ₐ[ℝ] Polynomial ℝ,
      IsRootHom (slTwo.torus : RealCoord →ₐ[ℝ] AddMonoidAlgebra ℝ ℤ) (slTwo.rootDatum.root i) v ∧
        ∃ t : ℝ, g = rootPoint v t} ↔ ∃ t, P = pt (unitri t) := by
  constructor
  · intro hP
    induction hP using Subgroup.closure_induction with
    | mem g hg =>
      obtain ⟨i, hi, v, hv, x, rfl⟩ := hg
      obtain rfl : i = 0 := (base_isPos_iff i).mp hi
      exact rootPoint_positive v hv x
    | one => exact ⟨0, by rw [unitri_zero, map_one]⟩
    | mul g h _ _ hg hh =>
      obtain ⟨a, rfl⟩ := hg
      obtain ⟨b, rfl⟩ := hh
      exact ⟨a + b, by rw [← map_mul, unitri_mul]⟩
    | inv g _ hg =>
      obtain ⟨a, rfl⟩ := hg
      exact ⟨-a, inv_eq_of_mul_eq_one_right (by
        rw [← map_mul, unitri_mul, add_neg_cancel, unitri_zero, map_one])⟩
  · rintro ⟨t, rfl⟩
    exact Subgroup.subset_closure ⟨0, base_isPos_zero, upperAlg ℝ,
      isRootHom_upper ℝ, t, (rootPoint_upper t).symm⟩


/-- The first column of a matrix. -/
def firstCol (a : SL(2, ℝ)) : Fin 2 → ℝ := fun i => (a : Matrix (Fin 2) (Fin 2) ℝ) i 0

/-- The determinant of two vectors of the plane. -/
def det2 (v w : Fin 2 → ℝ) : ℝ := v 0 * w 1 - v 1 * w 0

/-- The only reduced word of the longest element of `SL₂` is the simple reflection. -/
theorem isReducedWord_iff (w : List pinning.base.support) :
    pinning.base.IsReducedWordOfLongest (w.map Subtype.val) ↔ w = [simple] := by
  have hcard : Nat.card {i // pinning.base.IsPos i} = 1 := by
    show Nat.card {i // base.IsPos i} = 1
    rw [Nat.card_congr (Equiv.subtypeEquivRight base_isPos_iff), Nat.card_eq_fintype_card]
    rfl
  constructor
  · rintro ⟨-, -, hl⟩
    rw [hcard, List.length_map, List.length_eq_one_iff] at hl
    obtain ⟨a, rfl⟩ := hl
    rw [show a = simple from Subtype.ext (Finset.mem_singleton.mp a.2)]
  · rintro rfl
    refine ⟨fun i hi => ?_, fun i hi => ?_, by rw [hcard]; rfl⟩
    · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hi
      rw [hi]
      exact simple.2
    · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      change ¬ base.IsPos _
      have hi0 : i = 0 := (base_isPos_iff i).mp hi
      rw [base_isPos_iff, hi0]
      simp [weylGroup.ofIdx, Equiv.reflection_indexEquiv, Equiv.indexHom_apply,
        MonoidHom.domRestrict_apply, simple]
      decide

/-- `H(ℝ>0)` of `SL₂`: the `diag(a, a⁻¹)` with `a > 0`. -/
theorem mem_positiveTorus_iff (P : Points ℝ RealCoord ℝ) :
    P ∈ slTwo.positiveTorus ↔ ∃ (a : ℝ) (ha : 0 < a), P = pt (d2 a ha.ne') := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨t (Multiplicative.ofAdd 1), ht _, ptMat_injective ℝ ?_⟩
    rw [ptMat_pt]
    show ptMat ℝ (torusPoint (torusAlg ℝ) t) = _
    rw [ptMat_torus]
    have hinv : t (Multiplicative.ofAdd (-1)) = (t (Multiplicative.ofAdd 1))⁻¹ := by
      refine eq_inv_of_mul_eq_one_left ?_
      rw [← map_mul, ← ofAdd_add, neg_add_cancel, ofAdd_zero, map_one]
    simp [hinv]
  · rintro ⟨a, ha, rfl⟩
    refine ⟨(Units.coeHom ℝ).comp (zpowersHom ℝˣ (Units.mk0 a ha.ne')), fun χ => ?_,
      ptMat_injective ℝ ?_⟩
    · simpa [zpowersHom_apply] using zpow_pos ha χ.toAdd
    · rw [ptMat_pt]
      show _ = ptMat ℝ (torusPoint (torusAlg ℝ) _)
      rw [ptMat_torus]
      simp [zpowersHom_apply]

/-- `U⁺(ℝ>0)` of `SL₂`: the `(1 t; 0 1)` with `t > 0`. -/
theorem mem_positiveUnipotent_iff (P : Points ℝ RealCoord ℝ) :
    P ∈ pinning.positiveUnipotent ↔ ∃ t, 0 < t ∧ P = pt (unitri t) := by
  constructor
  · rintro ⟨l, hl, hpos, rfl⟩
    have h : l.map Prod.fst = [simple] := (isReducedWord_iff _).mp (by rwa [List.map_map])
    obtain ⟨a, rfl⟩ : ∃ a, l = [a] := List.length_eq_one_iff.mp (by
      simpa using congrArg List.length h)
    exact ⟨a.2, hpos a (List.mem_singleton_self a), by
      rw [List.map_singleton, List.prod_singleton, ← rootPoint_upper]; rfl⟩
  · rintro ⟨t, ht, rfl⟩
    refine ⟨[(simple, t)], ?_, by simpa using ht, ?_⟩
    · exact (isReducedWord_iff [simple]).2 rfl
    · rw [List.map_singleton, List.prod_singleton, ← rootPoint_upper]; rfl

end HopfAlgebra.SLTwo
