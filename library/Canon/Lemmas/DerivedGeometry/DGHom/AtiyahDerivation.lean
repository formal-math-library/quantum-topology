import Canon.DerivedGeometry.DG.AtiyahClass
import Canon.Lemmas.DerivedGeometry.DGHom.Derivation

/-!
# Contracting the Atiyah class with a map of differentials

A cycle `ξ : Ω → R` of degree `-1` composed with the universal derivation is an odd derivation
`δ` of `R`, and contracting the Atiyah class of a semifree module with `ξ` gives the operator
`d δ + δ d` in the given basis, as cycles and not just up to homotopy.

* `DerivedGeometry.DG.derivationOfCycle ξ`: the derivation.
* `DerivedGeometry.DG.contractAtiyah_homClass`: the comparison.
-/

universe u v

open CategoryTheory DirectSum DerivedGeometry.DGModule DerivedGeometry.Twist

namespace DerivedGeometry.DG

variable {k : Type v} [CommRing k] {R : CommDGAlgCat.{u} k}

theorem universalDerivation_val (a : R.obj.carrier) :
    (universalDerivation R a).1 =
      (derivationSection R).hom.toAlgHom a - (zeroSection R).hom.toAlgHom a :=
  rfl

theorem universalDerivation_mem {n : ℤ} {a : R.obj.carrier} (ha : a ∈ R.obj.deg n) :
    universalDerivation R a ∈ (differentials R).deg n :=
  sub_mem ((derivationSection R).hom.map_mem ha) ((zeroSection R).hom.map_mem ha)

theorem universalDerivation_d (a : R.obj.carrier) :
    universalDerivation R (R.obj.d a) = (differentials R).d (universalDerivation R a) := by
  refine Subtype.ext ?_
  change (derivationSection R).hom.toAlgHom (R.obj.d a) - (zeroSection R).hom.toAlgHom (R.obj.d a) =
    (firstNeighbourhood R).obj.d
      ((derivationSection R).hom.toAlgHom a - (zeroSection R).hom.toAlgHom a)
  rw [(derivationSection R).hom.map_d, (zeroSection R).hom.map_d, map_sub]

/-- The Leibniz rule of the universal derivation. -/
theorem universalDerivation_mul {m : ℤ} {a : R.obj.carrier} (ha : a ∈ R.obj.deg m)
    (b : R.obj.carrier) :
    universalDerivation R (a * b) =
      twistPow R.obj m b • universalDerivation R a + a • universalDerivation R b := by
  let z := (zeroSection R).hom.toAlgHom
  let D := (derivationSection R).hom.toAlgHom
  have hv : D a - z a ∈ (firstNeighbourhood R).obj.deg m := universalDerivation_mem ha
  have h₀ : (augmentation R).hom.toAlgHom (D a - z a) = 0 := (universalDerivation R a).2
  have h := twist_mul_derivationSection b hv h₀
  rw [twist_apply hv, smul_mul_assoc] at h
  have h' : (D a - z a) * D b = z (twistPow R.obj m b) * (D a - z a) := by
    have := congrArg ((m.negOnePow : ℤ) • ·) h
    simpa only [smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul] using this
  refine Subtype.ext ?_
  change D (a * b) - z (a * b) =
    z (twistPow R.obj m b) * (D a - z a) + z a * (D b - z b)
  rw [← h', map_mul, map_mul, sub_mul, mul_sub]
  abel

/-- A cycle of degree `-1` of maps `Ω → R`, composed with the universal derivation. -/
noncomputable def derivationOfCycle
    (ξ : homCycles (differentials R) (DGModule.self R.obj) (-1)) : oddDerivations R.obj :=
  let g : (differentials R).carrier →+ R.obj.carrier := ξ.1
  let f : R.obj.carrier →+ R.obj.carrier := g.comp (universalDerivation R)
  have hsmul : ∀ (r : R.obj.carrier) (w : (differentials R).carrier),
      g (r • w) = twist R.obj r * g w := fun r w => by
    induction r using DirectSum.Decomposition.inductionOn R.obj.deg with
    | zero =>
      rw [zero_smul, map_zero, map_zero, zero_mul]
    | add x y hx hy =>
      rw [add_smul, map_add, map_add, add_mul]
      exact congrArg₂ (· + ·) hx hy
    | @homogeneous e r =>
      refine (ξ.2.1.2 r.2 w).trans ?_
      rw [twist_apply r.2, show (-1 * e).negOnePow = e.negOnePow by
        rw [neg_one_mul, Int.negOnePow_neg], smul_mul_assoc]
      rfl
  have hmul : ∀ a b, f (a * b) = f a * b + twist R.obj a * f b := fun a b => by
    induction a using DirectSum.Decomposition.inductionOn R.obj.deg with
    | zero => simp
    | add x y hx hy => simp only [map_add, add_mul, hx, hy]; abel
    | @homogeneous m a =>
      change g (universalDerivation R (a * b)) = _
      rw [universalDerivation_mul a.2, map_add]
      refine congrArg₂ (fun s t : R.obj.carrier => s + t) ?_ (hsmul _ _)
      refine (hsmul _ _).trans ?_
      have hfa : f a ∈ R.obj.deg (m + -1) := ξ.2.1.1 (universalDerivation_mem a.2)
      rw [mul_eq_twistPow_mul hfa, twist_eq_twistPow, twistPow_twistPow]
      refine congrArg (· * _) ?_
      induction b using DirectSum.Decomposition.inductionOn R.obj.deg with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | @homogeneous e b =>
        rw [twistPow_apply _ b.2, twistPow_apply _ b.2]
        congr 2
        rw [Int.negOnePow_eq_iff]
        exact ⟨e, by ring⟩
  have hconst : ∀ c : k, f (algebraMap k R.obj.carrier c) = 0 := fun c => by
    have h : universalDerivation R (algebraMap k R.obj.carrier c) = 0 := Subtype.ext (by
      rw [universalDerivation_val, AlgHom.commutes, AlgHom.commutes, sub_self]
      rfl)
    change g _ = 0
    rw [h, map_zero]
  ⟨{ toFun := f
     map_add' := map_add f
     map_smul' := fun c a => by
      rw [Algebra.smul_def, hmul, hconst, zero_mul, zero_add,
        twist_apply (SetLike.algebraMap_mem_graded R.obj.deg c), Int.negOnePow_zero, Units.val_one,
        one_smul, RingHom.id_apply, Algebra.smul_def] },
    fun {n a} ha => ξ.2.1.1 (universalDerivation_mem ha), hmul, fun a => by
      change (ξ.1 (universalDerivation R (R.obj.d a)) : R.obj.carrier) = _
      have h := DFunLike.congr_fun (show homD _ _ (-1) ξ.1 = 0 from ξ.2.2) (universalDerivation R a)
      rw [homD_apply, Int.negOnePow_neg, Int.negOnePow_one, Units.val_neg, Units.val_one,
        neg_smul, one_smul, sub_neg_eq_add, AddMonoidHom.zero_apply] at h
      rw [universalDerivation_d]
      exact eq_neg_of_add_eq_zero_right h⟩

theorem derivationOfCycle_apply (ξ : homCycles (differentials R) (DGModule.self R.obj) (-1))
    (a : R.obj.carrier) :
    (derivationOfCycle ξ).1 a = ξ.1 (universalDerivation R a) :=
  rfl

theorem retraction_sub (q : (firstNeighbourhood R).obj.carrier) (a : R.obj.carrier) :
    retraction (q - (zeroSection R).hom.toAlgHom a) = retraction q := by
  refine Subtype.ext ?_
  change q - (zeroSection R).hom.toAlgHom a - (zeroSection R).hom.toAlgHom
      ((augmentation R).hom.toAlgHom (q - (zeroSection R).hom.toAlgHom a)) =
    q - (zeroSection R).hom.toAlgHom ((augmentation R).hom.toAlgHom q)
  rw [map_sub, augmentation_zeroSection_apply, map_sub]
  abel

variable (F : SemifreeModule R.obj)

/-- On a generator the contracted Atiyah class is the derivation applied to the differential. -/
theorem contract_boundaryMap_gen (ξ : homCycles (differentials R) (DGModule.self R.obj) (-1))
    (i : F.basis) :
    (selfTensor F).1 (tensorMap F ξ.1 (boundaryMap F (F.gen i).val)) =
      F.connection (derivationOfCycle ξ) (F.toDGModule.d (F.gen i).val) := by
  let z := (zeroSection R).hom.toAlgHom
  let D := (derivationSection R).hom.toAlgHom
  let δ : F.basis → (F.basis →₀ (firstNeighbourhood R).obj.carrier) :=
    (F.baseChange (derivationSection R).hom).differential
  let y : F.basis →₀ R.obj.carrier := Finsupp.single i 1
  refine Finsupp.ext fun j => ?_
  change (ξ.1 (retraction ((SemifreeModule.extendD (firstNeighbourhood R).obj δ
      (y.mapRange z (map_zero z)) - ((0 : ℤ).negOnePow : ℤ) •
      (SemifreeModule.extendD R.obj F.differential y).mapRange z (map_zero z)) j)) :
        R.obj.carrier) =
    ξ.1 (universalDerivation R ((SemifreeModule.extendD R.obj F.differential y) j))
  have h₁ : y.mapRange z (map_zero z) = Finsupp.single i 1 := by
    rw [Finsupp.mapRange_single, map_one]
  have hd : ∀ S : CommDGAlgCat.{u} k, S.obj.d 1 = 0 := fun S => by
    have := S.obj.d_mul 1 (SetLike.one_mem_graded S.obj.deg)
    rw [one_mul, mul_one, Int.negOnePow_zero, Units.val_one, one_smul, one_mul, left_eq_add] at this
    exact this
  rw [h₁, SemifreeModule.extendD_single, SemifreeModule.extendD_single, hd, hd,
    twist_apply (SetLike.one_mem_graded (firstNeighbourhood R).obj.deg),
    twist_apply (SetLike.one_mem_graded R.obj.deg), Int.negOnePow_zero, Units.val_one, one_smul,
    one_smul, one_smul, Finsupp.single_zero, Finsupp.single_zero, zero_add, zero_add,
    Finsupp.sub_apply, Finsupp.mapRange_apply, retraction_sub]
  simp only [one_smul]
  refine congrArg ξ.1 (Subtype.ext ?_)
  change D (F.differential i j) - z ((augmentation R).hom.toAlgHom (D (F.differential i j))) = _
  rw [augmentation_derivationSection_apply]
  rfl

/-- Contracting the Atiyah class with a cycle is the operator of its derivation. -/
theorem contractAtiyah_homClass (ξ : homCycles (differentials R) (DGModule.self R.obj) (-1)) :
    contractAtiyah F (homClass ξ) = F.chi (derivationOfCycle ξ) := by
  change homClass _ = homClass _
  refine congrArg homClass (Subtype.ext (F.gradedHom_ext ?_ (F.chiMap_mem _).1 fun i => ?_))
  · exact (Subtype.property (_ : homCycles F.toDGModule F.toDGModule (-2))).1
  · exact (contract_boundaryMap_gen F ξ i).trans (F.chiMap_gen (derivationOfCycle ξ) i).symm

end DerivedGeometry.DG
