import Canon.DerivedGeometry.DG.GroundAlgebra
import Canon.DerivedGeometry.DG.ModuleTensor

/-!
# Tests of the tensor product with a semifree dg module

Tensoring a semifree module with the algebra gives the module back, differential and degrees
included.  Tensoring with a free module on one generator of degree zero gives the other factor.
On the cone of the identity of the ground ring the differential sends a generator to the other.
-/

namespace DerivedGeometry.ModuleTensorSanity

open CategoryTheory DirectSum DGModule Twist

variable {k : Type} [CommRing k] {R : CommDGAlgCat.{0} k}

/-- The differential of `R ⊗_R F` is that of `F`. -/
theorem self_tensor_d (F : SemifreeModule R.obj) (x : F.basis →₀ R.obj.carrier) :
    ((DGModule.self R.obj).tensorSemifree F).d x = F.toDGModule.d x := by
  let L : (F.basis →₀ R.obj.carrier) →+ (F.basis →₀ R.obj.carrier) :=
    (DGModule.self R.obj).tensorDiff F
  show L x = SemifreeModule.extendD R.obj F.differential x
  induction x using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | single i c =>
    induction c using DirectSum.Decomposition.inductionOn R.obj.deg with
    | zero => simp
    | add a b ha hb => rw [Finsupp.single_add, map_add, map_add, ha, hb]
    | @homogeneous m c =>
      refine (tensorDiff_single (N := DGModule.self R.obj) i c.2).trans ?_
      rw [SemifreeModule.extendD_single, twist_apply c.2]
      refine congrArg₂ (· + ·) rfl (Finsupp.ext fun j => ?_)
      show (m.negOnePow : ℤ) • (twistPow R.obj m (F.differential i j) * c) =
        ((m.negOnePow : ℤ) • (c : R.obj.carrier)) * F.differential i j
      rw [← mul_eq_twistPow_mul c.2, smul_mul_assoc]

/-- The elements of degree `n` of `R ⊗_R F` are those of `F`. -/
theorem self_tensor_deg (F : SemifreeModule R.obj) (n : ℤ) (x : F.basis →₀ R.obj.carrier) :
    x ∈ ((DGModule.self R.obj).tensorSemifree F).deg n ↔ x ∈ F.toDGModule.deg n :=
  Iff.rfl

/-- Tensoring with the free module on one generator of degree zero does nothing to the
differential. -/
theorem tensor_unit_d (N : DGModule R.obj) {n : ℤ} {c : N.carrier} (hc : c ∈ N.deg n) :
    (N.tensorSemifree (SemifreeModule.unit R.obj)).d (Finsupp.single PUnit.unit c) =
      Finsupp.single PUnit.unit (N.d c) := by
  refine (tensorDiff_single (F := SemifreeModule.unit R.obj) PUnit.unit hc).trans ?_
  exact (congrArg (Finsupp.single PUnit.unit (N.d c) + ·)
    ((congrArg ((n.negOnePow : ℤ) • ·) (map_zero _)).trans (smul_zero _))).trans (add_zero _)

/-- Tensoring with the free module on one generator of degree zero does nothing to the
degrees. -/
theorem tensor_unit_deg (N : DGModule R.obj) (n : ℤ) (c : N.carrier) :
    (show (SemifreeModule.unit R.obj).basis →₀ N.carrier from Finsupp.single PUnit.unit c) ∈
      (N.tensorSemifree (SemifreeModule.unit R.obj)).deg n ↔ c ∈ N.deg n := by
  refine ⟨fun h => ?_, fun h => tensor_single_mem h (add_zero n)⟩
  have h' := h PUnit.unit
  erw [Finsupp.single_eq_same] at h'
  simpa using h'

/-- The differential of the cone of the identity. -/
noncomputable def coneD (i : Fin 2) : Fin 2 →₀ ℤ :=
  if i = 1 then Finsupp.single 0 1 else 0

/-- The cone of the identity: a generator of degree one whose differential is the generator of
degree zero. -/
noncomputable def cone : SemifreeModule (groundAlgebra ℤ).obj where
  basis := Fin 2
  degree i := i.val
  rank i := i.val
  differential := coneD
  differential_mem i j := by
    show coneD i j ∈ groundDeg ℤ ((i.val : ℤ) - 1 - j.val)
    fin_cases i <;> fin_cases j <;> simp [groundDeg, coneD]
  rank_lt i j h := by
    change coneD i j ≠ 0 at h
    revert h
    fin_cases i <;> fin_cases j <;> simp [coneD]
  differential_sq := by
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · rw [show coneD 0 = 0 from if_neg (by decide)]
      exact map_zero _
    · rw [show coneD 1 = Finsupp.single 0 1 from if_pos rfl]
      refine (SemifreeModule.extendD_single _ _ _).trans ?_
      rw [show coneD 0 = 0 from if_neg (by decide)]
      exact (congrArg₂ (· + ·) (Finsupp.single_zero _) (smul_zero _)).trans (add_zero _)

/-- In the cone tensored with the ground ring the generator of degree one bounds the other. -/
theorem cone_tensor_d :
    ((DGModule.self (groundAlgebra ℤ).obj).tensorSemifree cone).d
      (Finsupp.single (1 : Fin 2) (1 : ℤ)) = Finsupp.single (0 : Fin 2) (1 : ℤ) := by
  refine (self_tensor_d cone _).trans ((SemifreeModule.extendD_single _ _ _).trans ?_)
  rw [twist_apply (SetLike.one_mem_graded (groundAlgebra ℤ).obj.deg)]
  simp [cone, coneD]
  exact (zero_add _).trans (one_smul _ _)

/-- The class of the identity goes to the class of the identity. -/
theorem tensorHom_homId (N : DGModule R.obj) (F : SemifreeModule R.obj) :
    tensorHom F 0 (homId N) = homId (N.tensorSemifree F) :=
  congrArg homClass (Subtype.ext (AddMonoidHom.ext fun _ => Finsupp.ext fun _ => rfl))

end DerivedGeometry.ModuleTensorSanity
