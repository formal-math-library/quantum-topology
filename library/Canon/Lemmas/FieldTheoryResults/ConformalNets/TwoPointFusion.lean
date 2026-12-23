/-
Fusions of the two-point defect and of the line with the line.
-/
import Canon.ConformalNet.Fusion
import Canon.Lemmas.ConformalNet.LineTensor
import Canon.Lemmas.VonNeumann.ConnesFusion.Functoriality

/-!
# Fusions with the line over the trivial net

Over scalars a bimodule fused with `ℂ` is itself. So the identity defect of the trivial net fused
with itself is itself, and the constant defect `ℂ²` fused with it is `ℂ²`. These are small
examples for fusions of defects, of sectors and of their morphisms.

## Main definitions

* `FieldTheoryResults.ConformalNets.LineFusion.lineRight`: the fusion over scalars of a bimodule with `ℂ`.
* `FieldTheoryResults.ConformalNets.LineFusion.lineFusion`,
  `FieldTheoryResults.ConformalNets.LineFusion.twoPointFusion`: the two fusions.
-/

open VonNeumannAlgebra VonNeumannAlgebra.ScalarBimodule
open scoped InnerProductSpace

noncomputable section

namespace FieldTheoryResults.ConformalNets.LineFusion

open ConformalNet ConformalNet.LineTensor ConformalNet.ZeroDefect ConformalNet.TensorUnit

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : VonNeumannAlgebra H} {X : Bimodule M scalar}

/-- The inner product of two bounded vectors over scalars is that of their values at `1`. -/
theorem apply_one_innerN (ξ ξ' : standard.boundedVectors X) :
    ((StandardForm.innerN ξ ξ' : scalar.toStarSubalgebra) : ℂ →L[ℂ] ℂ) 1 =
      ⟪ξ.1 (show standard.space from (1 : ℂ)), ξ'.1 (show standard.space from (1 : ℂ))⟫_ℂ := by
  have h := congrArg (fun A : standard.space →L[ℂ] standard.space =>
    A (show standard.space from (1 : ℂ))) (StandardForm.rep_innerN ξ ξ')
  have h1 : ((StandardForm.innerN ξ ξ' : scalar.toStarSubalgebra) : ℂ →L[ℂ] ℂ) 1 • (1 : ℂ) =
      (ContinuousLinearMap.adjoint ξ.1 (ξ'.1 (show standard.space from (1 : ℂ))) :
        standard.space) := h
  refine Eq.trans ?_ (ContinuousLinearMap.adjoint_inner_right ξ.1
    (show standard.space from (1 : ℂ)) (ξ'.1 (show standard.space from (1 : ℂ))))
  rw [← h1]
  show _ = ⟪(1 : ℂ),
    ((StandardForm.innerN ξ ξ' : scalar.toStarSubalgebra) : ℂ →L[ℂ] ℂ) 1 • (1 : ℂ)⟫_ℂ
  simp

variable (X) in
/-- The fusion over scalars of a bimodule with `ℂ` is the bimodule: it carries `ξ ⊠ η` to the
multiple by `η` of the value of `ξ` at `1`. -/
def lineRight : RelativeTensorProduct standard X (ofSpace ℂ) where
  toBimodule :=
    { space := X.space
      left := X.left
      right := actOp X.space
      left_normal := X.left_normal
      right_normal := isNormalMap_act X.space
      left_right_comm := fun x y => (act_comm_all y (X.left x)).symm }
  tmul ξ η := (show ℂ from η) • ξ.1 (show standard.space from (1 : ℂ))
  inner_tmul ξ ξ' η η' := by
    show ⟪(show ℂ from η) • ξ.1 (show standard.space from (1 : ℂ)),
        (show ℂ from η') • ξ'.1 (show standard.space from (1 : ℂ))⟫_ℂ =
      ⟪(show ℂ from η), ((StandardForm.innerN ξ ξ' : scalar.toStarSubalgebra) : ℂ →L[ℂ] ℂ) 1 •
        (show ℂ from η')⟫_ℂ
    rw [inner_smul_left, inner_smul_right, apply_one_innerN, RCLike.inner_apply', smul_eq_mul]
    ring
  dense_span := by
    refine dense_iff_closure_eq.2 (Set.eq_univ_of_forall fun x => subset_closure ?_)
    refine Submodule.subset_span
      ⟨(isScalar.vector standard X (1 : ℂ) (show X.space from x), (1 : ℂ)), ?_⟩
    show (1 : ℂ) • ⟪(1 : ℂ), (1 : ℂ)⟫_ℂ • (show X.space from x) = x
    rw [one_smul, RCLike.inner_apply', map_one, one_mul, one_smul]
  left_tmul x ξ ξ' η h := by
    show X.left x ((show ℂ from η) • ξ.1 (show standard.space from (1 : ℂ))) =
      (show ℂ from η) • ξ'.1 (show standard.space from (1 : ℂ))
    rw [show ξ'.1 (show standard.space from (1 : ℂ)) =
        X.left x (ξ.1 (show standard.space from (1 : ℂ))) from
      congrArg (fun A : standard.space →L[ℂ] X.space => A (show standard.space from (1 : ℂ))) h]
    exact map_smul (X.left x) _ _
  tmul_right z ξ η := by
    show (z : ℂ →L[ℂ] ℂ) 1 • ((show ℂ from η) • ξ.1 (show standard.space from (1 : ℂ))) =
      ((z : ℂ →L[ℂ] ℂ) 1 • (show ℂ from η)) • ξ.1 (show standard.space from (1 : ℂ))
    rw [smul_eq_mul, mul_smul]

/-- The identity defect of the trivial net fused with itself is itself. -/
def lineFusion : BicolouredNet.Fusion line line line where
  left _ := NormalStarAlgHom.id _
  right _ := NormalStarAlgHom.id _
  left_natural _ _ _ _ := rfl
  right_natural _ _ _ _ := rfl
  left_white _ _ _ _ := rfl
  right_black _ _ _ _ := rfl
  generate _ := by
    refine ⟨?_, fun Q hQ z hz => hQ (Or.inl ⟨⟨z, hz⟩, rfl⟩)⟩
    rintro z (⟨x, rfl⟩ | ⟨x, rfl⟩) <;> exact x.2
  realised :=
    ⟨lineSector₀, lineSector₀,
      ⟨standard, LinearIsometryEquiv.refl ℂ _, fun _ _ => rfl, fun _ _ => rfl⟩,
      ⟨standard, LinearIsometryEquiv.refl ℂ _, fun _ _ => rfl, fun _ _ => rfl⟩,
      ⟨standard, lineRight _⟩, act ℂ, standard.rep_injective, isNormalMap_act ℂ,
      fun x ξ ξ' η h => (lineRight _).left_tmul x ξ ξ' η h,
      fun y ξ η => (lineRight _).tmul_right y ξ η⟩

/-- The scalars inside the diagonal operators of `ℂ²`. -/
def unitHom : NormalStarAlgHom scalarAlgebra.alg Exchange.alg.alg where
  toStarAlgHom :=
    { toFun := Exchange.unitMap Exchange.alg
      map_one' := Exchange.unitMap_one _
      map_mul' := Exchange.unitMap_mul _
      map_zero' := map_zero _
      map_add' := map_add _
      commutes' := fun c => by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
        exact (map_smul (Exchange.unitMap Exchange.alg) c 1).trans
          (congrArg (c • ·) (Exchange.unitMap_one _))
      map_star' := Exchange.unitMap_star _ }
  isNormal := Exchange.isNormalMap_unitMap _

variable (S : StandardForm Exchange.alg.alg)

/-- A standard space of the diagonal operators as a sector of `twoPoint`. -/
def standardSector : Sector twoPoint twoPoint where
  space := S.space
  white _ _ := act S.space
  black _ _ := act S.space
  upper _ _ := S.rep
  lower _ _ := S.rep
  white_normal _ _ := isNormalMap_act _
  black_normal _ _ := isNormalMap_act _
  upper_normal _ _ := S.rep_normal
  lower_normal _ _ := S.rep_normal
  white_incl _ _ _ _ _ := rfl
  black_incl _ _ _ _ _ := rfl
  upper_incl _ _ _ _ _ := rfl
  lower_incl _ _ _ _ _ := rfl
  upper_white _ _ _ x := apply_unitMap S.rep x
  upper_black _ _ _ x := apply_unitMap S.rep x
  lower_white _ _ _ x := apply_unitMap S.rep x
  lower_black _ _ _ x := apply_unitMap S.rep x
  white_white_comm _ _ _ x _ := act_comm_all x _
  black_black_comm _ _ _ x _ := act_comm_all x _
  white_black_comm _ _ x _ := act_comm_all x _
  white_upper_comm _ _ _ x _ := act_comm_all x _
  black_upper_comm _ _ _ x _ := act_comm_all x _
  white_lower_comm _ _ _ x _ := act_comm_all x _
  black_lower_comm _ _ _ x _ := act_comm_all x _
  upper_lower_comm _ _ _ _ x y :=
    (map_mul S.rep x y).symm.trans
      ((congrArg (fun z => S.rep z) (Plane.diag_mul_comm x y)).trans (map_mul S.rep y x))

/-- It is a vacuum sector. -/
theorem isVacuum_standardSector : (standardSector S).IsVacuum :=
  ⟨S, LinearIsometryEquiv.refl ℂ _, fun _ _ => rfl, fun y ξ =>
    congrArg (fun T : S.space →L[ℂ] S.space => T ξ)
      (S.right_eq_rep_of_comm (fun a b => Plane.diag_mul_comm a b) y)⟩

/-- The constant defect `ℂ²` fused with the identity defect of the trivial net is itself. -/
def twoPointFusion : BicolouredNet.Fusion twoPoint line twoPoint where
  left _ := NormalStarAlgHom.id _
  right _ := unitHom
  left_natural _ _ _ _ := rfl
  right_natural _ _ _ _ := rfl
  left_white _ _ _ _ := rfl
  right_black _ _ _ _ := rfl
  generate _ := by
    refine ⟨?_, fun Q hQ z hz => hQ (Or.inl ⟨⟨z, hz⟩, rfl⟩)⟩
    rintro z (⟨x, rfl⟩ | ⟨x, rfl⟩)
    · exact x.2
    · exact (unitHom.toStarAlgHom x).2
  realised :=
    ⟨standardSector S, lineSector₀, isVacuum_standardSector S,
      ⟨standard, LinearIsometryEquiv.refl ℂ _, fun _ _ => rfl, fun _ _ => rfl⟩,
      ⟨standard, lineRight _⟩, S.rep, S.rep_injective, S.rep_normal,
      fun x ξ ξ' η h => (lineRight _).left_tmul x ξ ξ' η h,
      fun y ξ η => (congrArg (fun T : S.space →L[ℂ] S.space =>
        T ((lineRight (standardSector S).firstBimodule).tmul ξ η))
          (apply_unitMap S.rep y)).trans
            ((lineRight (standardSector S).firstBimodule).tmul_right y ξ η)⟩

end FieldTheoryResults.ConformalNets.LineFusion

end
