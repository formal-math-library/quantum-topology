/-
Tests for normal homomorphisms, standard forms, bimodules and relative tensor products.
-/
import Canon.Analysis.VonNeumannAlgebra.Subfactor.Bimodule
import Canon.Analysis.VonNeumannAlgebra.Subfactor.Bimodule.Bicategory
import Canon.Analysis.VonNeumannAlgebra.Subfactor.Bimodule.FactorCat
import Canon.Lemmas.FurtherNotions.VonNeumann.BimoduleMaps
import Canon.Lemmas.FurtherNotions.VonNeumann.FusionDimension
import Canon.Lemmas.FurtherNotions.VonNeumann.NormalHomLaws
import Canon.Lemmas.VonNeumann.ConnesFusion.ChangeStandard
import Canon.Lemmas.VonNeumann.SpatialTensor.Normal
import Canon.Lemmas.VonNeumann.StandardForm.Existence
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Tests for bimodules over von Neumann algebras

* Standard forms: they exist, two of them differ by one unitary, and those of the scalars, of the
  diagonal matrices and of all operators on a plane are computed.
* Relative tensor products: they exist, are unique, associative, unital and functorial, and do not
  depend on the standard form; over the scalars dimensions multiply.
* Normal homomorphisms form a strict 2-category, the factors a full part of it.
-/

universe u

open CategoryTheory
open scoped InnerProductSpace

namespace VonNeumannAlgebra

variable {H K L : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]

/-- A normal endomorphism of `M` (an object of `End(M)`), viewed as a 1-morphism `M → M` of
`MOR`. -/
def NormalEndomorphism.toNormalStarAlgHom {M : VonNeumannAlgebra H} (ρ : NormalEndomorphism M) :
    NormalStarAlgHom M M :=
  ⟨ρ.toStarAlgHom, ρ.norm_map_le, ρ.normal⟩

/-- Agreement with `End(M)`: between endomorphisms of `M`, the 2-morphisms of `MOR` are exactly
the intertwiners of `End(M)` (Müger II §8.3), with the same convention `t ρ(x) = σ(x) t`. -/
theorem NormalStarAlgHom.intertwiners_toNormalStarAlgHom {M : VonNeumannAlgebra H}
    (ρ σ : NormalEndomorphism M) :
    (NormalStarAlgHom.intertwiners ρ.toNormalStarAlgHom σ.toNormalStarAlgHom :
      Set M.toStarSubalgebra) = NormalEndomorphism.intertwiners ρ σ :=
  Set.ext fun _ => Iff.rfl

/-- The 2-endomorphisms of the identity 1-morphism of `M` in `MOR` are the centre `M ∩ M'`. -/
theorem NormalStarAlgHom.mem_intertwiners_id_iff {M : VonNeumannAlgebra H}
    (t : M.toStarSubalgebra) :
    t ∈ NormalStarAlgHom.intertwiners (NormalStarAlgHom.id M) (NormalStarAlgHom.id M) ↔
      (t : H →L[ℂ] H) ∈ M.commutant := by
  rw [NormalStarAlgHom.mem_intertwiners, mem_commutant_iff]
  constructor
  · intro h g hg
    exact (congrArg Subtype.val (h ⟨g, hg⟩)).symm
  · intro h x
    exact Subtype.ext (h x x.2).symm

namespace StandardForm

variable {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K} {P : VonNeumannAlgebra L}

/-- Bounded vectors form a left `M`-module: `x ∘ ξ ∈ D(X)` for `ξ ∈ D(X)`, `x ∈ M` (this uses
that the two actions of a bimodule commute). -/
theorem left_comp_mem_boundedVectors (S : StandardForm N) (X : Bimodule M N)
    (x : M.toStarSubalgebra) {ξ : S.space →L[ℂ] X.space} (hξ : ξ ∈ S.boundedVectors X) :
    X.left x ∘L ξ ∈ S.boundedVectors X :=
  mem_boundedVectors.2 fun y => by
    rw [ContinuousLinearMap.comp_assoc, mem_boundedVectors.1 hξ y,
      ← ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc]
    exact congrArg (· ∘L ξ) (X.left_right_comm x y)

/-- Unit law: `L²(N) ⊠_N L²(N)` is realised on `L²(N)` itself, with `ξ ⊗ v` of norm-pairing
`⟨ξ ⊗ v, ξ' ⊗ v'⟩ = ⟨ξ v, ξ' v'⟩`. -/
theorem exists_relativeTensorProduct_self (S : StandardForm N) :
    ∃ F : RelativeTensorProduct S S.toBimodule S.toBimodule, ∀ ξ ξ' v v',
      ⟪F.tmul ξ v, F.tmul ξ' v'⟫_ℂ = ⟪Subtype.val ξ v, Subtype.val ξ' v'⟫_ℂ :=
  ⟨{ toBimodule := S.toBimodule
     tmul := fun ξ v => Subtype.val ξ v
     inner_tmul := fun ξ ξ' η η' => by
       show _ = ⟪η, S.rep (innerN ξ ξ') η'⟫_ℂ
       rw [rep_innerN]
       exact (ContinuousLinearMap.adjoint_inner_right (Subtype.val ξ) η (Subtype.val ξ' η')).symm
     dense_span := by
       refine Dense.mono ?_ dense_univ
       intro v _
       exact Submodule.subset_span ⟨(⟨ContinuousLinearMap.id ℂ S.space,
         mem_boundedVectors.2 fun _ => ContinuousLinearMap.ext fun _ => rfl⟩, v), rfl⟩
     left_tmul := fun x ξ ξ' η h => by
       show _ = Subtype.val ξ' η
       rw [h]
       rfl
     tmul_right := fun z ξ η =>
       (congrArg (fun A => A η) (mem_boundedVectors.1 ξ.2 z)).symm },
    fun _ _ _ _ => rfl⟩

section Scalars

open scoped ComplexOrder ComplexConjugate

/-- `B(ℂ) = ℂ1`, the scalar operators on `ℂ`, as a von Neumann algebra. -/
noncomputable def scalarOps : VonNeumannAlgebra ℂ where
  toStarSubalgebra := ⊤
  centralizer_centralizer' := by
    have h : ∀ x, x ∈ (⊤ : StarSubalgebra ℂ (ℂ →L[ℂ] ℂ)).carrier := fun x => StarSubalgebra.mem_top
    refine Set.eq_of_subset_of_subset (fun x _ => h x) (fun x _ => ?_)
    exact Set.mem_centralizer_iff.mpr fun m hm => (Set.mem_centralizer_iff.mp hm x (h x)).symm

/-- An operator on `ℂ` is multiplication by its value at `1`. -/
lemma scalarOps_apply (f : ℂ →L[ℂ] ℂ) (z : ℂ) : f z = z * f 1 := by
  simpa only [smul_eq_mul, mul_one] using f.map_smul z 1

/-- Operators on `ℂ` commute. -/
lemma scalarOps_mul_comm (f g : ℂ →L[ℂ] ℂ) : f * g = g * f :=
  ContinuousLinearMap.ext_ring <| by
    show f (g 1) = g (f 1)
    rw [scalarOps_apply f (g 1), scalarOps_apply g (f 1), mul_comm]

/-- The adjoint of an operator on `ℂ` is multiplication by the conjugate. -/
lemma adjoint_scalarOps_one (f : ℂ →L[ℂ] ℂ) : ContinuousLinearMap.adjoint f 1 = conj (f 1) := by
  have h := ContinuousLinearMap.adjoint_inner_left f 1 1
  simp only [RCLike.inner_apply', map_one, one_mul, mul_one] at h
  rw [← h, Complex.conj_conj]

/-- The right action `y ↦ J y* J = y` of the scalars on `ℂ`. -/
noncomputable def scalarRight :
    scalarOps.toStarSubalgebra →⋆ₐ[ℂ] (ℂ →L[ℂ] ℂ)ᵐᵒᵖ where
  toFun y := MulOpposite.op (y : ℂ →L[ℂ] ℂ)
  map_one' := rfl
  map_mul' _ _ := congrArg MulOpposite.op (scalarOps_mul_comm _ _)
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
  map_star' _ := rfl

/-- The standard form of the scalars on `ℂ`: `L² = ℂ`, `J` complex conjugation, `P♮ = [0, ∞)`. -/
noncomputable def scalars : StandardForm scalarOps where
  space := ℂ
  rep := scalarOps.toStarSubalgebra.subtype
  rep_injective := Subtype.val_injective
  rep_normal := ⟨fun _ => le_rfl, fun _ _ => Filter.tendsto_comap.mono_left inf_le_left⟩
  mem_range_rep z _ := ⟨⟨z, StarSubalgebra.mem_top⟩, rfl⟩
  J := starₗᵢ ℂ
  J_J := star_star
  cone := {z | 0 ≤ z}
  cone_eq := by
    ext ξ
    simp only [Set.mem_ofPred_eq, RCLike.inner_apply']
    refine ⟨fun hξ η hη => mul_nonneg (star_nonneg_iff.2 hξ) hη, fun h => ?_⟩
    have h1 := h 1 zero_le_one
    rw [mul_one] at h1
    exact star_nonneg_iff.1 h1
  right := scalarRight
  right_apply y ξ := by
    show (y : ℂ →L[ℂ] ℂ) ξ = star (star (y : ℂ →L[ℂ] ℂ) (star ξ))
    rw [ContinuousLinearMap.star_eq_adjoint, scalarOps_apply (ContinuousLinearMap.adjoint _),
      adjoint_scalarOps_one, scalarOps_apply (y : ℂ →L[ℂ] ℂ) ξ]
    simp only [star_mul', Complex.star_def, Complex.conj_conj]
  right_normal := ⟨fun _ => le_rfl, fun _ _ => Filter.tendsto_comap.mono_left inf_le_left⟩
  mem_commutant z := by
    refine ⟨fun _ => ⟨⟨z, StarSubalgebra.mem_top⟩, rfl⟩, ?_⟩
    rintro ⟨y, rfl⟩
    exact Set.mem_centralizer_iff.2 fun m _ => scalarOps_mul_comm _ _
  right_of_mem_center _ _ := rfl
  J_of_mem_cone ξ hξ := Complex.conj_eq_iff_im.2 (Complex.nonneg_iff.1 hξ).2.symm
  mul_right_mem_cone a ξ hξ := by
    show 0 ≤ (a : ℂ →L[ℂ] ℂ) (star (a : ℂ →L[ℂ] ℂ) ξ)
    rw [ContinuousLinearMap.star_eq_adjoint, scalarOps_apply (ContinuousLinearMap.adjoint _),
      adjoint_scalarOps_one, scalarOps_apply (a : ℂ →L[ℂ] ℂ), mul_assoc, Complex.conj_mul']
    exact mul_nonneg hξ (pow_nonneg (Complex.zero_le_real.2 (norm_nonneg _)) 2)

/-- Non-degeneracy: the scalars on `ℂ` have a standard form on a nonzero Hilbert space (`J`
complex conjugation, `P♮` the nonnegative reals), and it has a Connes fusion with itself; so
`StandardForm` and `RelativeTensorProduct` are inhabited beyond the zero space. -/
theorem exists_nontrivial_standardForm :
    ∃ S : StandardForm scalarOps, Nontrivial S.space ∧
      Nonempty (RelativeTensorProduct S S.toBimodule S.toBimodule) :=
  ⟨scalars, inferInstanceAs (Nontrivial ℂ), ⟨(exists_relativeTensorProduct_self scalars).choose⟩⟩

end Scalars

noncomputable section TwoDim

open scoped ComplexConjugate

variable (E F : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- The scalars `B(ℂ) = ℂ` acting on a Hilbert space `E` by `y ↦ y(1) • 1`. -/
noncomputable def scalarAct : scalarOps.toStarSubalgebra →⋆ₐ[ℂ] (E →L[ℂ] E) where
  toFun y := (y : ℂ →L[ℂ] ℂ) 1 • (1 : E →L[ℂ] E)
  map_one' := one_smul ℂ _
  map_mul' y z := by
    show ((y : ℂ →L[ℂ] ℂ) ((z : ℂ →L[ℂ] ℂ) 1)) • (1 : E →L[ℂ] E) = _
    rw [scalarOps_apply (y : ℂ →L[ℂ] ℂ), smul_mul_smul_comm, mul_one, mul_comm]
  map_zero' := zero_smul ℂ _
  map_add' _ _ := add_smul _ _ _
  commutes' c := by
    show (c • (1 : ℂ →L[ℂ] ℂ)) 1 • (1 : E →L[ℂ] E) = _
    rw [Algebra.algebraMap_eq_smul_one]
    simp
  map_star' y := by
    show (star (y : ℂ →L[ℂ] ℂ)) 1 • (1 : E →L[ℂ] E) = star ((y : ℂ →L[ℂ] ℂ) 1 • 1)
    rw [ContinuousLinearMap.star_eq_adjoint, adjoint_scalarOps_one, star_smul, star_one]
    rfl

/-- The same scalar action, as a right action. -/
noncomputable def scalarActOp : scalarOps.toStarSubalgebra →⋆ₐ[ℂ] (E →L[ℂ] E)ᵐᵒᵖ where
  toFun y := MulOpposite.op (scalarAct E y)
  map_one' := congrArg MulOpposite.op (map_one _)
  map_mul' y z := by
    rw [← MulOpposite.op_mul, ← map_mul]
    exact congrArg (fun w => MulOpposite.op (scalarAct E w)) (Subtype.ext (scalarOps_mul_comm _ _))
  map_zero' := congrArg MulOpposite.op (map_zero _)
  map_add' _ _ := congrArg MulOpposite.op (map_add _ _ _)
  commutes' _ := congrArg MulOpposite.op (AlgHomClass.commutes _ _)
  map_star' _ := congrArg MulOpposite.op (map_star _ _)

/-- The scalar action is normal. -/
lemma isNormalMap_scalarAct : IsNormalMap fun y => scalarAct E y := by
  refine ⟨fun y => ?_, fun x _ => ?_⟩
  · show ‖(y : ℂ →L[ℂ] ℂ) 1 • (1 : E →L[ℂ] E)‖ ≤ _
    refine (norm_smul_le ((y : ℂ →L[ℂ] ℂ) 1) (1 : E →L[ℂ] E)).trans ?_
    calc ‖(y : ℂ →L[ℂ] ℂ) 1‖ * ‖(1 : E →L[ℂ] E)‖ ≤ ‖(y : ℂ →L[ℂ] ℂ) 1‖ * 1 :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_id_le) (norm_nonneg _)
      _ ≤ ‖(y : ℂ →L[ℂ] ℂ)‖ := by
          simpa only [mul_one, norm_one] using (y : ℂ →L[ℂ] ℂ).le_opNorm 1
  · rw [ContinuousLinearMapWOT.tendsto_iff_forall_dual_apply_tendsto]
    intro v φ
    show Filter.Tendsto (fun y : scalarOps.toStarSubalgebra => φ (((y : ℂ →L[ℂ] ℂ) 1) • v)) _
      (nhds (φ (((x : ℂ →L[ℂ] ℂ) 1) • v)))
    simp only [map_smul, smul_eq_mul]
    refine Filter.Tendsto.mul_const _ ?_
    have h := ((ContinuousLinearMapWOT.continuous_dual_apply (σ := RingHom.id ℂ) (1 : ℂ)
      (ContinuousLinearMap.id ℂ ℂ)).tendsto (toWOT x)).comp
      (Filter.tendsto_comap (f := (toWOT : scalarOps.toStarSubalgebra → ℂ →WOT[ℂ] ℂ)))
    exact h.mono_left inf_le_left

/-- `B(E)`, all bounded operators on `E`, as a von Neumann algebra. -/
noncomputable def fullOps : VonNeumannAlgebra E where
  toStarSubalgebra := ⊤
  centralizer_centralizer' := by
    have h : ∀ x, x ∈ (⊤ : StarSubalgebra ℂ (E →L[ℂ] E)).carrier := fun x => StarSubalgebra.mem_top
    refine Set.eq_of_subset_of_subset (fun x _ => h x) (fun x _ => ?_)
    exact Set.mem_centralizer_iff.mpr fun m hm => (Set.mem_centralizer_iff.mp hm x (h x)).symm

/-- A Hilbert space `E` as a `ℂ`–`ℂ` bimodule. -/
noncomputable def scalarBimodule : Bimodule scalarOps scalarOps where
  space := E
  left := scalarAct E
  right := scalarActOp E
  left_normal := isNormalMap_scalarAct E
  right_normal := isNormalMap_scalarAct E
  left_right_comm x y := by
    show (x : ℂ →L[ℂ] ℂ) 1 • (1 : E →L[ℂ] E) * ((y : ℂ →L[ℂ] ℂ) 1 • 1) =
      (y : ℂ →L[ℂ] ℂ) 1 • (1 : E →L[ℂ] E) * ((x : ℂ →L[ℂ] ℂ) 1 • 1)
    rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm]

/-- The Morita `B(E)`–`ℂ` bimodule `E`: `B(E)` acts by its defining representation (helper
term). -/
noncomputable def moritaBimodule : Bimodule (fullOps E) scalarOps where
  space := E
  left := (fullOps E).toStarSubalgebra.subtype
  right := scalarActOp E
  left_normal := ⟨fun _ => le_rfl, fun _ _ => Filter.tendsto_comap.mono_left inf_le_left⟩
  right_normal := isNormalMap_scalarAct E
  left_right_comm x y := by
    show (x : E →L[ℂ] E) * ((y : ℂ →L[ℂ] ℂ) 1 • 1) = (y : ℂ →L[ℂ] ℂ) 1 • (1 : E →L[ℂ] E) * x
    rw [mul_smul_comm, smul_mul_assoc, mul_one, one_mul]

variable {E F} in
/-- Every bounded operator `E → F` is a homomorphism of `ℂ`–`ℂ` bimodules. -/
noncomputable def scalarBimoduleHom (T : E →L[ℂ] F) :
    Bimodule.Hom (scalarBimodule E) (scalarBimodule F) where
  toCLM := T
  comp_left x := by
    show T ∘L ((x : ℂ →L[ℂ] ℂ) 1 • (1 : E →L[ℂ] E)) = ((x : ℂ →L[ℂ] ℂ) 1 • (1 : F →L[ℂ] F)) ∘L T
    rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp]
    rfl
  comp_right y := by
    show T ∘L ((y : ℂ →L[ℂ] ℂ) 1 • (1 : E →L[ℂ] E)) = ((y : ℂ →L[ℂ] ℂ) 1 • (1 : F →L[ℂ] F)) ∘L T
    rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp]
    rfl

/-- The vector `v ∈ E`, as the bounded vector `z ↦ z v` of the right `ℂ`-module `E` (helper
lemma). -/
lemma toSpanSingleton_mem_boundedVectors (v : E) :
    ContinuousLinearMap.toSpanSingleton ℂ v ∈ scalars.boundedVectors (moritaBimodule E) :=
  mem_boundedVectors.2 fun y => ContinuousLinearMap.ext_ring <| by
    show ((y : ℂ →L[ℂ] ℂ) 1) • v = (y : ℂ →L[ℂ] ℂ) 1 • ((1 : ℂ) • v)
    rw [one_smul]

/-- Connes fusion `E ⊠_ℂ L²(ℂ) = E` of the Morita `B(E)`–`ℂ` bimodule `E` with `L²(ℂ)`, realised
on `E` with `ξ ⊗ v = ξ v`. -/
noncomputable def moritaFusion :
    RelativeTensorProduct scalars (moritaBimodule E) scalars.toBimodule where
  toBimodule := moritaBimodule E
  tmul ξ v := Subtype.val ξ v
  inner_tmul ξ ξ' η η' := by
    show _ = ⟪η, scalars.rep (innerN ξ ξ') η'⟫_ℂ
    rw [rep_innerN]
    exact (ContinuousLinearMap.adjoint_inner_right (Subtype.val ξ) η (Subtype.val ξ' η')).symm
  dense_span := by
    refine Dense.mono ?_ dense_univ
    intro v _
    exact Submodule.subset_span ⟨(⟨_, toSpanSingleton_mem_boundedVectors E v⟩, (1 : ℂ)),
      one_smul ℂ v⟩
  left_tmul x ξ ξ' η h := by
    show _ = Subtype.val ξ' η
    rw [h]
    rfl
  tmul_right z ξ η := (congrArg (fun A => A η) (mem_boundedVectors.1 ξ.2 z)).symm

/-- The Hilbert space `ℂ²` (helper abbreviation). -/
abbrev C2 : Type := EuclideanSpace ℂ (Fin 2)

/-- The coordinate flip of `ℂ²`, a bounded operator that is not a scalar. -/
def flipOp : C2 →L[ℂ] C2 :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.swap (0 : Fin 2) 1)).toContinuousLinearEquiv

/-- Inhabitant of `Bimodule.Hom`: the coordinate flip of `ℂ²` as an endomorphism of the
`ℂ`–`ℂ` bimodule `ℂ²`. -/
def flipHom : Bimodule.Hom (scalarBimodule C2) (scalarBimodule C2) :=
  scalarBimoduleHom flipOp

/-- Inhabitant of `RelativeTensorProduct`: `ℂ² ⊠_ℂ L²(ℂ) = ℂ²` for the Morita `M₂(ℂ)`–`ℂ`
bimodule `ℂ²`, with `ξ ⊗ v = ξ v`. -/
def moritaFusionC2 : RelativeTensorProduct scalars (moritaBimodule C2) scalars.toBimodule :=
  moritaFusion C2

/-- Non-degeneracy: the flip is not a multiple of the identity; it exchanges the basis vectors. -/
theorem flipHom_single :
    flipHom.toCLM (EuclideanSpace.single 0 1) = EuclideanSpace.single 1 1 := by
  show flipOp (EuclideanSpace.single 0 1) = EuclideanSpace.single 1 1
  ext i
  fin_cases i <;> simp [flipOp]

/-- Non-degeneracy: the fusion `ℂ² ⊠_ℂ L²(ℂ)` is two-dimensional. -/
theorem finrank_moritaFusionC2 : Module.finrank ℂ moritaFusionC2.toBimodule.space = 2 :=
  finrank_euclideanSpace_fin

end TwoDim

end StandardForm

/-- Degenerate case: the relative tensor product with the zero bimodule is zero. -/
theorem RelativeTensorProduct.subsingleton_of_subsingleton {M : VonNeumannAlgebra H}
    {N : VonNeumannAlgebra K} {P : VonNeumannAlgebra L} {S : StandardForm N} {X : Bimodule M N}
    {Y : Bimodule N P} (F : RelativeTensorProduct S X Y) [Subsingleton Y.space] :
    Subsingleton F.toBimodule.space := by
  have h0 : ∀ ξ η, F.tmul ξ η = 0 := by
    intro ξ η
    obtain rfl : η = 0 := Subsingleton.elim _ _
    have h := F.inner_tmul ξ ξ 0 0
    rw [inner_zero_left] at h
    exact inner_self_eq_zero.1 h
  have hspan : (Submodule.span ℂ (Set.range fun p : S.boundedVectors X × Y.space =>
      F.tmul p.1 p.2) : Set F.toBimodule.space) = {0} := by
    rw [Submodule.span_eq_bot.2 (by rintro _ ⟨p, rfl⟩; exact h0 p.1 p.2), Submodule.bot_coe]
  have hd := F.dense_span.closure_eq
  rw [hspan, closure_singleton] at hd
  refine ⟨fun a b => ?_⟩
  have ha : a ∈ ({0} : Set F.toBimodule.space) := hd ▸ Set.mem_univ a
  have hb : b ∈ ({0} : Set F.toBimodule.space) := hd ▸ Set.mem_univ b
  rw [Set.mem_singleton_iff] at ha hb
  rw [ha, hb]

end VonNeumannAlgebra

namespace VonNeumannAlgCat

open VonNeumannAlgebra

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The 2-endomorphisms of `ι_{N,M}` in `MOR` form the relative commutant `N' ∩ M`. -/
theorem mem_intertwiners_inclusion_iff {N M : VonNeumannAlgebra H} (h : N ≤ M)
    (t : M.toStarSubalgebra) :
    t ∈ NormalStarAlgHom.intertwiners (inclusion h : NormalStarAlgHom N M)
      (inclusion h : NormalStarAlgHom N M) ↔ (t : H →L[ℂ] H) ∈ N.commutant := by
  rw [NormalStarAlgHom.mem_intertwiners, mem_commutant_iff]
  constructor
  · intro hN g hg
    exact (congrArg Subtype.val (hN ⟨g, hg⟩)).symm
  · intro hN x
    exact Subtype.ext (hN x x.2).symm

/-- Degenerate case: the embedding of the trivial subfactor `M ⊆ M` is the identity 1-morphism. -/
theorem inclusion_refl (M : VonNeumannAlgebra H) :
    inclusion (le_refl M) = 𝟙 (⟨H, M⟩ : VonNeumannAlgCat.{u}) :=
  rfl

end VonNeumannAlgCat

namespace VonNeumannAlgebra.StandardForm

noncomputable section Inhabitants

open scoped ComplexOrder

variable {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {N : VonNeumannAlgebra K}

/-- `L²(N) ⊠_N L²(N)` realised on `L²(N)` with `ξ ⊗ v = ξ v` (the term of
`exists_relativeTensorProduct_self`, as a definition). -/
def selfFusion (S : StandardForm N) : RelativeTensorProduct S S.toBimodule S.toBimodule where
  toBimodule := S.toBimodule
  tmul ξ v := Subtype.val ξ v
  inner_tmul ξ ξ' η η' := by
    show _ = ⟪η, S.rep (innerN ξ ξ') η'⟫_ℂ
    rw [rep_innerN]
    exact (ContinuousLinearMap.adjoint_inner_right (Subtype.val ξ) η (Subtype.val ξ' η')).symm
  dense_span := by
    refine Dense.mono ?_ dense_univ
    intro v _
    exact Submodule.subset_span ⟨(⟨ContinuousLinearMap.id ℂ S.space,
      mem_boundedVectors.2 fun _ => ContinuousLinearMap.ext fun _ => rfl⟩, v), rfl⟩
  left_tmul x ξ ξ' η h := by
    show _ = Subtype.val ξ' η
    rw [h]
    rfl
  tmul_right z ξ η := (congrArg (fun A => A η) (mem_boundedVectors.1 ξ.2 z)).symm

/-- Matrices as operators on `ℂ²` (helper abbreviation). -/
abbrev toE2 : Matrix (Fin 2) (Fin 2) ℂ ≃⋆ₐ[ℂ] (C2 →L[ℂ] C2) :=
  Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)

/-- The diagonal operator `diag(d 0, d 1)` on `ℂ²`. -/
def diagOp (d : Fin 2 → ℂ) : C2 →L[ℂ] C2 := toE2 (Matrix.diagonal d)

theorem diagOp_apply (d : Fin 2 → ℂ) (v : C2) (i : Fin 2) : diagOp d v i = d i * v i := by
  change (Matrix.diagonal d).mulVec v.ofLp i = d i * v i
  exact Matrix.mulVec_diagonal d v.ofLp i

theorem diagOp_mul (d e : Fin 2 → ℂ) : diagOp d * diagOp e = diagOp (d * e) := by
  show toE2 _ * toE2 _ = toE2 (Matrix.diagonal fun i => d i * e i)
  rw [← map_mul, Matrix.diagonal_mul_diagonal]

theorem diagOp_comm (d e : Fin 2 → ℂ) : diagOp d * diagOp e = diagOp e * diagOp d := by
  rw [diagOp_mul, diagOp_mul, mul_comm]

theorem star_diagOp (d : Fin 2 → ℂ) : star (diagOp d) = diagOp (star d) := by
  rw [diagOp, diagOp, ← map_star, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]

/-- The projection `diag(1, 0)` onto the first coordinate of `ℂ²` (helper abbreviation). -/
abbrev projOne : C2 →L[ℂ] C2 := toE2 (Matrix.diagonal ![1, 0])

theorem projOne_eq_diagOp : projOne = diagOp ![1, 0] := rfl

theorem star_projOne : star projOne = projOne := by
  rw [← map_star]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.star_apply]

/-- The diagonal algebra `D = ℂ ⊕ ℂ`: the commutant of `projOne`, a von Neumann algebra on `ℂ²`. -/
def diagAlg : VonNeumannAlgebra C2 where
  toStarSubalgebra := StarSubalgebra.centralizer ℂ {projOne}
  centralizer_centralizer' := by
    change Set.centralizer (Set.centralizer (Set.centralizer ({projOne} ∪ star {projOne}))) =
      Set.centralizer ({projOne} ∪ star {projOne})
    exact Set.centralizer_centralizer_centralizer _

theorem diagOp_mem (d : Fin 2 → ℂ) : diagOp d ∈ diagAlg.toStarSubalgebra := by
  change diagOp d ∈ StarSubalgebra.centralizer ℂ {projOne}
  rw [StarSubalgebra.mem_centralizer_iff]
  rintro g rfl
  rw [star_projOne, projOne_eq_diagOp, diagOp_comm]
  exact ⟨rfl, rfl⟩

theorem projOne_mem : projOne ∈ diagAlg.toStarSubalgebra := diagOp_mem ![1, 0]

/-- Every element of `D` is diagonal. -/
theorem exists_eq_diagOp {x : C2 →L[ℂ] C2} (hx : x ∈ diagAlg.toStarSubalgebra) :
    ∃ d : Fin 2 → ℂ, x = diagOp d := by
  have hx' : x ∈ StarSubalgebra.centralizer ℂ {projOne} := hx
  have hc := ((StarSubalgebra.mem_centralizer_iff ℂ).mp hx' projOne rfl).1
  have hxA : x = toE2 (toE2.symm x) := (toE2.apply_symm_apply x).symm
  rw [hxA, projOne, ← map_mul, ← map_mul] at hc
  have hM := toE2.injective hc
  have h01 : toE2.symm x 0 1 = 0 := by
    have h := congrFun (congrFun hM 0) 1
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at h
    simpa using h
  have h10 : toE2.symm x 1 0 = 0 := by
    have h := congrFun (congrFun hM 1) 0
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at h
    simpa using h.symm
  refine ⟨fun i => toE2.symm x i i, ?_⟩
  rw [diagOp, hxA, StarAlgEquiv.symm_apply_apply]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j
  · rw [Matrix.diagonal_apply_eq]
  · rw [Matrix.diagonal_apply_ne _ (by decide)]; exact h01
  · rw [Matrix.diagonal_apply_ne _ (by decide)]; exact h10
  · rw [Matrix.diagonal_apply_eq]

/-- `D` is commutative. -/
theorem diag_comm (x y : diagAlg.toStarSubalgebra) : (x : C2 →L[ℂ] C2) * y = y * x := by
  obtain ⟨d, hd⟩ := exists_eq_diagOp x.2
  obtain ⟨e, he⟩ := exists_eq_diagOp y.2
  rw [hd, he, diagOp_comm]

/-- Coordinatewise complex conjugation on `ℂ²`, the modular conjugation `J` of `D` (helper
term). -/
def conjC2 : C2 ≃ₗᵢ⋆[ℂ] C2 where
  toFun ξ := WithLp.toLp 2 fun i => star (ξ i)
  invFun ξ := WithLp.toLp 2 fun i => star (ξ i)
  map_add' ξ η := by
    ext i
    show star (ξ i + η i) = star (ξ i) + star (η i)
    exact star_add _ _
  map_smul' c ξ := by
    ext i
    show star (c * ξ i) = star c * star (ξ i)
    exact star_mul' c (ξ i)
  left_inv ξ := by
    ext i
    show star (star (ξ i)) = ξ i
    exact star_star _
  right_inv ξ := by
    ext i
    show star (star (ξ i)) = ξ i
    exact star_star _
  norm_map' ξ := by
    show ‖(WithLp.toLp 2 fun i => star (ξ i) : C2)‖ = ‖ξ‖
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    simp only [norm_star]

theorem conjC2_apply (ξ : C2) (i : Fin 2) : conjC2 ξ i = star (ξ i) := rfl

/-- The self-dual cone `P♮` of `L²(D) = ℂ²`: the vectors with nonnegative coordinates (helper
term). -/
def diagCone : Set C2 := {ξ | ∀ i, 0 ≤ ξ i}

theorem mem_diagCone {ξ : C2} : ξ ∈ diagCone ↔ ∀ i, 0 ≤ ξ i := Iff.rfl

/-- The right action `y ↦ J y* J = y` of the diagonal algebra on `ℂ²`. -/
def diagRight : diagAlg.toStarSubalgebra →⋆ₐ[ℂ] (C2 →L[ℂ] C2)ᵐᵒᵖ where
  toFun y := MulOpposite.op (y : C2 →L[ℂ] C2)
  map_one' := rfl
  map_mul' x y := congrArg MulOpposite.op (diag_comm x y)
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
  map_star' _ := rfl

/-- The Haagerup standard form of `D = ℂ ⊕ ℂ` on `L²(D) = ℂ²`: `π` the inclusion `D ⊆ B(ℂ²)`,
`J` coordinatewise conjugation, `P♮` the vectors with nonnegative coordinates, right action
`y ↦ J y* J = y`; `D' = D` since `D` is maximal abelian. -/
def diagStd : StandardForm diagAlg where
  space := C2
  rep := diagAlg.toStarSubalgebra.subtype
  rep_injective := Subtype.val_injective
  rep_normal := ⟨fun _ => le_rfl, fun _ _ => Filter.tendsto_comap.mono_left inf_le_left⟩
  mem_range_rep z hz := by
    have hr : Set.range diagAlg.toStarSubalgebra.subtype = (diagAlg : Set (C2 →L[ℂ] C2)) :=
      Set.ext fun x => ⟨fun h => by obtain ⟨y, rfl⟩ := h; exact y.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
    rw [hr, diagAlg.centralizer_centralizer] at hz
    exact ⟨⟨z, hz⟩, rfl⟩
  J := conjC2
  J_J ξ := by
    ext i
    rw [conjC2_apply, conjC2_apply, star_star]
  cone := diagCone
  cone_eq := by
    ext ξ
    simp only [Set.mem_ofPred_eq, mem_diagCone]
    constructor
    · intro hξ η hη
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, Pi.star_apply]
      exact Finset.sum_nonneg fun i _ => mul_nonneg (hη i) (star_nonneg_iff.2 (hξ i))
    · intro h i
      have hs : ∀ j, 0 ≤ EuclideanSpace.single i (1 : ℂ) j := fun j => by
        by_cases hj : j = i
        · simp [hj]
        · simp [hj]
      have h1 := h _ hs
      rw [EuclideanSpace.inner_single_right, one_mul] at h1
      exact star_nonneg_iff.1 h1
  right := diagRight
  right_apply y ξ := by
    obtain ⟨d, hd⟩ := exists_eq_diagOp y.2
    show (y : C2 →L[ℂ] C2) ξ = conjC2 (star (y : C2 →L[ℂ] C2) (conjC2 ξ))
    rw [hd, star_diagOp]
    ext i
    rw [conjC2_apply, diagOp_apply, diagOp_apply, conjC2_apply, Pi.star_apply, star_mul',
      star_star, star_star]
  right_normal := ⟨fun _ => le_rfl, fun _ _ => Filter.tendsto_comap.mono_left inf_le_left⟩
  mem_commutant z := by
    constructor
    · intro hz
      have hc := Set.mem_centralizer_iff.1 hz projOne ⟨⟨projOne, projOne_mem⟩, rfl⟩
      refine ⟨⟨z, ?_⟩, rfl⟩
      change z ∈ StarSubalgebra.centralizer ℂ {projOne}
      rw [StarSubalgebra.mem_centralizer_iff]
      rintro g rfl
      exact ⟨hc, by rw [star_projOne]; exact hc⟩
    · rintro ⟨y, rfl⟩
      exact Set.mem_centralizer_iff.2 fun g hg => by
        obtain ⟨x, rfl⟩ := hg
        exact diag_comm x y
  right_of_mem_center _ _ := rfl
  J_of_mem_cone ξ hξ := by
    ext i
    rw [conjC2_apply]
    exact Complex.conj_eq_iff_im.2 (Complex.nonneg_iff.1 (mem_diagCone.1 hξ i)).2.symm
  mul_right_mem_cone a ξ hξ := by
    obtain ⟨d, hd⟩ := exists_eq_diagOp a.2
    show ∀ i, 0 ≤ ((a : C2 →L[ℂ] C2) (star (a : C2 →L[ℂ] C2) ξ)) i
    intro i
    rw [hd, star_diagOp, diagOp_apply, diagOp_apply, Pi.star_apply, ← mul_assoc]
    exact mul_nonneg (mul_star_self_nonneg _) (mem_diagCone.1 hξ i)

/-- Non-degeneracy: `L²(D)` is two-dimensional. -/
theorem finrank_diagStd : Module.finrank ℂ diagStd.space = 2 := finrank_euclideanSpace_fin

/-- The standard bimodule `L²(D) = ℂ²` of `D = ℂ ⊕ ℂ`, the identity 1-morphism of `D` in
`BIM`: both actions are faithful and of rank 2. -/
def diagL2 : Bimodule diagAlg diagAlg := diagStd.toBimodule

/-- The Morita `B(ℂ²)`–`ℂ` bimodule `ℂ²` (closed form of `moritaBimodule`): `B(ℂ²) = M₂(ℂ)`
acts faithfully on the left, the scalars on the right. -/
def moritaBimoduleC2 : Bimodule (fullOps C2) scalarOps := moritaBimodule C2

/-- The diagonal operator `diag(1, 2)` as a `D`–`D` bimodule endomorphism of `L²(D)`; it is not
a scalar, so `End_{D-D}(L²(D)) = D ≠ ℂ`. -/
def diagHom : Bimodule.Hom diagL2 diagL2 where
  toCLM := diagOp ![1, 2]
  comp_left x := by
    obtain ⟨d, hd⟩ := exists_eq_diagOp x.2
    show diagOp ![1, 2] ∘L (x : C2 →L[ℂ] C2) = (x : C2 →L[ℂ] C2) ∘L diagOp ![1, 2]
    rw [hd, ← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def, diagOp_comm]
  comp_right y := by
    obtain ⟨d, hd⟩ := exists_eq_diagOp y.2
    show diagOp ![1, 2] ∘L (y : C2 →L[ℂ] C2) = (y : C2 →L[ℂ] C2) ∘L diagOp ![1, 2]
    rw [hd, ← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def, diagOp_comm]

/-- Non-degeneracy: the operator of `diagHom` is `diag(1, 2)`. -/
theorem diagHom_toCLM : diagHom.toCLM = diagOp ![1, 2] := rfl

/-- Non-degeneracy: `diag(1, 2)` doubles the second coordinate and fixes the first, so it is not
a scalar. -/
theorem diagOp_one_two_apply (ξ : C2) :
    diagOp ![1, 2] ξ 1 = 2 * ξ 1 ∧ diagOp ![1, 2] ξ 0 = ξ 0 := by
  rw [diagOp_apply, diagOp_apply]
  simp

/-- The embedding `ι : D → B(ℂ²)` of the index-2 inclusion `ℂ ⊕ ℂ ⊆ M₂(ℂ)`: a normal unital
`*`-homomorphism, a 1-morphism of `MOR` (Müger's `ι_{N,M}`). -/
def diagInclusion : NormalStarAlgHom diagAlg (fullOps C2) :=
  ⟨StarSubalgebra.inclusion fun _ _ => StarSubalgebra.mem_top, fun _ => le_rfl,
    fun _ _ => Filter.tendsto_comap.mono_left inf_le_left⟩

/-- The embedding `ℂ1 = B(ℂ²)' → B(ℂ²)` of the scalars into `M₂(ℂ)`, a 1-morphism of `MOR`. -/
def scalarsInclusion : NormalStarAlgHom (fullOps C2).commutant (fullOps C2) :=
  ⟨StarSubalgebra.inclusion fun _ _ => StarSubalgebra.mem_top, fun _ => le_rfl,
    fun _ _ => Filter.tendsto_comap.mono_left inf_le_left⟩

/-- `B(ℂ²) = M₂(ℂ)` with its Hilbert space `ℂ²`, an object of `MOR` and `BIM`. -/
def fullOpsC2Cat : VonNeumannAlgCat := ⟨C2, fullOps C2⟩

/-- `D = ℂ ⊕ ℂ` on `ℂ²`, an object of the ambient 2-category (not a factor). -/
def diagAlgCat : VonNeumannAlgCat := ⟨C2, diagAlg⟩

/-- Connes fusion `L²(D) ⊠_D L²(D) = L²(D)` over the non-trivial algebra `D = ℂ ⊕ ℂ`, with
`ξ ⊗ v = ξ v`: the unit law of `BIM` at `D`. -/
def diagSelfFusion : RelativeTensorProduct diagStd diagStd.toBimodule diagStd.toBimodule :=
  selfFusion diagStd

end Inhabitants

end VonNeumannAlgebra.StandardForm

namespace VonNeumannAlgebra.Bimodule

variable {H K : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- The `∗`-involution of `BIM` on 2-morphisms, as printed: the adjoint in `B(K, H)` of a
bimodule homomorphism `s : X ⟶ Y` is a bimodule homomorphism `Y ⟶ X` (the direction reverses). -/
theorem exists_hom_toCLM_eq_adjoint {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K}
    {X Y : Bimodule M N} (s : X ⟶ Y) :
    ∃ t : Y ⟶ X, t.toCLM = ContinuousLinearMap.adjoint s.toCLM := by
  refine ⟨⟨ContinuousLinearMap.adjoint s.toCLM, fun x => ?_, fun y => ?_⟩, rfl⟩
  · have hX : ContinuousLinearMap.adjoint (X.left (star x)) = X.left x := by
      rw [← ContinuousLinearMap.star_eq_adjoint, map_star, star_star]
    have hY : ContinuousLinearMap.adjoint (Y.left (star x)) = Y.left x := by
      rw [← ContinuousLinearMap.star_eq_adjoint, map_star, star_star]
    have h := congrArg ContinuousLinearMap.adjoint (s.comp_left (star x))
    simp only [ContinuousLinearMap.adjoint_comp, hX, hY] at h
    exact h.symm
  · have hX : ContinuousLinearMap.adjoint (X.right (star y)).unop = (X.right y).unop := by
      rw [← ContinuousLinearMap.star_eq_adjoint, map_star, MulOpposite.unop_star, star_star]
    have hY : ContinuousLinearMap.adjoint (Y.right (star y)).unop = (Y.right y).unop := by
      rw [← ContinuousLinearMap.star_eq_adjoint, map_star, MulOpposite.unop_star, star_star]
    have h := congrArg ContinuousLinearMap.adjoint (s.comp_right (star y))
    simp only [ContinuousLinearMap.adjoint_comp, hX, hY] at h
    exact h.symm

/-- Order of composition in `HOM_BIM`: `s ≫ t` is the operator composite `t ∘ s` (first `s`).
With `s = diag(1, 2)` and `t` the coordinate flip on the `ℂ`–`ℂ` bimodule `ℂ²`, `s ≫ t` sends
`e₁` to `2 e₀`; the composite in the other order would send it to `e₀`. -/
theorem comp_toCLM_diagOp_flipHom :
    Hom.toCLM (X := StandardForm.scalarBimodule StandardForm.C2)
      (Y := StandardForm.scalarBimodule StandardForm.C2)
      ((StandardForm.scalarBimoduleHom (StandardForm.diagOp ![1, 2]) ≫ StandardForm.flipHom :
        StandardForm.scalarBimodule StandardForm.C2 ⟶ StandardForm.scalarBimodule StandardForm.C2))
      (EuclideanSpace.single 1 (1 : ℂ) : StandardForm.C2) =
        (EuclideanSpace.single 0 (2 : ℂ) : StandardForm.C2) := by
  show StandardForm.flipOp (StandardForm.diagOp ![1, 2] (EuclideanSpace.single 1 1)) =
    EuclideanSpace.single 0 2
  ext i
  fin_cases i
  · simp only [StandardForm.flipOp, Fin.isValue, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, Fin.zero_eta,
      LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply, Equiv.symm_swap,
      Equiv.swap_apply_left, StandardForm.diagOp_apply, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, PiLp.single_eq_same, mul_one]
  · simp only [StandardForm.flipOp, Fin.isValue, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, Fin.mk_one,
      LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply, Equiv.symm_swap,
      Equiv.swap_apply_right, StandardForm.diagOp_apply, Matrix.cons_val_zero, ne_eq, zero_ne_one,
      not_false_eq_true, PiLp.single_eq_of_ne, mul_zero, one_ne_zero]

/-- The `∗`-involution of `HOM_BIM` is antilinear, inside the printed domain (`ℂ` is a factor):
on the `ℂ`–`ℂ` bimodule `ℂ²` the adjoint of `diag(1, i)` is a bimodule homomorphism sending `e₁`
to `-i e₁`. -/
theorem exists_hom_adjoint_diagOp_I :
    ∃ t : StandardForm.scalarBimodule StandardForm.C2 ⟶ StandardForm.scalarBimodule StandardForm.C2,
      t.toCLM = ContinuousLinearMap.adjoint
        (StandardForm.scalarBimoduleHom (StandardForm.diagOp ![1, Complex.I])).toCLM ∧
      t.toCLM (EuclideanSpace.single 1 1) = EuclideanSpace.single 1 (-Complex.I) := by
  obtain ⟨t, ht⟩ := VonNeumannAlgebra.Bimodule.exists_hom_toCLM_eq_adjoint
    (StandardForm.scalarBimoduleHom (StandardForm.diagOp ![1, Complex.I]) :
      StandardForm.scalarBimodule StandardForm.C2 ⟶ StandardForm.scalarBimodule StandardForm.C2)
  refine ⟨t, ht, ?_⟩
  rw [ht]
  show ContinuousLinearMap.adjoint (StandardForm.diagOp ![1, Complex.I])
    (EuclideanSpace.single 1 1) = _
  rw [← ContinuousLinearMap.star_eq_adjoint, StandardForm.star_diagOp]
  ext i
  fin_cases i
  · simp only [Fin.isValue, Fin.zero_eta, StandardForm.diagOp_apply, Pi.star_apply,
      Matrix.cons_val_zero, star_one, ne_eq, zero_ne_one, not_false_eq_true, PiLp.single_eq_of_ne,
      mul_zero]
  · simp only [Fin.isValue, Fin.mk_one, StandardForm.diagOp_apply, Pi.star_apply,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, RCLike.star_def, Complex.conj_I,
      PiLp.single_eq_same, mul_one]

/-- The `∗`-involution at the edge of the printed domain, on bimodules over a von Neumann algebra
that is not a factor (the source allows general von Neumann algebras for bimodules): on
`L²(ℂ ⊕ ℂ) = ℂ²` the adjoint of `diag(1, 2)` is a bimodule homomorphism, `diag(1, 2)` again. -/
theorem exists_hom_adjoint_diagHom :
    ∃ t : StandardForm.diagL2 ⟶ StandardForm.diagL2,
      t.toCLM = ContinuousLinearMap.adjoint StandardForm.diagHom.toCLM ∧
      t.toCLM = StandardForm.diagHom.toCLM := by
  obtain ⟨t, ht⟩ := VonNeumannAlgebra.Bimodule.exists_hom_toCLM_eq_adjoint
    (StandardForm.diagHom : StandardForm.diagL2 ⟶ StandardForm.diagL2)
  refine ⟨t, ht, ?_⟩
  rw [ht]
  show ContinuousLinearMap.adjoint (StandardForm.diagOp ![1, 2] :
    StandardForm.C2 →L[ℂ] StandardForm.C2) = StandardForm.diagOp ![1, 2]
  rw [← ContinuousLinearMap.star_eq_adjoint, StandardForm.star_diagOp]
  congr 1
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Pi.star_apply, Matrix.cons_val_zero, star_one]
  · simp only [Fin.mk_one, Fin.isValue, Pi.star_apply, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, star_ofNat]

/-- `Hom.adjoint` is the Hilbert-space adjoint: `⟨s* η, ξ⟩ = ⟨η, s ξ⟩`. -/
theorem Hom.inner_adjoint_apply {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K}
    {X Y : Bimodule M N} (s : X ⟶ Y) (η : Y.space) (ξ : X.space) :
    ⟪(Hom.adjoint s).toCLM η, ξ⟫_ℂ = ⟪η, s.toCLM ξ⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_left s.toCLM ξ η

/-- `Hom.adjoint` is an involution: `s** = s`. -/
theorem Hom.adjoint_adjoint {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K}
    {X Y : Bimodule M N} (s : X ⟶ Y) : Hom.adjoint (Hom.adjoint s) = s :=
  Hom.ext (ContinuousLinearMap.adjoint_adjoint s.toCLM)

/-- `Hom.adjoint` reverses the direction of vertical composition: `(s ≫ t)* = t* ≫ s*`. -/
theorem Hom.adjoint_comp {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K}
    {X Y Z : Bimodule M N} (s : X ⟶ Y) (t : Y ⟶ Z) :
    Hom.adjoint (s ≫ t) = Hom.adjoint t ≫ Hom.adjoint s :=
  Hom.ext (ContinuousLinearMap.adjoint_comp t.toCLM s.toCLM)

/-- The involution conjugates eigenvalues: there is a bimodule endomorphism `s` and a vector
`v ≠ 0` with `s v = i v` and `s* v = -i v` (on the `ℂ`–`ℂ` bimodule `ℂ²`, `s = diag(1, i)`,
`v = e₁`). -/
theorem exists_hom_adjoint_apply_eq_neg_I :
    ∃ (M : VonNeumannAlgebra ℂ) (X : Bimodule M M) (s : X ⟶ X) (v : X.space), v ≠ 0 ∧
      s.toCLM v = Complex.I • v ∧ (Hom.adjoint s).toCLM v = -Complex.I • v := by
  refine ⟨StandardForm.scalarOps, StandardForm.scalarBimodule StandardForm.C2,
    StandardForm.scalarBimoduleHom (StandardForm.diagOp ![1, Complex.I]),
    (EuclideanSpace.single 1 (1 : ℂ) : StandardForm.C2), ?_, ?_, ?_⟩
  · intro h
    have h1 := congrArg (fun v : StandardForm.C2 => v 1) h
    simp only [PiLp.single_eq_same] at h1
    exact one_ne_zero h1
  · show StandardForm.diagOp ![1, Complex.I] (EuclideanSpace.single 1 1) =
      Complex.I • (EuclideanSpace.single 1 1 : StandardForm.C2)
    ext i
    fin_cases i
    · simp only [Fin.isValue, Fin.zero_eta, StandardForm.diagOp_apply, Matrix.cons_val_zero,
        ne_eq, zero_ne_one, not_false_eq_true, PiLp.single_eq_of_ne, mul_zero, PiLp.smul_apply,
        smul_eq_mul]
    · simp only [Fin.isValue, Fin.mk_one, StandardForm.diagOp_apply, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, PiLp.single_eq_same, mul_one, PiLp.smul_apply, smul_eq_mul]
  · show ContinuousLinearMap.adjoint (StandardForm.diagOp ![1, Complex.I])
      (EuclideanSpace.single 1 1) = -Complex.I • (EuclideanSpace.single 1 1 : StandardForm.C2)
    rw [← ContinuousLinearMap.star_eq_adjoint, StandardForm.star_diagOp]
    ext i
    fin_cases i
    · simp only [Fin.isValue, Fin.zero_eta, StandardForm.diagOp_apply, Pi.star_apply,
        Matrix.cons_val_zero, star_one, ne_eq, zero_ne_one, not_false_eq_true,
        PiLp.single_eq_of_ne, mul_zero, PiLp.smul_apply, smul_eq_mul]
    · simp only [Fin.isValue, Fin.mk_one, StandardForm.diagOp_apply, Pi.star_apply,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, RCLike.star_def, Complex.conj_I,
        PiLp.single_eq_same, mul_one, PiLp.smul_apply, smul_eq_mul]

end VonNeumannAlgebra.Bimodule

namespace VonNeumannAlgebra.BimoduleTests

open StandardForm
open scoped ComplexOrder

/-- There are a standard form on a nonzero space and a fusion of its bimodule with itself: the
scalars on `ℂ`, with the nonnegative reals as cone and `ξ ⊗ v = ξ v`, linear in `ξ`. -/
theorem exists_selfFusion_nontrivial :
    ∃ (M : VonNeumannAlgebra ℂ) (S : StandardForm M), Nontrivial S.space ∧
      Nonempty (RelativeTensorProduct S S.toBimodule S.toBimodule) :=
  ⟨scalarOps, exists_nontrivial_standardForm⟩

/-- A fusion with the zero bimodule is zero. -/
theorem subsingleton_fusion_zero :
    ∀ (M : VonNeumannAlgebra ℂ) (S : StandardForm M) (Y : Bimodule M M), Subsingleton Y.space →
      ∀ F : RelativeTensorProduct S S.toBimodule Y, Subsingleton F.toBimodule.space :=
  fun _ _ _ _ F => F.subsingleton_of_subsingleton

/-- The fusion of a nonzero standard form with itself is not zero. -/
theorem nontrivial_selfFusion :
    ∀ (M : VonNeumannAlgebra ℂ) (S : StandardForm M), Nontrivial S.space →
      ∀ F : RelativeTensorProduct S S.toBimodule S.toBimodule,
        Nontrivial F.toBimodule.space := fun M S _ F => by
  obtain ⟨η, hη⟩ := exists_ne (0 : S.space)
  let e : S.boundedVectors S.toBimodule := ⟨ContinuousLinearMap.id ℂ S.space,
    mem_boundedVectors.2 fun _ => ContinuousLinearMap.ext fun _ => rfl⟩
  refine nontrivial_of_ne (F.tmul e η) 0 fun h0 => hη ?_
  have h := F.inner_tmul e e η η
  rw [h0, inner_zero_left] at h
  change 0 = ⟪η, S.rep (innerN e e) η⟫_ℂ at h
  rw [rep_innerN] at h
  have h' : ⟪η, η⟫_ℂ = 0 :=
    (h.trans (ContinuousLinearMap.adjoint_inner_right (ContinuousLinearMap.id ℂ S.space) η η)).symm
  exact inner_self_eq_zero.1 h'

/-- When all operators act from the left, only scalars act from the right. -/
theorem right_eq_smul_one_of_surjective :
    ∀ (M N : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))) (X : Bimodule M N),
      Function.Surjective X.left → ∀ y, ∃ c : ℂ, (X.right y).unop = c • 1 := fun M N X hX y => by
  by_cases h : ∀ u : X.space, u = 0
  · exact ⟨0, ContinuousLinearMap.ext fun v => (h _).trans (h _).symm⟩
  obtain ⟨u, hu⟩ := not_forall.1 h
  refine ⟨⟪u, (X.right y).unop u⟫_ℂ / ⟪u, u⟫_ℂ, ContinuousLinearMap.ext fun v => ?_⟩
  obtain ⟨x, hx⟩ := hX (InnerProductSpace.rankOne ℂ v u)
  have h := congrArg (fun A : X.space →L[ℂ] X.space => A u) (X.left_right_comm x y)
  simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hx,
    InnerProductSpace.rankOne_apply, map_smul] at h
  have hne : ⟪u, u⟫_ℂ ≠ 0 := fun h0 => hu (inner_self_eq_zero.1 h0)
  calc (X.right y).unop v = (⟪u, u⟫_ℂ)⁻¹ • (⟪u, u⟫_ℂ • (X.right y).unop v) :=
        (inv_smul_smul₀ hne _).symm
    _ = (⟪u, u⟫_ℂ)⁻¹ • (⟪u, (X.right y).unop u⟫_ℂ • v) := by rw [← h]
    _ = _ := by rw [smul_smul, inv_mul_eq_div]; rfl

/-- When all operators act from the left, only scalars commute with both actions. -/
theorem hom_eq_smul_one_of_surjective :
    ∀ (M N : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))) (X : Bimodule M N),
      Function.Surjective X.left → ∀ s : Bimodule.Hom X X, ∃ c : ℂ, s.toCLM = c • 1 :=
    fun M N X hX s => by
  by_cases h : ∀ u : X.space, u = 0
  · exact ⟨0, ContinuousLinearMap.ext fun v => (h _).trans (h _).symm⟩
  obtain ⟨u, hu⟩ := not_forall.1 h
  refine ⟨⟪u, s.toCLM u⟫_ℂ / ⟪u, u⟫_ℂ, ContinuousLinearMap.ext fun v => ?_⟩
  obtain ⟨x, hx⟩ := hX (InnerProductSpace.rankOne ℂ v u)
  have h := congrArg (fun A : X.space →L[ℂ] X.space => A u) (s.comp_left x)
  simp only [ContinuousLinearMap.comp_apply, hx, InnerProductSpace.rankOne_apply, map_smul] at h
  have hne : ⟪u, u⟫_ℂ ≠ 0 := fun h0 => hu (inner_self_eq_zero.1 h0)
  calc s.toCLM v = (⟪u, u⟫_ℂ)⁻¹ • (⟪u, u⟫_ℂ • s.toCLM v) := (inv_smul_smul₀ hne _).symm
    _ = (⟪u, u⟫_ℂ)⁻¹ • (⟪u, s.toCLM u⟫_ℂ • v) := by rw [h]
    _ = _ := by rw [smul_smul, inv_mul_eq_div]; rfl

/-- The conjugation pairs the cone positively with itself. -/
theorem inner_J_nonneg :
    ∀ (M : VonNeumannAlgebra ℂ) (S : StandardForm M),
      ∀ ξ ∈ S.cone, ∀ η ∈ S.cone, 0 ≤ ⟪S.J ξ, η⟫_ℂ := fun M S ξ hξ η hη => by
  rw [S.J_of_mem_cone ξ hξ]
  exact (S.cone_eq ▸ hξ : ξ ∈ {ξ | ∀ η ∈ S.cone, 0 ≤ ⟪ξ, η⟫_ℂ}) η hη

/-- A standard form on a nonzero space has a nonzero vector in its cone. -/
theorem exists_mem_cone_ne_zero :
    ∀ (M : VonNeumannAlgebra ℂ) (S : StandardForm M), Nontrivial S.space →
      ∃ ξ ∈ S.cone, ξ ≠ 0 := fun M S _ => by
  by_contra h
  push Not at h
  obtain ⟨v, hv⟩ := exists_ne (0 : S.space)
  refine hv (h v ?_)
  rw [S.cone_eq]
  exact fun η hη => (inner_zero_right (𝕜 := ℂ) v).symm.trans_le
    (le_of_eq (by rw [h η hη]))

open Filter Topology in
/-- A normal homomorphism does not kill all projections of a family that sums to one: one of the
projections to the axes of `ℓ²` has nonzero image. -/
theorem exists_apply_axis_ne_zero :
    ∀ (M : VonNeumannAlgebra (lp (fun _ : ℕ => ℂ) 2)) (N : VonNeumannAlgebra ℂ)
      (p : ℕ → M.toStarSubalgebra),
      (∀ n, (p n : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2) =
        InnerProductSpace.rankOne ℂ (lp.single 2 n (1 : ℂ)) (lp.single 2 n (1 : ℂ))) →
        ∀ f : NormalStarAlgHom M N, ∃ n, f (p n) ≠ 0 := fun M N p hp f => by
  by_contra h
  push Not at h
  let s : ℕ → M.toStarSubalgebra := fun k => ∑ n ∈ Finset.range k, p n
  have hcoe : ∀ k v, (s k : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2) v =
      ∑ n ∈ Finset.range k, lp.single 2 n (v n) := fun k v => by
    simp only [s, AddSubmonoidClass.coe_finsetSum, sum_apply, hp,
      InnerProductSpace.rankOne_apply, lp.inner_single_left]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← lp.single_smul]
    simp
  have hn : ∀ k, ‖(s k : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2)‖ ≤ 1 := fun k => by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    rw [hcoe, one_mul]
    have hp2 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
    refine (Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) hp2).1 ?_
    rw [lp.norm_sum_single hp2]
    exact lp.sum_rpow_le_norm_rpow hp2 v _
  have ht : Tendsto (fun k => toWOT (s k)) atTop (𝓝 (toWOT (1 : M.toStarSubalgebra))) := by
    rw [ContinuousLinearMapWOT.tendsto_iff_forall_dual_apply_tendsto]
    intro v φ
    refine ((φ.continuous.tendsto v).comp
      ((lp.hasSum_single (by norm_num) v).tendsto_sum_nat.congr fun k => (hcoe k v).symm)).congr'
      (Eventually.of_forall fun k => rfl)
  have h1 : ‖((1 : M.toStarSubalgebra) :
      lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have h0 : ∀ k, f.toStarAlgHom (s k) = 0 := fun k => by
    simp only [s, map_sum]
    exact Finset.sum_eq_zero fun n _ => h n
  have hf : Tendsto (fun k => ContinuousLinearMapWOT.ofCLM (f (s k) : ℂ →L[ℂ] ℂ)) atTop
      (𝓝 (ContinuousLinearMapWOT.ofCLM (f (1 : M.toStarSubalgebra) : ℂ →L[ℂ] ℂ))) :=
    (f.isNormal.2 1 h1).comp
      (tendsto_inf.2 ⟨tendsto_comap_iff.2 ht, tendsto_principal.2 (Eventually.of_forall hn)⟩)
  simp only [h0, map_one] at hf
  have he := tendsto_nhds_unique hf tendsto_const_nhds
  have he' : (1 : ℂ →L[ℂ] ℂ) = 0 :=
    congrArg ContinuousLinearMapWOT.toCLM he
  simpa using congrArg (fun A : ℂ →L[ℂ] ℂ => A 1) he'

end VonNeumannAlgebra.BimoduleTests

namespace VonNeumannAlgebra.StandardFormTests

open TopologicalSpace

variable {H K L : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K} {P : VonNeumannAlgebra L}

/-- Every von Neumann algebra on a separable Hilbert space has a standard form. -/
theorem nonempty_standardForm [SeparableSpace H] (M : VonNeumannAlgebra H) :
    Nonempty (StandardForm M) :=
  VonNeumannAlgebra.nonempty_standardForm M

/-- Two standard forms of an algebra are related by a unitary that respects the representations, the
conjugations, the right actions and the cones. The representations and the cones determine it. -/
theorem exists_unitary_unique (S S' : StandardForm M) :
    ∃ U : S.space ≃ₗᵢ[ℂ] S'.space,
      ((∀ x v, U (S.rep x v) = S'.rep x (U v)) ∧ (∀ v, U (S.J v) = S'.J (U v)) ∧
        (∀ y v, U ((S.right y).unop v) = (S'.right y).unop (U v)) ∧
        ∀ ξ, ξ ∈ S.cone ↔ U ξ ∈ S'.cone) ∧
      ∀ V : S.space ≃ₗᵢ[ℂ] S'.space, (∀ x v, V (S.rep x v) = S'.rep x (V v)) →
        (∀ ξ, ξ ∈ S.cone ↔ V ξ ∈ S'.cone) → V = U := by
  obtain ⟨U, h, hJ, hr, hc⟩ := S.exists_unitary S'
  exact ⟨U, ⟨h, hJ, hr, hc⟩, fun V hV hVc =>
    (S.unitary_unique S' h (fun ξ hξ => (hc ξ).1 hξ) hV hVc).symm⟩

/-- An algebra on a separable Hilbert space is in standard form there if and only if it has a cyclic
and separating vector. -/
theorem exists_standardForm_iff [SeparableSpace H] (M : VonNeumannAlgebra H) :
    (∃ (S : StandardForm M) (U : H ≃ₗᵢ[ℂ] S.space),
      ∀ (x : M.toStarSubalgebra) v, U ((x : H →L[ℂ] H) v) = S.rep x (U v)) ↔
      ∃ Ω : H, Dense {v | ∃ x ∈ M, x Ω = v} ∧ ∀ x ∈ M, x Ω = 0 → x = 0 :=
  (FurtherNotions.StandardFormVector.exists_unitary_iff M).trans <| exists_congr fun _ =>
    ⟨fun h => ⟨h.dense, fun _ => h.eq_zero⟩,
      fun h => TomitaTakesaki.IsCyclicSeparating.of_separating h.1 h.2⟩

/-- The standard space of an algebra of matrices has the dimension of the algebra. -/
theorem finrank_space [FiniteDimensional ℂ H] (S : StandardForm M) :
    Module.finrank ℂ S.space = Module.finrank ℂ M.toStarSubalgebra :=
  have : FiniteDimensional ℂ M.toStarSubalgebra :=
    .of_injective M.toStarSubalgebra.subtype.toLinearMap Subtype.val_injective
  FurtherNotions.StandardFormVector.finrank_eq S

/-- The multiples of the identity of the plane are not in standard form there: their commutant
consists of all operators. -/
theorem scalars_not_standard (M : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2)))
    (hM : ∀ x ∈ M, ∃ c : ℂ, x = c • 1) :
    ¬ ∃ (S : StandardForm M) (U : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] S.space),
      ∀ (x : M.toStarSubalgebra) v,
        U ((x : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) v) = S.rep x (U v) := by
  rintro ⟨S, U, -⟩
  have h := U.toLinearEquiv.finrank_eq.trans (finrank_space S)
  rw [finrank_euclideanSpace_fin] at h
  have h1 : Module.finrank ℂ M.toStarSubalgebra ≤ 1 := finrank_le_one 1 fun x => by
    obtain ⟨c, hc⟩ := hM x x.2
    exact ⟨c, Subtype.ext hc.symm⟩
  omega

/-- All operators on the plane are not in standard form there, but on a space of dimension four. -/
theorem finrank_space_of_forall_mem (M : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2)))
    (hM : ∀ x, x ∈ M) (S : StandardForm M) : Module.finrank ℂ S.space = 4 := by
  let e : M.toStarSubalgebra ≃ₗ[ℂ] (EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) :=
    (LinearEquiv.ofBijective M.toStarSubalgebra.subtype.toLinearMap
      ⟨Subtype.val_injective, fun x => ⟨⟨x, hM x⟩, rfl⟩⟩).trans LinearMap.toContinuousLinearMap.symm
  rw [finrank_space, e.finrank_eq, Module.finrank_linearMap, finrank_euclideanSpace_fin]

open scoped ComplexOrder in
/-- The standard form of the diagonal matrices of size two: the plane, with the conjugation of
coordinates and the vectors with nonnegative coordinates. -/
theorem exists_unitary_diagonal (S : StandardForm StandardForm.diagAlg) :
    ∃ U : S.space ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2),
      (∀ (x : StandardForm.diagAlg.toStarSubalgebra) v, U (S.rep x v) = x.1 (U v)) ∧
        (∀ v i, U (S.J v) i = star (U v i)) ∧ ∀ ξ, ξ ∈ S.cone ↔ ∀ i, 0 ≤ U ξ i := by
  obtain ⟨U, ⟨h, hJ, -, hc⟩, -⟩ := exists_unitary_unique S StandardForm.diagStd
  exact ⟨U, h, fun v i => congrArg (fun w : EuclideanSpace ℂ (Fin 2) => w i) (hJ v), hc⟩

end VonNeumannAlgebra.StandardFormTests

namespace VonNeumannAlgebra.FusionTests

variable {H K L : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K} {P : VonNeumannAlgebra L}

/-- Any two composable bimodules have a relative tensor product. -/
theorem nonempty_relativeTensorProduct (S : StandardForm N) (X : Bimodule M N) (Y : Bimodule N P) :
    Nonempty (RelativeTensorProduct S X Y) :=
  S.nonempty_relativeTensorProduct X Y

/-- Two relative tensor products of the same bimodules are isomorphic by exactly one map that takes
elementary tensors to elementary tensors. It is unitary. -/
theorem exists_iso_unique {S : StandardForm N} {X : Bimodule M N} {Y : Bimodule N P}
    (F G : RelativeTensorProduct S X Y) :
    ∃ i : F.toBimodule ≅ G.toBimodule,
      ((∀ ξ η, i.hom.toCLM (F.tmul ξ η) = G.tmul ξ η) ∧ ∀ v, ‖i.hom.toCLM v‖ = ‖v‖) ∧
      ∀ f : F.toBimodule ⟶ G.toBimodule,
        (∀ ξ η, f.toCLM (F.tmul ξ η) = G.tmul ξ η) → f = i.hom := by
  obtain ⟨e, he, i, hi⟩ := F.exists_iso G
  exact ⟨i, ⟨fun ξ η => (hi _).trans (he ξ η), fun v => by rw [hi, e.norm_map]⟩, fun f hf =>
    Bimodule.Hom.ext (F.ext_tmul fun ξ η => by rw [hf, hi, he])⟩

/-- The relative tensor product does not depend on the standard form. -/
theorem exists_iso_of_standardForm {S S' : StandardForm N} {X : Bimodule M N} {Y : Bimodule N P}
    (F : RelativeTensorProduct S X Y) (G : RelativeTensorProduct S' X Y) :
    ∃ i : F.toBimodule ≅ G.toBimodule, ∀ v, ‖i.hom.toCLM v‖ = ‖v‖ := by
  obtain ⟨e, hl, hr⟩ := RelativeTensorProduct.exists_unitary_change F G
  exact ⟨Bimodule.isoOfUnitary e hl hr, e.norm_map⟩

/-- The standard bimodule is a left unit: `x ⊠ η` corresponds to `x η`. -/
theorem exists_leftUnitor {S : StandardForm M} {X : Bimodule M N}
    (F : RelativeTensorProduct S S.toBimodule X) :
    ∃ i : F.toBimodule ≅ X, (∀ v, ‖i.hom.toCLM v‖ = ‖v‖) ∧
      ∀ (ξ : S.boundedVectors S.toBimodule) (x : M.toStarSubalgebra) η,
        S.rep x = ξ.1 → i.hom.toCLM (F.tmul ξ η) = X.left x η :=
  RelativeTensorProduct.exists_leftUnitor F

/-- The standard bimodule is a right unit: `ξ ⊠ v` corresponds to `ξ v`. -/
theorem exists_rightUnitor {S : StandardForm N} {X : Bimodule M N}
    (F : RelativeTensorProduct S X S.toBimodule) :
    ∃ i : F.toBimodule ≅ X,
      (∀ v, ‖i.hom.toCLM v‖ = ‖v‖) ∧ ∀ ξ v, i.hom.toCLM (F.tmul ξ v) = ξ.1 v :=
  RelativeTensorProduct.exists_rightUnitor F

/-- The relative tensor product is associative. -/
theorem exists_associator {J : Type u} [NormedAddCommGroup J] [InnerProductSpace ℂ J]
    [CompleteSpace J] {Q : VonNeumannAlgebra J} {S : StandardForm N} {T : StandardForm P}
    {X : Bimodule M N} {Y : Bimodule N P} {Z : Bimodule P Q} (F : RelativeTensorProduct S X Y)
    (F' : RelativeTensorProduct T F.toBimodule Z) (G : RelativeTensorProduct T Y Z)
    (G' : RelativeTensorProduct S X G.toBimodule) :
    ∃ i : F'.toBimodule ≅ G'.toBimodule, (∀ v, ‖i.hom.toCLM v‖ = ‖v‖) ∧
      ∀ (ξ : S.boundedVectors X) (η : T.boundedVectors Y) (ω : T.boundedVectors F.toBimodule) ζ,
        (∀ v, ω.1 v = F.tmul ξ (η.1 v)) → i.hom.toCLM (F'.tmul ω ζ) = G'.tmul ξ (G.tmul η ζ) :=
  F.exists_associator F' G G'

/-- Over the scalars dimensions multiply. -/
theorem finrank_of_scalars [Nontrivial K] (hN : ∀ x : N.toStarSubalgebra, ∃ c : ℂ, x = c • 1)
    {S : StandardForm N} {X : Bimodule M N} {Y : Bimodule N P} [FiniteDimensional ℂ X.space]
    [FiniteDimensional ℂ Y.space] (F : RelativeTensorProduct S X Y) :
    Module.finrank ℂ F.toBimodule.space = Module.finrank ℂ X.space * Module.finrank ℂ Y.space :=
  FurtherNotions.FusionDimension.finrank_of_isScalar hN F

/-- The square of the standard bimodule of an algebra of matrices has the dimension of the algebra:
two for the diagonal matrices of size two, and not four. -/
theorem finrank_self [FiniteDimensional ℂ H] {S : StandardForm M}
    (F : RelativeTensorProduct S S.toBimodule S.toBimodule) :
    Module.finrank ℂ F.toBimodule.space = Module.finrank ℂ M.toStarSubalgebra :=
  have : FiniteDimensional ℂ M.toStarSubalgebra :=
    .of_injective M.toStarSubalgebra.subtype.toLinearMap Subtype.val_injective
  FurtherNotions.FusionDimension.finrank_self F

end VonNeumannAlgebra.FusionTests

namespace VonNeumannAlgebra.HomTests

open Bicategory

variable {H K : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K}

/-- A unital `*`-homomorphism is normal if and only if it is ultraweakly continuous: each of its
vector functionals is the sum of the vector functionals of a square-summable family. -/
theorem exists_toStarAlgHom_eq_iff (f : M.toStarSubalgebra →⋆ₐ[ℂ] N.toStarSubalgebra) :
    (∃ ρ : NormalStarAlgHom M N, ρ.toStarAlgHom = f) ↔ ∀ η : K, ∃ (κ : Type u) (ξ : κ → H),
      Summable (fun i => ‖ξ i‖ ^ 2) ∧ ∀ x : M.toStarSubalgebra,
        HasSum (fun i => ⟪ξ i, (x : H →L[ℂ] H) (ξ i)⟫_ℂ) ⟪η, (f x : K →L[ℂ] K) η⟫_ℂ :=
  Iff.trans ⟨fun ⟨ρ, h⟩ => h ▸ ρ.isNormal, fun h => ⟨⟨f, h⟩, rfl⟩⟩
    (FurtherNotions.NormalHomLaws.isNormalMap_iff (N.toStarSubalgebra.subtype.comp f))

/-- Not every unital `*`-homomorphism is normal: the limit of the entries along a free ultrafilter
is a homomorphism from the diagonal operators on `ℓ²(ℕ)` to the scalars. -/
theorem exists_forall_toStarAlgHom_ne : ∃ (M : VonNeumannAlgebra (lp (fun _ : ℕ => ℂ) 2))
    (N : VonNeumannAlgebra ℂ) (f : M.toStarSubalgebra →⋆ₐ[ℂ] N.toStarSubalgebra),
    ∀ ρ : NormalStarAlgHom M N, ρ.toStarAlgHom ≠ f :=
  ⟨DiagonalOperators.diagonal ℕ, StandardForm.scalarOps,
    ((StarAlgHom.ofId ℂ (ℂ →L[ℂ] ℂ)).comp FurtherNotions.NormalHomLaws.singularCharacter).codRestrict
      _ fun _ => trivial, fun ρ h =>
    FurtherNotions.NormalHomLaws.not_isNormalMap_singularCharacter (by
      have h1 := ρ.isNormal
      rwa [h] at h1)⟩

/-- Every algebra has a homomorphism that acts on all entries of square-summable families. -/
theorem exists_amplification (M : VonNeumannAlgebra H) (ι : Type u) :
    ∃ (N : VonNeumannAlgebra (lp (fun _ : ι => H) 2)) (ρ : NormalStarAlgHom M N),
      ∀ (x : M.toStarSubalgebra) (v : lp (fun _ : ι => H) 2) (i : ι),
        (ρ x : lp (fun _ : ι => H) 2 →L[ℂ] lp (fun _ : ι => H) 2) v i = (x : H →L[ℂ] H) (v i) :=
  let f := (Bicommutant.ampStarAlgHom ι).comp M.toStarSubalgebra.subtype
  ⟨IsNormalMap.range f (isNormalMap_ampCLM M ι), ⟨f.codRestrict _ fun x => ⟨x, rfl⟩,
    isNormalMap_ampCLM M ι⟩, fun _ _ _ => rfl⟩

/-- Between factors every homomorphism is injective and isometric. -/
theorem injective_and_isometric (hM : M.IsFactor) [Nontrivial K] (ρ : NormalStarAlgHom M N) :
    Function.Injective ρ ∧ ∀ x, ‖(ρ x : K →L[ℂ] K)‖ = ‖(x : H →L[ℂ] H)‖ := by
  have h : Function.Injective ρ := fun x y hxy =>
    IsNormalMap.injective_of_isFactorB ρ.rep ρ.isNormalMap_rep (isFactor_iff_isFactorB.1 hM)
      (congrArg Subtype.val hxy)
  exact ⟨h, ρ.norm_apply_eq h⟩

/-- The kernel of a 2-morphism from `ρ` to `σ` is invariant under `ρ`, and its range is invariant
under `σ`. -/
theorem apply_eq_zero_and_exists_apply {ρ σ : NormalStarAlgHom M N} (t : ρ ⟶ σ)
    (x : M.toStarSubalgebra) (v : K) :
    ((t.1 : K →L[ℂ] K) v = 0 → (t.1 : K →L[ℂ] K) ((ρ x : K →L[ℂ] K) v) = 0) ∧
      ∃ w, (t.1 : K →L[ℂ] K) w = (σ x : K →L[ℂ] K) ((t.1 : K →L[ℂ] K) v) := by
  have h : ∀ v, (t.1 : K →L[ℂ] K) ((ρ x : K →L[ℂ] K) v) =
      (σ x : K →L[ℂ] K) ((t.1 : K →L[ℂ] K) v) := fun v =>
    congrArg (fun a : N.toStarSubalgebra => (a : K →L[ℂ] K) v) (t.2 x)
  exact ⟨fun hv => by rw [h, hv, map_zero], _, h v⟩

/-- Two homomorphisms are isomorphic if and only if they are unitarily equivalent. -/
theorem nonempty_iso_iff {ρ σ : NormalStarAlgHom M N} :
    Nonempty (ρ ≅ σ) ↔ ∃ u : N.toStarSubalgebra, star u * u = 1 ∧ u * star u = 1 ∧
      ∀ x, σ x = u * ρ x * star u :=
  FurtherNotions.NormalHomLaws.nonempty_iso_iff

/-- Composition with a homomorphism on the side of the source keeps an intertwiner, composition on
the side of the target applies the homomorphism to it. -/
theorem whisker_val {P Q R S : VonNeumannAlgCat.{u}} (f : P ⟶ Q) {g g' : Q ⟶ R} (t : g ⟶ g')
    (h : R ⟶ S) : (f ◁ t).1 = t.1 ∧ (t ▷ h).1 = NormalStarAlgHom.toStarAlgHom h t.1 :=
  ⟨rfl, rfl⟩

/-- The composition is strictly associative and unital: the homomorphisms form a 2-category. -/
theorem strict : Bicategory.Strict VonNeumannAlgCat.{u} where
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
  leftUnitor_eqToIso _ := rfl
  rightUnitor_eqToIso _ := rfl
  associator_eqToIso _ _ _ := rfl

/-- Two algebras are equivalent in the 2-category if and only if they are `*`-isomorphic: the
Hilbert spaces on which they act play no role. -/
theorem nonempty_equivalence_iff {P Q : VonNeumannAlgCat.{u}} :
    Nonempty (P ≌ Q) ↔ Nonempty (P.alg.toStarSubalgebra ≃⋆ₐ[ℂ] Q.alg.toStarSubalgebra) :=
  FurtherNotions.NormalHomLaws.nonempty_equivalence_iff

/-- The objects on a given Hilbert space are the unital `*`-algebras of operators that are closed in
the weak operator topology. -/
theorem exists_alg_eq_iff (S : StarSubalgebra ℂ (H →L[ℂ] H)) :
    (∃ M : VonNeumannAlgebra H, (⟨H, M⟩ : VonNeumannAlgCat.{u}).alg.toStarSubalgebra = S) ↔
      IsClosed (ContinuousLinearMapWOT.ofCLM '' (S : Set (H →L[ℂ] H)) : Set (H →WOT[ℂ] H)) :=
  FurtherNotions.NormalHomLaws.exists_toStarSubalgebra_eq_iff S

/-- An algebra is a factor if and only if its identity 1-morphism has no 2-endomorphisms except the
scalars. -/
theorem isFactor_iff {P : VonNeumannAlgCat.{u}} :
    P.alg.IsFactor ↔ ∀ t : 𝟙 P ⟶ 𝟙 P, ∃ c : ℂ, t.1 = c • 1 := by
  refine isFactor_iff_isFactorB.trans ⟨fun h t => ?_, fun h => fun z hz hz' => ?_⟩
  · obtain ⟨c, hc⟩ := h t.1 t.1.2 ((NormalStarAlgHom.mem_intertwiners_id_iff t.1).1 t.2)
    exact ⟨c, Subtype.ext hc⟩
  · obtain ⟨c, hc⟩ := h ⟨⟨z, hz⟩, (NormalStarAlgHom.mem_intertwiners_id_iff _).2 hz'⟩
    exact ⟨c, congrArg Subtype.val hc⟩

/-- The inclusion of the factors in the von Neumann algebras. -/
noncomputable def factorInclusion : FactorAlgCat.{u} ⥤ᵖ VonNeumannAlgCat.{u} where
  obj := FactorAlgCat.toVonNeumannAlgCat
  map f := f
  map₂ η := η
  mapId _ := Iso.refl _
  mapComp _ _ := Iso.refl _
  map₂_id _ := rfl
  map₂_comp _ _ := rfl
  map₂_whisker_left _ _ _ _ := ((Category.id_comp _).trans (Category.comp_id _)).symm
  map₂_whisker_right _ _ := ((Category.id_comp _).trans (Category.comp_id _)).symm
  map₂_associator f g h := by
    have h1 : ∀ {a b c d : VonNeumannAlgCat.{u}} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d),
        (α_ f g h).hom = 𝟙 ((f ≫ g) ≫ h) ≫ 𝟙 (f ≫ g) ▷ h ≫ (α_ f g h).hom ≫ f ◁ 𝟙 (g ≫ h) ≫
          𝟙 (f ≫ g ≫ h) := by simp
    exact h1 f g h
  map₂_left_unitor f := by
    have h1 : ∀ {a b : VonNeumannAlgCat.{u}} (f : a ⟶ b),
        (λ_ f).hom = 𝟙 (𝟙 a ≫ f) ≫ 𝟙 (𝟙 a) ▷ f ≫ (λ_ f).hom := by simp
    exact h1 f
  map₂_right_unitor f := by
    have h1 : ∀ {a b : VonNeumannAlgCat.{u}} (f : a ⟶ b),
        (ρ_ f).hom = 𝟙 (f ≫ 𝟙 b) ≫ f ◁ 𝟙 (𝟙 b) ≫ (ρ_ f).hom := by simp
    exact h1 f

/-- The factors form a full sub-2-category. -/
theorem factorInclusion_full : Function.Injective factorInclusion.{u}.obj ∧
    Set.range factorInclusion.{u}.obj = {P | P.alg.IsFactor} ∧
      ∀ P Q : FactorAlgCat.{u}, Function.Bijective (factorInclusion.map : (P ⟶ Q) → _) ∧
        ∀ f g : P ⟶ Q, Function.Bijective (factorInclusion.map₂ : (f ⟶ g) → _) :=
  ⟨fun P Q h => by cases P; cases Q; cases h; rfl,
    Set.ext fun P => ⟨fun ⟨Q, h⟩ => h ▸ Q.isFactor, fun h => ⟨⟨P, h⟩, rfl⟩⟩,
    fun P Q => ⟨⟨fun _ _ h => h, fun f => ⟨f, rfl⟩⟩,
      fun f g => ⟨fun _ _ h => h, fun t => ⟨t, rfl⟩⟩⟩⟩

/-- The 1-morphisms between two factors are the normal homomorphisms between them. -/
theorem factor_hom (hM : M.IsFactor) (hN : N.IsFactor) :
    ((⟨⟨H, M⟩, hM⟩ : FactorAlgCat.{u}) ⟶ ⟨⟨K, N⟩, hN⟩) = NormalStarAlgHom M N :=
  rfl

/-- There is an infinite factor: one with an isometry that is not unitary. -/
theorem exists_infinite_factor : ∃ P : VonNeumannAlgCat.{0}, P.alg.IsFactor ∧
    ∃ v ∈ P.alg, star v * v = 1 ∧ v * star v ≠ 1 :=
  FurtherNotions.NormalHomLaws.exists_isFactor_isometry

end VonNeumannAlgebra.HomTests

namespace VonNeumannAlgebra.BimoduleMapTests

variable {H K L : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K} {P : VonNeumannAlgebra L}

/-- Two bimodules are isomorphic if and only if a unitary respects both actions. -/
theorem nonempty_iso_iff {X Y : Bimodule M N} :
    Nonempty (X ≅ Y) ↔ ∃ U : X.space ≃ₗᵢ[ℂ] Y.space,
      (∀ x v, U (X.left x v) = Y.left x (U v)) ∧
        ∀ y v, U ((X.right y).unop v) = (Y.right y).unop (U v) :=
  FurtherNotions.BimoduleMaps.nonempty_iso_iff

/-- The endomorphisms of the standard bimodule are the elements of the centre. -/
theorem exists_hom_toCLM_eq_iff (S : StandardForm M) (T : S.space →L[ℂ] S.space) :
    (∃ f : S.toBimodule ⟶ S.toBimodule, f.toCLM = T) ↔
      ∃ c : M.toStarSubalgebra, (c : H →L[ℂ] H) ∈ M.commutant ∧ S.rep c = T :=
  FurtherNotions.BimoduleMaps.exists_hom_toCLM_eq_iff S T

/-- A homomorphism `ρ` from `M` to `N` makes the standard space of `N` a bimodule, on which `M` acts
through `ρ`. -/
noncomputable def standardVia (S : StandardForm N) (ρ : NormalStarAlgHom M N) : Bimodule M N where
  space := S.space
  left := S.rep.comp ρ.toStarAlgHom
  right := S.right
  left_normal := S.rep_normal.comp ρ
  right_normal := S.right_normal
  left_right_comm x y := S.toBimodule.left_right_comm (ρ x) y

/-- The morphisms between the bimodules of two homomorphisms are the intertwiners. -/
theorem exists_hom_standardVia_iff (S : StandardForm N) (ρ σ : NormalStarAlgHom M N)
    (T : S.space →L[ℂ] S.space) :
    (∃ f : standardVia S ρ ⟶ standardVia S σ, f.toCLM = T) ↔
      ∃ t : N.toStarSubalgebra, (∀ x, t * ρ x = σ x * t) ∧ S.rep t = T := by
  constructor
  · rintro ⟨f, rfl⟩
    obtain ⟨t, ht⟩ := S.mem_range_rep f.toCLM (Set.mem_centralizer_iff.2 fun z hz => by
      obtain ⟨y, rfl⟩ := (S.mem_commutant z).1 hz
      exact (f.comp_right y).symm)
    refine ⟨t, fun x => S.rep_injective ?_, ht⟩
    rw [map_mul, map_mul, ht]
    exact f.comp_left x
  · rintro ⟨t, ht, rfl⟩
    refine ⟨⟨S.rep t, fun x => ?_, fun y => ?_⟩, rfl⟩
    · exact (map_mul S.rep t (ρ x)).symm.trans
        ((congrArg S.rep (ht x)).trans (map_mul S.rep (σ x) t))
    · exact Set.mem_centralizer_iff.1 ((S.mem_commutant _).2 ⟨y, rfl⟩) _ ⟨t, rfl⟩

/-- The standard bimodule of a factor has no endomorphisms except the scalars. -/
theorem exists_toCLM_eq_smul (hM : M.IsFactor) (S : StandardForm M)
    (f : S.toBimodule ⟶ S.toBimodule) : ∃ c : ℂ, ∀ v, f.toCLM v = c • v := by
  obtain ⟨z, hz, h⟩ := (exists_hom_toCLM_eq_iff S f.toCLM).1 ⟨f, rfl⟩
  obtain ⟨c, hc⟩ := isFactor_iff_isFactorB.1 hM z z.2 hz
  obtain rfl : z = c • 1 := Subtype.ext hc
  exact ⟨c, fun v => by rw [← h, map_smul, map_one]; rfl⟩

/-- Between bimodules over factors the morphisms are the bounded maps `T` with
`T (x v y) = x (T v) y`. -/
theorem exists_toCLM_eq_iff_of_factor {P Q : FactorAlgCat.{u}}
    (X Y : Bimodule P.toVonNeumannAlgCat.alg Q.toVonNeumannAlgCat.alg)
    (T : X.space →L[ℂ] Y.space) : (∃ f : X ⟶ Y, f.toCLM = T) ↔
      ∀ x y v, T (X.left x ((X.right y).unop v)) = Y.left x ((Y.right y).unop (T v)) := by
  refine ⟨?_, fun h => ⟨⟨T, fun x => ?_, fun y => ?_⟩, rfl⟩⟩
  · rintro ⟨f, rfl⟩ x y v
    exact (DFunLike.congr_fun (f.comp_left x) _).trans
      (congrArg (Y.left x) (DFunLike.congr_fun (f.comp_right y) v))
  · ext v
    simpa using h x 1 v
  · ext v
    simpa using h 1 y v

/-- The actions of a bimodule are normal: the diagonal operators on `ℓ²(ℕ)` act on no nonzero
bimodule, from the left or from the right, by the limit of their entries along a free
ultrafilter. -/
theorem exists_character_ne : ∃ (M : VonNeumannAlgebra (lp (fun _ : ℕ => ℂ) 2))
    (χ : M.toStarSubalgebra →⋆ₐ[ℂ] ℂ), ∀ X : Bimodule M M, Nontrivial X.space →
      (∃ x, X.left x ≠ χ x • 1) ∧ ∃ y, (X.right y).unop ≠ χ y • 1 := by
  have key {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
      (hV : Nontrivial V) {f : (DiagonalOperators.diagonal ℕ).toStarSubalgebra → (V →L[ℂ] V)}
      (hf : IsNormalMap f) : ∃ x, f x ≠ FurtherNotions.NormalHomLaws.singularCharacter x • 1 := by
    by_contra! h
    obtain ⟨v, hv⟩ := exists_norm_eq V zero_le_one
    refine FurtherNotions.NormalHomLaws.not_isNormalMap_singularCharacter ?_
    convert hf.compress (ContinuousLinearMap.toSpanSingleton ℂ v)
      ((ContinuousLinearMap.norm_toSpanSingleton v).trans hv).le using 2 with x
    rw [h x, ContinuousLinearMap.adjoint_toSpanSingleton]
    refine ContinuousLinearMap.ext fun c => ?_
    simp [hv]
  exact ⟨_, _, fun X hX => ⟨key hX X.left_normal, key hX X.right_normal⟩⟩

/-- Two morphisms have a relative tensor product, given by `ξ ⊠ η ↦ f ξ ⊠ g η`. -/
theorem existsUnique_fusion {S : StandardForm N} {X X' : Bimodule M N} {Y Y' : Bimodule N P}
    (F : RelativeTensorProduct S X Y) (F' : RelativeTensorProduct S X' Y') (f : X ⟶ X')
    (g : Y ⟶ Y') : ∃! h : F.toBimodule ⟶ F'.toBimodule,
      ∀ (ξ : S.boundedVectors X) (ξ' : S.boundedVectors X') η,
        (∀ v, ξ'.1 v = f.toCLM (ξ.1 v)) → h.toCLM (F.tmul ξ η) = F'.tmul ξ' (g.toCLM η) :=
  FurtherNotions.BimoduleMaps.existsUnique_fusion F F' f g

/-- The algebras with a standard form, the bimodules with the relative tensor product and the
morphisms of bimodules are the objects, 1-morphisms and 2-morphisms of a bicategory. -/
theorem bicategory_hom {A B : BimoduleBicategory.Obj.{u}} (X Y : A ⟶ B) :
    (X ⟶ Y) = Bimodule.Hom (M := A.alg) (N := B.alg) X Y :=
  rfl

end VonNeumannAlgebra.BimoduleMapTests
