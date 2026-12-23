/-
The zero defect and zero sectors.
-/
import Canon.ConformalNet.Fusion
import Canon.ConformalNet.Trivial
import Canon.Lemmas.ConformalNet.Coercions
import Canon.Lemmas.VonNeumann.ScalarBimodule
import Canon.Lemmas.ConformalNet.LineSector

/-!
# The zero defect

The zero algebra gives a defect between trivial nets, and the zero space a sector between any two
defects. A fusion with a zero factor is zero.

## Main definitions

* `ConformalNet.ZeroDefect.zeroDefect`, `ConformalNet.ZeroDefect.zeroSector`: both.
* `ConformalNet.ZeroDefect.zeroFusion`: the fusion of the trivial identity defect with the zero
  defect.
-/

open VonNeumannAlgebra VonNeumannAlgebra.ScalarBimodule
open scoped InnerProductSpace ComplexOrder

noncomputable section

namespace ConformalNet.ZeroDefect

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

/-- The zero space. -/
abbrev Z0 : Type := EuclideanSpace ℂ (Fin 0)

/-- The zero algebra. -/
def zeroAlgebra : VonNeumannAlgCat.{0} where
  space := Z0
  alg :=
    { toStarSubalgebra := ⊤
      centralizer_centralizer' := by
        refine Set.Subset.antisymm (fun x _ => Set.mem_univ x) ?_
        exact fun x hx => Set.mem_centralizer_iff.2 fun _ _ => Subsingleton.elim _ _ }

/-- It has one element. -/
theorem subsingleton_zeroAlgebra : Subsingleton zeroAlgebra.Elements :=
  ⟨fun _ _ => Subtype.ext (ContinuousLinearMap.ext fun _ => Subsingleton.elim (α := Z0) _ _)⟩

/-- The representation on the zero space. -/
def zeroRep (M : VonNeumannAlgCat.{0}) : M.Elements →⋆ₐ[ℂ] (Z0 →L[ℂ] Z0) where
  toFun _ := 0
  map_one' := ContinuousLinearMap.ext fun _ => Subsingleton.elim (α := Z0) _ _
  map_mul' _ _ := (mul_zero _).symm
  map_zero' := rfl
  map_add' _ _ := (add_zero _).symm
  commutes' _ := ContinuousLinearMap.ext fun _ => Subsingleton.elim (α := Z0) _ _
  map_star' _ := (star_zero _).symm

/-- It is normal. -/
theorem isNormalMap_zeroRep (M : VonNeumannAlgCat.{0}) : IsNormalMap fun x => zeroRep M x :=
  ⟨fun _ => norm_zero.trans_le (norm_nonneg _), fun _ _ => tendsto_const_nhds⟩

/-- The zero map into the zero algebra is oriented either way. -/
theorem isOrientedHom_zero {M : VonNeumannAlgCat.{0}} (p : Prop) :
    IsOrientedHom p (0 : M.Elements →ₗ[ℂ] zeroAlgebra.Elements) :=
  ⟨subsingleton_zeroAlgebra.elim _ _, fun _ => subsingleton_zeroAlgebra.elim _ _,
    fun _ _ _ => subsingleton_zeroAlgebra.elim _ _, fun _ _ _ => subsingleton_zeroAlgebra.elim _ _,
    isNormalMap_zeroRep M⟩

/-- The zero defect between trivial nets. -/
def zeroDefect : BicolouredNet Net.trivial Net.trivial where
  alg _ := zeroAlgebra
  map _ := 0
  white _ := 0
  black _ := 0
  map_oriented _ := isOrientedHom_zero _
  white_oriented _ := isOrientedHom_zero _
  black_oriented _ := isOrientedHom_zero _
  map_injective _ _ _ _ := subsingleton_zeroAlgebra.elim _ _
  map_id _ _ := subsingleton_zeroAlgebra.elim _ _
  map_comp _ _ _ := subsingleton_zeroAlgebra.elim _ _
  white_comp _ _ _ := rfl
  black_comp _ _ _ := rfl
  map_white _ _ _ := subsingleton_zeroAlgebra.elim _ _
  map_black _ _ _ := subsingleton_zeroAlgebra.elim _ _

/-- The zero standard form. -/
def zeroStandard : StandardForm zeroAlgebra.alg where
  space := Z0
  rep := zeroRep zeroAlgebra
  rep_injective _ _ _ := subsingleton_zeroAlgebra.elim _ _
  rep_normal := isNormalMap_zeroRep zeroAlgebra
  mem_range_rep _ _ := ⟨0, ContinuousLinearMap.ext fun _ => Subsingleton.elim (α := Z0) _ _⟩
  J := { LinearIsometryEquiv.refl ℂ Z0 with
    map_smul' := fun _ _ => Subsingleton.elim (α := Z0) _ _ }
  J_J _ := rfl
  cone := Set.univ
  cone_eq := (Set.eq_univ_of_forall fun ξ η _ => by
    rw [Subsingleton.elim (α := Z0) ξ 0, inner_zero_left]).symm
  right :=
    { toFun := fun _ => MulOpposite.op 0
      map_one' := MulOpposite.unop_injective
        (ContinuousLinearMap.ext fun _ => Subsingleton.elim (α := Z0) _ _)
      map_mul' := fun _ _ => (mul_zero _).symm
      map_zero' := rfl
      map_add' := fun _ _ => (add_zero _).symm
      commutes' := fun _ => MulOpposite.unop_injective
        (ContinuousLinearMap.ext fun _ => Subsingleton.elim (α := Z0) _ _)
      map_star' := fun _ => (star_zero _).symm }
  right_apply _ _ := Subsingleton.elim (α := Z0) _ _
  right_normal := isNormalMap_zeroRep zeroAlgebra
  mem_commutant _ := iff_of_true
    (Set.mem_centralizer_iff.2 fun _ _ => ContinuousLinearMap.ext fun _ =>
      Subsingleton.elim (α := Z0) _ _)
    ⟨0, ContinuousLinearMap.ext fun _ => Subsingleton.elim (α := Z0) _ _⟩
  right_of_mem_center _ _ := rfl
  J_of_mem_cone _ _ := Subsingleton.elim (α := Z0) _ _
  mul_right_mem_cone _ _ _ := Set.mem_univ _

/-- A set of operators on the zero space generates the zero algebra. -/
theorem isGeneratedBy_zero {S : Set (Z0 →L[ℂ] Z0)} (h : S.Nonempty) :
    zeroAlgebra.alg.IsGeneratedBy S := by
  refine ⟨fun _ _ => StarSubalgebra.mem_top, fun Q hQ z _ => ?_⟩
  obtain ⟨s, hs⟩ := h
  rw [show z = s from ContinuousLinearMap.ext fun _ => Subsingleton.elim (α := Z0) _ _]
  exact hQ hs

/-- The zero algebra gives a defect. -/
theorem isDefect_zeroDefect : zeroDefect.IsDefect where
  locality_white _ _ _ _ _ := subsingleton_zeroAlgebra.elim _ _
  locality_black _ _ _ _ _ := subsingleton_zeroAlgebra.elim _ _
  locality_white_white _ _ _ _ _ := subsingleton_zeroAlgebra.elim _ _
  locality_black_black _ _ _ _ _ := subsingleton_zeroAlgebra.elim _ _
  locality_white_black _ _ _ _ := subsingleton_zeroAlgebra.elim _ _
  additivity _ _ _ := isGeneratedBy_zero ⟨0, Or.inl ⟨0, rfl⟩⟩
  additivity_white _ _ _ := isGeneratedBy_zero ⟨0, Or.inl ⟨0, rfl⟩⟩
  additivity_black _ _ _ := isGeneratedBy_zero ⟨0, Or.inl ⟨0, rfl⟩⟩
  vacuumSectorLo _ _ _ _ _ := ⟨zeroStandard, act Z0, isNormalMap_act Z0,
    fun _ => ContinuousLinearMap.ext fun _ => Subsingleton.elim (α := Z0) _ _,
    fun _ => ContinuousLinearMap.ext fun _ => Subsingleton.elim (α := Z0) _ _⟩
  vacuumSectorHi _ _ _ _ _ := ⟨zeroStandard, act Z0, isNormalMap_act Z0,
    fun _ => ContinuousLinearMap.ext fun _ => Subsingleton.elim (α := Z0) _ _,
    fun _ => ContinuousLinearMap.ext fun _ => Subsingleton.elim (α := Z0) _ _⟩

/-- A product with a zero factor is zero. -/
def zeroProduct {H K L : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K} {P : VonNeumannAlgebra L}
    (S : StandardForm N) (X : Bimodule M N) (Y : Bimodule N P) (Z : Bimodule M P)
    (hZ : Subsingleton Z.space) (h : Subsingleton X.space ∨ Subsingleton Y.space) :
    RelativeTensorProduct S X Y where
  toBimodule := Z
  tmul _ _ := 0
  inner_tmul ξ ξ' η η' := by
    rw [inner_zero_left]
    rcases h with hX | hY
    · have e : StandardForm.innerN ξ ξ' = 0 := S.rep_injective <| by
        rw [StandardForm.rep_innerN, map_zero,
          show (ξ' : S.space →L[ℂ] X.space) = 0 from
            ContinuousLinearMap.ext fun _ => hX.elim _ _, ContinuousLinearMap.comp_zero]
      rw [e, map_zero, zero_apply, inner_zero_right]
    · rw [show η = 0 from hY.elim _ _, inner_zero_left]
  dense_span := dense_iff_closure_eq.2 (Set.eq_univ_of_forall fun x => subset_closure
    (by rw [hZ.elim x 0]; exact Submodule.zero_mem _))
  left_tmul _ _ _ _ _ := hZ.elim _ _
  tmul_right _ _ _ := hZ.elim _ _

/-- The zero sector between two defects. -/
def zeroSector {A B : Net} (D E : BicolouredNet A B) : Sector D E where
  space := EuclideanSpace ℂ (Fin 0)
  white _ _ := zeroRep _
  black _ _ := zeroRep _
  upper _ _ := zeroRep _
  lower _ _ := zeroRep _
  white_normal _ _ := isNormalMap_zeroRep _
  black_normal _ _ := isNormalMap_zeroRep _
  upper_normal _ _ := isNormalMap_zeroRep _
  lower_normal _ _ := isNormalMap_zeroRep _
  white_incl _ _ _ _ _ := rfl
  black_incl _ _ _ _ _ := rfl
  upper_incl _ _ _ _ _ := rfl
  lower_incl _ _ _ _ _ := rfl
  upper_white _ _ _ _ := rfl
  upper_black _ _ _ _ := rfl
  lower_white _ _ _ _ := rfl
  lower_black _ _ _ _ := rfl
  white_white_comm _ _ _ _ _ := rfl
  black_black_comm _ _ _ _ _ := rfl
  white_black_comm _ _ _ _ := rfl
  white_upper_comm _ _ _ _ _ := rfl
  black_upper_comm _ _ _ _ _ := rfl
  white_lower_comm _ _ _ _ _ := rfl
  black_lower_comm _ _ _ _ _ := rfl
  upper_lower_comm _ _ _ _ _ _ := rfl

/-- A vertical fusion in which a factor is zero. -/
theorem isVerticalFusion_zero {A B : Net} {D E F : BicolouredNet A B} (H : Sector D E)
    (K : Sector E F)
    (S : StandardForm (E.alg BiInterval.standard).alg)
    (h : Subsingleton H.space ∨ Subsingleton K.space) :
    Sector.IsVerticalFusion H K (zeroSector D F) := by
  exact ⟨S, zeroProduct S H.toBimodule K.toBimodule (zeroSector D F).toBimodule
    (inferInstance : Subsingleton Z0) h, LinearIsometryEquiv.refl ℂ _, fun _ _ => rfl,
    fun _ _ => rfl⟩

/-- Right scalars on the zero space. -/
def actZero (M : VonNeumannAlgCat.{0}) : M.Elements →⋆ₐ[ℂ] (Z0 →L[ℂ] Z0)ᵐᵒᵖ where
  toFun _ := MulOpposite.op 0
  map_one' := MulOpposite.unop_injective
    (ContinuousLinearMap.ext fun _ => Subsingleton.elim (α := Z0) _ _)
  map_mul' _ _ := (mul_zero _).symm
  map_zero' := rfl
  map_add' _ _ := (add_zero _).symm
  commutes' _ := MulOpposite.unop_injective
    (ContinuousLinearMap.ext fun _ => Subsingleton.elim (α := Z0) _ _)
  map_star' _ := (star_zero _).symm


/-- The zero bimodule. -/
def zeroBimodule (M P : VonNeumannAlgCat.{0}) : Bimodule M.alg P.alg where
  space := Z0
  left := zeroRep M
  right := actZero P
  left_normal := isNormalMap_zeroRep M
  right_normal := isNormalMap_zeroRep P
  left_right_comm _ _ := ContinuousLinearMap.ext fun _ => Subsingleton.elim (α := Z0) _ _

/-- The fusion of the trivial identity defect with the zero defect is zero. -/
def zeroFusion : BicolouredNet.Fusion (BicolouredNet.identity Net.trivial) zeroDefect
    zeroDefect where
  left _ :=
    { toStarAlgHom :=
        { toFun := fun _ => 0
          map_one' := subsingleton_zeroAlgebra.elim _ _
          map_mul' := fun _ _ => subsingleton_zeroAlgebra.elim _ _
          map_zero' := rfl
          map_add' := fun _ _ => subsingleton_zeroAlgebra.elim _ _
          commutes' := fun _ => subsingleton_zeroAlgebra.elim _ _
          map_star' := fun _ => subsingleton_zeroAlgebra.elim _ _ }
      isNormal := isNormalMap_zeroRep scalarAlgebra }
  right _ := NormalStarAlgHom.id _
  left_natural _ _ _ _ := subsingleton_zeroAlgebra.elim _ _
  right_natural _ _ _ _ := subsingleton_zeroAlgebra.elim _ _
  left_white _ _ _ _ := subsingleton_zeroAlgebra.elim _ _
  right_black _ _ _ _ := subsingleton_zeroAlgebra.elim _ _
  generate _ := isGeneratedBy_zero ⟨0, Or.inr ⟨0, rfl⟩⟩
  realised := by
    let H : Sector (BicolouredNet.identity Net.trivial) (BicolouredNet.identity Net.trivial) :=
        lineSector₀
    let K : Sector zeroDefect zeroDefect := zeroSector zeroDefect zeroDefect
    let G : Sector.Gluing H K := ⟨standard, zeroProduct standard H.firstBimodule K.secondBimodule
      (zeroBimodule scalarAlgebra zeroAlgebra) (inferInstance : Subsingleton Z0)
      (Or.inr (inferInstance : Subsingleton Z0))⟩
    have hG : Subsingleton G.space := (inferInstance : Subsingleton Z0)
    exact ⟨H, K,
      ⟨standard, LinearIsometryEquiv.refl ℂ _, fun _ _ => rfl, fun _ _ => rfl⟩,
      ⟨zeroStandard, LinearIsometryEquiv.refl ℂ _,
        fun _ _ => Subsingleton.elim (α := Z0) _ _, fun _ _ => Subsingleton.elim (α := Z0) _ _⟩,
      G, zeroRep zeroAlgebra, fun _ _ _ => subsingleton_zeroAlgebra.elim _ _,
      isNormalMap_zeroRep zeroAlgebra,
      fun _ _ _ _ _ => hG.elim _ _, fun _ _ _ => hG.elim _ _⟩

end ConformalNet.ZeroDefect
