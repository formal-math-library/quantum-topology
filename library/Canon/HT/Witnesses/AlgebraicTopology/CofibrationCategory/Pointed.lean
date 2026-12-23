import Canon.AlgebraicTopology.CofibrationCategory.Pointed
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
import Mathlib.Algebra.Homology.QuasiIso

open CategoryTheory Limits HomotopicalAlgebra ZeroObject

namespace HT.Witnesses.AlgebraicTopology.CofibrationCategory.Pointed

/-- Cochain complexes of abelian groups, `ℤ`-graded. -/
abbrev Cx : Type 1 := CochainComplex (ModuleCat.{0} ℤ) ℤ

/-- The weak equivalences of `Cx`: the quasi-isomorphisms. -/
instance weakEquivalencesQuasiIso : CategoryWithWeakEquivalences Cx :=
  ⟨HomologicalComplex.quasiIso _ _⟩

/-- The cofibrations of `Cx`: the monomorphisms (degreewise injections). -/
instance cofibrationsMono : CategoryWithCofibrations Cx :=
  ⟨MorphismProperty.monomorphisms _⟩

/-- The cone functor `K ↦ mappingCone (𝟙 K)` on cochain complexes. -/
noncomputable def coneFunctor : Cx ⥤ Cx where
  obj K := CochainComplex.mappingCone (𝟙 K)
  map {K L} f := CochainComplex.mappingCone.map (𝟙 K) (𝟙 L) f f (by simp)
  map_id K := CochainComplex.mappingCone.map_id _
  map_comp f g := CochainComplex.mappingCone.map_comp _ _ _ _ _ _ _ _ _

/-- The cone inclusion `i_K = inr : K ⟶ mappingCone (𝟙 K)`. -/
noncomputable def coneInclusion : 𝟭 Cx ⟶ coneFunctor where
  app K := CochainComplex.mappingCone.inr (𝟙 K)
  naturality {K L} f := by
    dsimp [coneFunctor, CochainComplex.mappingCone.map]
    rw [CochainComplex.mappingCone.inr_desc]

/-- The mapping cone of an identity is homotopy equivalent to the zero complex. -/
noncomputable def coneHomotopyEquivZero (K : Cx) :
    HomotopyEquiv (CochainComplex.mappingCone (𝟙 K)) 0 where
  hom := 0
  inv := 0
  homotopyHomInvId :=
    (Homotopy.ofEq (by simp)).trans (CochainComplex.mappingCone.homotopyToZeroOfId K).symm
  homotopyInvHomId := Homotopy.ofEq (Subsingleton.elim _ _)

/-- Model: cochain complexes of abelian groups (quasi-isomorphisms, monomorphisms) with the cone
`Cone(K) = mappingCone (𝟙 K)` and `i_K` the inclusion of `K`. -/
noncomputable def chainComplexConeFunctor : ConeFunctor Cx where
  cone := coneFunctor
  ι := coneInclusion
  cofibrations_ι K := by
    change Mono (CochainComplex.mappingCone.inr (𝟙 K))
    refine HomologicalComplex.mono_of_mono_f _ fun p ↦ ?_
    have h := CochainComplex.mappingCone.inr_f_snd_v (𝟙 K) p
    exact mono_of_mono_fac h
  isWeaklyContractible_cone K := by
    change QuasiIso (0 : CochainComplex.mappingCone (𝟙 K) ⟶ 0)
    rw [show (0 : CochainComplex.mappingCone (𝟙 K) ⟶ 0) = (coneHomotopyEquivZero K).hom from
      Subsingleton.elim _ _]
    infer_instance

end HT.Witnesses.AlgebraicTopology.CofibrationCategory.Pointed

