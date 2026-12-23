/-
Chosen operations at the identity defect of the trivial net.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.LineInstances
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.VerticalUnit
import Canon.Lemmas.VonNeumann.StandardForm.Basic

/-!
# Operations at the trivial net

At the identity defect of the trivial net all algebras are scalars, so every standard space is a
line through a unit vector of its cone and elementary tensors of unit vectors are unit vectors.
Hence no composite of the vacuum sector is zero.

## Main definitions

* `FieldTheoryResults.ConformalNets.TrivialOperations.smulHom`: a multiple of a morphism of sectors.

## Main results

* `VonNeumannAlgebra.StandardForm.exists_mem_cone_norm_eq_one`: a unit vector of the cone.
* `FieldTheoryResults.ConformalNets.TrivialOperations.exists_ne_zero_vertical`,
  `FieldTheoryResults.ConformalNets.TrivialOperations.exists_ne_zero_whiskerRight`,
  `FieldTheoryResults.ConformalNets.TrivialOperations.exists_ne_zero_leftUnit`: composites of the vacuum
  sector are nonzero.
-/

open CategoryTheory VonNeumannAlgebra VonNeumannAlgebra.ScalarBimodule ConformalNet
open scoped InnerProductSpace ComplexOrder

noncomputable section

namespace VonNeumannAlgebra

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : VonNeumannAlgebra H}

/-- The cone of a standard form of a nonzero algebra has a unit vector. -/
theorem StandardForm.exists_mem_cone_norm_eq_one [Nontrivial H] (S : StandardForm M) :
    ∃ e ∈ S.cone, ‖e‖ = 1 := by
  by_contra h
  push Not at h
  have h0 : ∀ ξ ∈ S.cone, ξ = 0 := fun ξ hξ => by
    by_contra h'
    refine h _ (S.smul_mem_cone (inv_nonneg.2 (norm_nonneg ξ)) hξ) ?_
    rw [norm_smul, Complex.norm_real, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 h')]
  obtain ⟨v, hv⟩ := IsScalar.exists_norm_eq_one S
  have hv0 : v = 0 := S.cone_induction (P := fun w => w = 0)
    (isClosed_eq continuous_id continuous_const) (fun a b ha hb => by rw [ha, hb, add_zero])
    (fun c a ha => by rw [ha, smul_zero]) h0 v
  rw [hv0, norm_zero] at hv
  exact zero_ne_one hv

end VonNeumannAlgebra

namespace FieldTheoryResults.ConformalNets.TrivialOperations

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

open BiInterval (standard)

/-- A morphism of sectors multiplied by a scalar. -/
def smulHom {X Y : SectorObj} (z : ℂ) (f : X ⟶ Y) : X ⟶ Y where
  src := SectorHom.src f
  tgt := SectorHom.tgt f
  upper := SectorHom.upper f
  lower := SectorHom.lower f
  toCLM := z • SectorHom.toCLM f
  comm_white J h x := by
    rw [ContinuousLinearMap.smul_comp, SectorHom.comm_white, ContinuousLinearMap.comp_smul]
  comm_black J h x := by
    rw [ContinuousLinearMap.smul_comp, SectorHom.comm_black, ContinuousLinearMap.comp_smul]
  comm_upper I h x := by
    rw [ContinuousLinearMap.smul_comp, SectorHom.comm_upper, ContinuousLinearMap.comp_smul]
  comm_lower I h x := by
    rw [ContinuousLinearMap.smul_comp, SectorHom.comm_lower, ContinuousLinearMap.comp_smul]

variable (O : Operations)

/-- The algebra of the defect is that of scalars. -/
theorem isScalar_defect : IsScalar (Line.defect.net.alg standard).alg := isScalar

/-- Its space is not zero. -/
instance : Nontrivial (Line.defect.net.alg standard).space := inferInstanceAs (Nontrivial ℂ)

/-- So is the algebra of the gap. -/
theorem isScalar_middle : IsScalar (FiniteNet.trivial.net.alg gluingInterval).alg := isScalar

/-- Its space is not zero. -/
instance : Nontrivial (FiniteNet.trivial.net.alg gluingInterval).space :=
  inferInstanceAs (Nontrivial ℂ)

/-- The vacuum sector of the defect has a unit vector. -/
theorem exists_norm_eq_one_vacuum : ∃ v : (O.vacuum Line.defect).sector.space, ‖v‖ = 1 := by
  obtain ⟨v, hv⟩ := IsScalar.exists_norm_eq_one (O.standard Line.defect)
  exact ⟨O.vacuumIso Line.defect v, (LinearIsometryEquiv.norm_map _ _).trans hv⟩

/-- **The vertical square of the vacuum sector is not zero.** -/
theorem exists_ne_zero_vertical :
    ∃ v : (O.vertical (O.vacuum Line.defect) (O.vacuum Line.defect)).sector.space, v ≠ 0 := by
  obtain ⟨e, -⟩ := O.exists_isTopUnit (O.vacuum Line.defect)
  obtain ⟨v, hv⟩ := exists_norm_eq_one_vacuum O
  refine ⟨SectorHom.toCLM e.inv v, fun h => ?_⟩
  have h' := Operations.toCLM_hom_inv e v
  rw [h, map_zero] at h'
  rw [← h', norm_zero] at hv
  exact zero_ne_one hv

/-- **The whiskered vacuum sector is not zero.** -/
theorem exists_ne_zero_whiskerRight :
    ∃ v : (O.whiskerRight (O.vacuum Line.defect) Line.defect).sector.space, v ≠ 0 := by
  let c := O.rightFusion (O.vacuum Line.defect) Line.defect
  obtain ⟨v, hv⟩ := exists_norm_eq_one_vacuum O
  obtain ⟨e, he⟩ := IsScalar.exists_norm_eq_one (O.middle FiniteNet.trivial)
  let ξ := isScalar_middle.vector (O.middle FiniteNet.trivial)
    (O.vacuum Line.defect).sector.firstBimodule e v
  refine ⟨c.iso (c.product.tmul ξ v), fun h => ?_⟩
  have h' := IsScalar.inner_tmul isScalar_middle c.product he ξ ξ v v
  rw [(LinearIsometryEquiv.map_eq_zero_iff _).1 h, inner_zero_left] at h'
  have e1 : ξ.1 e = v := by
    show ⟪e, e⟫_ℂ • v = v
    rw [inner_self_eq_norm_sq_to_K, he]
    simp
  rw [e1] at h'
  have hvv : ⟪v, v⟫_ℂ = 1 := inner_self_eq_one_of_norm_eq_one hv
  rcases mul_eq_zero.1 h'.symm with h₀ | h₀ <;>
    exact one_ne_zero (hvv.symm.trans h₀)

/-- **The left identity sector is not zero.** -/
theorem exists_ne_zero_leftUnit : ∃ v : (O.leftUnit Line.defect).sector.space, v ≠ 0 := by
  obtain ⟨-, -, H, U, -, -, ⟨S, u, -⟩, -⟩ := O.isLeftIdentity_leftUnit Line.defect
  obtain ⟨v, hv⟩ := IsScalar.exists_norm_eq_one S
  refine ⟨U (u v), fun h => ?_⟩
  have h1 := (U.norm_map (u v)).trans ((u.norm_map v).trans hv)
  rw [h, norm_zero] at h1
  exact zero_ne_one h1

end FieldTheoryResults.ConformalNets.TrivialOperations

end
