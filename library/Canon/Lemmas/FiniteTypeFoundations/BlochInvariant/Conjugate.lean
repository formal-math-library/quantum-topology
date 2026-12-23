/-
Admissible data of conjugate groups.
-/
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.SignCoherence
import Canon.Lemmas.Hyperbolic.IdealMoebius

/-!
# The class does not depend on the group in its conjugacy class

The isometry of a Möbius transformation carries admissible data of a group to admissible data of
the conjugate group. The cross-ratios are unchanged, and so are the signs: a lifted tetrahedron is
embedded on its interior in hyperbolic space, where the isometry has degree `1`.

## Main results

* `Hyperbolic.AdmissibleData.conj`: the transported data.
* `Hyperbolic.CompleteStructure.blochClass_eq_of_isConjugate`
-/

noncomputable section

open Set Topology TopManifold FiniteTypeFoundations.LocalDegree Filter
open scoped MatrixGroups OnePoint

namespace Hyperbolic

variable {Γ Γ' : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)} {A : SL(2, ℂ)}

/-- Conjugation carries the matrices of one group to those of the conjugate group. -/
theorem moebius_mem_iff_conj_mem (h : Γ' = Γ.map (MulAut.conj (moebius A)).toMonoidHom)
    (k : SL(2, ℂ)) : moebius k ∈ Γ ↔ moebius (A * k * A⁻¹) ∈ Γ' := by
  rw [h, map_mul, map_mul, map_inv]
  exact (Subgroup.mem_map_iff_mem (MulAut.conj (moebius A)).injective).symm

/-- A group is conjugate to its conjugate by the inverse. -/
theorem eq_map_conj_inv (h : Γ' = Γ.map (MulAut.conj (moebius A)).toMonoidHom) :
    Γ = Γ'.map (MulAut.conj (moebius A⁻¹)).toMonoidHom := by
  ext γ
  simp [h, Subgroup.mem_map, map_inv, mul_assoc]

/-- The projection to the cusp compactification of the conjugate group, after the isometry. -/
def CuspCompactification.conjMap (h : Γ' = Γ.map (MulAut.conj (moebius A)).toMonoidHom) :
    C(CuspCompactification Γ, CuspCompactification Γ') where
  toFun := Quot.lift
    (fun x => CuspCompactification.mk (CuspidalHalfSpace.map A (moebius_mem_iff_conj_mem h) x))
    fun x y hxy => by
      rcases x with x | p <;> rcases y with y | q
      · obtain ⟨γ, hγ, rfl⟩ := hxy
        refine Quot.sound ⟨MulAut.conj (moebius A) γ, h ▸ ⟨γ, hγ, rfl⟩, ?_⟩
        show moebius A (γ ((moebius A).symm (moebius A x))) = moebius A (γ x)
        rw [IsometryEquiv.symm_apply_apply]
      · exact hxy.elim
      · exact hxy.elim
      · obtain ⟨g, hg, e⟩ := hxy
        refine Quot.sound ⟨A * g * A⁻¹, (moebius_mem_iff_conj_mem h g).1 hg, ?_⟩
        show moebiusAtInfinity (A * g * A⁻¹) (moebiusAtInfinity A p.1) = moebiusAtInfinity A q.1
        rw [moebiusAtInfinity_mul, moebiusAtInfinity_mul, moebiusAtInfinity_inv_apply, e]
  continuous_toFun := continuous_quot_lift _ (continuous_quot_mk.comp (ContinuousMap.continuous _))

/-- Two inverse maps of the enlarged spaces. -/
theorem CuspidalHalfSpace.map_inv_map (h₁ : ∀ k, moebius k ∈ Γ ↔ moebius (A * k * A⁻¹) ∈ Γ')
    (h₂ : ∀ k, moebius k ∈ Γ' ↔ moebius (A⁻¹ * k * A⁻¹⁻¹) ∈ Γ) (x : CuspidalHalfSpace Γ) :
    map A⁻¹ h₂ (map A h₁ x) = x := by
  rcases x with x | p
  · refine congrArg Sum.inl ?_
    rw [map_inv]
    exact (moebius A).symm_apply_apply x
  · exact congrArg Sum.inr (Subtype.ext (moebiusAtInfinity_inv_apply A p.1))

/-- Two inverse maps of the enlarged spaces, in the other order. -/
theorem CuspidalHalfSpace.map_map_inv (h₁ : ∀ k, moebius k ∈ Γ ↔ moebius (A * k * A⁻¹) ∈ Γ')
    (h₂ : ∀ k, moebius k ∈ Γ' ↔ moebius (A⁻¹ * k * A⁻¹⁻¹) ∈ Γ) (x : CuspidalHalfSpace Γ') :
    map A h₁ (map A⁻¹ h₂ x) = x := by
  rcases x with x | p
  · refine congrArg Sum.inl ?_
    rw [map_inv]
    exact (moebius A).apply_symm_apply x
  · refine congrArg Sum.inr (Subtype.ext ?_)
    simpa using moebiusAtInfinity_inv_apply A⁻¹ p.1

/-- Conjugate groups have homeomorphic cusp compactifications. -/
def CuspCompactification.conjHomeomorph (h : Γ' = Γ.map (MulAut.conj (moebius A)).toMonoidHom) :
    CuspCompactification Γ ≃ₜ CuspCompactification Γ' where
  toFun := conjMap h
  invFun := conjMap (eq_map_conj_inv h)
  left_inv := Quot.ind fun x => congrArg CuspCompactification.mk
    (CuspidalHalfSpace.map_inv_map _ _ x)
  right_inv := Quot.ind fun x => congrArg CuspCompactification.mk
    (CuspidalHalfSpace.map_map_inv _ _ x)
  continuous_toFun := (conjMap h).continuous
  continuous_invFun := (conjMap (eq_map_conj_inv h)).continuous

/-- A conjugate of a torsion-free Kleinian group is one. -/
theorem _root_.FiniteTypeFoundations.IsTorsionFreeKleinian.conj
    (h : Γ' = Γ.map (MulAut.conj (moebius A)).toMonoidHom)
    (hΓ : FiniteTypeFoundations.IsTorsionFreeKleinian Γ) :
    FiniteTypeFoundations.IsTorsionFreeKleinian Γ' where
  le_range := fun γ hγ => by
    rw [h] at hγ
    obtain ⟨δ, hδ, rfl⟩ := hγ
    obtain ⟨k, rfl⟩ := hΓ.le_range hδ
    exact ⟨A * k * A⁻¹, by simp⟩
  free := fun γ hγ p hp => by
    rw [h] at hγ
    obtain ⟨δ, hδ, rfl⟩ := hγ
    have e : δ = 1 := hΓ.free δ hδ ((moebius A).symm p) <|
      (moebius A).injective (hp.trans ((moebius A).apply_symm_apply p).symm)
    rw [e]
    exact map_one _
  properlyDiscontinuous := fun c r => by
    refine ((hΓ.properlyDiscontinuous ((moebius A).symm c) r).image
      (MulAut.conj (moebius A))).subset ?_
    rintro γ ⟨hγ, x, ⟨y, hy, hxy⟩, hx⟩
    rw [h] at hγ
    obtain ⟨δ, hδ, rfl⟩ := hγ
    refine ⟨δ, ⟨hδ, (moebius A).symm x, ⟨(moebius A).symm y, ?_, ?_⟩, ?_⟩, rfl⟩
    · rw [Metric.mem_closedBall, (moebius A).symm.isometry.dist_eq]
      exact hy
    · rw [← hxy]
      exact ((moebius A).symm_apply_apply _).symm
    · rw [Metric.mem_closedBall, (moebius A).symm.isometry.dist_eq]
      exact hx

/-- **The isometry of a Möbius transformation carries admissible data to admissible data of the
conjugate group.** -/
def AdmissibleData.conj (h : Γ' = Γ.map (MulAut.conj (moebius A)).toMonoidHom)
    (D : AdmissibleData Γ) : AdmissibleData Γ' where
  gluing := D.gluing
  homeo := D.homeo.trans (CuspCompactification.conjHomeomorph h)
  idealization :=
    { regime := D.idealization.regime.conj h
      lift := fun t x => moebius A (D.idealization.lift t x)
      continuousOn_lift := fun t =>
        (moebius A).continuous.comp_continuousOn (D.idealization.continuousOn_lift t)
      lift_spec := fun t x hx =>
        congrArg (CuspCompactification.conjHomeomorph h) (D.idealization.lift_spec t x hx)
      point := fun t i => moebiusAtInfinity A (D.idealization.point t i)
      distinct := fun t =>
        (MulAction.injective (Matrix.SpecialLinearGroup.toGL A)).comp (D.idealization.distinct t)
      tendsto_lift := fun t i => (D.idealization.tendsto_lift t i).imp
        (tendsto_smul_idealNhds A _).comp fun ⟨p, hp⟩ =>
          ⟨moebius A p, ((moebius A).continuous.tendsto p).comp hp⟩
      exists_glue := fun a => by
        obtain ⟨g, hg, hgl, hgp⟩ := D.idealization.exists_glue a
        refine ⟨A * g * A⁻¹, (moebius_mem_iff_conj_mem h g).1 hg, fun x hx => ?_, fun j => ?_⟩
        · rw [← hgl x hx, ← IsometryEquiv.mul_apply, ← IsometryEquiv.mul_apply, ← map_mul,
            ← map_mul, inv_mul_cancel_right]
        · rw [← hgp j, ← moebiusAtInfinity_mul, ← moebiusAtInfinity_mul, inv_mul_cancel_right] }

namespace AdmissibleData

/-- The signs of the transported data are the signs of the data. -/
theorem sign_conj (h : Γ' = Γ.map (MulAut.conj (moebius A)).toMonoidHom) (D : AdmissibleData Γ)
    (t : Fin D.gluing.numTet) : (D.conj h).sign t = D.sign t := by
  obtain ⟨hs, hdeg⟩ := D.simplexSign_lift t
  obtain ⟨hs', hdeg'⟩ := (D.conj h).simplexSign_lift t
  let u : E3 := !₂[1 / 4, 1 / 4, 1 / 4]
  have hu : u ∈ openSimplex := mem_openSimplex_iff.2 fun k => by
    fin_cases k <;> norm_num [u, bary, Fin.sum_univ_three, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
  have h2 := carries_comp_degree (b := 1) (hdeg u hu) (g := coordMap (moebius A)) (by
    rw [one_smul]
    exact carries_moebius A _)
  rw [mul_one] at h2
  exact degree_unique hs' hs (hdeg' u hu) (h2.congr (.of_forall fun v => coordMap_apply _ _))

/-- **The transported data have the same shapes.** -/
theorem shape_conj (h : Γ' = Γ.map (MulAut.conj (moebius A)).toMonoidHom) (D : AdmissibleData Γ)
    (t : Fin D.gluing.numTet) : (D.conj h).idealization.shape t = D.idealization.shape t :=
  Subtype.ext (crossRatio_moebiusAtInfinity _ _ _ _ _)

/-- **The transported data have the same class.** -/
theorem blochClass_conj (h : Γ' = Γ.map (MulAut.conj (moebius A)).toMonoidHom)
    (D : AdmissibleData Γ) :
    (D.conj h).idealization.blochClass = D.idealization.blochClass := by
  show ∑ t : Fin D.gluing.numTet,
      (D.conj h).sign t • PreBloch.Group.symbol ((D.conj h).idealization.shape t) =
    ∑ t : Fin D.gluing.numTet, D.sign t • PreBloch.Group.symbol (D.idealization.shape t)
  exact Finset.sum_congr rfl fun t _ =>
    congrArg₂ (· • ·) (D.sign_conj h t) (congrArg PreBloch.Group.symbol (D.shape_conj h t))

end AdmissibleData

/-- A conjugate of an oriented structure is oriented. -/
theorem CompleteStructure.IsOriented.of_isConjugate {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {S : CompleteStructure X} {T : CompleteStructure Y} (hS : S.IsOriented)
    (h : S.IsConjugate T) : T.IsOriented := by
  obtain ⟨g, hg⟩ := h
  intro γ hγ
  rw [hg] at hγ
  obtain ⟨δ, hδ, rfl⟩ := hγ
  obtain ⟨k, rfl⟩ := hS hδ
  exact ⟨g * k * g⁻¹, by simp⟩

/-- **The class does not depend on the group in its conjugacy class**, as it does not depend on
the data of one group. -/
theorem CompleteStructure.blochClass_eq_of_isConjugate {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {S : CompleteStructure X} {T : CompleteStructure Y}
    (hindep : ∀ D D' : AdmissibleData S.Γ, D.idealization.blochClass = D'.idealization.blochClass)
    (h : S.IsConjugate T) (D : AdmissibleData S.Γ) (D' : AdmissibleData T.Γ) :
    D'.idealization.blochClass = D.idealization.blochClass := by
  obtain ⟨A, hA⟩ := h
  rw [← D'.blochClass_conj (eq_map_conj_inv hA)]
  exact hindep _ D

end Hyperbolic

end
