import Canon.AlgebraicTopology.TQFT.FiniteGauge.Untwisted


open CategoryTheory
open scoped ENNReal

noncomputable section

namespace DijkgraafWitten.UntwistedFurtherChecks

section Conj

variable {Γ : Type*} [Group Γ] {π : Type*} [Monoid π]

theorem conjAct_smul_eq_self_iff (m : ConjAct Γ) (ρ : π →* Γ) :
    m • ρ = ρ ↔ ∀ a, ρ a * ConjAct.ofConjAct m = ConjAct.ofConjAct m * ρ a := by
  constructor
  · intro h a
    have h' : ConjAct.ofConjAct m * ρ a * (ConjAct.ofConjAct m)⁻¹ = ρ a := DFunLike.congr_fun h a
    rw [mul_inv_eq_iff_eq_mul] at h'
    exact h'.symm
  · intro h
    ext a
    show ConjAct.ofConjAct m * ρ a * (ConjAct.ofConjAct m)⁻¹ = ρ a
    rw [← h a, mul_inv_cancel_right]

theorem map_stabilizer_eq_centralizer (ρ : π →* Γ) :
    (MulAction.stabilizer (ConjAct Γ) ρ).map (ConjAct.ofConjAct : ConjAct Γ ≃* Γ).toMonoidHom =
      Subgroup.centralizer (Set.range ρ) := by
  ext g
  rw [Subgroup.mem_map_equiv, MulAction.mem_stabilizer_iff, conjAct_smul_eq_self_iff,
    Subgroup.mem_centralizer_iff, Set.forall_mem_range]
  rfl

def autMulEquivStabilizer (x : ActionCategory (ConjAct Γ) (π →* Γ)) :
    Aut x ≃* MulAction.stabilizer (ConjAct Γ) x.back where
  toFun i := ⟨i.hom.1, i.hom.2⟩
  invFun m := (Groupoid.isoEquivHom x x).symm ⟨m.1, m.2⟩
  left_inv _ := Iso.ext rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

theorem autMulEquivStabilizer_apply (ρ : π →* Γ)
    (i : Aut (ActionCategory.objEquiv (ConjAct Γ) (π →* Γ) ρ)) :
    ((autMulEquivStabilizer _ i : MulAction.stabilizer (ConjAct Γ) ρ) : ConjAct Γ) =
      (Aut.toEnd _ i).1 :=
  rfl

def autMulEquivCentralizer (ρ : π →* Γ) :
    Aut (ActionCategory.objEquiv (ConjAct Γ) (π →* Γ) ρ) ≃* Subgroup.centralizer (Set.range ρ) :=
  (autMulEquivStabilizer _).trans
    (((ConjAct.ofConjAct : ConjAct Γ ≃* Γ).subgroupMap _).trans
      (MulEquiv.subgroupCongr (map_stabilizer_eq_centralizer ρ)))

theorem autMulEquivCentralizer_apply (ρ : π →* Γ)
    (i : Aut (ActionCategory.objEquiv (ConjAct Γ) (π →* Γ) ρ)) :
    (autMulEquivCentralizer ρ i : Γ) = ConjAct.ofConjAct i.hom.1 :=
  rfl

theorem isoClassMass_mk_eq_inv_card_centralizer (ρ : π →* Γ) :
    isoClassMass (Quotient.mk _ (ActionCategory.objEquiv (ConjAct Γ) (π →* Γ) ρ)) =
      ((ENat.card (Subgroup.centralizer (Set.range ρ)) : ℕ∞) : ℝ≥0∞)⁻¹ := by
  obtain ⟨e⟩ := Quotient.mk_out (s := isIsomorphicSetoid (ActionCategory (ConjAct Γ) (π →* Γ)))
    (ActionCategory.objEquiv (ConjAct Γ) (π →* Γ) ρ)
  rw [isoClassMass, autMass, ENat.card_congr (Iso.conjAut e).toEquiv,
    ENat.card_congr (autMulEquivCentralizer ρ).toEquiv]

theorem isoClassMass_mk_eq_inv_natCard_centralizer [Finite Γ] (ρ : π →* Γ) :
    isoClassMass (Quotient.mk _ (ActionCategory.objEquiv (ConjAct Γ) (π →* Γ) ρ)) =
      ((Nat.card (Subgroup.centralizer (Set.range ρ)) : ℝ≥0∞))⁻¹ := by
  rw [isoClassMass_mk_eq_inv_card_centralizer, ENat.card_eq_coe_natCard, ENat.toENNReal_coe]

theorem isoClassMass_mk_eq_zero_of_infinite (ρ : π →* Γ)
    [Infinite (Subgroup.centralizer (Set.range ρ))] :
    isoClassMass (Quotient.mk _ (ActionCategory.objEquiv (ConjAct Γ) (π →* Γ) ρ)) = 0 := by
  rw [isoClassMass_mk_eq_inv_card_centralizer, ENat.card_eq_top_of_infinite]
  simp

variable (Γ π) in
def isoClassesEquivOrbits :
    Quotient (isIsomorphicSetoid (ActionCategory (ConjAct Γ) (π →* Γ))) ≃
      MulAction.orbitRel.Quotient (ConjAct Γ) (π →* Γ) :=
  Quotient.congr (ActionCategory.objEquiv _ _).symm fun x y => by
    change IsIsomorphic x y ↔ x.back ∈ MulAction.orbit (ConjAct Γ) y.back
    rw [MulAction.mem_orbit_iff]
    exact ⟨fun ⟨i⟩ => ⟨i.inv.1, i.inv.2⟩,
      fun ⟨m, h⟩ => ⟨((Groupoid.isoEquivHom y x).symm ⟨m, h⟩).symm⟩⟩

theorem isoClassesEquivOrbits_mk (ρ : π →* Γ) :
    isoClassesEquivOrbits Γ π (Quotient.mk _ (ActionCategory.objEquiv (ConjAct Γ) (π →* Γ) ρ)) =
      Quotient.mk _ ρ :=
  rfl

end Conj

section Inversion

variable {Γ : Type*} [Group Γ] {π : Type*} [Monoid π]

variable (Γ π) in
def opHomInvEquiv : (πᵐᵒᵖ →* Γ) ≃ (π →* Γ) where
  toFun ρ := MonoidHom.unop ((MulEquiv.inv' Γ).toMonoidHom.comp ρ)
  invFun σ := (MulEquiv.inv' Γ).symm.toMonoidHom.comp (MonoidHom.op σ)
  left_inv ρ := by ext g; simp
  right_inv σ := by ext g; simp

theorem opHomInvEquiv_apply (ρ : πᵐᵒᵖ →* Γ) (g : π) :
    opHomInvEquiv Γ π ρ g = (ρ (MulOpposite.op g))⁻¹ :=
  rfl

theorem opHomInvEquiv_smul (m : ConjAct Γ) (ρ : πᵐᵒᵖ →* Γ) :
    opHomInvEquiv Γ π (m • ρ) = m • opHomInvEquiv Γ π ρ := by
  ext g
  show (ConjAct.ofConjAct m * ρ (MulOpposite.op g) * (ConjAct.ofConjAct m)⁻¹)⁻¹ =
    ConjAct.ofConjAct m * (ρ (MulOpposite.op g))⁻¹ * (ConjAct.ofConjAct m)⁻¹
  group

variable (Γ π) in
def opOrbitsEquivOrbits :
    MulAction.orbitRel.Quotient (ConjAct Γ) (πᵐᵒᵖ →* Γ) ≃
      MulAction.orbitRel.Quotient (ConjAct Γ) (π →* Γ) :=
  Quotient.congr (opHomInvEquiv Γ π) fun ρ σ => by
    change ρ ∈ MulAction.orbit (ConjAct Γ) σ ↔
      opHomInvEquiv Γ π ρ ∈ MulAction.orbit (ConjAct Γ) (opHomInvEquiv Γ π σ)
    rw [MulAction.mem_orbit_iff, MulAction.mem_orbit_iff]
    refine exists_congr fun m => ?_
    rw [← opHomInvEquiv_smul, (opHomInvEquiv Γ π).apply_eq_iff_eq]

theorem exists_equiv_orbits_fundamentalGroup (Γ : Type*) [Group Γ] (Y : Type*)
    [TopologicalSpace Y] (y : Y) :
    ∃ e : Quotient (isIsomorphicSetoid
        (ActionCategory (ConjAct Γ) (FundamentalGroup.Concat Y y →* Γ))) ≃
      MulAction.orbitRel.Quotient (ConjAct Γ) (FundamentalGroup Y y →* Γ),
      ∀ ρ : FundamentalGroup.Concat Y y →* Γ,
        e (Quotient.mk _ (ActionCategory.objEquiv _ _ ρ)) =
          Quotient.mk _ (opHomInvEquiv Γ (FundamentalGroup Y y) ρ) :=
  ⟨(isoClassesEquivOrbits _ _).trans (opOrbitsEquivOrbits Γ (FundamentalGroup Y y)),
    fun _ => rfl⟩

end Inversion

end DijkgraafWitten.UntwistedFurtherChecks
