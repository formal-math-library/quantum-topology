/-
The equivalence between weight representations of the h-adic quantum group and representations of
Lusztig's integral form is monoidal.
-/
import Canon.Lemmas.Checks.QuantumGroupReps.HadicEquivalence

/-!
# The tensor product under the equivalence with `Rep_ħ^fd(G)`

The functor from the weight representations of the h-adic quantum group of a reductive group to
`Rep_ħ^fd(G)` keeps the module.  It is monoidal with the identity maps: the two tensor products are
the same representation, and so are the two unit objects.

* `Checks.QuantumGroupReps.action_tensorObj`: the integral form acts on a tensor product through
  its coproduct.
* `Checks.QuantumGroupReps.monoidalToFormal`: the monoidal functor.
-/

open CategoryTheory MonoidalCategory PowerSeries TensorProduct QuantumGroup
  QuantumGroup.HadicWeightRep

noncomputable section

namespace Checks.QuantumGroupReps

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ}
  {B : LinearMap.BilinForm ℂ (Module.Dual ℂ (Λ →+ ℂ))} [IsRootForm G B] [DecidableEq I]
  (M N : HadicWeightRep (weightForm (Λ := Λ)).range B (simpleRoot G))

/-- Lusztig's integral form acts on the tensor product of two weight representations through its
coproduct. -/
theorem action_tensorObj :
    action (M ⊗ N) = RestrictedUq.tensorRep G.isFiniteType (action M) (action N) := by
  let ρ := RestrictedUq.tensorRep G.isFiniteType (action M) (action N)
  have hE : ∀ i, ρ (RestrictedUq.E _ _ _ i 1) = tensorE M N i := fun i => by
    rw [RestrictedUq.tensorRep_E, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [pow_zero, one_smul, RestrictedUq.E_zero, map_one, one_mul, mul_one,
      Nat.sub_zero, Nat.sub_self, pow_one, mul_zero, action_E, action_K, ← K_simpleRoot]
    exact add_comm _ _
  have hF : ∀ i, ρ (RestrictedUq.F _ _ _ i 1) = tensorF M N i := fun i => by
    rw [RestrictedUq.tensorRep_F, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [pow_zero, one_smul, RestrictedUq.F_zero, map_one, one_mul, mul_one,
      Nat.sub_zero, Nat.sub_self, pow_one, mul_zero, action_F, action_K, ← K_neg_simpleRoot]
    exact add_comm _ _
  have hK : ∀ (μ : Λ →+ ℤ), ρ (RestrictedUq.K _ _ _ μ) = TensorProduct.map
      (torus M ((Int.castAddHom ℂ).comp μ)) (torus N ((Int.castAddHom ℂ).comp μ)) := fun μ => by
    rw [RestrictedUq.tensorRep_K, action_K, action_K]
  refine (existsUnique_action (M ⊗ N)).unique (existsUnique_action (M ⊗ N)).choose_spec.1
    ⟨hE, hF, fun μ => (hK μ).trans ?_⟩
  refine ext_tmul_weight M N fun l m u w hu hw => ?_
  rw [TensorProduct.map_tmul, torus_apply _ hu, torus_apply _ hw, TensorProduct.smul_tmul_smul,
    ← Units.val_mul, ← hadicPow_add]
  exact (torus_apply (M := M ⊗ N) _ (tmul_mem_weightSpace M N hu hw)).symm

/-- The weight spaces of the tensor product are spanned by the tensors whose weights add up. -/
theorem weightSpace_tensorObj (x : Λ) : weightSpace (M ⊗ N).H (weightForm x) =
    Submodule.tensorGrading (toLusztig M).weight (toLusztig N).weight x := by
  refine weightSpace_eq_of_le (Submodule.iSup_tensorGrading (toLusztig M).iSup_weight
    (toLusztig N).iSup_weight) (fun y t ht => ?_) x
  refine Submodule.tensorGrading_induction (p := fun t => t ∈ weightSpace (M ⊗ N).H (weightForm y))
    (zero_mem _) ?_ (fun s t => add_mem) (fun c t => Submodule.smul_mem _ c) ht
  rintro a b rfl v hv w hw
  rw [map_add]
  exact tmul_mem_weightSpace M N hv hw

/-- The tensor product of the objects of `Rep_q(G)`. -/
def tensorIso : (toFormal G B).obj M ⊗ (toFormal G B).obj N ≅ (toFormal G B).obj (M ⊗ N) :=
  ObjectProperty.isoMk _ (LusztigRep.isoOfLinearEquiv
    (LinearEquiv.refl ℂ⟦X⟧ (M.M ⊗[ℂ⟦X⟧] N.M))
    (fun a => congrArg (fun ρ => ρ a) (action_tensorObj M N).symm)
    (fun x _ hv => (weightSpace_tensorObj M N x).ge hv)
    fun x _ hv => (weightSpace_tensorObj M N x).le hv)

omit [DecidableEq I] in
/-- Morphisms of `Rep_ħ^fd(G)` with the same linear map are equal. -/
theorem hom_ext_formal {V W : FormalLusztigRep G} {f g : V ⟶ W} (h : f.hom.1 = g.hom.1) : f = g :=
  ObjectProperty.hom_ext _ (LusztigRep.hom_ext h)

variable (G B)

/-- Lusztig's integral form acts on the trivial representation through its counit. -/
theorem action_trivial : action (trivial (weightForm (Λ := Λ)).range B (simpleRoot G)) =
    RestrictedUq.trivialRep G.latticeDatum ℂ⟦X⟧ formalParameter := by
  let T := trivial (weightForm (Λ := Λ)).range B (simpleRoot G)
  have hT : ∀ h (v : T.M), torus T h v = v := fun h v => by
    have hv : v ∈ weightSpace T.H 0 := weightSpace_zero_zero.ge Submodule.mem_top
    rw [torus_apply h hv, LinearMap.zero_apply, hadicPow_zero, Units.val_one, one_smul]
  refine (existsUnique_action T).unique (existsUnique_action T).choose_spec.1
    ⟨fun i => ?_, fun i => ?_, fun μ => ?_⟩
  · exact (RestrictedUq.trivialRep_E _ _ _ i 1).trans (if_neg one_ne_zero)
  · exact (RestrictedUq.trivialRep_F _ _ _ i 1).trans (if_neg one_ne_zero)
  · exact (RestrictedUq.trivialRep_K _ _ _ μ).trans (LinearMap.ext fun v => (hT _ v).symm)

/-- The trivial representation has the weight zero. -/
theorem weightSpace_trivial (x : Λ) :
    weightSpace (trivial (weightForm (Λ := Λ)).range B (simpleRoot G)).H (weightForm x) =
      singleDegree ℂ⟦X⟧ ℂ⟦X⟧ 0 x := by
  refine weightSpace_eq_of_le (iSup_singleDegree ℂ⟦X⟧ ℂ⟦X⟧ 0) (fun y v hv => ?_) x
  by_cases hy : y = 0
  · rw [hy, map_zero]
    exact weightSpace_zero_zero.ge Submodule.mem_top
  · rw [eq_zero_of_mem_singleDegree _ _ hy hv]
    exact zero_mem _

/-- The unit object of `Rep_q(G)`. -/
def unitIso : 𝟙_ (FormalLusztigRep G) ≅
    (toFormal G B).obj (𝟙_ (HadicWeightRep (weightForm (Λ := Λ)).range B (simpleRoot G))) :=
  ObjectProperty.isoMk _ (LusztigRep.isoOfLinearEquiv (LinearEquiv.refl ℂ⟦X⟧ ℂ⟦X⟧)
    (fun a => congrArg (fun ρ => ρ a) (action_trivial G B).symm)
    (fun x _ hv => (weightSpace_trivial G B x).ge hv)
    fun x _ hv => (weightSpace_trivial G B x).le hv)

/-- **The equivalence is monoidal**, with the identity maps. -/
instance monoidalToFormal : (toFormal G B).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := unitIso G B
      μIso := tensorIso
      μIso_hom_natural_left := fun _ _ => hom_ext_formal (TensorProduct.ext' fun _ _ => rfl)
      μIso_hom_natural_right := fun _ _ => hom_ext_formal (TensorProduct.ext' fun _ _ => rfl)
      associativity := fun _ _ _ =>
        hom_ext_formal (TensorProduct.ext_threefold fun _ _ _ => rfl)
      left_unitality := fun _ => hom_ext_formal (TensorProduct.ext' fun _ _ => rfl)
      right_unitality := fun _ => hom_ext_formal (TensorProduct.ext' fun _ _ => rfl) }

end Checks.QuantumGroupReps

end
