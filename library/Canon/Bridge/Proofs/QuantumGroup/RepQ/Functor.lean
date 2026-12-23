/-
The functor from `Rep_q^fd(G)` to the integral representations of a root datum.
-/
import Canon.QuantumGroup.LusztigRepDual
import Canon.Bridge.Proofs.QuantumGroup.QNumber
import Canon.Bridge.Proofs.QuantumGroup.RepQ.Datum
import Canon.Bridge.Proofs.QuantumGroup.RepQ.Twisted
import Canon.Lemmas.QuantumGroup.IdempotentedCommutation
import Canon.Lemmas.QuantumGroup.LusztigRep.BraidMap

/-!
# From `Rep_q^fd(G)` to integral representations

An object of `Rep_q^fd(G)` gives an integral representation of the root datum of `G` on the
twisted module: the weight spaces are the graded pieces and `E i`, `F i` are the first divided
powers.  The parameter `q` of this library goes to the parameter `q^(d)` of the other one under
the twist `σ`.

## Main definition

* `QuantumGroup.FreeLusztigRep.toRepQFd`: the functor; it is monoidal and semilinear along `σ`.
-/

open CategoryTheory MonoidalCategory
open scoped LaurentPolynomial TensorProduct

noncomputable section

namespace QuantumGroup

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℤ[T;T⁻¹]ˣ}

section Twist

variable {k : Type*} [CommRing k] (σ : k →+* k) [RingHomInvPair σ σ] {M : Type*}
  [AddCommGroup M] [Module k M]

/-- The twist of a quantum Serre element. -/
theorem twistEnd_qSerre (v : kˣ) (n : ℕ) (x y : Module.End k M) :
    twistEnd σ (qSerre k v n x y) =
      qSerre k (Units.map (σ : k →* k) v) n (twistEnd σ x) (twistEnd σ y) := by
  simp [qSerre, map_sum, twistEnd_smul, map_qBinomial]

end Twist

namespace LusztigRep

variable {k : Type*} [CommRing k] {q : kˣ} (V : LusztigRep G k q)

/-- The commutator of `E_i^(1)` and `F_i^(1)` on a vector with a degree. -/
theorem rho_E_F_sub_apply (i : I) {x : Λ} {v : V.V} (hv : v ∈ V.weight x) :
    V.ρ (RestrictedUq.E G.latticeDatum k q i 1) (V.ρ (RestrictedUq.F G.latticeDatum k q i 1) v) -
        V.ρ (RestrictedUq.F G.latticeDatum k q i 1)
          (V.ρ (RestrictedUq.E G.latticeDatum k q i 1) v) =
      qInt (q ^ G.cartan.d i) (G.coroot i x) • v := by
  have h := LinearMap.congr_fun (congrArg V.ρ (RestrictedUq.E_mul_F_sub G.latticeDatum k q i)) v
  rw [map_sub, map_mul, map_mul, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply,
    V.kBinomial_apply i 0 1 x v hv, add_zero, (qBinomialInt_zero_and_one _ _).2] at h
  exact h

end LusztigRep

namespace FreeLusztigRep

section Defs

variable {σ : ℤ[T;T⁻¹] →+* ℤ[T;T⁻¹]} [RingHomInvPair σ σ] {d : ℕ}
  (hq : Units.map (σ : ℤ[T;T⁻¹] →* ℤ[T;T⁻¹]) q = Canon.rootVariable ^ d)
  {J X : Type} [AddCommGroup X] (eI : J ≃ I) (eX : X ≃+ Λ)
  (V : FreeLusztigRep G ℤ[T;T⁻¹] q)

omit [RingHomInvPair σ σ] in
include hq in
theorem map_twist_parameter (i : I) :
    Units.map (σ : ℤ[T;T⁻¹] →* ℤ[T;T⁻¹]) (q ^ G.cartan.d i) =
      (Canon.rootVariable ^ d) ^ G.cartan.d i := by
  rw [map_pow, hq]

/-- The weight representation of an object of `Rep_q^fd(G)`. -/
@[reducible]
def toWeightRepresentation :
    Canon.WeightRepresentation (G.otherRootDatum eI eX) (Canon.rootVariable ^ d) where
  space := Twisted σ V.obj.V
  weightSpace x := (V.obj.weight (eX x)).map (toTwisted σ V.obj.V).toLinearMap
  weightSpace_indep :=
    (V.obj.iSupIndep_weight.comp eX.injective).map_orderIso
      (Submodule.orderIsoMapComap (toTwisted σ V.obj.V))
  iSup_weightSpace := by
    rw [← Submodule.map_iSup, eX.surjective.iSup_comp V.obj.weight, V.obj.iSup_weight,
      Submodule.map_top, LinearEquiv.range]
  E i := twistEnd σ (V.obj.ρ (RestrictedUq.E G.latticeDatum ℤ[T;T⁻¹] q (eI i) 1))
  F i := twistEnd σ (V.obj.ρ (RestrictedUq.F G.latticeDatum ℤ[T;T⁻¹] q (eI i) 1))
  E_mem i x := by
    rintro _ ⟨v, hv, rfl⟩
    refine ⟨_, ?_, (twistEnd_apply σ _ _).symm⟩
    have h := V.obj.E_mem (eI i) 1 _ v hv
    rwa [one_smul, ← eX.apply_symm_apply (G.root (eI i)), ← map_add] at h
  F_mem i x := by
    rintro _ ⟨v, hv, rfl⟩
    refine ⟨_, ?_, (twistEnd_apply σ _ _).symm⟩
    have h := V.obj.F_mem (eI i) 1 _ v hv
    rwa [one_smul, ← eX.apply_symm_apply (G.root (eI i)), ← map_sub] at h
  E_F_self i x := by
    rintro _ ⟨v, hv, rfl⟩
    simp only [LinearEquiv.coe_toLinearMap, twistEnd_apply, ← map_sub,
      V.obj.rho_E_F_sub_apply (eI i) hv, map_smulₛₗ, map_qInt, otherQInt_eq]
    rw [map_twist_parameter hq]
    rfl
  E_F_ne i j h := by
    rw [← map_mul, ← map_mul, ← map_mul, ← map_mul,
      RestrictedUq.E_mul_F_comm _ _ _ fun h' => h (eI.injective h')]
  serre_E i j h := by
    have h0 := congrArg (twistEnd σ) (congrArg V.obj.ρ
      (RestrictedUq.qSerre_E G.latticeDatum ℤ[T;T⁻¹] q fun h' => h (eI.injective h')))
    rw [map_qSerre, twistEnd_qSerre, map_twist_parameter hq, map_zero, map_zero] at h0
    simpa [Canon.CartanDatum.quantumSerre, qSerre, otherQBinom_eq] using! h0
  serre_F i j h := by
    have h0 := congrArg (twistEnd σ) (congrArg V.obj.ρ
      (RestrictedUq.qSerre_F G.latticeDatum ℤ[T;T⁻¹] q fun h' => h (eI.injective h')))
    rw [map_qSerre, twistEnd_qSerre, map_twist_parameter hq, map_zero, map_zero] at h0
    simpa [Canon.CartanDatum.quantumSerre, qSerre, otherQBinom_eq] using! h0

/-- The divided powers act on the weight representation. -/
theorem integralRepresentations_toWeightRepresentation :
    Canon.WeightRepresentation.integralRepresentations (G.otherRootDatum eI eX) d
      (V.toWeightRepresentation hq eI eX) := fun i => by
  constructor <;> intro n
  · refine ⟨twistEnd (M := V.obj.V) σ
      (V.obj.ρ (RestrictedUq.E G.latticeDatum ℤ[T;T⁻¹] q (eI i) n)), ?_⟩
    show twistEnd σ (V.obj.ρ (RestrictedUq.E G.latticeDatum ℤ[T;T⁻¹] q (eI i) 1)) ^ n = _
    rw [← map_pow, ← map_pow, RestrictedUq.E_one_pow, map_smul, twistEnd_smul, map_qFactorial,
      map_twist_parameter hq, otherQFactorial_eq]
    rfl
  · refine ⟨twistEnd (M := V.obj.V) σ
      (V.obj.ρ (RestrictedUq.F G.latticeDatum ℤ[T;T⁻¹] q (eI i) n)), ?_⟩
    show twistEnd σ (V.obj.ρ (RestrictedUq.F G.latticeDatum ℤ[T;T⁻¹] q (eI i) 1)) ^ n = _
    rw [← map_pow, ← map_pow, RestrictedUq.F_one_pow, map_smul, twistEnd_smul, map_qFactorial,
      map_twist_parameter hq, otherQFactorial_eq]
    rfl

/-- The functor from `Rep_q^fd(G)` to the integral representations of the root datum of `G`. -/
def toRepQFd :
    FreeLusztigRep G ℤ[T;T⁻¹] q ⥤ Canon.RepQFd (G.otherRootDatum eI eX) d where
  obj V := ⟨V.toWeightRepresentation hq eI eX,
    V.integralRepresentations_toWeightRepresentation hq eI eX⟩
  map {V W} f := ObjectProperty.homMk
    { toLinearMap := LinearEquiv.arrowCongrAddEquiv (toTwisted σ V.obj.V) (toTwisted σ W.obj.V)
        f.hom.1
      map_mem := by
        rintro x _ ⟨v, hv, rfl⟩
        exact ⟨_, f.hom.2.2 _ v hv, rfl⟩
      comm_E := fun i v => congrArg (toTwisted σ W.obj.V) (LinearMap.congr_fun (f.hom.2.1 _) v)
      comm_F := fun i v => congrArg (toTwisted σ W.obj.V) (LinearMap.congr_fun (f.hom.2.1 _) v) }
  map_id _ := ObjectProperty.hom_ext _
    (Canon.WeightRepresentation.hom_ext (LinearMap.ext fun _ => rfl))
  map_comp _ _ := ObjectProperty.hom_ext _
    (Canon.WeightRepresentation.hom_ext (LinearMap.ext fun _ => rfl))

/-- The linear map of the image of a morphism. -/
theorem toRepQFd_map_apply {V W : FreeLusztigRep G ℤ[T;T⁻¹] q} (f : V ⟶ W) (v : V.obj.V) :
    ((toRepQFd hq eI eX).map f).hom.toLinearMap (toTwisted σ V.obj.V v) =
      toTwisted σ W.obj.V (f.hom.1 v) :=
  rfl

instance : (toRepQFd (G := G) hq eI eX).Additive where
  map_add := ObjectProperty.hom_ext _
    (Canon.WeightRepresentation.hom_ext (LinearMap.ext fun _ => rfl))

instance : (toRepQFd (G := G) hq eI eX).Faithful where
  map_injective {V W} _ _ h := ObjectProperty.hom_ext _ <| LusztigRep.hom_ext <|
    LinearMap.ext fun v => (toTwisted σ W.obj.V).injective <|
      congrArg (fun f => f.hom.toLinearMap (toTwisted σ V.obj.V v)) h

/-- The functor is semilinear along `σ`. -/
theorem toRepQFd_map_smul {V W : FreeLusztigRep G ℤ[T;T⁻¹] q} (c : ℤ[T;T⁻¹]) (f : V ⟶ W) :
    (toRepQFd hq eI eX).map (c • f) = σ c • (toRepQFd hq eI eX).map f :=
  ObjectProperty.hom_ext _ <| Canon.WeightRepresentation.hom_ext <| LinearMap.ext fun v => by
    obtain ⟨v, rfl⟩ := (toTwisted σ V.obj.V).surjective v
    show toTwisted σ W.obj.V (c • f.hom.1 v) = σ c • toTwisted σ W.obj.V (f.hom.1 v)
    rw [map_smulₛₗ]

/-- The operator `K` of the weight representation is the twist of the action of `K_i`. -/
theorem toWeightRepresentation_K (j : J) (v : V.obj.V) :
    (V.toWeightRepresentation hq eI eX).K j (toTwisted σ V.obj.V v) =
      toTwisted σ V.obj.V (V.obj.ρ (RestrictedUq.K G.latticeDatum ℤ[T;T⁻¹] q
        (G.latticeDatum.root (eI j))) v) := by
  refine LinearMap.congr_fun (f := (V.toWeightRepresentation hq eI eX).K j)
    (g := twistEnd (M := V.obj.V) σ (V.obj.ρ _)) ((V.toWeightRepresentation hq eI eX).ext_weight ?_)
    (toTwisted σ V.obj.V v)
  rintro x _ ⟨w, hw, rfl⟩
  rw [(V.toWeightRepresentation hq eI eX).K_apply j ⟨w, hw, rfl⟩]
  refine Eq.trans ?_ (congrArg (toTwisted σ V.obj.V) (V.obj.K_apply _ _ w hw)).symm
  rw [map_smulₛₗ]
  congr 1
  rw [← MonoidHom.coe_coe σ, ← Units.coe_map, map_zpow, hq, G.latticeDatum_root,
    AddMonoidHom.smul_apply, smul_eq_mul, zpow_mul, zpow_natCast]
  rfl

/-- The operator `K⁻¹` of the weight representation is the twist of the action of `K_i⁻¹`. -/
theorem toWeightRepresentation_Kinv (j : J) (v : V.obj.V) :
    (V.toWeightRepresentation hq eI eX).Kinv j (toTwisted σ V.obj.V v) =
      toTwisted σ V.obj.V (V.obj.ρ (RestrictedUq.K G.latticeDatum ℤ[T;T⁻¹] q
        (-G.latticeDatum.root (eI j))) v) := by
  refine LinearMap.congr_fun (f := (V.toWeightRepresentation hq eI eX).Kinv j)
    (g := twistEnd (M := V.obj.V) σ (V.obj.ρ _)) ((V.toWeightRepresentation hq eI eX).ext_weight ?_)
    (toTwisted σ V.obj.V v)
  rintro x _ ⟨w, hw, rfl⟩
  rw [(V.toWeightRepresentation hq eI eX).Kinv_apply j ⟨w, hw, rfl⟩]
  refine Eq.trans ?_ (congrArg (toTwisted σ V.obj.V) (V.obj.K_apply _ _ w hw)).symm
  rw [map_smulₛₗ]
  congr 1
  rw [← MonoidHom.coe_coe σ, ← Units.coe_map, map_zpow, hq, G.latticeDatum_root,
    AddMonoidHom.neg_apply, AddMonoidHom.smul_apply, smul_eq_mul, zpow_neg, zpow_mul,
    zpow_natCast]
  rfl

end Defs

end FreeLusztigRep

end QuantumGroup

end
