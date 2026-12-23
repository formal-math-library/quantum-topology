/-
Twist equivalence of quasi-bialgebras and tensor equivalence of their representations.
-/
import Canon.Lemmas.QuasiHopf.Finiteness

/-!
# Twist equivalence and tensor equivalence

Let `H'` be isomorphic to the twist `H^J` of a quasi-bialgebra `H`.  A representation of `H` is one
of `H'` through the isomorphism, and the action of `J` on the tensor products makes this a tensor
equivalence of the categories of finite-dimensional representations.  For quasi-bialgebras whose
categories of representations are fusion categories the converse holds, so twist equivalence up to
isomorphism is tensor equivalence of the representations.

## Main results

* `Checks.QuasiHopf.isTensorEquivalent_of_isTwistEquivalent`: twist equivalent quasi-bialgebras
  have tensor equivalent representations.
* `Checks.QuasiHopf.isTwistEquivalent_iff_isTensorEquivalent`: the two relations agree.
-/

open CategoryTheory MonoidalCategory TensorProduct Hopf.QuasiBialgebra TensorCat

noncomputable section

namespace Checks.QuasiHopf

universe u v w

variable {k : Type u} {H : Type v} {H' : Type w} [Field k] [Ring H] [Algebra k H] [Ring H']
  [Algebra k H'] {Q QJ : Hopf.QuasiBialgebra k H} {Q' : Hopf.QuasiBialgebra k H'}

variable (Q Q') in
/-- A representation of `H` as one of `H'`, through an isomorphism of algebras. -/
def transport (e : H ≃ₐ[k] H') : Rep Q ⥤ Rep Q' where
  obj M := ({ V := M.V, ρ := M.ρ.comp e.symm.toAlgHom } : Hopf.FDRep k H')
  map f := ⟨f.1, fun a => f.2 (e.symm a)⟩

variable {e : H ≃ₐ[k] H'} {J : (H ⊗[k] H)ˣ}

/-- On tensor squares the isomorphism followed by its inverse is the identity. -/
theorem map_symm_map (t : H ⊗[k] H) :
    Algebra.TensorProduct.map e.symm.toAlgHom e.symm.toAlgHom
      (Algebra.TensorProduct.map e.toAlgHom e.toAlgHom t) = t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add s t hs ht => rw [map_add, map_add, hs, ht]

/-- On tensor cubes the isomorphism followed by its inverse is the identity. -/
theorem map_map_symm_map (t : (H ⊗[k] H) ⊗[k] H) :
    Algebra.TensorProduct.map (Algebra.TensorProduct.map e.symm.toAlgHom e.symm.toAlgHom)
        e.symm.toAlgHom
      (Algebra.TensorProduct.map (Algebra.TensorProduct.map e.toAlgHom e.toAlgHom)
        e.toAlgHom t) = t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, map_symm_map]
    simp
  | add s t hs ht => rw [map_add, map_add, hs, ht]

/-- The action of an invertible element on a tensor product of representations. -/
def actEquiv {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (ρ : H →ₐ[k] Module.End k V) (σ : H →ₐ[k] Module.End k W) (J : (H ⊗[k] H)ˣ) :
    (V ⊗[k] W) ≃ₗ[k] V ⊗[k] W :=
  LinearEquiv.ofLinearMap (Hopf.extTensorRep ρ σ J.val) (Hopf.extTensorRep ρ σ J⁻¹.val)
    (by rw [← Module.End.mul_eq_comp, ← map_mul, Units.mul_inv, map_one]; rfl)
    (by rw [← Module.End.mul_eq_comp, ← map_mul, Units.inv_mul, map_one]; rfl)

variable (h : Q.IsTwistBy J QJ) (he : QJ.IsHom Q' e.toAlgHom)

include h he

/-- The twist intertwines the comultiplication of `H'`, read in `H`, with that of `H`. -/
theorem map_symm_comul (a : H') :
    J.val * Algebra.TensorProduct.map e.symm.toAlgHom e.symm.toAlgHom (Q'.comul a) =
      Q.comul (e.symm a) * J.val := by
  have h1 := he.1 (e.symm a)
  rw [show e.toAlgHom (e.symm a) = a from e.apply_symm_apply a] at h1
  rw [h1, map_symm_map, h.2.2.1, ← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul]

/-- The counit of `H'`, read in `H`, is the counit of `H`. -/
theorem counit_symm (a : H') : Q'.counit a = Q.counit (e.symm a) := by
  have h1 := he.2.1 (e.symm a)
  rw [show e.toAlgHom (e.symm a) = a from e.apply_symm_apply a] at h1
  rw [h1, h.2.1]

/-- The tensorator: the action of the twist. -/
def tensorator (M N : Rep Q) :
    (transport Q Q' e).obj M ⊗ (transport Q Q' e).obj N ≅ (transport Q Q' e).obj (M ⊗ N) :=
  Hopf.FDRep.isoOfLinearEquiv
    (M := ((transport Q Q' e).obj M ⊗ (transport Q Q' e).obj N : Rep Q'))
    (N := ((transport Q Q' e).obj (M ⊗ N) : Rep Q')) (actEquiv M.ρ N.ρ J) fun a => by
      change Hopf.extTensorRep M.ρ N.ρ J.val ∘ₗ Hopf.extTensorRep (M.ρ.comp e.symm.toAlgHom)
        (N.ρ.comp e.symm.toAlgHom) (Q'.comul a) =
          Hopf.extTensorRep M.ρ N.ρ (Q.comul (e.symm a)) ∘ₗ Hopf.extTensorRep M.ρ N.ρ J.val
      rw [Hopf.extTensorRep_comp, ← Module.End.mul_eq_comp, ← map_mul, map_symm_comul h he, map_mul,
        Module.End.mul_eq_comp]

/-- The unit constraint: the identity of the ground field. -/
def unitIso : 𝟙_ (Rep Q') ≅ (transport Q Q' e).obj (𝟙_ (Rep Q)) :=
  Hopf.FDRep.isoOfLinearEquiv (M := (𝟙_ (Rep Q') : Rep Q'))
    (N := ((transport Q Q' e).obj (𝟙_ (Rep Q)) : Rep Q')) (LinearEquiv.refl k k) fun a =>
      LinearMap.ext fun (r : k) => congrArg (fun c : k => c * r) (counit_symm h he a)

/-- The action of the twisted associator, through the isomorphism. -/
theorem tensorator_associativity {V W X : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W]
    [Module k W] [AddCommGroup X] [Module k X] (ρ : H →ₐ[k] Module.End k V)
    (σ : H →ₐ[k] Module.End k W) (τ : H →ₐ[k] Module.End k X) :
    Q.assocMap ρ σ τ ∘ₗ Hopf.extTensorRep (Q.tensorRep ρ σ) τ J.val ∘ₗ
        TensorProduct.map (Hopf.extTensorRep ρ σ J.val) LinearMap.id =
      Hopf.extTensorRep ρ (Q.tensorRep σ τ) J.val ∘ₗ
        TensorProduct.map LinearMap.id (Hopf.extTensorRep σ τ J.val) ∘ₗ
          Q'.assocMap (ρ.comp e.symm.toAlgHom) (σ.comp e.symm.toAlgHom)
            (τ.comp e.symm.toAlgHom) := by
  have h1 : act₃ (ρ.comp e.symm.toAlgHom) (σ.comp e.symm.toAlgHom) (τ.comp e.symm.toAlgHom)
      Q'.associator.val = act₃ ρ σ τ QJ.associator.val := by
    have h2 : Hopf.extTensorRep (ρ.comp e.symm.toAlgHom) (σ.comp e.symm.toAlgHom) =
        (Hopf.extTensorRep ρ σ).comp
          (Algebra.TensorProduct.map e.symm.toAlgHom e.symm.toAlgHom) :=
      AlgHom.ext fun t => Hopf.extTensorRep_comp ρ σ e.symm.toAlgHom e.symm.toAlgHom t
    rw [act₃, h2, Hopf.extTensorRep_comp, ← he.2.2, map_map_symm_map]
  have h3 : Hopf.comulLast H Q.comul J.val * (Algebra.TensorProduct.map
      (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H) J.val *
        QJ.associator.val) = Q.associator.val *
      (Algebra.TensorProduct.map Q.comul (AlgHom.id k H) J.val *
        (Algebra.TensorProduct.includeLeft : H ⊗[k] H →ₐ[k] (H ⊗[k] H) ⊗[k] H) J.val) := by
    have h4 : Units.map (Hopf.comulLast H Q.comul).toMonoidHom J *
        (Units.map (Algebra.TensorProduct.map
          (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H)).toMonoidHom J *
            Q.twistAssociator J) = Q.associator *
        (Units.map (Algebra.TensorProduct.map Q.comul (AlgHom.id k H)).toMonoidHom J *
          Units.map (Algebra.TensorProduct.includeLeft :
            H ⊗[k] H →ₐ[k] (H ⊗[k] H) ⊗[k] H).toMonoidHom J) := by
      rw [twistAssociator]
      group
    rw [h.2.2.2]
    exact congrArg Units.val h4
  have h5 := congrArg (act₃ ρ σ τ) h3
  simp only [map_mul] at h5
  refine LinearMap.ext fun x => ?_
  have e1 := fun y => LinearMap.congr_fun (map_id_extTensorRep_comp_assoc ρ σ τ J.val) y
  have e2 := fun y => LinearMap.congr_fun (Q.assoc_comp_extTensorRep_comulLast ρ σ τ J.val) y
  have e3 := LinearMap.congr_fun h5 x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Module.End.mul_apply] at e1 e2 e3
  simp only [assocMap, h1, Q.extTensorRep_tensorRep_left, map_extTensorRep_id ρ σ τ,
    LinearMap.comp_apply, LinearEquiv.coe_coe, e1, ← e2, e3]

/-- The tensor structure of the functor between the representations. -/
def coreMonoidal : (transport Q Q' e).CoreMonoidal where
  εIso := unitIso h he
  μIso := tensorator h he
  μIso_hom_natural_left f X' :=
    Hopf.QuasiBialgebra.Rep.hom_ext (Hopf.IsRepHom.extTensor f.2 (fun _ => rfl) J.val).symm
  μIso_hom_natural_right X' f :=
    Hopf.QuasiBialgebra.Rep.hom_ext (Hopf.IsRepHom.extTensor (fun _ => rfl) f.2 J.val).symm
  associativity X Y Z := by
    refine Hopf.QuasiBialgebra.Rep.hom_ext ?_
    exact tensorator_associativity h he X.ρ Y.ρ Z.ρ
  left_unitality X := by
    refine Hopf.QuasiBialgebra.Rep.hom_ext ?_
    have h1 := Q.lid_comp_extTensorRep_trivialRep X.ρ J.val
    rw [h.1.1, map_one] at h1
    refine Eq.trans h1.symm ?_
    exact congrArg (fun f => (TensorProduct.lid k X.V).toLinearMap ∘ₗ
      Hopf.extTensorRep Q.trivialRep X.ρ J.val ∘ₗ f) TensorProduct.map_id.symm
  right_unitality X := by
    refine Hopf.QuasiBialgebra.Rep.hom_ext ?_
    have h1 := Q.rid_comp_extTensorRep_trivialRep X.ρ J.val
    rw [h.1.2, map_one] at h1
    refine Eq.trans h1.symm ?_
    exact congrArg (fun f => (TensorProduct.rid k X.V).toLinearMap ∘ₗ
      Hopf.extTensorRep X.ρ Q.trivialRep J.val ∘ₗ f) TensorProduct.map_id.symm

omit h he

variable (Q Q' e) in
/-- Every isomorphism of algebras gives an equivalence of the categories of representations. -/
theorem isEquivalence_transport : (transport Q Q' e).IsEquivalence where
  faithful := ⟨fun {M N _ _} hfg => Hopf.QuasiBialgebra.Rep.hom_ext
    (congrArg (fun u : (transport Q Q' e).obj M ⟶ (transport Q Q' e).obj N => u.1) hfg)⟩
  full := ⟨fun {M N} g => ⟨⟨g.1, fun a => by
    have h1 := g.2 (e a)
    change g.1 ∘ₗ M.ρ (e.symm (e a)) = N.ρ (e.symm (e a)) ∘ₗ g.1 at h1
    rwa [e.symm_apply_apply] at h1⟩, rfl⟩⟩
  essSurj := ⟨fun N => ⟨({ V := N.V, ρ := N.ρ.comp e.toAlgHom } : Hopf.FDRep k H),
    ⟨Hopf.FDRep.isoOfLinearEquiv (LinearEquiv.refl k N.V) fun a =>
      congrArg N.ρ (e.apply_symm_apply a)⟩⟩⟩

/-- **Twist equivalent quasi-bialgebras have tensor equivalent representations.** -/
theorem isTensorEquivalent_of_isTwistEquivalent (h : Q.IsTwistEquivalent Q') :
    IsTensorEquivalent k (Rep Q) (Rep Q') := by
  obtain ⟨J, QJ, e, h, he⟩ := h
  have := isEquivalence_transport Q Q' e
  exact ⟨transport Q Q' e, (coreMonoidal h he).toMonoidal,
    ⟨⟨rfl⟩, ⟨fun _ _ => rfl⟩, inferInstance, inferInstance, inferInstance⟩, this⟩

/-- **Twist equivalence is tensor equivalence of the representations**, for finite-dimensional
quasi-bialgebras over an algebraically closed field whose representations form fusion categories. -/
theorem isTwistEquivalent_iff_isTensorEquivalent [IsAlgClosed k] {A B : Type v} [Ring A]
    [Algebra k A] [Ring B] [Algebra k B] [Module.Finite k A] [Module.Finite k B]
    {P : Hopf.QuasiBialgebra k A} {P' : Hopf.QuasiBialgebra k B} [IsFusion k (Rep P)]
    [IsFusion k (Rep P')] :
    P.IsTwistEquivalent P' ↔ IsTensorEquivalent k (Rep P) (Rep P') :=
  ⟨isTensorEquivalent_of_isTwistEquivalent, isTwistEquivalent_of_isTensorEquivalent⟩

end Checks.QuasiHopf

end
