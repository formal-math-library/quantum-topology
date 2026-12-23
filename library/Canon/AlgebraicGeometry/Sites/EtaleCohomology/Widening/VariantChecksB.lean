import Canon.AlgebraicGeometry.Sites.EtaleCohomology
import Mathlib.FieldTheory.KrullTopology

universe u

open CategoryTheory Limits Opposite

namespace AlgebraicGeometry.Scheme

section Stalk

variable {k ks : Type u} [Field k] [Field ks] [Algebra k ks] [IsSepClosed ks]

/-- An earlier form of the definition. The automorphism `ξ ↦ Spec σ ≫ ξ` of the point `Spec k_s → Spec k` of
`(Spec k)_et`, for a separably closed `ks`.
Not claimed for a separably closed `ks`. -/
noncomputable def sepClosurePointHomOld (σ : ks ≃ₐ[k] ks) :
    pointSmallEtale (Spec.map (CommRingCat.ofHom (algebraMap k ks))) ⟶
      pointSmallEtale (Spec.map (CommRingCat.ofHom (algebraMap k ks))) :=
  ⟨Functor.whiskerLeft (Etale.forget _) (coyoneda.map (sepClosureOverHom σ).op)⟩

variable (k ks) in
/-- An earlier form of the definition. The `Aut(ks/k)`-object
`F(k_s) = colim F(X)` of a sheaf `F` on `(Spec k)_et`,
over the étale neighbourhoods `(X, ξ : Spec k_s → X)`, for a separably closed `ks`; `σ` acts by
`[x, ξ] ↦ [x, Spec σ ≫ ξ]`.
Not claimed for a separably closed `ks`. -/
noncomputable def galoisStalkOld (A : Type*) [Category A] [HasColimitsOfSize.{u, u} A]
    (F : Sheaf (smallEtaleTopology (Spec (.of k))) A) : Action A (ks ≃ₐ[k] ks) where
  V := (pointSmallEtale (Spec.map (CommRingCat.ofHom (algebraMap k ks)))).sheafFiber.obj F
  ρ :=
    { toFun σ := (sepClosurePointHomOld σ).sheafFiber.app F
      map_one' := by
        have : sepClosurePointHomOld (1 : ks ≃ₐ[k] ks) = 𝟙 _ := by
          refine GrothendieckTopology.Point.hom_ext (NatTrans.ext (funext fun X => ?_))
          ext x
          change sepClosureOverHom 1 ≫ x = x
          rw [show sepClosureOverHom (1 : ks ≃ₐ[k] ks) = 𝟙 _ from
            Over.OverMorphism.ext (Spec.map_id _)]
          exact Category.id_comp _
        rw [this, GrothendieckTopology.Point.Hom.sheafFiber_id]; rfl
      map_mul' σ τ := by
        have : sepClosurePointHomOld (σ * τ) =
            sepClosurePointHomOld σ ≫ sepClosurePointHomOld τ := by
          refine GrothendieckTopology.Point.hom_ext (NatTrans.ext (funext fun X => ?_))
          ext x
          change sepClosureOverHom (σ * τ) ≫ x = sepClosureOverHom σ ≫ sepClosureOverHom τ ≫ x
          rw [show sepClosureOverHom (σ * τ) = sepClosureOverHom σ ≫ sepClosureOverHom τ from
            Over.OverMorphism.ext (Spec.map_comp (CommRingCat.ofHom τ.toRingHom)
              (CommRingCat.ofHom σ.toRingHom))]
          exact Category.assoc _ _ _
        rw [this, GrothendieckTopology.Point.Hom.sheafFiber_comp]; rfl }

/-- The action of `G_k` on `F(k_s)` on representatives: `σ • [z, ξ] = [z, Spec σ ≫ ξ]`. It fails
for the trivial action, or for `ξ ≫ Spec σ`-style actions on the wrong side.
Catalogue: nt-con-discrete-galois-module-m-f-of-an-tale-sheaf-on-a-field. -/
theorem galoisStalk_ρ_toPresheafFiber_old
    (F : Sheaf (smallEtaleTopology (Spec (.of k))) (Type u))
    (σ : ks ≃ₐ[k] ks) (X : (Spec (.of k)).Etale)
    (ξ : (pointSmallEtale (Spec.map (CommRingCat.ofHom (algebraMap k ks)))).fiber.obj X)
    (z : F.obj.obj (op X)) :
    (galoisStalkOld k ks (Type u) F).ρ σ
        ((pointSmallEtale (Spec.map (CommRingCat.ofHom (algebraMap k ks)))).toPresheafFiber
          X ξ F.obj z) =
      (pointSmallEtale (Spec.map (CommRingCat.ofHom (algebraMap k ks)))).toPresheafFiber
        X (sepClosureOverHom σ ≫ ξ) F.obj z := by
  change (GrothendieckTopology.Point.toPresheafFiber _ X ξ F.obj ≫
    (sepClosurePointHomOld σ).presheafFiber.app F.obj) z = _
  simp only [GrothendieckTopology.Point.Hom.presheafFiber_app,
    GrothendieckTopology.Point.toPresheafFiber_presheafFiberDesc]
  rfl

omit [IsSepClosed ks] in
/-- A helper of the file of checks, to the letter: for an étale `X → Spec k`, the `σ ∈ G_k`
fixing a geometric point `ξ : Spec k_s → X` form an open set: `ξ` factors through `κ(x)`, which
is finite over `k`. -/
theorem isOpen_setOf_specMap_comp_eqOld {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [Etale f]
    (ξ : Spec (.of ks) ⟶ X)
    (hξ : ξ ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k ks))) :
    IsOpen {σ : ks ≃ₐ[k] ks | Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ ξ = ξ} := by
  obtain ⟨⟨x, a⟩, rfl⟩ := (SpecToEquivOfField ks X).symm.surjective ξ
  set y := f.base x
  have hc : ∃ c : CommRingCat.of k ⟶ (Spec (.of k)).residueField y,
      (Spec (.of k)).fromSpecResidueField y = Spec.map c ∧ Function.Surjective c.hom := by
    have := y.isPrime
    have : y.asIdeal.IsMaximal := by
      rw [Ideal.eq_bot_of_prime y.asIdeal]; exact Ideal.bot_isMaximal
    refine ⟨CommRingCat.ofHom (algebraMap k y.asIdeal.ResidueField) ≫
      (Spec.residueFieldIso _ y).inv, ?_, ?_⟩
    · rw [Spec.map_comp, Spec.map_residueFieldIso_inv_eq_fromSpecResidueField]
    · exact (Spec.residueFieldIso _ y).commRingCatIsoToRingEquiv.symm.surjective.comp
        (Ideal.algebraMap_residueField_surjective _)
  obtain ⟨c, hc, hcs⟩ := hc
  have hb : c ≫ f.residueFieldMap x ≫ a = CommRingCat.ofHom (algebraMap k ks) := by
    rw [← Spec.map_inj, Spec.map_comp, Spec.map_comp, ← hc, Category.assoc,
      Hom.SpecMap_residueFieldMap_fromSpecResidueField, ← hξ]
    rfl
  let : Algebra ((Spec (.of k)).residueField y) (X.residueField x) :=
    (f.residueFieldMap x).hom.toAlgebra
  let : Algebra k ((Spec (.of k)).residueField y) := c.hom.toAlgebra
  let : Algebra k (X.residueField x) := (c ≫ f.residueFieldMap x).hom.toAlgebra
  have : IsScalarTower k ((Spec (.of k)).residueField y) (X.residueField x) :=
    IsScalarTower.of_algebraMap_eq' rfl
  have : Algebra.EssFiniteType ((Spec (.of k)).residueField y) (X.residueField x) :=
    RingHom.EssFiniteType.residueFieldMap (LocallyOfFiniteType.stalkMap f x)
  have : Module.Finite ((Spec (.of k)).residueField y) (X.residueField x) :=
    Algebra.finite_of_essFiniteType_of_isAlgebraic
  have : Module.Finite k ((Spec (.of k)).residueField y) :=
    Module.Finite.of_surjective (Algebra.linearMap k _) hcs
  have : Module.Finite k (X.residueField x) := Module.Finite.trans ((Spec (.of k)).residueField y) _
  let a' : X.residueField x →ₐ[k] ks :=
    { a.hom with commutes' := fun t => congrArg (fun g => g.hom t) hb }
  have : FiniteDimensional k a'.fieldRange :=
    a'.equivFieldRange.toLinearEquiv.finiteDimensional
  convert IntermediateField.fixingSubgroup_isOpen a'.fieldRange using 1
  ext σ
  have h : Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ (SpecToEquivOfField ks X).symm ⟨x, a⟩ =
      (SpecToEquivOfField ks X).symm ⟨x, a ≫ CommRingCat.ofHom σ.toRingHom⟩ := by
    change _ ≫ Spec.map a ≫ _ = Spec.map _ ≫ _
    rw [Spec.map_comp, Category.assoc]
  simp only [Set.mem_ofPred_eq, h, Equiv.apply_eq_iff_eq, Sigma.mk.injEq, heq_eq_eq, true_and,
    SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff, AlgHom.mem_fieldRange,
    forall_exists_index, forall_apply_eq_imp_iff, CommRingCat.hom_ext_iff, RingHom.ext_iff,
    CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply]
  rfl

/-- `F(k_s)` is a continuous `G_k`-set (Poonen): the stabiliser of every element is open in the
Krull topology. It fails for an action that is not continuous (e.g. one not through the
étale neighbourhoods of the geometric point).
Catalogue: nt-con-discrete-galois-module-m-f-of-an-tale-sheaf-on-a-field. -/
theorem galoisStalk_isOpen_stabilizer_old
    (F : Sheaf (smallEtaleTopology (Spec (.of k))) (Type u))
    (x : (galoisStalkOld k ks (Type u) F).V) :
    IsOpen {σ : ks ≃ₐ[k] ks | (galoisStalkOld k ks (Type u) F).ρ σ x = x} := by
  let H : Subgroup (ks ≃ₐ[k] ks) :=
    { carrier := {σ | (galoisStalkOld k ks (Type u) F).ρ σ x = x}
      mul_mem' := fun {σ τ} hσ hτ => by
        simp only [Set.mem_ofPred_eq, map_mul, End.mul_def, types_comp_apply] at hσ hτ ⊢
        rw [hτ, hσ]
      one_mem' := by simp only [Set.mem_ofPred_eq, map_one]; rfl
      inv_mem' := fun {σ} hσ => by
        simp only [Set.mem_ofPred_eq] at hσ ⊢
        conv_lhs => rw [← hσ]
        rw [← types_comp_apply ((galoisStalkOld k ks (Type u) F).ρ σ), ← End.mul_def, ← map_mul,
          inv_mul_cancel, map_one]
        rfl }
  change IsOpen (H : Set (ks ≃ₐ[k] ks))
  obtain ⟨X, ξ, z, rfl⟩ :=
    GrothendieckTopology.Point.toPresheafFiber_jointly_surjective
      (pointSmallEtale (Spec.map (CommRingCat.ofHom (algebraMap k ks)))) (P := F.obj) x
  refine Subgroup.isOpen_of_mem_nhds H (g := 1) (Filter.mem_of_superset
    ((isOpen_setOf_specMap_comp_eqOld X.hom ξ.left (Over.w ξ)).mem_nhds ?_) fun σ hσ => ?_)
  · rw [Set.mem_ofPred_eq, show CommRingCat.ofHom (1 : ks ≃ₐ[k] ks).toRingHom = 𝟙 _ from rfl,
      Spec.map_id]
    exact Category.id_comp _
  · have h : (sepClosurePointHomOld σ).hom.app X ξ = ξ := Over.OverMorphism.ext hσ
    change (GrothendieckTopology.Point.toPresheafFiber _ X ξ F.obj ≫
      (sepClosurePointHomOld σ).presheafFiber.app F.obj) z = _
    simp only [GrothendieckTopology.Point.Hom.presheafFiber_app,
      GrothendieckTopology.Point.toPresheafFiber_presheafFiberDesc, h]

end Stalk

end AlgebraicGeometry.Scheme
