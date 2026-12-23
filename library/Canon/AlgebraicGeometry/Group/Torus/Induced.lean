import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.Limits.IsLimit
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Shapiro
import Mathlib.RingTheory.Flat.Basic


universe u

open CategoryTheory CategoryTheory.Limits TensorProduct

noncomputable section

namespace AlgebraicTorus

section Functors

variable {F : Type u} [Field F]

def weilRestrictionGm (E : Type u) [Field E] [Algebra F E] : CommAlgCat.{u} F ⥤ CommGrpCat.{u} where
  obj A := CommGrpCat.of (E ⊗[F] A)ˣ
  map f := CommGrpCat.ofHom
    (Units.map (Algebra.TensorProduct.map (AlgHom.id F E) f.hom : E ⊗[F] _ →* E ⊗[F] _))
  map_id A := by
    ext x
    simp only [CommAlgCat.hom_id, Algebra.TensorProduct.map_id, ConcreteCategory.hom_ofHom,
      Units.coe_map, MonoidHom.coe_coe, AlgHom.coe_id, id_eq, CommGrpCat.hom_id,
      MonoidHom.id_apply]
  map_comp f g := by
    ext x
    simp only [CommAlgCat.hom_comp, Algebra.TensorProduct.map_id_comp, ConcreteCategory.hom_ofHom,
      Units.coe_map, MonoidHom.coe_coe, AlgHom.coe_comp, Function.comp_apply, CommGrpCat.hom_comp,
      MonoidHom.coe_comp]

def weilRestrictionGmMap {E E' : Type u} [Field E] [Field E'] [Algebra F E] [Algebra F E']
    (g : E →ₐ[F] E') : weilRestrictionGm (F := F) E ⟶ weilRestrictionGm E' where
  app A := CommGrpCat.ofHom
    (Units.map (Algebra.TensorProduct.map g (AlgHom.id F A) : E ⊗[F] A →* E' ⊗[F] A))
  naturality A B f := by
    have h : (Algebra.TensorProduct.map g (AlgHom.id F B)).comp
        (Algebra.TensorProduct.map (AlgHom.id F E) f.hom) =
        (Algebra.TensorProduct.map (AlgHom.id F E') f.hom).comp
          (Algebra.TensorProduct.map g (AlgHom.id F A)) :=
      Algebra.TensorProduct.ext (AlgHom.ext fun _ => rfl) (AlgHom.ext fun _ => rfl)
    exact CommGrpCat.hom_ext (MonoidHom.ext fun x =>
      Units.ext (DFunLike.congr_fun h (Units.val (α := E ⊗[F] A) x)))

def inducedTorus {ι : Type u} (E : ι → Type u) [∀ i, Field (E i)] [∀ i, Algebra F (E i)] :
    CommAlgCat.{u} F ⥤ CommGrpCat.{u} where
  obj A := CommGrpCat.of (∀ i, (E i ⊗[F] A)ˣ)
  map f := CommGrpCat.ofHom
    { toFun := fun x i => ((weilRestrictionGm (E i)).map f).hom (x i)
      map_one' := funext fun _ => map_one _
      map_mul' := fun _ _ => funext fun _ => map_mul _ _ _ }
  map_id A := by
    ext x i
    simp only [CategoryTheory.Functor.map_id, CommGrpCat.hom_id, MonoidHom.coe_id,
      ConcreteCategory.hom_ofHom, MonoidHom.coe_mk, MonoidHom.id_apply]
    rfl
  map_comp f g := by
    ext x i
    simp only [Functor.map_comp, CommGrpCat.hom_comp, MonoidHom.coe_comp,
      ConcreteCategory.hom_ofHom, MonoidHom.coe_mk, Function.comp_apply]
    rfl

def IsInducedTorus (T : CommAlgCat.{u} F ⥤ CommGrpCat.{u}) : Prop :=
  ∃ (ι : Type u) (_ : Finite ι) (E : ι → Type u) (_ : ∀ i, Field (E i)) (_ : ∀ i, Algebra F (E i)),
    (∀ i, Module.Finite F (E i) ∧ Algebra.IsSeparable F (E i)) ∧ Nonempty (T ≅ inducedTorus E)

def IsTorus (T : CommAlgCat.{u} F ⥤ CommGrpCat.{u}) : Prop :=
  (T ⋙ forget CommGrpCat).IsCorepresentable ∧
  ∃ (L : Type u) (_ : Field L) (_ : Algebra F L) (n : ℕ),
    Module.Finite F L ∧ Algebra.IsSeparable F L ∧
    ∃ e : ∀ (R : Type u) [CommRing R] [Algebra F R] [Algebra L R] [IsScalarTower F L R],
        T.obj (.of F R) ≃* (Fin n → Rˣ),
      ∀ (R S : Type u) [CommRing R] [Algebra F R] [Algebra L R] [IsScalarTower F L R]
        [CommRing S] [Algebra F S] [Algebra L S] [IsScalarTower F L S] (f : R →ₐ[L] S)
        (t : T.obj (.of F R)),
        e S ((T.map (CommAlgCat.ofHom (f.restrictScalars F))).hom t) =
          fun i => Units.map (f : R →* S) (e R t i)

def IsProtorus (T : CommAlgCat.{u} F ⥤ CommGrpCat.{u}) : Prop :=
  ∃ (J : Type u) (_ : SmallCategory J), IsCofiltered J ∧
    ∃ (D : J ⥤ (CommAlgCat.{u} F ⥤ CommGrpCat.{u})) (π : (Functor.const J).obj T ⟶ D),
      (∀ j, IsTorus (D.obj j)) ∧ Nonempty (IsLimit (Cone.mk T π))

end Functors

section Galois

variable {F : Type} [Field F] (L : Type) [Field L] [Algebra F L]
  {T : CommAlgCat.{0} F ⥤ CommGrpCat.{0}}

@[instance_reducible]
def galoisAction (T : CommAlgCat.{0} F ⥤ CommGrpCat.{0}) :
    MulDistribMulAction (L ≃ₐ[F] L) (T.obj (.of F L)) where
  smul σ t := (T.map (CommAlgCat.ofHom σ.toAlgHom)).hom t
  one_smul t := by
    change (T.map (CommAlgCat.ofHom (AlgEquiv.refl : L ≃ₐ[F] L).toAlgHom)).hom t = t
    rw [show CommAlgCat.ofHom (AlgEquiv.refl : L ≃ₐ[F] L).toAlgHom = 𝟙 (CommAlgCat.of F L) from
      CommAlgCat.hom_ext (AlgHom.ext fun _ => rfl), T.map_id]
    rfl
  mul_smul σ τ t := by
    change (T.map (CommAlgCat.ofHom (σ * τ).toAlgHom)).hom t = (T.map (CommAlgCat.ofHom
      σ.toAlgHom)).hom ((T.map (CommAlgCat.ofHom τ.toAlgHom)).hom t)
    rw [show CommAlgCat.ofHom (σ * τ).toAlgHom = CommAlgCat.ofHom τ.toAlgHom ≫
      CommAlgCat.ofHom σ.toAlgHom from CommAlgCat.hom_ext (AlgHom.ext fun _ => rfl), T.map_comp]
    rfl
  smul_mul σ a b := map_mul (T.map _).hom a b
  smul_one σ := map_one (T.map _).hom

def galoisModule (T : CommAlgCat.{0} F ⥤ CommGrpCat.{0}) : Rep ℤ (L ≃ₐ[F] L) :=
  letI := galoisAction L T
  Rep.ofMulDistribMulAction (L ≃ₐ[F] L) (T.obj (.of F L))

variable {L}

def characterStabilizer (ψ : T ⟶ weilRestrictionGm L) : Subgroup (L ≃ₐ[F] L) where
  carrier := {σ | ∀ (A : CommAlgCat.{0} F) (t : T.obj A), Algebra.TensorProduct.map σ.toAlgHom
    (AlgHom.id F A) (Units.val (α := L ⊗[F] A) ((ψ.app A).hom t)) =
      Units.val (α := L ⊗[F] A) ((ψ.app A).hom t)}
  one_mem' A t := by
    rw [show (1 : L ≃ₐ[F] L).toAlgHom = AlgHom.id F L from rfl, Algebra.TensorProduct.map_id]
    rfl
  mul_mem' {σ τ} hσ hτ A t := by
    have h (x : L ⊗[F] A) : Algebra.TensorProduct.map (σ * τ).toAlgHom (AlgHom.id F A) x =
        Algebra.TensorProduct.map σ.toAlgHom (AlgHom.id F A)
          (Algebra.TensorProduct.map τ.toAlgHom (AlgHom.id F A) x) := by
      induction x using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | tmul a b => rfl
      | add x y hx hy => simp only [map_add, hx, hy]
    rw [h, hτ A t, hσ A t]
  inv_mem' {σ} hσ A t := by
    have h (x : L ⊗[F] A) : Algebra.TensorProduct.map σ⁻¹.toAlgHom (AlgHom.id F A)
        (Algebra.TensorProduct.map σ.toAlgHom (AlgHom.id F A) x) = x := by
      induction x using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | tmul a b =>
        simp only [AlgEquiv.aut_inv, Algebra.TensorProduct.map_tmul, AlgEquiv.coe_toAlgHom,
          AlgHom.coe_id, id_eq, AlgEquiv.symm_apply_apply]
      | add x y hx hy => simp only [map_add, hx, hy]
    have h' := congrArg (Algebra.TensorProduct.map σ⁻¹.toAlgHom (AlgHom.id F A)) (hσ A t)
    rw [h] at h'
    exact h'.symm

def characterField (ψ : T ⟶ weilRestrictionGm L) : IntermediateField F L :=
  IntermediateField.fixedField (characterStabilizer ψ)

def Aux.characterHomApp (ψ : T ⟶ weilRestrictionGm L) (A : CommAlgCat.{0} F) :
    T.obj A →* (characterField ψ ⊗[F] A)ˣ :=
  let g := (characterField ψ).val
  have hinj : Function.Injective (Algebra.TensorProduct.map g (AlgHom.id F A)) :=
    Module.Flat.rTensor_preserves_injective_linearMap (M := A) g.toLinearMap
      g.toRingHom.injective
  have hdesc (z : L ⊗[F] A) (hz : ∀ σ ∈ characterStabilizer ψ,
      Algebra.TensorProduct.map σ.toAlgHom (AlgHom.id F A) z = z) :
      ∃ w : characterField ψ ⊗[F] A, Algebra.TensorProduct.map g (AlgHom.id F A) w = z := by
    classical
    let b := Module.Basis.ofVectorSpace F A
    let eL := TensorProduct.equivFinsuppOfBasisRight (M := L) b
    let eK := TensorProduct.equivFinsuppOfBasisRight (M := characterField ψ) b
    have hcoeff {M : Type} [AddCommGroup M] [Module F M] (f : M →ₗ[F] L) (x : M ⊗[F] A) :
        eL (f.rTensor A x) = (TensorProduct.equivFinsuppOfBasisRight b x).mapRange f
          f.map_zero := by
      induction x using TensorProduct.induction_on with
      | zero => simp only [map_zero, Finsupp.mapRange_zero]
      | tmul m a =>
        ext i
        simp only [eL, LinearMap.rTensor_tmul, equivFinsuppOfBasisRight_apply_tmul,
          Finsupp.mapRange_apply, Finsupp.mapRange_mapRange, Function.comp_apply, map_smul]
      | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, Finsupp.mapRange_add (map_add f)]
    have hc (i) : ∃ y, g y = eL z i := by
      refine ⟨⟨eL z i, (IntermediateField.mem_fixedField_iff _ _).mpr fun σ hσ => ?_⟩, rfl⟩
      have h := congrArg (fun y => eL y i) (hz σ hσ)
      have h2 := congrArg (fun c => c i) (hcoeff σ.toAlgHom.toLinearMap z)
      exact h2.symm.trans h
    have hs : (Function.support fun i => (hc i).choose).Finite :=
      (eL z).support.finite_toSet.subset fun i hi => Finsupp.mem_support_iff.mpr fun h0 =>
        hi (g.toRingHom.injective ((hc i).choose_spec.trans (h0.trans (map_zero g).symm)))
    refine ⟨eK.symm (Finsupp.ofSupportFinite _ hs), eL.injective ?_⟩
    refine (hcoeff g.toLinearMap _).trans (Finsupp.ext fun i => ?_)
    rw [LinearEquiv.apply_symm_apply]
    exact (hc i).choose_spec
  have hmem (t : T.obj A) :
      (ψ.app A).hom t ∈ ((weilRestrictionGmMap g).app A).hom.range := by
    obtain ⟨w, hw⟩ := hdesc (Units.val (α := L ⊗[F] A) ((ψ.app A).hom t)) fun σ hσ => hσ A t
    obtain ⟨w', hw'⟩ := hdesc (Units.val (α := L ⊗[F] A) ((ψ.app A).hom t⁻¹)) fun σ hσ =>
      hσ A t⁻¹
    refine ⟨⟨w, w', hinj ?_, hinj ?_⟩, Units.ext hw⟩
    · rw [map_mul, hw, hw', map_one, map_inv]
      exact Units.mul_inv (α := L ⊗[F] A) _
    · rw [map_mul, hw, hw', map_one, map_inv]
      exact Units.inv_mul (α := L ⊗[F] A) _
  (MonoidHom.ofInjective (Units.map_injective hinj)).symm.toMonoidHom.comp
    ((ψ.app A).hom.codRestrict _ hmem)

def characterHom (ψ : T ⟶ weilRestrictionGm L) :
    T ⟶ weilRestrictionGm (characterField ψ) where
  app A := CommGrpCat.ofHom (Aux.characterHomApp ψ A)
  naturality A B f := by
    let g := (characterField ψ).val
    have hinj (A : CommAlgCat.{0} F) :
        Function.Injective (Algebra.TensorProduct.map g (AlgHom.id F A)) :=
      Module.Flat.rTensor_preserves_injective_linearMap (M := A) g.toLinearMap
        g.toRingHom.injective
    have hlift (A : CommAlgCat.{0} F) (t : T.obj A) :
        ((weilRestrictionGmMap g).app A).hom (Aux.characterHomApp ψ A t) = (ψ.app A).hom t :=
      congrArg Subtype.val ((MonoidHom.ofInjective (Units.map_injective (hinj A))).apply_symm_apply
        ((ψ.app A).hom.codRestrict _ _ t))
    refine CommGrpCat.hom_ext (MonoidHom.ext fun t => Units.map_injective (hinj B) ?_)
    let x : (weilRestrictionGm (characterField ψ)).obj A := Aux.characterHomApp ψ A t
    have h1 := hlift B ((T.map f).hom t)
    have h2 : ((weilRestrictionGmMap g).app B).hom
        (((weilRestrictionGm (characterField ψ)).map f).hom x) =
        ((weilRestrictionGm L).map f).hom (((weilRestrictionGmMap g).app A).hom x) :=
      congrArg (fun φ => φ.hom x) ((weilRestrictionGmMap g).naturality f)
    have h3 : (ψ.app B).hom ((T.map f).hom t) =
        ((weilRestrictionGm L).map f).hom ((ψ.app A).hom t) :=
      congrArg (fun φ => φ.hom t) (ψ.naturality f)
    rw [hlift A t] at h2
    exact h1.trans (h3.trans h2.symm)

def characterOnPoints (ψ : T ⟶ weilRestrictionGm L) : T.obj (.of F L) →* Lˣ :=
  (Units.map (Algebra.TensorProduct.lmul' (S := L) F).toRingHom.toMonoidHom).comp
    (ψ.app (.of F L)).hom

def characterRes (ψ : T ⟶ weilRestrictionGm L) :
    Rep.res (characterStabilizer ψ).subtype (galoisModule L T) ⟶
      Rep.res (characterStabilizer ψ).subtype (Rep.ofAlgebraAutOnUnits F L) :=
  have key (s : characterStabilizer ψ) (t : T.obj (.of F L)) : characterOnPoints ψ
      ((T.map (CommAlgCat.ofHom s.1.toAlgHom)).hom t) = s.1 • characterOnPoints ψ t := by
    have hn := congrArg (fun φ => φ.hom t) (ψ.naturality (CommAlgCat.ofHom s.1.toAlgHom))
    have hμ (x : L ⊗[F] L) : Algebra.TensorProduct.lmul' F (Algebra.TensorProduct.map
        (AlgHom.id F L) s.1.toAlgHom (Algebra.TensorProduct.map s.1.toAlgHom (AlgHom.id F L) x))
        = s.1 (Algebra.TensorProduct.lmul' F x) := by
      induction x using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | tmul a b =>
        simp only [Algebra.TensorProduct.map_tmul, AlgEquiv.coe_toAlgHom, AlgHom.coe_id, id_eq,
          Algebra.TensorProduct.lmul'_apply_tmul, map_mul]
      | add x y hx hy => simp only [map_add, hx, hy]
    have base : Units.map (Algebra.TensorProduct.lmul' (S := L) F).toRingHom.toMonoidHom
        ((ψ.app _).hom ((T.map (CommAlgCat.ofHom s.1.toAlgHom)).hom t)) =
        s.1 • Units.map (Algebra.TensorProduct.lmul' (S := L) F).toRingHom.toMonoidHom
          ((ψ.app _).hom t) := by
      apply Units.ext
      simp only [CommGrpCat.hom_comp, MonoidHom.comp_apply] at hn
      rw [hn]
      have h := hμ (Units.val (α := L ⊗[F] L) ((ψ.app (.of F L)).hom t))
      rw [s.2 (.of F L) t] at h
      exact h
    exact base
  Rep.ofHom
    { toLinearMap := (MonoidHom.toAdditive (characterOnPoints ψ)).toIntLinearMap
      isIntertwining' := fun s => LinearMap.ext fun t => congrArg Additive.ofMul (key s t.toMul) }

def brauerMap [FiniteDimensional F L] [IsGalois F L] (ψ : T ⟶ weilRestrictionGm L) :
    groupCohomology (galoisModule L T) 2 ⟶
      groupCohomology (Rep.res (characterStabilizer ψ).subtype (Rep.ofAlgebraAutOnUnits F L)) 2 :=
  (groupCohomology.functor ℤ (L ≃ₐ[F] L) 2).map
      (Rep.resCoindToHom (characterStabilizer ψ).subtype _ _ (characterRes ψ)) ≫
    (groupCohomology.coindIso _ 2).hom

end Galois

end AlgebraicTorus

namespace AlgebraicGeometry

def IsUnirational {F : Type u} [Field F] (X : Scheme.{u}) [X.Over (Spec (CommRingCat.of F))] :
    Prop :=
  ∃ (n : ℕ) (U : (𝔸(ULift.{u} (Fin n); Spec (CommRingCat.of F))).Opens) (f : U.toScheme ⟶ X),
    (U : Set 𝔸(ULift.{u} (Fin n); Spec (CommRingCat.of F))).Nonempty ∧
    f ≫ X ↘ Spec (CommRingCat.of F) =
      U.ι ≫ 𝔸(ULift.{u} (Fin n); Spec (CommRingCat.of F)) ↘ Spec (CommRingCat.of F) ∧
    IsDominant f

end AlgebraicGeometry
