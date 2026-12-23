import Canon.AlgebraicGeometry.Group.Reductive.Simple
import Mathlib.RingTheory.Norm.Defs
import Mathlib.RingTheory.RootsOfUnity.Basic


universe u

open CategoryTheory

noncomputable section

namespace AlgebraicGeometry.AffineGroupScheme

section Characters

variable {K : Type u} [Field K]

def galoisCharacterGroup (G : CommAlgCat.{u} K ⥤ GrpCat.{u}) :
    Subgroup (∀ R : CommAlgCat.{u} K, (SeparableClosure K →ₐ[K] R) → G.obj R →* Rˣ) where
  carrier := {χ | ∀ (R S : CommAlgCat.{u} K) (φ : R ⟶ S) (s : SeparableClosure K →ₐ[K] R)
    (g : G.obj R), χ S (φ.hom.comp s) ((G.map φ).hom g) = Units.map (φ.hom : R →* S) (χ R s g)}
  one_mem' _ _ _ _ _ := (map_one _).symm
  mul_mem' {χ ψ} hχ hψ R S φ s g := by
    simp only [Pi.mul_apply, MonoidHom.mul_apply, hχ R S φ s g, hψ R S φ s g, map_mul]
  inv_mem' {χ} hχ R S φ s g := by
    simp only [Pi.inv_apply, MonoidHom.inv_apply, hχ R S φ s g, map_inv]

instance (G : CommAlgCat.{u} K ⥤ GrpCat.{u}) :
    MulDistribMulAction (SeparableClosure K ≃ₐ[K] SeparableClosure K) (galoisCharacterGroup G) where
  smul σ χ := ⟨fun R s => χ.1 R (s.comp σ.toAlgHom), fun R S φ s g =>
    χ.2 R S φ (s.comp σ.toAlgHom) g⟩
  one_smul χ := Subtype.ext <| funext fun R => funext fun _ =>
    congrArg (χ.1 R) (AlgHom.ext fun _ => rfl)
  mul_smul _ _ χ := Subtype.ext <| funext fun R => funext fun _ =>
    congrArg (χ.1 R) (AlgHom.ext fun _ => rfl)
  smul_mul _ _ _ := rfl
  smul_one _ := rfl

end Characters

section MultiplicativeType

variable (k : Type u) [CommRing k]

def diagonalizableGroup {m : ℕ} (d : Fin m → ℕ) : CommAlgCat.{u} k ⥤ GrpCat.{u} where
  obj R := GrpCat.of (∀ i, rootsOfUnity (d i) R)
  map φ := GrpCat.ofHom (MonoidHom.piMap fun i => restrictRootsOfUnity (φ.hom : _ →* _) (d i))
  map_id _ := GrpCat.hom_ext <| MonoidHom.ext fun _ => funext fun _ => Subtype.ext <| Units.ext rfl
  map_comp _ _ := GrpCat.hom_ext <| MonoidHom.ext fun _ => funext fun _ =>
    Subtype.ext <| Units.ext rfl

def rootsOfUnity.zmodHom {R : Type u} [CommRing R] (n : ℕ) (ζ : rootsOfUnity n R) :
    Multiplicative (ZMod n) →* Rˣ :=
  AddMonoidHom.toMultiplicativeLeft (ZMod.lift n ⟨zmultiplesHom (Additive Rˣ)
    (Additive.ofMul (ζ : Rˣ)), by
      rw [zmultiplesHom_apply, natCast_zsmul, ← ofMul_pow, (mem_rootsOfUnity _ _).1 ζ.2,
        ofMul_one]⟩)

def diagonalizableGroupCorepresentableBy {m : ℕ} (d : Fin m → ℕ) :
    (diagonalizableGroup k d ⋙ forget GrpCat).CorepresentableBy
      (CommAlgCat.of k (MonoidAlgebra k (∀ i, Multiplicative (ZMod (d i))))) where
  homEquiv {R} :=
    have zmodHom_ofAdd_one (n : ℕ) (ζ : rootsOfUnity n R) :
        rootsOfUnity.zmodHom n ζ (.ofAdd 1) = ζ := by
      rw [← Int.cast_one (R := ZMod n)]
      simp only [rootsOfUnity.zmodHom, AddMonoidHom.toMultiplicativeLeft_apply_apply,
        toAdd_ofAdd, ZMod.lift_coe, zmultiplesHom_apply, one_zsmul, toMul_ofMul]
    { toFun := fun f i => ⟨((MonoidAlgebra.lift _ _ _).symm f.hom).toHomUnits
        (Pi.mulSingle i (.ofAdd 1)), by
          rw [mem_rootsOfUnity, ← map_pow, ← Pi.mulSingle_pow, ← ofAdd_nsmul, nsmul_one,
            ZMod.natCast_self, ofAdd_zero, Pi.mulSingle_one, map_one]⟩
      invFun := fun t => CommAlgCat.ofHom (MonoidAlgebra.lift _ _ _ ((Units.coeHom R).comp
        { toFun := fun x => ∏ i, rootsOfUnity.zmodHom (d i) (t i) (x i)
          map_one' := by simp only [Pi.one_apply, map_one, Finset.prod_const_one]
          map_mul' := fun x y => by
            simp only [Pi.mul_apply, map_mul, Finset.prod_mul_distrib] }))
      left_inv := fun f => by
        apply CommAlgCat.hom_ext
        apply (MonoidAlgebra.lift _ _ _).symm.injective
        refine MonoidHom.functions_ext' _ _ _ fun i => MonoidHom.ext fun x => ?_
        obtain ⟨a, ha⟩ := ZMod.intCast_surjective (Multiplicative.toAdd x)
        obtain rfl : x = (Multiplicative.ofAdd 1) ^ a := by
          rw [← ofAdd_zsmul, zsmul_one, ha, ofAdd_toAdd]
        have hs := map_zpow (MonoidHom.mulSingle (fun i => Multiplicative (ZMod (d i))) i)
          (Multiplicative.ofAdd 1) a
        simp only [MonoidHom.mulSingle_apply] at hs
        simp only [MonoidHom.coe_comp, Function.comp_apply, MonoidHom.mulSingle_apply,
          ConcreteCategory.hom_ofHom, Equiv.symm_apply_apply, MonoidHom.coe_mk, OneHom.coe_mk,
          Units.coeHom_apply]
        rw [Finset.prod_eq_single i (fun j _ hj => by rw [Pi.mulSingle_eq_of_ne hj, map_one])
          (fun h => absurd (Finset.mem_univ i) h), Pi.mulSingle_eq_same, map_zpow,
          zmodHom_ofAdd_one, hs]
        exact (congrArg Units.val (map_zpow
          ((MonoidAlgebra.lift _ _ _).symm f.hom).toHomUnits _ a)).symm
      right_inv := fun t => by
        funext i
        apply Subtype.ext
        apply Units.ext
        simp only [ConcreteCategory.hom_ofHom, Equiv.symm_apply_apply, MonoidHom.coe_toHomUnits,
          MonoidHom.coe_comp, MonoidHom.coe_mk, OneHom.coe_mk, Function.comp_apply,
          Units.coeHom_apply]
        rw [Finset.prod_eq_single i (fun j _ hj => by rw [Pi.mulSingle_eq_of_ne hj, map_one])
          (fun h => absurd (Finset.mem_univ i) h), Pi.mulSingle_eq_same,
          zmodHom_ofAdd_one] }
  homEquiv_comp _ _ := funext fun _ => Subtype.ext <| Units.ext rfl

instance {m : ℕ} (d : Fin m → ℕ) : (diagonalizableGroup k d ⋙ forget GrpCat).IsCorepresentable :=
  (diagonalizableGroupCorepresentableBy k d).isCorepresentable

variable {K : Type u} [Field K]

def IsOfMultiplicativeType (G : CommAlgCat.{u} K ⥤ GrpCat.{u})
    [(G ⋙ forget GrpCat).IsCorepresentable] : Prop :=
  ∃ (m : ℕ) (d : Fin m → ℕ),
    Nonempty (restrictBase (SeparableClosure K) G ≅ diagonalizableGroup (SeparableClosure K) d)

end MultiplicativeType

section NormOne

open scoped TensorProduct

attribute [local instance] Algebra.TensorProduct.rightAlgebra

variable (K L : Type u) [Field K] [Field L] [Algebra K L]

def normOneSubgroup [FiniteDimensional K L] (R : CommAlgCat.{u} K) :
    Subgroup ((weilRestrictionMultiplicativeGroup K L).obj R) :=
  ⨅ (S : CommAlgCat.{u} K) (φ : R ⟶ S), ((Units.map (Algebra.norm S : L ⊗[K] S →* S)).comp
    ((weilRestrictionMultiplicativeGroup K L).map φ).hom).ker

def normOneTorus [FiniteDimensional K L] : CommAlgCat.{u} K ⥤ GrpCat.{u} where
  obj R := GrpCat.of (normOneSubgroup K L R)
  map {R S} φ := GrpCat.ofHom <| MonoidHom.codRestrict
    (((weilRestrictionMultiplicativeGroup K L).map φ).hom.comp (normOneSubgroup K L R).subtype) _
    fun x => Subgroup.mem_iInf.2 fun T => Subgroup.mem_iInf.2 fun ψ => by
      have := Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 x.2 T) (φ ≫ ψ)
      rw [MonoidHom.mem_ker, Functor.map_comp, GrpCat.hom_comp] at this
      exact this
  map_id R := GrpCat.hom_ext <| MonoidHom.ext fun x => Subtype.ext
    (congrArg (fun f => f.hom x.1) ((weilRestrictionMultiplicativeGroup K L).map_id R) :)
  map_comp φ ψ := GrpCat.hom_ext <| MonoidHom.ext fun x => Subtype.ext
    (congrArg (fun f => f.hom x.1) ((weilRestrictionMultiplicativeGroup K L).map_comp φ ψ) :)

end NormOne

section Split

variable {K : Type u} [Field K]

def IsSplit (G : CommAlgCat.{u} K ⥤ GrpCat.{u}) [(G ⋙ forget GrpCat).IsCorepresentable] : Prop :=
  ∃ T : ClosedSubgroup G, T.IsMaximalTorus ∧ IsSplitTorus T.group

end Split

end AlgebraicGeometry.AffineGroupScheme
