import Mathlib.Algebra.Category.Grp.Adjunctions
import Mathlib.Algebra.Category.Grp.EquivalenceGroupAddGroup
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.Algebra.Category.Grp.Ulift
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.Sites.Proetale

/-!
# Functions and invertible functions are étale sheaves

The functions on schemes are represented by the affine line, hence form a sheaf for the étale
topology. A function whose restriction to every member of a covering is invertible is invertible, so
the invertible functions form a sheaf as well.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite

namespace ComplementaryLemmas.EtaleUnits

/-- Functions on schemes are maps to the affine line over the integers. -/
def functionsIso : Scheme.Γ.{u} ⋙ forget CommRingCat.{u} ≅
    yoneda.obj (Spec (.of (MvPolynomial PUnit.{u + 1} (ULift.{u} ℤ)))) :=
  NatIso.ofComponents (fun X => ((AffineSpace.toSpecMvPolyIntEquiv PUnit.{u + 1}).trans
    (Equiv.funUnique PUnit _)).symm.toIso) fun f => by
      ext a
      exact (AffineSpace.toSpecMvPolyIntEquiv PUnit.{u + 1}).injective (funext fun i =>
        (congrFun (Equiv.apply_symm_apply _ fun _ => f.unop.appTop a) i).trans
          (congrArg f.unop.appTop (congrFun ((AffineSpace.toSpecMvPolyIntEquiv
            PUnit.{u + 1}).apply_symm_apply fun _ => a) i)).symm)

/-- The functions on schemes form a sheaf for the étale topology. -/
theorem isSheaf_functions :
    Presieve.IsSheaf Scheme.etaleTopology.{u} (Scheme.Γ.{u} ⋙ forget CommRingCat.{u}) :=
  Presieve.isSheaf_iso _ functionsIso.symm
    (Presieve.isSheaf_of_le _ Scheme.etaleTopology_le_proetaleTopology
      (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _))

/-- The invertible functions on schemes, as an additive group one universe higher. -/
abbrev units : Scheme.{u}ᵒᵖ ⥤ AddCommGrpCat.{u + 1} :=
  Scheme.Γ ⋙ forget₂ CommRingCat CommMonCat ⋙ CommMonCat.units ⋙ CommGrpCat.toAddCommGrp ⋙
    AddCommGrpCat.uliftFunctor.{u + 1, u}

/-- The invertible functions on schemes form a sheaf for the étale topology. -/
theorem isSheaf_units : Presheaf.IsSheaf Scheme.etaleTopology.{u} units.{u} := by
  refine Presheaf.isSheaf_of_isSheaf_comp _ _ (forget AddCommGrpCat) ?_
  rw [isSheaf_iff_isSheaf_of_type]
  intro X S hS x hx
  let val {Y : Scheme.{u}} (a : (units ⋙ forget AddCommGrpCat).obj (op Y)) : Γ(Y, ⊤)ˣ :=
    Additive.toMul (ULift.down a)
  have hval {Y Z : Scheme.{u}} (g : Z ⟶ Y) (a : (units ⋙ forget AddCommGrpCat).obj (op Y)) :
      val ((units ⋙ forget AddCommGrpCat).map g.op a) = Units.map g.appTop.hom.toMonoidHom (val a) :=
    rfl
  let y : Presieve.FamilyOfElements (Scheme.Γ.{u} ⋙ forget CommRingCat.{u}) S.arrows :=
    fun Y f hf => (val (x f hf)).val
  let z : Presieve.FamilyOfElements (Scheme.Γ.{u} ⋙ forget CommRingCat.{u}) S.arrows :=
    fun Y f hf => (val (x f hf)).inv
  have hy : y.Compatible := fun Y₁ Y₂ Z g₁ g₂ f₁ f₂ h₁ h₂ e =>
    congrArg (fun a => (val a).val) (hx g₁ g₂ h₁ h₂ e)
  have hz : z.Compatible := fun Y₁ Y₂ Z g₁ g₂ f₁ f₂ h₁ h₂ e =>
    congrArg (fun a => (val a).inv) (hx g₁ g₂ h₁ h₂ e)
  obtain ⟨a, ha, hau⟩ := isSheaf_functions S hS y hy
  obtain ⟨b, hb, -⟩ := isSheaf_functions S hS z hz
  have hab : (show Γ(X, ⊤) from a) * (show Γ(X, ⊤) from b) = 1 :=
    (isSheaf_functions.isSeparated S hS).ext fun Y f hf => by
      have h1 := (map_mul f.appTop.hom (show Γ(X, ⊤) from a) (show Γ(X, ⊤) from b)).trans
        ((congrArg₂ (· * ·) (ha f hf) (hb f hf)).trans (val (x f hf)).val_inv)
      exact h1.trans (map_one f.appTop.hom).symm
  refine ⟨ULift.up (Additive.ofMul ⟨a, b, hab, (mul_comm _ _).trans hab⟩), fun Y f hf => ?_,
    fun c hc => ?_⟩
  · exact congrArg ULift.up (congrArg Additive.ofMul (Units.ext (ha f hf)))
  · exact congrArg ULift.up (congrArg Additive.ofMul (Units.ext
      (hau _ fun Y f hf => congrArg (fun a => (val a).val) (hc f hf))))

end ComplementaryLemmas.EtaleUnits
