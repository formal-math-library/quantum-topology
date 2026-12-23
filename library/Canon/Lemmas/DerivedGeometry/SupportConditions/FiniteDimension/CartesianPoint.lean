/-
Cartesian modules are determined by their values at one point.
-/
import Canon.Lemmas.DerivedGeometry.SupportConditions.FiniteDimension.Cartesian

/-!
# Cartesian modules at one point

A cartesian module which vanishes at a point has no cochains, so a map of cartesian modules
bijective at a point has kernel and cokernel without cohomology. Coproducts and cycles of cartesian
modules are cartesian.
-/

open CategoryTheory Limits Opposite FintypeCat

universe u

namespace DerivedGeometry.SupportConditions.NerveModule

open ChangeOfRings ModuleCat

variable {U : FintypeCat.{0} ⥤ CommRingCat.{u}}

variable (U) in
/-- The value at one point, as an abelian group. -/
noncomputable abbrev atPoint : NerveModule U ⥤ AddCommGrpCat.{u} :=
  underlying U ⋙ (evaluation FintypeCat.{0} AddCommGrpCat.{u}).obj FintypeCat.point

/-- The value at a point preserves coproducts of modules. -/
instance (I : Type u) : PreservesColimitsOfShape (Discrete I) (atPoint U) :=
  inferInstanceAs (PreservesColimitsOfShape (Discrete I) (PresheafOfModules.toPresheaf.{u} _ ⋙
    (evaluation _ AddCommGrpCat.{u}).obj (op (op FintypeCat.point))))

instance : PreservesFiniteLimits (atPoint U) :=
  inferInstanceAs (PreservesFiniteLimits (PresheafOfModules.toPresheaf.{u} _ ⋙
    (evaluation _ AddCommGrpCat.{u}).obj (op (op FintypeCat.point))))

instance : PreservesFiniteColimits (atPoint U) :=
  inferInstanceAs (PreservesFiniteColimits (PresheafOfModules.toPresheaf.{u} _ ⋙
    (evaluation _ AddCommGrpCat.{u}).obj (op (op FintypeCat.point))))

instance : (atPoint U).Additive where

/-- A cartesian module vanishing at a point vanishes on every set with a point. -/
theorem IsCartesian.subsingleton {M : NerveModule U} (hM : IsCartesian M)
    (h : IsZero ((atPoint U).obj M)) {S : FintypeCat.{0}} (s : S) :
    Subsingleton ((eval U S).obj M) := by
  have : Subsingleton ((eval U point).obj M) :=
    subsingleton_of_forall_eq 0 fun m ↦ congr($((IsZero.iff_id_eq_zero _).1 h) m)
  have : Subsingleton (Extend (vertex s) ((eval U point).obj M)) :=
    subsingleton_of_forall_eq 0 fun z ↦ by
      induction z using TensorProduct.induction_on with
      | zero => rfl
      | tmul a m =>
        rw [Subsingleton.elim m 0]
        exact TensorProduct.tmul_zero _ a
      | add x y hx hy => exact (congrArg₂ (· + ·) hx hy).trans (add_zero _)
  exact (hM.bijective_liftAddHom (vertex s) PUnit.unit).surjective.subsingleton

/-- A cartesian module vanishing at a point has no cochains. -/
theorem IsCartesian.isZero_cochains {M : NerveModule U} (hM : IsCartesian M)
    (h : IsZero ((atPoint U).obj M)) : IsZero ((cochains U).obj M) := by
  refine (IsZero.iff_id_eq_zero _).2 (HomologicalComplex.hom_ext _ _ fun n ↦ ?_)
  have := hM.subsingleton h (S := of (Fin (n + 1))) (0 : Fin (n + 1))
  exact AddCommGrpCat.hom_ext (AddMonoidHom.ext fun _ ↦
    Subsingleton.elim (α := (eval U (of (Fin (n + 1)))).obj M) _ _)

variable (hU : IsGroupoidNerve U)

include hU in
/-- A map of cartesian modules bijective at a point has kernel and cokernel without cochains. -/
theorem IsCartesian.isZero_cochains_kernel_cokernel {M N : NerveModule U} (hM : IsCartesian M)
    (hN : IsCartesian N) (f : M ⟶ N) (hf : Function.Bijective ((atPoint U).map f).hom) :
    IsZero ((cochains U).obj (Limits.kernel f)) ∧
      IsZero ((cochains U).obj (Limits.cokernel f)) := by
  have : IsIso ((atPoint U).map f) := (ConcreteCategory.isIso_iff_bijective _).2 hf
  exact ⟨(IsCartesian.kernel hU hM hN f).isZero_cochains
      ((isZero_kernel_of_mono ((atPoint U).map f)).of_iso (PreservesKernel.iso (atPoint U) f)),
    (IsCartesian.cokernel hM hN f).isZero_cochains
      ((isZero_cokernel_of_epi ((atPoint U).map f)).of_iso (PreservesCokernel.iso (atPoint U) f))⟩

include hU in
/-- The cycles of a complex of cartesian modules are cartesian. -/
theorem IsCartesian.cycles (K : CochainComplex (NerveModule U) ℕ) {j : ℕ}
    (hj : IsCartesian (K.X j)) (hj' : IsCartesian (K.X (j + 1))) : IsCartesian (K.cycles j) :=
  (IsCartesian.kernel hU hj hj' (K.d j (j + 1))).of_iso
    (IsLimit.conePointUniqueUpToIso (kernelIsKernel (K.d j (j + 1)))
      (K.cyclesIsKernel j (j + 1) (CochainComplex.next ℕ j)))

/-- Coproducts of cartesian modules are cartesian. -/
theorem IsCartesian.sigma {I : Type u} (f : I → NerveModule U) [HasCoproduct f]
    (hf : ∀ i, IsCartesian (f i)) : IsCartesian (∐ f) := fun S s ↦ by
  let F := eval U point ⋙ extendScalars.{u, u, u} (U.map (vertex s)).hom
  let G := eval U S
  let α : F ⟶ G := baseChange U (vertex s)
  have : PreservesColimitsOfShape (Discrete I) (extendScalars.{u, u, u} (U.map (vertex s)).hom) :=
    (extendRestrictScalarsAdj.{u, u, u}
      (U.map (vertex s)).hom).leftAdjoint_preservesColimits.preservesColimitsOfShape
  have : PreservesColimitsOfShape (Discrete I) (eval U point) :=
    inferInstanceAs (PreservesColimitsOfShape (Discrete I) (PresheafOfModules.evaluation.{u}
      (ringPresheaf U ⋙ forget₂ CommRingCat RingCat) (op (op point))))
  have : PreservesColimitsOfShape (Discrete I) G :=
    inferInstanceAs (PreservesColimitsOfShape (Discrete I) (PresheafOfModules.evaluation.{u}
      (ringPresheaf U ⋙ forget₂ CommRingCat RingCat) (op (op S))))
  have hi : ∀ i, IsIso (α.app (f i)) := fun i ↦ hf i S s
  let hF := isColimitOfHasCoproductOfPreservesColimit F f
  let hG := isColimitOfHasCoproductOfPreservesColimit G f
  let g := Cofan.IsColimit.desc hG fun i ↦ inv (α.app (f i)) ≫ F.map (Sigma.ι f i)
  have hg : ∀ i, G.map (Sigma.ι f i) ≫ g = inv (α.app (f i)) ≫ F.map (Sigma.ι f i) := fun i ↦
    Cofan.IsColimit.fac hG _ i
  refine ⟨g, Cofan.IsColimit.hom_ext hF _ _ fun i ↦ ?_, Cofan.IsColimit.hom_ext hG _ _ fun i ↦ ?_⟩
  · change F.map (Sigma.ι f i) ≫ α.app (∐ f) ≫ g = F.map (Sigma.ι f i) ≫ 𝟙 _
    rw [← Category.assoc, α.naturality, Category.assoc, hg, IsIso.hom_inv_id_assoc,
      Category.comp_id]
  · change G.map (Sigma.ι f i) ≫ g ≫ α.app (∐ f) = G.map (Sigma.ι f i) ≫ 𝟙 _
    rw [← Category.assoc, hg, Category.assoc, α.naturality, IsIso.inv_hom_id_assoc,
      Category.comp_id]

end DerivedGeometry.SupportConditions.NerveModule
