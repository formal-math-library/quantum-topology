/-
Modules killed by an invariant ideal as modules over the quotient nerve.
-/
import Canon.Lemmas.DerivedGeometry.SupportConditions.FiniteDimension.ExtendAlong
import Canon.Lemmas.DerivedGeometry.SupportConditions.FiniteDimension.Vertexwise
import Mathlib.Algebra.Module.Torsion.Basic

/-!
# Modules killed by an invariant ideal

A cartesian module killed by an invariant ideal is unchanged by extension to the quotient nerve at
every nonempty set, so its cohomology may be computed over the quotient.

## Main results

* `DerivedGeometry.SupportConditions.NerveModule.bijective_extendAlongUnit_quotientProj`
* `DerivedGeometry.SupportConditions.NerveModule.isZero_homology_cochains_of_quotientNerve`
-/

open CategoryTheory Limits Opposite FintypeCat

universe u

namespace DerivedGeometry.SupportConditions.NerveModule

open ChangeOfRings ModuleCat

variable {U : FintypeCat.{0} ⥤ CommRingCat.{u}} {I : Ideal (U.obj point)} {M : NerveModule U}
  (hI : IsInvariant U I) (hM : IsCartesian M) (hk : KilledBy I M)

include hI hM hk in
/-- The ideal at all vertices kills the value at a nonempty set. -/
theorem smul_eq_zero_of_mem_vertexIdeal {S : FintypeCat.{0}} (s : S) {a : U.obj S}
    (ha : a ∈ vertexIdeal U I S) (x : (eval U S).obj M) : a • x = 0 := by
  obtain ⟨z, rfl⟩ := (hM.bijective_liftAddHom (vertex s) PUnit.unit).surjective x
  rw [hI.vertexIdeal_eq s, Ideal.map] at ha
  induction z using TensorProduct.induction_on with
  | zero => exact (congrArg (a • ·) (map_zero _)).trans (smul_zero _)
  | add y y' hy hy' =>
    exact (congrArg (a • ·) (map_add _ y y')).trans ((smul_add _ _ _).trans
      ((congrArg₂ (· + ·) hy hy').trans (add_zero _)))
  | tmul c m =>
    let c' : U.obj S := c
    let p : (eval U S).obj M := transition M (vertex s) m
    refine (congrArg (a • ·) (liftAddHom_tmul ((restriction U (vertex s)).app M) c m)).trans ?_
    refine (smul_comm a c' p).trans ((congrArg (fun w : (eval U S).obj M => c' • w) ?_).trans
      (smul_zero c'))
    induction ha using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨i, hi, rfl⟩ := hb
      refine (toSemilinearAddHom_smul ((restriction U (vertex s)).app M) i m).symm.trans ?_
      rw [hk i hi m, map_zero]
    | zero => exact zero_smul _ _
    | add b b' _ _ hb hb' => rw [add_smul, hb, hb', add_zero]
    | smul d b _ hb => rw [smul_assoc, hb, smul_zero]

/-- Extension of scalars to a quotient does nothing to a module killed by the ideal. -/
private lemma bijective_extendUnitAddHom_quotient {A : CommRingCat.{u}} {J : Ideal A}
    {N : ModuleCat.{u} A} (h : ∀ a ∈ J, ∀ x : N, a • x = 0) :
    Function.Bijective (extendUnitAddHom (CommRingCat.ofHom (Ideal.Quotient.mk J)) N) := by
  let f : A ⟶ CommRingCat.of (A ⧸ J) := CommRingCat.ofHom (Ideal.Quotient.mk J)
  let hN : Module.IsTorsionBySet A N J := fun x a => h a.1 a.2 x
  let _ := hN.module
  let P : ModuleCat.{u} (CommRingCat.of (A ⧸ J)) := ModuleCat.of (A ⧸ J) N
  let φ : N ⟶ (restrictScalars f.hom).obj P :=
    ofSemilinearAddHom (N := P) (AddMonoidHom.id N) fun a x =>
      (Module.IsTorsionBySet.mk_smul hN a x).symm
  have h₁ : ∀ x, liftAddHom φ (extendUnitAddHom f N x) = x := fun x =>
    (liftAddHom_tmul φ 1 x).trans (one_smul _ (x : P))
  refine ⟨fun x y hxy => ((h₁ x).symm.trans (congrArg (liftAddHom φ) hxy)).trans (h₁ y),
    fun z => ?_⟩
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | add z z' hz hz' =>
    obtain ⟨x, hx⟩ := hz
    obtain ⟨x', hx'⟩ := hz'
    exact ⟨x + x', (map_add _ x x').trans (congrArg₂ (· + ·) hx hx')⟩
  | tmul c x =>
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
    exact ⟨a • x, (extendUnitAddHom_smul f N a x).trans
      (tmul_eq_smul_extendUnitAddHom f N (f a) x).symm⟩

include hI hM hk in
/-- At a nonempty set a cartesian module killed by an invariant ideal is its extension to the
quotient nerve. -/
theorem bijective_extendAlongUnit_quotientProj {S : FintypeCat.{0}} (s : S) :
    Function.Bijective (extendAlongUnit (quotientProj U I) M S) :=
  bijective_extendUnitAddHom_quotient fun _ ha x =>
    smul_eq_zero_of_mem_vertexIdeal hI hM hk s ha x

include hI hM hk in
/-- The cohomology of a cartesian module killed by an invariant ideal vanishes if that of its
extension to the quotient nerve does. -/
theorem isZero_homology_cochains_of_quotientNerve {n : ℕ}
    (h : IsZero (((cochains (quotientNerve U I)).obj
      (extendAlong (quotientProj U I) M)).homology n)) :
    IsZero (((cochains U).obj M).homology n) := by
  let φ : (underlying U).obj M ⟶
      (underlying (quotientNerve U I)).obj (extendAlong (quotientProj U I) M) :=
    { app := fun S => AddCommGrpCat.ofHom (extendAlongUnit (quotientProj U I) M S)
      naturality := fun _ _ f => AddCommGrpCat.hom_ext (AddMonoidHom.ext fun m =>
        (extendAlongUnit_transition (quotientProj U I) M f m).symm) }
  have : ∀ i, IsIso ((FintypeCat.cochains.map φ).f i) := fun i =>
    (ConcreteCategory.isIso_iff_bijective (φ.app (of (Fin (i + 1))))).mpr
      (bijective_extendAlongUnit_quotientProj hI hM hk (0 : Fin (i + 1)))
  have := HomologicalComplex.Hom.isIso_of_components (FintypeCat.cochains.map φ)
  exact h.of_iso ((HomologicalComplex.homologyFunctor _ _ n).mapIso
    (asIso (FintypeCat.cochains.map φ)))

end DerivedGeometry.SupportConditions.NerveModule
