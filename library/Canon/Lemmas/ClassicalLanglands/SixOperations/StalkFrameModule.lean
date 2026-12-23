import Canon.Lemmas.ClassicalLanglands.LocalFrame.ModuleLocalization
import Canon.Lemmas.ClassicalLanglands.SixOperations.StalkFrame
import Mathlib.Algebra.Category.ModuleCat.Stalk

/-!
# The stalks of `D_X`-modules along the frames

The stalk at a point of a sheaf of `D_X`-modules is a module over the stalk of `D_X`, germs being
semilinear.  For a quasi-coherent one the germs from an affine open with coordinates localise
along the frames.

## Main results

* `DerivedGeometry.moduleGerm_smul`: germs are semilinear.
* `DerivedGeometry.isModuleLocalization_moduleGerm`: they localise for quasi-coherent modules.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace DerivedGeometry

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k)))
  (M : SheafOfModules.{u} (differentialOperatorSheaf X)) (x : X.left)

/-- The stalk of a sheaf of `D_X`-modules at a point. -/
abbrev StalkModule : Type u :=
  ↑(TopCat.Presheaf.stalk M.val.presheaf x)

variable {V : X.left.Opens} (hxV : x ∈ V)

/-- The germ at a point of a section of a sheaf of `D_X`-modules. -/
def moduleGerm : sectionsModule X M V →+ StalkModule X M x :=
  (TopCat.Presheaf.germ M.val.presheaf V x hxV).hom

omit [CharZero k] in
/-- Germs are semilinear over the germs of operators. -/
theorem moduleGerm_smul (P : differentialOperatorsOn X V) (m : sectionsModule X M V) :
    moduleGerm X M x hxV (P • m) = operatorGerm X x hxV P • moduleGerm X M x hxV m :=
  PresheafOfModules.germ_ringCat_smul M.val x V hxV P m

omit [CharZero k] in
theorem moduleGerm_restrict {W : X.left.Opens} (h : W ≤ V) (hxW : x ∈ W)
    (m : sectionsModule X M V) :
    moduleGerm X M x hxW (restrictModule X M h m) = moduleGerm X M x hxV m :=
  TopCat.Presheaf.germ_res_apply M.val.presheaf (homOfLE h) x hxW m

variable {U : X.left.Opens} (hU : IsAffineOpen U) {n : ℕ}
  (c : CoordinateSystem k Γ(X.left, U) (Fin n)) {x} (hx : x ∈ U)

/-- For a quasi-coherent module the germs from an affine open with coordinates are a localisation
at the prime of the point. -/
theorem isModuleLocalization_moduleGerm (hM : ((forgetAction X).obj M).IsQuasicoherent) :
    letI := stalkAlgebra X hx
    DifferentialFrame.IsModuleLocalization (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
      (differentialFrameOn X hU c) (stalkFrame X hU c hx) (operatorGerm X x hx)
      (moduleGerm X M x hx) := by
  let := stalkAlgebra X hx
  have := hU.isLocalization_stalk ⟨x, hx⟩
  have hloc := Scheme.Modules.isLocalizingOn_of_isAffineOpen (M := (forgetAction X).obj M) hU
  have hmem : ∀ g : Γ(X.left, U), x ∈ X.left.basicOpen g →
      g ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl := fun g hxg =>
    (IsLocalization.AtPrime.isUnit_to_map_iff (X.left.presheaf.stalk x)
      (hU.primeIdealOf ⟨x, hx⟩).asIdeal g).1 ((X.left.mem_basicOpen g x hx).1 hxg)
  refine { isFrameLocalization_operatorGerm X hU c hx with
    map_smul := moduleGerm_smul X M x hx
    surj := fun y => ?_
    exists_of_eq_zero := fun m hm => ?_ }
  · obtain ⟨W, hxW, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq M.val.presheaf y
    obtain ⟨g, hgW, hxg⟩ := hU.exists_basicOpen_le ⟨x, hxW⟩ hx
    obtain ⟨j, t, ht⟩ := hloc.exists_lift g (restrictModule X M hgW s)
    refine ⟨g ^ j, pow_mem (hmem g hxg) j, t, ?_⟩
    rw [← (isFrameLocalization_operatorGerm X hU c hx).map_coeff, coe_differentialFrameOn_coeff]
    refine Eq.trans ?_ ((moduleGerm_restrict X M x hx (X.left.basicOpen_le g) hxg t).symm.trans
      rfl).symm
    refine Eq.trans ?_ (congrArg (moduleGerm X M x hxg) ht).symm
    refine Eq.trans ?_ (moduleGerm_smul X M x hxg (mulOn X _ _) (restrictModule X M hgW s)).symm
    refine congrArg₂ (fun (r : OperatorStalk X x) (v : StalkModule X M x) => r • v) ?_
      (moduleGerm_restrict X M x hxW hgW hxg s).symm
    rw [← stalkCoeff_germ, ← stalkCoeff_germ]
    refine congrArg (stalkCoeff X x) ?_
    rw [← map_pow]
    exact (TopCat.Presheaf.germ_res_apply X.left.presheaf (homOfLE (X.left.basicOpen_le g)) x hxg
      (g ^ j)).symm
  · obtain ⟨W, hxW, i, i', hij⟩ := TopCat.Presheaf.germ_eq M.val.presheaf x hx hx m 0
      (hm.trans (map_zero _).symm)
    obtain ⟨g, hgW, hxg⟩ := hU.exists_basicOpen_le ⟨x, hxW⟩ hx
    have h0 : restrictModule X M (X.left.basicOpen_le g) m = 0 := by
      refine Eq.trans ?_ ((congrArg (restrictModule X M hgW) (hij.trans (map_zero _))).trans
        (map_zero (restrictModule X M hgW)))
      exact PresheafOfModules.map_comp_apply M.val i.op (homOfLE hgW).op m
    obtain ⟨j, hj⟩ := hloc.exists_torsion g m h0
    refine ⟨g ^ j, pow_mem (hmem g hxg) j, ?_⟩
    rw [coe_differentialFrameOn_coeff]
    exact hj

end DerivedGeometry
