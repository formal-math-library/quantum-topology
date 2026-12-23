import Canon.Lemmas.CategoryTheory.Adjunction.SplitFamilyDerived
import Canon.Lemmas.ClassicalLanglands.SixOperations.LocalOnCover

/-!
# Sheaves of modules on a space split into finitely many disjoint opens

For finitely many pairwise disjoint opens covering a space, sheaves of modules and their derived
category are the product of those of the opens: the restrictions are orthogonal and jointly
conservative, and their right adjoints, the direct images, are exact.

## Main results

* `ClassicalLanglands.restrictSplitFamily`: the splitting of sheaves of modules.
* `ClassicalLanglands.derivedRestrictSplitFamily`: the splitting of the derived category.
-/

universe w w' u t

open CategoryTheory Limits TopologicalSpace Opposite

noncomputable section

namespace ClassicalLanglands

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}

/-- A module over a sheaf of rings has no sections over the empty open. -/
lemma subsingleton_sections_of_le_bot (M : SheafOfModules.{u} R) {V : Opens X} (hV : V ≤ ⊥) :
    Subsingleton (M.val.obj (op V)) :=
  ⟨fun a b => TopCat.Sheaf.eq_of_locally_eq'
    (⟨M.val.presheaf, M.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat X)
    (fun e : PEmpty.{u + 1} => e.elim) V (fun e => e.elim) (fun _ hx => (hV hx).elim) a b
    fun e => e.elim⟩

/-- The direct image from an open restricts to zero on a disjoint open. -/
theorem isZero_restrictModules_directImageModules {D D' : Opens X} (h : D ⊓ D' = ⊥)
    (N : SheafOfModules.{u} (restrictSheafRing D R)) :
    IsZero ((restrictModules D' R).obj ((directImageModules D R).obj N)) := by
  rw [IsZero.iff_id_eq_zero]
  refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun V =>
    ModuleCat.hom_ext (LinearMap.ext fun s => ?_))
  have hle : (Opens.map D.inclusion').obj ((openImage D').obj V.unop) ≤ ⊥ := fun x hx => by
    obtain ⟨y, -, hy⟩ := hx
    exact (h.le (show x.1 ∈ D ⊓ D' from ⟨x.2, (show y.1 = x.1 from hy) ▸ y.2⟩)).elim
  exact (subsingleton_sections_of_le_bot N hle).elim _ _

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

variable {ι : Type t} {W : ι → Opens X} (hdisj : Pairwise fun i j => W i ⊓ W j = ⊥)
  (hcov : ⨆ i, W i = ⊤)

/-- Sheaves of modules split along a finite disjoint open cover. -/
def restrictSplitFamily :
    SplitFamily (fun i => restrictModules (W i) R) (fun i => directImageModules (W i) R) where
  adj i := restrictModulesAdjunction (W i) R
  additive _ := inferInstance
  isIso_counit _ _ := inferInstance
  isZero _ _ h N := isZero_restrictModules_directImageModules (hdisj h) N
  isIso f hf := isIso_of_forall_isIso_restrictModules hcov f hf

include hdisj hcov in
/-- The direct image from a member of a finite disjoint open cover is exact. -/
theorem preservesFiniteColimits_directImageModules [Finite ι] (i : ι) :
    PreservesFiniteColimits (directImageModules (W i) R) :=
  have : PreservesColimitsOfSize.{0, 0} (directImageModules (W i) R) :=
    ((restrictSplitFamily (R := R) hdisj hcov).leftAdjunction i).leftAdjoint_preservesColimits
  PreservesColimitsOfSize.preservesFiniteColimits _

instance (D : Opens X) : PreservesFiniteLimits (directImageModules D R) :=
  have : PreservesLimitsOfSize.{0, 0} (directImageModules D R) :=
    (restrictModulesAdjunction D R).rightAdjoint_preservesLimits
  PreservesLimitsOfSize.preservesFiniteLimits _

variable [HasDerivedCategory.{w} (SheafOfModules.{u} R)]
  [∀ i, HasDerivedCategory.{w'} (SheafOfModules.{u} (restrictSheafRing (W i) R))]

/-- The derived direct image from a member of a finite disjoint open cover. -/
def partExtension [Finite ι] (i : ι) :
    DerivedCategory (SheafOfModules.{u} (restrictSheafRing (W i) R)) ⥤
      DerivedCategory (SheafOfModules.{u} R) :=
  haveI := preservesFiniteColimits_directImageModules (R := R) hdisj hcov i
  (directImageModules (W i) R).mapDerivedCategory

/-- The derived category splits along a finite disjoint open cover. -/
def derivedRestrictSplitFamily [Finite ι] :
    SplitFamily (fun i => (restrictModules (W i) R).mapDerivedCategory)
      (partExtension (R := R) hdisj hcov) :=
  haveI : ∀ i, PreservesFiniteColimits (directImageModules (W i) R) := fun i =>
    preservesFiniteColimits_directImageModules (R := R) hdisj hcov i
  (restrictSplitFamily (R := R) hdisj hcov).mapDerived

end ClassicalLanglands
