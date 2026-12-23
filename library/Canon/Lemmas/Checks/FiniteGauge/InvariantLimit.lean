/-
The invariant sections of a hermitian line bundle over a groupoid are the limit of the bundle.
-/
import Canon.FiniteGauge.InvariantSection

/-!
# Invariant sections as a limit

Freed and Quinn remark that the space of the invariant sections of a functor from a groupoid to the
metrized lines is a limit.  Here the families that satisfy `FiniteGauge.IsInvariantSection`, with
their values at the objects of the groupoid, are a limit cone of the functor to complex vector
spaces.

## Main definitions

* `Checks.GaugeTheory.sectionsCone F`: the space of the invariant sections with its evaluations.
* `Checks.GaugeTheory.isLimitSectionsCone F`: it is a limit cone.
-/

universe u v w

open CategoryTheory FiniteGauge

noncomputable section

namespace Checks.GaugeTheory

variable {C : Type u} [Category.{v} C] [IsGroupoid C] (F : C ⥤ HermitianSpace.{max u w})
  [∀ c : C, Fact (Module.finrank ℂ (F.obj c) = 1)]

/-- The complex vector space of the invariant sections of a hermitian line bundle over a groupoid,
with the evaluations at the objects of the groupoid. -/
def sectionsCone :
    Limits.Cone (F ⋙ forget₂ HermitianSpace.{max u w} (ModuleCat.{max u w} ℂ)) where
  pt := ModuleCat.of ℂ (ModuleCat.sectionsSubmodule
    (F ⋙ forget₂ HermitianSpace.{max u w} (ModuleCat.{max u w} ℂ)))
  π :=
    { app := fun c => ModuleCat.ofHom ((LinearMap.proj c).comp (Submodule.subtype _))
      naturality := fun _ _ ψ => ModuleCat.hom_ext (LinearMap.ext fun s => (s.2 ψ).symm) }

/-- The point of the cone consists of the invariant sections. -/
theorem mem_sectionsCone_iff (s : ∀ c : C, F.obj c) :
    (∃ t : (sectionsCone F).pt, ∀ c, ConcreteCategory.hom ((sectionsCone F).π.app c) t = s c) ↔
      IsInvariantSection F s :=
  ⟨fun ⟨t, ht⟩ => (funext ht : t.1 = s) ▸ t.2, fun h => ⟨⟨s, h⟩, fun _ => rfl⟩⟩

/-- **The space of the invariant sections is the limit of the line bundle**: compatible linear maps
from a vector space to the lines are the components of exactly one linear map to the space of the
invariant sections. -/
def isLimitSectionsCone : Limits.IsLimit (sectionsCone F) where
  lift t := ModuleCat.ofHom (LinearMap.codRestrict _ (LinearMap.pi fun c => (t.π.app c).hom)
    fun x _ _ ψ => (congrArg (fun f => ModuleCat.Hom.hom f x) (t.w ψ) :))
  fac _ _ := rfl
  uniq _ _ h := ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (funext fun c =>
    congrArg (fun f => ModuleCat.Hom.hom f x) (h c)))

end Checks.GaugeTheory
