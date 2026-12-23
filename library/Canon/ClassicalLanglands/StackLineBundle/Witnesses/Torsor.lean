import Canon.ClassicalLanglands.StackLineBundle
import Canon.Lemmas.FurtherNotions.StackSections.Restriction
import Mathlib.CategoryTheory.SingleObj

/-!
# Modules on the stack of trivial torsors

The trivial torsors of a group `G` on the schemes over `B` form a stack: a map of them is a map of
schemes with an element of `G`. A module `M` on `B` with an action of `G` gives a module on this
stack, the constant module with value `M` on which the maps act by their elements of `G`.
-/

noncomputable section

universe u v w t

open CategoryTheory

namespace AlgebraicGeometry.StackTorsor

open Scheme.Modules hiding pullback

section Twist

variable {B : Scheme.{u}} {Y : Type w} [Category.{v} Y] {π : Y ⥤ Over B} {G : Type t} [Group G]

/-- The element of the group that belongs to a map of the stack. -/
def element (χ : Y ⥤ SingleObj G) {a b : Y} (f : a ⟶ b) : G := χ.map f

theorem element_comp (χ : Y ⥤ SingleObj G) {a b c : Y} (f : a ⟶ b) (g : b ⟶ c) :
    element χ (f ≫ g) = element χ g * element χ f :=
  χ.map_comp f g

/-- The module `L` on which the maps of the stack act in addition through an action of `G`. -/
def twist (L : StackModule π) (χ : Y ⥤ SingleObj G) (ρ : G → (L ⟶ L)) (h₁ : ρ 1 = 𝟙 L)
    (hρ : ∀ g g', ρ (g * g') = ρ g ≫ ρ g') : StackModule π where
  obj := L.obj
  map {a _} f := L.map f ≫ (ρ (element χ f)).app a
  isIso_map {a _} f := by
    have : IsIso ((ρ (element χ f)).app a) := ⟨(ρ (element χ f)⁻¹).app a, by
      rw [← StackModule.comp_app, ← hρ, mul_inv_cancel, h₁, StackModule.id_app], by
      rw [← StackModule.comp_app, ← hρ, inv_mul_cancel, h₁, StackModule.id_app]⟩
    infer_instance
  map_comp {a b c} f g := by
    rw [element_comp, hρ, StackModule.comp_app, (Scheme.Modules.pullback (π.map f).left).map_comp,
      Category.assoc, (ρ (element χ g)).naturality_assoc, reassoc_of% L.map_comp f g]

variable (π) {M N : B.Modules} [M.IsQuasicoherent] [N.IsQuasicoherent]

/-- A map of modules on the base gives a map of the constant modules. -/
def constMap (e : M ⟶ N) : StackModule.const π M ⟶ StackModule.const π N where
  app y := (Scheme.Modules.pullback (π.obj y).hom).map e
  naturality {_ b} f := ((pullbackComp (π.map f).left (π.obj b).hom).hom ≫
    (pullbackCongr (Over.w (π.map f))).hom).naturality e

/-- The comparison maps of a constant module take the inverse images of a section to one another. -/
theorem const_map_pullbackSec {a b : Y} (f : a ⟶ b) (s : Γ(M, ⊤)) :
    ((StackModule.const π M).map f).app ⊤ (pullbackSec (π.map f).left _ ⊤
      (pullbackSec (π.obj b).hom M ⊤ s)) = pullbackSec (π.obj a).hom M ⊤ s :=
  FurtherNotions.StackSections.comparison_pullbackSec _ M s

end Twist

/-- The trivial torsors of `G` on the schemes over `B`. -/
abbrev TrivialTorsor (B : Scheme.{u}) (G : Type t) := Over B × SingleObj G

/-- The base of a trivial torsor. -/
abbrev base (B : Scheme.{u}) (G : Type t) [Monoid G] : TrivialTorsor B G ⥤ Over B :=
  CategoryTheory.Prod.fst _ _

variable {B : Scheme.{u}} {G : Type t} [Group G] {M : B.Modules} [M.IsQuasicoherent]
  (ρ : G → (M ⟶ M))
  (h₁ : ρ 1 = 𝟙 M) (hρ : ∀ g g', ρ (g * g') = ρ g ≫ ρ g')

/-- The module on the stack of trivial torsors that is given by an action of `G` on the module `M`
on the base. -/
def torsorModule : StackModule (base B G) :=
  twist (StackModule.const _ M) (CategoryTheory.Prod.snd _ _) (fun g => constMap _ (ρ g))
    (StackModule.hom_ext fun _ => by rw [h₁]; exact CategoryTheory.Functor.map_id _ _)
    fun g g' => StackModule.hom_ext fun _ => by rw [hρ]; exact Functor.map_comp _ _ _

/-- A map of trivial torsors takes the inverse images of a section to those of its translate. -/
theorem torsorModule_map_pullbackSec {a b : TrivialTorsor B G} (f : a ⟶ b) (s : Γ(M, ⊤)) :
    ((torsorModule ρ h₁ hρ).map f).app ⊤ (pullbackSec f.1.left _ ⊤ (pullbackSec b.1.hom M ⊤ s)) =
      pullbackSec a.1.hom M ⊤ ((ρ f.2).app ⊤ s) := by
  refine (congrArg (((Scheme.Modules.pullback a.1.hom).map (ρ f.2)).app ⊤)
    (const_map_pullbackSec (base B G) f s)).trans ?_
  exact pullback_map_pullbackSec a.1.hom (ρ f.2) s

end AlgebraicGeometry.StackTorsor

end
