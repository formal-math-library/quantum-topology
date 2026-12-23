/-
Factorizable and anomaly-free BP Hopf algebras, and functors preserving BP Hopf algebras.
-/
import Canon.CategoryTheory.Monoidal.BPHopf

/-!
# Factorizable, anomaly-free BP Hopf algebras and their images under functors

## Main definitions

* `CategoryTheory.BPHopfObj.IsFactorizable`: axiom `(f)`.
* `CategoryTheory.BPHopfObj.IsAnomalyFree`: axiom `(n)`.
* `CategoryTheory.BPHopfObj.IsMappedTo F A B`: a monoidal functor carries one BP Hopf algebra to
  another.
-/

universe v u v' u'

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj HopfObj

namespace CategoryTheory.BPHopfObj

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {X : C}

/-- A BP Hopf algebra is factorizable when applying the integral form to the first factor of the
copairing gives the integral element.

See more: bbrp-algebraic-presentation-4 p.25 -/
def IsFactorizable (H : BPHopfObj X) : Prop :=
  H.copairing ≫ H.integral ▷ X ≫ (λ_ X).hom = H.cointegral

/-- A BP Hopf algebra is anomaly-free when the integral form takes the value one on the image of
the unit under the ribbon morphism.

See more: bbrp-algebraic-presentation-4 p.25 -/
def IsAnomalyFree (H : BPHopfObj X) : Prop :=
  H.hopf.toBimonObj.toMonObj.one ≫ H.ribbon.hom ≫ H.integral = 𝟙 (𝟙_ C)

variable {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [BraidedCategory D] {Y : D}

/-- The monoidal functor `F` carries the BP Hopf algebra `A` to the BP Hopf algebra `B`: some
isomorphism of the image of the underlying object with that of `B` carries the images of the
product, unit, coproduct, counit, antipode, ribbon morphism, integral form, integral element and
copairing of `A` to those of `B`.

See more: bbrp-algebraic-presentation-4 p.20 -/
def IsMappedTo (F : C ⥤ D) [F.Monoidal] (A : BPHopfObj X) (B : BPHopfObj Y) : Prop :=
  letI := A.hopf
  letI := B.hopf
  ∃ e : F.obj X ≅ Y,
    Functor.LaxMonoidal.μ F X X ≫ F.map μ[X] ≫ e.hom = (e.hom ⊗ₘ e.hom) ≫ μ[Y] ∧
    Functor.LaxMonoidal.ε F ≫ F.map η[X] ≫ e.hom = η[Y] ∧
    F.map Δ[X] ≫ Functor.OplaxMonoidal.δ F X X ≫ (e.hom ⊗ₘ e.hom) = e.hom ≫ Δ[Y] ∧
    F.map ε[X] ≫ Functor.OplaxMonoidal.η F = e.hom ≫ ε[Y] ∧
    F.map (HopfObj.antipode (X := X)) ≫ e.hom = e.hom ≫ HopfObj.antipode (X := Y) ∧
    F.map A.ribbon.hom ≫ e.hom = e.hom ≫ B.ribbon.hom ∧
    F.map A.integral ≫ Functor.OplaxMonoidal.η F = e.hom ≫ B.integral ∧
    Functor.LaxMonoidal.ε F ≫ F.map A.cointegral ≫ e.hom = B.cointegral ∧
    Functor.LaxMonoidal.ε F ≫ F.map A.copairing ≫ Functor.OplaxMonoidal.δ F X X ≫ (e.hom ⊗ₘ e.hom) = B.copairing

end CategoryTheory.BPHopfObj
