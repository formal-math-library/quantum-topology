/-
Square-zero thickenings of categories of complexes.
-/
import Canon.Lemmas.Algebra.Homology.DerivedCategory.SquareZero.Thickening

/-!
# Square-zero thickenings of categories of complexes

A square-zero thickening gives one on complexes, term by term.  A natural flat cover gives
natural flat presentations.

## Main definitions and results

* `CategoryTheory.SquareZeroThickening.mapComplexes`
* `CategoryTheory.SquareZeroThickening.isFlat_mapComplexes`
* `CategoryTheory.SquareZeroThickening.Cover`, `Cover.presentation`, `Cover.mapComplexes`
-/

universe v v' u u'

open CategoryTheory Category Limits

noncomputable section

namespace CategoryTheory.SquareZeroThickening

variable {B : Type u} [Category.{v} B] [Abelian B] {B' : Type u'} [Category.{v'} B'] [Abelian B']
  (𝔗 : SquareZeroThickening B B')

instance : 𝔗.T.Additive :=
  have : (𝔗.T ⋙ 𝔗.i).Additive := Functor.additive_of_iso 𝔗.twistIso
  ⟨fun {X Y f g} => 𝔗.i.map_injective (by
    rw [← Functor.comp_map, Functor.map_add (F := 𝔗.T ⋙ 𝔗.i), Functor.map_add]; rfl)⟩

instance : PreservesFiniteLimits 𝔗.T where
  preservesFiniteLimits J _ _ :=
    have : PreservesLimitsOfShape J (𝔗.T ⋙ 𝔗.i) := preservesLimitsOfShape_of_natIso 𝔗.twistIso
    preservesLimitsOfShape_of_reflects_of_preserves 𝔗.T 𝔗.i

instance : PreservesFiniteColimits 𝔗.T where
  preservesFiniteColimits J _ _ :=
    have : PreservesColimitsOfShape J (𝔗.T ⋙ 𝔗.i) :=
      preservesColimitsOfShape_of_natIso 𝔗.twistIso
    preservesColimitsOfShape_of_reflects_of_preserves 𝔗.T 𝔗.i

variable {ι : Type*} (c : ComplexShape ι)

/-- A square-zero thickening, on complexes. -/
@[simps i red T T']
def mapComplexes :
    SquareZeroThickening (HomologicalComplex B c) (HomologicalComplex B' c) where
  i := 𝔗.i.mapHomologicalComplex c
  red := 𝔗.red.mapHomologicalComplex c
  T := 𝔗.T.mapHomologicalComplex c
  T' := 𝔗.T'.mapHomologicalComplex c
  unit :=
    { app := fun X =>
        { f := fun n => 𝔗.unit.app (X.X n)
          comm' := fun _ _ _ => (𝔗.unit.naturality _).symm }
      naturality := fun _ _ φ => by ext n; exact 𝔗.unit.naturality (φ.f n) }
  ε :=
    { app := fun X =>
        { f := fun n => 𝔗.ε.app (X.X n)
          comm' := fun _ _ _ => (𝔗.ε.naturality _).symm }
      naturality := fun _ _ φ => by ext n; exact 𝔗.ε.naturality (φ.f n) }
  twistIso := NatIso.ofComponents
    (fun X => HomologicalComplex.Hom.isoOfComponents (fun n => 𝔗.twistIso.app (X.X n))
      fun _ _ _ => (𝔗.twistIso.hom.naturality _).symm)
    fun φ => by ext n; exact 𝔗.twistIso.hom.naturality (φ.f n)
  ε_i _ := by ext n; exact 𝔗.ε_i _
  zero _ := by ext n; exact 𝔗.zero _
  exact _ := HomologicalComplex.exact_of_degreewise_exact _ fun n => 𝔗.exact _
  epi_unit _ := HomologicalComplex.epi_of_epi_f _ fun n => 𝔗.epi_unit _

/-- A complex of flat objects is flat. -/
theorem isFlat_mapComplexes {X : HomologicalComplex B' c} (h : ∀ n, 𝔗.IsFlat (X.X n)) :
    (𝔗.mapComplexes c).IsFlat X := fun A z hz => by
  ext n
  exact h n (z.f n) (congrArg (fun φ => φ.f n) hz)

/-- A natural flat cover. -/
structure Cover where
  /-- The cover. -/
  F : B' ⥤ B'
  [additive : F.Additive]
  /-- The projection. -/
  η : F ⟶ 𝟭 B'
  epi : ∀ X, Epi (η.app X)
  isFlat : ∀ X, 𝔗.IsFlat (F.obj X)

namespace Cover

variable {𝔗} (𝔠 : 𝔗.Cover)

instance : 𝔠.F.Additive := 𝔠.additive

instance (X : B') : Epi (𝔠.η.app X) := 𝔠.epi X

/-- The presentation by the cover. -/
def presentation (N : B) : 𝔗.Presentation N where
  K := kernel (𝔠.η.app (𝔗.i.obj N))
  W := 𝔠.F.obj (𝔗.i.obj N)
  ι := kernel.ι _
  π := 𝔠.η.app (𝔗.i.obj N)
  zero := kernel.condition _
  shortExact := { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel _) }
  isFlat := 𝔠.isFlat _

/-- A cover, on complexes. -/
def mapComplexes : (𝔗.mapComplexes c).Cover where
  F := 𝔠.F.mapHomologicalComplex c
  η :=
    { app := fun X =>
        { f := fun n => 𝔠.η.app (X.X n)
          comm' := fun _ _ _ => (𝔠.η.naturality _).symm }
      naturality := fun _ _ φ => by ext n; exact 𝔠.η.naturality (φ.f n) }
  epi _ := HomologicalComplex.epi_of_epi_f _ fun n => 𝔠.epi _
  isFlat _ := 𝔗.isFlat_mapComplexes c fun _ => 𝔠.isFlat _

end Cover

end CategoryTheory.SquareZeroThickening

end
