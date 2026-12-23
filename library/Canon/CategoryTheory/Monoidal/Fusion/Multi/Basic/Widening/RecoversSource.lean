import Canon.CategoryTheory.Monoidal.Fusion.Multi.Basic.Sanity

universe w v u v' u'
namespace CategoryTheory
open MonoidalCategory Limits
variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- For multi-fusion `C`, `D` (the six binders of `IsQuotientCategory` on each) and monoidal
`F : C ⥤ D`, `Functor.IsDominant` unfolds to its defining clause: every simple object of `D`
has a monomorphism into some `F(T)`, `T ∈ C`. Of `F` only the monoidal structure is bound.
That clause is the source's surjective tensor functor, and a unital tensor functor of the
source carries a monoidal structure.
See more: Etingof–Nikshych–Ostrik, On fusion categories, §5.7, prose, pdf p. 20.
Catalogue: qt-def-surjective-dominant-tensor-functor. -/
theorem Functor.isDominant_iff_of_multifusion_monoidal [Abelian C] [CategoryTheory.Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [IsMultifusionCategory k C]
    {D : Type u'} [Category.{v'} D] [Abelian D] [CategoryTheory.Linear k D] [MonoidalCategory D]
    [MonoidalPreadditive D] [MonoidalLinear k D] [RigidCategory D] [IsMultifusionCategory k D]
    (F : C ⥤ D) [F.Monoidal] :
    F.IsDominant ↔ ∀ Y : D, Simple Y → ∃ (T : C) (f : Y ⟶ F.obj T), Mono f :=
  Iff.rfl

end CategoryTheory
