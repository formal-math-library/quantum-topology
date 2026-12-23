/-
The two compositions of 2-morphisms of the Gray category of a defect theory.
-/
import Canon.DefectTQFT.Gray.Diagram

/-!
# Composing 2-morphisms of `T'_Z`

A 2-morphism of `T'_Z` between two words of surfaces is a sequence of lines. There are two ways of
composing two of them, written here in the order of the Gray category, the factor applied last
first; on sequences they are `DefectTQFT.StepSequence.comp` and `DefectTQFT.StepSequence.box`.

## Main definitions

* `DefectTQFT.StepSequence.horizontalTensor α β`: the composite `α ⊗ β` in a hom 2-category.
* `DefectTQFT.StepSequence.grayProduct Y X`: the product `Y □ X` of composable factors.
-/

universe u

namespace DefectTQFT.StepSequence

variable {D : DefectData₃.{u}} {a b c : D.D3}

/-- The horizontal composite `α ⊗ β` of 2-morphisms of `T'_Z` between 1-morphisms from `a` to `b`,
the composite of `β` and `α` in the hom 2-category: the lines of `β`, at the larger values of the
middle coordinate, followed by those of `α`.

See more: carqueville-meusburger-schaumann-3d-defect-tqft p.34
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.34

Convention: diagrams joined and rescaled are recorded, as everywhere for 2-morphisms, by the sequence of their lines, which is read from large to small middle coordinate. -/
abbrev horizontalTensor {f g h : SurfaceWord D a b} (α : StepSequence LineLabel g h)
    (β : StepSequence LineLabel f g) : StepSequence LineLabel f h :=
  β.comp α

/-- The Gray product `Y □ X` of 2-morphisms `X` from `a` to `b` and `Y` from `b` to `c`: the lines
of `X`, squeezed to the front beside the source of `Y`, followed by those of `Y`, squeezed to the
back beside the target of `X`. So it is a 2-morphism between the fused words of surfaces, in which
those of `X` are the ones in front.

See more: carqueville-meusburger-schaumann-3d-defect-tqft p.34
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.20
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.34
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.20

Convention: 2-morphisms are recorded by sequences of lines and fused words list the surfaces from front to back. -/
abbrev grayProduct {f f' : SurfaceWord D a b} {g g' : SurfaceWord D b c}
    (Y : StepSequence LineLabel g g') (X : StepSequence LineLabel f f') :
    StepSequence LineLabel (f.comp g) (f'.comp g') :=
  X.box Y

end DefectTQFT.StepSequence
