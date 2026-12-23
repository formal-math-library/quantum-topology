import Canon.CategoryTheory.Monoidal.Graphical.Pivotal


namespace CategoryTheory

universe u

namespace AutonomousSignature

open AutonomousObjTerm

variable (S : AutonomousSignature.{u})

theorem exists_windingDiagram_yank (x : S.Obj) :
    ∃ d : S.WindingDiagram (.of x) (.of x), d.length = 2 :=
  ⟨(Quiver.Path.nil.cons
      (c := (⟨[(x, 0), (x, 1), (x, 0)]⟩ : S.LabelledBoundary windingLabels))
      (LabelledLayer.mk [(x, 0)] (.cap x 0) []
        (by simp [windingLabels, Generator.dom])
        (by simp [Generator.cod]))).cons
    (LabelledLayer.mk [] (.cup x 0) [(x, 0)]
      (by simp [Generator.dom])
      (by simp [windingLabels, Generator.cod])), rfl⟩

end AutonomousSignature

end CategoryTheory
