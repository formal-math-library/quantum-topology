/-
The associator of a left and a right whisker.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.AssociatorNatural
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.TripleAssociator
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.Vacuum

/-!
# The associator of a left and a right whisker

A sector whiskered on the left and then on the right, and the same in the other order, are the two
iterated horizontal fusions of it with the two vacuum sectors. The associator of these joins them
over the associators of the composite defects, naturally in all morphisms.

## Main definitions

* `FieldTheoryResults.ConformalNets.Operations.whiskerAssociator`: the isomorphism.

## Main results

* `FieldTheoryResults.ConformalNets.Operations.whiskerAssociator_natural`: it is natural.
-/

open CategoryTheory VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

namespace Operations

variable (op : Operations) {A B C N A' B' C' N' : FiniteNet}

/-- The two orders of whiskering on either side are joined over the associators by the associator
of horizontal fusion. -/
theorem exists_whiskerAssociator (D : Defect A B) {E E₂ : Defect B C} (K : DefectSector E E₂)
    (G : Defect C N) :
    ∃ e : (⟨A, N, _, _, op.whiskerRight (op.whiskerLeft D K) G⟩ : SectorObj) ≅
        ⟨A, N, _, _, op.whiskerLeft D (op.whiskerRight K G)⟩,
      SectorObj.upperFunctor.map e.hom = (op.compAssociator D E G).hom ∧
      SectorObj.lowerFunctor.map e.hom = (op.compAssociator D E₂ G).hom ∧
      IsTripleAssociator (op.leftFusion D K) (op.rightFusion (op.whiskerLeft D K) G)
        (op.rightFusion K G) (op.leftFusion D (op.whiskerRight K G)) (SectorHom.toCLM e.hom) :=
  exists_tripleAssociatorIso _ _ _ _ (op.exists_compAssociator D E G).choose_spec
    (op.exists_compAssociator D E₂ G).choose_spec

/-- The associator of a left and a right whisker. -/
def whiskerAssociator (D : Defect A B) {E E₂ : Defect B C} (K : DefectSector E E₂)
    (G : Defect C N) :
    (⟨A, N, _, _, op.whiskerRight (op.whiskerLeft D K) G⟩ : SectorObj) ≅
      ⟨A, N, _, _, op.whiskerLeft D (op.whiskerRight K G)⟩ :=
  (op.exists_whiskerAssociator D K G).choose

/-- **The associator of a left and a right whisker is natural** for the values of the whiskers on
morphisms, as soon as the associators of the composite defects commute with their values on the
two defects. -/
theorem whiskerAssociator_natural {D : Defect A B} {E E₂ : Defect B C} {K : DefectSector E E₂}
    {G : Defect C N} {D' : Defect A' B'} {E' E₂' : Defect B' C'} {K' : DefectSector E' E₂'}
    {G' : Defect C' N'} (d : DefectHom ⟨A, B, D⟩ ⟨A', B', D'⟩)
    (g : SectorHom ⟨B, C, E, E₂, K⟩ ⟨B', C', E', E₂', K'⟩)
    (e : DefectHom ⟨C, N, G⟩ ⟨C', N', G'⟩)
    (m₁ : SectorHom ⟨A, C, _, _, op.whiskerLeft D K⟩ ⟨A', C', _, _, op.whiskerLeft D' K'⟩)
    (m₂ : SectorHom ⟨B, N, _, _, op.whiskerRight K G⟩ ⟨B', N', _, _, op.whiskerRight K' G'⟩)
    (h₂ : m₂.src = g.src)
    {k : (⟨A, N, _, _, op.whiskerRight (op.whiskerLeft D K) G⟩ : SectorObj) ⟶
      ⟨A', N', _, _, op.whiskerRight (op.whiskerLeft D' K') G'⟩}
    {l : (⟨A, N, _, _, op.whiskerLeft D (op.whiskerRight K G)⟩ : SectorObj) ⟶
      ⟨A', N', _, _, op.whiskerLeft D' (op.whiskerRight K' G')⟩}
    (v₁ : IsHorizontalValue (op.leftFusion D K) (op.leftFusion D' K')
      (op.vacuumFunctor.map (X := ⟨A, B, D⟩) (Y := ⟨A', B', D'⟩) d) g m₁.toCLM)
    (v₂ : IsHorizontalValue (op.rightFusion K G) (op.rightFusion K' G') g
      (op.vacuumFunctor.map (X := ⟨C, N, G⟩) (Y := ⟨C', N', G'⟩) e) m₂.toCLM)
    (v₃ : IsHorizontalValue (op.rightFusion (op.whiskerLeft D K) G)
      (op.rightFusion (op.whiskerLeft D' K') G') m₁
      (op.vacuumFunctor.map (X := ⟨C, N, G⟩) (Y := ⟨C', N', G'⟩) e) (SectorHom.toCLM k))
    (v₄ : IsHorizontalValue (op.leftFusion D (op.whiskerRight K G))
      (op.leftFusion D' (op.whiskerRight K' G'))
      (op.vacuumFunctor.map (X := ⟨A, B, D⟩) (Y := ⟨A', B', D'⟩) d) m₂ (SectorHom.toCLM l))
    (hu : SectorObj.upperFunctor.map k ≫ (op.compAssociator D' E' G').hom =
      (op.compAssociator D E G).hom ≫ SectorObj.upperFunctor.map l)
    (hl : SectorObj.lowerFunctor.map k ≫ (op.compAssociator D' E₂' G').hom =
      (op.compAssociator D E₂ G).hom ≫ SectorObj.lowerFunctor.map l) :
    k ≫ (op.whiskerAssociator D' K' G').hom = (op.whiskerAssociator D K G).hom ≫ l := by
  obtain ⟨hu₁, hl₁, hW⟩ := (op.exists_whiskerAssociator D K G).choose_spec
  obtain ⟨hu₁', hl₁', hW'⟩ := (op.exists_whiskerAssociator D' K' G').choose_spec
  exact hW.comm hW' h₂ v₁ v₂ v₃ v₄
    ((congrArg (_ ≫ ·) hu₁').trans (hu.trans (congrArg (· ≫ _) hu₁).symm))
    ((congrArg (_ ≫ ·) hl₁').trans (hl.trans (congrArg (· ≫ _) hl₁).symm))

end Operations

end FieldTheoryResults.ConformalNets

end
