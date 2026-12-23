/-
The pentagons of the associators of whiskers.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.AssociatorAxioms

/-!
# The pentagons of the associators of whiskers

Each of the associators of two right whiskers, of two left whiskers and of a left with a right
one is an associator of horizontal fusions. So every pentagon built from them is that of four
sectors, of which three are vacuum sectors.

## Main results

* `FieldTheoryResults.ConformalNets.Operations.whiskerCompositeRight_pentagon`,
  `FieldTheoryResults.ConformalNets.Operations.whiskerCompositeLeft_pentagon`: two whiskers on one side.
* `FieldTheoryResults.ConformalNets.Operations.whiskerAssociator_pentagon_right`,
  `FieldTheoryResults.ConformalNets.Operations.whiskerAssociator_pentagon_left`: whiskers on both sides.
-/

open CategoryTheory VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

namespace Operations

variable {op : Operations} {A B C N M : FiniteNet}

/-- **The pentagon of right whiskers.** -/
theorem whiskerCompositeRight_pentagon {D D₂ : Defect A B} (H : DefectSector D D₂)
    {E : Defect B C} {F : Defect C N} {G : Defect N M} {cEF : op.VacuumPresentation E F}
    {cFG : op.VacuumPresentation F G} {c₁ : op.VacuumPresentation (op.comp E F) G}
    {c₂ : op.VacuumPresentation E (op.comp F G)} (hc : IsAssociativeTriple cEF cFG c₁ c₂)
    {k₁ : (⟨A, M, _, _, op.whiskerRight (op.whiskerRight (op.whiskerRight H E) F) G⟩ :
        SectorObj) ⟶ ⟨A, M, _, _, op.whiskerRight (op.whiskerRight H (op.comp E F)) G⟩}
    (hu₁ : IsFusedFirst op (op.compAssociator D E F).hom G (SectorObj.upperFunctor.map k₁))
    (hl₁ : IsFusedFirst op (op.compAssociator D₂ E F).hom G (SectorObj.lowerFunctor.map k₁))
    (hk₁ : IsHorizontalValue (op.rightFusion (op.whiskerRight (op.whiskerRight H E) F) G)
      (op.rightFusion (op.whiskerRight H (op.comp E F)) G) (whiskerCompositeRight H cEF).hom
      (SectorHom.id ⟨N, M, G, G, op.vacuum G⟩) (SectorHom.toCLM k₁))
    {k₅ : (⟨A, M, _, _, op.whiskerRight H (op.comp (op.comp E F) G)⟩ : SectorObj) ⟶
      ⟨A, M, _, _, op.whiskerRight H (op.comp E (op.comp F G))⟩}
    (hu₅ : IsFusedSecond op D (op.compAssociator E F G).hom (SectorObj.upperFunctor.map k₅))
    (hl₅ : IsFusedSecond op D₂ (op.compAssociator E F G).hom (SectorObj.lowerFunctor.map k₅))
    (hk₅ : IsHorizontalValue (op.rightFusion H (op.comp (op.comp E F) G))
      (op.rightFusion H (op.comp E (op.comp F G))) (SectorHom.id ⟨A, B, D, D₂, H⟩)
      (op.vacuumFunctor.map (op.compAssociator E F G).hom) (SectorHom.toCLM k₅)) :
    (whiskerCompositeRight (op.whiskerRight H E) cFG).hom ≫ (whiskerCompositeRight H c₂).hom =
      k₁ ≫ (whiskerCompositeRight H c₁).hom ≫ k₅ := by
  obtain ⟨p₁, q₁, ha⟩ := (exists_whiskerCompositeRight H cEF).choose_spec
  obtain ⟨p₂, q₂, h₁₅⟩ := (exists_whiskerCompositeRight (op.whiskerRight H E) cFG).choose_spec
  obtain ⟨p₃, q₃, h₅₄⟩ := (exists_whiskerCompositeRight H c₂).choose_spec
  obtain ⟨p₄, q₄, h₂₃⟩ := (exists_whiskerCompositeRight H c₁).choose_spec
  obtain ⟨v₁, -⟩ := op.vacuumFunctor_map_boundary (op.compAssociator E F G).hom
  exact ha.pentagon_comm hc (congrArg DefectHom.src v₁ :) h₁₅ h₅₄ hk₁ h₂₃ hk₅
    ((congrArg₂ (· ≫ ·) p₂ p₃).trans ((compAssociator_pentagon hu₁ hu₅).trans
      (congrArg₂ (· ≫ ·) rfl (congrArg₂ (· ≫ ·) p₄.symm rfl))))
    ((congrArg₂ (· ≫ ·) q₂ q₃).trans ((compAssociator_pentagon hl₁ hl₅).trans
      (congrArg₂ (· ≫ ·) rfl (congrArg₂ (· ≫ ·) q₄.symm rfl))))

/-- **The pentagon of left whiskers.** -/
theorem whiskerCompositeLeft_pentagon {D : Defect A B} {E : Defect B C} {F : Defect C N}
    {G G₂ : Defect N M} (K : DefectSector G G₂) {cDE : op.VacuumPresentation D E}
    {cEF : op.VacuumPresentation E F} {c₁ : op.VacuumPresentation (op.comp D E) F}
    {c₂ : op.VacuumPresentation D (op.comp E F)} (hc : IsAssociativeTriple cDE cEF c₁ c₂)
    {k₁ : (⟨A, M, _, _, op.whiskerLeft (op.comp (op.comp D E) F) K⟩ : SectorObj) ⟶
      ⟨A, M, _, _, op.whiskerLeft (op.comp D (op.comp E F)) K⟩}
    (hu₁ : IsFusedFirst op (op.compAssociator D E F).hom G (SectorObj.upperFunctor.map k₁))
    (hl₁ : IsFusedFirst op (op.compAssociator D E F).hom G₂ (SectorObj.lowerFunctor.map k₁))
    (hk₁ : IsHorizontalValue (op.leftFusion (op.comp (op.comp D E) F) K)
      (op.leftFusion (op.comp D (op.comp E F)) K)
      (op.vacuumFunctor.map (op.compAssociator D E F).hom) (SectorHom.id ⟨N, M, G, G₂, K⟩)
      (SectorHom.toCLM k₁))
    {k₅ : (⟨A, M, _, _, op.whiskerLeft D (op.whiskerLeft (op.comp E F) K)⟩ : SectorObj) ⟶
      ⟨A, M, _, _, op.whiskerLeft D (op.whiskerLeft E (op.whiskerLeft F K))⟩}
    (hu₅ : IsFusedSecond op D (op.compAssociator E F G).hom (SectorObj.upperFunctor.map k₅))
    (hl₅ : IsFusedSecond op D (op.compAssociator E F G₂).hom (SectorObj.lowerFunctor.map k₅))
    (hk₅ : IsHorizontalValue (op.leftFusion D (op.whiskerLeft (op.comp E F) K))
      (op.leftFusion D (op.whiskerLeft E (op.whiskerLeft F K)))
      (SectorHom.id ⟨A, B, D, D, op.vacuum D⟩) (whiskerCompositeLeft cEF K).hom
      (SectorHom.toCLM k₅)) :
    (whiskerCompositeLeft c₁ K).hom ≫ (whiskerCompositeLeft cDE (op.whiskerLeft F K)).hom =
      k₁ ≫ (whiskerCompositeLeft c₂ K).hom ≫ k₅ := by
  obtain ⟨p₁, q₁, hb⟩ := (exists_whiskerCompositeLeft cEF K).choose_spec
  obtain ⟨p₂, q₂, h₁₅⟩ := (exists_whiskerCompositeLeft c₁ K).choose_spec
  obtain ⟨p₃, q₃, h₅₄⟩ := (exists_whiskerCompositeLeft cDE (op.whiskerLeft F K)).choose_spec
  obtain ⟨p₄, q₄, h₂₃⟩ := (exists_whiskerCompositeLeft c₂ K).choose_spec
  exact hc.pentagon_comm hb (congrArg DefectHom.src p₁ :) h₁₅ h₅₄ hk₁ h₂₃ hk₅
    ((congrArg₂ (· ≫ ·) p₂ p₃).trans ((compAssociator_pentagon hu₁ hu₅).trans
      (congrArg₂ (· ≫ ·) rfl (congrArg₂ (· ≫ ·) p₄.symm rfl))))
    ((congrArg₂ (· ≫ ·) q₂ q₃).trans ((compAssociator_pentagon hl₁ hl₅).trans
      (congrArg₂ (· ≫ ·) rfl (congrArg₂ (· ≫ ·) q₄.symm rfl))))

/-- **The pentagon of a left whisker and two right ones.** -/
theorem whiskerAssociator_pentagon_right (D : Defect A B) {E E₂ : Defect B C}
    (K : DefectSector E E₂) {F : Defect C N} {G : Defect N M} (cFG : op.VacuumPresentation F G)
    {k₁ : (⟨A, M, _, _, op.whiskerRight (op.whiskerRight (op.whiskerLeft D K) F) G⟩ :
        SectorObj) ⟶ ⟨A, M, _, _, op.whiskerRight (op.whiskerLeft D (op.whiskerRight K F)) G⟩}
    (hu₁ : IsFusedFirst op (op.compAssociator D E F).hom G (SectorObj.upperFunctor.map k₁))
    (hl₁ : IsFusedFirst op (op.compAssociator D E₂ F).hom G (SectorObj.lowerFunctor.map k₁))
    (hk₁ : IsHorizontalValue (op.rightFusion (op.whiskerRight (op.whiskerLeft D K) F) G)
      (op.rightFusion (op.whiskerLeft D (op.whiskerRight K F)) G)
      (op.whiskerAssociator D K F).hom (SectorHom.id ⟨N, M, G, G, op.vacuum G⟩)
      (SectorHom.toCLM k₁))
    {k₅ : (⟨A, M, _, _, op.whiskerLeft D (op.whiskerRight (op.whiskerRight K F) G)⟩ :
        SectorObj) ⟶ ⟨A, M, _, _, op.whiskerLeft D (op.whiskerRight K (op.comp F G))⟩}
    (hu₅ : IsFusedSecond op D (op.compAssociator E F G).hom (SectorObj.upperFunctor.map k₅))
    (hl₅ : IsFusedSecond op D (op.compAssociator E₂ F G).hom (SectorObj.lowerFunctor.map k₅))
    (hk₅ : IsHorizontalValue (op.leftFusion D (op.whiskerRight (op.whiskerRight K F) G))
      (op.leftFusion D (op.whiskerRight K (op.comp F G)))
      (SectorHom.id ⟨A, B, D, D, op.vacuum D⟩) (whiskerCompositeRight K cFG).hom
      (SectorHom.toCLM k₅)) :
    (whiskerCompositeRight (op.whiskerLeft D K) cFG).hom ≫
        (op.whiskerAssociator D K (op.comp F G)).hom =
      k₁ ≫ (op.whiskerAssociator D (op.whiskerRight K F) G).hom ≫ k₅ := by
  obtain ⟨-, -, ha⟩ := (op.exists_whiskerAssociator D K F).choose_spec
  obtain ⟨p₁, q₁, hb⟩ := (exists_whiskerCompositeRight K cFG).choose_spec
  obtain ⟨p₂, q₂, h₁₅⟩ := (exists_whiskerCompositeRight (op.whiskerLeft D K) cFG).choose_spec
  obtain ⟨p₃, q₃, h₅₄⟩ := (op.exists_whiskerAssociator D K (op.comp F G)).choose_spec
  obtain ⟨p₄, q₄, h₂₃⟩ := (op.exists_whiskerAssociator D (op.whiskerRight K F) G).choose_spec
  exact ha.pentagon_comm hb (congrArg DefectHom.src p₁ :) h₁₅ h₅₄ hk₁ h₂₃ hk₅
    ((congrArg₂ (· ≫ ·) p₂ p₃).trans ((compAssociator_pentagon hu₁ hu₅).trans
      (congrArg₂ (· ≫ ·) rfl (congrArg₂ (· ≫ ·) p₄.symm rfl))))
    ((congrArg₂ (· ≫ ·) q₂ q₃).trans ((compAssociator_pentagon hl₁ hl₅).trans
      (congrArg₂ (· ≫ ·) rfl (congrArg₂ (· ≫ ·) q₄.symm rfl))))

/-- **The pentagon of two left whiskers and a right one.** -/
theorem whiskerAssociator_pentagon_left {D : Defect A B} {E : Defect B C}
    (cDE : op.VacuumPresentation D E) {F F₂ : Defect C N} (K : DefectSector F F₂)
    (G : Defect N M)
    {k₁ : (⟨A, M, _, _, op.whiskerRight (op.whiskerLeft (op.comp D E) K) G⟩ : SectorObj) ⟶
      ⟨A, M, _, _, op.whiskerRight (op.whiskerLeft D (op.whiskerLeft E K)) G⟩}
    (hu₁ : IsFusedFirst op (op.compAssociator D E F).hom G (SectorObj.upperFunctor.map k₁))
    (hl₁ : IsFusedFirst op (op.compAssociator D E F₂).hom G (SectorObj.lowerFunctor.map k₁))
    (hk₁ : IsHorizontalValue (op.rightFusion (op.whiskerLeft (op.comp D E) K) G)
      (op.rightFusion (op.whiskerLeft D (op.whiskerLeft E K)) G)
      (whiskerCompositeLeft cDE K).hom (SectorHom.id ⟨N, M, G, G, op.vacuum G⟩)
      (SectorHom.toCLM k₁))
    {k₅ : (⟨A, M, _, _, op.whiskerLeft D (op.whiskerRight (op.whiskerLeft E K) G)⟩ :
        SectorObj) ⟶ ⟨A, M, _, _, op.whiskerLeft D (op.whiskerLeft E (op.whiskerRight K G))⟩}
    (hu₅ : IsFusedSecond op D (op.compAssociator E F G).hom (SectorObj.upperFunctor.map k₅))
    (hl₅ : IsFusedSecond op D (op.compAssociator E F₂ G).hom (SectorObj.lowerFunctor.map k₅))
    (hk₅ : IsHorizontalValue (op.leftFusion D (op.whiskerRight (op.whiskerLeft E K) G))
      (op.leftFusion D (op.whiskerLeft E (op.whiskerRight K G)))
      (SectorHom.id ⟨A, B, D, D, op.vacuum D⟩) (op.whiskerAssociator E K G).hom
      (SectorHom.toCLM k₅)) :
    (op.whiskerAssociator (op.comp D E) K G).hom ≫
        (whiskerCompositeLeft cDE (op.whiskerRight K G)).hom =
      k₁ ≫ (op.whiskerAssociator D (op.whiskerLeft E K) G).hom ≫ k₅ := by
  obtain ⟨-, -, ha⟩ := (exists_whiskerCompositeLeft cDE K).choose_spec
  obtain ⟨p₁, q₁, hb⟩ := (op.exists_whiskerAssociator E K G).choose_spec
  obtain ⟨p₂, q₂, h₁₅⟩ := (op.exists_whiskerAssociator (op.comp D E) K G).choose_spec
  obtain ⟨p₃, q₃, h₅₄⟩ := (exists_whiskerCompositeLeft cDE (op.whiskerRight K G)).choose_spec
  obtain ⟨p₄, q₄, h₂₃⟩ := (op.exists_whiskerAssociator D (op.whiskerLeft E K) G).choose_spec
  exact ha.pentagon_comm hb (congrArg DefectHom.src p₁ :) h₁₅ h₅₄ hk₁ h₂₃ hk₅
    ((congrArg₂ (· ≫ ·) p₂ p₃).trans ((compAssociator_pentagon hu₁ hu₅).trans
      (congrArg₂ (· ≫ ·) rfl (congrArg₂ (· ≫ ·) p₄.symm rfl))))
    ((congrArg₂ (· ≫ ·) q₂ q₃).trans ((compAssociator_pentagon hl₁ hl₅).trans
      (congrArg₂ (· ≫ ·) rfl (congrArg₂ (· ≫ ·) q₄.symm rfl))))

end Operations

end FieldTheoryResults.ConformalNets

end
