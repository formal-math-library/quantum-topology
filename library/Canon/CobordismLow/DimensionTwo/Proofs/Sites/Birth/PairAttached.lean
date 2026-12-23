import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Extremum.Attached
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Step.SaddleAttached
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Step.SaddleLeg

/-!
# The boxes of a pair step attach a Morse cell

A pair step of births starts from a cell with parameters whose families are saddles, for births of
indices zero and one, or maxima, for births of indices one and two.  These cells are attached to
the old bordisms to reach those with the Morse points up to a local map, as the steps of saddles
and maxima are local in them.

## Main results

* `CobordismLow.Sites.exists_attached_saddle_cell`, `exists_attached_maximum_cell`: the attachment
  along any map out of the cell with parameters of the kind of the step.
* `CobordismLow.Sites.exists_attached_saddle_directions`: for saddles with given directions.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits Set Canon Canon.Bordism HigherCat
open CobordismLow.DimensionTwo.Framed

noncomputable section

set_option maxSynthPendingDepth 3

namespace CobordismLow.Sites

open Local (Index unitIndex Sub boundary part corep vertexMap)
open Opens (fieldBord)
open CobordismLow.Slices (Directions)
open CobordismLow.DimensionTwo.Generation (minimumSub saddleSub birthSub maximumSub)

variable {S : SSet.{0}}

/-- The families at the cell of a map out of the cell with parameters. -/
def cellFamilies {F : Local.Diagram 2}
    (φ : corep (Index.mk 1 unitIndex) ⋙ tensorRight S ⟶ F) :
    S ⟶ F.obj (Index.mk 1 unitIndex) where
  app l := ↾fun s ↦ (φ.app _).app l (𝟙 (Index.mk 1 unitIndex), s)
  naturality l l' f := by
    ext s
    exact NatTrans.naturality_apply (φ.app (Index.mk 1 unitIndex)) f
      ((𝟙 (Index.mk 1 unitIndex), s) :
        ((corep (Index.mk 1 unitIndex) ⋙ tensorRight S).obj _).obj l)

/-- A map out of the cell with parameters is the map of its families at the cell. -/
theorem cellMap_cellFamilies
    (φ : corep (Index.mk 1 unitIndex) ⋙ tensorRight S ⟶ fieldBord labelType) :
    Local.cellMap (cellFamilies φ) = φ := by
  ext d l z
  exact (app_eq_map φ z).symm

/-- **The cell of saddles of a pair step** is attached to the bordisms with minima to reach those
with saddles, up to a local map. -/
theorem exists_attached_saddle_cell
    (φ : corep (Index.mk 1 unitIndex) ⋙ tensorRight S ⟶ fieldBord labelType)
    (hx : ∀ (l : SimplexCategoryᵒᵖ) (s : S.obj l),
      saddleStepSub.Mem ((φ.app _).app l (𝟙 (Index.mk 1 unitIndex), s)) ∧
        ¬ minimumSub.Mem ((φ.app _).app l (𝟙 (Index.mk 1 unitIndex), s)))
    (hleg : ∀ (d : Index 2) (t : Sub.OffPart (part (boundary 1 unitIndex)) d)
      (j : S ⟶ (saddlePart d (offLabel t) fun i ↦ vertexMap t.1 i : SSet.{0})),
      j ≫ (saddlePart d (offLabel t) fun i ↦ vertexMap t.1 i).ι =
          cellFamilies φ ≫ (fieldBord labelType).map t.1 → Canon.IsWeakEquivalence j)
    (hVU : minimumSub ≤ saddleSub) :
    ∃ (P : Local.Diagram 2) (w₀ : (part (boundary 1 unitIndex)).toDiagram ⋙ tensorRight S ⟶
        minimumSub.toDiagram) (a : minimumSub.toDiagram ⟶ P)
      (c : corep (Index.mk 1 unitIndex) ⋙ tensorRight S ⟶ P) (e : P ⟶ saddleSub.toDiagram),
      IsPushout w₀ (Functor.whiskerRight (part (boundary 1 unitIndex)).ι (tensorRight S)) a c ∧
        Local.IsLocal e ∧ a ≫ e = Sub.homOfLE hVU ∧ c ≫ e ≫ saddleSub.ι = φ := by
  obtain ⟨hφ, hB, P, a, c, e, hP, he, hae, hce⟩ := exists_attached_saddleStepSub (cellFamilies φ)
    (fun l s ↦ (hx l s).1) (fun l s ↦ (hx l s).2) hleg
  refine ⟨P, _, a, c, e ≫ Sub.homOfLE saddleStepSub_le_saddleSub, hP,
    he.comp isLocal_saddleStepSub, ?_, ?_⟩
  · rw [← Category.assoc, hae]
    rfl
  · rw [Category.assoc, Sub.homOfLE_ι, ← Category.assoc, hce]
    exact cellMap_cellFamilies φ

/-- **The cell of saddles with given directions.** When the directions of the saddles of each slot
are a weak equivalence, families of saddles at the cell whose directions are read from the
parameters by a weak equivalence attach their cell. -/
theorem exists_attached_saddle_directions
    (φ : corep (Index.mk 1 unitIndex) ⋙ tensorRight S ⟶ fieldBord labelType)
    (hx : ∀ (l : SimplexCategoryᵒᵖ) (s : S.obj l),
      saddleStepSub.Mem ((φ.app _).app l (𝟙 (Index.mk 1 unitIndex), s)) ∧
        ¬ minimumSub.Mem ((φ.app _).app l (𝟙 (Index.mk 1 unitIndex), s)))
    (R : DimensionOne.SimplexReading S Directions) (hR : Canon.IsWeakEquivalence (readingMap R))
    (C : ∀ (l : SimplexCategoryᵒᵖ) (s : S.obj l), FoldChart (familyOf (cellFamilies φ) s))
    (hC : ∀ l s, (C l s).IsPositive) (hdir : ∀ l s, (C l s).direction (hC l s) = R.read s)
    (hdirections : ∀ (d : Index 2) (β : Fin (Bridge.toCanonGamma.obj d.1).card)
      (θ : ∀ i, Fin ((d.2.unop i).len + 1) →o Fin 2), (∀ i, θ i 0 = 0 ∧ θ i (Fin.last _) = 1) →
        Canon.IsWeakEquivalence (saddleDirections (d := d) (β := β) (θ := θ)))
    (hVU : minimumSub ≤ saddleSub) :
    ∃ (P : Local.Diagram 2) (w₀ : (part (boundary 1 unitIndex)).toDiagram ⋙ tensorRight S ⟶
        minimumSub.toDiagram) (a : minimumSub.toDiagram ⟶ P)
      (c : corep (Index.mk 1 unitIndex) ⋙ tensorRight S ⟶ P) (e : P ⟶ saddleSub.toDiagram),
      IsPushout w₀ (Functor.whiskerRight (part (boundary 1 unitIndex)).ι (tensorRight S)) a c ∧
        Local.IsLocal e ∧ a ≫ e = Sub.homOfLE hVU ∧ c ≫ e ≫ saddleSub.ι = φ :=
  exists_attached_saddle_cell φ hx (fun d t j hj ↦
    isWeakEquivalence_leg_saddle R hR
      (hdirections d _ _ ((notMem_boundary_iff t.1).1 t.2).2) (cellFamilies φ) C hC hdir t.1 j hj)
    hVU

/-- **The cell of maxima of a pair step** with classes a weak
equivalence of its parameters onto the four classes is attached to the
bordisms with births of indices zero and one to reach those with maxima, up to a local map. -/
theorem exists_attached_maximum_cell (cls : S ⟶ Canon.discreteSSet (Bool × Bool))
    (hcls : Canon.IsWeakEquivalence cls)
    (φ : corep (Index.mk 1 unitIndex) ⋙ tensorRight S ⟶ fieldBord labelType)
    (hx : ∀ (l : SimplexCategoryᵒᵖ) (u : S.obj l),
      IsExtremumAt (-1) (labelQuadrant (cls.app l u)) (0 : Fin 1) (fun _ ↦ OrderHom.id)
        ((φ.app _).app l (𝟙 (Index.mk 1 unitIndex), u) :
          StructuredFamily (fieldStructure labelType) _ _ _))
    (hcontr : ∀ {C : Set (ℝ × ℝ)} {c : ℝ × ℝ}, Convex ℝ C → c ∈ C → ∀ (d : Index 2)
      (β : Fin (Bridge.toCanonGamma.obj d.1).card)
      (θ : ∀ r, Fin ((d.2.unop r).len + 1) →o Fin 2), (∀ r, θ r 0 = 0 ∧ θ r (Fin.last _) = 1) →
        Canon.IsContractibleSSet (extremumPart (-1) C d β θ : SSet.{0}))
    (hVU : birthSub ≤ maximumSub) :
    ∃ (P : Local.Diagram 2) (w₀ : (part (boundary 1 unitIndex)).toDiagram ⋙
        tensorRight S ⟶ birthSub.toDiagram)
      (a : birthSub.toDiagram ⟶ P)
      (c : corep (Index.mk 1 unitIndex) ⋙ tensorRight S ⟶ P)
      (e : P ⟶ maximumSub.toDiagram),
      IsPushout w₀ (Functor.whiskerRight (part (boundary 1 unitIndex)).ι (tensorRight _)) a c ∧
        Local.IsLocal e ∧ a ≫ e = Sub.homOfLE hVU ∧ c ≫ e ≫ maximumSub.ι = φ := by
  have hpart := fun l b ↦ mem_newPart_of_isExtremumAt (d := Index.mk 1 unitIndex)
    (z := (φ.app _).app l (𝟙 (Index.mk 1 unitIndex), b)) isOpenCondition_birthZeroOne
    isCentredStep_maximumStepSub maximum_data (hx l b)
  have hφ : ∀ {d : Index 2} {l : SimplexCategoryᵒᵖ}
      (z : ((corep (Index.mk 1 unitIndex) ⋙
        tensorRight S).obj d).obj l),
        maximumStepSub.Mem ((φ.app d).app l z) := fun {_ l} z ↦ by
    rw [app_eq_map φ z]
    exact maximumStepSub.mem_app z.1 (hpart l z.2).1.1
  obtain ⟨P, a, c, e, hP, he, hae, hce⟩ := isCentredStep_maximumStepSub.exists_attached φ hφ
    (fun l b ↦ (hpart l b).1.2) fun d t ↦
      isWeakEquivalence_leg_maximum cls hcls φ hφ (fun l b ↦ (hpart l b).1.2)
        (fun l b ↦ (hx l b).label_mem) hcontr t
  refine ⟨P, _, a, c, e ≫ Sub.homOfLE (singleSub_le_criticalSub isPartProperty_maximumStep), hP,
    he.comp isLocal_maximumStepSub, ?_, ?_⟩
  · exact (Category.assoc a e _).symm.trans ((congrArg (· ≫ Sub.homOfLE _) hae).trans rfl)
  · exact ((congrArg (fun f ↦ c ≫ f)
      ((Category.assoc e _ _).trans (congrArg (e ≫ ·) (Sub.homOfLE_ι _)))).trans
        (Category.assoc c e _).symm).trans ((congrArg (· ≫ maximumStepSub.ι) hce).trans rfl)

end CobordismLow.Sites
