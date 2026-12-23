import Canon.AlgebraicTopology.Quasicategory.CategoricalPattern

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite Topology

namespace SSet.CategoricalPatternSanity

open CategoryTheory.NFoldSimplicialObject SSet.CategoricalPattern

/-- `ℝ¹` is Delta-generated (it is one of the generating spaces). -/
local instance : DeltaGeneratedSpace (Fin 1 → ℝ) :=
  inferInstanceAs (IsGeneratedBy (fun n : ℕ ↦ Fin n → ℝ) ((fun n : ℕ ↦ Fin n → ℝ) 1))

/-- The empty space (Delta-generated coreflection of `∅`). -/
abbrev emptySpace : DeltaGenerated.{0} := TopCat.toDeltaGenerated.obj (TopCat.of PEmpty)

/-- The one-point space. -/
abbrev pointSpace : DeltaGenerated.{0} := DeltaGenerated.of PUnit

/-- The line `ℝ¹`. -/
abbrev lineSpace : DeltaGenerated.{0} := DeltaGenerated.of (Fin 1 → ℝ)

/-- The path `s ↦ s` in `ℝ¹`, from `0` to `1`. -/
def unitPath : C(unitInterval, Fin 1 → ℝ) :=
  ⟨fun s _ => (s : ℝ), continuous_pi fun _ => continuous_subtype_val⟩

/-- The constant n-fold simplicial space at `Z`. -/
abbrev constSpace (n : ℕ) (Z : DeltaGenerated.{0}) : NFoldSimplicialObject n DeltaGenerated.{0} :=
  (Functor.const _).obj Z

/-- The map `∅ → ∗`. -/
def emptyToPoint : emptySpace ⟶ pointSpace :=
  ObjectProperty.homMk (TopCat.ofHom (ContinuousMap.const _ PUnit.unit))

/-- The point `v ∈ ℝ¹` as a map `∗ → ℝ¹`. -/
def pointAt (v : Fin 1 → ℝ) : pointSpace ⟶ lineSpace :=
  ObjectProperty.homMk (TopCat.ofHom (ContinuousMap.const _ v))

/-- The square of empty n-fold simplicial spaces (identities) is a homotopy pullback. -/
theorem isHomotopyPullback_empty (n : ℕ) :
    IsHomotopyPullback (𝟙 (constSpace n emptySpace)) (𝟙 _) (𝟙 _) (𝟙 _) := by
  refine ⟨rfl, fun k => ⟨⟨fun a _ _ => ?_, fun b => ?_⟩, fun _ x => PEmpty.elim x⟩⟩
  · induction a with | mk x => exact PEmpty.elim x
  · induction b with
    | mk y =>
      exact PEmpty.elim
        (WithGeneratedByTopology.equiv (X := fun n : ℕ ↦ Fin n → ℝ) y).1.2.1

/-- The strict pullback square `∅ → ∗`, `∅ → ∗`, `0 : ∗ → ℝ¹`, `1 : ∗ → ℝ¹` (constant in every
level) is not a homotopy pullback: the homotopy pullback contains the path from `0` to `1`. -/
theorem not_isHomotopyPullback_strict (n : ℕ) :
    ¬ IsHomotopyPullback ((Functor.const (Fin n → SimplexCategoryᵒᵖ)).map emptyToPoint)
      ((Functor.const _).map emptyToPoint) ((Functor.const _).map (pointAt (unitPath 0)))
      ((Functor.const _).map (pointAt (unitPath 1))) := by
  rintro ⟨_, h⟩
  obtain ⟨x, -⟩ := (h fun _ => op ⦋0⦌).1.2
    (ZerothHomotopy.mk ((WithGeneratedByTopology.equiv (X := fun n : ℕ ↦ Fin n → ℝ)).symm
      ⟨(unitPath, PUnit.unit, PUnit.unit), rfl, rfl⟩))
  induction x with | mk x => exact PEmpty.elim x

/-- The nondegenerate edge `0 → 1` of `Δ[1]`. -/
def ι₀₁ : (Δ[1] : SSet.{0}) _⦋1⦌ := stdSimplex.objEquiv.symm (𝟙 _)

/-- The canonical pattern marks a nondegenerate edge (`0 → 1` in `Δ[1]`). -/
theorem ι₀₁_mem_canonical :
    ι₀₁ ∈ (canonical Δ[1]).markedEdges ∧ ι₀₁ ∉ (Δ[1] : SSet.{0}).degenerate 1 := by
  refine ⟨Set.mem_univ _, ?_⟩
  rw [← mem_nonDegenerate_iff_notMem_degenerate]
  exact stdSimplex.objEquiv_symm_id_mem_nonDegenerate 1

/-- Every marked simplicial set over `S` lies over the canonical pattern:
`(Set⁺_Δ)_{/P} = (Set⁺_Δ)_{/S}`. -/
theorem compatible_canonical (S : SSet.{u}) (M : SSet.MarkedOver S Unit) :
    (canonical S).compatible M :=
  fun _ _ => Set.mem_univ _

/-- The canonical pattern has no cone diagrams. -/
theorem isEmpty_canonical_index (S : SSet.{u}) : IsEmpty (canonical S).Index :=
  ⟨fun α => PEmpty.elim α⟩

/-- `P0` has no cone diagrams. -/
theorem isEmpty_point_index : IsEmpty (point.{u}).Index :=
  ⟨fun α => PEmpty.elim α⟩

/-- Every marked simplicial set over `Δ⁰` lies over `P0`: `(Set⁺_Δ)_{/P0} = Set⁺_Δ`. -/
theorem compatible_point (M : SSet.MarkedOver Δ[0] Unit) : point.{u}.compatible M :=
  fun _ _ => Set.mem_univ _

section SectionPattern

variable {C : SSet.{u}} (P : CategoricalPattern C) (K : SSet.MarkedOver C Unit)
  (h : ∀ α (s : P.CocartesianSection K α) e,
    (s.1 ≫ pullback.fst K.hom (P.diagram α)).app _ e ∈ K.marked ())

/-- Each diagram `p''_{α,s}` of `P''` lies over the diagram `p_α` of `P`. -/
theorem sectionPattern_diagram_comp (a : (P.sectionPattern K h).Index) :
    (P.sectionPattern K h).diagram a ≫ K.hom = P.diagram a.1 := by
  obtain ⟨α, s, hs, -⟩ := a
  show (s ≫ pullback.fst K.hom (P.diagram α)) ≫ K.hom = P.diagram α
  rw [Category.assoc, pullback.condition, ← Category.assoc, hs, Category.id_comp]

/-- A 2-simplex of `K` is marked by `P''` exactly when its image in `C` is in `T`. -/
theorem mem_sectionPattern_markedTriangles_iff (t : K.obj _⦋2⦌) :
    t ∈ (P.sectionPattern K h).markedTriangles ↔ K.hom.app _ t ∈ P.markedTriangles :=
  Iff.rfl

/-- Over the canonical pattern (no diagrams), `P''` has no diagrams. -/
theorem isEmpty_sectionPattern_canonical_index :
    IsEmpty ((canonical C).sectionPattern K fun α => PEmpty.elim α).Index :=
  ⟨fun a => PEmpty.elim a.1⟩

end SectionPattern

/-- The empty simplicial set. -/
def emptySSet : SSet.{0} := (Functor.const _).obj PEmpty

/-- `∅ → Δ⁰`, nothing marked. -/
def emptyOver : SSet.MarkedOver Δ[0] Unit where
  obj := emptySSet
  hom := stdSimplex.isTerminalObj₀.from _
  marked _ := ∅
  degenerate_subset _ x _ := PEmpty.elim x

/-- `Δ⁰ → Δ⁰`, every edge marked. -/
def pointOver : SSet.MarkedOver Δ[0] Unit where
  obj := Δ[0]
  hom := 𝟙 _
  marked _ := Set.univ
  degenerate_subset _ := Set.subset_univ _

/-- `∅` as an object of `(Set⁺_Δ)_{/P0}`. -/
def emptyObj : point.MarkedOver := ⟨emptyOver, fun _ _ => Set.mem_univ _⟩

/-- `Δ⁰` as an object of `(Set⁺_Δ)_{/P0}`. -/
def pointObj : point.MarkedOver := ⟨pointOver, fun _ _ => Set.mem_univ _⟩

/-- The map `∅ → Δ⁰` in `(Set⁺_Δ)_{/P0}`. -/
def emptyToPointObj : emptyObj ⟶ pointObj :=
  ObjectProperty.homMk ⟨stdSimplex.isTerminalObj₀.from _,
    stdSimplex.isTerminalObj₀.hom_ext _ _, fun _ _ _ => Set.mem_univ _⟩

/-- `Δ⁰` is not good for `∅ → Δ⁰`: `Map(Δ⁰, ∅)` is empty and `Map(Δ⁰, Δ⁰)` is not. -/
theorem not_isGood_emptyToPoint : ¬ IsGood emptyToPointObj pointObj := by
  rintro ⟨g, -, -⟩
  exact PEmpty.elim ((SSet.MarkedOver.Hom.hom (SSet.MarkedOver.mappingObjEquiv pointOver emptyOver
    ⦋0⦌ (g.app (op ⦋0⦌) (SSet.MarkedOver.homEquivVertex pointOver pointOver (𝟙 _))))).app
      (op ⦋0⦌) (yonedaEquiv (lift (𝟙 Δ[0]) (𝟙 Δ[0]))))

/-- Every object is good for an identity map. -/
theorem isGood_id {S : SSet.{u}} {P : CategoricalPattern S} (X W : P.MarkedOver) :
    IsGood (𝟙 X) W := by
  have h : SSet.MarkedOver.mappingPostcomp W.obj (𝟙 X : X ⟶ X).hom =
      𝟙 (SSet.MarkedOver.mapping W.obj X.obj) := by
    show Functor.whiskerLeft _ (yoneda.map (𝟙 X.obj)) = 𝟙 _
    rw [yoneda.map_id]
    rfl
  refine ⟨𝟙 _, ⟨?_⟩, ⟨?_⟩⟩
  · show SSet.Homotopy (SSet.MarkedOver.mappingPostcomp W.obj (𝟙 X : X ⟶ X).hom ≫
      𝟙 (SSet.MarkedOver.mapping W.obj X.obj)) (𝟙 (SSet.MarkedOver.mapping W.obj X.obj))
    rw [h, Category.comp_id]
    exact SSet.RelativeMorphism.Homotopy.refl _
  · show SSet.Homotopy (𝟙 (SSet.MarkedOver.mapping W.obj X.obj) ≫
      SSet.MarkedOver.mappingPostcomp W.obj (𝟙 X : X ⟶ X).hom)
      (𝟙 (SSet.MarkedOver.mapping W.obj X.obj))
    rw [h, Category.comp_id]
    exact SSet.RelativeMorphism.Homotopy.refl _

/-- An element of a set has category number `-1`. -/
theorem categoryNumber_setElement : CategoryLevel.setElement.categoryNumber = -1 := rfl

/-- A set (a 0-category) has category number `0`, a 2-category `2`. -/
theorem categoryNumber_set :
    (CategoryLevel.nCategory 0).categoryNumber = 0 ∧
      (CategoryLevel.nCategory 2).categoryNumber = 2 :=
  ⟨rfl, rfl⟩

/-- Distinct tiers have distinct category numbers. -/
theorem categoryNumber_injective : Function.Injective CategoryLevel.categoryNumber := by
  rintro (_ | m) (_ | m') h <;> simp only [CategoryLevel.categoryNumber] at h
  all_goals first | rfl | (exfalso; omega) | (congr 1; omega)

/-- The category numbers are exactly the integers `≥ -1`. -/
theorem range_categoryNumber : Set.range CategoryLevel.categoryNumber = {z | -1 ≤ z} := by
  ext z
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_ | m, rfl⟩
    · exact le_refl (-1 : ℤ)
    · show (-1 : ℤ) ≤ m
      omega
  · intro hz
    by_cases h0 : 0 ≤ z
    · exact ⟨.nCategory z.toNat, show ((z.toNat : ℕ) : ℤ) = z by omega⟩
    · exact ⟨.setElement, show (-1 : ℤ) = z by omega⟩

end SSet.CategoricalPatternSanity
