import Canon.AlgebraicTopology.SimplicialCategory.HomotopyCategory
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj

universe u

open CategoryTheory MonoidalCategory Topology Simplicial Opposite SSet

namespace HomotopyCategorySanity

/-- The empty simplicial set. -/
def emptySSet : SSet.{0} := (Functor.const SimplexCategoryᵒᵖ).obj PEmpty.{1}

/-- The empty simplicial set is a Kan complex: a horn has a vertex, so no horn maps into it. -/
instance : KanComplex emptySSet := by
  refine KanComplex.iff.2 (fun n i f _ => ?_)
  exact PEmpty.elim ((f (i.succAbove 0) (Fin.succAbove_ne i 0)).app _
    (stdSimplex.const n 0 (op ⦋0⦌)))

/-- Isomorphisms of simplicial sets are weak equivalences. -/
theorem isWeakEquivalence_of_isIso {X Y : SSet.{0}} (f : X ⟶ Y) [IsIso f] :
    IsWeakEquivalence f := by
  intro K _
  refine ⟨fun g => ⟨inv f ≫ g, by rw [IsIso.hom_inv_id_assoc]; exact Relation.EqvGen.refl _⟩,
    fun h h' hh => ?_⟩
  have key : ∀ a b : X ⟶ K, Relation.EqvGen (fun a b : X ⟶ K => Nonempty (Homotopy a b)) a b →
      Relation.EqvGen (fun a b : Y ⟶ K => Nonempty (Homotopy a b)) (inv f ≫ a) (inv f ≫ b) := by
    intro a b hab
    induction hab with
    | rel a b hr =>
      exact .rel _ _ ⟨RelativeMorphism.Homotopy.precomp hr.some
        (RelativeMorphism.botEquiv.symm (inv f)) (Subcomplex.isInitialBot.hom_ext _ _)⟩
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
  simpa using key _ _ hh

/-- The singular complex of an empty space has no simplices. -/
theorem isEmpty_toSSet_obj (X : TopCat.{0}) [IsEmpty X] (n : SimplexCategoryᵒᵖ) :
    IsEmpty ((TopCat.toSSet.obj X).obj n) :=
  ⟨fun s => isEmptyElim (TopCat.toSSetObj₀Equiv
    ((TopCat.toSSet.obj X).map (SimplexCategory.const ⦋0⦌ n.unop 0).op s))⟩

/-- The singular complex of an empty space maps to the empty simplicial set. -/
def singToEmpty (X : TopCat.{0}) [IsEmpty X] : TopCat.toSSet.obj X ⟶ emptySSet where
  app n := ↾fun s => ((isEmpty_toSSet_obj X n).false s).elim
  naturality _ _ _ := by ext s; exact ((isEmpty_toSSet_obj X _).false s).elim

namespace CompactlyGenerated

open _root_.CompactlyGenerated

/-- A compactly generated space homotopy equivalent to a discrete space has CW homotopy type. -/
theorem hasCWHomotopyType_of_hequiv (X : CompactlyGenerated.{0, 0}) (Y : Type) [TopologicalSpace Y]
    [T2Space Y] [DiscreteTopology Y] (e : ContinuousMap.HomotopyEquiv X Y) :
    HasCWHomotopyType X := by
  simp only [HasCWHomotopyType]
  exact ⟨Y, inferInstance, inferInstance, ⟨inferInstance⟩, ⟨e⟩⟩

/-- The point. -/
def pt : CWHomotopyType.{0} :=
  ⟨of PUnit.{1}, hasCWHomotopyType_of_hequiv _ PUnit.{1} (ContinuousMap.HomotopyEquiv.refl _)⟩

/-- The real line, contractible. -/
noncomputable def line : CWHomotopyType.{0} :=
  ⟨of ℝ, hasCWHomotopyType_of_hequiv _ PUnit.{1}
    (Classical.choice (ContractibleSpace.hequiv ℝ PUnit.{1}))⟩

/-- The two-point discrete space. -/
def two : CWHomotopyType.{0} :=
  ⟨of Bool, hasCWHomotopyType_of_hequiv _ Bool (ContinuousMap.HomotopyEquiv.refl _)⟩

/-- The point `r` of the line. -/
noncomputable def constLine (r : ℝ) : pt ⟶ line :=
  ObjectProperty.homMk (ofHom (ContinuousMap.const PUnit.{1} r))

/-- The point `b` of the two-point space. -/
def constTwo (b : Bool) : pt ⟶ two :=
  ObjectProperty.homMk (ofHom (ContinuousMap.const PUnit.{1} b))

/-- Homotopy is a congruence on maps of CW homotopy types. -/
instance : Congruence homotopicRel.{0} where
  equivalence := ⟨fun _ => .refl _, fun h => h.symm, fun h h' => h.trans h'⟩
  comp_left _ _ _ h := ContinuousMap.Homotopic.comp h (ContinuousMap.Homotopic.refl _)
  comp_right _ h := ContinuousMap.Homotopic.comp (ContinuousMap.Homotopic.refl _) h

/-- In `HoU` the two ends `0, 1` of the line are the same map from the point: they are
homotopic. -/
theorem toHomotopyCategory_map_constLine_zero_eq_one :
    toHomotopyCategory.map (constLine 0) = toHomotopyCategory.map (constLine 1) := by
  apply CategoryTheory.Quotient.sound
  unfold homotopicRel ContinuousMap.Homotopic
  exact ⟨{
    toFun := fun q => (q.1 : ℝ)
    continuous_toFun := by fun_prop
    map_zero_left := fun _ => rfl
    map_one_left := fun _ => rfl }⟩

/-- In `HoU` the two points of the discrete two-point space stay distinct maps from the point. -/
theorem toHomotopyCategory_map_constTwo_false_ne_true :
    toHomotopyCategory.map (constTwo false) ≠ toHomotopyCategory.map (constTwo true) := by
  intro h
  obtain ⟨H⟩ := (CategoryTheory.Quotient.functor_map_eq_iff homotopicRel _ _).1 h
  have : DiscreteTopology two.obj := inferInstanceAs (DiscreteTopology Bool)
  have := PreconnectedSpace.constant inferInstance (f := fun t : unitInterval => H (t, PUnit.unit))
    (H.continuous.comp (continuous_id.prodMk continuous_const)) (x := 0) (y := 1)
  exact Bool.false_ne_true ((H.apply_zero PUnit.unit).symm.trans
    (this.trans (H.apply_one PUnit.unit)))

/-- Every object of `HoU` is homotopy equivalent to a (Hausdorff) CW complex. -/
theorem exists_cwComplex_hequiv (X : CWHomotopyType.{0}) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : T2Space Y),
      Nonempty (Topology.CWComplex (Set.univ : Set Y)) ∧
        Nonempty (ContinuousMap.HomotopyEquiv X.obj Y) :=
  X.property

end CompactlyGenerated

section HomotopyProduct

variable {M : Type u} [EnrichedCategory TopCat.{0} M]

/-- A strict (enriched) product, whose comparison maps are homeomorphisms, is a homotopy
product. -/
theorem isHomotopyProduct_of_isIso {ι : Type} {m : M} {mα : ι → M}
    (p : ∀ i, (m ⟶[TopCat.{0}] mα i))
    (hp : ∀ x, IsIso (EnrichedCategory.homotopyProductComparison p x)) :
    EnrichedCategory.IsHomotopyProduct p := fun x => by
  have := hp x
  exact isWeakEquivalence_of_isIso _

/-- With discrete mapping spaces, an ordinary finite product (bijective comparisons) is a
homotopy product. -/
theorem isHomotopyProduct_of_discrete {ι : Type} [Finite ι] {m : M} {mα : ι → M}
    (p : ∀ i, (m ⟶[TopCat.{0}] mα i)) (hd : ∀ x y : M, DiscreteTopology (x ⟶[TopCat.{0}] y))
    (hb : ∀ x, Function.Bijective (EnrichedCategory.homotopyProductComparison p x)) :
    EnrichedCategory.IsHomotopyProduct p := by
  refine isHomotopyProduct_of_isIso p fun x => ?_
  have : ∀ i, DiscreteTopology (x ⟶[TopCat.{0}] mα i) := fun i => hd x (mα i)
  have := hd x m
  let h : (x ⟶[TopCat.{0}] m) ≃ₜ (∀ i, (x ⟶[TopCat.{0}] mα i)) :=
    { Equiv.ofBijective _ (hb x) with
      continuous_toFun := (EnrichedCategory.homotopyProductComparison p x).hom.continuous
      continuous_invFun := continuous_of_discreteTopology }
  have hh : EnrichedCategory.homotopyProductComparison p x = (TopCat.isoOfHomeo h).hom := by
    ext; rfl
  rw [hh]
  infer_instance

/-- Non-instance: if some `M(x, m)` is empty, `m` is not a homotopy product of the empty family
(not homotopy terminal). -/
theorem not_isHomotopyProduct_empty_of_isEmpty (m x : M) [IsEmpty (x ⟶[TopCat.{0}] m)] :
    ¬ EnrichedCategory.IsHomotopyProduct (ι := PEmpty.{1}) (m := m) (mα := PEmpty.elim)
      (fun i => i.elim) := by
  intro h
  obtain ⟨k, -⟩ := (h x emptySSet).1 (singToEmpty _)
  exact PEmpty.elim (k.app _ (TopCat.toSSetObj₀Equiv.symm (fun i => i.elim)))

end HomotopyProduct

/-- The empty topological category. -/
instance emptyTopEnriched : EnrichedCategory TopCat.{0} PEmpty.{1} where
  Hom a := a.elim
  id a := a.elim
  comp a := a.elim
  id_comp a := a.elim
  comp_id a := a.elim
  assoc a := a.elim

/-- The topological category with one object and a point as mapping space. -/
instance pointTopEnriched : EnrichedCategory TopCat.{0} PUnit.{1} where
  Hom _ _ := 𝟙_ TopCat.{0}
  id _ := 𝟙 _
  comp _ _ _ := CartesianMonoidalCategory.toUnit _
  id_comp _ _ := CartesianMonoidalCategory.toUnit_unique _ _
  comp_id _ _ := CartesianMonoidalCategory.toUnit_unique _ _
  assoc _ _ _ _ := CartesianMonoidalCategory.toUnit_unique _ _

/-- The inclusion of the empty topological category into the point. -/
def fromEmpty : EnrichedFunctor TopCat.{0} PEmpty.{1} PUnit.{1} where
  obj a := a.elim
  map a := a.elim
  map_id a := a.elim
  map_comp a := a.elim

/-- The identity `Top`-functor is a weak equivalence of topological categories. -/
theorem isTopologicalDwyerKanEquivalence_id (C : Type u) [EnrichedCategory TopCat.{0} C] :
    (EnrichedFunctor.id TopCat.{0} C).IsTopologicalDwyerKanEquivalence :=
  show EnrichedFunctor.IsDwyerKanEquivalence _ from
    ⟨⟨fun Y => ⟨Y, ⟨Iso.refl _⟩⟩⟩, fun x y =>
      (isWeakEquivalence_of_isIso
        (TopCat.toSSet.map (𝟙 (EnrichedCategory.Hom (V := TopCat.{0}) (C := C) x y))) :)⟩

/-- `∅ → ∗` is not a weak equivalence of topological categories: every mapping-space condition
holds vacuously, but `hF` is not essentially surjective. -/
theorem not_isTopologicalDwyerKanEquivalence_fromEmpty :
    ¬ fromEmpty.IsTopologicalDwyerKanEquivalence := by
  intro h
  have h' : (fromEmpty.transportEnrichment TopCat.toSSet).IsDwyerKanEquivalence := h
  have := h'.essSurj
  obtain ⟨a, -⟩ := Functor.EssSurj.mem_essImage
    (fromEmpty.transportEnrichment TopCat.toSSet).homotopyCategoryMap
    (PUnit.unit : SimplicialCategory.HomotopyCategory (TransportEnrichment TopCat.toSSet PUnit.{1}))
  exact PEmpty.elim a

/-- The vertices of the mapping space `(S_* C)(x, y) = Sing C(x, y)` are the points of
`C(x, y)`. -/
theorem singularChangeOfBase_hom_vertices (C : EnrichedCat.{0, 1, u} TopCat.{0}) (x y : C) :
    Nonempty ((EnrichedCategory.Hom (V := SSet.{0}) (C := (TopCat.singularChangeOfBase.obj C).α)
      x y) _⦋0⦌ ≃ EnrichedCategory.Hom (V := TopCat.{0}) (C := C.α) x y) :=
  ⟨TopCat.toSSetObj₀Equiv⟩

/-- The 1-simplices of the mapping space `(S_* C)(x, y) = Sing C(x, y)` are the paths
`I → C(x, y)`: `S_*` is not the constant simplicial set on the points. -/
theorem singularChangeOfBase_hom_edges (C : EnrichedCat.{0, 1, u} TopCat.{0}) (x y : C) :
    Nonempty ((EnrichedCategory.Hom (V := SSet.{0}) (C := (TopCat.singularChangeOfBase.obj C).α)
      x y) _⦋1⦌ ≃ C(TopCat.I.{0}, EnrichedCategory.Hom (V := TopCat.{0}) (C := C.α) x y)) :=
  ⟨(TopCat.toSSetObjEquiv _ (op ⦋1⦌)).trans
    (TopCat.stdSimplexHomeomorphI.continuousMapCongr (.refl _))⟩

/-- An empty mapping space `C(x, y)` gives an empty `(S_* C)(x, y)` in every degree. -/
theorem isEmpty_singularChangeOfBase_hom_obj (C : EnrichedCat.{0, 1, u} TopCat.{0}) (x y : C)
    [IsEmpty (EnrichedCategory.Hom (V := TopCat.{0}) (C := C.α) x y)] (n : SimplexCategoryᵒᵖ) :
    IsEmpty ((EnrichedCategory.Hom (V := SSet.{0}) (C := (TopCat.singularChangeOfBase.obj C).α)
      x y).obj n) :=
  isEmpty_toSSet_obj _ n

end HomotopyCategorySanity
