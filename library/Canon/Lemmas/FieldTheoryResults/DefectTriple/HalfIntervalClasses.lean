/-
The category of order classes of morphisms of families of intervals.
-/
import Canon.Lemmas.InfinityCat.CompositeTrivialFibration
import Canon.Lemmas.FieldTheoryResults.DefectTriple.DiscreteNerveSection
import Canon.Lemmas.FieldTheoryResults.DefectTriple.HalfIntervalOrder
import Canon.Lemmas.FieldTheoryResults.DefectTriple.SingularContraction

/-!
# Classes of morphisms of families of intervals

The morphisms of families of plain and half open intervals with the same data are one class.
Classes compose, each is contractible, and so the operadic nerve of these intervals has the nerve
of the category of classes as a retract over finite pointed sets.

## Main definitions and results

* `FieldTheoryResults.DefectTriple.HalfIntervals.Classes`: the category of classes.
* `FieldTheoryResults.DefectTriple.HalfIntervals.toClasses`: the map of the operadic nerve to its nerve.
* `FieldTheoryResults.DefectTriple.HalfIntervals.rlp_monomorphisms_toClasses`: this map is a trivial
  fibration, so it has a section, `exists_section_toClasses`.
-/

open CategoryTheory Simplicial Opposite Topology FactorizationHomology InfinityCat
open ChainFactorization SimplicialCategory SSet
open scoped unitInterval

noncomputable section

namespace FieldTheoryResults.DefectTriple.HalfIntervals

variable {X Y Z : Families}

/-- Morphisms with the same data are joined by a path. -/
theorem exists_path {F G : X ⟶ Y} (h : SameOrder F G) :
    ∃ γ : C(I, X ⟶ Y), γ 0 = F ∧ γ 1 = G := by
  obtain ⟨H, h₀, h₁, -⟩ := exists_contraction G
  exact ⟨H.comp ⟨fun t => (⟨F, h⟩, t), continuous_const.prodMk continuous_id⟩, h₀ _, h₁ _⟩

/-- Having the same data is kept by composing after a morphism. -/
theorem SameOrder.comp_left (F : X ⟶ Y) {G G' : Y ⟶ Z} (h : SameOrder G G') :
    SameOrder (F ≫ G) (F ≫ G') := by
  obtain ⟨γ, h₀, h₁⟩ := exists_path h
  have := sameOrder_of_path (T := I) ⟨fun t => F ≫ γ t,
    (OperadicNerve.Fam.continuous_comp_hom X Y Z).comp
      (continuous_const.prodMk γ.continuous)⟩ 0 1
  simpa [h₀, h₁] using this

/-- Having the same data is kept by composing before a morphism. -/
theorem SameOrder.comp_right {F F' : X ⟶ Y} (G : Y ⟶ Z) (h : SameOrder F F') :
    SameOrder (F ≫ G) (F' ≫ G) := by
  obtain ⟨γ, h₀, h₁⟩ := exists_path h
  have := sameOrder_of_path (T := I) ⟨fun t => γ t ≫ G,
    (OperadicNerve.Fam.continuous_comp_hom X Y Z).comp
      (γ.continuous.prodMk continuous_const)⟩ 0 1
  simpa [h₀, h₁] using this

/-- Morphisms related when they have the same data. -/
def orderRel : HomRel Families := fun _ _ F G => SameOrder F G

instance congruence_orderRel : Congruence orderRel where
  equivalence := ⟨SameOrder.refl, SameOrder.symm, SameOrder.trans⟩
  comp_left F _ _ h := SameOrder.comp_left F h
  comp_right G h := SameOrder.comp_right G h

/-- The category of classes of morphisms of families of intervals. -/
abbrev Classes : Type 1 :=
  CategoryTheory.Quotient orderRel

/-- The class of a morphism. -/
abbrev classOf : Families ⥤ Classes :=
  CategoryTheory.Quotient.functor orderRel

/-- Morphisms are in one class exactly when they have the same data. -/
theorem classOf_map_eq_iff (F G : X ⟶ Y) : classOf.map F = classOf.map G ↔ SameOrder F G :=
  CategoryTheory.Quotient.functor_map_eq_iff orderRel F G

/-- The class is constant on edges. -/
theorem isConstantOnEdges_classOf : CoherentNerve.IsConstantOnEdges classOf := by
  intro X Y e
  rw [OperadicNerve.Fam.homEquiv'_symm_eq, OperadicNerve.Fam.homEquiv'_symm_eq,
    classOf_map_eq_iff]
  have : PreconnectedSpace (stdSimplex ℝ (Fin 2)) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_stdSimplex ℝ (Fin 2)).isPreconnected
  exact sameOrder_of_path (TopCat.toSSetObjEquiv (TopCat.of (X ⟶ Y)) (op ⦋1⦌) e) _ _

/-- The map of the operadic nerve of intervals to the nerve of the classes. -/
def toClasses :
    OperadicNerve (HalfCubes.points 0) (HalfCubes.continuous_comp (d := 0)) ⟶ nerve Classes :=
  OperadicNerve.toNerve isConstantOnEdges_classOf

/-- The values of a sphere of positive dimension in a space of morphisms have one class. -/
theorem sameOrder_boundary {n : ℕ}
    (β : (∂Δ[n + 2] : SSet.{0}) ⟶ TopCat.toSSet.obj (TopCat.of (X ⟶ Y))) (d : SimplexCategoryᵒᵖ)
    (a : (∂Δ[n + 2] : SSet.{0}).obj d) (t : stdSimplex ℝ (Fin (d.unop.len + 1))) :
    SameOrder (TopCat.toSSetObjEquiv (TopCat.of (X ⟶ Y)) d (β.app d a) t)
      (TopCat.toSSetObj₀Equiv (β.app (op ⦋0⦌) (boundaryVertex (n + 1) 0))) := by
  have hpath : ∀ (d : SimplexCategoryᵒᵖ) (a : (∂Δ[n + 2] : SSet.{0}).obj d) t,
      SameOrder (TopCat.toSSetObjEquiv (TopCat.of (X ⟶ Y)) d (β.app d a) t)
        (TopCat.toSSetObjEquiv (TopCat.of (X ⟶ Y)) d (β.app d a) (stdSimplex.vertex 0)) := by
    intro d a t
    have : PreconnectedSpace (stdSimplex ℝ (Fin (d.unop.len + 1))) :=
      isPreconnected_iff_preconnectedSpace.1 (convex_stdSimplex ℝ _).isPreconnected
    exact sameOrder_of_path (TopCat.toSSetObjEquiv (TopCat.of (X ⟶ Y)) d (β.app d a)) _ _
  have hface : ∀ (d d' : SimplexCategoryᵒᵖ) (g : d ⟶ d') (a : (∂Δ[n + 2] : SSet.{0}).obj d) t,
      TopCat.toSSetObjEquiv (TopCat.of (X ⟶ Y)) d' (β.app d' ((∂Δ[n + 2] : SSet.{0}).map g a)) t =
        TopCat.toSSetObjEquiv (TopCat.of (X ⟶ Y)) d (β.app d a) (stdSimplex.map g.unop t) := by
    intro d d' g a t
    rw [NatTrans.naturality_apply β g a]
    rfl
  have hvert : ∀ (v : (∂Δ[n + 2] : SSet.{0}) _⦋0⦌) s,
      TopCat.toSSetObjEquiv (TopCat.of (X ⟶ Y)) (op ⦋0⦌) (β.app _ v) s =
        TopCat.toSSetObj₀Equiv (β.app _ v) := fun v s =>
    congrArg (TopCat.toSSetObjEquiv (TopCat.of (X ⟶ Y)) (op ⦋0⦌) (β.app _ v))
      (Subsingleton.elim _ _)
  obtain ⟨i, hi⟩ : ∃ i, boundaryVertex (n + 1) i =
      (∂Δ[n + 2] : SSet.{0}).map (SimplexCategory.const ⦋0⦌ d.unop 0).op a :=
    ⟨stdSimplex.obj₀Equiv ((∂Δ[n + 2] : SSet.{0}).map
      (SimplexCategory.const ⦋0⦌ d.unop 0).op a).1, Subtype.ext (Equiv.symm_apply_apply _ _)⟩
  refine (hpath d a t).trans ?_
  have h₁ := hface d (op ⦋0⦌) (SimplexCategory.const ⦋0⦌ d.unop 0).op a (stdSimplex.vertex 0)
  rw [← hi, hvert, stdSimplex.map_vertex] at h₁
  have h₁' : TopCat.toSSetObjEquiv (TopCat.of (X ⟶ Y)) d (β.app d a) (stdSimplex.vertex 0) =
      TopCat.toSSetObj₀Equiv (β.app (op ⦋0⦌) (boundaryVertex (n + 1) i)) := h₁.symm
  rw [h₁']
  let e : (∂Δ[n + 2] : SSet.{0}) _⦋1⦌ :=
    ⟨stdSimplex.edge (n + 2) 0 i (Fin.zero_le _), by simp [boundary_obj_eq_univ]⟩
  have he : ∀ j : Fin 2, (∂Δ[n + 2] : SSet.{0}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op e =
      boundaryVertex (n + 1) (![0, i] j) := fun j => by
    refine Subtype.ext (stdSimplex.obj₀Equiv.injective ?_)
    fin_cases j <;> rfl
  have h₂ := fun j : Fin 2 => hface (op ⦋1⦌) (op ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op e
    (stdSimplex.vertex 0)
  simp only [he, hvert, stdSimplex.map_vertex] at h₂
  exact (h₂ 1).symm ▸ (h₂ 0).symm ▸ (hpath _ e _).trans (hpath _ e _).symm

/-- The index map of a class. -/
def classIndex : Classes ⥤ FinPtd.{1} :=
  CategoryTheory.Quotient.lift orderRel
    (OperadicNerve.Fam.indexFunctor (HalfCubes.points 0) (HalfCubes.continuous_comp (d := 0)))
    fun _ _ _ _ h => h.1

/-- The map to the classes lies over finite pointed sets. -/
theorem toClasses_classIndex : toClasses ≫ nerveMap classIndex = OperadicNerve.proj _ _ := by
  ext d S
  rfl

/-- **The map to the classes is a trivial fibration.** -/
theorem rlp_monomorphisms_toClasses : (MorphismProperty.monomorphisms SSet).rlp toClasses := by
  change (MorphismProperty.monomorphisms SSet).rlp
    (show SimplicialNerve Families ⟶ nerve Classes from toClasses)
  let L : Classes ⥤ CoherentNerve.DiscreteHoms (InducedCategory Classes classOf.obj) :=
    { obj := fun Z => ⟨Z.as⟩, map := fun f => InducedCategory.homMk f }
  refine rlp_monomorphisms_toNerveApp isConstantOnEdges_classOf L rfl rfl
    (fun X Y => classOf.map_surjective) (fun X Y F G h => ?_) (fun X Y n β => ?_) (fun _ _ => rfl)
  · obtain ⟨γ, h₀, h₁⟩ := exists_path ((classOf_map_eq_iff F G).1 h)
    refine ⟨(TopCat.toSSetObjEquiv (TopCat.of (X ⟶ Y)) (op ⦋1⦌)).symm
      (γ.comp intervalCoord), ?_, ?_⟩ <;> rw [OperadicNerve.Fam.homEquiv'_eq] <;>
      refine (TopCat.toSSetObjEquiv (TopCat.of (X ⟶ Y)) (op ⦋0⦌)).injective
        (ContinuousMap.ext fun t => ?_)
    · change γ (intervalCoord (stdSimplex.map _ t)) = F
      rw [Subsingleton.elim t (stdSimplex.vertex 0), stdSimplex.map_vertex,
        ← h₀]
      exact congrArg γ (Subtype.ext (by simp [intervalCoord]; rfl))
    · change γ (intervalCoord (stdSimplex.map _ t)) = G
      rw [Subsingleton.elim t (stdSimplex.vertex 0), stdSimplex.map_vertex,
        ← h₁]
      exact congrArg γ (Subtype.ext (by simp [intervalCoord]; rfl))
  · let x₀ : X ⟶ Y := TopCat.toSSetObj₀Equiv (β.app (op ⦋0⦌) (boundaryVertex (n + 1) 0))
    obtain ⟨H, h₀, h₁, -⟩ := exists_contraction x₀
    refine exists_extension_of_contraction (X := TopCat.of (X ⟶ Y)) {F | SameOrder F x₀} x₀ H h₀ h₁
      ∂Δ[n + 2].ι β fun d a t => ?_
    exact sameOrder_boundary β d a t

/-- **The classes are a retract of the operadic nerve of intervals**, by a map over finite pointed
sets. -/
theorem exists_section_toClasses :
    ∃ s : nerve Classes ⟶
        OperadicNerve (HalfCubes.points 0) (HalfCubes.continuous_comp (d := 0)),
      s ≫ toClasses = 𝟙 _ ∧ s ≫ OperadicNerve.proj _ _ = nerveMap classIndex := by
  obtain ⟨s, -, hs⟩ := exists_lift_of_rlp_mono rlp_monomorphisms_toClasses
    (Limits.initial.to (nerve Classes)) (Limits.initial.to _) (𝟙 _) (Limits.initial.hom_ext _ _)
  refine ⟨s, hs, ?_⟩
  rw [← toClasses_classIndex]
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ nerveMap classIndex) hs)).trans
    (Category.id_comp _)

end FieldTheoryResults.DefectTriple.HalfIntervals
