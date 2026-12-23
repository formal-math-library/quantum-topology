import Canon.CobordismProgram.CobordismCategory.Proofs.Topological.StringClass
import Canon.Lemmas.FurtherTheorems.TangentialFibration.StructureMaps

/-!
# Nerves whose simplices are strings of embedded bordisms

A string of composable bordisms in a euclidean space is determined by its times and its union.  For
a simplicial space of such strings, evaluation of chains of smooth families of bordisms at the
points of the topological simplices is a map of simplicial spaces.  It is a weak equivalence in each
degree when the families that come from long manifolds are a model of all continuous families.

## Main definitions

* `ComparisonTheorems.StringFamilies.StringModel N C`: a simplicial space `N` whose continuous families of
  simplices are families of times and graphs in the classes `C`.
* `ComparisonTheorems.StringFamilies.StringModel.sub`: the strings that satisfy a condition.
* `ComparisonTheorems.StringFamilies.StringModel.push`: a change of structures.
* `ComparisonTheorems.StringFamilies.StringModel.evaluate`: the evaluation of chains of families of
  bordisms.

## Main results

* `ComparisonTheorems.StringFamilies.StringModel.isWeakEquivalence_push`
* `ComparisonTheorems.StringFamilies.StringModel.isWeakEquivalence_evaluate`
-/

open CategoryTheory Opposite Set CobordismProgram CobordismProgram.Submanifolds
open CobordismProgram.Topological CobordismProgram.LongManifold HigherBord HigherCat
open FurtherTheorems.TangentialFibration Topology
open Canon (TopologicalSimplex)

noncomputable section

namespace ComparisonTheorems.StringFamilies

variable {X Y Y' : Type} {p q : ℕ}

/-- The times of a string of bordisms and its union. -/
abbrev StringGraph (Y : Type) (p : ℕ) : Type :=
  (Fin (p + 1) → ℝ) × Set ((ℕ →₀ ℝ) × Y)

/-- The times and the union of a string with objects left out or repeated. -/
def StringGraph.along (f : Fin (q + 1) → Fin (p + 1)) (x : StringGraph Y p) : StringGraph Y q :=
  (x.1 ∘ f, GMTW.restrict x.2 (x.1 (f 0)) (x.1 (f (Fin.last q))))

/-- The times and the union of a string with the structures changed by `f`. -/
def StringGraph.push (f : Y → Y') (x : StringGraph Y p) : StringGraph Y' p :=
  (x.1, mapGraph f x.2)

/-- Changing the structures commutes with leaving out and repeating objects. -/
theorem StringGraph.push_along (f : Y → Y') (g : Fin (q + 1) → Fin (p + 1)) (x : StringGraph Y p) :
    (x.along g).push f = (x.push f).along g :=
  Prod.ext rfl (restrict_mapGraph f x.2 _ _).symm

/-- A simplicial space whose simplices are determined by times and graphs, so that the continuous
families over topological simplices are those of given classes. -/
structure StringModel (N : SimplexCategoryᵒᵖ ⥤ TopCat.{0})
    (C : ∀ p, FamilyClass (StringGraph Y p)) where
  /-- The times and the graph of a simplex. -/
  graph (n : SimplexCategoryᵒᵖ) : N.obj n → StringGraph Y n.unop.len
  /-- The times and the graph determine the simplex. -/
  injective (n : SimplexCategoryᵒᵖ) : Function.Injective (graph n)
  /-- The times and the graphs of faces and degenerate simplices. -/
  graph_map {n m : SimplexCategoryᵒᵖ} (β : n ⟶ m) (z : N.obj n) :
    graph m (N.map β z) = (graph n z).along β.unop.toOrderHom
  /-- The graphs of a continuous family are a family of the class. -/
  isMember (n : SimplexCategoryᵒᵖ) {l : ℕ} (z : C(TopologicalSimplex l, N.obj n)) :
    (C n.unop.len).IsMember (graph n ∘ z)
  /-- Every family of the class comes from a continuous family. -/
  exists_graph (n : SimplexCategoryᵒᵖ) {l : ℕ} {v : TopologicalSimplex l → StringGraph Y n.unop.len}
    (hv : (C n.unop.len).IsMember v) :
    ∃ z : C(TopologicalSimplex l, N.obj n), ∀ t, graph n (z t) = v t

namespace StringModel

variable {N N' : SimplexCategoryᵒᵖ ⥤ TopCat.{0}} {C : ∀ p, FamilyClass (StringGraph Y p)}
  {C' : ∀ p, FamilyClass (StringGraph Y' p)} (S : StringModel N C) (S' : StringModel N' C')

/-- Singular simplices with the same graphs are equal. -/
theorem ext {n L : SimplexCategoryᵒᵖ} {u v : (TopCat.toSSet.obj (N.obj n)).obj L}
    (h : ∀ t, S.graph n (TopCat.toSSetObjEquiv _ L u t) =
      S.graph n (TopCat.toSSetObjEquiv _ L v t)) : u = v :=
  (TopCat.toSSetObjEquiv _ L).injective (ContinuousMap.ext fun t ↦ S.injective n (h t))

/-- The singular simplices of the space of strings are the families. -/
def toFamilies (n : SimplexCategoryᵒᵖ) :
    TopCat.toSSet.obj (N.obj n) ⟶ (C n.unop.len).space where
  app L := ↾fun u ↦ ⟨_, S.isMember n (TopCat.toSSetObjEquiv (N.obj n) L u)⟩
  naturality _ _ _ := rfl

instance (n : SimplexCategoryᵒᵖ) : IsIso (S.toFamilies n) := by
  have : ∀ L, IsIso ((S.toFamilies n).app L) := fun L ↦ by
    rw [isIso_iff_bijective]
    refine ⟨fun u v h ↦ S.ext fun t ↦ congrFun (congrArg Subtype.val h) t, fun v ↦ ?_⟩
    obtain ⟨z, hz⟩ := S.exists_graph n v.2
    exact ⟨(TopCat.toSSetObjEquiv _ L).symm z, Subtype.ext (funext hz)⟩
  exact NatIso.isIso_of_isIso_app _

/-- The graphs of the simplices of a family. -/
theorem graph_inv_toFamilies {n L : SimplexCategoryᵒᵖ} (v : (C n.unop.len).space.obj L)
    (t : TopologicalSimplex L.unop.len) :
    S.graph n (TopCat.toSSetObjEquiv _ L ((inv (S.toFamilies n)).app L v) t) = v.1 t := by
  have h : (S.toFamilies n).app L ((inv (S.toFamilies n)).app L v) = v := by
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, IsIso.inv_hom_id]
    rfl
  exact congrFun (congrArg Subtype.val h) t

/-- The strings whose times and graph satisfy a condition, as a simplicial space. -/
def sub (φ : N' ⟶ N) (hφ : ∀ n, IsEmbedding (φ.app n)) (Q : ∀ p, StringGraph Y p → Prop)
    (hQ : ∀ n z, z ∈ range (φ.app n) ↔ Q _ (S.graph n z)) :
    StringModel N' fun p ↦ (C p).sub (Q p) where
  graph n := S.graph n ∘ φ.app n
  injective n := (S.injective n).comp (hφ n).injective
  graph_map β z := (congrArg (S.graph _) (NatTrans.naturality_apply φ β z)).trans
    (S.graph_map β (φ.app _ z))
  isMember n _ z := ⟨S.isMember n ((φ.app n).hom.comp z), fun t ↦ (hQ n _).1 ⟨z t, rfl⟩⟩
  exists_graph n _ v hv := by
    obtain ⟨z, hz⟩ := S.exists_graph n hv.1
    choose u hu using fun t ↦ (hQ n (z t)).2 (hz t ▸ hv.2 t)
    exact ⟨⟨u, (hφ n).continuous_iff.2 ((funext hu : φ.app n ∘ u = z) ▸ z.continuous)⟩, fun t ↦
      (congrArg (S.graph n) (hu t)).trans (hz t)⟩

/-- Their inclusion is a weak equivalence in each degree when that of the families is one. -/
theorem isWeakEquivalence_sub (φ : N' ⟶ N) (hφ : ∀ n, IsEmbedding (φ.app n))
    {Q : ∀ p, StringGraph Y p → Prop} (hQ : ∀ n z, z ∈ range (φ.app n) ↔ Q _ (S.graph n z))
    (h : ∀ p, IsWeakEquivalence (FamilyClass.inclHom (F := (C p).sub (Q p)) (G := C p)
      fun _ h ↦ h.1)) (n : SimplexCategoryᵒᵖ) : IsWeakEquivalence (TopCat.toSSet.map (φ.app n)) :=
  .of_comp_right (isWeakEquivalence_of_isIso (S.toFamilies n)) <|
    (isWeakEquivalence_of_isIso ((S.sub φ hφ Q hQ).toFamilies n)).comp (h _)

section Push

variable (S' : StringModel N' C') (f : Y → Y')
  (hf : ∀ p {P : Type} [TopologicalSpace P] (v : P → StringGraph Y p), (C p).IsMember v →
    (C' p).IsMember (StringGraph.push f ∘ v))

/-- The map of the singular simplices of strings that changes the structures by `f`. -/
def push : N ⋙ TopCat.toSSet ⟶ N' ⋙ TopCat.toSSet where
  app n := S.toFamilies n ≫ (C _).pushHom (C' _) (StringGraph.push f) (hf _) ≫ inv (S'.toFamilies n)
  naturality n m β := by
    ext L u
    refine S'.ext fun t ↦ (S'.graph_inv_toFamilies _ t).trans ?_
    refine (congrArg (StringGraph.push f) (S.graph_map β _)).trans ?_
    refine (StringGraph.push_along f _ _).trans (Eq.trans ?_ (S'.graph_map β _).symm)
    exact congrArg (StringGraph.along _) (S'.graph_inv_toFamilies (n := n)
      ((S.toFamilies n ≫ (C _).pushHom (C' _) (StringGraph.push f) (hf _)).app L u) t).symm

/-- It is a weak equivalence in each degree when the change of structures of families is one. -/
theorem isWeakEquivalence_push
    (h : ∀ p, IsWeakEquivalence ((C p).pushHom (C' p) (StringGraph.push f) (hf p)))
    (n : SimplexCategoryᵒᵖ) : IsWeakEquivalence ((S.push S' f hf).app n) :=
  (isWeakEquivalence_of_isIso _).comp ((h _).comp (isWeakEquivalence_of_isIso _))

end Push

variable {d : ℕ} [TopologicalSpace X] {θ : C(X, TopCat.infiniteGrassmannian d)}
  {C : ∀ p, FamilyClass (StringGraph (FrameSpace θ) p)} (S : StringModel N C)
  (h : ∀ p {P : Type} [TopologicalSpace P] (v : P → StringGraph (FrameSpace θ) p),
    (stringClass θ p).IsMember v → (C p).IsMember v)

/-- The strings of the chains of families of bordisms. -/
def evaluateLevel (n : SimplexCategoryᵒᵖ) :
    (nerveLevels (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d).obj n ⟶
      TopCat.toSSet.obj (N.obj n) :=
  evaluateClass θ n ≫ FamilyClass.inclHom (h _) ≫ inv (S.toFamilies n)

/-- The graphs of these strings. -/
theorem graph_evaluateLevel {n L : SimplexCategoryᵒᵖ}
    (x : ((nerveLevels (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d).obj n).obj L)
    (t : TopologicalSimplex L.unop.len) :
    S.graph n (TopCat.toSSetObjEquiv _ L ((S.evaluateLevel h n).app L x) t) =
      chainGraph x (stdToExt t) :=
  S.graph_inv_toFamilies ⟨_, h _ _ (isMember_chainGraph x)⟩ t

/-- **Evaluation at the points of the topological simplices**, from the chains of smooth families of
bordisms to the singular simplices of a simplicial space of strings. -/
def evaluate :
    nerveLevels (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d ⟶ N ⋙ TopCat.toSSet where
  app := S.evaluateLevel h
  naturality n m β := by
    ext L x
    refine S.ext fun t ↦ (S.graph_evaluateLevel h _ t).trans ?_
    refine (chainGraph_whiskerLeft x β.unop.toOrderHom (stdToExt t)).trans ?_
    exact (congrArg (StringGraph.along _) (S.graph_evaluateLevel h x t)).symm.trans
      (S.graph_map β _).symm

/-- Evaluation is a weak equivalence in each degree. -/
theorem isWeakEquivalence_evaluate
    (hw : ∀ p, IsWeakEquivalence (FamilyClass.inclHom (h p))) (n : SimplexCategoryᵒᵖ) :
    IsWeakEquivalence ((S.evaluate h).app n) :=
  (isWeakEquivalence_evaluateClass θ n).comp ((hw _).comp (isWeakEquivalence_of_isIso _))

end StringModel

end ComparisonTheorems.StringFamilies
