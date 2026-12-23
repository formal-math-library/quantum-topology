import Canon.AlgebraicTopology.SimplicialCategory.Spaces
import Canon.AlgebraicTopology.Quasicategory.Ambidexterity.LocalSystem
import Canon.AlgebraicTopology.Quasicategory.CoherentNerve
import Canon.Lemmas.InfinityCat.KanNerveHomotopy
import Canon.Lemmas.InfinityCat.SingularKan
import Canon.Lemmas.InfinityCat.TwoCells
import Canon.Published3.InfinityCategory.NerveMappingSpace
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits
import Mathlib.Tactic.FinCases

/-!
# Tests for the infinity-category of spaces

Its vertices are the Kan complexes, so the interval is none; its edges are their maps; it is an
infinity-category that remembers homotopies of maps and homotopies between these, and in it homotopy
is symmetric.
-/

namespace CoherentDiagramSanity

universe v u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet
open AugmentedSimplexCategory (inl' tensorHomOf)
open Published3 Published3.coherentNerve Published3.Links

/-- The vertex of the simplicial nerve of a simplicial category at an object `X` (the
simplicial functor from `C[Δ⁰]` constant at `X`). -/
noncomputable def nerveVertex {C : Type u} [Category.{v} C] [SimplicialCategory C] (X : C) :
    SimplicialNerve C _⦋0⦌ where
  obj _ := X
  map _ _ := toUnit _ ≫ eId SSet X
  map_id _ := by rw [← Category.assoc, toUnit_unique (eId SSet _ ≫ toUnit _) (𝟙 _),
    Category.id_comp]
  map_comp _ _ _ := by
    have h₁ : eId SSet X ▷ (X ⟶[SSet] X) ≫ eComp SSet X X X = (λ_ _).hom := by
      have h := e_id_comp SSet X X
      rw [Iso.inv_comp_eq, Category.comp_id] at h
      exact h
    have h₂ : (eId SSet X ⊗ₘ eId SSet X) ≫ eComp SSet X X X = (λ_ _).hom ≫ eId SSet X := by
      rw [tensorHom_def', Category.assoc, h₁, leftUnitor_naturality]
    rw [← tensorHom_comp_tensorHom, Category.assoc, h₂, ← Category.assoc, ← Category.assoc]
    congr 1

/-- Every vertex of `S` is a Kan complex. -/
theorem kanComplex_of_vertex (σ : infinityCategoryOfSpaces.{u} _⦋0⦌) :
    KanComplex (σ.obj ⟨⟨0⟩⟩).obj :=
  (σ.obj ⟨⟨0⟩⟩).property

/-- Every Kan complex is a vertex of `S`. -/
theorem exists_vertex_infinityCategoryOfSpaces (X : SSet.{u}) [KanComplex X] :
    ∃ σ : infinityCategoryOfSpaces.{u} _⦋0⦌, (σ.obj ⟨⟨0⟩⟩).obj = X :=
  ⟨nerveVertex (C := ObjectProperty.FullSubcategory (KanComplex : ObjectProperty SSet.{u}))
    ⟨X, inferInstance⟩, rfl⟩

/-- The two edges `(0, 1)` and `(0, 0)` of `Δ[1]` agree at the vertex `0`. -/
theorem hornTwoZeroStdSimplexOne_w :
    stdSimplex.δ (1 : Fin 2) ≫ 𝟙 Δ[1] =
      stdSimplex.δ 1 ≫ SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0) := by
  rw [Category.comp_id, CosimplicialObject.δ]
  erw [← Functor.map_comp]
  congr 1
  ext i : 3
  fin_cases i; rfl

/-- The horn `Λ[2, 0] → Δ[1]` sending the edge `01` to `(0, 1)` and `02` to `(0, 0)`. -/
noncomputable def hornTwoZeroStdSimplexOne : (Λ[2, 0] : SSet.{0}) ⟶ Δ[1] :=
  horn₂₀.isPushout.desc (𝟙 _) (SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0))
    hornTwoZeroStdSimplexOne_w

/-- The horn `hornTwoZeroStdSimplexOne` has no filler: it would be a monotone
`f : [2] → [1]` with `f 1 = 1` and `f 2 = 0`. -/
theorem not_exists_fill_hornTwoZeroStdSimplexOne :
    ¬ ∃ σ : Δ[2] ⟶ Δ[1], hornTwoZeroStdSimplexOne = Λ[2, 0].ι ≫ σ := by
  rintro ⟨σ, hσ⟩
  obtain ⟨f, rfl⟩ := stdSimplex.map_surjective σ
  have h₁ := horn₂₀.isPushout.inl_desc (𝟙 _)
    (SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0)) hornTwoZeroStdSimplexOne_w
  have h₂ := horn₂₀.isPushout.inr_desc (𝟙 _)
    (SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0)) hornTwoZeroStdSimplexOne_w
  rw [← hornTwoZeroStdSimplexOne, hσ, horn.ι_ι_assoc, CosimplicialObject.δ] at h₁ h₂
  erw [← Functor.map_comp] at h₁ h₂
  rw [← stdSimplex.map_id] at h₁
  have e₁ := congrArg (fun g ↦ g.toOrderHom 1) (stdSimplex.map_injective h₁)
  have e₂ := congrArg (fun g ↦ g.toOrderHom 1) (stdSimplex.map_injective h₂)
  have hm := f.toOrderHom.monotone (show (1 : Fin 3) ≤ 2 by decide)
  simp only [Nat.reduceAdd, Fin.isValue, SimplexCategory.comp_toOrderHom, OrderHom.comp_coe,
    Function.comp_apply, SimplexCategory.Hom.toOrderHom_mk, OrderHom.id_coe, id_eq,
    SimplexCategory.const_apply] at e₁ e₂
  rw [show (SimplexCategory.δ (2 : Fin 3)).toOrderHom 1 = 1 from rfl] at e₁
  rw [show (SimplexCategory.δ (1 : Fin 3)).toOrderHom 1 = 2 from rfl] at e₂
  rw [e₁, e₂] at hm
  exact absurd hm (by decide)

/-- Non-instance: `Δ[1]` (a quasi-category, not a Kan complex) is not a vertex of `S`. -/
theorem not_stdSimplex_one_vertex (σ : infinityCategoryOfSpaces.{0} _⦋0⦌) :
    (σ.obj ⟨⟨0⟩⟩).obj ≠ Δ[1] := by
  intro h
  have hK := kanComplex_of_vertex σ
  rw [h] at hK
  exact not_exists_fill_hornTwoZeroStdSimplexOne (KanComplex.hornFilling hornTwoZeroStdSimplexOne)

/-- `S` is an ∞-category. -/
theorem quasicategory_spaces : infinityCategoryOfSpaces.{u}.Quasicategory :=
  SSet.quasicategory_infinityCategoryOfSpaces

/-- `S` remembers homotopies: two different maps of Kan complexes are homotopic edges of `S`,
which does not happen in the nerve of a category. -/
theorem exists_homotopic_edges :
    ∃ (T : infinityCategoryOfSpaces.{u} _⦋2⦌) (v : infinityCategoryOfSpaces.{u} _⦋0⦌),
      infinityCategoryOfSpaces.{u}.δ 0 T = infinityCategoryOfSpaces.{u}.σ 0 v ∧
        infinityCategoryOfSpaces.{u}.δ 1 T ≠ infinityCategoryOfSpaces.{u}.δ 2 T :=
  SSet.exists_two_simplex_kanComplexNerve

/-- In `S` homotopy of edges is symmetric, as homotopy of maps between Kan complexes is. -/
theorem homotopic_symm {a b : infinityCategoryOfSpaces.{u} _⦋0⦌} (f g : Edge a b)
    (h : Nonempty (Edge.CompStruct f (Edge.id b) g)) :
    Nonempty (Edge.CompStruct g (Edge.id b) f) := by
  have := SSet.quasicategory_infinityCategoryOfSpaces.{u}
  obtain ⟨s⟩ := h
  have e := Truncated.HomotopyCategory.homMk_comp_homMk s.toTruncated
  rw [show Truncated.HomotopyCategory.homMk (Edge.id b).toTruncated = 𝟙 _ from
    Truncated.HomotopyCategory.homMk_id _, Category.comp_id] at e
  refine (InfinityCat.TwoCells.nonempty_compStruct_iff g (Edge.id b) f).2 ?_
  rw [show Truncated.HomotopyCategory.homMk (Edge.id b).toTruncated = 𝟙 _ from
    Truncated.HomotopyCategory.homMk_id _, Category.comp_id]
  exact e.symm

/-- The edges of `S` are the maps of Kan complexes, each given by exactly one map. -/
theorem existsUnique_map_of_edge (e : infinityCategoryOfSpaces.{u} _⦋1⦌) :
    ∃! x : ComposableArrows (ObjectProperty.FullSubcategory
      (KanComplex : ObjectProperty SSet.{u})) 1,
        (CoherentNerve.ofNerve _).app (op ⦋1⦌) x = e :=
  ⟨_, (CoherentNerve.eq_ofOrderFunctor_mk₁ e).symm, fun _ h =>
    CoherentNerve.ofNerve_app_injective _ _ (h.trans (CoherentNerve.eq_ofOrderFunctor_mk₁ e))⟩

/-- The edges of `S` have the direction of the maps: the real line has an edge from every space,
the empty one included, and two different edges to itself. With the edges reversed only the empty
space would have an edge from every space. -/
theorem exists_edge_to_line :
    ∃ t : infinityCategoryOfSpaces.{u} _⦋0⦌, (∀ a, Nonempty (Edge a t)) ∧
      ∃ b, Nontrivial (Edge t b) := by
  let e {X Y : ObjectProperty.FullSubcategory (KanComplex : ObjectProperty SSet.{u})} (f : X ⟶ Y) :
      Edge ((CoherentNerve.ofNerve _).app (op ⦋0⦌) (ComposableArrows.mk₀ X))
        ((CoherentNerve.ofNerve _).app (op ⦋0⦌) (ComposableArrows.mk₀ Y)) :=
    (nerve.edgeMk f).map (CoherentNerve.ofNerve _)
  refine ⟨_, fun a => ?_, _, e (singularLineConst 0), e (singularLineConst 1), fun h => ?_⟩
  · have ha := ((Edge.id a).src_eq.symm.trans (congrArg (infinityCategoryOfSpaces.{u}.δ 1)
      (CoherentNerve.eq_ofOrderFunctor_mk₁ (Edge.id a).edge))).trans (e _).src_eq
    rw [ha]
    exact ⟨e (ObjectProperty.homMk (const (SingularSimplex.vertexAt (ULift.up 0))))⟩
  · refine singularLineConst_zero_ne_one.{u} ?_
    exact (Arrow.mk_inj _ _).1 (congrArg (fun F : ComposableArrows _ 1 => Arrow.mk (F.map' 0 1))
      (CoherentNerve.ofNerve_app_injective _ _ (congrArg Edge.edge h)))

/-- The singular complex of every topological space is a vertex of `S`. -/
theorem exists_vertex_singular (X : TopCat.{u}) :
    ∃ σ : infinityCategoryOfSpaces.{u} _⦋0⦌, (σ.obj ⟨⟨0⟩⟩).obj = TopCat.toSSet.obj X :=
  exists_vertex_infinityCategoryOfSpaces _

/-- The simplicial mapping object between two vertices' Kan complexes is `Y^X`, a Kan complex. -/
theorem sHom_eq_ihom (X Y : ObjectProperty.FullSubcategory
    (KanComplex : ObjectProperty SSet.{u})) :
    (SimplicialCategory.sHom X Y : SSet.{u}) = (ihom X.obj).obj Y.obj ∧
      KanComplex (SimplicialCategory.sHom X Y) := by
  have := Y.property
  exact ⟨rfl, inferInstanceAs (KanComplex ((ihom X.obj).obj Y.obj))⟩

/-- The mapping spaces of `S` are the spaces of maps: an `n`-simplex of the right mapping space from
`X` to `Y` is a map from the twisted simplex `Q^n` to `Y^X`. -/
theorem nonempty_rightMappingSpace_iso (x y : infinityCategoryOfSpaces.{u} _⦋0⦌) :
    Nonempty (InfinityFoundations.rightMappingSpace x y ≅
      (Presheaf.restrictedULiftYoneda.{u + 1} twistedSimplex.{u}).obj
        ((ihom (x.obj ⟨⟨0⟩⟩).obj).obj (y.obj ⟨⟨0⟩⟩).obj)) :=
  ⟨rightMappingSpaceIso x y⟩

/-- The chain `{0} ⊆ {0, 1} ⊆ ⋯ ⊆ {0, …, n}`. -/
def initialSegments (n : SimplexCategory) : (SimplexCategory.sd.{u}.obj n).obj (op n) :=
  (show Monotone fun l : Fin (n.len + 1) =>
    (⟨Finset.univ.filter fun i => i.down ≤ l, ⟨⟨0⟩, by simp⟩, fun _ _ => le_total _ _⟩ :
      PartialOrder.NonemptyFiniteChains (ULift.{u} (Fin (n.len + 1)))) from
    fun a b h i hi => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hi.trans h).functor

/-- The last vertex map sends the chain of the initial segments to the whole simplex. -/
theorem lastVertex_initialSegments (n : SimplexCategory) :
    (twistedSimplex.lastVertex.{u}.app n).app (op n) (Quot.mk _ (initialSegments n)) =
      stdSimplex.objEquiv.symm (𝟙 n) := by
  refine congrArg stdSimplex.objEquiv.symm (SimplexCategory.Hom.ext _ _
    (OrderHom.ext _ _ (funext fun l => ?_)))
  refine le_antisymm (Finset.max'_le _ _ (ULift.up l) fun j hj => (Finset.mem_filter.1 hj).2) ?_
  exact ULift.down_le.2 (Finset.le_max' _ (⟨l⟩ : ULift.{u} (Fin (n.len + 1)))
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, le_refl l⟩))

/-- A simplex of a simplicial set is determined by its composite with the last vertex
map. -/
theorem precompLastVertex_injective (K : SSet.{v}) (n : SimplexCategory) :
    Function.Injective ((precompLastVertex.{v, u} K).app (op n)) := fun f g h => by
  have e (k : K.obj (op n)) : (twistedSimplex.lastVertex.{v}.app n ≫
      SSet.yonedaEquiv.symm k).app (op n) (Quot.mk _ (initialSegments n)) = k :=
    (congrArg ((SSet.yonedaEquiv.symm k).app (op n)) (lastVertex_initialSegments n)).trans
      (SSet.yonedaEquiv.apply_symm_apply k)
  exact ULift.ext _ _ ((e _).symm.trans ((congrArg (fun p => p.app (op n)
    (Quot.mk _ (initialSegments n))) (congrArg ULift.down h)).trans (e _)))

/-- A simplex of `Y` as a simplex of maps from `K` to `Y` that are constant in `K`. -/
def constantSimplex (K : SSet.{u}) {Y : SSet.{u}} {n : SimplexCategory} (y : Y.obj (op n)) :
    (SimplicialCategory.sHom K Y).obj (op n) where
  app d a := ↾fun _ => Y.map a y
  naturality f a := by
    ext x
    exact Functor.map_comp_apply Y a f y

/-- The faces of a constant simplex are the constant simplices of the faces. -/
theorem map_constantSimplex (K : SSet.{u}) {Y : SSet.{u}} {n m : SimplexCategory} (f : m ⟶ n)
    (y : Y.obj (op n)) :
    (SimplicialCategory.sHom K Y).map f.op (constantSimplex K y) =
      constantSimplex K (Y.map f.op y) := by
  refine Functor.functorHom_ext fun d a => ?_
  ext x
  exact Functor.map_comp_apply Y f.op a y

/-- A singular triangle of the real line that is zero on the boundary and not inside. -/
def bump : C(_root_.stdSimplex ℝ (Fin 3), ULift.{u} ℝ) where
  toFun z := ULift.up (∏ i, z i)
  continuous_toFun := continuous_uliftUp.comp
    (continuous_finsetProd _ fun i _ => (continuous_apply i).comp continuous_subtype_val)

/-- The faces of a cone through its last vertex are the cones of the faces. -/
theorem tensorHomOf_δ (j : Fin 3) : tensorHomOf (SimplexCategory.δ j) (𝟙 ⦋0⦌) =
    (SimplexCategory.δ j.castSucc : ⦋2⦌ ⟶ ⦋3⦌) := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k => ?_))
  induction k using Fin.lastCases with
  | last => exact (ConstantBase.tensorHomOf_last _).trans (by fin_cases j <;> rfl)
  | cast k =>
    exact (ConstantBase.tensorHomOf_castSucc _ k).trans (by fin_cases j <;> fin_cases k <;> rfl)

/-- `S` remembers the homotopies between homotopies: two different 3-simplices can have the same
faces. -/
theorem exists_ne_of_faces_eq : ∃ T T' : infinityCategoryOfSpaces.{u} _⦋3⦌,
    (∀ i, infinityCategoryOfSpaces.{u}.δ i T = infinityCategoryOfSpaces.{u}.δ i T') ∧ T ≠ T' := by
  let L := singularLine.{u}
  let x : infinityCategoryOfSpaces.{u} _⦋0⦌ :=
    (CoherentNerve.ofNerve _).app (op ⦋0⦌) (ComposableArrows.mk₀ L)
  obtain ⟨y, y', h, hne⟩ : ∃ y y' : L.obj _⦋2⦌, (∀ i, L.obj.δ i y = L.obj.δ i y') ∧ y ≠ y' := by
    refine ⟨SingularSimplex.ofMap bump, SingularSimplex.ofMap (.const _ (ULift.up 0)), fun i => ?_,
      fun h => ?_⟩
    · refine (SingularSimplex.δ_ofMap _ i).trans ((congrArg SingularSimplex.ofMap
        (ContinuousMap.ext fun w => congrArg ULift.up ?_)).trans (SingularSimplex.δ_ofMap _ i).symm)
      exact Finset.prod_eq_zero (Finset.mem_univ i) (SingularKan.map_succAbove_apply_self i w)
    · have h' : ∏ _i : Fin 3, (1 / 3 : ℝ) = 0 := congrArg (fun s => (SingularSimplex.toMap
        (X := ULift.{u} ℝ) s ⟨fun _ => 1 / 3, by norm_num, by norm_num⟩).down) h
      norm_num at h'
  let k (n : SimplexCategory) (y : L.obj.obj (op n)) :=
    (toRightMappingSpace x x).app (op n) ⟨constantSimplex L.obj y⟩
  have hk (i : Fin 3) (y : L.obj _⦋2⦌) : (InfinityFoundations.rightMappingSpace x x).map
      (SimplexCategory.δ i).op (k _ y) = k _ (L.obj.δ i y) :=
    (NatTrans.naturality_apply (toRightMappingSpace x x) (SimplexCategory.δ i).op _).symm.trans
      (congrArg (fun z => (toRightMappingSpace x x).app _ ⟨z⟩) (map_constantSimplex _ _ y))
  refine ⟨rightCone (k _ y), rightCone (k _ y'), fun i => ?_, fun e => hne ?_⟩
  · induction i using Fin.lastCases with
    | last =>
      have e : inl' ⦋2⦌ ⦋0⦌ = SimplexCategory.δ 3 := SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
        (funext fun i => (AugmentedSimplexCategory.inl'_eval _ _ i).trans (by fin_cases i <;> rfl)))
      have h := (rightCone_face (k _ y)).trans (rightCone_face (k _ y')).symm
      rw [e] at h
      exact h
    | cast i =>
      have e (y : L.obj _⦋2⦌) : infinityCategoryOfSpaces.{u}.δ i.castSucc (rightCone (k _ y)) =
          rightCone (k _ (L.obj.δ i y)) := by
        rw [← hk, rightCone_map, tensorHomOf_δ]
        rfl
      rw [e, e, h]
  · have e₁ : constantSimplex L.obj y = constantSimplex L.obj y' := congrArg ULift.down
      (precompLastVertex_injective _ _
        (((rightMappingSpaceIso x x).app (op ⦋2⦌)).toEquiv.symm.injective (rightCone_injective e)))
    exact (Functor.map_id_apply L.obj _ y).symm.trans ((ConcreteCategory.congr_hom (congrFun
      (congrFun (congrArg Functor.HomObj.app e₁) (op ⦋2⦌)) (𝟙 _)) y).trans
        (Functor.map_id_apply L.obj _ y'))

/-- The coherent nerve of Kan complexes used for local systems and presheaves is this `S`. -/
theorem kanComplexNerve_eq : SSet.kanComplexNerve.{u} = infinityCategoryOfSpaces.{u} :=
  rfl

end CoherentDiagramSanity
