import Canon.Lemmas.ComplementaryLemmas.Spectral.UnitsFunctor.Grouplike
import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.SolutionSet
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.MeetAlgebra
import Canon.Lemmas.InfinityCat.Stable.HomotopyEvaluation
import Canon.Lemmas.InfinityCat.Subdiagram.Bounded

/-!
# Components of the values of a diagram of spaces

A choice of components of the values of a diagram of spaces that is stable under the maps of the
diagram gives a diagram of spaces, with a natural transformation to the given one whose components
are inclusions.

## Main results

* `ComplementaryLemmas.ComponentDiagram.exists_componentDiagram`: the diagram of the chosen components.
-/

universe w

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory Opposite SSet CoherentNerve

noncomputable section

namespace ComplementaryLemmas.ComponentDiagram

open InfinityCat (hoNatTrans)
open CoherentNerve.Subdiagram (objAt vert valueAt arrowValue)

/-- Homotopy types are constant on the edges of mapping objects. -/
theorem isConstantOnEdges_homotopyType : IsConstantOnEdges homotopyType.{w} := fun _ _ e =>
  (homotopyType_map_eq_iff _ _).2 (InfinityCat.nonempty_homotopy_of_edge e)

/-- All paths between two vertices of a simplex give the same morphism of homotopy types. -/
theorem homotopyType_map_path {J : Type w} [LinearOrder J]
    (S : EnrichedFunctor SSet.{w} (SimplicialThickening J) kanComplexNerve.KanCat.{w}) {i j : J}
    (hij : i ≤ j) (s : (Chains i j).obj (op ⦋0⦌)) :
    homotopyType.map ((homEquiv' _ _).symm ((S.map ⟨i⟩ ⟨j⟩).app _ s)) =
      homotopyType.map ((underlying S).map (edgePath i j hij)) := by
  have h : edgePath i j hij ⟶ s.obj 0 := by
    refine ⟨⟨⟨?_⟩⟩⟩
    rintro t (rfl | rfl)
    · exact (s.obj 0).left
    · exact (s.obj 0).right
  have key := map_underlying_eq_of_hom isConstantOnEdges_homotopyType S h
  rw [Functor.comp_map, Functor.comp_map, underlying_map (S := S) (s.obj 0)] at key
  rw [key]
  congr 3
  exact Chains.vertex_eq_homEquiv' s

section Inclusion

variable (B : kanComplexNerve.KanCat.{w})
  (φ : Set (homotopyType.obj pointKan ⟶ homotopyType.obj B))

/-- The part of a Kan complex on the points in a set of components. -/
abbrev part : kanComplexNerve.KanCat.{w} :=
  ⟨InfinityCat.fullSubcomplex B.obj {x | homotopyType.map (pointMap x) ∈ φ},
    have : KanComplex B.obj := B.property
    InfinityCat.MeetAlgebra.kanComplex_fullSubcomplex _⟩

/-- The inclusion of the part of a Kan complex on a set of components. -/
abbrev partι : part B φ ⟶ B :=
  ObjectProperty.homMk (InfinityCat.fullSubcomplex _ _).ι

/-- The class of the value of a map at a point. -/
theorem homotopyType_map_pointMap_app {A B : kanComplexNerve.KanCat.{w}} (f : A ⟶ B)
    (x : A.obj _⦋0⦌) : homotopyType.map (pointMap (f.hom.app _ x)) =
      homotopyType.map (pointMap x) ≫ homotopyType.map f :=
  (congrArg homotopyType.map (ObjectProperty.hom_ext _ (yonedaEquiv_symm_comp x f.hom).symm)).trans
    (Functor.map_comp _ _ _)

/-- Maps into a union of components are homotopic as soon as they are in the whole. -/
theorem mono_partι : Mono (homotopyType.map (partι B φ)) := by
  refine ⟨fun {Z} f g h => ?_⟩
  obtain ⟨Z, rfl⟩ := SpecialFunctor.exists_homotopyType_obj_eq Z
  obtain ⟨f, rfl⟩ := exists_homotopyType_map_eq f
  obtain ⟨g, rfl⟩ := exists_homotopyType_map_eq g
  rw [← Functor.map_comp, ← Functor.map_comp] at h
  obtain ⟨H⟩ := (homotopyType_map_eq_iff _ _).1 h
  refine (homotopyType_map_eq_iff _ _).2 ⟨?_⟩
  have hH : Subcomplex.range H.h ≤ InfinityCat.fullSubcomplex B.obj
      {x | homotopyType.map (pointMap x) ∈ φ} := by
    have key (q : Z ⟶ part B φ) (z : Z.obj _⦋0⦌) :=
      (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 (q.hom.app _ z).2
    refine InfinityCat.range_le_fullSubcomplex _ fun ⟨z, t⟩ => ?_
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    fin_cases i
    · exact (congrArg (fun k : Z.obj ⟶ B.obj => k.app (op ⦋0⦌) z ∈ _) H.h₀).mpr (key f z)
    · exact (congrArg (fun k : Z.obj ⟶ B.obj => k.app (op ⦋0⦌) z ∈ _) H.h₁).mpr (key g z)
  exact
    { h := Subcomplex.lift H.h hH
      h₀ := (cancel_mono (InfinityCat.fullSubcomplex _ _).ι).1 H.h₀
      h₁ := (cancel_mono (InfinityCat.fullSubcomplex _ _).ι).1 H.h₁
      rel := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun x => x.1.2.elim) }

/-- A map factors through a union of components exactly when it takes all points to it. -/
theorem exists_comp_partι_iff {Z : hoFunctor.obj kanComplexNerve.{w}}
    (f : Z ⟶ homotopyType.obj B) :
    (∃ g, g ≫ homotopyType.map (partι B φ) = f) ↔
      ∀ x : homotopyType.obj pointKan ⟶ Z, x ≫ f ∈ φ := by
  constructor
  · rintro ⟨g, rfl⟩ x
    obtain ⟨y, hy⟩ := exists_homotopyType_map_pointMap_eq (x ≫ g)
    rw [← Category.assoc, ← hy, ← homotopyType_map_pointMap_app]
    exact (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 y.2
  · intro h
    obtain ⟨Z, rfl⟩ := SpecialFunctor.exists_homotopyType_obj_eq Z
    obtain ⟨f, rfl⟩ := exists_homotopyType_map_eq f
    have hf : Subcomplex.range f.hom ≤ InfinityCat.fullSubcomplex B.obj
        {x | homotopyType.map (pointMap x) ∈ φ} :=
      InfinityCat.range_le_fullSubcomplex _ fun z => (congrArg (· ∈ φ)
        (homotopyType_map_pointMap_app f z)).mpr (h (homotopyType.map (pointMap z)))
    refine ⟨homotopyType.map (ObjectProperty.homMk (Subcomplex.lift f.hom hf)), ?_⟩
    rw [← Functor.map_comp]
    rfl

end Inclusion

variable {K : SSet.{w + 1}} (p : K ⟶ kanComplexNerve.{w})

/-- The side of a simplex between two of its vertices. -/
def side {n : SimplexCategoryᵒᵖ} (σ : K.obj n) {i j : ULift.{w} (Fin (n.unop.len + 1))}
    (h : i ≤ j) : Edge (vert σ i) (vert σ j) :=
  Edge.mk (K.map (SimplexCategory.mkOfLe i.down j.down h).op σ)
    (by
      refine (Functor.map_comp_apply K _ _ σ).symm.trans (congrArg (fun θ => K.map θ σ) ?_)
      exact Quiver.Hom.unop_inj (SimplexCategory.Hom.ext_zero_left _ _ rfl))
    (by
      refine (Functor.map_comp_apply K _ _ σ).symm.trans (congrArg (fun θ => K.map θ σ) ?_)
      exact Quiver.Hom.unop_inj (SimplexCategory.Hom.ext_zero_left _ _ rfl))

/-- The maps of Kan complexes that a diagram assigns to the paths in a simplex represent the images
of its sides. -/
theorem mk_homotopyType_map_arrowValue {n : SimplexCategoryᵒᵖ} (σ : K.obj n)
    {i j : ULift.{w} (Fin (n.unop.len + 1))} (w : (Chains i j).obj (op ⦋0⦌)) (h : i ≤ j) :
    Arrow.mk (homotopyType.map ((homEquiv' _ _).symm (arrowValue p σ i j w))) =
      Arrow.mk ((hoFunctor.map p).toFunctor.map
        (Truncated.HomotopyCategory.homMk (side σ h).toTruncated)) := by
  have h₁ := congrArg (fun t : Σ X Y : kanComplexNerve.KanCat.{w}, (sHom X Y).obj (op ⦋0⦌) =>
    Arrow.mk (homotopyType.map ((homEquiv' _ _).symm t.2.2))) (Subdiagram.mk_arrowValue p σ i j w)
  refine h₁.trans ((congrArg Arrow.mk (homotopyType_map_path (valueAt p σ) h w)).trans ?_)
  refine Truncated.HomotopyCategory.congr_arrowMk_homMk (spaceEdge _).toTruncated
    ((side σ h).map p).toTruncated ?_
  refine Eq.trans ?_ (eq_ofOrderFunctor_mk₁ (valueAt p (side σ h).edge)).symm
  have key : ∀ S : EnrichedFunctor SSet.{w} (SimplicialThickening (ULift.{w} (Fin 2)))
      kanComplexNerve.KanCat.{w}, S = (SimplicialThickening.functor
        (SimplexCategory.mkOfLe i.down j.down h).toOrderHom.uliftMap).comp SSet (valueAt p σ) →
      ComposableArrows.mk₁ ((underlying (valueAt p σ)).map (edgePath i j h)) =
        ComposableArrows.mk₁ ((underlying S).map
          (edgePath (⟨0⟩ : ULift.{w} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2)))) := by
    rintro _ rfl
    rw [underlying_comp_map, underlying_functor_map_edgePath]
    rfl
  exact congrArg (fun g => ofOrderFunctor (down.{w} 1 ⋙ g)) (key _ (Subdiagram.valueAt_map p _ σ))

/-- The values of a diagram commute with the simplicial operators of the mapping objects. -/
theorem arrowValue_map {n : SimplexCategoryᵒᵖ} (σ : K.obj n)
    (i j : ULift.{w} (Fin (n.unop.len + 1))) {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d')
    (w : (Chains i j).obj d) : arrowValue p σ i j ((Chains i j).map θ w) =
      (sHom _ _).map θ (arrowValue p σ i j w) := by
  refine Eq.trans ?_ (sCast_map _ _ θ _).symm
  exact congrArg (sCast _ _) (NatTrans.naturality_apply ((valueAt p σ).map ⟨i⟩ ⟨j⟩) θ w)

/-- The map of a vertex of a mapping object, on vertices. -/
theorem homEquiv'_symm_hom_app {X Y : kanComplexNerve.KanCat.{w}} (s : (sHom X Y) _⦋0⦌)
    (x : X.obj _⦋0⦌) : ((homEquiv' X Y).symm s).hom.app _ x = s.app _ (𝟙 _) x := by
  obtain ⟨q, rfl⟩ := (homEquiv' X Y).surjective s
  rw [Equiv.symm_apply_apply]
  rfl

/-- The homotopy type of a value of a diagram. -/
theorem homotopyType_objAt (a : K _⦋0⦌) : homotopyType.obj (objAt p a) =
    (hoFunctor.map p).toFunctor.obj (Truncated.HomotopyCategory.mk a) :=
  congrArg (fun v : kanComplexNerve.{w} _⦋0⦌ =>
    (Truncated.HomotopyCategory.mk v : hoFunctor.obj kanComplexNerve.{w}))
      (eq_vertexOf_obj (p.app _ a)).symm

/-- The morphism from the point given by a vertex of a value of a diagram. -/
def pointClass (a : K _⦋0⦌) (x : (objAt p a).obj _⦋0⦌) : homotopyType.obj pointKan ⟶
    (hoFunctor.map p).toFunctor.obj (Truncated.HomotopyCategory.mk a) :=
  homotopyType.map (pointMap x) ≫ eqToHom (homotopyType_objAt p a)

/-- The classes of vertices are natural along the sides of a simplex. -/
theorem pointClass_arrowValue {n : SimplexCategoryᵒᵖ} (σ : K.obj n)
    {i j : ULift.{w} (Fin (n.unop.len + 1))} (w : (Chains i j).obj (op ⦋0⦌)) (h : i ≤ j)
    (x : (objAt p (vert σ i)).obj _⦋0⦌) :
    pointClass p (vert σ j) (((homEquiv' _ _).symm (arrowValue p σ i j w)).hom.app _ x) =
      pointClass p (vert σ i) x ≫ (hoFunctor.map p).toFunctor.map
        (Truncated.HomotopyCategory.homMk (side σ h).toTruncated) := by
  obtain ⟨h₁, h₂, h₃⟩ := (Arrow.mk_eq_mk_iff _ _).1 (mk_homotopyType_map_arrowValue p σ w h)
  let q := (homEquiv' _ _).symm (arrowValue p σ i j w)
  have h₄ : pointMap (q.hom.app _ x) = pointMap x ≫ q := ObjectProperty.hom_ext _
    (yonedaEquiv_symm_comp _ _).symm
  unfold pointClass
  rw [h₄, Functor.map_comp, Category.assoc, Category.assoc, h₃]
  simp

variable {p} (V : ∀ a : hoFunctor.obj K,
  Set (homotopyType.obj pointKan ⟶ (hoFunctor.map p).toFunctor.obj a))

/-- The components of the values of a diagram in given sets. -/
def family : Subdiagram.Family p where
  obj a := part (objAt p a) {z | z ≫ eqToHom (homotopyType_objAt p a) ∈ V (hoObj a)}
  hom a := partι (objAt p a) {z | z ≫ eqToHom (homotopyType_objAt p a) ∈ V (hoObj a)}

variable (hV : ∀ {a b : hoFunctor.obj K} (u : a ⟶ b) {x}, x ∈ V a →
  x ≫ (hoFunctor.map p).toFunctor.map u ∈ V b)

include hV in
/-- The chosen components form a subdiagram. -/
theorem isClosed_family : (family V).IsClosed := by
  refine Subdiagram.isClosed_of_mapsTo (fun _ _ => Subtype.val_injective)
    fun n σ i j d w e f z => ⟨⟨(arrowValue p σ i j w).app e f z.1, fun v => ?_⟩, rfl⟩
  let w' : (Chains i j).obj (op ⦋0⦌) := (Chains i j).map (f ≫ v.op) w
  have h := Chains.le_of_chain w'
  have h₂ := hV (Truncated.HomotopyCategory.homMk (side σ h).toTruncated) (z.2 v)
  refine (congrArg (· ∈ V _) ?_).mp h₂
  refine (pointClass_arrowValue p σ w' h _).symm.trans (congrArg (pointClass p _) ?_)
  rw [arrowValue_map, homEquiv'_symm_hom_app]
  exact ConcreteCategory.congr_hom ((arrowValue p σ i j w).naturality v.op f) z.1

/-- The universal property of an inclusion depends on it up to equality of objects only. -/
theorem universal_of_mk_eq {C : Type*} [Category* C] {P A B A' B' : C} {i : A ⟶ B} {j : A' ⟶ B'}
    (h : Arrow.mk j = Arrow.mk i) (hB : B = B') {V : Set (P ⟶ B')} (hi : Mono i)
    (hf : ∀ {X} (f : X ⟶ B), (∃ g, g ≫ i = f) ↔ ∀ x : P ⟶ X, (x ≫ f) ≫ eqToHom hB ∈ V) :
    Mono j ∧ ∀ {X} (f : X ⟶ B'), (∃ g, g ≫ j = f) ↔ ∀ x : P ⟶ X, x ≫ f ∈ V := by
  subst hB
  obtain ⟨hA, hB, hj⟩ := (Arrow.mk_eq_mk_iff _ _).1 h
  subst hA
  obtain rfl : j = i := by simpa using hj
  exact ⟨hi, fun f => (hf f).trans (by simp)⟩

variable [Quasicategory kanComplexNerve.{w}]

/-- The components of the transformation from a subdiagram are the inclusions. -/
theorem mk_hoNatTrans_app (hF : (family V).IsClosed) (a : K _⦋0⦌) :
    Arrow.mk ((hoNatTrans _ (Subdiagram.ι₀_cylinder hF) (Subdiagram.ι₁_cylinder hF)).app
      (hoObj a)) = Arrow.mk (homotopyType.map ((family V).hom a)) :=
  Truncated.HomotopyCategory.congr_arrowMk_homMk (InfinityCat.MapEdge.component _
      (Subdiagram.ι₀_cylinder hF) (Subdiagram.ι₁_cylinder hF) a).toTruncated
    (spaceEdge _).toTruncated (FoundationalLemmas.SigmaInfinity.cylinder_app_degenerate hF a)

include hV in
/-- **Components of the values of a diagram of spaces form a diagram of spaces.**  Given sets of
points of the values that are stable under the maps of the diagram, there are a diagram and a
natural transformation from it to the given one, such that maps into its values are the maps into
the given values that take all points to the chosen ones. -/
theorem exists_componentDiagram : ∃ (q : K ⟶ kanComplexNerve.{w})
    (H : K ⊗ Δ[1] ⟶ kanComplexNerve.{w}) (h₀ : ι₀ ≫ H = q) (h₁ : ι₁ ≫ H = p),
      ∀ a : hoFunctor.obj K, Mono ((hoNatTrans H h₀ h₁).app a) ∧
        ∀ {X : hoFunctor.obj kanComplexNerve.{w}} (f : X ⟶ (hoFunctor.map p).toFunctor.obj a),
          (∃ g, g ≫ (hoNatTrans H h₀ h₁).app a = f) ↔
            ∀ x : homotopyType.obj pointKan ⟶ X, x ≫ f ∈ V a := by
  have hF := isClosed_family V hV
  refine ⟨_, _, Subdiagram.ι₀_cylinder hF, Subdiagram.ι₁_cylinder hF, fun a => ?_⟩
  obtain ⟨a, rfl⟩ := Truncated.HomotopyCategory.mk_surjective a
  exact universal_of_mk_eq (mk_hoNatTrans_app V hF a) (homotopyType_objAt p a) (mono_partι _ _)
    (exists_comp_partι_iff _ _)

end ComplementaryLemmas.ComponentDiagram
