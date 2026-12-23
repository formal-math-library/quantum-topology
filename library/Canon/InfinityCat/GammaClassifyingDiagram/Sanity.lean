import Canon.InfinityCat.GammaClassifyingDiagram
import Canon.HigherCat.CompleteSegalSpace.Sanity
import Canon.HigherCat.GammaComplete
import Canon.InfinityCat.ClassifyingDiagram.Sanity
import Canon.InfinityCat.CoCartesianSections.Sanity
import Canon.InfinityCat.SymmetricMonoidal.Sanity
import Canon.Lemmas.FurtherTheory.ClassifyingNerve
import Canon.Lemmas.FurtherTheory.ClassifyingSegalSpace
import Canon.Lemmas.FurtherTheory.GammaClassifyingSegal
import Canon.Lemmas.HigherCat.HoPullbackComplete
import Canon.Lemmas.HigherCat.IsoNerveComplete
import Canon.Lemmas.HigherCat.NerveIsofibration
import Canon.Lemmas.HigherCat.OneFoldSegal
import Canon.Lemmas.HigherCat.SegalSpaceInvariance
import Canon.Lemmas.InfinityCat.TrivialFibrationSpan
import Canon.Lemmas.InfinityCat.TruthValuesFibration
import Canon.Lemmas.HigherCat.DiscretePullback
import Mathlib.CategoryTheory.IsomorphismClasses

/-!
# Tests for the `Γ`-object of a fibration over pointed finite sets

* The vertices of the classifying Segal space in degree `k` are the `k`-simplices, compatibly
  with maps; its arrows need not be invertible and run from source to target.
* For the nerve of a category two vertices in degree `k` are joined by an edge exactly when the
  functors are isomorphic, so the components of the space of objects are the isomorphism classes;
  the Segal condition holds strictly in every simplicial degree.
* For the nerve of a category it is Rezk's classification diagram, so a complete Segal space; for
  a quasicategory its spaces are Kan complexes; it preserves products and turns equivalences into
  levelwise weak equivalences.
* For a symmetric monoidal infinity-category the Segal maps of the `Γ`-object are levelwise weak
  equivalences, and its value at `⟨1⟩` is the underlying infinity-category up to levelwise weak
  equivalence; the elements of a constant functor with two values give no symmetric monoidal
  `Γ`-object.
* The `Γ`-object of the truth values is a symmetric monoidal complete Segal space.
* For the truth values with disjunction there is one object at `⟨0⟩`, the objects at `⟨2⟩` fold
  to their disjunctions, and there is an arrow at `⟨1⟩` from false to true.
* For the fibration of elements of a functor `G` from pointed finite sets to sets, the objects
  at `⟨m⟩` are the elements of `G ⟨m⟩`, a pointed map acts by `G`, and the comparison at `⟨1⟩`
  returns the element.  For the commutative monoid of natural numbers this multiplies: the fold
  map sends `(2, 3)` to `6`.
* A map to `N(Fin_*)` without simplices has no objects, and the product of `N(Fin_*)` with the
  nerve of `{0 < 1}` has an arrow at `⟨1⟩` that joins two different objects; there a section
  over the targets that jumps from `0` to `1` is not an object.
-/

namespace InfinityCat.GammaClassifyingDiagramSanity

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite HigherCat

/-- The maps of classifying diagrams act on vertices as the maps act on simplices. -/
theorem vertexEquiv_classifyingDiagramMap {C D : SSet.{u}} (φ : C ⟶ D) (k : ℕ)
    (v : ((classifyingDiagram C).obj (op ⦋k⦌)) _⦋0⦌) :
    ClassifyingDiagramSanity.vertexEquiv D k
        (((classifyingDiagramMap φ).app (op ⦋k⦌)).app _ v) =
      φ.app _ (ClassifyingDiagramSanity.vertexEquiv C k v) := by
  change yonedaEquiv (ihomVertexEquiv Δ[k] D (((ihom Δ[k]).map φ).app _ v.1)) =
    φ.app _ (yonedaEquiv (ihomVertexEquiv Δ[k] C v.1))
  rw [← yonedaEquiv_comp]
  refine congrArg yonedaEquiv ?_
  change MonoidalClosed.uncurry' _ = MonoidalClosed.uncurry' _ ≫ φ
  rw [unitHomEquiv_symm_app, MonoidalClosed.uncurry', MonoidalClosed.uncurry',
    MonoidalClosed.uncurry_natural_right, Category.assoc]

/-- The vertices of the classifying Segal space in degree `k` are the `k`-simplices. -/
theorem classifyingSegalSpace_vertices (X : SSet.{u}) (k : ℕ) :
    Nonempty ((((classifyingSegalSpace.obj X).obj (op fun _ => ⦋k⦌)) _⦋0⦌) ≃ X _⦋k⦌) :=
  ⟨ClassifyingDiagramSanity.vertexEquiv X k⟩

/-- The classifying Segal space is functorial by composition of simplices with the map. -/
theorem classifyingSegalSpace_map_vertex {X Y : SSet.{u}} (φ : X ⟶ Y) (k : ℕ)
    (v : ((classifyingSegalSpace.obj X).obj (op fun _ => ⦋k⦌)) _⦋0⦌) :
    ClassifyingDiagramSanity.vertexEquiv Y k
        (((classifyingSegalSpace.map φ).app (op fun _ => ⦋k⦌)).app _ v) =
      φ.app _ (ClassifyingDiagramSanity.vertexEquiv X k v) :=
  vertexEquiv_classifyingDiagramMap φ k v

/-- The re-indexed structure maps act on vertices as those of the simplicial set do: faces keep
their direction. -/
theorem classifyingSegalSpace_structure_vertex (X : SSet.{u}) {k l : ℕ} (θ : ⦋l⦌ ⟶ ⦋k⦌)
    (v : ((classifyingSegalSpace.obj X).obj (op fun _ => ⦋k⦌)) _⦋0⦌) :
    ClassifyingDiagramSanity.vertexEquiv X l
        (((classifyingSegalSpace.obj X).map
          (Quiver.Hom.op (fun _ => θ : (fun _ : Fin 1 => ⦋l⦌) ⟶ fun _ => ⦋k⦌))).app _ v) =
      X.map θ.op (ClassifyingDiagramSanity.vertexEquiv X k v) :=
  ClassifyingDiagramSanity.vertexEquiv_map X θ v

/-! ### The core, the Segal condition, products -/

section Nerve

variable {D : Type u} [SmallCategory D]

/-- The vertex in degree `k` of a functor from `{0 < ⋯ < k}` to a category. -/
noncomputable def functorVertex {k : ℕ} (F : ULift.{u} (Fin (k + 1)) ⥤ D) :
    ((classifyingSegalSpace.obj (nerve D)).obj (op fun _ => ⦋k⦌)) _⦋0⦌ :=
  (ClassifyingDiagramSanity.vertexEquiv (nerve D) k).symm
    (yonedaEquiv ((stdSimplex.isoNerve.{u} k).hom ≫ nerveMap F))

/-- The vertices of two functors are equal only for equal functors. -/
theorem functorVertex_injective {k : ℕ} :
    Function.Injective (functorVertex (D := D) (k := k)) := by
  intro F F' h
  have h' := (ClassifyingDiagramSanity.vertexEquiv (nerve D) k).symm.injective h
  have h'' := (cancel_epi (stdSimplex.isoNerve.{u} k).hom).1 (yonedaEquiv.injective h')
  exact congrArg Cat.Hom.toFunctor
    (nerveFunctor.map_injective (show nerveFunctor.map F.toCatHom = nerveFunctor.map F'.toCatHom
      from h''))

/-- Two vertices in degree `k` of the classifying Segal space of a category are joined by an edge
exactly when the functors are isomorphic: the edges are isomorphisms, not all transformations. -/
theorem classifyingSegalSpace_exists_edge_iff {k : ℕ} (F F' : ULift.{u} (Fin (k + 1)) ⥤ D) :
    (∃ t : ((classifyingSegalSpace.obj (nerve D)).obj (op fun _ => ⦋k⦌)) _⦋1⦌,
      ((classifyingSegalSpace.obj (nerve D)).obj (op fun _ => ⦋k⦌)).δ 1 t = functorVertex F ∧
        ((classifyingSegalSpace.obj (nerve D)).obj (op fun _ => ⦋k⦌)).δ 0 t = functorVertex F') ↔
      Nonempty (F ≅ F') := by
  have h₁ : ∀ {G G' : ULift.{u} (Fin (k + 1)) ⥤ D} (α : G ≅ G'),
      ((classifyingSegalSpace.obj (nerve D)).obj (op fun _ => ⦋k⦌)).δ 1
          (ClassifyingDiagramSanity.natIsoEdge α) = functorVertex G ∧
        ((classifyingSegalSpace.obj (nerve D)).obj (op fun _ => ⦋k⦌)).δ 0
          (ClassifyingDiagramSanity.natIsoEdge α) = functorVertex G' := fun α =>
    ⟨(Equiv.eq_symm_apply _).2 (ClassifyingDiagramSanity.vertexEquiv_δ_one_natIsoEdge α),
      (Equiv.eq_symm_apply _).2 (ClassifyingDiagramSanity.vertexEquiv_δ_zero_natIsoEdge α)⟩
  refine ⟨?_, fun ⟨α⟩ => ⟨ClassifyingDiagramSanity.natIsoEdge α, h₁ α⟩⟩
  rintro ⟨t, ht₁, ht₀⟩
  obtain ⟨G, G', α, rfl⟩ := ClassifyingDiagramSanity.exists_eq_natIsoEdge t
  obtain rfl : G = F := functorVertex_injective ((h₁ α).1.symm.trans ht₁)
  obtain rfl : G' = F' := functorVertex_injective ((h₁ α).2.symm.trans ht₀)
  exact ⟨α⟩

/-- The connected components of the space of objects are the isomorphism classes of objects. -/
theorem classifyingSegalSpace_π₀ :
    ∃ e : SSet.π₀ ((classifyingSegalSpace.obj (nerve D)).obj (op (zeroIndex 1))) ≃
        Quotient (isIsomorphicSetoid D),
      ∀ x : D, e (SSet.π₀.mk ((ClassifyingDiagramSanity.vertexEquivNerve D).symm x)) =
        Quotient.mk (isIsomorphicSetoid D) x := by
  let V := ClassifyingDiagramSanity.vertexEquivNerve D
  let L := (classifyingSegalSpace.obj (nerve D)).obj (op (zeroIndex 1))
  have hV : ∀ F : ULift.{u} (Fin 1) ⥤ D, V (functorVertex F) = F.obj ⟨0⟩ := fun F =>
    (congrArg (nerveEquiv (C := D)) ((ClassifyingDiagramSanity.vertexEquiv (nerve D) 0).apply_symm_apply
      (yonedaEquiv ((stdSimplex.isoNerve.{u} 0).hom ≫ nerveMap F)))).trans
      (congrArg F.obj (Subsingleton.elim _ _))
  have hconst : ∀ x : D, functorVertex ((Functor.const _).obj x) = V.symm x := fun x =>
    (Equiv.eq_symm_apply _).2 (hV _)
  have hstep : ∀ x y : D, (∃ t : L _⦋1⦌, L.δ 1 t = V.symm x ∧ L.δ 0 t = V.symm y) ↔
      Nonempty (x ≅ y) := fun x y => by
    rw [← hconst, ← hconst]
    refine (classifyingSegalSpace_exists_edge_iff _ _).trans
      ⟨fun ⟨α⟩ => ⟨α.app ⟨0⟩⟩, fun ⟨i⟩ => ⟨(Functor.const _).mapIso i⟩⟩
  have hlift : ∀ ⦃a b : L _⦋0⦌⦄, L.Edge a b →
      Quotient.mk (isIsomorphicSetoid D) (V a) = Quotient.mk (isIsomorphicSetoid D) (V b) :=
    fun a b E => Quotient.sound ((hstep _ _).1 ⟨E.edge, E.src_eq.trans (V.symm_apply_apply a).symm,
      E.tgt_eq.trans (V.symm_apply_apply b).symm⟩)
  refine ⟨{
    toFun := SSet.π₀.lift (fun a => Quotient.mk (isIsomorphicSetoid D) (V a)) hlift
    invFun := Quotient.lift (fun x => SSet.π₀.mk (V.symm x)) fun x y h => by
      obtain ⟨t, h₁, h₀⟩ := (hstep x y).2 h
      exact SSet.π₀.sound (Edge.mk (X := L) t h₁ h₀)
    left_inv := fun c => by
      obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective c
      exact congrArg SSet.π₀.mk (V.symm_apply_apply a)
    right_inv := fun c => by
      induction c using Quotient.ind with
      | _ x => exact congrArg (Quotient.mk (isIsomorphicSetoid D)) (V.apply_symm_apply x) },
    fun x => congrArg (Quotient.mk (isIsomorphicSetoid D)) (V.apply_symm_apply x)⟩

/-- The Segal isomorphism for a category: in every simplicial degree `l` the space in degree `m`
is the `m`-fold fibre product of the space of arrows over the space of objects. -/
theorem classifyingSegalSpace_segal_nerve (l : ℕ) :
    SSet.IsStrictSegal ((Functor.pi' fun _ : Fin 1 => 𝟭 SimplexCategory).op ⋙
      classifyingSegalSpace.obj (nerve D) ⋙ (evaluation _ _).obj (op ⦋l⦌) : SSet.{u}) :=
  FurtherTheory.isStrictSegal_classifyingSegalSpace_nerve (D := D) l

end Nerve

/-- No edge of the space of objects of `{0 < 1}` joins `0` to `1`. -/
theorem edge_objects_fin_two
    (t : ((classifyingSegalSpace.obj (nerve (Fin 2))).obj (op (zeroIndex 1))) _⦋1⦌) :
    ((classifyingSegalSpace.obj (nerve (Fin 2))).obj (op (zeroIndex 1))).δ 1 t =
      ((classifyingSegalSpace.obj (nerve (Fin 2))).obj (op (zeroIndex 1))).δ 0 t :=
  ClassifyingDiagramSanity.δ_one_eq_δ_zero_obj_zero_nerve_fin_two t

/-- Over two isomorphic different objects the space of objects has an edge between them. -/
theorem classifyingSegalSpace_edge_codiscrete :
    ∃ t : ((classifyingSegalSpace.obj (nerve (Codiscrete Bool))).obj (op (zeroIndex 1))) _⦋1⦌,
      ((classifyingSegalSpace.obj (nerve (Codiscrete Bool))).obj (op (zeroIndex 1))).δ 1 t ≠
        ((classifyingSegalSpace.obj (nerve (Codiscrete Bool))).obj (op (zeroIndex 1))).δ 0 t := by
  obtain ⟨t, h₁, h₀⟩ := (classifyingSegalSpace_exists_edge_iff
    ((Functor.const (ULift.{0} (Fin 1))).obj (⟨false⟩ : Codiscrete Bool))
    ((Functor.const (ULift.{0} (Fin 1))).obj (⟨true⟩ : Codiscrete Bool))).2
      ⟨(Functor.const _).mapIso ⟨default, default, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩
  refine ⟨t, fun h => ?_⟩
  have h' := functorVertex_injective ((h₁.symm.trans h).trans h₀)
  exact absurd (congrArg Codiscrete.as (Functor.congr_obj h' ⟨0⟩)) (by decide)

/-- The vertex of the edge from `0` to `1` of `{0 < 1}`, among the arrows. -/
noncomputable def zeroOneArrow :
    ((classifyingSegalSpace.obj (nerve (Fin 2))).obj (op fun _ => ⦋1⦌)) _⦋0⦌ :=
  (ClassifyingDiagramSanity.vertexEquiv (nerve (Fin 2)) 1).symm
    (nerve.edgeMk (homOfLE (show (0 : Fin 2) ≤ 1 by decide))).edge

/-- The arrows run from source to target: there is an arrow from `0` to `1` in the classifying
Segal space of `{0 < 1}`. -/
theorem classifyingSegalSpace_arrow_direction :
    ∃ v : ((classifyingSegalSpace.obj (nerve (Fin 2))).obj (op fun _ => ⦋1⦌)) _⦋0⦌,
      (yonedaEquiv (ihomVertexEquiv Δ[0] (nerve (Fin 2))
          (((classifyingSegalSpace.obj (nerve (Fin 2))).map
            (Quiver.Hom.op ((fun _ => SimplexCategory.δ 1) :
              (fun _ : Fin 1 => ⦋0⦌) ⟶ fun _ : Fin 1 => ⦋1⦌))).app _ v).1)).obj 0 = (0 : Fin 2) ∧
        (yonedaEquiv (ihomVertexEquiv Δ[0] (nerve (Fin 2))
          (((classifyingSegalSpace.obj (nerve (Fin 2))).map
            (Quiver.Hom.op ((fun _ => SimplexCategory.δ 0) :
              (fun _ : Fin 1 => ⦋0⦌) ⟶ fun _ : Fin 1 => ⦋1⦌))).app _ v).1)).obj 0 = (1 : Fin 2) := by
  refine ⟨zeroOneArrow, ?_, ?_⟩
  · exact congrArg (fun s : ComposableArrows (Fin 2) 0 => s.obj 0)
      ((ClassifyingDiagramSanity.vertexEquiv_δ (nerve (Fin 2))
        (nerve.edgeMk (homOfLE (show (0 : Fin 2) ≤ 1 by decide))).edge 1).trans
        (nerve.edgeMk (homOfLE (show (0 : Fin 2) ≤ 1 by decide))).src_eq)
  · exact congrArg (fun s : ComposableArrows (Fin 2) 0 => s.obj 0)
      ((ClassifyingDiagramSanity.vertexEquiv_δ (nerve (Fin 2))
        (nerve.edgeMk (homOfLE (show (0 : Fin 2) ≤ 1 by decide))).edge 0).trans
        (nerve.edgeMk (homOfLE (show (0 : Fin 2) ≤ 1 by decide))).tgt_eq)

/-- The classifying Segal space of `{0 < 1}` has an arrow between two different objects. -/
theorem classifyingSegalSpace_arrow_ne :
    ∃ v : ((classifyingSegalSpace.obj (nerve (Fin 2))).obj (op fun _ => ⦋1⦌)) _⦋0⦌,
      ((classifyingSegalSpace.obj (nerve (Fin 2))).map
        (Quiver.Hom.op ((fun _ => SimplexCategory.δ 1) :
          (fun _ : Fin 1 => ⦋0⦌) ⟶ fun _ : Fin 1 => ⦋1⦌))).app _ v ≠
      ((classifyingSegalSpace.obj (nerve (Fin 2))).map
        (Quiver.Hom.op ((fun _ => SimplexCategory.δ 0) :
          (fun _ : Fin 1 => ⦋0⦌) ⟶ fun _ : Fin 1 => ⦋1⦌))).app _ v := by
  obtain ⟨v, h₁, h₀⟩ := classifyingSegalSpace_arrow_direction
  refine ⟨v, fun h => ?_⟩
  rw [h] at h₁
  exact absurd (h₁.symm.trans h₀) (by decide)

section ClassificationDiagram

variable (D : Type u) [SmallCategory D]

/-- The functor of `{0 < ⋯ < k}`, lifted, to itself. -/
def chainDown (k : ℕ) : ULift.{u} (Fin (k + 1)) ⥤ Fin (k + 1) :=
  Monotone.functor (f := ULift.down) fun _ _ h => h

/-- The evaluation of the chains of `k` arrows at their entries. -/
def chainEval (k : ℕ) : ULift.{u} (Fin (k + 1)) × Core (Fin (k + 1) ⥤ D) ⥤ D :=
  (chainDown k).prod (Core.inclusion _) ⋙ evaluationUncurried _ _

/-- The family of the chains of `k` arrows. -/
noncomputable def chainFamily (k : ℕ) : Δ[k] ⊗ nerve (Core (Fin (k + 1) ⥤ D)) ⟶ nerve D :=
  (stdSimplex.isoNerve.{u} k).hom ▷ _ ≫ (HigherCat.nerveProdIso _ _).inv ≫ nerveMap (chainEval D k)

/-- A map out of a Kan complex lands in the core. -/
theorem range_le_core_of_kanComplex {X Y : SSet.{u}} [KanComplex X] (f : X ⟶ Y) :
    Subcomplex.range f ≤ core Y := by
  rintro Δ _ ⟨s, rfl⟩ e
  exact EquivalenceSanity.isInvertibleEdge_of_edge_eq (NatTrans.naturality_apply f e.op s)
    ((EquivalenceSanity.isInvertibleEdge_of_kanComplex (Edge.mk' (X.map e.op s))).map f)

/-- A square of maps gives a square of their lifts to subcomplexes. -/
theorem comp_lift_eq {X X' Y Y' : SSet.{u}} {B : Y.Subcomplex} {B' : Y'.Subcomplex} (f : X ⟶ Y)
    (hf : Subcomplex.range f ≤ B) (f' : X' ⟶ Y') (hf' : Subcomplex.range f' ≤ B') (a : X ⟶ X')
    (b : Y ⟶ Y') (β : (B : SSet.{u}) ⟶ (B' : SSet.{u})) (hβ : β ≫ B'.ι = B.ι ≫ b)
    (h : a ≫ f' = f ≫ b) : a ≫ Subcomplex.lift f' hf' = Subcomplex.lift f hf ≫ β := by
  rw [← cancel_mono B'.ι, Category.assoc, Category.assoc, Subcomplex.lift_ι, hβ,
    Subcomplex.lift_ι_assoc, h]

/-- An isomorphism of chains, as a simplex of the maps out of the simplex. -/
theorem range_chainFamily_le (k : ℕ) :
    Subcomplex.range (MonoidalClosed.curry (chainFamily D k)) ≤
      core ((ihom Δ[k]).obj (nerve D)) :=
  have := kanComplex_nerve_of_groupoid (Core (Fin (k + 1) ⥤ D))
  range_le_core_of_kanComplex _

/-- The families are compatible with restriction of chains. -/
theorem curry_chainFamily_naturality {m n : SimplexCategory} (θ : m ⟶ n) :
    nerveMap (restrictChain D θ).core ≫ MonoidalClosed.curry (chainFamily D m.len) =
      MonoidalClosed.curry (chainFamily D n.len) ≫
        (MonoidalClosed.pre (stdSimplex.{u}.map θ)).app (nerve D) := by
  refine Eq.trans (MonoidalClosed.curry_natural_left _ _).symm
    (Eq.trans (congrArg MonoidalClosed.curry ?_) (MonoidalClosed.curry_pre_app _ _).symm)
  refine NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun p => ?_)
  rfl

/-- The comparison in degree `k`. -/
noncomputable def fromIsoNerveLevel (k : ℕ) :
    (isoNerve D).obj (op ⦋k⦌) ⟶ (classifyingDiagram (nerve D)).obj (op ⦋k⦌) :=
  Subcomplex.lift (MonoidalClosed.curry (chainFamily D k)) (range_chainFamily_le D k)

/-- The comparisons commute with restriction along the maps of simplices. -/
theorem fromIsoNerveLevel_naturality {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) :
    (isoNerve D).map θ.op ≫ fromIsoNerveLevel D m =
      fromIsoNerveLevel D n ≫ (classifyingDiagram (nerve D)).map θ.op := by
  exact comp_lift_eq _ (range_chainFamily_le D n) _ (range_chainFamily_le D m) _ _ _
    (coreMap_ι ((MonoidalClosed.pre (stdSimplex.{u}.map θ)).app (nerve D)))
    (curry_chainFamily_naturality D θ)

/-- The comparison of Rezk's classification diagram with the classifying diagram of the nerve. -/
noncomputable def fromIsoNerve : isoNerve D ⟶ classifyingDiagram (nerve D) where
  app n := fromIsoNerveLevel D n.unop.len
  naturality n m θ := fromIsoNerveLevel_naturality D (m := m.unop.len) (n := n.unop.len) θ.unop

/-- A chain of isomorphisms gives the family of its entries. -/
theorem fromIsoNerve_app_val (k l : ℕ) (A : (nerve (Core (Fin (k + 1) ⥤ D))) _⦋l⦌) :
    (((fromIsoNerve D).app (op ⦋k⦌)).app (op ⦋l⦌) A).1 =
      mapSimplex (Δ[k] ◁ yonedaEquiv.symm A ≫ chainFamily D k) := by
  show (MonoidalClosed.curry (chainFamily D k)).app _ A = _
  rw [mapSimplex, MonoidalClosed.curry_natural_left, yonedaEquiv_comp, Equiv.apply_symm_apply]

/-- The functor on pairs of entries of a map on the product of two simplices. -/
noncomputable def pairFunctor {k l : ℕ} (G : Δ[k] ⊗ Δ[l] ⟶ nerve D) :
    ULift.{u} (Fin (k + 1)) × ULift.{u} (Fin (l + 1)) ⥤ D :=
  functorOfNerveMap ((HigherCat.nerveProdIso _ _).hom ≫
    ((stdSimplex.isoNerve.{u} k).inv ⊗ₘ (stdSimplex.isoNerve.{u} l).inv) ≫ G)

/-- The map is that of its functor. -/
theorem eq_pairFunctor {k l : ℕ} (G : Δ[k] ⊗ Δ[l] ⟶ nerve D) :
    G = ((stdSimplex.isoNerve.{u} k).hom ⊗ₘ (stdSimplex.isoNerve.{u} l).hom) ≫
      (HigherCat.nerveProdIso _ _).inv ≫ nerveMap (pairFunctor D G) := by
  rw [pairFunctor, nerveMap_functorOfNerveMap]
  simp only [Iso.inv_hom_id_assoc, tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id,
    MonoidalCategory.id_tensorHom_id, Category.id_comp]

/-- A chain of isomorphisms of chains, as a functor on pairs of entries. -/
def pairEval {k l : ℕ} (A : Fin (l + 1) ⥤ Core (Fin (k + 1) ⥤ D)) :
    ULift.{u} (Fin (k + 1)) × ULift.{u} (Fin (l + 1)) ⥤ D :=
  (𝟭 _).prod (chainDown.{u} l ⋙ A) ⋙ chainEval D k

/-- A functor on pairs of entries, as a chain of chains. -/
def chainsOfPairs {k l : ℕ} (H : ULift.{u} (Fin (k + 1)) × ULift.{u} (Fin (l + 1)) ⥤ D) :
    Fin (l + 1) ⥤ Fin (k + 1) ⥤ D :=
  Functor.curry.obj (CategoryTheory.Prod.swap _ _ ⋙
    (Monotone.functor (f := ULift.up.{u}) fun _ _ h => h).prod
      (Monotone.functor (f := ULift.up.{u}) fun _ _ h => h) ⋙ H)

/-- A chain of isomorphisms of chains is recovered from its functor on pairs. -/
theorem chainsOfPairs_pairEval {k l : ℕ} (A : Fin (l + 1) ⥤ Core (Fin (k + 1) ⥤ D)) :
    chainsOfPairs D (pairEval D A) = A ⋙ Core.inclusion _ := by
  refine CategoryTheory.Functor.ext (fun j => CategoryTheory.Functor.ext (fun i => rfl) ?_) ?_
  · intro i i' f
    simp [chainsOfPairs, pairEval, chainEval, chainDown]
    exact (Category.comp_id _).trans ((Category.id_comp _).trans (Category.comp_id _)).symm
  · intro j j' g
    ext i
    simp [chainsOfPairs, pairEval, chainEval, chainDown]
    erw [NatTrans.comp_app, eqToHom_app, eqToHom_app]
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The family of a chain of isomorphisms, as a functor on pairs of entries. -/
theorem whiskerLeft_comp_chainFamily {k l : ℕ} (A : Fin (l + 1) ⥤ Core (Fin (k + 1) ⥤ D)) :
    Δ[k] ◁ yonedaEquiv.symm (show (nerve (Core (Fin (k + 1) ⥤ D))) _⦋l⦌ from A) ≫
        chainFamily D k =
      ((stdSimplex.isoNerve.{u} k).hom ⊗ₘ (stdSimplex.isoNerve.{u} l).hom) ≫
        (HigherCat.nerveProdIso _ _).inv ≫ nerveMap (pairEval D A) := by
  refine NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun p => ?_)
  rfl

/-- The comparison is bijective on every simplex. -/
theorem bijective_fromIsoNerve (k l : ℕ) :
    Function.Bijective (((fromIsoNerve D).app (op ⦋k⦌)).app (op ⦋l⦌)) := by
  constructor
  · intro A B h
    let A' : Fin (l + 1) ⥤ Core (Fin (k + 1) ⥤ D) := A
    let B' : Fin (l + 1) ⥤ Core (Fin (k + 1) ⥤ D) := B
    have h' := mapSimplex_injective ((fromIsoNerve_app_val D k l A).symm.trans
        ((congrArg Subtype.val h).trans (fromIsoNerve_app_val D k l B)))
    have h₂ := ((whiskerLeft_comp_chainFamily D A').symm.trans h').trans
      (whiskerLeft_comp_chainFamily D B')
    rw [cancel_epi, cancel_epi] at h₂
    have hF : pairEval D A' = pairEval D B' := congrArg Cat.Hom.toFunctor
      (nerveFunctor.map_injective (show nerveFunctor.map (pairEval D A').toCatHom =
        nerveFunctor.map (pairEval D B').toCatHom from h₂))
    have h₁ : A' ⋙ Core.inclusion _ = B' ⋙ Core.inclusion _ := by
      rw [← chainsOfPairs_pairEval, hF, chainsOfPairs_pairEval]
    show A' = B'
    refine CategoryTheory.Functor.ext
      (fun j => congrArg Core.mk (Functor.congr_obj h₁ j)) fun j j' g => ?_
    apply (Core.inclusion (Fin (k + 1) ⥤ D)).map_injective
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, eqToHom_map, eqToHom_map]
    exact Functor.congr_hom h₁ g
  · intro s
    obtain ⟨G, hG⟩ := mapSimplex_surjective s.1
    have hiso := (ClassifyingDiagramSanity.exists_simplex_obj_nerve_iff G).1 ⟨s, hG.symm⟩
    let H := pairFunctor D G
    have hR : ∀ {j j' : Fin (l + 1)} (g : j ⟶ j'), IsIso ((chainsOfPairs D H).map g) := by
      intro j j' g
      have : ∀ i, IsIso (((chainsOfPairs D H).map g).app i) := fun i => by
        let e : ⦋1⦌ ⟶ ⦋l⦌ := SimplexCategory.mkHom ⟨![j, j'], Fin.monotone_iff_le_succ.2 fun a => by
          fin_cases a
          exact leOfHom g⟩
        have h := hiso (stdSimplex.obj₀Equiv.symm i) e
        rw [eq_pairFunctor D G] at h
        simp only [nerve.homEquiv, Equiv.coe_fn_mk, isIso_comp_left_iff, isIso_comp_right_iff] at h
        refine (congrArg (fun φ => IsIso φ) ?_).mp h
        exact congrArg H.map (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))
      exact NatIso.isIso_of_isIso_app _
    let A : Fin (l + 1) ⥤ Core (Fin (k + 1) ⥤ D) :=
      { obj := fun j => Core.mk ((chainsOfPairs D H).obj j)
        map := fun g => CoreHom.mk (@asIso _ _ _ _ _ (hR g))
        map_id := fun j => by ext : 2; simp
        map_comp := fun f g => by ext : 2; simp }
    have hA : pairEval D A = H := by
      refine CategoryTheory.Functor.ext (fun x => rfl) fun x y f => ?_
      simp [pairEval, chainEval, chainDown, A, chainsOfPairs]
      refine (H.map_comp _ _).symm.trans ((congrArg H.map (show _ = f from
        Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))).trans ?_)
      exact ((Category.id_comp _).trans (Category.comp_id _)).symm
    refine ⟨A, Subtype.ext ((fromIsoNerve_app_val D k l A).trans
      ((congrArg mapSimplex ?_).trans hG))⟩
    refine (whiskerLeft_comp_chainFamily D A).trans ?_
    rw [hA]
    exact (eq_pairFunctor D G).symm

/-- The classifying diagram of the nerve of a category is its classification diagram. -/
theorem classifyingDiagram_nerve_iso_isoNerve :
    Nonempty (classifyingDiagram (nerve D) ≅ isoNerve D) := by
  have : ∀ n, IsIso ((fromIsoNerve D).app n) := by
    rintro ⟨⟨k⟩⟩
    have : ∀ l, IsIso (((fromIsoNerve D).app (op ⦋k⦌)).app l) := by
      rintro ⟨⟨l⟩⟩
      exact (isIso_iff_bijective _).2 (bijective_fromIsoNerve D k l)
    exact NatIso.isIso_of_isIso_app _
  have : IsIso (fromIsoNerve D) := NatIso.isIso_of_isIso_app _
  exact ⟨(asIso (fromIsoNerve D)).symm⟩

/-- The classifying Segal space of a category is a complete Segal space. -/
theorem classifyingSegalSpace_nerve_isCompleteNFoldSegal :
    IsCompleteNFoldSegal (classifyingSegalSpace.obj (nerve D)) := by
  obtain ⟨e⟩ := classifyingDiagram_nerve_iso_isoNerve D
  exact ((NUpleSimplicialSpace.isCompleteNFoldSegal_ofSimplicial_iff (isoNerve D)).2
    (isCompleteSegalSpace_isoNerve D)).of_iso ((NUpleSimplicialSpace.ofSimplicial).mapIso e.symm)

end ClassificationDiagram

/-- The spaces of the classifying Segal space of a quasicategory are Kan complexes. -/
theorem classifyingSegalSpace_kanComplex (X : SSet.{u}) [Quasicategory X]
    (K : (Fin 1 → SimplexCategory)ᵒᵖ) : KanComplex ((classifyingSegalSpace.obj X).obj K) :=
  FurtherTheory.kanComplex_classifyingSegalSpace X K

/-- The classifying Segal space of a product is the product, level by level. -/
theorem classifyingSegalSpace_product {ι : Type} (X : ι → SSet.{u})
    (K : (Fin 1 → SimplexCategory)ᵒᵖ) :
    IsIso (Limits.Pi.lift fun i =>
      (classifyingSegalSpace.map (Limits.Pi.π X i)).app K) :=
  FurtherTheory.isIso_piComparison_classifyingSegalSpace X K

/-- An equivalence of quasicategories gives a levelwise weak equivalence. -/
theorem classifyingSegalSpace_map_equivalence {X Y : SSet.{u}} {φ : X ⟶ Y} (hφ : IsEquivalence φ)
    (K : (Fin 1 → SimplexCategory)ᵒᵖ) :
    HigherCat.IsWeakEquivalence ((classifyingSegalSpace.map φ).app K) :=
  FurtherTheory.isWeakEquivalence_classifyingSegalSpace_map hφ K


/-! ### The fibration of elements of a functor -/

variable (G : FinPtd.{u} ⥤ Type u)

/-- The fibration of elements of `G`. -/
abbrev proj : nerve G.Elements ⟶ NFin.{u} :=
  nerveMap (CategoryOfElements.π G)

/-- The functor on the pointed maps out of `⟨m⟩` that takes `g` to the image of `a` under `g`. -/
def elementFunctor (m : SegalGamma) (a : G.obj (FinPtd.ofGamma.{u}.obj m)) :
    Under (FinPtd.ofGamma.{u}.obj m) ⥤ G.Elements where
  obj g := ⟨g.right, G.map g.hom a⟩
  map {g g'} φ := ⟨φ.right, by
    change G.map φ.right (G.map g.hom a) = G.map g'.hom a
    rw [← Functor.map_comp_apply, Under.w]⟩
  map_id g := CategoryOfElements.ext _ _ _ rfl
  map_comp φ ψ := CategoryOfElements.ext _ _ _ rfl

/-- The coCartesian section of the images of an element. -/
noncomputable def elementSection (m : SegalGamma) (a : G.obj (FinPtd.ofGamma.{u}.obj m)) :
    ((gammaSections (proj G)).obj m) _⦋0⦌ :=
  ⟨(homVertexEquiv _ _ (nerveMap (elementFunctor G m a)), PUnit.unit),
    (CoCartesianSectionsSanity.vertex_mem_coCartesianSections_iff _ _ _ _).2
      ⟨by rw [gammaUnderTarget, lift_fst_assoc, Category.id_comp]; rfl,
        fun _ => isCoCartesianEdge_nerveMap_π G _⟩⟩

/-- The object of the `Γ`-object at `⟨m⟩` given by an element. -/
noncomputable def elementObj (m : SegalGamma) (a : G.obj (FinPtd.ofGamma.{u}.obj m)) :
    ((gammaClassifyingDiagram (proj G)).obj m).Obj :=
  (ClassifyingDiagramSanity.vertexEquiv ((gammaSections (proj G)).obj m) 0).symm
    (elementSection G m a)

/-- A pointed map sends the section of an element to the section of its image. -/
theorem map_elementSection {m m' : SegalGamma} (f : m ⟶ m')
    (a : G.obj (FinPtd.ofGamma.{u}.obj m)) :
    ((gammaSections (proj G)).map f).app _ (elementSection G m a) =
      elementSection G m' (G.map (FinPtd.ofGamma.{u}.map f) a) := by
  apply Subtype.ext
  refine Prod.ext ?_ rfl
  refine (homVertexEquiv (gammaUnder.{u}.obj (op m')) (nerve G.Elements)).symm.injective ?_
  refine (homVertexEquiv_symm_pre_app (X := nerve G.Elements) (gammaUnder.{u}.map f.op)
    (homVertexEquiv (gammaUnder.{u}.obj (op m)) (nerve G.Elements)
      (nerveMap (elementFunctor G m a)))).trans ?_
  refine (congrArg (fun x => gammaUnder.{u}.map f.op ≫ x)
    ((homVertexEquiv (gammaUnder.{u}.obj (op m)) (nerve G.Elements)).symm_apply_apply
      (nerveMap (elementFunctor G m a)))).trans
    (Eq.trans ?_ ((homVertexEquiv (gammaUnder.{u}.obj (op m')) (nerve G.Elements)).symm_apply_apply
      (nerveMap (elementFunctor G m' (G.map (FinPtd.ofGamma.{u}.map f) a)))).symm)
  have h : Under.map (FinPtd.ofGamma.{u}.map f) ⋙ elementFunctor G m a =
      elementFunctor G m' (G.map (FinPtd.ofGamma.{u}.map f) a) := by
    apply CategoryTheory.Functor.ext
    · intro g g' φ
      apply CategoryOfElements.ext
      rw [CategoryOfElements.comp_val, CategoryOfElements.comp_val, elements_eqToHom_val,
        elements_eqToHom_val]
      exact ((Category.id_comp _).trans (Category.comp_id _)).symm
    · exact fun g => congrArg (Sigma.mk g.right)
        (Functor.map_comp_apply G (FinPtd.ofGamma.{u}.map f) g.hom a)
  exact congrArg nerveMap h

/-- A pointed map sends the object of an element to the object of its image. -/
theorem map_elementObj {m m' : SegalGamma} (f : m ⟶ m')
    (a : G.obj (FinPtd.ofGamma.{u}.obj m)) :
    (((gammaClassifyingDiagram (proj G)).map f).app (op (zeroIndex 1))).app _ (elementObj G m a) =
      elementObj G m' (G.map (FinPtd.ofGamma.{u}.map f) a) := by
  apply (ClassifyingDiagramSanity.vertexEquiv ((gammaSections (proj G)).obj m') 0).injective
  refine (vertexEquiv_classifyingDiagramMap _ 0 _).trans ?_
  refine (congrArg (((gammaSections (proj G)).map f).app (op ⦋0⦌))
    (Equiv.apply_symm_apply _ (elementSection G m a))).trans ?_
  exact (map_elementSection G f a).trans (Equiv.apply_symm_apply _ _).symm

/-- The comparison at `⟨1⟩` sends the object of an element to the element in the fibre over
`⟨1⟩`. -/
theorem toUnderlying_elementObj (a : G.obj (FinPtd.of 1)) :
    (ClassifyingDiagramSanity.vertexEquiv (underlying (proj G) : SSet.{u}) 0
      (((gammaClassifyingDiagram.toUnderlying (proj G)).app (op (zeroIndex 1))).app _
        (elementObj G ((1 : ℕ) : SegalGamma) a))).1 =
      nerveEquiv.symm (G.elementsMk (FinPtd.of 1) a) := by
  refine (congrArg Subtype.val
    (vertexEquiv_classifyingDiagramMap (gammaSections.toUnderlying (proj G)) 0 _)).trans ?_
  refine (congrArg (fun x => ((gammaSections.toUnderlying (proj G)).app (op ⦋0⦌) x).1)
    (Equiv.apply_symm_apply _ (elementSection G _ a))).trans ?_
  refine (CoCartesianSectionsSanity.coCartesianSectionsEval_vertex _ _ _ _).trans ?_
  erw [Equiv.symm_apply_apply]
  exact ComposableArrows.ext₀ (congrArg (Sigma.mk _) (Functor.map_id_apply G _ a))

/-- Different elements give different objects at `⟨1⟩`. -/
theorem elementObj_injective :
    Function.Injective (elementObj G ((1 : ℕ) : SegalGamma)) := by
  intro a b h
  have h' := congrArg (fun v => (ClassifyingDiagramSanity.vertexEquiv
    (underlying (proj G) : SSet.{u}) 0
      (((gammaClassifyingDiagram.toUnderlying (proj G)).app (op (zeroIndex 1))).app _ v)).1) h
  have h' := ((toUnderlying_elementObj G a).symm.trans h').trans (toUnderlying_elementObj G b)
  exact eq_of_heq (Sigma.mk.inj (congrArg (fun s : ComposableArrows G.Elements 0 => s.obj 0) h')).2

/-- A pointed map out of `⟨m⟩`, as a vertex. -/
abbrev underVertex (m : SegalGamma) (g : Under (FinPtd.ofGamma.{u}.obj m)) :
    (gammaUnder.{u}.obj (op m)) _⦋0⦌ :=
  nerveEquiv.symm g

/-- A map over the targets is the family of the images of its value at the identity. -/
theorem eq_of_over_of_initial (m : SegalGamma) (a : G.obj (FinPtd.ofGamma.{u}.obj m))
    (S : gammaUnder.{u}.obj (op m) ⟶ nerve G.Elements) (h : S ≫ proj G = gammaUnderForget m)
    (h₀ : (S.app (op ⦋0⦌) (underVertex m (Under.mk (𝟙 _)))).obj 0 =
      G.elementsMk (FinPtd.ofGamma.{u}.obj m) a) :
    S = nerveMap (elementFunctor G m a) := by
  have hproj : ∀ (k : ℕ) (τ : (gammaUnder.{u}.obj (op m)) _⦋k⦌),
      (S.app _ τ) ⋙ CategoryOfElements.π G =
        ((nerveMap (elementFunctor G m a)).app _ τ) ⋙ CategoryOfElements.π G := fun k τ =>
    congrArg (fun φ : gammaUnder.{u}.obj (op m) ⟶ NFin.{u} => φ.app _ τ) h
  have hvertex : ∀ g : Under (FinPtd.ofGamma.{u}.obj m),
      (S.app (op ⦋0⦌) (underVertex m g)).obj 0 = (elementFunctor G m a).obj g := by
    intro g
    let e : (gammaUnder.{u}.obj (op m)) _⦋1⦌ :=
      ComposableArrows.mk₁ (Under.homMk g.hom (Category.id_comp _) : Under.mk (𝟙 _) ⟶ g)
    have hδ : ∀ (i : Fin 2) (x : Under (FinPtd.ofGamma.{u}.obj m)),
        (gammaUnder.{u}.obj (op m)).δ i e = underVertex m x →
        (S.app (op ⦋1⦌) e).obj (i.succAbove 0) = (S.app (op ⦋0⦌) (underVertex m x)).obj 0 := by
      intro i x hx
      rw [← hx]
      exact (congrArg (fun s : ComposableArrows G.Elements 0 => s.obj 0)
        (δ_naturality_apply S i e)).symm
    have he : S.app (op ⦋1⦌) e = (nerveMap (elementFunctor G m a)).app (op ⦋1⦌) e := by
      refine elements_simplex_ext G _ _ (hproj 1 e) ?_
      refine ((hδ 1 _ (ComposableArrows.ext₀ rfl)).trans h₀).trans ?_
      exact congrArg (Sigma.mk _) (Functor.map_id_apply G _ a).symm
    exact (hδ 0 g (ComposableArrows.ext₀ rfl)).symm.trans
      (congrArg (fun s : ComposableArrows G.Elements 1 => s.obj 1) he)
  ext ⟨k⟩ τ
  induction k using SimplexCategory.rec with
  | _ k =>
    refine elements_simplex_ext G _ _ (hproj k τ) ?_
    refine Eq.trans ?_ (hvertex (τ.obj 0))
    have hn := NatTrans.naturality_apply S (SimplexCategory.const ⦋0⦌ ⦋k⦌ 0).op τ
    refine Eq.trans ?_ ((congrArg (fun s : ComposableArrows G.Elements 0 => s.obj 0)
      hn).symm.trans ?_)
    · rfl
    · exact congrArg (fun x => (S.app _ x).obj 0) (ComposableArrows.ext₀ rfl)

/-- Every object at `⟨m⟩` is the object of an element. -/
theorem elementObj_surjective (m : SegalGamma) :
    Function.Surjective (elementObj G m) := by
  intro v
  obtain ⟨w, rfl⟩ := (ClassifyingDiagramSanity.vertexEquiv
    ((gammaSections (proj G)).obj m) 0).symm.surjective v
  obtain ⟨⟨s, t⟩, hw⟩ := w
  obtain ⟨S, rfl⟩ := (homVertexEquiv _ _).surjective s
  have h : S ≫ proj G = gammaUnderForget m := by
    have h' := ((CoCartesianSectionsSanity.vertex_mem_coCartesianSections_iff _ _ _ _).1 hw).1
    rwa [gammaUnderTarget, lift_fst_assoc, Category.id_comp] at h'
  let g₀ : (gammaUnder.{u}.obj (op m)) _⦋0⦌ := nerveEquiv.symm (Under.mk (𝟙 _))
  have h₀ : ((S.app _ g₀).obj 0).1 = FinPtd.ofGamma.{u}.obj m :=
    congrArg (fun s : ComposableArrows FinPtd.{u} 0 => s.obj 0)
      (congrArg (fun φ : gammaUnder.{u}.obj (op m) ⟶ NFin.{u} => φ.app _ g₀) h)
  generalize hb : (S.app _ g₀).obj 0 = b at h₀
  obtain ⟨c, a⟩ := b
  obtain rfl : c = FinPtd.ofGamma.{u}.obj m := h₀
  refine ⟨a, congrArg (ClassifyingDiagramSanity.vertexEquiv
    ((gammaSections (proj G)).obj m) 0).symm (Subtype.ext (Prod.ext ?_ rfl))⟩
  refine congrArg (homVertexEquiv _ _) (eq_of_over_of_initial G m a S h ?_).symm
  exact hb

/-- The objects at `⟨m⟩` are the elements of `G ⟨m⟩`. -/
theorem obj_equiv (G : FinPtd.{0} ⥤ Type) (m : ℕ) :
    Nonempty (((gammaClassifyingDiagram (C := nerve G.Elements)
      (nerveMap (CategoryOfElements.π G))).obj (m : SegalGamma)).Obj ≃ G.obj (FinPtd.of m)) := by
  refine ⟨(Equiv.ofBijective (elementObj G (m : SegalGamma))
    ⟨fun a b h => ?_, elementObj_surjective G m⟩).symm⟩
  have h' := (ClassifyingDiagramSanity.vertexEquiv ((gammaSections (proj G)).obj m) 0).symm.injective h
  have h'' := congrArg (fun w : ((gammaSections (proj G)).obj (m : SegalGamma)) _⦋0⦌ =>
    ((((homVertexEquiv _ _).symm w.1.1).app (op ⦋0⦌) (underVertex m (Under.mk (𝟙 _)))).obj 0)) h'
  have hval : ∀ c, ((((homVertexEquiv (gammaUnder.{0}.obj (op (m : SegalGamma)))
      (nerve G.Elements)).symm (elementSection G (m : SegalGamma) c).1.1).app (op ⦋0⦌)
        (underVertex (m : SegalGamma) (Under.mk (𝟙 _)))).obj 0) =
      G.elementsMk (FinPtd.of m) (G.map (𝟙 _) c) := fun c =>
    congrArg (fun φ : gammaUnder.{0}.obj (op (m : SegalGamma)) ⟶ nerve G.Elements =>
        (φ.app (op ⦋0⦌) (underVertex (m : SegalGamma) (Under.mk (𝟙 _)))).obj 0)
      ((homVertexEquiv _ _).symm_apply_apply (nerveMap (elementFunctor G (m : SegalGamma) c)))
  exact (Functor.map_id_apply G _ a).symm.trans
    ((eq_of_heq (Sigma.mk.inj ((hval a).symm.trans (h''.trans (hval b)))).2).trans
      (Functor.map_id_apply G _ b))

/-- Every element of `G ⟨1⟩` is the value under the comparison of an object at `⟨1⟩`. -/
theorem toUnderlying_surjective (G : FinPtd.{0} ⥤ Type) (a : G.obj (FinPtd.of 1)) :
    ∃ v : ((gammaClassifyingDiagram (C := nerve G.Elements)
        (nerveMap (CategoryOfElements.π G))).obj ((1 : ℕ) : SegalGamma)).Obj,
      (yonedaEquiv (ihomVertexEquiv Δ[0]
        (underlying (C := nerve G.Elements) (nerveMap (CategoryOfElements.π G)) : SSet.{0})
        (((gammaClassifyingDiagram.toUnderlying (C := nerve G.Elements)
          (nerveMap (CategoryOfElements.π G))).app (op (zeroIndex 1))).app _ v).1)).1 =
        nerveEquiv.symm (G.elementsMk (FinPtd.of 1) a) :=
  ⟨elementObj G _ a, toUnderlying_elementObj G a⟩

/-! ### Multiplication in a commutative monoid -/

/-- The pointed map `⟨2⟩ ⟶ ⟨1⟩` that keeps every point other than the base point. -/
def foldTwo : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ) :=
  InducedCategory.homMk
    { toFun := fun j => (if j.val = 0 then 0 else 1 : Fin _)
      map_point := if_pos rfl }

/-- For the monoid of natural numbers the fold map sends the object of `(2, 3)` to the object
of `6`, and this is not the object of the unit. -/
theorem fold_two_three :
    (((gammaClassifyingDiagram (proj (SymmetricMonoidalSanity.monoidFunctor ℕ))).map
          foldTwo).app (op (zeroIndex 1))).app _
        (elementObj (SymmetricMonoidalSanity.monoidFunctor ℕ) _ ![2, 3]) =
      elementObj (SymmetricMonoidalSanity.monoidFunctor ℕ) ((1 : ℕ) : SegalGamma) (fun _ => 6) ∧
    elementObj (SymmetricMonoidalSanity.monoidFunctor ℕ) ((1 : ℕ) : SegalGamma) (fun _ => 6) ≠
      elementObj (SymmetricMonoidalSanity.monoidFunctor ℕ) ((1 : ℕ) : SegalGamma) (fun _ => 1) := by
  refine ⟨(map_elementObj _ foldTwo _).trans (congrArg _ ?_), fun h => ?_⟩
  · have hf : FinPtd.ofGamma.{0}.map foldTwo = FinPtd.fold 2 := by
      funext i
      fin_cases i <;> rfl
    funext j
    rw [hf]
    exact SymmetricMonoidalSanity.monoidFunctor_map_fold_two ℕ ![2, 3] j
  · exact absurd (congrFun (elementObj_injective _ h) (⟨0, Nat.one_pos⟩ : Fin 1)) (show ¬ (6 : ℕ) = 1 by decide)

/-! ### Symmetric monoidal infinity-categories -/

/-- For a symmetric monoidal infinity-category the Segal maps of the `Γ`-object, in particular
the one from the value at `⟨0⟩` to a point, are levelwise weak equivalences. -/
theorem gamma_segal {C : SSet.{u}} (q : C ⟶ NFin.{u}) [hq : InfinityCat.IsSymmetricMonoidal q]
    (m : ℕ) (k : (Fin 1 → SimplexCategory)ᵒᵖ) :
    HigherCat.IsWeakEquivalence (Limits.Pi.lift fun β : Fin m =>
      ((gammaClassifyingDiagram q).map (SegalGamma.segalMorphism m β)).app k) :=
  FurtherTheory.isWeakEquivalence_segal_gammaClassifyingDiagram hq m k

/-- For a coCartesian fibration the spaces of the values are Kan complexes. -/
theorem kanComplex_values {C : SSet.{u}} (q : C ⟶ NFin.{u}) (hq : IsCoCartesianFibration q)
    (m : SegalGamma) (K : (Fin 1 → SimplexCategory)ᵒᵖ) :
    KanComplex (((gammaClassifyingDiagram q).obj m).obj K) :=
  FurtherTheory.kanComplex_gammaClassifyingDiagram hq m K

/-- The value at `⟨0⟩` of a symmetric monoidal infinity-category is a point. -/
theorem point_zero {C : SSet.{u}} (q : C ⟶ NFin.{u}) [hq : IsSymmetricMonoidal q]
    (K : (Fin 1 → SimplexCategory)ᵒᵖ) :
    HigherCat.IsWeakEquivalence
      (toUnit (((gammaClassifyingDiagram q).obj ((0 : ℕ) : SegalGamma)).obj K)) := by
  let P : SSet.{u} := ∏ᶜ fun _ : Fin 0 =>
    ((gammaClassifyingDiagram q).obj ((1 : ℕ) : SegalGamma)).obj K
  have : IsIso (toUnit P) := ⟨Limits.Pi.lift fun i => i.elim0,
    Limits.Pi.hom_ext _ _ fun i => i.elim0, toUnit_unique _ _⟩
  have h := (FurtherTheory.isWeakEquivalence_segal_gammaClassifyingDiagram hq 0 K).comp
    (HigherCat.isWeakEquivalence_of_isIso (toUnit P))
  rwa [show _ ≫ toUnit P = toUnit _ from toUnit_unique _ _] at h

/-- For a coCartesian fibration the value at `⟨1⟩` is the classifying Segal space of the fibre, up
to levelwise weak equivalence, by evaluation at the identity. -/
theorem gamma_toUnderlying_isWeakEquivalence {C : SSet.{u}} (q : C ⟶ NFin.{u})
    (hq : IsCoCartesianFibration q) (K : (Fin 1 → SimplexCategory)ᵒᵖ) :
    HigherCat.IsWeakEquivalence ((gammaClassifyingDiagram.toUnderlying q).app K) :=
  FurtherTheory.isWeakEquivalence_toUnderlying hq K

/-- For a coCartesian fibration evaluation at the identity is a trivial fibration from the
sections over the pointed maps out of `⟨m⟩` to the fibre over `⟨m⟩`. -/
theorem gammaSections_eval_trivialFibration {C : SSet.{u}} {q : C ⟶ NFin.{u}}
    (hq : IsCoCartesianFibration q) (m : SegalGamma) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (FurtherTheory.gammaSectionsEval q m) :=
  FurtherTheory.rlp_gammaSectionsEval hq m

/-- The value at the identity of `⟨m⟩` of the section of an object, on every simplex of the space
of objects. -/
noncomputable def objectValue {C : SSet.{u}} (q : C ⟶ NFin.{u}) (m : SegalGamma) :
    ((gammaClassifyingDiagram q).obj m).obj (op (zeroIndex 1)) ⟶ C :=
  (core ((ihom (Δ[0] : SSet.{u})).obj ((gammaSections q).obj m))).ι ≫
    evAt unitToPoint.{u} ((gammaSections q).obj m) ≫
      coCartesianSectionsEval q (gammaUnderTarget m) (FurtherTheory.identityArrow m)

/-- A composite that ends over a point lies over that point. -/
theorem comp₃_eq_const {X Y Z W B : SSet.{u}} (a : X ⟶ Y) (b : Y ⟶ Z) (e : Z ⟶ W) (q : W ⟶ B)
    (x : B _⦋0⦌) (h : e ≫ q = SSet.const x) : (a ≫ b ≫ e) ≫ q = SSet.const x := by
  rw [Category.assoc, Category.assoc, h, SSet.comp_const, SSet.comp_const]

/-- The value at the identity lies over `⟨m⟩`. -/
theorem objectValue_comp {C : SSet.{u}} (q : C ⟶ NFin.{u}) (m : SegalGamma) :
    objectValue q m ≫ q = SSet.const (NFin.pt.{u} m) :=
  comp₃_eq_const _ _ _ q _ (FurtherTheory.eval_identityArrow_comp q m)

/-- On objects the value is the evaluation of the section. -/
theorem objectValue_app {C : SSet.{u}} (q : C ⟶ NFin.{u}) (m : SegalGamma)
    (v : ((gammaClassifyingDiagram q).obj m).Obj) :
    (objectValue q m).app (op ⦋0⦌) v =
      (coCartesianSectionsEval q (gammaUnderTarget m) (FurtherTheory.identityArrow m)).app (op ⦋0⦌)
        (ClassifyingDiagramSanity.vertexEquiv ((gammaSections q).obj m) 0 v) :=
  (congrArg ((coCartesianSectionsEval q (gammaUnderTarget m)
    (FurtherTheory.identityArrow m)).app (op ⦋0⦌))
      (ClassifyingDiagramSanity.vertexEquiv_zero ((gammaSections q).obj m) v)).symm

/-- For the elements of a functor the value of the object of an element is the element. -/
theorem objectValue_elementObj (m : SegalGamma) (a : G.obj (FinPtd.ofGamma.{u}.obj m)) :
    (objectValue (proj G) m).app (op ⦋0⦌) (elementObj G m a) =
      nerveEquiv.symm (G.elementsMk _ a) := by
  refine (objectValue_app (proj G) m (elementObj G m a)).trans ?_
  refine (congrArg ((coCartesianSectionsEval (proj G) (gammaUnderTarget m)
    (FurtherTheory.identityArrow m)).app (op ⦋0⦌))
      (Equiv.apply_symm_apply _ (elementSection G m a))).trans ?_
  refine (CoCartesianSectionsSanity.coCartesianSectionsEval_vertex _ _ _ _).trans ?_
  erw [Equiv.symm_apply_apply]
  exact ComposableArrows.ext₀ (congrArg (Sigma.mk _) (Functor.map_id_apply G _ a))

/-- A map to the elements of a functor over a point takes the same value at the ends of an
edge. -/
theorem app_eq_of_edge {L : SSet.{u}} (φ : L ⟶ nerve G.Elements) (x : NFin.{u} _⦋0⦌)
    (h : φ ≫ proj G = SSet.const x) {a b : L _⦋0⦌} (E : L.Edge a b) :
    φ.app (op ⦋0⦌) a = φ.app (op ⦋0⦌) b := by
  have hδ : ∀ i : Fin 2, φ.app (op ⦋0⦌) (L.δ i E.edge) =
      (nerve G.Elements).δ i (φ.app (op ⦋1⦌) E.edge) := fun i => δ_naturality_apply φ i E.edge
  have hp : ∀ (j : ℕ) (y : L _⦋j⦌), (φ.app (op ⦋j⦌) y) ⋙ CategoryOfElements.π G =
      NFin.{u}.map (SimplexCategory.const ⦋j⦌ ⦋0⦌ 0).op x := fun j y =>
    ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋j⦌)) y
  have he : φ.app (op ⦋1⦌) E.edge =
      φ.app (op ⦋1⦌) (L.σ 0 (L.δ 1 E.edge)) := by
    refine elements_simplex_ext G _ _ ((hp 1 _).trans (hp 1 _).symm) ?_
    exact ((congrArg (fun s : ComposableArrows G.Elements 1 => s.obj 0)
      (σ_naturality_apply φ 0 (L.δ 1 E.edge))).trans
        (congrArg (fun s : ComposableArrows G.Elements 0 => s.obj 0) (hδ 1))).symm
  refine ((congrArg (φ.app (op ⦋0⦌)) E.src_eq).symm.trans ?_).trans
    (congrArg (φ.app (op ⦋0⦌)) E.tgt_eq)
  rw [hδ 0, he, ← δ_naturality_apply]
  exact congrArg (φ.app (op ⦋0⦌))
    (δ_comp_σ_self_apply (S := L) (i := (0 : Fin 1)) (L.δ 1 E.edge)).symm

/-- The constant functor with two values. -/
abbrev twoValues : FinPtd.{0} ⥤ Type :=
  (Functor.const FinPtd.{0}).obj Bool

/-- The elements of the constant functor with two values give a `Γ`-object that is not symmetric
monoidal: at `⟨0⟩` it has two objects in different components. -/
theorem gamma_twoValues_not_isSymmetricMonoidal :
    ¬ HigherCat.IsSymmetricMonoidal (gammaClassifyingDiagram (proj twoValues)) := by
  intro h
  let L := ((gammaClassifyingDiagram (proj twoValues)).obj ((0 : ℕ) : SegalGamma)).obj
    (op (zeroIndex 1))
  let val : L _⦋0⦌ → twoValues.Elements := fun v =>
    nerveEquiv ((objectValue (proj twoValues) _).app (op ⦋0⦌) v)
  have hval : ∀ ⦃a b : L _⦋0⦌⦄, L.Edge a b → val a = val b := fun a b E =>
    congrArg nerveEquiv (app_eq_of_edge twoValues (objectValue (proj twoValues) _) _
      (objectValue_comp _ _) E)
  have hsub : Subsingleton ((∏ᶜ fun _ : Fin 0 =>
      ((gammaClassifyingDiagram (proj twoValues)).obj ((1 : ℕ) : SegalGamma)).obj
        (op (zeroIndex 1))) _⦋0⦌) :=
    ⟨fun a b => pi_obj_ext _ _ _ fun i => i.elim0⟩
  have hπ := (h.2 0 (op (zeroIndex 1))).bijective_mapπ₀.1
  have key : ∀ v w : L _⦋0⦌, SSet.π₀.mk v = SSet.π₀.mk w := fun v w =>
    hπ (congrArg SSet.π₀.mk (hsub.allEq _ _))
  have h' := congrArg (SSet.π₀.lift val hval)
    (key (elementObj twoValues ((0 : ℕ) : SegalGamma) true)
      (elementObj twoValues ((0 : ℕ) : SegalGamma) false))
  rw [SSet.π₀.lift_mk, SSet.π₀.lift_mk] at h'
  simp only [val, objectValue_elementObj, Equiv.apply_symm_apply] at h'
  exact Bool.noConfusion (eq_of_heq (Sigma.mk.inj h').2)

/-! ### The truth values with disjunction -/

/-- A vertex of the sections over the pointed maps out of `⟨m⟩` is a family over the targets with
coCartesian edges. -/
theorem exists_family_of_obj {C : SSet.{u}} (q : C ⟶ NFin.{u}) (m : SegalGamma)
    (v : ((gammaClassifyingDiagram q).obj m).Obj) :
    ∃ S : gammaUnder.{u}.obj (op m) ⟶ C, S ≫ q = gammaUnderForget m ∧
      (∀ e, IsCoCartesianEdge q (S.app (op ⦋1⦌) e)) ∧
      (ClassifyingDiagramSanity.vertexEquiv ((gammaSections q).obj m) 0 v).1 =
        (homVertexEquiv _ _ S, PUnit.unit) := by
  obtain ⟨⟨s, t⟩, hw⟩ := ClassifyingDiagramSanity.vertexEquiv ((gammaSections q).obj m) 0 v
  obtain ⟨S, rfl⟩ := (homVertexEquiv _ _).surjective s
  have h := (CoCartesianSectionsSanity.vertex_mem_coCartesianSections_iff _ _ _ _).1 hw
  refine ⟨S, ?_, h.2, rfl⟩
  have h' := h.1
  rwa [gammaUnderTarget, lift_fst_assoc, Category.id_comp] at h'

open PropFam in
/-- In a coCartesian family of truth values the value at a pointed map is the pushforward of the
value at the identity. -/
theorem truthValues_family_mem {m : SegalGamma}
    (S : gammaUnder.{u}.obj (op m) ⟶ nerve PropFam.{u})
    (hS : S ≫ PropFam.proj = gammaUnderForget m)
    (hc : ∀ e, IsCoCartesianEdge PropFam.proj (S.app (op ⦋1⦌) e))
    (g : Under (FinPtd.ofGamma.{u}.obj m)) :
    ∃ (P : Fin (show ℕ from m) → Prop) (Q : Fin g.right.card → Prop),
      nerveEquiv (S.app (op ⦋0⦌) (nerveEquiv.symm (Under.mk (𝟙 _)))) = PropFam.of P ∧
      nerveEquiv (S.app (op ⦋0⦌) (nerveEquiv.symm g)) = PropFam.of Q ∧
      ∀ b, Q b ↔ ∃ a, g.hom a = some b ∧ P a := by
  let e : (gammaUnder.{u}.obj (op m)) _⦋1⦌ :=
    ComposableArrows.mk₁ (Under.homMk g.hom (Category.id_comp _) : Under.mk (𝟙 _) ⟶ g)
  obtain ⟨X, Y, f, hf⟩ := ComposableArrows.mk₁_surjective (S.app (op ⦋1⦌) e)
  have h1 := hc e
  rw [hf] at h1
  have hp : ComposableArrows.mk₁ (index.map f) =
      ComposableArrows.mk₁ ((Under.forget _).map (Under.homMk g.hom (Category.id_comp _) :
        Under.mk (𝟙 (FinPtd.ofGamma.{u}.obj m)) ⟶ g)) := by
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app hS (op ⦋1⦌)) e
    rw [NatTrans.comp_app_apply, hf] at h
    exact ((nerveMap_app_mk₁ index f).symm.trans h).trans (nerveMap_app_mk₁ _ _)
  have hend : ∀ i : Fin 2, nerveEquiv (S.app (op ⦋0⦌) ((gammaUnder.{u}.obj (op m)).δ i e)) =
      (ComposableArrows.mk₁ f).obj (i.succAbove 0) := fun i =>
    ((congrArg nerveEquiv (δ_naturality_apply S i e)).trans
      (congrArg (fun s => nerveEquiv ((nerve PropFam.{u}).δ i s)) hf)).trans rfl
  have hX : nerveEquiv (S.app (op ⦋0⦌) (nerveEquiv.symm (Under.mk (𝟙 _)))) = X :=
    (congrArg (fun z : (gammaUnder.{u}.obj (op m)) _⦋0⦌ => nerveEquiv (S.app (op ⦋0⦌) z))
      (ComposableArrows.ext₀ rfl : nerveEquiv.symm (Under.mk (𝟙 _)) = (gammaUnder.{u}.obj (op m)).δ 1 e)).trans (hend 1)
  have hY : nerveEquiv (S.app (op ⦋0⦌) (nerveEquiv.symm g)) = Y :=
    (congrArg (fun z : (gammaUnder.{u}.obj (op m)) _⦋0⦌ => nerveEquiv (S.app (op ⦋0⦌) z))
      (ComposableArrows.ext₀ rfl : nerveEquiv.symm g = (gammaUnder.{u}.obj (op m)).δ 0 e)).trans (hend 0)
  obtain ⟨⟨k, P⟩⟩ := X
  obtain ⟨⟨l, Q⟩⟩ := Y
  obtain rfl : k = (show ℕ from m) := congrArg (fun s : ComposableArrows FinPtd.{u} 1 => (s.obj 0).card) hp
  obtain rfl : l = g.right.card := congrArg (fun s : ComposableArrows FinPtd.{u} 1 => (s.obj 1).card) hp
  refine ⟨P, Q, hX, hY, fun b => ?_⟩
  have hα : index.map f = g.hom := mk₁_injective hp
  rw [← hα]
  exact (PropFam.isCoCartesianEdge_iff f).1 h1 b

/-- For the truth values there is only one object at `⟨0⟩`: a coCartesian family is false at
every pointed map out of `⟨0⟩`, while an arbitrary family need not be. -/
theorem gamma_truthValues_zero (v w : ((gammaClassifyingDiagram PropFam.proj.{0}).obj
    ((0 : ℕ) : SegalGamma)).Obj) : v = w := by
  obtain ⟨S, hS, hc, hv⟩ := exists_family_of_obj _ _ v
  obtain ⟨T, hT, hd, hw⟩ := exists_family_of_obj _ _ w
  refine (ClassifyingDiagramSanity.vertexEquiv _ 0).injective (Subtype.ext ?_)
  rw [hv, hw]
  refine congrArg (fun φ => (homVertexEquiv _ _ φ, PUnit.unit)) ?_
  ext ⟨k⟩ τ
  induction k using SimplexCategory.rec with
  | _ k =>
    refine PropFam.composableArrows_ext ?_ fun i => ?_
    · exact ((ConcreteCategory.congr_hom (NatTrans.congr_app hS _) τ).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app hT _) τ).symm)
    · have hi : ∀ R : gammaUnder.{0}.obj (op ((0 : ℕ) : SegalGamma)) ⟶ nerve PropFam.{0},
          nerveEquiv (R.app (op ⦋0⦌) (nerveEquiv.symm (τ.obj i))) = (R.app _ τ).obj i := fun R => by
        have hn := NatTrans.naturality_apply R (SimplexCategory.const ⦋0⦌ ⦋k⦌ i).op τ
        exact ((congrArg (fun x : (gammaUnder.{0}.obj (op ((0 : ℕ) : SegalGamma))) _⦋0⦌ =>
            nerveEquiv (R.app (op ⦋0⦌) x)) (ComposableArrows.ext₀ rfl : nerveEquiv.symm (τ.obj i) =
              (gammaUnder.{0}.obj (op ((0 : ℕ) : SegalGamma))).map
                (SimplexCategory.const ⦋0⦌ ⦋k⦌ i).op τ)).trans (congrArg nerveEquiv hn)).trans rfl
      obtain ⟨P, Q, -, hQ, hPQ⟩ := truthValues_family_mem S hS hc (τ.obj i)
      obtain ⟨P', Q', -, hQ', hPQ'⟩ := truthValues_family_mem T hT hd (τ.obj i)
      refine (((hi S).symm.trans hQ).trans ?_).trans ((hi T).symm.trans hQ').symm
      refine congrArg PropFam.of (funext fun b => propext ?_)
      exact ⟨fun hb => ((hPQ b).1 hb).choose.elim0, fun hb => ((hPQ' b).1 hb).choose.elim0⟩

/-- The truth of an object at `⟨1⟩`. -/
def truth (v : ((gammaClassifyingDiagram PropFam.proj.{0}).obj ((1 : ℕ) : SegalGamma)).Obj) : Prop :=
  (nerveEquiv ((objectValue PropFam.proj.{0} _).app (op ⦋0⦌) v)).any

/-- For the truth values the fold map sends an object at `⟨2⟩` to the disjunction of its two
members. -/
theorem gamma_truthValues_fold (v : ((gammaClassifyingDiagram PropFam.proj.{0}).obj
    ((2 : ℕ) : SegalGamma)).Obj) :
    ∃ p p' : Prop,
      nerveEquiv ((objectValue PropFam.proj.{0} _).app (op ⦋0⦌) v) = PropFam.of ![p, p'] ∧
      (truth ((((gammaClassifyingDiagram PropFam.proj.{0}).map foldTwo).app
        (op (zeroIndex 1))).app _ v) ↔ p ∨ p') := by
  obtain ⟨S, hS, hc, hv⟩ := exists_family_of_obj _ _ v
  have hval : ∀ {k : SegalGamma} (f : @Quiver.Hom SegalGamma _ (2 : ℕ) k),
      nerveEquiv ((objectValue PropFam.proj.{0} k).app (op ⦋0⦌)
        ((((gammaClassifyingDiagram PropFam.proj.{0}).map f).app (op (zeroIndex 1))).app _ v)) =
      nerveEquiv (S.app (op ⦋0⦌) (nerveEquiv.symm (Under.mk (FinPtd.ofGamma.{0}.map f)))) := by
    intro k f
    let w := ClassifyingDiagramSanity.vertexEquiv ((gammaSections PropFam.proj.{0}).obj
      ((2 : ℕ) : SegalGamma)) 0 v
    refine congrArg nerveEquiv ?_
    refine (objectValue_app PropFam.proj.{0} k _).trans ?_
    refine (congrArg ((coCartesianSectionsEval PropFam.proj.{0} (gammaUnderTarget k)
      (FurtherTheory.identityArrow k)).app (op ⦋0⦌))
        (vertexEquiv_classifyingDiagramMap ((gammaSections PropFam.proj.{0}).map f) 0 v)).trans ?_
    refine (CoCartesianSectionsSanity.coCartesianSectionsEval_vertex _ _ _ _).trans ?_
    refine (congrArg (fun s : ((ihom _).obj (nerve PropFam.{0}) ⊗ 𝟙_ SSet.{0}) _⦋0⦌ =>
        ((homVertexEquiv _ _).symm (((MonoidalClosed.pre (gammaUnder.{0}.map f.op)).app _).app _
          s.1)).app _ (FurtherTheory.identityArrow k)) hv).trans ?_
    rw [homVertexEquiv_symm_pre_app, Equiv.symm_apply_apply]
    exact congrArg (S.app (op ⦋0⦌)) (ComposableArrows.ext₀
      (congrArg Under.mk (Category.comp_id (FinPtd.ofGamma.{0}.map f))))
  obtain ⟨P, Q, hP, hQ, hPQ⟩ := truthValues_family_mem S hS hc
    (Under.mk (FinPtd.ofGamma.{0}.map foldTwo))
  refine ⟨P (0 : Fin 2), P (1 : Fin 2), ?_, ?_⟩
  · have h := hval (𝟙 _)
    rw [CategoryTheory.Functor.map_id] at h
    refine h.trans (hP.trans (congrArg PropFam.of (funext fun a => ?_)))
    fin_cases a <;> rfl
  · rw [truth, hval foldTwo, hQ]
    refine ⟨fun ⟨b, hb⟩ => ?_, fun h => ?_⟩
    · obtain ⟨a, -, ha⟩ := (hPQ b).1 hb
      change Fin 2 at a
      fin_cases a
      exacts [Or.inl ha, Or.inr ha]
    · rcases h with h | h
      · exact ⟨(0 : Fin 1), (hPQ _).2 ⟨(0 : Fin 2), rfl, h⟩⟩
      · exact ⟨(0 : Fin 1), (hPQ _).2 ⟨(1 : Fin 2), rfl, h⟩⟩


/-- The edge of the underlying infinity-category of truth values from false to true. -/
noncomputable def falseTrueEdge :
    (fibre PropFam.proj.{0} (NFin.pt.{0} ((1 : ℕ) : SegalGamma)) : SSet.{0}) _⦋1⦌ :=
  ⟨ComposableArrows.mk₁
      (show PropFam.of (fun _ : Fin 1 => False) ⟶ PropFam.of (fun _ : Fin 1 => True) from
        ⟨some, fun _ _ _ _ => trivial⟩),
    (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨SimplexCategory.const ⦋1⦌ ⦋0⦌ 0, by
      refine Eq.trans ?_ (nerveMap_app_mk₁ PropFam.index _).symm
      exact ComposableArrows.ext₁ rfl rfl rfl⟩⟩

/-- The composite of a retraction with the inclusion sends the image of a simplex under the
section to that simplex. -/
theorem app_ι_section {X Y : SSet.{u}} {A : Y.Subcomplex} (e : X ⟶ (A : SSet.{u}))
    (σ : (A : SSet.{u}) ⟶ X) (h : σ ≫ e = 𝟙 _) {k : SimplexCategoryᵒᵖ} (t : (A : SSet.{u}).obj k) :
    (e ≫ A.ι).app k (σ.app k t) = t.1 :=
  congrArg Subtype.val (ConcreteCategory.congr_hom (NatTrans.congr_app h k) t)

/-- For the truth values there is an arrow at `⟨1⟩` from false to true. -/
theorem gamma_truthValues_arrow :
    ∃ v : (((gammaClassifyingDiagram PropFam.proj.{0}).obj ((1 : ℕ) : SegalGamma)).obj
        (op fun _ => ⦋1⦌)) _⦋0⦌,
      ¬ truth ((((gammaClassifyingDiagram PropFam.proj.{0}).obj ((1 : ℕ) : SegalGamma)).map
          (Quiver.Hom.op ((fun _ => SimplexCategory.δ 1) :
            (fun _ : Fin 1 => ⦋0⦌) ⟶ fun _ : Fin 1 => ⦋1⦌))).app _ v) ∧
        truth ((((gammaClassifyingDiagram PropFam.proj.{0}).obj ((1 : ℕ) : SegalGamma)).map
          (Quiver.Hom.op ((fun _ => SimplexCategory.δ 0) :
            (fun _ : Fin 1 => ⦋0⦌) ⟶ fun _ : Fin 1 => ⦋1⦌))).app _ v) := by
  obtain ⟨σ, hσ⟩ := exists_section_of_trivialFibrations
    (gammaSections_eval_trivialFibration PropFam.isCoCartesianFibration_proj ((1 : ℕ) : SegalGamma))
  let S := (gammaSections PropFam.proj.{0}).obj ((1 : ℕ) : SegalGamma)
  let x : S _⦋1⦌ := σ.app _ falseTrueEdge
  have hx : ∀ i : Fin 2,
      nerveEquiv ((objectValue PropFam.proj.{0} _).app (op ⦋0⦌)
        (((classifyingDiagram S).δ i).app _ ((ClassifyingDiagramSanity.vertexEquiv S 1).symm x))) =
      nerveEquiv ((nerve PropFam.{0}).δ i falseTrueEdge.1) := by
    intro i
    refine congrArg nerveEquiv ?_
    refine (objectValue_app PropFam.proj.{0} _ _).trans ?_
    refine (congrArg ((coCartesianSectionsEval PropFam.proj.{0}
      (gammaUnderTarget ((1 : ℕ) : SegalGamma)) (FurtherTheory.identityArrow _)).app (op ⦋0⦌))
        (ClassifyingDiagramSanity.vertexEquiv_δ S x i)).trans ?_
    refine (δ_naturality_apply _ i x).trans (congrArg ((nerve PropFam.{0}).δ i) ?_)
    exact (congrArg (fun φ : S ⟶ nerve PropFam.{0} => φ.app (op ⦋1⦌) x)
      (FurtherTheory.gammaSectionsEval_ι PropFam.proj.{0} ((1 : ℕ) : SegalGamma)).symm).trans
        (app_ι_section _ σ hσ falseTrueEdge)
  refine ⟨(ClassifyingDiagramSanity.vertexEquiv S 1).symm x, ?_, ?_⟩
  · intro h
    change (nerveEquiv ((objectValue PropFam.proj.{0} _).app (op ⦋0⦌)
      (((classifyingDiagram S).δ 1).app _ ((ClassifyingDiagramSanity.vertexEquiv S 1).symm x)))).any at h
    rw [hx 1] at h
    exact h.elim fun _ hb => hb
  · change (nerveEquiv ((objectValue PropFam.proj.{0} _).app (op ⦋0⦌)
      (((classifyingDiagram S).δ 0).app _ ((ClassifyingDiagramSanity.vertexEquiv S 1).symm x)))).any
    rw [hx 0]
    exact ⟨(0 : Fin 1), trivial⟩

/-- The category of the families of `m` truth values. -/
def truthsIncl (m : ℕ) : Set (Fin m) ⥤ PropFam.{0} where
  obj p := PropFam.of fun a => a ∈ p
  map f := ⟨some, fun _ _ h ha => Option.some_injective _ h ▸ leOfHom f ha⟩
  map_id _ := PropFam.index_map_injective rfl
  map_comp _ _ := PropFam.index_map_injective rfl

/-- The families of `m` truth values lie over `⟨m⟩`. -/
theorem truthsIncl_proj (m : ℕ) :
    nerveMap (truthsIncl m) ≫ PropFam.proj.{0} = SSet.const (NFin.pt.{0} m) :=
  NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ =>
    CategoryTheory.Functor.ext (fun _ => rfl)
      fun _ _ _ => ((Category.id_comp _).trans (Category.comp_id _)).symm)

/-- The inclusion of the families of `m` truth values into the fibre over `⟨m⟩`. -/
noncomputable def truthsToFibre (m : ℕ) :
    nerve (Set (Fin m)) ⟶ (fibre PropFam.proj.{0} (NFin.pt.{0} m) : SSet.{0}) :=
  Subcomplex.lift (nerveMap (truthsIncl m)) (range_le_fibre _ _ _ (truthsIncl_proj m))

/-- The fibre of the truth values over `⟨m⟩` is the nerve of the families of `m` truth values. -/
theorem isIso_truthsToFibre (m : ℕ) : IsIso (truthsToFibre m) := by
  have : ∀ k, IsIso ((truthsToFibre m).app k) := by
    rintro ⟨⟨k⟩⟩
    refine (isIso_iff_bijective _).2 ⟨fun F F' h => ?_, fun s => ?_⟩
    · have h' : (F : Fin (k + 1) ⥤ Set (Fin m)) ⋙ truthsIncl m = F' ⋙ truthsIncl m :=
        congrArg Subtype.val h
      exact CategoryTheory.Functor.ext (fun i => Set.ext fun a => iff_of_eq (congrFun
        (eq_of_heq (Sigma.mk.inj (congrArg ULift.down (Functor.congr_obj h' i))).2) a))
          fun _ _ _ => Subsingleton.elim _ _
    · obtain ⟨φ, hφ⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 s.2
      let σ : Fin (k + 1) ⥤ PropFam.{0} := s.1
      have hσ : σ ⋙ PropFam.index = NFin.{0}.map φ.op (NFin.pt m) := hφ.symm
      have hobj : ∀ i, ∃ p : Fin m → Prop, σ.obj i = PropFam.of p := fun i => by
        have hcard : (σ.obj i).card = m := congrArg FinPtd.card (Functor.congr_obj hσ i)
        generalize σ.obj i = X at hcard
        obtain ⟨⟨m', r⟩⟩ := X
        obtain rfl : m' = m := hcard
        exact ⟨r, rfl⟩
      choose p hp using hobj
      let f : ∀ {i j : Fin (k + 1)} (_ : i ⟶ j), PropFam.of (p i) ⟶ PropFam.of (p j) :=
        fun g => eqToHom (hp _).symm ≫ σ.map g ≫ eqToHom (hp _)
      have hf : ∀ {i j : Fin (k + 1)} (g : i ⟶ j),
          PropFam.index.{0}.map (f g) = 𝟙 (FinPtd.of.{0} m) := fun g => by
        have h := Functor.congr_hom hσ g
        simp only [f, CategoryTheory.Functor.map_comp, eqToHom_map]
        rw [show PropFam.index.map (σ.map g) = (σ ⋙ PropFam.index).map g from rfl, h,
          show (NFin.{0}.map φ.op (NFin.pt m)).map g = 𝟙 (FinPtd.of m) from rfl]
        erw [Category.id_comp, eqToHom_trans, eqToHom_trans]
        exact (eqToHom_trans _ _).trans (eqToHom_refl _ rfl)
      let F : Fin (k + 1) ⥤ Set (Fin m) :=
        Monotone.functor (f := fun i => {a | p i a}) fun i j hij a ha =>
        (f (homOfLE hij)).2 a a (congrFun (hf (homOfLE hij)) a) ha
      refine ⟨F, Subtype.ext (CategoryTheory.Functor.ext (fun i => (hp i).symm) fun i j g => ?_)⟩
      exact PropFam.index_map_injective ((rfl : _ = 𝟙 (FinPtd.of.{0} m)).trans (hf g).symm)
  exact NatIso.isIso_of_isIso_app _

/-- Every value of the `Γ`-object of the truth values is a complete Segal space. -/
theorem gamma_truthValues_isCompleteNFoldSegal (m : SegalGamma) :
    IsCompleteNFoldSegal ((gammaClassifyingDiagram PropFam.proj.{0}).obj m) := by
  have hq := PropFam.isCoCartesianFibration_proj.{0}
  have := hq.1
  have := FurtherTheory.quasicategory_gammaSections hq m
  have := isIso_truthsToFibre m
  refine (isCompleteNFoldSegal_iff_of_isWeakEquivalence
    (classifyingSegalSpace.map (FurtherTheory.gammaSectionsEval PropFam.proj.{0} m))
    (FurtherTheory.isWeakEquivalence_classifyingSegalSpace_map
      (FurtherTheory.isEquivalence_gammaSectionsEval hq m))
    (classifyingSegalSpace_kanComplex _) (classifyingSegalSpace_kanComplex _)).2 ?_
  exact (classifyingSegalSpace_nerve_isCompleteNFoldSegal (Set (Fin m))).of_iso
    (classifyingSegalSpace.mapIso (asIso (truthsToFibre m)))

/-- The `Γ`-object of the truth values is a symmetric monoidal complete Segal space. -/
theorem gamma_truthValues_isSymmetricMonoidalComplete :
    IsSymmetricMonoidalComplete (gammaClassifyingDiagram PropFam.proj.{0}) :=
  ⟨⟨fun m => (gamma_truthValues_isCompleteNFoldSegal m).1, fun m k =>
    gamma_segal _ (hq := SymmetricMonoidalSanity.isSymmetricMonoidal_truthValues) m k⟩,
    gamma_truthValues_isCompleteNFoldSegal⟩

/-! ### Empty and non-discrete examples -/

/-- A map without simplices has no objects. -/
theorem isEmpty_obj_bot (m : SegalGamma) :
    IsEmpty ((gammaClassifyingDiagram (⊥ : NFin.{u}.Subcomplex).ι).obj m).Obj := by
  refine ⟨fun v => ?_⟩
  let w := ClassifyingDiagramSanity.vertexEquiv _ 0 v
  exact ((coCartesianSectionsEval (⊥ : NFin.{u}.Subcomplex).ι (gammaUnderTarget m)
    (nerveEquiv.symm (Under.mk (𝟙 _)))).app _ w).2

/-- The product of `N(Fin_*)` with the nerve of `{0 < 1}`, over its first factor. -/
abbrev arrowProj : nerve (FinPtd.{0} × Fin 2) ⟶ NFin.{0} :=
  nerveMap (CategoryTheory.Prod.fst FinPtd.{0} (Fin 2))

/-- A morphism that is the identity on the second factor is coCartesian. -/
theorem isCoCartesianEdge_arrowProj {x y : FinPtd.{0} × Fin 2} (f : x ⟶ y) (hf : x.2 = y.2) :
    IsCoCartesianEdge (X := nerve (FinPtd.{0} × Fin 2)) arrowProj (ComposableArrows.mk₁ f) := by
  refine (isCoCartesianEdge_nerveMap_mk₁_iff _ f).2 fun z g w hw => ?_
  refine ⟨Prod.mkHom w (homOfLE (hf ▸ leOfHom g.2)), ⟨rfl, Prod.ext hw (Subsingleton.elim _ _)⟩,
    fun h hh => Prod.ext hh.1 (Subsingleton.elim _ _)⟩

/-- The constant families of the elements of `{0 < 1}`. -/
noncomputable def constantFamilies (m : SegalGamma) :
    nerve (Fin 2) ⟶ (ihom (gammaUnder.{0}.obj (op m))).obj (nerve (FinPtd.{0} × Fin 2)) ⊗
      𝟙_ SSet.{0} :=
  lift (MonoidalClosed.curry (gammaUnderForget m ▷ nerve (Fin 2) ≫ nerveProd FinPtd.{0} (Fin 2)))
    (toUnit _)

/-- The constant families are coCartesian sections. -/
theorem range_constantFamilies_le (m : SegalGamma) :
    Subcomplex.range (constantFamilies m) ≤
      coCartesianSections arrowProj (gammaUnderTarget m) := by
  rintro Δ _ ⟨s, rfl⟩
  refine ⟨?_, fun v e => ?_⟩
  · have h : constantFamilies m ≫ fst _ _ ≫ (ihom _).map arrowProj =
        constantFamilies m ≫ snd _ _ ≫ MonoidalClosed.curry (gammaUnderTarget m) := by
      rw [constantFamilies, lift_fst_assoc, lift_snd_assoc, ← MonoidalClosed.curry_natural_right,
        ← MonoidalClosed.curry_natural_left, gammaUnderTarget, whiskerLeft_fst_assoc]
      refine congrArg MonoidalClosed.curry ?_
      ext Δ ⟨a, b⟩
      rfl
    exact congrArg (fun φ : nerve (Fin 2) ⟶ (ihom (gammaUnder.{0}.obj (op m))).obj NFin.{0} =>
      φ.app Δ s) h
  · obtain ⟨g, g', φ, rfl⟩ := ComposableArrows.mk₁_surjective e
    have hv : ((fst ((ihom (gammaUnder.{0}.obj (op m))).obj (nerve (FinPtd.{0} × Fin 2))) (𝟙_ SSet.{0})).app Δ
        ((constantFamilies m).app Δ s)) =
        (MonoidalClosed.curry (gammaUnderForget m ▷ nerve (Fin 2) ≫
          nerveProd FinPtd.{0} (Fin 2))).app Δ s := rfl
    rw [hv, ← NatTrans.naturality_apply, homVertexEquiv_symm_app_eq_lift_comp_uncurry,
      MonoidalClosed.uncurry_curry]
    refine Eq.mpr (congrArg (IsCoCartesianEdge arrowProj) ?_)
      (isCoCartesianEdge_arrowProj (x := (g.right, ((nerve (Fin 2)).map v.op s).obj 0))
        (y := (g'.right, ((nerve (Fin 2)).map v.op s).obj 0)) (Prod.mkHom φ.right (𝟙 _)) rfl)
    refine ComposableArrows.ext₁ rfl rfl (Prod.ext ?_ (Subsingleton.elim _ _))
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- Over a factor with an arrow between different objects the `Γ`-object has at `⟨1⟩` an arrow
between different objects: not only the invertible arrows are kept. -/
theorem exists_arrow_arrowProj :
    ∃ v : (((gammaClassifyingDiagram (C := nerve (FinPtd.{0} × Fin 2))
        (nerveMap (CategoryTheory.Prod.fst FinPtd.{0} (Fin 2)))).obj ((1 : ℕ) : SegalGamma)).obj
          (op fun _ => ⦋1⦌)) _⦋0⦌,
      let s := SSet.yonedaEquiv (ihomVertexEquiv Δ[1] (underlying (C := nerve (FinPtd.{0} × Fin 2))
          (nerveMap (CategoryTheory.Prod.fst FinPtd.{0} (Fin 2))) : SSet.{0})
        (((gammaClassifyingDiagram.toUnderlying (C := nerve (FinPtd.{0} × Fin 2))
          (nerveMap (CategoryTheory.Prod.fst FinPtd.{0} (Fin 2)))).app (op fun _ => ⦋1⦌)).app _ v).1)
      (underlying (C := nerve (FinPtd.{0} × Fin 2))
          (nerveMap (CategoryTheory.Prod.fst FinPtd.{0} (Fin 2))) : SSet.{0}).δ 1 s ≠
        (underlying (C := nerve (FinPtd.{0} × Fin 2))
          (nerveMap (CategoryTheory.Prod.fst FinPtd.{0} (Fin 2))) : SSet.{0}).δ 0 s := by
  let S := (gammaSections arrowProj).obj ((1 : ℕ) : SegalGamma)
  let x : S _⦋1⦌ := (Subcomplex.lift (constantFamilies _) (range_constantFamilies_le _)).app _
    (ComposableArrows.mk₁ (homOfLE (show (0 : Fin 2) ≤ 1 by decide)))
  refine ⟨(ClassifyingDiagramSanity.vertexEquiv S 1).symm x, ?_⟩
  intro s
  have hs : s = (gammaSections.toUnderlying arrowProj).app _ x :=
    (vertexEquiv_classifyingDiagramMap _ 1 _).trans
      (congrArg ((gammaSections.toUnderlying arrowProj).app (op ⦋1⦌))
        (Equiv.apply_symm_apply _ x))
  rw [hs]
  intro h
  have h' := congrArg (fun t : (nerve (FinPtd.{0} × Fin 2)) _⦋0⦌ => (t.obj 0).2)
    (congrArg Subtype.val h)
  exact absurd (show (0 : Fin 2) = 1 from h') (by decide)

/-! ### coCartesian sections, not all sections -/

/-- A coCartesian morphism of `N(Fin_*) × [1]` keeps the second factor. -/
theorem snd_eq_of_isCoCartesianEdge_arrowProj {x y : FinPtd.{0} × Fin 2} (f : x ⟶ y)
    (hf : IsCoCartesianEdge (X := nerve (FinPtd.{0} × Fin 2)) arrowProj (ComposableArrows.mk₁ f)) :
    x.2 = y.2 := by
  obtain ⟨h, -, -⟩ := (isCoCartesianEdge_nerveMap_mk₁_iff _ f).1 hf (z := (y.1, x.2))
    (Prod.mkHom f.1 (𝟙 x.2)) (𝟙 y.1) (Category.comp_id f.1)
  exact le_antisymm (leOfHom f.2) (leOfHom h.2)

/-- In `N(Fin_*) × [1]` every object at `⟨1⟩` has the same second factor at all pointed maps:
arbitrary sections, which may jump from `0` to `1`, are not objects. -/
theorem arrowProj_value_constant
    (v : ((gammaClassifyingDiagram arrowProj).obj ((1 : ℕ) : SegalGamma)).Obj)
    (g : Under (FinPtd.ofGamma.{0}.obj ((1 : ℕ) : SegalGamma))) :
    let w := SSet.yonedaEquiv (ihomVertexEquiv Δ[0]
      ((gammaSections arrowProj).obj ((1 : ℕ) : SegalGamma)) v.1)
    let S := (homVertexEquiv (gammaUnder.{0}.obj (op ((1 : ℕ) : SegalGamma)))
      (nerve (FinPtd.{0} × Fin 2))).symm w.1.1
    ((S.app (op ⦋0⦌) (nerveEquiv.symm g)).obj 0).2 =
      ((S.app (op ⦋0⦌) gammaUnderId).obj 0).2 := by
  intro w S
  let m : SegalGamma := ((1 : ℕ) : SegalGamma)
  obtain ⟨S', hS⟩ := (homVertexEquiv _ _).surjective w.1.1
  have hS' : S = S' := (congrArg _ hS.symm).trans (Equiv.symm_apply_apply _ _)
  have hmem : ((homVertexEquiv _ _ S', w.1.2) :
      ((ihom (gammaUnder.{0}.obj (op m))).obj (nerve (FinPtd.{0} × Fin 2)) ⊗ 𝟙_ SSet.{0}) _⦋0⦌) ∈
      (coCartesianSections arrowProj (gammaUnderTarget m)).obj (op ⦋0⦌) := by
    rw [hS]; exact w.2
  have hco := ((CoCartesianSectionsSanity.vertex_mem_coCartesianSections_iff _ _ _ _).1 hmem).2
    (ComposableArrows.mk₁ (Under.homMk g.hom (Category.id_comp _) : Under.mk (𝟙 _) ⟶ g))
  obtain ⟨x, y, f, hf⟩ := ComposableArrows.mk₁_surjective (S'.app (op ⦋1⦌)
    (ComposableArrows.mk₁ (Under.homMk g.hom (Category.id_comp _) : Under.mk (𝟙 _) ⟶ g)))
  rw [hf] at hco
  have hxy := snd_eq_of_isCoCartesianEdge_arrowProj f hco
  have h₁ := δ_naturality_apply S' (1 : Fin 2)
    (ComposableArrows.mk₁ (Under.homMk g.hom (Category.id_comp _) : Under.mk (𝟙 _) ⟶ g))
  have h₀ := δ_naturality_apply S' (0 : Fin 2)
    (ComposableArrows.mk₁ (Under.homMk g.hom (Category.id_comp _) : Under.mk (𝟙 _) ⟶ g))
  rw [hf] at h₁ h₀
  rw [hS']
  have e₁ : (nerve (FinPtd.{0} × Fin 2)).δ 1 (ComposableArrows.mk₁ f) = nerveEquiv.symm x :=
    ComposableArrows.ext₀ rfl
  have e₀ : (nerve (FinPtd.{0} × Fin 2)).δ 0 (ComposableArrows.mk₁ f) = nerveEquiv.symm y :=
    ComposableArrows.ext₀ rfl
  have hx : S'.app (op ⦋0⦌) (underVertex m (Under.mk (𝟙 _))) = nerveEquiv.symm x :=
    (congrArg (S'.app (op ⦋0⦌)) (show underVertex m (Under.mk (𝟙 _)) =
      (gammaUnder.{0}.obj (op m)).δ 1 (ComposableArrows.mk₁
        (Under.homMk g.hom (Category.id_comp _) : Under.mk (𝟙 _) ⟶ g)) from
      ComposableArrows.ext₀ rfl)).trans (h₁.trans e₁)
  have hy : S'.app (op ⦋0⦌) (underVertex m g) = nerveEquiv.symm y :=
    (congrArg (S'.app (op ⦋0⦌)) (show underVertex m g =
      (gammaUnder.{0}.obj (op m)).δ 0 (ComposableArrows.mk₁
        (Under.homMk g.hom (Category.id_comp _) : Under.mk (𝟙 _) ⟶ g)) from
      ComposableArrows.ext₀ rfl)).trans (h₀.trans e₀)
  erw [hx, hy]
  exact hxy.symm

/-- In `N(Fin_*) × [1]` the zero map of `⟨1⟩` keeps the second factor, as the sections are
coCartesian along it. -/
theorem arrowProj_zero_map_constant :
    ∀ v : ((gammaClassifyingDiagram (C := nerve (FinPtd.{0} × Fin 2))
        (nerveMap (CategoryTheory.Prod.fst FinPtd.{0} (Fin 2)))).obj ((1 : ℕ) : SegalGamma)).Obj,
    ((SSet.yonedaEquiv (ihomVertexEquiv Δ[0] (underlying (C := nerve (FinPtd.{0} × Fin 2))
        (nerveMap (CategoryTheory.Prod.fst FinPtd.{0} (Fin 2))) : SSet.{0})
      (((gammaClassifyingDiagram.toUnderlying (C := nerve (FinPtd.{0} × Fin 2))
          (nerveMap (CategoryTheory.Prod.fst FinPtd.{0} (Fin 2)))).app (op (zeroIndex 1))).app _
        ((((gammaClassifyingDiagram (C := nerve (FinPtd.{0} × Fin 2))
            (nerveMap (CategoryTheory.Prod.fst FinPtd.{0} (Fin 2)))).map
          (InducedCategory.homMk { toFun := fun _ => (0 : Fin 2), map_point := rfl } :
            @Quiver.Hom SegalGamma _ (1 : ℕ) (1 : ℕ))).app (op (zeroIndex 1))).app _ v)).1)).1.obj
          0).2 =
    ((SSet.yonedaEquiv (ihomVertexEquiv Δ[0] (underlying (C := nerve (FinPtd.{0} × Fin 2))
        (nerveMap (CategoryTheory.Prod.fst FinPtd.{0} (Fin 2))) : SSet.{0})
      (((gammaClassifyingDiagram.toUnderlying (C := nerve (FinPtd.{0} × Fin 2))
          (nerveMap (CategoryTheory.Prod.fst FinPtd.{0} (Fin 2)))).app (op (zeroIndex 1))).app _
        v).1)).1.obj 0).2 := by
  intro v
  let m : SegalGamma := ((1 : ℕ) : SegalGamma)
  let w := ClassifyingDiagramSanity.vertexEquiv ((gammaSections arrowProj).obj m) 0 v
  obtain ⟨S, hS⟩ := (homVertexEquiv _ _).surjective w.1.1
  have hS' : (homVertexEquiv (gammaUnder.{0}.obj (op m)) (nerve (FinPtd.{0} × Fin 2))).symm
      w.1.1 = S := (congrArg _ hS.symm).trans (Equiv.symm_apply_apply _ _)
  have hval : ∀ x : ((gammaSections arrowProj).obj m) _⦋0⦌,
      ((gammaSections.toUnderlying arrowProj).app (op ⦋0⦌) x).1 =
        ((homVertexEquiv _ _).symm x.1.1).app (op ⦋0⦌) gammaUnderId := fun x => by
    obtain ⟨⟨s, t⟩, hx⟩ := x
    obtain ⟨T, rfl⟩ := (homVertexEquiv _ _).surjective s
    refine (CoCartesianSectionsSanity.coCartesianSectionsEval_vertex _ _ _ _).trans ?_
    rfl
  have h := arrowProj_value_constant v
    (Under.mk (FinPtd.ofGamma.{0}.map (InducedCategory.homMk { toFun := fun _ => (0 : Fin 2), map_point := rfl } :
      @Quiver.Hom SegalGamma _ (1 : ℕ) (1 : ℕ)) ≫ 𝟙 _))
  refine Eq.trans ?_ (h.trans ?_)
  · refine congrArg (fun t : (nerve (FinPtd.{0} × Fin 2)) _⦋0⦌ => (t.obj 0).2) ?_
    refine (congrArg Subtype.val (vertexEquiv_classifyingDiagramMap
      (gammaSections.toUnderlying arrowProj) 0 _)).trans ?_
    refine (congrArg (fun x => ((gammaSections.toUnderlying arrowProj).app (op ⦋0⦌) x).1)
      (vertexEquiv_classifyingDiagramMap ((gammaSections arrowProj).map
        (InducedCategory.homMk { toFun := fun _ => (0 : Fin 2), map_point := rfl } :
          @Quiver.Hom SegalGamma _ (1 : ℕ) (1 : ℕ))) 0 v)).trans ?_
    exact hval _
  · refine congrArg (fun t : (nerve (FinPtd.{0} × Fin 2)) _⦋0⦌ => (t.obj 0).2) ?_
    exact (hval w).symm.trans (congrArg Subtype.val (vertexEquiv_classifyingDiagramMap
      (gammaSections.toUnderlying arrowProj) 0 v)).symm

/-- The family that is `1` at the pointed maps killing the point of `⟨1⟩` and `0` elsewhere. -/
def jumping : Under (FinPtd.ofGamma.{0}.obj ((1 : ℕ) : SegalGamma)) ⥤ FinPtd.{0} × Fin 2 where
  obj g := (g.right, if g.hom (⟨0, Nat.one_pos⟩ : Fin 1) = none then 1 else 0)
  map {g g'} φ := Prod.mkHom φ.right (homOfLE (by
    have h := congrFun (Under.w φ) (⟨0, Nat.one_pos⟩ : Fin 1)
    split_ifs with h₁ h₂
    · exact le_rfl
    · exact absurd (h.symm.trans (by show Option.bind _ _ = none; rw [h₁]; rfl)) h₂
    · exact Fin.zero_le _
    · exact le_rfl))

/-- The jumping family lies over the targets, is monotone, and is not constant. -/
theorem jumping_over :
    nerveMap jumping ≫ arrowProj = gammaUnderForget ((1 : ℕ) : SegalGamma) ∧
      (jumping.obj (Under.mk (𝟙 _))).2 = 0 ∧
      (jumping.obj (Under.mk (show FinPtd.ofGamma.{0}.obj ((1 : ℕ) : SegalGamma) ⟶ FinPtd.of 0
        from fun _ => none))).2 = 1 :=
  ⟨rfl, rfl, rfl⟩

/-- The jumping family is no object at `⟨1⟩`. -/
theorem not_exists_obj_jumping :
    ¬ ∃ v : ((gammaClassifyingDiagram arrowProj).obj ((1 : ℕ) : SegalGamma)).Obj, ∀ g,
      ((homVertexEquiv (gammaUnder.{0}.obj (op ((1 : ℕ) : SegalGamma)))
        (nerve (FinPtd.{0} × Fin 2))).symm (ClassifyingDiagramSanity.vertexEquiv
          ((gammaSections arrowProj).obj ((1 : ℕ) : SegalGamma)) 0 v).1.1).app (op ⦋0⦌)
            (nerveEquiv.symm g) = nerveEquiv.symm (jumping.obj g) := by
  rintro ⟨v, hv⟩
  have h := arrowProj_value_constant v (Under.mk (show FinPtd.ofGamma.{0}.obj
    ((1 : ℕ) : SegalGamma) ⟶ FinPtd.of 0 from fun _ => none))
  dsimp only at h
  erw [hv, hv] at h
  exact absurd h (by decide)

end InfinityCat.GammaClassifyingDiagramSanity
