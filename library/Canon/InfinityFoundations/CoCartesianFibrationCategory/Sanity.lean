import Canon.InfinityCat.ClassifyingDiagram.Sanity
import Canon.InfinityCat.ClassifyingFibration.Sanity
import Canon.InfinityCat.CoCartesian.Sanity
import Canon.InfinityFoundations.CoCartesianFibrationCategory
import Canon.Lemmas.Checks.InfinityCat.CoCartesianFibration
import Canon.Lemmas.InfinityCat.CatTransfer.Uniqueness
import Canon.Lemmas.InfinityCat.EquivalenceOverBase
import Canon.Lemmas.InfinityCat.EquivalenceOverFibration
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.KanEdges
import Canon.Lemmas.InfinityCat.Straightening.MappingSpace
import Canon.Lemmas.InfinityCat.Straightening.Point
import Canon.Lemmas.InfinityCat.Thickening

/-!
# Tests of the ∞-category of coCartesian fibrations

The objects of `coCart(S)` are the coCartesian fibrations over `S`, its edges the maps over `S`
that keep coCartesian edges coCartesian, and two edges are homotopic when the maps are joined by
an invertible edge of maps over `S`.  Its mapping complexes are the largest Kan complexes of such
maps, so it is a quasicategory.  Over a point it is isomorphic to the ∞-category of ∞-categories,
and a fibration goes to the ∞-category that classifies it.
-/

namespace InfinityFoundations

namespace CoCartesianFibrationTests

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite SSet

open InfinityCat InfinityCat.ClassifyingDiagramSanity

open coCartesianFibrationCategory

variable {S T : SSet.{u}}

/-! ### Objects -/

/-- The vertex of a coCartesian fibration. -/
noncomputable def vertex (X : (coCartesianSubcategory S).Obj) :
    (coCartesianFibrationCategory S) _⦋0⦌ :=
  (CoherentNerve.ofNerve (coCartesianSubcategory S).Obj).app (op ⦋0⦌) (ComposableArrows.mk₀ X)

/-- The objects of `coCart(S)` are exactly the coCartesian fibrations over `S`. -/
theorem exists_toOver_eq_iff (X : Over S) :
    (∃ v, toOver (S := S) v = X) ↔ IsCoCartesianFibration X.hom :=
  ⟨fun ⟨v, hv⟩ => hv ▸ (show (coCartesianSubcategory S).Obj from
    EnrichedFunctor.obj v ⟨⟨0⟩⟩).2, fun h => ⟨vertex ⟨X, h⟩, rfl⟩⟩

/-- An object is determined by its fibration. -/
theorem toOver_injective : Function.Injective (toOver (S := S)) := by
  intro v w h
  have hv : ∀ v : (coCartesianFibrationCategory S) _⦋0⦌,
      vertex (EnrichedFunctor.obj v ⟨⟨0⟩⟩) = v := fun v => by
    refine EnrichedFunctor.ext _ (fun i ↦ ?_) (fun i j ↦ ?_)
    · obtain ⟨⟨i⟩⟩ := i
      fin_cases i
      rfl
    · obtain ⟨⟨i⟩⟩ := i
      obtain ⟨⟨j⟩⟩ := j
      fin_cases i
      fin_cases j
      refine (Category.comp_id _).trans ?_
      ext d σ
      have hp : ∀ p : (SimplicialThickening.mk (⟨0⟩ : ULift.{u} (Fin 1))) ⟶
          SimplicialThickening.mk ⟨0⟩, p = 𝟙 _ := fun p ↦ by
        ext t
        have : t = ⟨0⟩ := ULift.ext _ _ (Fin.fin_one_eq_zero _)
        subst this
        exact iff_of_true (SimplicialThickening.Path.left p) (SimplicialThickening.Path.left _)
      refine (CoherentNerve.map_app_eq_constSimplex _ _ hp d σ).trans
        ((congrArg (fun f ↦ CoherentNerve.constSimplex f d) ?_).trans
          (CoherentNerve.map_app_eq_constSimplex v _ hp d σ).symm)
      exact ((CoherentNerve.underlying _).map_id _).trans
        ((CoherentNerve.underlying v).map_id _).symm
  rw [← hv v, ← hv w]
  exact congrArg vertex (Subtype.ext h)

/-- The base itself is an object. -/
theorem exists_vertex_id : ∃ v, toOver v = Over.mk (𝟙 S) :=
  (exists_toOver_eq_iff _).2 (CoCartesianSanity.isCoCartesianFibration_of_isIso (𝟙 S))

/-- The projection of a product with a Kan complex is an object. -/
theorem exists_vertex_fst (K : SSet.{u}) [KanComplex K] :
    ∃ v, toOver v = Over.mk (fst S K) :=
  (exists_toOver_eq_iff _).2 (isCoCartesianFibration_fst S K)

/-- The nerve of a functor is an object exactly when the functor is an opfibration in the sense of
Grothendieck, that is, when its opposite is a fibered category. -/
theorem exists_vertex_nerveMap_iff {C D : Type u} [SmallCategory C] [SmallCategory D]
    (F : C ⥤ D) : (∃ v, toOver v = Over.mk (nerveMap F)) ↔ F.op.IsFibered :=
  (exists_toOver_eq_iff _).trans
    (Checks.CoCartesianFibration.isCoCartesianFibration_nerveMap_iff_isFibered F)

open FoundationalLemmas.CoCartesianExamples in
/-- The arrows of a category, over their targets, are an object. -/
theorem exists_vertex_arrow (C : Type u) [SmallCategory C] :
    ∃ v, toOver v = Over.mk (nerveMap (Arrow.rightFunc : Arrow C ⥤ C)) := by
  refine (exists_toOver_eq_iff _).2 ⟨innerFibration_nerveMap _, fun x f hxf => ?_⟩
  obtain ⟨c, b, w, rfl⟩ := ComposableArrows.mk₁_surjective f
  obtain ⟨a, rfl⟩ := ComposableArrows.mk₀_surjective x
  obtain rfl : c = a.right := congrArg (fun s : ComposableArrows C 0 => s.obj 0) hxf
  exact ⟨ComposableArrows.mk₁ (pushforward a w), ComposableArrows.ext₀ rfl, nerveMap_app_mk₁ _ _,
    (isCoCartesianEdge_rightFunc_iff _).2 (inferInstanceAs (IsIso (𝟙 a.left)))⟩

/-- The inclusion of the point `0` in the nerve of the natural numbers is no object. -/
theorem not_exists_vertex_finVal (hf : Monotone (Fin.val : Fin 1 → ℕ)) :
    ¬ ∃ v, toOver v = Over.mk (nerveMap hf.functor) :=
  fun h => CoCartesianSanity.not_isCoCartesianFibration_nerveMap_finVal 1 Nat.one_pos hf
    ((exists_toOver_eq_iff _).1 h)

/-! ### Edges -/

/-- The map over `S` that an edge of `coCart(S)` is. -/
noncomputable def edgeOver (s : (coCartesianFibrationCategory S) _⦋1⦌) :
    toOver ((coCartesianFibrationCategory S).δ 1 s) ⟶
      toOver ((coCartesianFibrationCategory S).δ 0 s) :=
  ((CoherentNerve.underlying s).map
    (CoherentNerve.edgePath (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2)))).1

/-- The edge of a map of coCartesian fibrations. -/
noncomputable def edge {X Y : (coCartesianSubcategory S).Obj} (g : X ⟶ Y) :
    (coCartesianFibrationCategory S) _⦋1⦌ :=
  (CoherentNerve.ofNerve (coCartesianSubcategory S).Obj).app (op ⦋1⦌) (ComposableArrows.mk₁ g)

/-- The map that an edge is carries coCartesian edges to coCartesian edges. -/
theorem edgeOver_preserves (s : (coCartesianFibrationCategory S) _⦋1⦌)
    (e : (toOver ((coCartesianFibrationCategory S).δ 1 s)).left _⦋1⦌)
    (he : IsCoCartesianEdge (toOver ((coCartesianFibrationCategory S).δ 1 s)).hom e) :
    IsCoCartesianEdge (toOver ((coCartesianFibrationCategory S).δ 0 s)).hom
      ((edgeOver s).left.app _ e) :=
  (homEquiv'_mem_coCartesianMappingSpace_iff _).1 ((CoherentNerve.underlying s).map
    (CoherentNerve.edgePath (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2)))).2 e he

/-- A map of coCartesian fibrations over `S` is an edge exactly when it carries coCartesian
edges to coCartesian edges. -/
theorem exists_edge_iff {X Y : Over S} (hX : IsCoCartesianFibration X.hom)
    (hY : IsCoCartesianFibration Y.hom) (F : X ⟶ Y) :
    (∃ (s : (coCartesianFibrationCategory S) _⦋1⦌)
        (h₁ : toOver ((coCartesianFibrationCategory S).δ 1 s) = X)
        (h₀ : toOver ((coCartesianFibrationCategory S).δ 0 s) = Y),
        eqToHom h₁.symm ≫ edgeOver s ≫ eqToHom h₀ = F) ↔
      ∀ e : X.left _⦋1⦌, IsCoCartesianEdge X.hom e → IsCoCartesianEdge Y.hom (F.left.app _ e) := by
  constructor
  · rintro ⟨s, rfl, rfl, rfl⟩
    simpa using edgeOver_preserves s
  · intro h
    let g : @Quiver.Hom (coCartesianSubcategory S).Obj _ ⟨X, hX⟩ ⟨Y, hY⟩ :=
      ⟨F, (homEquiv'_mem_coCartesianMappingSpace_iff F).2 h⟩
    refine ⟨edge g, rfl, rfl, ?_⟩
    refine (Category.id_comp _).trans ((Category.comp_id _).trans ?_)
    exact congrArg Subtype.val (CoherentNerve.underlying_ofOrderFunctor_map_edgePath
      (CoherentNerve.down.{u} 1 ⋙ ComposableArrows.mk₁ g) ⟨0⟩ ⟨1⟩ (Fin.zero_le (1 : Fin 2)))

/-- The map `[2] → [1]` with fibres `{0}` and `{1, 2}`. -/
def collapse (i : Fin 3) : Fin 2 :=
  if i = 0 then 0 else 1

/-- The collapse is monotone. -/
theorem monotone_collapse : Monotone collapse := by
  unfold collapse Monotone
  decide

/-- The nerve of the collapse, over `[1]`. -/
def collapseOver : Over (nerve (Fin 2)) :=
  Over.mk (nerveMap monotone_collapse.functor)

/-- The collapse is a coCartesian fibration. -/
theorem isCoCartesianFibration_collapseOver : IsCoCartesianFibration collapseOver.hom := by
  refine (CoCartesianSanity.isCoCartesianFibration_nerveMap_monotone_iff _ monotone_collapse).2 ?_
  unfold collapse
  decide

/-- A section of the collapse, sending `1` to `a`. -/
def sectionTo (a : Fin 3) (i : Fin 2) : Fin 3 :=
  if i = 0 then 0 else a

/-- The sections are monotone. -/
theorem monotone_sectionTo (a : Fin 3) : Monotone (sectionTo a) := by
  revert a
  unfold sectionTo Monotone
  decide

/-- The section of the collapse with value `a` at `1`, as a map over `[1]`. -/
def sectionOver (a : Fin 3) (ha : a ≠ 0) : Over.mk (𝟙 (nerve (Fin 2))) ⟶ collapseOver :=
  Over.homMk (nerveMap (monotone_sectionTo a).functor) (by
    change nerveMap (monotone_sectionTo a).functor ≫ nerveMap monotone_collapse.functor = 𝟙 _
    ext n x i
    change (collapse (sectionTo a (x.obj i))).val = (x.obj i).val
    revert ha
    generalize x.obj i = k
    revert k a
    unfold collapse sectionTo
    decide)

/-- Of the two sections of the collapse the one through `2` is no edge of `coCart([1])`, as it
moves a coCartesian edge to one that is not, and the one through `1` is an edge. -/
theorem sectionOver_edges :
    (¬ ∃ (s : (coCartesianFibrationCategory (nerve (Fin 2))) _⦋1⦌)
        (h₁ : toOver ((coCartesianFibrationCategory _).δ 1 s) = Over.mk (𝟙 (nerve (Fin 2))))
        (h₀ : toOver ((coCartesianFibrationCategory _).δ 0 s) = collapseOver),
        eqToHom h₁.symm ≫ edgeOver s ≫ eqToHom h₀ = sectionOver 2 (by decide)) ∧
    ∃ (s : (coCartesianFibrationCategory (nerve (Fin 2))) _⦋1⦌)
        (h₁ : toOver ((coCartesianFibrationCategory _).δ 1 s) = Over.mk (𝟙 (nerve (Fin 2))))
        (h₀ : toOver ((coCartesianFibrationCategory _).δ 0 s) = collapseOver),
        eqToHom h₁.symm ≫ edgeOver s ≫ eqToHom h₀ = sectionOver 1 (by decide) := by
  have hid : IsCoCartesianFibration (Over.mk (𝟙 (nerve (Fin 2)))).hom :=
    CoCartesianSanity.isCoCartesianFibration_of_isIso (𝟙 (nerve (Fin 2)))
  rw [exists_edge_iff hid isCoCartesianFibration_collapseOver,
    exists_edge_iff hid isCoCartesianFibration_collapseOver]
  refine ⟨fun h => ?_, fun e he => ?_⟩
  · have h' : IsCoCartesianEdge (nerveMap monotone_collapse.functor)
        ((nerveMap (monotone_sectionTo 2).functor).app _
          (ComposableArrows.mk₁ (homOfLE (Fin.zero_le (1 : Fin 2))))) :=
      h (ComposableArrows.mk₁ (homOfLE (Fin.zero_le (1 : Fin 2)))) (isCoCartesianEdge_id _)
    rw [nerveMap_app_mk₁] at h'
    exact absurd ((CoCartesianSanity.isCoCartesianEdge_nerveMap_monotone_iff _ monotone_collapse
      (Fin.zero_le (2 : Fin 3))).1 h' 1 (Fin.zero_le _) (by decide)) (by decide)
  · obtain ⟨a, b, w, rfl⟩ := ComposableArrows.mk₁_surjective e
    change IsCoCartesianEdge (nerveMap monotone_collapse.functor)
        ((nerveMap (monotone_sectionTo 1).functor).app _ (ComposableArrows.mk₁ w))
    rw [nerveMap_app_mk₁]
    refine (CoCartesianSanity.isCoCartesianEdge_nerveMap_monotone_iff _ monotone_collapse
      (monotone_sectionTo 1 (leOfHom w))).2 ?_
    have hab : a ≤ b := leOfHom w
    clear he w hid
    revert hab
    unfold collapse sectionTo
    revert a b
    decide

/-- The map `F` over `S` *is an edge* of the infinity-category of coCartesian fibrations. -/
def IsEdge {S : SSet.{u}} {X Y : Over S} (F : X ⟶ Y) : Prop :=
  ∃ (s : (coCartesianFibrationCategory S) _⦋1⦌)
    (h₁ : toOver ((coCartesianFibrationCategory S).δ 1 s) = X)
    (h₀ : toOver ((coCartesianFibrationCategory S).δ 0 s) = Y),
    eqToHom h₁.symm ≫ edgeOver s ≫ eqToHom h₀ = F

/-- In short: the section through `2` is no edge and the one through `1` is an edge. -/
theorem isEdge_sectionOver :
    ¬ IsEdge (sectionOver 2 (by decide)) ∧ IsEdge (sectionOver 1 (by decide)) :=
  sectionOver_edges

/-- Two edges with common ends are homotopic exactly when the maps are joined by an invertible
edge of the complex of maps over `S`. -/
theorem exists_triangle_iff {X Y : (coCartesianSubcategory S).Obj} (g₀ g₁ : X ⟶ Y) :
    (∃ σ : (coCartesianFibrationCategory S) _⦋2⦌,
        (coCartesianFibrationCategory S).δ 0 σ = edge (𝟙 Y) ∧
        (coCartesianFibrationCategory S).δ 1 σ = edge g₀ ∧
        (coCartesianFibrationCategory S).δ 2 σ = edge g₁) ↔
      ∃ e : Edge (X := sHom X.1 Y.1) (homEquiv' X.1 Y.1 g₀.1) (homEquiv' X.1 Y.1 g₁.1),
        IsInvertibleEdge e := by
  refine (CoherentNerve.exists_two_simplex_iff g₀ g₁).trans ⟨?_, ?_⟩
  · rintro ⟨e, h₁, h₀⟩
    exact ⟨Edge.mk e.1 (congrArg Subtype.val h₁) (congrArg Subtype.val h₀),
      isInvertibleEdge_of_edge_eq (by rfl) ((mem_core_obj_one_iff _ _).1 e.2.1)⟩
  · rintro ⟨e, he⟩
    refine ⟨⟨e.edge, (mem_core_obj_one_iff _ _).2 (isInvertibleEdge_of_edge_eq (by rfl) he),
      fun v => ?_⟩, Subtype.ext e.src_eq, Subtype.ext e.tgt_eq⟩
    have hv : v = SimplexCategory.δ 1 ∨ v = SimplexCategory.δ 0 := by
      rcases Fin.exists_fin_two.1 ⟨v.toOrderHom (0 : Fin 1), rfl⟩ with h | h
      · left
        ext k
        fin_cases k
        exact congrArg Fin.val h
      · right
        ext k
        fin_cases k
        exact congrArg Fin.val h
    rcases hv with rfl | rfl
    · exact (congrArg (fun z => PreservesCoCartesianEdges ((homEquiv' X.1 Y.1).symm z))
        e.src_eq).mpr (((homEquiv' X.1 Y.1).symm_apply_apply g₀.1).symm ▸
          (homEquiv'_mem_coCartesianMappingSpace_iff _).1 g₀.2)
    · exact (congrArg (fun z => PreservesCoCartesianEdges ((homEquiv' X.1 Y.1).symm z))
        e.tgt_eq).mpr (((homEquiv' X.1 Y.1).symm_apply_apply g₁.1).symm ▸
          (homEquiv'_mem_coCartesianMappingSpace_iff _).1 g₁.2)

/-! ### Mapping spaces -/

/-- The mapping complex of two objects is the largest Kan complex of maps over `S` that keep
coCartesian edges coCartesian: it is a Kan complex, and it contains every Kan subcomplex of the
complex of maps whose vertices are such maps. -/
theorem mappingSpace_largest_kan (v w : (coCartesianFibrationCategory S) _⦋0⦌) :
    KanComplex (coCartesianMappingSpace (toOver v) (toOver w) : SSet.{u}) ∧
      ∀ A : (sHom (toOver v) (toOver w)).Subcomplex, KanComplex (A : SSet.{u}) →
        (∀ F : toOver v ⟶ toOver w, homEquiv' _ _ F ∈ A.obj (op ⦋0⦌) →
          ∀ e : (toOver v).left _⦋1⦌, IsCoCartesianEdge (toOver v).hom e →
            IsCoCartesianEdge (toOver w).hom (F.left.app _ e)) →
        A ≤ coCartesianMappingSpace (toOver v) (toOver w) := by
  refine ⟨Straightening.kanComplex_coCartesianMappingSpace _
      ((exists_toOver_eq_iff _).1 ⟨w, rfl⟩), fun A hA hv n a ha =>
    ⟨range_le_core_of_kanComplex A.ι n ⟨⟨a, ha⟩, rfl⟩, fun k => ?_⟩⟩
  exact hv _ (((homEquiv' (toOver v) (toOver w)).apply_symm_apply _).symm ▸ A.map k.op ha)

/-- `coCart(S)` is a quasicategory. -/
theorem quasicategory_coCartesianFibrationCategory (S : SSet.{u}) :
    (coCartesianFibrationCategory S).Quasicategory :=
  Straightening.quasicategory_coCartesianFibrationCategory S

/-! ### The point -/

/-- Every ∞-category is the total space of an object over the point, also one that is no
Kan complex. -/
theorem exists_vertex_point (C : CatObj.{u}) :
    ∃ v : (coCartesianFibrationCategory (Δ[0] : SSet.{u})) _⦋0⦌, (toOver v).left = C.carrier :=
  ⟨vertex (Straightening.pointObject C), rfl⟩

/-- Over a point `coCart` is isomorphic to the ∞-category of ∞-categories. -/
theorem isIso_pointCoCartesianFibrationsToCatInfty :
    IsIso pointCoCartesianFibrationsToCatInfty.{u} :=
  Straightening.isIso_pointCoCartesianFibrationsToCatInfty

/-- An object over the point is sent to its total space. -/
theorem point_obj (v : (coCartesianFibrationCategory (Δ[0] : SSet.{u})) _⦋0⦌) :
    (CatInfty.obj (pointCoCartesianFibrationsToCatInfty.app _ v)).obj = (toOver v).left :=
  rfl

/-- The coCartesian edges of a fibration over the point are the equivalences of its value: with
them marked, the value is a fibrant marked simplicial set. -/
theorem isCoCartesianEdge_point_iff (v : (coCartesianFibrationCategory (Δ[0] : SSet.{u})) _⦋0⦌)
    (e : (toOver v).left _⦋1⦌) :
    IsCoCartesianEdge (toOver v).hom e ↔ IsInvertibleEdge
      (X := (CatInfty.obj (pointCoCartesianFibrationsToCatInfty.app _ v)).obj) (Edge.mk' e) := by
  have := SSet.ChainColimit.quasicategory_stdSimplex.{u} 0
  have hv : IsCoCartesianFibration (toOver v).hom := (exists_toOver_eq_iff _).1 ⟨v, rfl⟩
  have := hv.1
  have : Quasicategory (toOver v).left := quasicategory_of_innerFibration (toOver v).hom
  refine ⟨fun he => CoreKan.isInvertibleEdge_of_invStruct (he.invStruct_of_degenerate
    (s := stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))
    (stdSimplex.objEquiv.injective (Subsingleton.elim _ _))).some, fun he => ?_⟩
  have he' : IsInvertibleEdge (X := (toOver v).left) (Edge.mk' e) := he
  exact isCoCartesianEdge_of_isInvertibleEdge hv.1 (Edge.mk' e)
    ⟨he'.nonempty_invStruct.some.ofEq rfl⟩

/-- A map over the point is sent to the functor between the total spaces that it is. -/
theorem point_functor (s : (coCartesianFibrationCategory (Δ[0] : SSet.{u})) _⦋1⦌) :
    (CatInfty.functor (Edge.mk' (pointCoCartesianFibrationsToCatInfty.app _ s))).hom =
      (edgeOver s).left :=
  rfl

open ClassifyingFibrationSanity in
/-- The value at a fibration over the point is the ∞-category that classifies it: the functor
from the point to `Cat_∞` at a vertex `x` classifies the fibration exactly when `x` is equivalent
to this value. -/
theorem classifies_point_iff (v : (coCartesianFibrationCategory (Δ[0] : SSet.{u})) _⦋0⦌)
    (x : CatInfty.{u} _⦋0⦌) :
    (∃ e : catElements (SSet.const x) ⟶ (toOver v).left,
        IsClassifyingEquivalence (SSet.const x) (toOver v).hom e) ↔
      ∃ f : Edge (pointCoCartesianFibrationsToCatInfty.app _ v) x, IsInvertibleEdge f := by
  have := SSet.ChainColimit.quasicategory_stdSimplex.{u} 0
  have hv : IsCoCartesianFibration (toOver v).hom := (exists_toOver_eq_iff _).1 ⟨v, rfl⟩
  have key : ∀ y : CatInfty.{u} _⦋0⦌, (∃ f : Edge (pointCoCartesianFibrationsToCatInfty.app _ v) y,
      IsInvertibleEdge f) → ∃ e : catElements (SSet.const y) ⟶ (toOver v).left,
        IsClassifyingEquivalence (SSet.const y) (toOver v).hom e := by
    rintro y ⟨f, hf⟩
    obtain ⟨g, hg, -⟩ := (((CatTransfer.isEquivalence_functor hf).comp
      (isEquivalence_inclusion_pt (SSet.const y))).isEquivalenceOver hv
        (isCoCartesianFibration_proj (SSet.const y))
          (stdSimplex.isTerminalObj₀.hom_ext _ _)).exists_inverse hv
    exact ⟨g, hv, hg⟩
  refine ⟨fun ⟨e, he⟩ => ?_, key x⟩
  obtain ⟨e', he'⟩ := key _ ⟨Edge.id _, isInvertibleEdge_id _⟩
  obtain ⟨H, h₀, h₁, hH⟩ := areNaturallyEquivalent_of_isClassifyingEquivalence he' he
  have hx : ∀ y : CatInfty.{u} _⦋0⦌,
      (SSet.const y : SSet.uliftFunctor.{u + 1, u}.obj (Δ[0] : SSet.{u}) ⟶ CatInfty.{u}).app
        (op ⦋0⦌) ⟨pt⟩ = y := fun y => by simp
  exact ⟨Edge.mk _
      ((δ_one_component H ⟨pt⟩).trans ((congrArg (fun f => f.app _ ⟨pt⟩) h₀).trans (hx _)))
      ((δ_zero_component H ⟨pt⟩).trans ((congrArg (fun f => f.app _ ⟨pt⟩) h₁).trans (hx x))),
    isInvertibleEdge_of_edge_eq (f := Edge.mk' _) rfl (hH ⟨pt⟩)⟩

/-- The evaluation of maps out of the point. -/
def evalPoint (B : SSet.{u}) : sHom (Δ[0] : SSet.{u}) B ⟶ B where
  app n := ↾fun σ => (σ.app n (𝟙 _)) (stdSimplex.objEquiv.symm (n.unop.const ⦋0⦌ 0))
  naturality {m k} θ := by
    refine ConcreteCategory.hom_ext _ _ fun σ => ?_
    have h := ConcreteCategory.congr_hom (σ.naturality θ (𝟙 _))
      (stdSimplex.objEquiv.symm (m.unop.const ⦋0⦌ 0))
    refine Eq.trans ?_ h
    change σ.app k (θ ≫ 𝟙 k) _ = σ.app k (𝟙 m ≫ θ) _
    rw [Category.comp_id, Category.id_comp]
    exact congrArg (σ.app k θ) (stdSimplex.objEquiv.injective (Subsingleton.elim _ _))

/-- The two points of `[1]`, as maps of fibrations over the point, are not homotopic: the
transformation between them is not invertible. -/
theorem not_homotopic_points :
    let A := Straightening.pointObject ⟨(Δ[0] : SSet.{0}), SSet.ChainColimit.quasicategory_stdSimplex 0⟩
    let B := Straightening.pointObject ⟨nerve (Fin 2), inferInstance⟩
    ∃ g₀ g₁ : A ⟶ B,
      (∃ e : (sHom A.1.left B.1.left) _⦋1⦌,
        (sHom A.1.left B.1.left).δ 1 e = homEquiv' _ _ g₀.1.left ∧
          (sHom A.1.left B.1.left).δ 0 e = homEquiv' _ _ g₁.1.left) ∧
      ¬ ∃ σ : (coCartesianFibrationCategory (Δ[0] : SSet.{0})) _⦋2⦌,
        (coCartesianFibrationCategory _).δ 0 σ = edge (𝟙 B) ∧
        (coCartesianFibrationCategory _).δ 1 σ = edge g₀ ∧
        (coCartesianFibrationCategory _).δ 2 σ = edge g₁ := by
  intro A B
  let F : Fin 2 → (A.1 ⟶ B.1) := fun i =>
    Over.homMk (SSet.const (nerveEquiv.symm i)) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  let g : Fin 2 → (A ⟶ B) := fun i =>
    ⟨F i, (homEquiv'_mem_coCartesianMappingSpace_iff _).2 fun e he =>
      Straightening.preservesCoCartesianEdges_of_point A.2 B.2 _ e he⟩
  refine ⟨g 0, g 1, ⟨?e, ?_, ?_⟩, fun h => ?_⟩
  case e =>
    exact {
      app := fun m θ => ↾fun _ =>
        (nerve (Fin 2)).map θ (ComposableArrows.mk₁ (homOfLE (Fin.zero_le (1 : Fin 2))))
      naturality := fun φ θ => by
        ext x
        exact Functor.map_comp_apply _ θ φ _ }
  · refine Functor.HomObj.ext (funext fun m => funext fun θ => ?_)
    ext x
    refine ComposableArrows.ext (C := Fin 2) (fun i => ?_) (fun i hi => Subsingleton.elim _ _)
    exact congrArg (ComposableArrows.mk₁ (homOfLE (Fin.zero_le (1 : Fin 2)))).obj
      (congrArg (SimplexCategory.δ (1 : Fin 2)).toOrderHom
        (Subsingleton.elim (α := Fin 1) (θ.unop.toOrderHom i) 0))
  · refine Functor.HomObj.ext (funext fun m => funext fun θ => ?_)
    ext x
    refine ComposableArrows.ext (C := Fin 2) (fun i => ?_) (fun i hi => Subsingleton.elim _ _)
    exact congrArg (ComposableArrows.mk₁ (homOfLE (Fin.zero_le (1 : Fin 2)))).obj
      (congrArg (SimplexCategory.δ (0 : Fin 2)).toOrderHom
        (Subsingleton.elim (α := Fin 1) (θ.unop.toOrderHom i) 0))
  · obtain ⟨e, he⟩ := (exists_triangle_iff _ _).1 h
    obtain ⟨G, -, -, -⟩ := (he.map (SSet.overSHomFibre A.1 B.1).ι).map (evalPoint (nerve (Fin 2)))
    have hle := leOfHom (G.edge.map' 0 1)
    have h0 : G.edge.obj 0 = (1 : Fin 2) :=
      congrArg (fun c : ComposableArrows (Fin 2) 0 => c.obj 0) G.src_eq
    have h1 : G.edge.obj 1 = (0 : Fin 2) :=
      congrArg (fun c : ComposableArrows (Fin 2) 0 => c.obj 0) G.tgt_eq
    exact absurd (h0.symm.trans_le (hle.trans_eq h1)) (by decide)

/-- A transformation leads from the map `g₀` of fibrations over the point to `g₁`. -/
def HasTransformation {A B : (coCartesianSubcategory (Δ[0] : SSet.{u})).Obj} (g₀ g₁ : A ⟶ B) :
    Prop :=
  ∃ e : (sHom A.1.left B.1.left) _⦋1⦌, (sHom A.1.left B.1.left).δ 1 e = homEquiv' _ _ g₀.1.left ∧
    (sHom A.1.left B.1.left).δ 0 e = homEquiv' _ _ g₁.1.left

/-- Two maps of fibrations over the point are homotopic edges of `coCart`. -/
def AreHomotopic {A B : (coCartesianSubcategory (Δ[0] : SSet.{u})).Obj} (g₀ g₁ : A ⟶ B) : Prop :=
  ∃ σ : (coCartesianFibrationCategory (Δ[0] : SSet.{u})) _⦋2⦌,
    (coCartesianFibrationCategory _).δ 0 σ = edge (𝟙 B) ∧
      (coCartesianFibrationCategory _).δ 1 σ = edge g₀ ∧
      (coCartesianFibrationCategory _).δ 2 σ = edge g₁

/-- In short: two maps with a transformation between them need not be homotopic. -/
theorem exists_hasTransformation_not_areHomotopic :
    ∃ (A B : (coCartesianSubcategory (Δ[0] : SSet.{0})).Obj) (g₀ g₁ : A ⟶ B),
      HasTransformation g₀ g₁ ∧ ¬ AreHomotopic g₀ g₁ :=
  ⟨_, _, not_homotopic_points⟩

/-- A simplex of `B`, as a simplex of maps out of the point. -/
def fromPoint (B : SSet.{u}) : B ⟶ sHom (Δ[0] : SSet.{u}) B where
  app n := ↾fun b =>
    { app := fun m θ => ↾fun _ => B.map θ b
      naturality := fun φ θ => by
        ext x
        exact Functor.map_comp_apply B θ φ b }
  naturality n n' g := by
    ext b
    refine Functor.HomObj.ext (funext fun m => funext fun θ => ?_)
    ext x
    exact (Functor.map_comp_apply B g θ b).symm

/-- The two objects of the walking isomorphism, as maps of fibrations over the point, are
different and homotopic: `coCart` is not the nerve of a category of fibrations. -/
theorem homotopic_ne :
    let A := Straightening.pointObject ⟨(Δ[0] : SSet.{0}), SSet.ChainColimit.quasicategory_stdSimplex 0⟩
    let B := Straightening.pointObject ⟨nerve (Codiscrete Bool), inferInstance⟩
    ∃ g₀ g₁ : A ⟶ B, g₀ ≠ g₁ ∧
      ∃ σ : (coCartesianFibrationCategory (Δ[0] : SSet.{0})) _⦋2⦌,
        (coCartesianFibrationCategory _).δ 0 σ = edge (𝟙 B) ∧
        (coCartesianFibrationCategory _).δ 1 σ = edge g₀ ∧
        (coCartesianFibrationCategory _).δ 2 σ = edge g₁ := by
  intro A B
  let F : Bool → (A.1 ⟶ B.1) := fun b =>
    Over.homMk (SSet.const (nerveEquiv.symm (Codiscrete.mk b)))
      (stdSimplex.isTerminalObj₀.hom_ext _ _)
  let g : Bool → (A ⟶ B) := fun b =>
    ⟨F b, (homEquiv'_mem_coCartesianMappingSpace_iff _).2 fun e he =>
      Straightening.preservesCoCartesianEdges_of_point A.2 B.2 _ e he⟩
  refine ⟨g false, g true, fun h => ?_, (exists_triangle_iff _ _).2 ?_⟩
  · have h' := congrArg (fun k : A ⟶ B =>
      ((k.1.left.app (op ⦋0⦌) (stdSimplex.objEquiv.symm (𝟙 _))).obj 0).as) h
    exact absurd (show false = true from h') (by decide)
  · let E := Edge.mk' ((nerve.edgeMk
      (default : (⟨false⟩ : Codiscrete Bool) ⟶ ⟨true⟩)).edge)
    have hE : IsInvertibleEdge E :=
      (mem_core_obj_one_iff _ _).1 mem_core_nerve_codiscrete_bool.1
    let K := (E.map (fromPoint (nerve (Codiscrete Bool)))).map (Straightening.toOverPoint A.1 B.1)
    have hK : IsInvertibleEdge K := (hE.map _).map _
    refine ⟨Edge.mk K.edge (K.src_eq.trans ?_) (K.tgt_eq.trans ?_),
      isInvertibleEdge_of_edge_eq (by rfl) hK⟩
    · refine Subtype.ext (Functor.HomObj.ext (funext fun m => funext fun θ => ?_))
      ext x
      refine ComposableArrows.ext (C := Codiscrete Bool) (fun i => ?_)
        (fun i hi => Subsingleton.elim _ _)
      exact congrArg (ComposableArrows.mk₁
          (default : (⟨false⟩ : Codiscrete Bool) ⟶ ⟨true⟩)).obj
        (congrArg (SimplexCategory.δ (1 : Fin 2)).toOrderHom
          (Subsingleton.elim (α := Fin 1) (θ.unop.toOrderHom i) 0))
    · refine Subtype.ext (Functor.HomObj.ext (funext fun m => funext fun θ => ?_))
      ext x
      refine ComposableArrows.ext (C := Codiscrete Bool) (fun i => ?_)
        (fun i hi => Subsingleton.elim _ _)
      exact congrArg (ComposableArrows.mk₁
          (default : (⟨false⟩ : Codiscrete Bool) ⟶ ⟨true⟩)).obj
        (congrArg (SimplexCategory.δ (0 : Fin 2)).toOrderHom
          (Subsingleton.elim (α := Fin 1) (θ.unop.toOrderHom i) 0))

/-! ### Pullback and fibres -/

variable (f : T ⟶ S)

/-- Pullback sends a fibration to the fibre product. -/
theorem toOver_pullback (v : (coCartesianFibrationCategory S) _⦋0⦌) :
    toOver ((coCartesianFibrationPullback f).app _ v) = pullbackOver f (toOver v) :=
  rfl

/-- Pullback sends a map to `(x, t) ↦ (g x, t)`. -/
theorem edgeOver_pullback (s : (coCartesianFibrationCategory S) _⦋1⦌)
    (n : SimplexCategoryᵒᵖ)
    (p : (toOver ((coCartesianFibrationCategory T).δ 1
      ((coCartesianFibrationPullback f).app _ s))).left.obj n) :
    ((edgeOver ((coCartesianFibrationPullback f).app _ s)).left.app n p).1 =
      ((edgeOver s).left.app n p.1.1, p.1.2) := by
  have h : (CoherentNerve.underlying ((coCartesianFibrationPullback f).app _ s)).map
      (CoherentNerve.edgePath (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2))) =
      (CoherentNerve.underlying (coCartesianPullbackFunctor f)).map
        ((CoherentNerve.underlying s).map
          (CoherentNerve.edgePath (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2)))) :=
    CoherentNerve.underlying_comp_map _ _ _
  unfold edgeOver
  rw [h, CoherentNerve.underlying_map]
  rfl

/-- Pulling back along an identity gives an isomorphic fibration. -/
theorem nonempty_pullback_id_iso (v : (coCartesianFibrationCategory S) _⦋0⦌) :
    Nonempty (toOver ((coCartesianFibrationPullback (𝟙 S)).app _ v) ≅ toOver v) := by
  have h : IsIso ((fibreProduct (𝟙 S) (toOver v)).ι ≫ fst (toOver v).left S) :=
    (isPullback_fibreProduct (𝟙 S) (toOver v)).isIso_fst_of_isIso
  exact ⟨Over.isoMk (@asIso _ _ _ _ _ h)
    ((isPullback_fibreProduct (𝟙 S) (toOver v)).w.trans (Category.comp_id _))⟩

/-- The vertices of the fibre at `s` are the vertices of the total space over `s`. -/
theorem fibreAt_vertices (v : (coCartesianFibrationCategory S) _⦋0⦌) (s : S _⦋0⦌) :
    Nonempty ((fibreAt v s) _⦋0⦌ ≃
      {x : (toOver v).left _⦋0⦌ // (toOver v).hom.app _ x = s}) :=
  ⟨Equiv.subtypeEquivRight fun _ => vertex_mem_fibre_iff _ _ _⟩

/-- The fibre is the pullback to the point, read as an ∞-category. -/
theorem nonempty_fibreAt_iso (v : (coCartesianFibrationCategory S) _⦋0⦌) (s : S _⦋0⦌) :
    Nonempty (fibreAt v s ≅ (CatInfty.obj (pointCoCartesianFibrationsToCatInfty.app _
      ((coCartesianFibrationPullback (SSet.const s : Δ[0] ⟶ S)).app _ v))).obj) :=
  ⟨{hom := Subcomplex.lift (lift (InfinityCat.fibre (toOver v).hom s).ι
        (stdSimplex.isTerminalObj₀.from _)) (by
      rintro n _ ⟨x, rfl⟩
      exact ConcreteCategory.congr_hom (congr_app (fibre_ι_comp (toOver v).hom s) n) x)
    inv := Subcomplex.lift
      ((fibreProduct (SSet.const s : Δ[0] ⟶ S) (toOver v)).ι ≫ fst _ _)
      (range_le_fibre _ s _ (by ext n p; exact p.2))
    hom_inv_id := by ext n x; rfl
    inv_hom_id := by
      ext n x
      exact Subtype.ext (Prod.ext rfl (stdSimplex.objEquiv.injective (Subsingleton.elim _ _))) }⟩

/-- The fibre of an object is an ∞-category. -/
theorem quasicategory_fibreAt (v : (coCartesianFibrationCategory S) _⦋0⦌) (s : S _⦋0⦌) :
    (fibreAt v s).Quasicategory :=
  have := (CatInfty.obj (pointCoCartesianFibrationsToCatInfty.app _
      ((coCartesianFibrationPullback (SSet.const s : Δ[0] ⟶ S)).app _ v))).property
  quasicategory_of_iso (nonempty_fibreAt_iso v s).some.symm

/-- A map of fibrations that keeps coCartesian edges coCartesian is an equivalence as soon as it is
one on the fibres. -/
theorem isEquivalence_edgeOver [Quasicategory S] (s : (coCartesianFibrationCategory S) _⦋1⦌)
    (h : ∀ x : S _⦋0⦌, IsEquivalence (X := fibreAt ((coCartesianFibrationCategory S).δ 1 s) x)
      (Y := fibreAt ((coCartesianFibrationCategory S).δ 0 s) x)
      (fibreMap (edgeOver s).left (Over.w (edgeOver s)) x)) :
    IsEquivalence (edgeOver s).left := by
  have hX := (exists_toOver_eq_iff _).1 ⟨(coCartesianFibrationCategory S).δ 1 s, rfl⟩
  have hY := (exists_toOver_eq_iff _).1 ⟨(coCartesianFibrationCategory S).δ 0 s, rfl⟩
  have := hX.1
  have := hY.1
  have := quasicategory_of_innerFibration (toOver ((coCartesianFibrationCategory S).δ 1 s)).hom
  have := quasicategory_of_innerFibration (toOver ((coCartesianFibrationCategory S).δ 0 s)).hom
  exact (isEquivalenceOver_of_fibreMap hY hX (Over.w (edgeOver s)) (edgeOver_preserves s)
    h).isEquivalence

/-- The fibre of a pullback at `t` is the fibre at `f t`. -/
theorem nonempty_fibreAt_pullback_iso (v : (coCartesianFibrationCategory S) _⦋0⦌) (t : T _⦋0⦌) :
    Nonempty (fibreAt ((coCartesianFibrationPullback f).app _ v) t ≅
      fibreAt v (f.app _ t)) :=
  ⟨{hom := Subcomplex.lift ((InfinityCat.fibre (pullbackOver f (toOver v)).hom t).ι ≫
        (fibreProduct f (toOver v)).ι ≫ fst _ _)
      (range_le_fibre _ _ _ (by
        ext n x
        have h : x.1.1.2 = T.map (SimplexCategory.const n.unop ⦋0⦌ 0).op t := by
          obtain ⟨g, hg⟩ := (Subcomplex.mem_ofSimplex_obj_iff t _).1 x.2
          obtain rfl := Subsingleton.elim g (SimplexCategory.const _ _ 0)
          exact hg.symm
        exact (x.1.2.trans (congrArg (f.app n) h)).trans
          (NatTrans.naturality_apply f (SimplexCategory.const n.unop ⦋0⦌ 0).op t)))
    inv := Subcomplex.lift (Subcomplex.lift (lift (InfinityCat.fibre (toOver v).hom _).ι
        (SSet.const t)) (by
          rintro n _ ⟨x, rfl⟩
          exact (ConcreteCategory.congr_hom (congr_app (fibre_ι_comp (toOver v).hom _) n) x).trans
            (NatTrans.naturality_apply f (SimplexCategory.const n.unop ⦋0⦌ 0).op t).symm))
      (range_le_fibre _ _ _ rfl)
    hom_inv_id := by
      ext n x
      refine Subtype.ext (Subtype.ext (Prod.ext rfl ?_))
      obtain ⟨g, hg⟩ := (Subcomplex.mem_ofSimplex_obj_iff t _).1 x.2
      obtain rfl := Subsingleton.elim g (SimplexCategory.const _ _ 0)
      exact hg
    inv_hom_id := by ext n x; rfl }⟩

/-- The fibre of the projection of a product with a Kan complex is that complex, so not the
whole total space. -/
theorem fibreAt_fst (K : SSet.{u}) [KanComplex K] (s : S _⦋0⦌) :
    Nonempty (fibreAt (vertex (S := S) ⟨Over.mk (fst S K), isCoCartesianFibration_fst S K⟩) s ≅
      K) :=
  ⟨fibreFstIso S K s⟩

/-- The fibre of the identity of `[1]` at `0` does not contain `1`. -/
theorem fibreAt_id_eq (x : (fibreAt (vertex (S := nerve (Fin 2))
    ⟨Over.mk (𝟙 _), CoCartesianSanity.isCoCartesianFibration_of_isIso (𝟙 _)⟩)
      (nerveEquiv.symm 0)) _⦋0⦌) : x.1 ≠ nerveEquiv.symm (1 : Fin 2) := by
  intro h
  have h' := (vertex_mem_fibre_iff (𝟙 (nerve (Fin 2))) (nerveEquiv.symm 0) x.1).1 x.2
  change x.1 = _ at h'
  exact absurd (nerveEquiv.symm.injective (h.symm.trans h')) (by decide)

end CoCartesianFibrationTests

end InfinityFoundations
