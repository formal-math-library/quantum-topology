/-
Surfaces with marked points, their embeddings and their factorization homology.
-/
import Canon.FactorizationHomology.SurfaceHomology
import Canon.Lemmas.FactorizationHomology.OrthantBoundary
import Canon.Lemmas.FactorizationHomology.PlaneModelMap
import Canon.Lemmas.InfinityCat.CoherentNerveMap
import Canon.Lemmas.InfinityCat.OperadicNerveCells
import Canon.Lemmas.InfinityCat.OperadicNerveInvariant

/-!
# Surfaces with marked points

An oriented surface with marked points is a surface with a finite set of its interior points.
A morphism is an embedding under which a point is marked exactly when its image is.  In the
∞-category `Mkd2Op` a morphism of families moreover hits every marked point of its target, so
that the marked points of the members sent to a member correspond bijectively to the marked
points of that member.

## Main definitions

* `FactorizationHomology.MarkedPointSurface`: an oriented surface with marked points.
* `FactorizationHomology.Mkd2Op`: the symmetric monoidal ∞-category of marked surfaces.
* `FactorizationHomology.Disk2MkdOp`: its full part on disjoint unions of discs, each with no
  marked point or with its centre marked.
* `FactorizationHomology.Mkd2Op.unmarked`: the inclusion of the surfaces without marked point.
* `FactorizationHomology.IsMarkedSurfaceFactorizationHomology`: factorization homology of
  marked surfaces, a left Kan extension from marked discs.
-/

universe u v

open CategoryTheory Simplicial Opposite
open InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace FactorizationHomology

/-- An oriented surface with marked points: a surface together with a finite set of its
interior points.

See more: bzbj-quantum-character-varieties p.13
Convention: only oriented surfaces are treated; the set of marked points is finite. -/
structure MarkedPointSurface : Type (u + 1) where
  /-- The oriented surface. -/
  surface : Surface.{u} false
  /-- The marked points. -/
  marks : Finset surface.carrier
  /-- The marked points are interior points. -/
  not_isBoundaryPoint : ∀ p ∈ marks, ¬ surface.corners.IsBoundaryPoint p

namespace MarkedPointSurface

/-- A morphism of marked surfaces: an embedding under which a point is marked exactly when
its image is. -/
def Hom (X Y : MarkedPointSurface.{u}) : Type u :=
  {f : X.surface ⟶ Y.surface //
    ∀ p, (Surface.forget false).map f p ∈ Y.marks ↔ p ∈ X.marks}

instance instCategory : Category.{u} MarkedPointSurface.{u} where
  Hom := Hom
  id X := ⟨𝟙 X.surface, fun p => by rw [(Surface.forget false).map_id_apply]⟩
  comp f g := ⟨f.1 ≫ g.1, fun p => by
    rw [(Surface.forget false).map_comp_apply]
    exact (g.2 _).trans (f.2 p)⟩

instance instTopologicalSpaceHom (X Y : MarkedPointSurface.{u}) :
    TopologicalSpace (X ⟶ Y) :=
  .induced Subtype.val inferInstance

theorem continuous_val (X Y : MarkedPointSurface.{u}) :
    Continuous fun f : X ⟶ Y => f.1 :=
  continuous_subtype_val

theorem continuous_comp (X Y Z : MarkedPointSurface.{u}) :
    Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2 :=
  Continuous.subtype_mk ((Surface.continuous_comp false _ _ _).comp
    (((continuous_val X Y).comp continuous_fst).prodMk
      ((continuous_val Y Z).comp continuous_snd))) _

/-- The functor to sets. -/
def forget : MarkedPointSurface.{u} ⥤ Type u where
  obj X := X.surface
  map f := (Surface.forget false).map f.1
  map_id X := (Surface.forget false).map_id X.surface
  map_comp f g := (Surface.forget false).map_comp f.1 g.1

/-- A surface with no marked point. -/
def unmarked (S : Surface.{u} false) : MarkedPointSurface.{u} :=
  ⟨S, ∅, fun _ h => absurd h (Finset.notMem_empty _)⟩

/-- The inclusion of surfaces without marked point. -/
def unmarkedFunctor : Surface.{u} false ⥤ MarkedPointSurface.{u} where
  obj := unmarked
  map f := ⟨f, fun _ => iff_of_false (Finset.notMem_empty _) (Finset.notMem_empty _)⟩

theorem continuous_unmarkedFunctor_map (S T : Surface.{u} false) :
    Continuous fun f : S ⟶ T => unmarkedFunctor.map f :=
  Continuous.subtype_mk continuous_id _

/-- The marked plane: the plane with its origin marked. -/
def markedPlane : MarkedPointSurface.{u} :=
  ⟨Surface.plane false, {ModelDisk.ofPlane 0}, fun p _ =>
    ModelDisk.not_isBoundaryPoint_orthant_empty p⟩

/-- The plane with no marked point. -/
abbrev plane : MarkedPointSurface.{u} :=
  unmarked (Surface.plane false)

/-- The marked surface is a finite disjoint union of planes, each with no marked point or
with the origin as its only marked point. -/
def IsDiskUnion (X : MarkedPointSurface.{u}) : Prop :=
  ∃ (k : ℕ) (P : Fin k → MarkedPointSurface.{u}) (φ : ∀ a, P a ⟶ X),
    (∀ a, P a = plane ∨ P a = markedPlane) ∧
      Pairwise (Function.onFun Disjoint fun a => Set.range (forget.map (φ a))) ∧
        ⋃ a, Set.range (forget.map (φ a)) = Set.univ

/-- The category of finite families of marked surfaces. -/
abbrev Families : Type (u + 1) :=
  Fam forget.{u} continuous_comp.{u}

/-- A morphism of families of marked surfaces covers the marked points: every marked point
of a member of the target is in the image of a member sent into it. -/
def CoversMarks {X Y : Families.{u}} (F : X ⟶ Y) : Prop :=
  ∀ (j : Fin Y.1) (q : (Y.2 j).surface), q ∈ (Y.2 j).marks →
    ∃ (i : Fin X.1) (f : X.2 i ⟶ Y.2 j), F.1 i = Sum.inr ⟨j, f⟩ ∧
      q ∈ Set.range (forget.map f)

theorem coversMarks_id (X : Families.{u}) : CoversMarks (𝟙 X) :=
  fun j q _ => ⟨j, 𝟙 _, rfl, ⟨q, forget.map_id_apply (X.2 j) q⟩⟩

/-- The morphisms into families without marked points cover the marked points. -/
theorem coversMarks_of_marks_eq_empty {X Y : Families.{u}} (F : X ⟶ Y)
    (h : ∀ j, (Y.2 j).marks = ∅) : CoversMarks F :=
  fun j q hq => by simp [h j] at hq

end MarkedPointSurface

namespace Mkd2Op

open MarkedPointSurface

/-- The edge of the nerve of marked surfaces covers the marked points: its morphism of
families does. -/
def EdgeCovers (e : (OperadicNerve forget.{u} MarkedPointSurface.continuous_comp.{u}) _⦋1⦌) :
    Prop :=
  CoversMarks ((CoherentNerve.underlying e).map (CoherentNerve.edgePath
    (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2))))

/-- The simplicial subset of the simplices all of whose edges cover the marked points. -/
def coveringSubcomplex :
    (OperadicNerve forget.{u} MarkedPointSurface.continuous_comp.{u}).Subcomplex where
  obj Δ := {x | ∀ e : ⦋1⦌ ⟶ Δ.unop, EdgeCovers ((OperadicNerve _ _).map e.op x)}
  map {Δ Δ'} f x hx e := by
    have h := hx (e ≫ f.unop)
    rw [op_comp, Quiver.Hom.op_unop, Functor.map_comp_apply] at h
    exact h

theorem edgeCovers_edge_iff {X Y : Families.{u}} (F : X ⟶ Y) :
    EdgeCovers (OperadicNerve.edge F) ↔ CoversMarks F :=
  Iff.of_eq (congrArg CoversMarks (CoherentNerve.underlying_ofOrderFunctor_map_edgePath
    (CoherentNerve.down 1 ⋙ ComposableArrows.mk₁ F) ⟨0⟩ ⟨1⟩ (Fin.zero_le (1 : Fin 2))))

theorem edgeCovers_degenerate
    (x : (OperadicNerve forget.{u} MarkedPointSurface.continuous_comp.{u}) _⦋0⦌)
    (e : ⦋1⦌ ⟶ ⦋0⦌) : EdgeCovers ((OperadicNerve _ _).map e.op x) := by
  obtain rfl : e = SimplexCategory.σ (0 : Fin 1) := Subsingleton.elim _ _
  refine (congrArg CoversMarks ((CoherentNerve.underlying_comp_map
    (SimplicialThickening.functor (SimplexCategory.σ (0 : Fin 1)).toOrderHom.uliftMap) x _).trans
    ?_)).mpr (coversMarks_id (family x))
  rw [CoherentNerve.underlying_functor_map_edgePath]
  exact (congrArg (CoherentNerve.underlying x).map (CoherentNerve.edgePath_self _ _)).trans
    ((CoherentNerve.underlying x).map_id _)

theorem mem_zero (x : (OperadicNerve forget.{u} MarkedPointSurface.continuous_comp.{u}) _⦋0⦌) :
    x ∈ coveringSubcomplex.{u}.obj (op ⦋0⦌) :=
  fun e => edgeCovers_degenerate x e

theorem edge_mem {X Y : Families.{u}} (F : X ⟶ Y) (h : CoversMarks F) :
    OperadicNerve.edge F ∈ coveringSubcomplex.{u}.obj (op ⦋1⦌) := fun f => by
  rcases (show f = 𝟙 ⦋1⦌ ∨ ∃ g : ⦋0⦌ ⟶ ⦋1⦌, f = SimplexCategory.σ (0 : Fin 1) ≫ g from by
    rcases eq_or_ne (f.toOrderHom 0) (f.toOrderHom 1) with h | h
    · refine Or.inr ⟨SimplexCategory.const ⦋0⦌ ⦋1⦌ (f.toOrderHom 0), ?_⟩
      ext i
      fin_cases i
      · rfl
      · exact congrArg Fin.val h.symm
    · refine Or.inl (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => Fin.ext ?_)))
      have hm : (f.toOrderHom 0).val ≤ (f.toOrderHom 1).val :=
        f.toOrderHom.monotone (Fin.zero_le (1 : Fin 2))
      have hne : (f.toOrderHom 0).val ≠ (f.toOrderHom 1).val := fun e => h (Fin.ext e)
      have h0 : (f.toOrderHom 0).val < 2 := (f.toOrderHom 0).isLt
      have h1 : (f.toOrderHom 1).val < 2 := (f.toOrderHom 1).isLt
      fin_cases i
      · change (f.toOrderHom 0).val = 0
        omega
      · change (f.toOrderHom 1).val = 1
        omega) with rfl | ⟨g, rfl⟩
  · rw [op_id, Functor.map_id_apply]
    exact (edgeCovers_edge_iff _).2 h
  · rw [op_comp, Functor.map_comp_apply]
    exact edgeCovers_degenerate _ _

/-- The map of nerves that leaves the surfaces without marked point. -/
abbrev unmarkedNerveMap : (Mfld2Op.{u} false).1 ⟶
    OperadicNerve forget.{u} MarkedPointSurface.continuous_comp.{u} :=
  OperadicNerve.nerveMap (U' := forget.{u}) (hC' := continuous_comp.{u})
    (hC := Surface.continuous_comp.{u} false) unmarkedFunctor continuous_unmarkedFunctor_map

/-- The image of a simplex of unmarked surfaces covers the marked points. -/
theorem unmarkedNerveMap_mem {Δ : SimplexCategoryᵒᵖ} (x : (Mfld2Op.{u} false).1.obj Δ) :
    unmarkedNerveMap.app Δ x ∈ coveringSubcomplex.{u}.obj Δ :=
  fun _ => coversMarks_of_marks_eq_empty _ fun _ => rfl

end Mkd2Op

/-- The symmetric monoidal ∞-category `Mfld²_{or,mkd}` of marked surfaces: the target of the left
Kan extension from marked discs in Definition 2.5 of the source, which contains the marked discs
as a full subcategory.  It is given with its map to pointed finite sets: an object is a finite
family of oriented surfaces with marked points, standing for their disjoint union, and a morphism
of families is made of embeddings with disjoint images that preserve and reflect being marked
and together hit every marked point of the target.

See more: bzbj-quantum-character-varieties p.13 ; lurie-ha p.165 ; lurie-ha p.169
Convention: oriented, as in Definition 2.5; embedding spaces have the compact-open topology of `Mfld2Op`; every morphism puts the marks of the members sent to a member in bijection with its marks, as the source asks of discs; in Higher Algebra's form, the coherent nerve of operators over pointed finite sets. -/
def Mkd2Op : Σ X : SSet.{u + 1}, (X ⟶ InfinityCat.NFin.{u + 1}) :=
  ⟨Mkd2Op.coveringSubcomplex,
    Mkd2Op.coveringSubcomplex.ι ≫ OperadicNerve.proj _ _⟩

namespace Mkd2Op

open MarkedPointSurface

/-- The inclusion of the ∞-category of oriented surfaces in that of marked surfaces: the
surfaces without marked point.  Restriction to the unmarked disc is restriction along it.

See more: standard textbooks
Convention: an auxiliary map of simplicial sets, sending a surface to itself with no marked point; it commutes with the maps to pointed finite sets. -/
def unmarked : (Mfld2Op.{u} false).1 ⟶ (Mkd2Op.{u}).1 :=
  CategoryTheory.Subfunctor.lift unmarkedNerveMap
    (fun _ _ ⟨x, h⟩ => h ▸ unmarkedNerveMap_mem x)

/-- The object of the underlying ∞-category that a marked surface is. -/
def vertex (S : MarkedPointSurface.{u}) :
    (InfinityCat.underlying (Mkd2Op.{u}).2 : SSet.{u + 1}) _⦋0⦌ :=
  ⟨⟨OperadicNerve.pt _ _ S, mem_zero _⟩,
    (InfinityCat.vertex_mem_fibre_iff _ _ _).2 (OperadicNerve.proj_pt _ _ S)⟩

end Mkd2Op

/-- The full symmetric monoidal subcategory of `Mkd2Op` on the marked discs: the families
each of whose members is a finite disjoint union of planes without marked point and of planes
whose origin is the marked point.  Its morphisms are those of `Mkd2Op`.

See more: bzbj-quantum-character-varieties p.13
Convention: the discs are oriented, s = or, as in Definition 2.5; morphisms send the marked points bijectively to the marked points, this being part of `Mkd2Op`; with its disjoint union the category is given by its category of operators, an object being a finite family of disjoint unions of discs. -/
def Disk2MkdOp : (Mkd2Op.{u}).1.Subcomplex :=
  InfinityCat.fullSubcomplex (Mkd2Op.{u}).1
    {S | ∀ i, MarkedPointSurface.IsDiskUnion ((family S.1).2 i)}

variable {V : SSet.{u + 1}}

/-- The map `G` is a factorization homology of marked surfaces in the symmetric monoidal
∞-category `q`: its restriction to marked discs is a symmetric monoidal functor, a pair of an
algebra on the plain disc and a module on the marked one; `G` is symmetric monoidal; and at
every marked surface with a small set of points it is a left Kan extension of its restriction
to the marked discs.

See more: bzbj-quantum-character-varieties p.13
Convention: a predicate on `G`, whose restriction to discs is the pair; extended among symmetric monoidal functors, as for ⊗-presentable targets; a Kan extension, so unique, at surfaces with `v`-small sets of points, where the target has colimits: all if `v = u`, all second countable ones for any `v`. -/
def IsMarkedSurfaceFactorizationHomology (q : V ⟶ InfinityCat.NFin.{u + 1})
    (G : (Mkd2Op.{u}).1 ⟶ V) : Prop :=
  InfinityCat.IsSymmetricMonoidal q ∧
    InfinityCat.IsSymMonFunctor ((Disk2MkdOp.{u}).ι ≫ (Mkd2Op.{u}).2) q
      ((Disk2MkdOp.{u}).ι ≫ G) ∧
    InfinityCat.IsSymMonFunctor (Mkd2Op.{u}).2 q G ∧
    ∀ S : MarkedPointSurface.{u}, Small.{v} S.surface →
      InfinityCat.IsLeftKanExtendedAt q (Mkd2Op.{u}).2 Disk2MkdOp.{u} G (Mkd2Op.vertex S)

end FactorizationHomology
