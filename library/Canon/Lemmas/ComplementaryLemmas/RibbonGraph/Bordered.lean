/-
The ribbon diagrams of a surface with boundary and those of its interior.
-/
import Canon.Lemmas.ComplementaryLemmas.RibbonGraph.Fragmentation
import Canon.Lemmas.ComplementaryLemmas.RibbonGraph.Inclusion
import Canon.Lemmas.ComplementaryLemmas.RibbonGraph.IsotopySystem
import Canon.Lemmas.Links3.RibbonGraph.SquareClasses
import Canon.Lemmas.FurtherNotions.BorderedSurface.Equivalence

/-!
# Ribbon diagrams of a surface with boundary and of its interior

For a surface with compact boundary the isotopy classes of ribbon diagrams are those of its
interior, an open surface, for which they form the category `Published3.RibbonIsotopyCat`. In
particular this holds for open surfaces themselves.

## Main definitions

* `ComplementaryLemmas.toOpen`: the functor to the isotopy classes over an open set around the surface.
* `ComplementaryLemmas.fromOpen`: the functor from the isotopy classes over an open subset of the surface.

## Main results

* `ComplementaryLemmas.isomorphic_toIn_iff`: over an open subset, diagrams are isomorphic exactly when
  motions of space and smooth families of diagrams join them.
* `ComplementaryLemmas.full_fromOpen`, `ComplementaryLemmas.essSurj_fromOpen`, `ComplementaryLemmas.faithful_fromOpen`:
  for the interior of a surface with compact boundary, `ComplementaryLemmas.fromOpen` is an equivalence.
-/

open CategoryTheory MonoidalCategory Set TopologicalSpace RibbonGraphB
open FurtherNotions.BorderedSurface hiding fromOpen
open FurtherNotions.RibbonGraphB.SurfaceDiagram (IsDeformationStep)
open Published3 (RibbonIsotopyCat)
open scoped ContDiff Manifold

universe w v u

noncomputable section

namespace ComplementaryLemmas

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
  [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M]
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {S : Set M}
  {X Y : BoundaryIn S C} {U V : Opens M}

/-! ### Over a larger surface -/

/-- Isomorphic diagrams of the surface `S` are joined over every open set that contains `S` by
motions of space and smooth families of diagrams. -/
theorem eqvGen_extend [T2Space M] (h : S ⊆ V) {T T' : DiagramIn X Y} (hT : T.Isomorphic T') :
    Relation.EqvGen (isotopySystem V C).Iso (extend h T) (extend h T') :=
  .rel _ _ (.inl (isomorphic_extend h hT))

/-- The functor from the category of ribbon diagrams of `S` to the isotopy classes over an open set
that contains `S`, which sends a diagram to the class of the same diagram. -/
def toOpen [T2Space M] (h : S ⊆ V) (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] : (inSystem S C).Presented ⥤ RibbonIsotopyCat V C :=
  StackSystem.lift (S := inSystem S C) (fun X => RibbonIsotopyCat.of (extendBoundary h X))
    (fun T => RibbonIsotopyCat.mk (extend h T))
    (fun r => StackSystem.homMk_eq_of_eqvGen (S := isotopySystem V C) (eqvGen_extend h r))
    (fun r => StackSystem.homMk_comp_homMk (S := isotopySystem V C) r)
    fun r => StackSystem.homMk_eq_id (S := isotopySystem V C) r

/-! ### Over an open subset -/

/-- The functor from the isotopy classes over an open set inside `S` to the category of ribbon
diagrams of `S`, which sends the class of a diagram to the morphism of the same diagram. -/
def fromOpen [T2Space M] (h : (U : Set M) ⊆ S) (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] : RibbonIsotopyCat U C ⥤ (inSystem S C).Presented :=
  StackSystem.lift (S := isotopySystem U C) (fun A => (inSystem S C).obj (A.toIn h))
    (fun T => (inSystem S C).homMk (T.toIn h))
    (fun r => StackSystem.homMk_eq_of_iso (S := inSystem S C)
      (r.elim (fun r => r.toIn h) (isomorphic_toIn_of_isDeformationStep h)))
    (fun r => StackSystem.homMk_comp_homMk (S := inSystem S C) r)
    fun r => StackSystem.homMk_eq_id (S := inSystem S C) r

/-- **Surfaces without boundary.** Diagrams of an open set are isomorphic exactly when motions of
space and smooth families of diagrams join them. -/
theorem isomorphic_toIn_iff [T2Space M] {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}
    {F G : SurfaceDiagram U A B} :
    RibbonGraphB.DiagramIn.Isomorphic (F.toIn (S := (U : Set M)) Subset.rfl)
        (G.toIn Subset.rfl) ↔
      Relation.EqvGen (fun F G => F.Isomorphic G ∨ IsDeformationStep F G) F G := by
  refine ⟨fun h => eqvGen_extend (V := U) Subset.rfl h, fun h => ?_⟩
  induction h with
  | rel F G r =>
    exact r.elim (fun r => r.toIn _) (isomorphic_toIn_of_isDeformationStep _)
  | refl F => exact .refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans _ _ _ ih'

/-- Diagrams over the open square are isomorphic exactly when they can be deformed into each
other. -/
theorem isomorphic_toIn_openSquare_iff {A B : Boundary C} {F G : Diagram A B} :
    RibbonGraphB.DiagramIn.Isomorphic
        (F.toSurface.toIn (S := (openSquareOpens : Set (ℝ × ℝ))) Subset.rfl)
        (G.toSurface.toIn Subset.rfl) ↔ F.IsDeformableTo G :=
  isomorphic_toIn_iff.trans ((F.isomorphic_toSurface_iff G).trans
    ⟨FurtherNotions.RibbonIsotopy.isDeformableTo_of_isomorphic, fun h => h.isomorphic⟩)

/-- For an open set the two functors undo each other: its category of ribbon diagrams is that of the
isotopy classes. -/
theorem toOpen_fromOpen [T2Space M] (U : Opens M) (C : Type u) [Category.{v} C]
    [MonoidalCategory C] [RightRigidCategory C] :
    toOpen (S := (U : Set M)) (V := U) Subset.rfl C ⋙ fromOpen Subset.rfl C = 𝟭 _ ∧
      fromOpen (S := (U : Set M)) (U := U) Subset.rfl C ⋙ toOpen Subset.rfl C = 𝟭 _ := by
  constructor
  all_goals
    apply CategoryTheory.Quotient.lift_unique'
    refine Paths.ext_functor (funext fun _ => rfl) fun a b e => ?_
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm

variable [T2Space M]

/-! ### The interior -/

/-- Every morphism between objects of the interior comes from the interior. -/
theorem full_fromOpen
    (hχ : ∀ p ∈ S \ interior S, ∃ χ : PlaneEmbedding M, IsHalfPlane S χ ∧ χ.toFun 0 = p) :
    (fromOpen (U := Opens.interior S) interior_subset C).Full where
  map_surjective {X Y} g := by
    obtain ⟨X, rfl⟩ := StackSystem.obj_bijective (S := isotopySystem (Opens.interior S) C) |>.2 X
    obtain ⟨Y, rfl⟩ := StackSystem.obj_bijective (S := isotopySystem (Opens.interior S) C) |>.2 Y
    obtain ⟨T, rfl⟩ := StackSystem.exists_eq_homMk (S := inSystem S C) exists_isStack_in
      DiagramIn.exists_isVertical (A := X.toIn interior_subset) (B := Y.toIn interior_subset) g
    obtain ⟨D, h⟩ := exists_isomorphic_toIn hχ T
    exact ⟨RibbonIsotopyCat.mk D, (StackSystem.homMk_eq_of_iso (S := inSystem S C) h).symm⟩

/-- Every object of the surface is isomorphic to one of the interior. -/
theorem essSurj_fromOpen
    (hχ : ∀ p ∈ S \ interior S, ∃ χ : PlaneEmbedding M, IsHalfPlane S χ ∧ χ.toFun 0 = p) :
    (fromOpen (U := Opens.interior S) interior_subset C).EssSurj where
  mem_essImage Y := by
    obtain ⟨Y, rfl⟩ := StackSystem.obj_bijective (S := inSystem S C) |>.2 Y
    obtain ⟨X, ⟨e⟩, hX⟩ := exists_iso_inside hχ Y
    exact ⟨RibbonIsotopyCat.of (X.1.restrict (Opens.interior S) hX), ⟨e.symm⟩⟩

/-- Diagrams of the interior of a surface with compact boundary that give one morphism of the
surface have one isotopy class in the interior. -/
theorem mk_eq_mk_of_toIn (hc : IsCompact (S \ interior S))
    (hχ : ∀ p ∈ S \ interior S, ∃ χ : PlaneEmbedding M, IsHalfPlane S χ ∧ χ.toFun 0 = p)
    {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (Opens.interior S) C}
    {T T' : SurfaceDiagram (Opens.interior S) A B}
    (h : (inSystem S C).homMk (T.toIn interior_subset) =
      (inSystem S C).homMk (T'.toIn interior_subset)) :
    RibbonIsotopyCat.mk T = RibbonIsotopyCat.mk T' := by
  obtain ⟨F, hF, hFS⟩ := exists_isInward hc hχ
  let V : Opens M := ⟨F 1 ⁻¹' interior S,
    isOpen_interior.preimage (hF.isotopy.contMDiff_apply 1).continuous⟩
  have hSV : S ⊆ V := hFS
  exact mk_eq_mk_of_inclusion hF.isotopy hF.zero (fun t p => hF.mem_interior t) (fun p hp => hp)
    (fun p hp => hSV (interior_subset hp)) (congrArg (toOpen hSV C).map h)

/-- The functor from the interior of a surface with compact boundary is faithful. -/
theorem faithful_fromOpen (hc : IsCompact (S \ interior S))
    (hχ : ∀ p ∈ S \ interior S, ∃ χ : PlaneEmbedding M, IsHalfPlane S χ ∧ χ.toFun 0 = p) :
    (fromOpen (U := Opens.interior S) interior_subset C).Faithful where
  map_injective {X Y} a b h := by
    obtain ⟨X, rfl⟩ := StackSystem.obj_bijective (S := isotopySystem (Opens.interior S) C) |>.2 X
    obtain ⟨Y, rfl⟩ := StackSystem.obj_bijective (S := isotopySystem (Opens.interior S) C) |>.2 Y
    have hL := Checks.SkeinCategory.surfaceSystem_laws (Opens.interior S) C
    obtain ⟨D, rfl⟩ := StackSystem.exists_eq_homMk (S := isotopySystem (Opens.interior S) C)
      hL.exists_isStack hL.exists_isUnit a
    obtain ⟨D', rfl⟩ := StackSystem.exists_eq_homMk (S := isotopySystem (Opens.interior S) C)
      hL.exists_isStack hL.exists_isUnit b
    exact mk_eq_mk_of_toIn hc hχ h

end ComplementaryLemmas
