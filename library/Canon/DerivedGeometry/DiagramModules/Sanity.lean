import Canon.DerivedGeometry.DiagramModules
import Canon.InfinityCat.CoCartesianSections.Sanity
import Canon.Lemmas.DerivedGeometry.DG.UnitSection
import Canon.Lemmas.FurtherNotions.ModuleDiagrams.Empty
import Canon.Lemmas.FurtherNotions.ModuleDiagrams.LaxFamily
import Canon.Lemmas.FurtherNotions.ModuleDiagrams.PointValue
import Canon.Lemmas.FurtherNotions.ModuleDiagrams.Presentation

/-!
# Tests for limits of module categories over diagrams of points

The algebras of a diagram are presented coherently by dg algebras, and for every such choice the
limit consists of the families of modules over them that the diagram itself indexes.  Over one
point it is the infinity-category of modules over the algebra of the point, and restriction is
evaluation; over the empty diagram it has one object.

Restriction is an equivalence for the diagram of all points, for every diagram equivalent to it,
and for the identity point of an affine prestack; the empty diagram does not determine the sheaves
on a point.  The shifts of the structure sheaf restrict to free modules, and a family of modules
that does not respect base change is no object of the limit.
-/

namespace DerivedGeometry.DiagramModulesSanity

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat

universe u

variable {k : Type u} [CommRing k] [Algebra ℚ k] (Y : Prestack k) {K : SSet.{u + 1}}
  (a : K ⟶ Y.points)

section Limit

/-- The algebras of a diagram of points are presented coherently by semifree dg algebras. -/
theorem exists_presentation :
    ∃ R : K ⟶ DGAlgebra k, AreNaturallyEquivalent (a ≫ Y.proj) (R ≫ toAnimated k) :=
  FurtherNotions.exists_presentation Y a

/-- **The limit over the diagram itself.**  For every coherent presentation `R` of the algebras by
dg algebras, the limit is the infinity-category of the families of modules over `R`, indexed by
the diagram, that base change carries into each other.  The module of such a family at a vertex is
the one that the object of the limit has at a presented vertex over it. -/
theorem exists_isEquivalence_diagramModules {R : K ⟶ DGAlgebra k}
    (hR : AreNaturallyEquivalent (a ≫ Y.proj) (R ≫ toAnimated k)) :
    ∃ e : Prestack.diagramModules Y a ⟶
        underlying (coCartesianSectionsProj (moduleFamilyProj k) (R ▷ NFin.{u + 1})),
      InfinityCat.IsEquivalence e ∧ ∀ κ : K _⦋0⦌, ∃ x, x.1.1.1.1 = κ ∧
        e ≫ (underlying _).ι ≫ coCartesianSectionsEval (moduleFamilyProj k) _ κ =
          (underlying (diagramModulesProj (equivalentPoints.map a ≫ Y.proj))).ι ≫
            coCartesianSectionsEval (moduleFamilyProj k) _ x :=
  FurtherNotions.exists_isEquivalence_diagramModules_of_presentation Y a hR

/-- **One point.**  The limit is the infinity-category of modules over the algebra of the point, and
restriction of a sheaf is its value there. -/
theorem exists_isEquivalence_diagramModules_const
    (y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌) :
    ∃ E : Prestack.diagramModules Y (SSet.const (X := (Δ[0] : SSet.{u + 1})) y.1.1) ⟶
        underlying (modProj ((Prestack.dgPoints.algebra Y).app _ y)),
      InfinityCat.IsEquivalence E ∧
        Prestack.diagramRestriction Y _ ≫ E = Prestack.underlyingEvaluation Y y :=
  FurtherNotions.exists_isEquivalence_diagramModules_const Y y

/-- Over the empty diagram there is at most one object. -/
theorem diagramModules_empty_subsingleton [∀ d, IsEmpty (K.obj d)] :
    Subsingleton ((Prestack.diagramModules Y a) _⦋0⦌) := by
  refine ⟨fun F G => Subtype.ext (Subtype.ext (Prod.ext ?_ ?_))⟩
  · apply (homVertexEquiv _ _).symm.injective
    ext d p
    exact isEmptyElim p.1.1.1.1
  · exact ((vertex_mem_fibre_iff _ _ _).1 F.2).trans ((vertex_mem_fibre_iff _ _ _).1 G.2).symm

/-- Over every diagram the algebras of the presented simplices, as modules over themselves, form
an object of the limit; at each presented vertex its module is free on one generator of degree
zero. -/
theorem exists_unit :
    ∃ F : (Prestack.diagramModules Y a) _⦋0⦌,
      ∀ p, ∃ R, tupleOf (((homVertexEquiv _ _).symm F.1.1.1).app _ p) = unitTuple R := by
  let g := equivalentPoints.map a ≫ Y.proj
  have hs : ((homVertexEquiv _ _ (diagramPoints.algebra g ≫ unitSection k),
      NFin.pt.{u + 1} 1) : ((ihom (diagramPoints g : SSet.{u + 1})).obj (moduleFamily k)
        ⊗ NFin.{u + 1}) _⦋0⦌) ∈ (coCartesianSections (moduleFamilyProj k)
          (diagramPoints.algebra g ▷ NFin.{u + 1})).obj (op ⦋0⦌) := by
    refine (CoCartesianSectionsSanity.vertex_mem_coCartesianSections_iff _ _ _ _).2
      ⟨?_, fun e => isCoCartesianEdge_unitSection _⟩
    rw [moduleFamilyProj, Category.assoc, comp_lift, unitSection_algebra, unitSection_toNFin,
      comp_lift, Category.comp_id, SSet.comp_const, lift_whiskerRight, Category.id_comp]
  refine ⟨⟨⟨_, hs⟩, (vertex_mem_fibre_iff _ _ _).2 rfl⟩, fun p => ?_⟩
  have h := (congrArg (fun s : (diagramPoints g : SSet.{u + 1}) ⟶ moduleFamily k =>
    tupleOf (s.app (op ⦋0⦌) p)) ((homVertexEquiv _ _).symm_apply_apply
      (diagramPoints.algebra g ≫ unitSection k))).trans
    (tupleOf_unitSection ((diagramPoints.algebra g).app _ p))
  exact ⟨_, h⟩

/-- An object of the limit has a single module at every vertex of the diagram, over any dg algebra
that presents the point there up to equivalence. -/
theorem exists_value (F : (Prestack.diagramModules Y a) _⦋0⦌) (κ : K _⦋0⦌) :
    ∃ x, x.1.1.1.1 = κ ∧ (moduleFamilyToNFin k).app _
      (((homVertexEquiv _ _).symm F.1.1.1).app _ x) = NFin.pt.{u + 1} 1 := by
  obtain ⟨s, hs⟩ := SSet.exists_section_of_trivialFibrations
    (FurtherNotions.trivialFibrations_presentedSimplex Y a)
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (coCartesianSectionsEval_comp
    (moduleFamilyProj k) (diagramPoints.algebra (equivalentPoints.map a ≫ Y.proj) ▷ NFin.{u + 1})
    (s.app _ κ)) (op ⦋0⦌)) F.1
  refine ⟨s.app _ κ, congrArg (fun φ : K ⟶ K => φ.app _ κ) hs, ?_⟩
  rw [← CoCartesianSectionsSanity.coCartesianSectionsEval_vertex]
  exact (congrArg Prod.snd h).trans ((vertex_mem_fibre_iff _ _ _).1 F.2)

/-- An object of the limit is a family of single modules that sends every presented edge to a
coCartesian edge. -/
theorem diagramModules_vertex (F : (Prestack.diagramModules Y a) _⦋0⦌) :
    F.1.1.2 = NFin.pt.{u + 1} 1 ∧
      ∀ e, IsCoCartesianEdge (moduleFamilyProj k)
        (((homVertexEquiv _ _).symm F.1.1.1).app _ e) :=
  ⟨(vertex_mem_fibre_iff _ _ _).1 F.2, (vertex_mem_fullSubcomplex_iff _).1 F.1.2.2⟩

/-- **Base change counts.**  Over all points of the point over `ℚ` there is a family of modules over
their algebras that is no object of the limit. -/
theorem exists_family_not_diagramModules :
    ∃ f : (diagramPoints (equivalentPoints.map (𝟙 (Prestack.point ℚ).points) ≫
        (Prestack.point ℚ).proj) : SSet.{1}) ⟶ moduleFamily ℚ,
      f ≫ moduleFamilyToAlgebra ℚ = diagramPoints.algebra _ ∧
        f ≫ moduleFamilyToNFin ℚ = SSet.const (NFin.pt.{1} 1) ∧
        ∀ F : (Prestack.diagramModules (Prestack.point ℚ) (𝟙 _)) _⦋0⦌,
          (homVertexEquiv _ _).symm F.1.1.1 ≠ f :=
  FurtherNotions.exists_family_not_diagramModules

end Limit

section Restriction

/-- **All points**, and every diagram equivalent to that of all points, determine the sheaves. -/
theorem isEquivalence_diagramRestriction {a : K ⟶ Y.points} (ha : InfinityCat.IsEquivalence a) :
    InfinityCat.IsEquivalence (Prestack.diagramRestriction Y a) :=
  FurtherNotions.isEquivalence_diagramRestriction Y ha

/-- **The identity point** of an affine prestack determines the sheaves on it. -/
theorem isEquivalence_diagramRestriction_spec (A : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌) :
    InfinityCat.IsEquivalence (Prestack.diagramRestriction (Prestack.Spec A)
      (SSet.const (X := (Δ[0] : SSet.{u + 1})) (Prestack.Spec.identityPoint A))) :=
  FurtherNotions.isEquivalence_diagramRestriction_spec A

/-- **No points** do not determine the sheaves on the point over a nonzero ring. -/
theorem not_isEquivalence_diagramRestriction [Nontrivial k] (a : K ⟶ (Prestack.point k).points)
    [∀ d, IsEmpty (K.obj d)] :
    ¬ InfinityCat.IsEquivalence (Prestack.diagramRestriction (Prestack.point k) a) :=
  FurtherNotions.not_isEquivalence_diagramRestriction_point a

/-- The shift of the structure sheaf by `l` restricts to the free modules on one generator of degree
`l` over the algebras of the diagram. -/
theorem diagramRestriction_freeSheaf (l : ℤ)
    (x : (diagramPoints (equivalentPoints.map a ≫ Y.proj) : SSet.{u + 1}) _⦋0⦌) :
    tupleOf (((homVertexEquiv _ _).symm
        ((Prestack.diagramRestriction Y a).app _ (Prestack.freeSheaf Y l)).1.1.1).app _ x) =
      freeSectionTuple (fun _ : PUnit.{u + 1} => l)
        (algebraOf ((diagramPoints.algebra (equivalentPoints.map a ≫ Y.proj)).app _ x)) :=
  congrArg (fun φ : (Prestack.dgPoints Y : SSet.{u + 1}) ⟶ moduleFamily k =>
      tupleOf (φ.app _ ((Prestack.diagramPointsMap Y (equivalentPoints.map a)).app _ x)))
    ((homVertexEquiv _ _).symm_apply_apply
      (Prestack.dgPoints.algebra Y ≫ freeSection fun _ : PUnit.{u + 1} => l))

end Restriction

end DerivedGeometry.DiagramModulesSanity
