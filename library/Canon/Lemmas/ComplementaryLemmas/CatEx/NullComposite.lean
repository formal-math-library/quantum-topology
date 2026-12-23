import Canon.Lemmas.ComplementaryLemmas.CatEx.ZeroObject
import Canon.Lemmas.Quasicategory.SliceUnderApex

/-!
# Null composites of exact functors

When the composite of two exact functors of small stable ∞-categories takes only the value zero, the
two edges of `SSet.catEx` factor through its zero object: both composites are filled by a triangle
with one long edge.  The two functors of a Verdier sequence are of this kind.

## Main results

* `ComplementaryLemmas.functorOfEdge_nerveEdge`: the functor of the edge of an exact functor.
* `ComplementaryLemmas.exists_nerveEdge_map_toCatEx_eq`: every edge comes from an exact functor.
* `ComplementaryLemmas.exists_null_composite`: the square with a zero corner.
-/

universe w u

open CategoryTheory Simplicial Opposite SimplicialCategory MonoidalCategory
open SSet hiding fullSubcomplex
open InfinityCat hiding IsRightExact
open quasicategoryOfQuasicategories

namespace ComplementaryLemmas

/-- The functor of the edge of `catEx` given by an exact functor is the functor. -/
theorem functorOfEdge_nerveEdge {X Y : CatEx.KanCore.{u, u + 1} Cardinal.aleph0} (φ : X ⟶ Y) :
    functorOfEdge (((CoherentNerve.nerveEdge φ).map toCatEx).map catEx.ι) = φ.hom.hom := by
  unfold functorOfEdge
  refine (Category.id_comp _).trans ((Category.comp_id _).trans
    ((edgeFunctor_eq_underlying_map _).trans ?_))
  have h := CoherentNerve.underlying_comp_map
    (CoherentNerve.ofOrderFunctor (CoherentNerve.down.{u + 1} 1 ⋙ ComposableArrows.mk₁ φ))
    (catExInclusion.{u, u + 1} Cardinal.aleph0)
    (CoherentNerve.edgePath (⟨0⟩ : ULift.{u + 1} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2)))
  rw [CoherentNerve.underlying_ofOrderFunctor_map_edgePath] at h
  refine (congrArg (fun f => f.hom) h).trans ?_
  exact congrArg (fun f => f.hom) ((eHomEquiv SSet (C := QCat.KanCore.{u + 1})).symm_apply_apply
    (CatEx.qmap φ))

/-- Two exact functors with initial values are joined by an edge of the mapping object. -/
theorem exists_edge_of_initial {X Y : CatEx.KanCore.{w, u} Cardinal.aleph0} (F G : X ⟶ Y)
    (hF : ∀ x, IsStronglyInitial (F.hom.hom.app _ x))
    (hG : ∀ x, IsStronglyInitial (G.hom.hom.app _ x)) : ∃ e : (sHom X Y) _⦋1⦌,
      (sHom X Y).δ 1 e = homEquiv' X Y F ∧ (sHom X Y).δ 0 e = homEquiv' X Y G := by
  have := X.obj.property.1.quasicategory
  have := Y.obj.property.1.quasicategory
  have hY := hasFiniteColimits_of_stable Y.obj.property.1
  obtain ⟨j, hj⟩ := exists_initial_homCore (X := X) (Y := Y)
  have key : ∀ H : X ⟶ Y, (∀ x, IsStronglyInitial (H.hom.hom.app _ x)) →
      ∃ v, IsStronglyInitial v ∧ j.app _ v = homEquiv' X Y H := fun H hH => by
    have h := isRightExact_and_isStronglyInitial_of_values hY (G := diagramVertex H.hom.hom)
      fun d => by
        rw [evalAt_app_diagramVertex]
        exact hH d
    refine ⟨⟨diagramVertex H.hom.hom, (vertex_mem_fullSubcomplex_iff _).2 ⟨h.2, h.1⟩⟩,
      isStronglyInitial_of_val h.2, ?_⟩
    exact Subtype.ext (Subtype.ext (ConcreteCategory.congr_hom (NatTrans.congr_app hj (op ⦋0⦌)) _))
  obtain ⟨v, hv, hvF⟩ := key F hF
  obtain ⟨w, hw, hwG⟩ := key G hG
  obtain ⟨e⟩ := hv.nonempty_edge w
  exact ⟨(e.map j).edge, (e.map j).src_eq.trans hvF, (e.map j).tgt_eq.trans hwG⟩

/-- An edge of a mapping object gives a triangle of the coherent nerve. -/
theorem nonempty_compStruct_nerveEdge {C : Type u} [Category.{w} C] [SimplicialCategory C]
    {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (h : X ⟶ Z) {e : (sHom X Z) _⦋1⦌}
    (h₁ : (sHom X Z).δ 1 e = homEquiv' X Z h) (h₀ : (sHom X Z).δ 0 e = homEquiv' X Z (f ≫ g)) :
    Nonempty (Edge.CompStruct (CoherentNerve.nerveEdge f) (CoherentNerve.nerveEdge g)
      (CoherentNerve.nerveEdge h)) := by
  refine ⟨Edge.CompStruct.mk (CoherentNerve.triangle f g e h₀)
    (CoherentNerve.δ_two_triangle f g e h₀) (CoherentNerve.δ_zero_triangle f g e h₀)
    ((CoherentNerve.δ_one_triangle f g e h₀).trans ?_)⟩
  rw [h₁, Equiv.symm_apply_apply]
  rfl

/-- A composite of two morphisms gives a triangle of the coherent nerve. -/
theorem nonempty_compStruct_nerveEdge_comp {C : Type u} [Category.{w} C] [SimplicialCategory C]
    {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Nonempty (Edge.CompStruct (CoherentNerve.nerveEdge f) (CoherentNerve.nerveEdge g)
      (CoherentNerve.nerveEdge (f ≫ g))) :=
  nonempty_compStruct_nerveEdge f g (f ≫ g) (e := (sHom X Z).σ 0 (homEquiv' X Z (f ≫ g)))
    (δ_comp_σ_succ_apply 0 _) (δ_comp_σ_self_apply 0 _)

/-- Every edge of `catEx` is given by an exact functor. -/
theorem exists_nerveEdge_map_toCatEx_eq {X Y : CatEx.KanCore.{u, u + 1} Cardinal.aleph0}
    (f : Edge (toCatEx.app (op ⦋0⦌) (CoherentNerve.objVertex X))
      (toCatEx.app (op ⦋0⦌) (CoherentNerve.objVertex Y))) :
    ∃ φ : X ⟶ Y, (CoherentNerve.nerveEdge φ).map toCatEx = f := by
  have := isIso_toCatEx.{u}
  have h : ∀ v, (inv toCatEx).app (op ⦋0⦌) (toCatEx.app (op ⦋0⦌) v) = v := fun v =>
    ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.hom_inv_id toCatEx) _) v
  obtain ⟨φ, hφ⟩ := CoherentNerve.exists_nerveEdge_eq ((f.map (inv toCatEx)).ofEq (h _) (h _))
  exact ⟨φ, Edge.ext ((congrArg (toCatEx.app _) hφ).trans
    (ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.inv_hom_id toCatEx) _) f.edge))⟩

/-- An exact functor that factors through the point has initial values. -/
theorem isStronglyInitial_app_of_comp_point {X Z : CatEx.KanCore.{w, u} Cardinal.aleph0}
    (p : X ⟶ catExPoint.{w, u}) (q : catExPoint.{w, u} ⟶ Z) (x : X.obj.obj _⦋0⦌) :
    IsStronglyInitial ((p ≫ q).hom.hom.app _ x) := by
  have := Z.obj.property.1.quasicategory
  have := catExObj_point.{w, u}.1.quasicategory
  exact isStronglyInitial_app_of_isRightExact (D := Δ[0])
    (preservesCardinalSmallColimits_aleph0_iff.1 q.property)
    (isStronglyInitial_of_isHomInitial
      (ZeroCategory.isZeroVertex_of_isTerminal stdSimplex.isTerminalObj₀ _).1)

/-- **Null composites**: two exact functors of small stable ∞-categories whose composite takes the
value zero factor through the zero object of `catEx`. -/
theorem exists_null_composite {a b c : (catEx.{u} : SSet.{u + 2}) _⦋0⦌} (f : Edge a b)
    (g : Edge b c) (h : ∀ x, IsZeroVertex _ ((functorOfEdge (f.map catEx.ι) ≫
      functorOfEdge (g.map catEx.ι)).app (op ⦋0⦌) x)) :
    ∃ (f₀ : Edge a catExZero) (g₀ : Edge catExZero c) (k : Edge a c),
      Nonempty (Edge.CompStruct f₀ g₀ k) ∧ Nonempty (Edge.CompStruct f g k) := by
  have := isIso_toCatEx.{u}
  have hv : ∀ v : (catEx.{u} : SSet.{u + 2}) _⦋0⦌, ∃ X, toCatEx.app _ (CoherentNerve.objVertex X) =
      v := fun v => by
      obtain ⟨X, hX⟩ := CoherentNerve.exists_eq_vertexOf ((inv toCatEx).app _ v)
      exact ⟨X, (congrArg (toCatEx.app _) hX.symm).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.inv_hom_id toCatEx) _) v)⟩
  obtain ⟨X, rfl⟩ := hv a
  obtain ⟨Y, rfl⟩ := hv b
  obtain ⟨Z, rfl⟩ := hv c
  obtain ⟨φ, rfl⟩ := exists_nerveEdge_map_toCatEx_eq f
  obtain ⟨ψ, rfl⟩ := exists_nerveEdge_map_toCatEx_eq g
  rw [functorOfEdge_nerveEdge, functorOfEdge_nerveEdge] at h
  have := quasicategory_catEx.{u}
  have := Z.obj.property.1.quasicategory
  obtain ⟨v⟩ := nonempty_hom_of_trivialFibrations_toUnit (isZeroVertex_catExZero.2
    (toCatEx.app (op ⦋0⦌) (CoherentNerve.objVertex X)))
  obtain ⟨p₀⟩ := nonempty_edge_of_homSpace _ _ _ v
  obtain ⟨q₀⟩ := IsHomInitial.nonempty_edge isZeroVertex_catExZero.1
    (toCatEx.app (op ⦋0⦌) (CoherentNerve.objVertex Z))
  obtain ⟨p, rfl⟩ := exists_nerveEdge_map_toCatEx_eq p₀
  obtain ⟨q, rfl⟩ := exists_nerveEdge_map_toCatEx_eq q₀
  obtain ⟨e, h₁, h₀⟩ := exists_edge_of_initial (p ≫ q) (φ ≫ ψ)
    (isStronglyInitial_app_of_comp_point p q)
    fun x => isStronglyInitial_of_isHomInitial (h x).1
  obtain ⟨s⟩ := nonempty_compStruct_nerveEdge φ ψ (p ≫ q) h₁ h₀
  obtain ⟨t⟩ := nonempty_compStruct_nerveEdge_comp p q
  exact ⟨_, _, _, ⟨t.map toCatEx⟩, ⟨s.map toCatEx⟩⟩

end ComplementaryLemmas
