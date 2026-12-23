import Canon.AlgebraicTopology.Spectrum.Excisive
import Canon.AlgebraicTopology.Quasicategory.Stable.Spectrum
import Canon.Lemmas.SSet.SpacesNerve.ColimitApexComponents
import Canon.Lemmas.SSet.SpacesNerve.TwoPoints
import Canon.Models.SpacesEmptyVertex
import Canon.Models.BoundaryConnected
import Canon.Lemmas.SSet.FunctorComplexVertex
import Canon.Lemmas.SSet.CommaNerve
import Canon.Lemmas.HigherCat.KanReplacementFunctor

/-!
# Tests of finite spaces, pointed finite spaces and pointed spheres

The point, the empty space and the two-point space are finite, a finite space has finitely many components and so an
infinite discrete space is not finite; the pointed spaces with these underlying spaces are sorted
accordingly, and the two-point space is a pointed sphere in dimension zero only.
-/

namespace SSet.ExcisiveSanity

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  Opposite

noncomputable section

/-- The spaces are the coherent nerve of the simplicial category of Kan complexes. -/
theorem spaces_iso_kanComplexNerve :
    Nonempty (kanComplexNerve.{u} ≅ (spaces.{u} : SSet.{u + 1})) :=
  ⟨SpacesNerve.iso⟩

/-- The point is a finite space. -/
theorem isFiniteSpace_point : IsFiniteSpace.{u} SpacesNerve.point :=
  .final _ SpacesNerve.isHomTerminal_point

/-- The empty space is a finite space: the colimit of the empty diagram. -/
theorem isFiniteSpace_empty : IsFiniteSpace.{u} SpacesExamples.empty := by
  obtain ⟨c, hc, h⟩ := SpacesExamples.exists_isColimitCocone_empty.{u}
  have := SpacesExamples.finite_initial.{u}
  refine hc ▸ IsFiniteSpace.colimit _ c (fun k => ?_) h
  exact PEmpty.elim
    ((initial.to ((Functor.const SimplexCategoryᵒᵖ).obj PEmpty.{u + 2})).app (op ⦋0⦌) k)

/-- The two-point space is a finite space: the colimit of two copies of the point. -/
theorem isFiniteSpace_twoPoint :
    IsFiniteSpace.{u} (SpacesExamples.discrete (ULift.{u} (Fin 2))) := by
  obtain ⟨c, hc, h⟩ := SpacesTwoPoints.exists_isColimitCocone_twoPoints.{u}
  have := SpacesTwoPoints.finite_shape.{u}
  refine (congrArg IsFiniteSpace hc).mp (IsFiniteSpace.colimit _ c (fun k => ?_) h)
  exact (congrArg IsFiniteSpace (const_app_vertex _ k)).mpr isFiniteSpace_point

/-- Every finite space has finitely many components. -/
theorem finite_π₀_of_isFiniteSpace (x : (spaces.{u} : SSet.{u + 1}) _⦋0⦌)
    (h : IsFiniteSpace x) : Finite (π₀ (NerveComponents.value x)) := by
  induction h with
  | final x hx =>
    have := NerveComponents.subsingleton_π₀_of_isHomTerminal x hx
    infer_instance
  | colimit p c _ hc ih => exact NerveComponents.finite_π₀_coconeApex c ih hc

/-- An infinite discrete space is not a finite space. -/
theorem not_isFiniteSpace_discrete (T : Type u) [Infinite T] :
    ¬ IsFiniteSpace.{u} (SpacesExamples.discrete T) := fun h => by
  have := SpacesExamples.infinite_π₀_discrete T
  exact not_finite_iff_infinite.2 this (finite_π₀_of_isFiniteSpace _ h)

/-- Colimits of finite diagrams of finite spaces are finite spaces. -/
theorem isFiniteSpace_coconeApex {K : SSet.{u + 1}} [K.Finite]
    (p : K ⟶ (spaces.{u} : SSet.{u + 1})) (c : (coconeSpace p) _⦋0⦌)
    (hp : ∀ k : K _⦋0⦌, IsFiniteSpace (p.app _ k)) (hc : IsColimitCocone c) :
    IsFiniteSpace (coconeApex c) :=
  .colimit p c hp hc

/-- The finite spaces lie in every class of spaces that contains the final ones and is closed
under colimits of finite diagrams. -/
theorem isFiniteSpace_le (P : (spaces.{u} : SSet.{u + 1}) _⦋0⦌ → Prop)
    (h₀ : ∀ x, IsHomTerminal _ x → P x)
    (h₁ : ∀ (K : SSet.{u + 1}) [K.Finite] (p : K ⟶ (spaces.{u} : SSet.{u + 1}))
      (c : (coconeSpace p) _⦋0⦌), (∀ k, P (p.app _ k)) → IsColimitCocone c → P (coconeApex c))
    (x : (spaces.{u} : SSet.{u + 1}) _⦋0⦌) (h : IsFiniteSpace x) : P x := by
  induction h with
  | final x hx => exact h₀ x hx
  | colimit p c _ hc ih => exact h₁ _ p c ih hc

/-- The empty space is an object of the finite spaces. -/
theorem empty_mem_finiteSpaces :
    SpacesExamples.empty ∈ (finiteSpaces.{u}).obj (op ⦋0⦌) :=
  (SpacesExamples.mem_fullSubcomplex_zero _ _).2 isFiniteSpace_empty

/-- The point is an object of the finite spaces. -/
theorem point_mem_finiteSpaces :
    SpacesNerve.point ∈ (finiteSpaces.{u}).obj (op ⦋0⦌) :=
  (SpacesExamples.mem_fullSubcomplex_zero _ _).2 isFiniteSpace_point

/-- The two-point space is an object of the finite spaces. -/
theorem twoPoint_mem_finiteSpaces :
    SpacesExamples.discrete (ULift.{u} (Fin 2)) ∈ (finiteSpaces.{u}).obj (op ⦋0⦌) :=
  (SpacesExamples.mem_fullSubcomplex_zero _ _).2 isFiniteSpace_twoPoint

/-- An infinite discrete space is no object of the finite spaces. -/
theorem discrete_notMem_finiteSpaces (T : Type u) [Infinite T] :
    SpacesExamples.discrete T ∉ (finiteSpaces.{u}).obj (op ⦋0⦌) := fun h =>
  not_isFiniteSpace_discrete T ((SpacesExamples.mem_fullSubcomplex_zero _ _).1 h)

/-- The finite spaces are full: every edge between finite spaces is in them. -/
theorem edge_mem_finiteSpaces {x y : (spaces.{u} : SSet.{u + 1}) _⦋0⦌} (e : Edge x y)
    (hx : IsFiniteSpace x) (hy : IsFiniteSpace y) :
    e.edge ∈ (finiteSpaces.{u}).obj (op ⦋1⦌) := fun g => by
  obtain ⟨i, rfl⟩ : ∃ i, g = SimplexCategory.const ⦋0⦌ ⦋1⦌ i :=
    ⟨_, SimplexCategory.eq_const_of_zero g⟩
  change Fin 2 at i
  fin_cases i
  · have h : (spaces.{u} : SSet.{u + 1}).map (SimplexCategory.δ 1).op e.edge = x := e.src_eq
    exact (congrArg IsFiniteSpace ((congrArg
      (fun φ : ⦋0⦌ ⟶ ⦋1⦌ => (spaces.{u} : SSet.{u + 1}).map φ.op e.edge)
      SimplexCategory.δ_one_eq_const).symm.trans h)).mpr hx
  · have h : (spaces.{u} : SSet.{u + 1}).map (SimplexCategory.δ 0).op e.edge = y := e.tgt_eq
    exact (congrArg IsFiniteSpace ((congrArg
      (fun φ : ⦋0⦌ ⟶ ⦋1⦌ => (spaces.{u} : SSet.{u + 1}).map φ.op e.edge)
      SimplexCategory.δ_zero_eq_const).symm.trans h)).mpr hy

/-- The constant arrow at a space takes that space at both ends. -/
theorem const_app_end (v : (spaces.{u} : SSet.{u + 1}) _⦋0⦌) (i : Fin 2) :
    (SSet.const v : (Δ[1] : SSet.{u + 1}) ⟶ (spaces.{u} : SSet.{u + 1})).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm i) = v :=
  const_app_vertex v _

/-- The vertex of the functor complex given by an arrow of spaces. -/
abbrev arrowVertex (φ : (Δ[1] : SSet.{u + 1}) ⟶ (spaces.{u} : SSet.{u + 1})) :
    ((ihom Δ[1]).obj (spaces.{u} : SSet.{u + 1})) _⦋0⦌ :=
  diagramVertex φ

/-- The map from the point to a discrete space at a chosen element, as an arrow. -/
abbrev pointedDiscrete {T : Type u} (t : T) :
    (Δ[1] : SSet.{u + 1}) ⟶ (spaces.{u} : SSet.{u + 1}) :=
  SpacesExamples.pointArrow t

/-- An arrow is a pointed space exactly when its source is final. -/
theorem mem_pointedSpaces (φ : (Δ[1] : SSet.{u + 1}) ⟶ (spaces.{u} : SSet.{u + 1})) :
    arrowVertex φ ∈ (pointedSpaces.{u}).obj (op ⦋0⦌) ↔
      IsHomTerminal _ (φ.app _ (stdSimplex.obj₀Equiv.symm 0)) := by
  refine (SpacesExamples.mem_fullSubcomplex_zero _ _).trans ?_
  rw [arrowVertex, homOfVertex_diagramVertex_eq]

/-- The pointed spaces correspond to the pointed objects of the coherent nerve of Kan
complexes. -/
theorem mem_pointedSpaces_iff (φ : (Δ[1] : SSet.{u + 1}) ⟶ kanComplexNerve.{u}) :
    arrowVertex (φ ≫ SpacesNerve.iso.hom) ∈ (pointedSpaces.{u}).obj (op ⦋0⦌) ↔
      diagramVertex φ ∈ (pointedObjectCategory kanComplexNerve.{u}).obj (op ⦋0⦌) := by
  rw [mem_pointedSpaces]
  refine Iff.trans ?_ (SpacesExamples.mem_fullSubcomplex_zero _ _).symm
  rw [homOfVertex_diagramVertex_eq]
  exact isHomTerminal_iff_of_iso SpacesNerve.iso _

/-- A pointed finite space is a pointed space. -/
theorem pointedFiniteSpaces_le : pointedFiniteSpaces.{u} ≤ pointedSpaces.{u} :=
  fun _ _ hσ f => (hσ f).1

/-- The pointed point is a pointed finite space. -/
theorem point_mem_pointedFiniteSpaces :
    arrowVertex (SSet.const SpacesNerve.point) ∈ (pointedFiniteSpaces.{u}).obj (op ⦋0⦌) := by
  refine (SpacesExamples.mem_fullSubcomplex_zero _ _).2 ?_
  rw [arrowVertex, homOfVertex_diagramVertex_eq]
  exact ⟨(congrArg (IsHomTerminal _) (const_app_end _ 0)).mpr SpacesNerve.isHomTerminal_point,
    (congrArg IsFiniteSpace (const_app_end _ 1)).mpr isFiniteSpace_point⟩

/-- The two-point space pointed at either element is a pointed finite space. -/
theorem pointedTwoPoint_mem_pointedFiniteSpaces (t : ULift.{u} (Fin 2)) :
    arrowVertex (pointedDiscrete t) ∈ (pointedFiniteSpaces.{u}).obj (op ⦋0⦌) :=
  (SpacesExamples.mem_fullSubcomplex_zero _ _).2
    ⟨(congrArg (IsHomTerminal _) (SpacesExamples.diagramVertex_arrow_zero _)).mpr
        SpacesNerve.isHomTerminal_point,
      (congrArg IsFiniteSpace (SpacesExamples.diagramVertex_arrow_one _)).mpr
        isFiniteSpace_twoPoint⟩

/-- An infinite discrete space pointed at an element is a pointed space, and not a pointed finite
space. -/
theorem pointedDiscrete_notMem_pointedFiniteSpaces {T : Type u} [Infinite T] (t : T) :
    arrowVertex (pointedDiscrete t) ∈ (pointedSpaces.{u}).obj (op ⦋0⦌) ∧
      arrowVertex (pointedDiscrete t) ∉ (pointedFiniteSpaces.{u}).obj (op ⦋0⦌) := by
  refine ⟨(mem_pointedSpaces _).2 ?_, fun h => ?_⟩
  · exact (SpacesExamples.arrow_zero _).symm ▸ SpacesNerve.isHomTerminal_point
  · have h' := ((SpacesExamples.mem_fullSubcomplex_zero _ _).1 h).2
    rw [arrowVertex, homOfVertex_diagramVertex_eq] at h'
    exact not_isFiniteSpace_discrete T ((congrArg IsFiniteSpace (SpacesExamples.arrow_one _)).mp h')

/-- An arrow from the empty space to the point is not a pointed finite space, though both of its
ends are finite. -/
theorem emptyToPoint_notMem_pointedFiniteSpaces
    (f : NerveComponents.value SpacesExamples.empty.{u} ⟶ NerveComponents.value SpacesNerve.point) :
    arrowVertex (SpacesExamples.arrow f) ∉ (pointedFiniteSpaces.{u}).obj (op ⦋0⦌) := fun h => by
  have h' := ((SpacesExamples.mem_fullSubcomplex_zero _ _).1 h).1
  have e := congrArg (fun ψ : (Δ[1] : SSet.{u + 1}) ⟶ (spaces.{u} : SSet.{u + 1}) =>
    ψ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
    (homOfVertex_diagramVertex_eq
      (SpacesExamples.arrow f : (Δ[1] : SSet.{u + 1}) ⟶ (spaces.{u} : SSet.{u + 1})))
  exact SpacesExamples.not_isHomTerminal_empty
    ((congrArg (IsHomTerminal _) (e.trans (SpacesExamples.arrow_zero f))).mp h')

/-- An arrow from the two-point space to the point is not a pointed finite space, though its
target is finite. -/
theorem discreteToPoint_notMem_pointedFiniteSpaces
    (f : NerveComponents.value (SpacesExamples.discrete (ULift.{u} (Fin 2))) ⟶
      NerveComponents.value SpacesNerve.point) :
    arrowVertex (SpacesExamples.arrow f) ∉ (pointedFiniteSpaces.{u}).obj (op ⦋0⦌) := fun h => by
  refine SpacesExamples.not_isHomTerminal_discrete
    (show (ULift.up (0 : Fin 2) : ULift.{u} (Fin 2)) ≠ ⟨1⟩ by decide) ?_
  exact (congrArg (IsHomTerminal _) (SpacesExamples.diagramVertex_arrow_zero f)).mp
    ((SpacesExamples.mem_fullSubcomplex_zero _ _).1 h).1

/-- The pointed space given by an element of a set. -/
def discretePointed {T : Type u} (t : T) : (pointedSpaces.{u} : SSet.{u + 1}) _⦋0⦌ :=
  ⟨arrowVertex (pointedDiscrete t),
    (mem_pointedSpaces _).2 ((SpacesExamples.arrow_zero _).symm ▸ SpacesNerve.isHomTerminal_point)⟩

/-- The space under a pointed discrete space. -/
theorem discretePointed_space {T : Type u} (t : T) :
    ((homOfVertex (discretePointed t).1).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)).1.obj ⟨⟨0⟩⟩ =
      BoundaryOneDiscrete.discreteSSet T := by
  rw [show (discretePointed t).1 = arrowVertex (pointedDiscrete t) from rfl, arrowVertex,
    homOfVertex_diagramVertex_eq]
  exact congrArg (fun v : (SpacesNerve.KanPart.{u} : SSet.{u + 1}) _⦋0⦌ => v.1.obj ⟨⟨0⟩⟩)
    (SpacesExamples.arrow_one _)

/-- The map that tells the two vertices of `∂Δ[1]` apart is a weak equivalence, being bijective
in each degree. -/
theorem isWeakEquivalence_boundaryOneSplit :
    IsWeakEquivalence BoundaryOneDiscrete.boundaryOneSplit.{u} := by
  have : IsIso BoundaryOneDiscrete.boundaryOneSplit.{u} := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro m
    rw [isIso_iff_bijective]
    refine ⟨fun s t h => Subtype.ext (stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun a => ?_)))), fun i => ?_⟩
    · exact (BoundaryOneDiscrete.boundary_one_asOrderHom_eq s a 0).trans
        ((congrArg ULift.down h).trans (BoundaryOneDiscrete.boundary_one_asOrderHom_eq t 0 a))
    · refine ⟨(∂Δ[1] : SSet.{u}).map (SimplexCategory.const m.unop ⦋0⦌ 0).op
        (BoundaryOneDiscrete.boundaryVertex 0 i.down), ?_⟩
      rfl
  exact isWeakEquivalence_of_isIso _

/-- The two-point space pointed at an element is a pointed sphere of dimension zero. -/
theorem isPointedSphere_zero_twoPoint :
    ∀ hmem : arrowVertex (pointedDiscrete (ULift.up.{u} (0 : Fin 2))) ∈
        (pointedSpaces.{u}).obj (op ⦋0⦌),
      IsPointedSphere 0 ⟨_, hmem⟩ := fun _ => by
  change IsPointedSphere 0 (discretePointed (ULift.up.{u} (0 : Fin 2)))
  unfold IsPointedSphere
  rw [discretePointed_space]
  exact ⟨BoundaryOneDiscrete.boundaryOneSplit, isWeakEquivalence_boundaryOneSplit⟩

/-- The two-point space is no pointed sphere of positive dimension. -/
theorem not_isPointedSphere_succ_twoPoint (n : ℕ) :
    ¬ IsPointedSphere (n + 1) (discretePointed (ULift.up.{u} (0 : Fin 2))) := by
  unfold IsPointedSphere
  rw [discretePointed_space]
  rintro ⟨g, hg⟩
  exact BoundaryConnected.not_isWeakEquivalence_boundaryOne_boundary _
    isWeakEquivalence_boundaryOneSplit g hg

/-- An anodyne extension is a weak equivalence. -/
theorem isWeakEquivalence_of_anodyneExtensions {X Y : SSet.{u}} {f : X ⟶ Y}
    (hf : anodyneExtensions f) : IsWeakEquivalence f := fun K _ => by
  obtain ⟨hinj, hsurj⟩ := HigherCat.HomotopyClass.precomp_bijective_of_anodyneExtensions hf K
  refine ⟨fun g => ?_, fun h h' hh => ?_⟩
  · obtain ⟨c, hc⟩ := hsurj (HigherCat.HomotopyClass.mk g)
    obtain ⟨h, rfl⟩ := HigherCat.HomotopyClass.mk_surjective c
    exact ⟨h, HigherCat.HomotopyClass.mk_eq_mk_iff.1 hc⟩
  · exact HigherCat.HomotopyClass.mk_eq_mk_iff.1
      (hinj (HigherCat.HomotopyClass.mk_eq_mk_iff.2 hh))

/-- In every dimension some pointed space is a pointed sphere: a Kan replacement of the boundary
of a simplex, pointed at a vertex. -/
theorem exists_isPointedSphere (n : ℕ) :
    ∃ x : (pointedSpaces.{u} : SSet.{u + 1}) _⦋0⦌, IsPointedSphere n x := by
  obtain ⟨R, η, hR, hη⟩ := HigherCat.exists_functor_anodyneExtensions_kanComplex.{u}
  let w : (spaces.{u} : SSet.{u + 1}) _⦋0⦌ :=
    ⟨CoherentNerve.vertexOf (R.obj (∂Δ[n + 1] : SSet.{u})), fun _ => hR _⟩
  let f : NerveComponents.value SpacesNerve.point.{u} ⟶ NerveComponents.value w :=
    SSet.const ((η.app _).app _ (BoundaryOneDiscrete.boundaryVertex n 0))
  refine ⟨⟨arrowVertex (SpacesExamples.arrow f), (mem_pointedSpaces _).2
    ((congrArg (IsHomTerminal _) (SpacesExamples.arrow_zero f)).mpr
      SpacesNerve.isHomTerminal_point)⟩, ?_⟩
  exact (congrArg (fun v : (spaces.{u} : SSet.{u + 1}) _⦋0⦌ =>
    ∃ g : (∂Δ[n + 1] : SSet.{u}) ⟶ v.1.obj ⟨⟨0⟩⟩, IsWeakEquivalence g)
      (SpacesExamples.diagramVertex_arrow_one f)).mpr
    ⟨η.app _, isWeakEquivalence_of_anodyneExtensions (hη _)⟩

/-- The value of the final vertex is weakly contractible. -/
theorem isWeakEquivalence_toPoint_point : IsWeakEquivalence
    (stdSimplex.isTerminalObj₀.from (NerveComponents.value SpacesNerve.point.{u})) :=
  have : IsIso (stdSimplex.isTerminalObj₀.from (NerveComponents.value SpacesNerve.point.{u})) :=
    isIso_of_isTerminal stdSimplex.isTerminalObj₀ stdSimplex.isTerminalObj₀ _
  isWeakEquivalence_of_isIso _

/-- The point is no pointed sphere of dimension zero. -/
theorem not_isPointedSphere_zero_point :
    ¬ IsPointedSphere.{u} 0 ⟨_, pointedFiniteSpaces_le _ point_mem_pointedFiniteSpaces⟩ := by
  unfold IsPointedSphere
  rw [show (homOfVertex (arrowVertex (SSet.const SpacesNerve.point.{u}))).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 1) = SpacesNerve.point.{u} by
    rw [arrowVertex, homOfVertex_diagramVertex_eq]
    exact const_app_end _ 1]
  rintro ⟨f, hf⟩
  exact BoundaryOneDiscrete.not_isWeakEquivalence_toPoint_of_boundaryOne f hf
    isWeakEquivalence_toPoint_point

end

end SSet.ExcisiveSanity
