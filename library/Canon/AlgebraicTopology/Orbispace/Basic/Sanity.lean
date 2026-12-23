/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/AlgebraicTopology/SimplicialSet/HoFunctorMonoidal.lean
  Copyright (c) 2025 Joël Riou. Authors: Joël Riou
-/
import Canon.AlgebraicTopology.Orbispace.Basic
import Canon.AlgebraicTopology.Quasicategory.Colimit
import Canon.AlgebraicTopology.Quasicategory.Stable.Ind.Widening.ExampleEdgeMapOfKanMap
import Canon.Lemmas.HigherCat.CodiscreteNerve
import Canon.Lemmas.HigherCat.PathSpaceRetract
import Canon.Lemmas.Quasicategory.MappingSpaceEdge
import Canon.Lemmas.Quasicategory.MappingSpaceValue

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial

noncomputable section

namespace SSet

/-- Evaluating a constant diagram at any vertex returns the original value. -/
private theorem constDiagram_comp_evalAt {K C : SSet.{u}} (k : K _⦋0⦌) :
    constDiagram K C ≫ evalAt C k = 𝟙 C := by
  have h : lift (const k) (𝟙 C) ≫ K ◁ curry (snd K C) = lift (const k) (curry (snd K C)) := by
    rw [lift_whiskerLeft, Category.id_comp]
  rw [evalAt, constDiagram, ← Category.assoc, comp_lift, comp_const, Category.comp_id, ← h,
    Category.assoc, whiskerLeft_curry_ihom_ev_app, lift_snd]

/-- Restriction along `f` followed by evaluation at `k` is evaluation at `f k`. -/
private theorem pre_comp_evalAt {A B C : SSet.{u}} (f : B ⟶ A) (k : B _⦋0⦌) :
    (pre f).app C ≫ evalAt C k = evalAt C (f.app _ k) := by
  have h : lift (const k) ((pre f).app C) = lift (const k) (𝟙 _) ≫ B ◁ (pre f).app C := by
    rw [lift_whiskerLeft, Category.id_comp]
  rw [evalAt, evalAt, ← Category.assoc, comp_lift, comp_const, Category.comp_id, h,
    Category.assoc, id_tensor_pre_app_comp_ev, ← Category.assoc, lift_whiskerRight, const_comp]

/-- The product of two edges, an edge of `X ⊗ Y`. -/
private def edgeProdMk {X Y : SSet.{0}} {x x' : X _⦋0⦌} {y y' : Y _⦋0⦌} (e : Edge x x')
    (e' : Edge y y') : Edge (X := X ⊗ Y) (x, y) (x', y') :=
  Edge.mk (e.edge, e'.edge) (Prod.ext e.src_eq e'.src_eq) (Prod.ext e.tgt_eq e'.tgt_eq)

/-- The product of two 2-simplices with given edges, a 2-simplex of `X ⊗ Y`. -/
private def compStructProdMk {X Y : SSet.{0}} {x₀ x₁ x₂ : X _⦋0⦌} {e₀₁ : Edge x₀ x₁}
    {e₁₂ : Edge x₁ x₂} {e₀₂ : Edge x₀ x₂} (hx : Edge.CompStruct e₀₁ e₁₂ e₀₂)
    {y₀ y₁ y₂ : Y _⦋0⦌} {e'₀₁ : Edge y₀ y₁} {e'₁₂ : Edge y₁ y₂} {e'₀₂ : Edge y₀ y₂}
    (hy : Edge.CompStruct e'₀₁ e'₁₂ e'₀₂) :
    Edge.CompStruct (edgeProdMk e₀₁ e'₀₁) (edgeProdMk e₁₂ e'₁₂) (edgeProdMk e₀₂ e'₀₂) :=
  Edge.CompStruct.mk (hx.simplex, hy.simplex) (Prod.ext hx.d₂ hy.d₂) (Prod.ext hx.d₀ hy.d₀)
    (Prod.ext hx.d₁ hy.d₁)

/-- The edge `0 → 1` of `Δ[1]`. -/
private def stdSimplexOneEdge : Edge (X := (Δ[1] : SSet.{0})) (stdSimplex.obj₀Equiv.symm 0)
    (stdSimplex.obj₀Equiv.symm 1) :=
  Edge.mk (stdSimplex.edge 1 0 1 (by decide)) (by decide) (by decide)

/-- The group element carried by an edge of `BM = N(SingleObj M)`. -/
private def edgeVal {M : Type} [Monoid M] {x y : (nerve (SingleObj M)) _⦋0⦌} (e : Edge x y) : M :=
  nerve.homEquiv e

/-- A 2-simplex of `BM` multiplies the group elements of its edges. -/
private theorem edgeVal_comp {M : Type} [Monoid M] {x₀ x₁ x₂ : (nerve (SingleObj M)) _⦋0⦌}
    {e₀₁ : Edge x₀ x₁} {e₁₂ : Edge x₁ x₂} {e₀₂ : Edge x₀ x₂} (h : Edge.CompStruct e₀₁ e₁₂ e₀₂) :
    edgeVal e₁₂ * edgeVal e₀₁ = edgeVal e₀₂ :=
  nerve.homEquiv_comp h

/-- The group element of an edge of `BM` depends only on the 1-simplex. -/
private theorem edgeVal_congr {M : Type} [Monoid M] {x₀ x₁ y₀ y₁ : (nerve (SingleObj M)) _⦋0⦌}
    {e : Edge x₀ x₁} {e' : Edge y₀ y₁} (h : e.edge = e'.edge) : edgeVal e = edgeVal e' := by
  obtain ⟨s, rfl, rfl⟩ := e
  obtain ⟨s', rfl, rfl⟩ := e'
  cases h
  rfl

/-- `B(ℤ/2)` is a classifying space of a finite abelian group, so it spans `T`.
Catalogue: ht-def-the-infinity-category-t-of-classifying-spaces-of-finite-abel. -/
theorem isFiniteAbelianClassifyingSpace_nerve_zmod_two :
    IsFiniteAbelianClassifyingSpace.{0} (nerve (SingleObj (Multiplicative (ZMod 2)))) :=
  ⟨HigherCat.kanComplex_nerve_of_groupoid _, CommGrpCat.of (Multiplicative (ZMod 2)),
    inferInstance, 𝟙 _, 𝟙 _,
    ⟨RelativeMorphism.Homotopy.ofEq (congrArg _ (Category.comp_id _))⟩,
    ⟨RelativeMorphism.Homotopy.ofEq (congrArg _ (Category.comp_id _))⟩⟩

/-- Degenerate case: the empty simplicial set is not in `T`, because every `BH` has a vertex.
Catalogue: ht-def-the-infinity-category-t-of-classifying-spaces-of-finite-abel. -/
theorem not_isFiniteAbelianClassifyingSpace_empty :
    ¬ IsFiniteAbelianClassifyingSpace.{0} ((⊥ : (Δ[0] : SSet.{0}).Subcomplex) : SSet.{0}) := by
  rintro ⟨-, H, _, _, g, _, _⟩
  have := (g.app (Opposite.op ⦋0⦌) (nerveEquiv.symm (SingleObj.star H))).2
  simp only [Subfunctor.bot_obj, Set.bot_eq_empty, Set.mem_empty_iff_false] at this

/-- `B(ℤ)` is not in `T`: `ℤ` is abelian but not finite. A homotopy `f ∘ g ≃ id` on `B(ℤ)` makes
every edge `a` of `B(ℤ)` a commuting square `τ ∘ (gf)(a) = a ∘ τ` in the abelian group `ℤ`, so
`(gf)(a) = a` and `f` is injective on edges, which a finite `H` does not allow.
Catalogue: ht-def-the-infinity-category-t-of-classifying-spaces-of-finite-abel. -/
theorem not_isFiniteAbelianClassifyingSpace_nerve_int :
    ¬ IsFiniteAbelianClassifyingSpace.{0} (nerve (SingleObj (Multiplicative ℤ))) := by
  rintro ⟨-, H, _, f, g, ⟨hom⟩, -⟩
  have key : ∀ a : Multiplicative ℤ,
      edgeVal ((nerve.edgeMk (x := SingleObj.star _) (y := SingleObj.star _) a).map
        (f ≫ g)) = a := by
    intro a
    let ea := nerve.edgeMk (x := SingleObj.star (Multiplicative ℤ)) (y := SingleObj.star _) a
    have h₁ := edgeVal_comp ((compStructProdMk (Edge.CompStruct.compId ea)
      (Edge.CompStruct.idComp stdSimplexOneEdge)).map hom.h)
    have h₂ := edgeVal_comp ((compStructProdMk (Edge.CompStruct.idComp ea)
      (Edge.CompStruct.compId stdSimplexOneEdge)).map hom.h)
    have hA : edgeVal ((edgeProdMk ea (Edge.id (stdSimplex.obj₀Equiv.symm 0 :
        (Δ[1] : SSet.{0}) _⦋0⦌))).map hom.h) = edgeVal (ea.map (f ≫ g)) := by
      apply edgeVal_congr
      change (ι₀ ≫ hom.h).app _ ea.edge = (f ≫ g).app _ ea.edge
      exact congrArg (fun φ => φ.app _ ea.edge) hom.h₀
    have hB : edgeVal ((edgeProdMk ea (Edge.id (stdSimplex.obj₀Equiv.symm 1 :
        (Δ[1] : SSet.{0}) _⦋0⦌))).map hom.h) = a := by
      rw [edgeVal_congr (e' := ea)]
      · exact nerve.homEquiv_edgeMk (C := SingleObj (Multiplicative ℤ))
          (x := SingleObj.star _) (y := SingleObj.star _) a
      exact congrArg (fun φ : nerve (SingleObj (Multiplicative ℤ)) ⟶
        nerve (SingleObj (Multiplicative ℤ)) => φ.app _ ea.edge) hom.h₁
    rw [← h₂, mul_comm] at h₁
    exact hA.symm.trans ((mul_right_cancel h₁).trans hB)
  refine not_injective_infinite_finite
    (fun a : Multiplicative ℤ => edgeVal ((nerve.edgeMk (x := SingleObj.star _)
      (y := SingleObj.star _) a).map f)) fun a b hab => ?_
  exact (key a).symm.trans ((congrArg (fun e => edgeVal (Edge.map e g))
    (nerve.homEquiv.injective hab)).trans (key b))

/-- Only Kan complexes are classifying spaces of finite abelian groups: the 1-simplex `Δ[1]`
contracts onto its first vertex by a simplicial homotopy, so it is simplicially homotopy
equivalent to `B` of the trivial group, but it is not a Kan complex. -/
theorem not_isFiniteAbelianClassifyingSpace_stdSimplex_one :
    ¬ IsFiniteAbelianClassifyingSpace (Δ[1] : SSet.{0}) := fun h =>
  HigherCat.not_kanComplex_stdSimplex_one h.1

/-- The empty simplicial set `⊥ ⊆ Δ[0]` is a Kan complex, since every horn has a vertex
and so no horn maps to it. -/
private instance kanComplex_botStdSimplexZero :
    KanComplex ((⊥ : (Δ[0] : SSet.{0}).Subcomplex) : SSet.{0}) :=
  KanComplex.iff.2 fun _ i f _ ↦ by
    have := ((f (i.succAbove 0) (Fin.succAbove_ne i 0)).app _ (stdSimplex.obj₀Equiv.symm 0)).2
    simp only [Subfunctor.bot_obj, Set.bot_eq_empty, Set.mem_empty_iff_false] at this

/-- Degenerate case on the subcomplex `T ⊆ S` itself: the vertex of `S` at the empty Kan complex
is not a vertex of `T`.
Catalogue: ht-def-the-infinity-category-t-of-classifying-spaces-of-finite-abel. -/
theorem vertexOf_bot_notMem_finiteAbelianClassifyingSpaces :
    kanComplexNerve.vertexOf ⟨(⊥ : (Δ[0] : SSet.{0}).Subcomplex), inferInstance⟩ ∉
      finiteAbelianClassifyingSpaces.{0}.obj (Opposite.op ⦋0⦌) := by
  intro h
  have := h (𝟙 _)
  rw [op_id, Functor.map_id_apply] at this
  exact not_isFiniteAbelianClassifyingSpace_empty this

/-- Characterisation of the subcomplex `T ⊆ S` on vertices: the vertex of `S` at a Kan complex `K`
lies in `T` exactly when `K` is a classifying space of a finite abelian group.
Catalogue: ht-def-the-infinity-category-t-of-classifying-spaces-of-finite-abel. -/
theorem vertexOf_mem_finiteAbelianClassifyingSpaces_iff
    (K : ObjectProperty.FullSubcategory fun Y : SSet.{u} => KanComplex Y) :
    kanComplexNerve.vertexOf K ∈ finiteAbelianClassifyingSpaces.{u}.obj (Opposite.op ⦋0⦌) ↔
      IsFiniteAbelianClassifyingSpace K.obj := by
  refine ⟨fun h => ?_, fun h f => ?_⟩
  · have := h (𝟙 _)
    rwa [op_id, Functor.map_id_apply] at this
  · obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
    rwa [op_id, Functor.map_id_apply]

/-- `T` is full in `S` on edges: any map between two classifying spaces of finite abelian groups
is an arrow of `T`. -/
theorem edge_mem_finiteAbelianClassifyingSpaces_iff (a : kanComplexNerve.{u} _⦋1⦌) :
    a ∈ finiteAbelianClassifyingSpaces.{u}.obj (Opposite.op ⦋1⦌) ↔
      IsFiniteAbelianClassifyingSpace (a.obj ⟨⟨0⟩⟩).obj ∧
        IsFiniteAbelianClassifyingSpace (a.obj ⟨⟨1⟩⟩).obj := by
  have key : ∀ i : Fin 2, ((kanComplexNerve.{u}.map
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op a).obj ⟨⟨0⟩⟩).obj = (a.obj ⟨⟨i⟩⟩).obj := fun _ => rfl
  refine ⟨fun h => ⟨key 0 ▸ h (SimplexCategory.const _ _ 0), key 1 ▸ h (SimplexCategory.const _ _ 1)⟩,
    fun h f => ?_⟩
  obtain ⟨i, rfl⟩ : ∃ i, f = SimplexCategory.const ⦋0⦌ ⦋1⦌ i :=
    ⟨_, SimplexCategory.eq_const_of_zero f⟩
  fin_cases i
  · exact (key 0).symm ▸ h.1
  · exact (key 1).symm ▸ h.2

/-- A group as an object of `Group+`. -/
abbrev toGroupPlus (G : GrpCat.{0}) : GroupPlus.{0} := G

/-- In `Group+`, the identity of `S₃` and conjugation by the transposition `(0 1)` are distinct
1-morphisms joined by a 2-morphism (the element `(0 1)`).
Catalogue: ht-def-the-2-category-group-and-its-equivalence-with-classifying-sp. -/
theorem groupPlus_exists_twoCell_ne :
    ∃ f g : toGroupPlus (GrpCat.of (Equiv.Perm (Fin 3))) ⟶
      toGroupPlus (GrpCat.of (Equiv.Perm (Fin 3))), f ≠ g ∧ Nonempty (f ⟶ g) := by
  refine ⟨Bicategory.InducedBicategory.mkHom (MonoidHom.id _).toFunctor.toCatHom,
    Bicategory.InducedBicategory.mkHom
      (MulAut.conj (Equiv.swap (0 : Fin 3) 1)).toMonoidHom.toFunctor.toCatHom, ?_,
    ⟨Bicategory.InducedBicategory.mkHom₂ (NatTrans.toCatHom₂ (SingleObj.natTrans
      (F := (MonoidHom.id (Equiv.Perm (Fin 3))).toFunctor)
      (G := (MulAut.conj (Equiv.swap (0 : Fin 3) 1)).toMonoidHom.toFunctor)
      (Equiv.swap (0 : Fin 3) 1) ?_))⟩⟩
  · intro h
    have h' : (Equiv.swap (1 : Fin 3) 2 : Equiv.Perm (Fin 3)) =
        Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 * (Equiv.swap (0 : Fin 3) 1)⁻¹ :=
      congrArg (fun k : toGroupPlus (GrpCat.of (Equiv.Perm (Fin 3))) ⟶
          toGroupPlus (GrpCat.of (Equiv.Perm (Fin 3))) =>
        (k.hom.toFunctor.map (X := SingleObj.star (GrpCat.of (Equiv.Perm (Fin 3))))
          (Y := SingleObj.star (GrpCat.of (Equiv.Perm (Fin 3)))) (Equiv.swap (1 : Fin 3) 2) :
            Equiv.Perm (Fin 3))) h
    have h0 := congrArg (fun p : Equiv.Perm (Fin 3) => p 0) h'
    revert h0
    decide
  · intro a
    change Equiv.swap (0 : Fin 3) 1 * a =
      (Equiv.swap (0 : Fin 3) 1 * a * (Equiv.swap (0 : Fin 3) 1)⁻¹) * Equiv.swap (0 : Fin 3) 1
    group

/-- Into an abelian group, a 2-morphism of `Group+` exists only between equal 1-morphisms:
`ψ(g) = h φ(g) h⁻¹ = φ(g)`.
Catalogue: ht-def-the-2-category-group-and-its-equivalence-with-classifying-sp. -/
theorem groupPlus_eq_of_twoCell_of_comm {G H : GrpCat.{0}} (hH : ∀ a b : H, a * b = b * a)
    (f g : toGroupPlus G ⟶ toGroupPlus H) (η : f ⟶ g) : f = g := by
  apply Bicategory.InducedBicategory.hom_ext
  apply Cat.Hom.ext
  apply (SingleObj.mapHom G H).symm.injective
  ext a
  have key : ∀ p q r : H, p * q = r * p → q = r :=
    fun p q r h => mul_left_cancel (h.trans (hH r p))
  exact key (η.hom.toNatTrans.app (SingleObj.star G)) (f.hom.toFunctor.map a)
    (g.hom.toFunctor.map a) (η.hom.toNatTrans.naturality a)

/-- The constant orbispace `X_` takes the value `X` at every `T ∈ T`.
Catalogue: ht-def-the-constant-orbispace-associated-to-a-space. -/
theorem Orbispace.value_const (X : kanComplexNerve.{u} _⦋0⦌)
    (T : (finiteAbelianClassifyingSpaces.{u} : SSet) _⦋0⦌) :
    Orbispace.value (Orbispace.const X) T = X := by
  change (constDiagram (finiteAbelianClassifyingSpaces.{u} : SSet).op kanComplexNerve.{u} ≫
    evalAt kanComplexNerve.{u} (opObjEquiv.symm T)).app _ X = X
  rw [constDiagram_comp_evalAt]
  rfl

/-- The underlying space of the constant orbispace `X_` is `X`.
Catalogue: ht-def-underlying-space-of-an-orbispace-and-the-forgetful-functor. -/
theorem Orbispace.underlying_const (X : kanComplexNerve.{u} _⦋0⦌) :
    Orbispace.underlying (Orbispace.const X) = X := by
  change (constDiagram (finiteAbelianClassifyingSpaces.{u} : SSet).op kanComplexNerve.{u} ≫
    evalAt kanComplexNerve.{u} (opObjEquiv.symm finiteAbelianClassifyingSpaces.point)).app _ X = X
  rw [constDiagram_comp_evalAt]
  rfl

/-- The orbispace of a functor `F : Tᵒᵖ ⟶ S` takes the value `F(T)` at `T`: `X_T` is evaluation
at `T`, free of any Yoneda datum.
Catalogue: ht-def-orbispace-2. -/
theorem Orbispace.value_diagramVertex
    (F : (finiteAbelianClassifyingSpaces.{u} : SSet).op ⟶ kanComplexNerve.{u})
    (T : (finiteAbelianClassifyingSpaces.{u} : SSet) _⦋0⦌) :
    Orbispace.value (diagramVertex F) T = F.app _ (opObjEquiv.symm T) := by
  refine (yonedaEquiv_comp _ _).symm.trans ?_
  unfold Orbispace.eval evalAt
  rw [← Category.assoc, comp_lift, comp_const, Category.comp_id, ← Category.id_comp (curry _),
    ← lift_whiskerLeft, Category.assoc, whiskerLeft_curry_ihom_ev_app, ← Category.assoc, lift_fst,
    yonedaEquiv_comp, yonedaEquiv_const]

/-- The underlying space of the orbispace of a functor `F : Tᵒᵖ ⟶ S` is `F({*})`: `|X| = X_{*}`,
free of any Yoneda datum.
Catalogue: ht-def-underlying-space-of-an-orbispace-and-the-forgetful-functor. -/
theorem Orbispace.underlying_diagramVertex
    (F : (finiteAbelianClassifyingSpaces.{u} : SSet).op ⟶ kanComplexNerve.{u}) :
    Orbispace.underlying (diagramVertex F) =
      F.app _ (opObjEquiv.symm finiteAbelianClassifyingSpaces.point) :=
  Orbispace.value_diagramVertex F _

open SimplicialCategory in
/-- The mapping space functor on a pair of edges: it pre-composes with the map of the edge of
`Sᵒᵖ` and post-composes with the map of the edge of `S`, so it is contravariant in the first
variable and covariant in the second. -/
theorem kanComplexNerve.edgeMap_mapFunctor (a b : kanComplexNerve.{u} _⦋1⦌)
    (f : (a.obj ⟨⟨1⟩⟩).obj ⟶ (b.obj ⟨⟨0⟩⟩).obj) :
    (kanComplexNerve.edgeMap (kanComplexNerve.mapFunctor.app _ (opObjEquiv.symm a, b))).app _
        (homEquiv' _ _ f) =
      homEquiv' _ _ (kanComplexNerve.edgeMap a ≫ f ≫ kanComplexNerve.edgeMap b) :=
  kanComplexNerve.edgeMap_mapFunctor_app a b f

/-- The represented orbispace at `T` is the Kan complex of maps from `T` to `X`:
`(X^(-))_T = X^T`.
Catalogue: ht-def-the-represented-orbispace-x-of-a-space. -/
theorem representedOrbispace_value (X : kanComplexNerve.{u} _⦋0⦌)
    (T : (finiteAbelianClassifyingSpaces.{u} : SSet) _⦋0⦌) :
    ((Orbispace.value (representedOrbispace.app _ X) T).obj ⟨⟨0⟩⟩).obj =
      SimplicialCategory.sHom (T.1.obj ⟨⟨0⟩⟩).obj (X.obj ⟨⟨0⟩⟩).obj := by
  have key : representedOrbispace.{u} ≫ evalAt kanComplexNerve.{u} (opObjEquiv.symm T) =
      lift (const (opObjEquiv.symm T.1)) (𝟙 _) ≫ kanComplexNerve.mapFunctor := by
    rw [representedOrbispace, Category.assoc, pre_comp_evalAt, evalAt, kanComplexNerve.yoneda,
      ← Category.assoc, comp_lift, comp_const, Category.comp_id,
      ← Category.id_comp (curry kanComplexNerve.mapFunctor), ← lift_whiskerLeft, Category.assoc,
      whiskerLeft_curry_ihom_ev_app]
    rfl
  change (((representedOrbispace.{u} ≫ evalAt _ _).app _ X).obj _).obj = _
  rw [key]
  rfl

/-- A map `a` of `T` acts on the represented orbispace as `Map(a, X)`, the mapping space functor
at `a` and the identity of `X`. -/
theorem representedOrbispace_edge (X : kanComplexNerve.{u} _⦋0⦌)
    (a : (finiteAbelianClassifyingSpaces.{u} : SSet) _⦋1⦌) :
    (homOfVertex (representedOrbispace.app _ X)).app _ (opObjEquiv.symm a) =
      kanComplexNerve.mapFunctor.app _ (opObjEquiv.symm a.1, kanComplexNerve.{u}.σ 0 X) := by
  have h : homOfVertex (representedOrbispace.app _ X) =
      lift (opFunctor.map (Subcomplex.ι finiteAbelianClassifyingSpaces.{u})) (const X) ≫
        kanComplexNerve.mapFunctor := by
    rw [homOfVertex, ← yonedaEquiv_symm_comp, representedOrbispace, kanComplexNerve.yoneda,
      curry_pre_app, uncurry_natural_left, uncurry_curry, lift_whiskerLeft_assoc,
      lift_whiskerRight_assoc, Category.id_comp]
    congr 2
  rw [h]
  refine congrArg (fun b => kanComplexNerve.mapFunctor.app _ (opObjEquiv.symm a.1, b)) ?_
  exact congrArg (fun θ : ⦋1⦌ ⟶ ⦋0⦌ => kanComplexNerve.{u}.map θ.op X)
    (Subsingleton.elim _ _)

/-- The mapping space functor at a map `a` and the identity of `X` is precomposition with `a`:
it sends `f` to `f ∘ a`. -/
theorem kanComplexNerve.edgeMap_mapFunctor_degenerate (X : kanComplexNerve.{u} _⦋0⦌)
    (a : kanComplexNerve.{u} _⦋1⦌) (f : (a.obj ⟨⟨1⟩⟩).obj ⟶ (X.obj ⟨⟨0⟩⟩).obj) :
    (kanComplexNerve.edgeMap (kanComplexNerve.mapFunctor.app _
        (opObjEquiv.symm a, kanComplexNerve.{u}.σ 0 X))).app _
        (SimplicialCategory.homEquiv' _ _ f) =
      SimplicialCategory.homEquiv' _ _ (kanComplexNerve.edgeMap a ≫ f) := by
  refine (kanComplexNerve.edgeMap_mapFunctor a (kanComplexNerve.{u}.σ 0 X) f).trans ?_
  refine congrArg _ (congrArg (_ ≫ ·) ?_)
  exact ((congrArg (f ≫ ·) (kanComplexNerve.edgeMap_degenerate X)).trans (Category.comp_id f) :)

/-- A map `b : X → Y` of spaces acts on the represented orbispaces by postcomposition: at `T` the
map `X^T → Y^T` that it gives sends `f` to `b ∘ f`. -/
theorem representedOrbispace_postcomp (T : (finiteAbelianClassifyingSpaces.{u} : SSet) _⦋0⦌)
    (b : kanComplexNerve.{u} _⦋1⦌) (f : (T.1.obj ⟨⟨0⟩⟩).obj ⟶ (b.obj ⟨⟨0⟩⟩).obj) :
    (kanComplexNerve.edgeMap ((representedOrbispace ≫ Orbispace.eval T).app _ b)).app _
        (SimplicialCategory.homEquiv' _ _ f) =
      SimplicialCategory.homEquiv' _ _ (f ≫ kanComplexNerve.edgeMap b) := by
  have hedge : (representedOrbispace ≫ Orbispace.eval T).app _ b =
      kanComplexNerve.mapFunctor.app _ (opObjEquiv.symm (kanComplexNerve.{u}.σ 0 T.1), b) := by
    have h : representedOrbispace.{u} ≫ Orbispace.eval T =
        lift (const (opObjEquiv.symm T.1)) (𝟙 _) ≫ kanComplexNerve.mapFunctor := by
      rw [representedOrbispace, Orbispace.eval, kanComplexNerve.yoneda, Category.assoc,
        pre_app_comp_evalAt, curry_comp_evalAt]
      rfl
    rw [h]
    refine congrArg (fun c => kanComplexNerve.mapFunctor.app _ (c, b)) ?_
    refine opObjEquiv.injective ?_
    exact congrArg (fun θ : ⦋1⦌ ⟶ ⦋0⦌ => kanComplexNerve.{u}.map θ.op T.1) (Subsingleton.elim _ _)
  have key : ∀ e, e = kanComplexNerve.mapFunctor.app _
        (opObjEquiv.symm (kanComplexNerve.{u}.σ 0 T.1), b) →
      ∀ (h : (e.obj ⟨⟨0⟩⟩).obj = SimplicialCategory.sHom (T.1.obj ⟨⟨0⟩⟩).obj (b.obj ⟨⟨0⟩⟩).obj),
      HEq ((kanComplexNerve.edgeMap e).app _ (cast (congrArg (fun Y : SSet.{u} => Y _⦋0⦌) h).symm
          (SimplicialCategory.homEquiv' _ _ f)))
        (SimplicialCategory.homEquiv' _ _ (f ≫ kanComplexNerve.edgeMap b)) := by
    rintro _ rfl h
    refine heq_of_eq ((kanComplexNerve.edgeMap_mapFunctor (kanComplexNerve.{u}.σ 0 T.1) b f).trans ?_)
    exact congrArg _ ((congrArg (· ≫ f ≫ kanComplexNerve.edgeMap b)
      (kanComplexNerve.edgeMap_degenerate T.1)).trans (Category.id_comp _))
  exact eq_of_heq (key _ hedge rfl)

/-- The underlying space of the represented orbispace is the Kan complex of maps out of the
point: `|X^(-)| = X^{*}`.
Catalogue: ht-def-underlying-space-of-an-orbispace-and-the-forgetful-functor. -/
theorem representedOrbispace_underlying (X : kanComplexNerve.{u} _⦋0⦌) :
    ((Orbispace.underlying (representedOrbispace.app _ X)).obj ⟨⟨0⟩⟩).obj =
      SimplicialCategory.sHom (Δ[0] : SSet.{u}) (X.obj ⟨⟨0⟩⟩).obj :=
  representedOrbispace_value X finiteAbelianClassifyingSpaces.point

/-- Every object `(T, η)` of `T_{/X}` carries an arrow `η` of `OS` whose target is `X`.
Catalogue: ht-def-the-infinity-category-t-x-of-objects-of-t-over-an-orbispace. -/
theorem Orbispace.over_arrow_target (X : Orbispace.{u}) :
    (pullback.snd _ _ ≫ pullback.fst _ _ : Orbispace.over X ⟶ _) ≫
        arrowEval Δ[0] orbispaces.{u} 1 =
      (pullback.snd _ _ ≫ pullback.snd _ _ : Orbispace.over X ⟶ orbispaces.{u}) ≫
        curry (fst Δ[0] orbispaces.{u} ≫ yonedaEquiv.symm X) := by
  have h := pullback.condition (f := lift (arrowEval Δ[0] orbispaces.{u} 0)
    (arrowEval Δ[0] orbispaces.{u} 1)) (g := lift (constDiagram Δ[0] orbispaces.{u})
      (curry (fst Δ[0] orbispaces.{u} ≫ yonedaEquiv.symm X))) =≫ snd _ _
  simp only [Category.assoc, lift_snd] at h
  exact (Category.assoc _ _ _).trans ((pullback.snd _ _ ≫= h).trans (Category.assoc _ _ _).symm)

/-- Every object `(T, η)` of `T_{/X}` carries an arrow `η` of `OS` whose source is `T(-)`.
Catalogue: ht-def-the-infinity-category-t-x-of-objects-of-t-over-an-orbispace. -/
theorem Orbispace.over_arrow_source (X : Orbispace.{u}) :
    (pullback.snd _ _ ≫ pullback.fst _ _ : Orbispace.over X ⟶ _) ≫
        arrowEval Δ[0] orbispaces.{u} 0 =
      Orbispace.over.π X ≫ Subcomplex.ι _ ≫ representedOrbispace ≫
        constDiagram Δ[0] orbispaces.{u} := by
  have h := pullback.condition (f := lift (arrowEval Δ[0] orbispaces.{u} 0)
    (arrowEval Δ[0] orbispaces.{u} 1)) (g := lift (constDiagram Δ[0] orbispaces.{u})
      (curry (fst Δ[0] orbispaces.{u} ≫ yonedaEquiv.symm X))) =≫ fst _ _
  have h' := pullback.condition (f := Subcomplex.ι finiteAbelianClassifyingSpaces.{u} ≫
    representedOrbispace) (g := overCategory.π (yonedaEquiv.symm X)) =≫
      constDiagram Δ[0] orbispaces.{u}
  simp only [Category.assoc, lift_fst] at h h'
  exact (Category.assoc _ _ _).trans ((pullback.snd _ _ ≫= h).trans h'.symm)

/-- `T_{/X}` has an object over every `T ∈ T` when `X` is the representable orbispace `T(-)`: the
pair `(T, id)`. -/
theorem Orbispace.over.exists_id (T : (finiteAbelianClassifyingSpaces.{u} : SSet) _⦋0⦌) :
    ∃ x : (Orbispace.over (representedOrbispace.{u}.app _ T.1)) _⦋0⦌,
      (Orbispace.over.π _).app _ x = T := by
  let v : Δ[0] ⟶ orbispaces.{u} := yonedaEquiv.symm T ≫ Subcomplex.ι _ ≫ representedOrbispace
  have hv : yonedaEquiv.symm (representedOrbispace.{u}.app _ T.1) = v := by
    apply yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, show v = yonedaEquiv.symm T ≫ (Subcomplex.ι _ ≫
      representedOrbispace) from rfl, yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  have hconst : ∀ i, constDiagram (Δ[1] ⊗ Δ[0]) orbispaces.{u} ≫ arrowEval Δ[0] orbispaces.{u} i =
      constDiagram Δ[0] orbispaces.{u} := fun i => by
    apply uncurry_injective
    rw [arrowEval, constDiagram, constDiagram, curry_pre_app, uncurry_curry, uncurry_curry,
      whiskerRight_snd]
  have h₁ : v ≫ constDiagram Δ[0] orbispaces.{u} = curry (fst Δ[0] Δ[0] ≫ v) := by
    rw [constDiagram, ← curry_natural_left, whiskerLeft_snd]
    exact congrArg (fun q => curry (q ≫ v)) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have h₂ : v ≫ curry (fst Δ[0] orbispaces.{u} ≫ yonedaEquiv.symm
      (representedOrbispace.{u}.app _ T.1)) = curry (fst Δ[0] Δ[0] ≫ v) := by
    rw [hv, ← curry_natural_left, whiskerLeft_fst_assoc]
  let w : Δ[0] ⟶ overCategory (yonedaEquiv.symm (representedOrbispace.{u}.app _ T.1)) :=
    pullback.lift (v ≫ constDiagram (Δ[1] ⊗ Δ[0]) orbispaces.{u}) v (by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · exact (Category.assoc _ _ _).trans (((Category.assoc _ _ _).trans
          (congrArg (v ≫ ·) ((congrArg (_ ≫ ·) (lift_fst _ _)).trans (hconst 0)))).trans
          (((Category.assoc _ _ _).trans (congrArg (v ≫ ·) (lift_fst _ _))).symm))
      · exact ((Category.assoc _ _ _).trans (((Category.assoc _ _ _).trans
          (congrArg (v ≫ ·) ((congrArg (_ ≫ ·) (lift_snd _ _)).trans (hconst 1)))).trans
          (h₁.trans h₂.symm))).trans
          (((Category.assoc _ _ _).trans (congrArg (v ≫ ·) (lift_snd _ _))).symm))
  refine ⟨yonedaEquiv (pullback.lift (yonedaEquiv.symm T) w (pullback.lift_snd _ _ _).symm), ?_⟩
  rw [← yonedaEquiv_comp]
  exact (congrArg yonedaEquiv (pullback.lift_fst _ _ _)).trans (Equiv.apply_symm_apply _ _)

/-- An object `(T, η)` of `T_{/X}` gives a point of `X_T`, the image of `id_T` under `η`: so
`T_{/X}` lies only over the objects at which `X` is not empty. -/
theorem Orbispace.over.nonempty_value (X : Orbispace.{u}) (x : (Orbispace.over X) _⦋0⦌) :
    Nonempty (((Orbispace.value X ((Orbispace.over.π X).app _ x)).obj ⟨⟨0⟩⟩).obj _⦋0⦌) := by
  let a : Δ[0] ⟶ (ihom (Δ[1] ⊗ Δ[0])).obj orbispaces.{u} :=
    yonedaEquiv.symm x ≫ pullback.snd _ _ ≫ pullback.fst _ _
  let T := (Orbispace.over.π X).app _ x
  have hπ : yonedaEquiv.symm x ≫ Orbispace.over.π X = yonedaEquiv.symm T :=
    yonedaEquiv.injective ((yonedaEquiv_comp _ _).trans
      (by rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]))
  have h₀ : a ≫ arrowEval Δ[0] orbispaces.{u} 0 =
      yonedaEquiv.symm T ≫ Subcomplex.ι _ ≫ representedOrbispace ≫
        constDiagram Δ[0] orbispaces.{u} := by
    rw [← hπ]
    exact (Category.assoc _ _ _).trans
      ((congrArg (yonedaEquiv.symm x ≫ ·) (Orbispace.over_arrow_source X)).trans
        (Category.assoc _ _ _).symm)
  have h₁ : a ≫ arrowEval Δ[0] orbispaces.{u} 1 =
      (yonedaEquiv.symm x ≫ pullback.snd _ _ ≫ pullback.snd _ _) ≫
        curry (fst Δ[0] orbispaces.{u} ≫ yonedaEquiv.symm X) :=
    ((Category.assoc _ _ _).trans
      (congrArg (yonedaEquiv.symm x ≫ ·) (Orbispace.over_arrow_target X))).trans
      (Category.assoc _ _ _).symm
  let ev := evalAt kanComplexNerve.{u} (opObjEquiv.symm T)
  let t₁ : Δ[1] ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from _
  let arr : Δ[1] ⟶ orbispaces.{u} := lift (lift (𝟙 Δ[1]) t₁) t₁ ≫ uncurry a
  have hend : ∀ i : Fin 2, arr.app _ (stdSimplex.obj₀Equiv.symm i) =
      yonedaEquiv ((a ≫ arrowEval Δ[0] orbispaces.{u} i) ≫
        evalAt orbispaces.{u} (stdSimplex.obj₀Equiv.symm 0)) := fun i => by
    rw [Category.assoc, arrowEval, pre_app_comp_evalAt, ← curry_uncurry a, curry_comp_evalAt]
    change (uncurry a).app _ _ = (uncurry a).app _ _
    exact congrArg _ (Prod.ext (Prod.ext rfl (stdSimplex.obj₀Equiv.injective (Fin.ext (by omega))))
      (stdSimplex.obj₀Equiv.injective (Fin.ext (by omega))))
  have hsrc : arr.app _ (stdSimplex.obj₀Equiv.symm 0) = representedOrbispace.app _ T.1 := by
    rw [hend, h₀, Category.assoc, Category.assoc, Category.assoc, constDiagram, curry_comp_evalAt,
      lift_snd, Category.comp_id, yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  have htgt : arr.app _ (stdSimplex.obj₀Equiv.symm 1) = X := by
    rw [hend, h₁, Category.assoc, curry_comp_evalAt, ← Category.assoc (lift _ _),
      lift_fst, ← Category.assoc, comp_const]
    exact yonedaEquiv_const _
  let e : Edge (representedOrbispace.{u}.app _ T.1) X :=
    Edge.mk (arr.app _ (stdSimplex.edge 1 0 1 (by decide)))
      ((δ_naturality_apply arr _ _).symm.trans ((congrArg _ (by decide)).trans hsrc))
      ((δ_naturality_apply arr _ _).symm.trans ((congrArg _ (by decide)).trans htgt))
  let φ := kanComplexNerve.edgeMapOfEdge (e.map ev)
  refine ⟨φ.app _ ?_⟩
  refine cast (congrArg (fun Y : SSet.{u} => Y _⦋0⦌) ?_)
    (SimplicialCategory.homEquiv' _ _ (𝟙 (T.1.obj ⟨⟨0⟩⟩).obj))
  exact (representedOrbispace_value T.1 T).symm

/-- The nerve of a groupoid that is equivalent, as a category, to a finite abelian group seen as a
one-object groupoid is a classifying space of a finite abelian group: the nerves of the two
functors of the equivalence are inverse to each other up to the homotopies that its unit and
counit give. -/
theorem isFiniteAbelianClassifyingSpace_nerve_of_equivalence {𝒢 : Type} [Groupoid.{0} 𝒢]
    (H : Type) [CommGroup H] [Finite H] (e : 𝒢 ≌ SingleObj H) :
    IsFiniteAbelianClassifyingSpace.{0} (nerve 𝒢) :=
  ⟨HigherCat.kanComplex_nerve_of_groupoid 𝒢, CommGrpCat.of H, ‹_›, nerveMap e.functor,
    nerveMap e.inverse,
    ⟨HigherCat.nerveHomotopy e.unitIso.inv⟩, ⟨HigherCat.nerveHomotopy e.counitIso.hom⟩⟩

/-- `T` holds every model of `BH` that is the nerve of a groupoid: if a groupoid is equivalent to
a finite abelian group `H` seen as a one-object groupoid, then the vertex of `S` at its nerve is a
vertex of `T`. -/
theorem vertexOf_nerve_mem_finiteAbelianClassifyingSpaces_of_equivalence {𝒢 : Type}
    [Groupoid.{0} 𝒢] (H : Type) [CommGroup H] [Finite H] (e : 𝒢 ≌ SingleObj H) :
    kanComplexNerve.vertexOf ⟨nerve 𝒢, HigherCat.kanComplex_nerve_of_groupoid 𝒢⟩ ∈
      finiteAbelianClassifyingSpaces.{0}.obj (Opposite.op ⦋0⦌) := fun f => by
  obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
  rw [op_id, Functor.map_id_apply]
  exact isFiniteAbelianClassifyingSpace_nerve_of_equivalence H e

/-- `B(ℤ/2)` is a vertex of `T`. -/
theorem vertexOf_nerve_zmod_two_mem_finiteAbelianClassifyingSpaces :
    kanComplexNerve.vertexOf ⟨nerve (SingleObj (Multiplicative (ZMod 2))),
        HigherCat.kanComplex_nerve_of_groupoid _⟩ ∈
      finiteAbelianClassifyingSpaces.{0}.obj (Opposite.op ⦋0⦌) :=
  vertexOf_nerve_mem_finiteAbelianClassifyingSpaces_of_equivalence _
    CategoryTheory.Equivalence.refl

/-- The codiscrete category on two objects is equivalent to the trivial group. -/
def codiscreteBoolEquivalence : Codiscrete Bool ≌ SingleObj PUnit.{1} where
  functor := { obj := fun _ => SingleObj.star _, map := fun _ => 𝟙 _ }
  inverse := { obj := fun _ => ⟨false⟩, map := fun _ => ⟨⟩ }
  unitIso := ⟨{ app := fun _ => ⟨⟩ }, { app := fun _ => ⟨⟩ }, rfl, rfl⟩
  counitIso := Iso.refl _

/-- `T` holds models of `BH` that are isomorphic to no nerve `BH`: the nerve of the codiscrete
category on two objects, a contractible Kan complex with two vertices, gives a vertex of `T`,
while the nerve of a group has a single vertex. -/
theorem vertexOf_nerve_codiscrete_mem_finiteAbelianClassifyingSpaces :
    kanComplexNerve.vertexOf ⟨nerve (Codiscrete Bool),
        HigherCat.kanComplex_nerve_codiscrete Bool⟩ ∈
      finiteAbelianClassifyingSpaces.{0}.obj (Opposite.op ⦋0⦌) ∧
      ∀ (H : Type) [Group H], IsEmpty (nerve (Codiscrete Bool) ≅ nerve (SingleObj H)) := by
  let : Groupoid (Codiscrete Bool) := { inv := fun _ => ⟨⟩ }
  refine ⟨vertexOf_nerve_mem_finiteAbelianClassifyingSpaces_of_equivalence PUnit
    codiscreteBoolEquivalence, fun H _ => ⟨fun i => ?_⟩⟩
  have h : ∀ a b : (nerve (Codiscrete Bool)) _⦋0⦌, a = b := fun a b =>
    (i.app (Opposite.op ⦋0⦌)).toEquiv.injective
      (nerveEquiv.injective (Subsingleton.elim (α := SingleObj H) _ _))
  exact Bool.false_ne_true (congrArg Codiscrete.as
    (nerveEquiv.symm.injective (h (nerveEquiv.symm ⟨false⟩) (nerveEquiv.symm ⟨true⟩))))

/-- A homotopy from an endomorphism `φ` of `BG` to the identity makes `φ` a conjugation on
edges: there is `τ` in `G` with `τ * φ(a) = a * τ` for every `a` in `G`. -/
private theorem exists_mul_edgeVal_map_eq {G : Type} [Group G]
    {φ : nerve (SingleObj G) ⟶ nerve (SingleObj G)} (hom : Homotopy φ (𝟙 _)) :
    ∃ τ : G, ∀ a : G, τ * edgeVal ((nerve.edgeMk (x := SingleObj.star G)
      (y := SingleObj.star G) a).map φ) = a * τ := by
  refine ⟨edgeVal ((edgeProdMk (Edge.id (nerveEquiv.symm (SingleObj.star G)))
    stdSimplexOneEdge).map hom.h), fun a => ?_⟩
  let ea := nerve.edgeMk (x := SingleObj.star G) (y := SingleObj.star G) a
  have h₁ := edgeVal_comp ((compStructProdMk (Edge.CompStruct.compId ea)
    (Edge.CompStruct.idComp stdSimplexOneEdge)).map hom.h)
  have h₂ := edgeVal_comp ((compStructProdMk (Edge.CompStruct.idComp ea)
    (Edge.CompStruct.compId stdSimplexOneEdge)).map hom.h)
  have hA : edgeVal ((edgeProdMk ea (Edge.id (stdSimplex.obj₀Equiv.symm 0 :
      (Δ[1] : SSet.{0}) _⦋0⦌))).map hom.h) = edgeVal (ea.map φ) := by
    apply edgeVal_congr
    change (ι₀ ≫ hom.h).app _ ea.edge = φ.app _ ea.edge
    exact congrArg (fun ψ => ψ.app _ ea.edge) hom.h₀
  have hB : edgeVal ((edgeProdMk ea (Edge.id (stdSimplex.obj₀Equiv.symm 1 :
      (Δ[1] : SSet.{0}) _⦋0⦌))).map hom.h) = a := by
    rw [edgeVal_congr (e' := ea)]
    · exact nerve.homEquiv_edgeMk (C := SingleObj G) (x := SingleObj.star _)
        (y := SingleObj.star _) a
    exact congrArg (fun ψ : nerve (SingleObj G) ⟶ nerve (SingleObj G) => ψ.app _ ea.edge) hom.h₁
  rw [hA] at h₁
  rw [hB] at h₂
  exact h₁.trans h₂.symm

/-- The nerve of a group `G` is a classifying space of a finite abelian group exactly when `G` is
finite and abelian: a homotopy equivalence of `BG` with `BH` gives an injective multiplicative
map of `G` into `H`. -/
theorem isFiniteAbelianClassifyingSpace_nerve_singleObj_iff (G : Type) [Group G] :
    IsFiniteAbelianClassifyingSpace.{0} (nerve (SingleObj G)) ↔
      Finite G ∧ ∀ a b : G, a * b = b * a := by
  constructor
  · rintro ⟨-, H, _, f, g, ⟨hom⟩, -⟩
    obtain ⟨τ, hτ⟩ := exists_mul_edgeVal_map_eq hom
    let F : G → H := fun a =>
      edgeVal ((nerve.edgeMk (x := SingleObj.star G) (y := SingleObj.star G) a).map f)
    have hF : Function.Injective F := fun a b hab => by
      have h : edgeVal ((nerve.edgeMk (x := SingleObj.star G) (y := SingleObj.star G) a).map
          (f ≫ g)) = edgeVal ((nerve.edgeMk (x := SingleObj.star G)
            (y := SingleObj.star G) b).map (f ≫ g)) :=
        congrArg (fun e => edgeVal (Edge.map e g)) (nerve.homEquiv.injective hab)
      have ha := hτ a
      rw [h, hτ b] at ha
      exact (mul_right_cancel ha).symm
    have hmul : ∀ a b : G, F (b * a) = F b * F a := fun a b => by
      obtain ⟨c⟩ := (nerve.nonempty_compStruct_iff (C := SingleObj G) (x₀ := SingleObj.star G)
        (x₁ := SingleObj.star G) (x₂ := SingleObj.star G) a b (b * a)).2 rfl
      exact (edgeVal_comp (c.map f)).symm
    refine ⟨Finite.of_injective F hF, fun a b => hF ?_⟩
    rw [hmul, hmul, mul_comm]
  · rintro ⟨_, hc⟩
    let : CommGroup G := { ‹Group G› with mul_comm := hc }
    exact ⟨HigherCat.kanComplex_nerve_of_groupoid _, CommGrpCat.of G, ‹_›, 𝟙 _, 𝟙 _,
      ⟨RelativeMorphism.Homotopy.ofEq (congrArg _ (Category.comp_id _))⟩,
      ⟨RelativeMorphism.Homotopy.ofEq (congrArg _ (Category.comp_id _))⟩⟩

/-- `B(S₃)` is not a classifying space of a finite abelian group: the symmetric group on three
letters is finite and not abelian. -/
theorem not_isFiniteAbelianClassifyingSpace_nerve_perm_three :
    ¬ IsFiniteAbelianClassifyingSpace.{0} (nerve (SingleObj (Equiv.Perm (Fin 3)))) := fun h =>
  absurd (((isFiniteAbelianClassifyingSpace_nerve_singleObj_iff _).1 h).2
    (Equiv.swap (0 : Fin 3) 1) (Equiv.swap (1 : Fin 3) 2)) (by decide)

/-- The nerve of a group `G` gives a vertex of `T` exactly when `G` is finite and abelian. -/
theorem vertexOf_nerve_singleObj_mem_finiteAbelianClassifyingSpaces_iff (G : Type) [Group G] :
    kanComplexNerve.vertexOf ⟨nerve (SingleObj G), HigherCat.kanComplex_nerve_of_groupoid _⟩ ∈
        finiteAbelianClassifyingSpaces.{0}.obj (Opposite.op ⦋0⦌) ↔
      Finite G ∧ ∀ a b : G, a * b = b * a :=
  (vertexOf_mem_finiteAbelianClassifyingSpaces_iff _).trans
    (isFiniteAbelianClassifyingSpace_nerve_singleObj_iff G)

/-- `B(S₃)` is not a vertex of `T`: the classifying space of a finite group that is not abelian
is left out. -/
theorem vertexOf_nerve_perm_three_notMem_finiteAbelianClassifyingSpaces :
    kanComplexNerve.vertexOf ⟨nerve (SingleObj (Equiv.Perm (Fin 3))),
        HigherCat.kanComplex_nerve_of_groupoid _⟩ ∉
      finiteAbelianClassifyingSpaces.{0}.obj (Opposite.op ⦋0⦌) := fun h =>
  absurd (((vertexOf_nerve_singleObj_mem_finiteAbelianClassifyingSpaces_iff _).1 h).2
    (Equiv.swap (0 : Fin 3) 1) (Equiv.swap (1 : Fin 3) 2)) (by decide)

open SimplicialCategory in
/-- A vertex of `S` is its Kan complex: two vertices with the same one are equal. -/
theorem kanComplexNerve.vertex_ext {s t : kanComplexNerve.{u} _⦋0⦌}
    (h : s.obj ⟨⟨0⟩⟩ = t.obj ⟨⟨0⟩⟩) : s = t := by
  obtain ⟨sO, sM, sId, sC⟩ := s
  obtain ⟨tO, tM, tId, tC⟩ := t
  have ho : sO = tO := funext fun ⟨⟨i⟩⟩ => by
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    exact h
  subst ho
  have hm : sM = tM := by
    funext i j
    obtain ⟨⟨i⟩⟩ := i
    obtain ⟨⟨j⟩⟩ := j
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    obtain rfl : j = 0 := Fin.fin_one_eq_zero j
    ext m x
    have hx : x = (eId SSet.{u}
        (⟨⟨0⟩⟩ : SimplicialThickening (ULift.{u} (Fin 1)))).app m PUnit.unit :=
      CategoryTheory.Functor.ext
        (fun k => SimplicialThickening.Path.ext (Set.ext fun a => by
          obtain rfl : a = ⟨0⟩ := Subsingleton.elim (α := ULift (Fin 1)) _ _
          exact iff_of_true ((show ComposableArrows _ _ from x).obj k).left rfl))
        (fun _ _ _ => kanComplexNerve.pathHom_ext _ _)
    rw [hx]
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (sId _) m) PUnit.unit).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app (tId _) m) PUnit.unit).symm
  subst hm
  rfl

/-- The arrow `η : T(-) → X` of an object `(T, η)` of `T_{/X}`, as a map `Δ[1] ⟶ OS`. -/
def Orbispace.over.arrow (X : Orbispace.{u}) (x : (Orbispace.over X) _⦋0⦌) :
    Δ[1] ⟶ orbispaces.{u} :=
  lift (lift (𝟙 Δ[1]) (stdSimplex.isTerminalObj₀.from _)) (stdSimplex.isTerminalObj₀.from _) ≫
    uncurry (yonedaEquiv.symm x ≫ pullback.snd _ _ ≫ pullback.fst _ _)

/-- Every map `η : T(-) → X` of orbispaces is the arrow of an object of `T_{/X}` over `T`. -/
theorem Orbispace.over.exists_arrow_eq (X : Orbispace.{u})
    (T : (finiteAbelianClassifyingSpaces.{u} : SSet) _⦋0⦌) (η : Δ[1] ⟶ orbispaces.{u})
    (h₀ : η.app _ (stdSimplex.obj₀Equiv.symm 0) = representedOrbispace.app _ T.1)
    (h₁ : η.app _ (stdSimplex.obj₀Equiv.symm 1) = X) :
    ∃ x : (Orbispace.over X) _⦋0⦌,
      (Orbispace.over.π X).app _ x = T ∧ Orbispace.over.arrow X x = η := by
  let φ : Δ[0] ⟶ (ihom (Δ[1] ⊗ Δ[0])).obj orbispaces.{u} :=
    curry (fst (Δ[1] ⊗ Δ[0]) Δ[0] ≫ fst Δ[1] Δ[0] ≫ η)
  have hφ : ∀ i, φ ≫ arrowEval Δ[0] orbispaces.{u} i =
      curry (fst Δ[0] Δ[0] ≫ SSet.const (stdSimplex.obj₀Equiv.symm i) ≫ η) := fun i => by
    apply uncurry_injective
    rw [arrowEval, curry_pre_app, uncurry_curry, uncurry_curry, whiskerRight_fst_assoc,
      lift_fst_assoc]
  let v : Δ[0] ⟶ orbispaces.{u} := yonedaEquiv.symm T ≫ Subcomplex.ι _ ≫ representedOrbispace
  have e₀ : SSet.const (stdSimplex.obj₀Equiv.symm 0) ≫ η = v := by
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, yonedaEquiv_const, yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact h₀
  have e₁ : SSet.const (stdSimplex.obj₀Equiv.symm 1) ≫ η = yonedaEquiv.symm X := by
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, yonedaEquiv_const, Equiv.apply_symm_apply]
    exact h₁
  have hv : v ≫ constDiagram Δ[0] orbispaces.{u} = curry (fst Δ[0] Δ[0] ≫ v) := by
    rw [constDiagram, ← curry_natural_left, whiskerLeft_snd]
    exact congrArg (fun q => curry (q ≫ v)) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have hX : v ≫ curry (fst Δ[0] orbispaces.{u} ≫ yonedaEquiv.symm X) =
      curry (fst Δ[0] Δ[0] ≫ yonedaEquiv.symm X) := by
    rw [← curry_natural_left, whiskerLeft_fst_assoc]
  let w : Δ[0] ⟶ overCategory (yonedaEquiv.symm X) :=
    pullback.lift φ v (by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · refine ((Category.assoc _ _ _).trans (congrArg (φ ≫ ·) (lift_fst _ _))).trans
          (((hφ 0).trans ?_).trans
            ((Category.assoc _ _ _).trans (congrArg (v ≫ ·) (lift_fst _ _))).symm)
        rw [e₀, hv]
      · refine ((Category.assoc _ _ _).trans (congrArg (φ ≫ ·) (lift_snd _ _))).trans
          (((hφ 1).trans ?_).trans
            ((Category.assoc _ _ _).trans (congrArg (v ≫ ·) (lift_snd _ _))).symm)
        rw [e₁, hX])
  let z : Δ[0] ⟶ Orbispace.over X :=
    pullback.lift (yonedaEquiv.symm T) w (pullback.lift_snd _ _ _).symm
  refine ⟨yonedaEquiv z, (yonedaEquiv_comp _ _).symm.trans
    ((congrArg yonedaEquiv (pullback.lift_fst _ _ _)).trans (Equiv.apply_symm_apply _ _)), ?_⟩
  have hz : z ≫ pullback.snd _ _ ≫ pullback.fst _ _ = φ :=
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (pullback.lift_snd _ _ _))).trans
      (pullback.lift_fst _ _ _)
  rw [Orbispace.over.arrow, Equiv.symm_apply_apply, hz, uncurry_curry, lift_fst_assoc, lift_fst_assoc, Category.id_comp]

open SimplicialCategory in
/-- The fibre of `T_{/X}` over `T` for the represented orbispace `X = K^(-)`: a map `f : T ⟶ K`,
that is, a point of `X_T = K^T`, gives an object `(T, η)` over `T` whose component at `T` takes
`id_T` to `f`. -/
theorem Orbispace.over.exists_of_hom (K : kanComplexNerve.KanCat.{u})
    (T : (finiteAbelianClassifyingSpaces.{u} : SSet) _⦋0⦌) (f : T.1.obj ⟨⟨0⟩⟩ ⟶ K) :
    ∃ x : (Orbispace.over (representedOrbispace.app _ (kanComplexNerve.vertexOf K))) _⦋0⦌,
      (Orbispace.over.π _).app _ x = T ∧
      (Orbispace.over.arrow _ x ≫ Orbispace.eval T).app _ (stdSimplex.edge 1 0 1 (by decide)) =
        kanComplexNerve.mapFunctor.app _ (opObjEquiv.symm (kanComplexNerve.{u}.σ 0 T.1),
          StableIndExample.edgeOfKanMap f) ∧
      (kanComplexNerve.edgeMap (kanComplexNerve.mapFunctor.app _
          (opObjEquiv.symm (kanComplexNerve.{u}.σ 0 T.1), StableIndExample.edgeOfKanMap f))).app _
          (homEquiv' _ _ (𝟙 (T.1.obj ⟨⟨0⟩⟩).obj)) =
        homEquiv' _ _ f.hom := by
  let e := StableIndExample.edgeOfKanMap f
  let m : Δ[1] ⟶ orbispaces.{u} := yonedaEquiv.symm e ≫ representedOrbispace
  have h₀ : m.app _ (stdSimplex.obj₀Equiv.symm 0) = representedOrbispace.app _ T.1 := by
    change representedOrbispace.app _ ((yonedaEquiv.symm e).app _ _) = _
    exact congrArg _ ((congrArg (fun g => kanComplexNerve.{u}.map g e) (by decide)).trans
      (kanComplexNerve.vertex_ext (s := kanComplexNerve.{u}.δ 1 e) rfl))
  have h₁ : m.app _ (stdSimplex.obj₀Equiv.symm 1) =
      representedOrbispace.app _ (kanComplexNerve.vertexOf K) := by
    change representedOrbispace.app _ ((yonedaEquiv.symm e).app _ _) = _
    exact congrArg _ ((congrArg (fun g => kanComplexNerve.{u}.map g e) (by decide)).trans
      (kanComplexNerve.vertex_ext (s := kanComplexNerve.{u}.δ 0 e)
        (t := kanComplexNerve.vertexOf K) rfl))
  obtain ⟨x, hx, hη⟩ := Orbispace.over.exists_arrow_eq _ T m h₀ h₁
  refine ⟨x, hx, ?_, ?_⟩
  · rw [hη]
    change (representedOrbispace.{u} ≫ evalAt _ (opObjEquiv.symm T)).app _
      ((yonedaEquiv.symm e).app _ _) = _
    rw [representedOrbispace, Category.assoc, pre_app_comp_evalAt, kanComplexNerve.yoneda,
      curry_comp_evalAt]
    refine congrArg₂ (fun a b => kanComplexNerve.mapFunctor.app _ (a, b)) ?_ ?_
    · exact congrArg (fun θ : ⦋1⦌ ⟶ ⦋0⦌ =>
        opObjEquiv.symm (kanComplexNerve.{u}.map θ.op T.1)) (Subsingleton.elim _ _)
    · exact (congrArg (fun g => kanComplexNerve.{u}.map g e)
        (show _ = 𝟙 (Opposite.op ⦋1⦌) by decide)).trans (Functor.map_id_apply _ _ _)
  · refine Eq.trans (kanComplexNerve.edgeMap_mapFunctor (kanComplexNerve.{u}.σ 0 T.1) e
      (𝟙 (T.1.obj ⟨⟨0⟩⟩).obj)) ?_
    refine congrArg (homEquiv' (T.1.obj ⟨⟨0⟩⟩).obj K.obj) ?_
    have he : kanComplexNerve.edgeMap e = f.hom := by
      have hm : e.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ = toUnit _ ≫ eHomEquiv SSet f := by
        simp only [e, StableIndExample.edgeOfKanMap]
        rfl
      have hv : ∀ y, (e.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app (Opposite.op ⦋0⦌) y = homEquiv' _ _ f := fun y => by
        rw [hm]
        rfl
      unfold kanComplexNerve.edgeMap
      erw [hv, Equiv.symm_apply_apply]
    have h1 := kanComplexNerve.edgeMap_degenerate T.1
    refine Eq.trans ?_ (Category.id_comp f.hom)
    exact congr_arg₂ (fun g h => g ≫ h) h1 ((Category.id_comp _).trans he)

/-- A map `a : T₀ ⟶ T₁` of `T` acts on `X^(-)` by precomposition, `f ↦ f ∘ a`. -/
theorem representedOrbispace_precomp (X : kanComplexNerve.{u} _⦋0⦌)
    (a : (finiteAbelianClassifyingSpaces.{u} : SSet) _⦋1⦌)
    (f : (a.1.obj ⟨⟨1⟩⟩).obj ⟶ (X.obj ⟨⟨0⟩⟩).obj) :
    ∃ y : kanComplexNerve.{u} _⦋1⦌,
      (homOfVertex (representedOrbispace.app _ X)).app _ (opObjEquiv.symm a) = y ∧
      ∃ (hs : (y.obj ⟨⟨0⟩⟩).obj =
          SimplicialCategory.sHom (a.1.obj ⟨⟨1⟩⟩).obj (X.obj ⟨⟨0⟩⟩).obj)
        (ht : (y.obj ⟨⟨1⟩⟩).obj =
          SimplicialCategory.sHom (a.1.obj ⟨⟨0⟩⟩).obj (X.obj ⟨⟨0⟩⟩).obj),
        (eqToHom hs.symm ≫ kanComplexNerve.edgeMap y ≫ eqToHom ht).app _
            (SimplicialCategory.homEquiv' _ _ f) =
          SimplicialCategory.homEquiv' _ _ (kanComplexNerve.edgeMap a.1 ≫ f) := by
  refine ⟨_, representedOrbispace_edge X a, rfl, rfl, ?_⟩
  exact kanComplexNerve.edgeMap_mapFunctor_degenerate X a.1 f

end SSet
