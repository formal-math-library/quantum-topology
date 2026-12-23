import Canon.Bridge.Proofs.InfinityCat.Rigid.MonoidalSection.Operations
import Canon.Bridge.Proofs.InfinityCat.SpectrumModules.AlgebraSegal

/-!
# Arrows of infinity-categories that are operators

The arrow under an edge of the infinity-category of infinity-categories is that of an operator
when it is naturally equivalent to the functor of products under a multilinear morphism of
families.  The edges of the operad of presentable infinity-categories are of this kind, and so is
a functor that is, followed by each projection, a projection followed by a functor preserving
small colimits.

## Main results

* `InfinityCat.PrLTensor.exists_operatorArrow_toCatInfty`: edges of the operad.
* `InfinityCat.PrLTensor.exists_operator_of_projections`: products of functors.
* `InfinityCat.PrLTensor.areNaturallyEquivalent_of_triangle`: triangles compose the arrows.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite SSet

noncomputable section

namespace InfinityCat

/-- The functor of products is functorial. -/
theorem CatFamily.productHom_comp {X Y Z : CatFamily.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    CatFamily.productHom (f ≫ g) = CatFamily.productHom f ≫ CatFamily.productHom g :=
  piSSet_hom_ext fun k => by
    ext d x
    rfl

namespace PrLTensor

open PresentableFamily

variable {X Y Z : PresentableFamily.{w, u}}

/-- An edge between vertices with given values has an arrow between them. -/
theorem exists_arrow {x y : CatInfty.{u} _⦋0⦌} (e : Edge x y) {A B : CatObj.{u}}
    (hA : (EnrichedFunctor.obj x ⟨⟨0⟩⟩ : CatObj.{u}) = A)
    (hB : (EnrichedFunctor.obj y ⟨⟨0⟩⟩ : CatObj.{u}) = B) :
    ∃ f : A ⟶ B, Straightening.arrowOfEdge (C := CatObj.{u}) e.edge = Arrow.mk f := by
  subst hA hB
  exact ⟨_, CatTransfer.arrowOfEdge_edge e⟩

/-- The arrow of the long side of a triangle is equivalent to the composite of the short sides. -/
theorem areNaturallyEquivalent_of_triangle (T : CatInfty.{u} _⦋2⦌) {A B C : CatObj.{u}}
    {f : A ⟶ B} {g : B ⟶ C} {h : A ⟶ C}
    (h₂ : Straightening.arrowOfEdge (C := CatObj.{u}) (CatInfty.{u}.δ 2 T) = Arrow.mk f)
    (h₀ : Straightening.arrowOfEdge (C := CatObj.{u}) (CatInfty.{u}.δ 0 T) = Arrow.mk g)
    (h₁ : Straightening.arrowOfEdge (C := CatObj.{u}) (CatInfty.{u}.δ 1 T) = Arrow.mk h) :
    AreNaturallyEquivalent (X := A.carrier) (Y := C.carrier) h (f ≫ g) := by
  obtain ⟨e, he₁, he₀⟩ := Straightening.exists_edge_of_arrowOfEdge_eq (C := CatObj.{u}) T h₂ h₀ h₁
  exact CatTransfer.areNaturallyEquivalent_of_edge e he₁ he₀

/-- The arrow under an edge of the operad is the functor of products of its morphism. -/
theorem exists_operatorArrow_toCatInfty (t : PrLTensor.{w, u} _⦋1⦌)
    {x y : PrLTensor.{w, u} _⦋0⦌} (hx : PrLTensor.{w, u}.δ 1 t = x)
    (hy : PrLTensor.{w, u}.δ 0 t = y) :
    ∃ o : toCatFamily (vertexFamily x) ⟶ toCatFamily (vertexFamily y),
      IsMultilinear.{w} o ∧
        Straightening.arrowOfEdge (C := CatObj.{u}) (toCatInfty.app _ t) =
          Arrow.mk (show CatFamily.productObj (toCatFamily (vertexFamily x)) ⟶
            CatFamily.productObj (toCatFamily (vertexFamily y)) from CatFamily.productHom o) ∧
        proj.{w, u}.app _ t = ComposableArrows.mk₁
          (show FinPtd.of.{u + 1} (vertexFamily x).1 ⟶ FinPtd.of (vertexFamily y).1 from
            CatFamily.index o) := by
  subst hx hy
  obtain ⟨X, Y, ⟨f, hf⟩, rfl⟩ := exists_eq_homEdge t
  refine ⟨f, ?_, ?_, proj_app_edge_ofNerve _⟩
  · have := hf (𝟙 _)
    simp only [op_id, CategoryTheory.Functor.map_id, Set.mem_ofPred_eq] at this
    exact (congrArg IsMultilinear.{w}
      ((homEquiv' (toCatFamily X) (toCatFamily Y)).symm_apply_apply f)).mp this
  · let e : Edge (X := PrLTensor.{w, u}) _ _ := Edge.mk' (homEdge (⟨f, hf⟩ : X ⟶ Y))
    refine (CatTransfer.arrowOfEdge_edge (e.map toCatInfty)).trans ?_
    exact congrArg Arrow.mk (mapOf_toCatInfty_homEdge _)

/-- An arrow over a degenerate edge does not change composites. -/
theorem mk₁_comp_of_degenerate {A B C : FinPtd.{u}} (α : A ⟶ B) (β : B ⟶ C)
    (k : NFin.{u} _⦋0⦌) (h : ComposableArrows.mk₁ β = NFin.{u}.σ 0 k) :
    (ComposableArrows.mk₁ (α ≫ β) : ComposableArrows FinPtd.{u} 1) = ComposableArrows.mk₁ α := by
  have hl : B = nerveEquiv k := congrArg (fun z : ComposableArrows FinPtd.{u} 1 => z.obj 0) h
  have hr : C = nerveEquiv k := congrArg (fun z : ComposableArrows FinPtd.{u} 1 => z.obj 1) h
  subst hl hr
  obtain rfl : β = 𝟙 _ := Arrow.mk_injective _ _
    ((congrArg (fun z : ComposableArrows FinPtd.{u} 1 => Arrow.mk z.hom) h).trans
      (congrArg Arrow.mk (CategoryTheory.Functor.map_id
        (k : ComposableArrows FinPtd.{u} 0) (0 : Fin 1))))
  rw [Category.comp_id]

/-- A functor of products that is on each member a functor preserving small colimits is an
operator over the identity. -/
theorem exists_operator_of_projections {n : ℕ} (hX : X.1 = n) (hY : Y.1 = n)
    {v : (CatFamily.productObj (toCatFamily X)).carrier ⟶
      (CatFamily.productObj (toCatFamily Y)).carrier}
    (h : ∀ i : Fin n, ∃ φ : (toCatFamily X).member (Fin.cast hX.symm i) ⟶
        (toCatFamily Y).member (Fin.cast hY.symm i),
      SSet.PreservesSmallColimits.{w} φ ∧
        AreNaturallyEquivalent (v ≫ piSSetProj (X := (toCatFamily Y).member) (Fin.cast hY.symm i))
          (piSSetProj (X := (toCatFamily X).member) (Fin.cast hX.symm i) ≫ φ)) :
    ∃ o : toCatFamily X ⟶ toCatFamily Y, IsMultilinear.{w} o ∧
      AreNaturallyEquivalent v (CatFamily.productHom o) ∧
      (ComposableArrows.mk₁ (show FinPtd.of.{u + 1} X.1 ⟶ FinPtd.of Y.1 from CatFamily.index o) :
        ComposableArrows FinPtd.{u + 1} 1) = NFin.{u + 1}.σ 0 (NFin.pt n) := by
  obtain ⟨n', C⟩ := X
  obtain ⟨m', D⟩ := Y
  obtain rfl : n' = n := hX
  obtain rfl : m' = n' := hY
  choose φ hφ hv using h
  let X' : CatFamily.{u} := toCatFamily ⟨m', C⟩
  let Y' : CatFamily.{u} := toCatFamily ⟨m', D⟩
  let ops : ∀ j : Fin m', X'.inputs (fun i => some i) j ⟶ Y'.member j := fun j =>
    piSSetProj (X := fun i : {i : Fin m' // some i = some j} => X'.member i.1) ⟨j, rfl⟩ ≫ φ j
  refine ⟨CatFamily.homMk X' Y' (fun i => some i) ops, ?_, ?_, ?_⟩
  · intro j
    refine (congrArg PreservesColimitsSeparately.{w}
      (CatFamily.operation_homMk (X := X') (Y := Y') (fun i => some i) ops j)).mpr ?_
    rintro ⟨i, hi⟩ x
    obtain rfl : i = j := Option.some.inj hi
    exact (congrArg SSet.PreservesSmallColimits.{w} ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ φ i) (piSSetInsert_proj_self
        (X := fun i' : {i' : Fin m' // some i' = some i} => X'.member i'.1) ⟨i, rfl⟩ x)).trans
          (Category.id_comp _)))).mpr (hφ i)
  · have hv' : v = piSSetLift fun j => v ≫ piSSetProj (X := Y'.member) j :=
      piSSet_hom_ext fun _ => rfl
    rw [hv']
    refine AreNaturallyEquivalent.piSSet_lift fun j => ?_
    refine (congrArg (AreNaturallyEquivalent _) ?_).mp (hv j)
    exact (congrArg ((piSSetLift fun i : {i : Fin m' // some i = some j} =>
      piSSetProj (X := X'.member) i.1) ≫ ·)
        (CatFamily.operation_homMk (X := X') (Y := Y') (fun i => some i) ops j)).symm
  · refine ComposableArrows.ext₁ rfl rfl ?_
    exact (CategoryTheory.Functor.map_id (NFin.pt.{u + 1} m' : ComposableArrows FinPtd.{u + 1} 0)
      (0 : Fin 1)).symm

end PrLTensor

end InfinityCat
