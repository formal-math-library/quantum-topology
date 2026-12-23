/-
Two-simplices of one-member families as triangles of components.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Extension.SimplexComponents
import Canon.Bridge.Proofs.FactorizationHomology.Reading.Unary
import Canon.Lemmas.InfinityCat.CoherentTriangle
import Canon.Lemmas.InfinityCat.OperadicNerveMapCells

/-!
# Two-simplices of one-member families

* `segmentPath`: the straight path of an inclusion of paths, which represents its class.
* `exists_eq_triangle_components`: a 2-simplex of one-member families is the triangle of the
  components of its edges and a path of components in the class of the triangle.
-/

open CategoryTheory Simplicial Opposite SimplicialCategory InfinityCat

noncomputable section

namespace FactorizationHomology.Bridge

universe w

variable {C : Type (w + 2)} [Category.{w + 1} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type (w + 1)} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}

theorem simplexMap_pathEdge {X Y : OperadicNerve.Fam U hC} {f g : X ⟶ Y} (γ : Path f g)
    (s : stdSimplex ℝ (Fin 2)) :
    OperadicNerve.Fam.simplexMap (d := op ⦋1⦌) (OperadicNerve.Fam.pathEdge γ) s =
      γ (stdSimplexHomeomorphUnitInterval s) :=
  rfl

section Segment

variable {J : Type (w + 1)} [LinearOrder J]
  (S : EnrichedFunctor SSet.{w + 1} (SimplicialThickening J) (OperadicNerve.Fam U hC))
  {i j : SimplicialThickening J} {p q : i ⟶ j} (v : p ⟶ q)

/-- The straight path between the two vertices of a segment. -/
def unitSegment : Path (stdSimplex.vertex (S := ℝ) (0 : Fin 2)) (stdSimplex.vertex (S := ℝ) 1) where
  toFun t := stdSimplexHomeomorphUnitInterval.symm t
  continuous_toFun := stdSimplexHomeomorphUnitInterval.symm.continuous
  source' := stdSimplexHomeomorphUnitInterval.symm_apply_eq.2 rfl
  target' := stdSimplexHomeomorphUnitInterval.symm_apply_eq.2 rfl

/-- The straight path of morphisms of an inclusion of paths. -/
def segmentPath : Path (pointHom S p) (pointHom S q) :=
  ((unitSegment.map (singularMap (X := TopCat.of (S.obj i ⟶ S.obj j))
    (pathSimplex S v)).continuous).cast
      (singularMap_vertex (pathSimplex S v) 0).symm
      (singularMap_vertex (pathSimplex S v) 1).symm).cast
    (vertex_of_chain S (ComposableArrows.mk₁ v) 0 p rfl).symm
    (vertex_of_chain S (ComposableArrows.mk₁ v) 1 q rfl).symm

theorem thickClass_eq_segmentPath : thickClass S v = .mk (segmentPath S v) :=
  Path.Homotopic.Quotient.eq.2 ((edgeOfSimplex_unique (pathSimplex S v) unitSegment).pathCast _ _)

theorem pathEdge_segmentPath :
    OperadicNerve.Fam.pathEdge (segmentPath S v) = pathSimplex S v :=
  OperadicNerve.Fam.simplexMap_injective (ContinuousMap.ext fun s =>
    (simplexMap_pathEdge _ _).trans
      (congrArg (singularMap (X := TopCat.of (S.obj i ⟶ S.obj j)) (pathSimplex S v))
        (stdSimplexHomeomorphUnitInterval.symm_apply_apply s)))

end Segment

/-! ### One-member families and their components -/

theorem eq_singleObj_member {X : OperadicNerve.Fam U hC} (hX : X.1 = 1) :
    X = OperadicNerve.Fam.singleObj U hC (member X hX) := by
  obtain ⟨n, m⟩ := X
  change n = 1 at hX
  subst hX
  exact congrArg (Sigma.mk 1) (funext fun i => congrArg m (Subsingleton.elim _ _))

theorem exists_eq_singleObj {X : OperadicNerve.Fam U hC} (hX : X.1 = 1) :
    ∃ a : C, X = OperadicNerve.Fam.singleObj U hC a :=
  ⟨_, eq_singleObj_member hX⟩

variable (hU : ∀ {X Y : C} (f : X ⟶ Y), Function.Injective (U.map f))

/-- A morphism of one-member families that discards nothing is that of its component. -/
theorem singleFunctor_map_component {X Y : OperadicNerve.Fam U hC} (hX : X.1 = 1) (hY : Y.1 = 1)
    (f : X ⟶ Y) (hf : IsKept f) :
    (singleFunctor (hC := hC) hU).map (component hX hY f hf) =
      eqToHom (eq_singleObj_member hX).symm ≫ f ≫ eqToHom (eq_singleObj_member hY) := by
  obtain ⟨a, rfl⟩ := exists_eq_singleObj hX
  obtain ⟨b, rfl⟩ := exists_eq_singleObj hY
  have e : (singleFunctor (hC := hC) hU).map (component hX hY f hf) = f := by
    refine Subtype.ext (funext fun i => ?_)
    obtain rfl : i = onePos hX := eq_onePos hX i
    exact (apply_onePos hX hY f hf).symm
  exact e.trans ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- Triangles with the same families, morphisms and path are equal. -/
theorem triangle_congr_eqToHom {X Y Z X' Y' Z' : OperadicNerve.Fam U hC} (eX : X' = X) (eY : Y' = Y)
    (eZ : Z' = Z) {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z} (γ : Path h (f ≫ g)) {f' : X' ⟶ Y'}
    {g' : Y' ⟶ Z'} {h' : X' ⟶ Z'} (γ' : Path h' (f' ≫ g'))
    (hf : f' = eqToHom eX ≫ f ≫ eqToHom eY.symm) (hg : g' = eqToHom eY ≫ g ≫ eqToHom eZ.symm)
    (hγ : ∀ t, γ' t = eqToHom eX ≫ γ t ≫ eqToHom eZ.symm) :
    OperadicNerve.triangle f' g' γ' = OperadicNerve.triangle f g γ := by
  subst eX eY eZ
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hf hg hγ
  subst hf hg
  obtain rfl : h' = h := by
    have := hγ 0
    rwa [γ'.source, γ.source] at this
  rw [show γ' = γ from Path.ext (funext hγ)]

/-- A 2-simplex of one-member families is the triangle of the components of its edges and a path
of components in the class of its triangle. -/
theorem exists_eq_triangle_components (σ : (OperadicNerve U hC) _⦋2⦌)
    (hS : IsUnarySimplex (show EnrichedFunctor SSet.{w + 1}
      (SimplicialThickening (ULift.{w + 1} (Fin 3))) (OperadicNerve.Fam U hC) from σ))
    (h₀₁ : (⟨0⟩ : ULift.{w + 1} (Fin 3)) ≤ ⟨1⟩) (h₁₂ : (⟨1⟩ : ULift.{w + 1} (Fin 3)) ≤ ⟨2⟩) :
    ∃ c : Path (hS.edgeComponent (h₀₁.trans h₁₂)) (hS.edgeComponent h₀₁ ≫ hS.edgeComponent h₁₂),
      Path.Homotopic.Quotient.mk c = hS.triangleClass h₀₁ h₁₂ ∧
      σ = OperadicNerve.triangle ((singleFunctor (hC := hC) hU).map (hS.edgeComponent h₀₁))
        ((singleFunctor (hC := hC) hU).map (hS.edgeComponent h₁₂))
        ((c.map (continuous_singleFunctor_map hU _ _)).cast rfl
          ((singleFunctor (hC := hC) hU).map_comp _ _).symm) := by
  let S : EnrichedFunctor SSet.{w + 1} (SimplicialThickening (ULift.{w + 1} (Fin 3)))
    (OperadicNerve.Fam U hC) := σ
  let v : CoherentNerve.edgePath (⟨0⟩ : ULift.{w + 1} (Fin 3)) ⟨2⟩ (h₀₁.trans h₁₂) ⟶
      CoherentNerve.edgePath (⟨0⟩ : ULift.{w + 1} (Fin 3)) ⟨1⟩ h₀₁ ≫
        CoherentNerve.edgePath (⟨1⟩ : ULift.{w + 1} (Fin 3)) ⟨2⟩ h₁₂ :=
    OrderData.pathHom (OrderData.edgePath_subset_comp h₀₁ h₁₂)
  let γ := (segmentPath S v).cast rfl (pointHom_comp S _ _).symm
  let c := (componentPath (hS.card _) (hS.card _) (hS.isKept _) (hS.isKept _)
    (segmentPath S v)).cast rfl (hS.pathComponent_comp _ _).symm
  refine ⟨c, ?_, ?_⟩
  · refine Eq.symm ((congrArg (fun q => (componentClass (hS.card _) (hS.card _) (hS.isKept _)
      (hS.isKept _) q).cast rfl (hS.pathComponent_comp _ _).symm)
        (thickClass_eq_segmentPath S v)).trans ?_)
    exact (Path.Homotopic.Quotient.mk_cast _ _ _).symm
  · have hσ : σ = OperadicNerve.triangle (pointHom S (CoherentNerve.edgePath _ _ h₀₁))
        (pointHom S (CoherentNerve.edgePath _ _ h₁₂)) γ := by
      refine (CoherentNerve.eq_triangle S).trans ?_
      exact CoherentNerve.triangle_congr rfl rfl ((pathEdge_segmentPath S v).trans
        (congrArg (pathSimplex S) (OrderData.subsingleton_pathHom v _))).symm _ _
    refine hσ.trans (triangle_congr_eqToHom (eq_singleObj_member (hS.card _)).symm
      (eq_singleObj_member (hS.card _)).symm (eq_singleObj_member (hS.card _)).symm γ _
      (singleFunctor_map_component hU _ _ _ _) (singleFunctor_map_component hU _ _ _ _)
      fun t => ?_).symm
    exact singleFunctor_map_component hU _ _ _ (isKept_path (hS.isKept _) _ t)

end FactorizationHomology.Bridge

end
