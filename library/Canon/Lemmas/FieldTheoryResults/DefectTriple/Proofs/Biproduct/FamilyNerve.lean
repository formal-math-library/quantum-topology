/-
Maps and homotopies of operadic nerves given by continuous functors between categories of
families.
-/
import Canon.Lemmas.ChainFactorization.NerveEdges
import Canon.Lemmas.InfinityCat.CodiscreteNerveProduct
import Canon.Lemmas.ChainFactorization.OperadicNerveFunctor
import Canon.Lemmas.InfinityCat.CoherentTransformation
import Canon.Lemmas.InfinityCat.OperadicNerveKan
import Canon.Lemmas.InfinityCat.OperadicNerveMonoidal
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Biproduct.NerveExt
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Proofs.Biproduct.Pushforward

/-!
# Operadic nerves along functors of families

A functor between categories of families that is continuous on morphisms gives a map of operadic
nerves, and a natural transformation of two such functors gives a homotopy, with the edges of the
components.  When functors and components lie over functors and a transformation of pointed
finite sets and the components push families to unions, the homotopy is a pushforward.

See more: Lurie, *Higher algebra*, 2.1.1.23 and 2.4.4.

## Main definitions and results

* `FieldTheoryResults.DefectTriple.famNerveMap`, `FieldTheoryResults.DefectTriple.famNerveHomotopy`
* `FieldTheoryResults.DefectTriple.famNerveMap_comp_proj`
* `FieldTheoryResults.DefectTriple.isPushforward_famNerveHomotopy`
* `FieldTheoryResults.DefectTriple.areNaturallyEquivalentOver_famNerveMap`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat InfinityCat.OperadicNerve ChainFactorization

noncomputable section

namespace FieldTheoryResults.DefectTriple

attribute [local instance] indexQuasicategory

variable {C : Type (u + 1)} [Category.{u} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type u} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
  {C' : Type (u + 1)} [Category.{u} C'] [∀ X Y : C', TopologicalSpace (X ⟶ Y)]
  {U' : C' ⥤ Type u} {hC' : ∀ X Y Z : C', Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
  {C'' : Type (u + 1)} [Category.{u} C''] [∀ X Y : C'', TopologicalSpace (X ⟶ Y)]
  {U'' : C'' ⥤ Type u}
  {hC'' : ∀ X Y Z : C'', Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
  {G G₀ G₁ : Fam U hC ⥤ Fam U' hC'}

/-- A functor of families is continuous on morphisms. -/
def IsContinuousOnHoms (G : Fam U hC ⥤ Fam U' hC') : Prop :=
  ∀ X Y : Fam U hC, Continuous fun F : X ⟶ Y => G.map F

/-- The simplicial functor of a continuous functor of families. -/
def famEnriched (hG : IsContinuousOnHoms G) : EnrichedFunctor SSet.{u} (Fam U hC) (Fam U' hC') where
  obj := G.obj
  map X Y := TopCat.toSSet.map (TopCat.ofHom ⟨fun F => G.map F, hG X Y⟩)
  map_id X := by
    refine (Category.assoc _ _ _).trans ?_
    rw [← Functor.map_comp]
    refine congrArg (fun f => Functor.LaxMonoidal.ε TopCat.toSSet ≫ TopCat.toSSet.map f) ?_
    ext
    exact G.map_id X
  map_comp X Y Z := by
    refine (Category.assoc _ _ _).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _)
    rw [Functor.LaxMonoidal.μ_natural]
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    rw [← Functor.map_comp, ← Functor.map_comp]
    refine congrArg (fun f => Functor.LaxMonoidal.μ TopCat.toSSet _ _ ≫ TopCat.toSSet.map f) ?_
    ext p
    exact G.map_comp p.1 p.2

/-- The map of operadic nerves of a continuous functor of families. -/
def famNerveMap (hG : IsContinuousOnHoms G) : OperadicNerve U hC ⟶ OperadicNerve U' hC' :=
  CoherentNerve.mapOfEnriched (famEnriched hG)

/-- The value on the edge of a morphism of families is the edge of its image. -/
theorem famNerveMap_app_edge (hG : IsContinuousOnHoms G) {X Y : Fam U hC} (F : X ⟶ Y) :
    (famNerveMap hG).app _ (edge F) = edge (G.map F) := by
  refine (mapOfEnriched_app_edge _ F).trans ?_
  rw [CoherentNerve.underlying_map, OperadicNerve.Fam.homEquiv'_eq]
  exact congrArg edge ((OperadicNerve.Fam.homEquiv'_symm_eq _).trans rfl)

/-- Every edge is that of a morphism of families. -/
theorem exists_eq_edge (e : (OperadicNerve U hC) _⦋1⦌) :
    ∃ (X Y : Fam U hC) (F : X ⟶ Y), e = edge F :=
  ⟨_, _, _, CoherentNerve.eq_ofOrderFunctor_mk₁ e⟩

/-- A continuous functor over a functor of pointed finite sets gives a map over its nerve. -/
theorem famNerveMap_comp_proj (hG : IsContinuousOnHoms G) {Φ : FinPtd.{u + 1} ⥤ FinPtd.{u + 1}}
    (h : ∀ {X Y : Fam U hC} (F : X ⟶ Y), (proj U' hC').app _ (edge (G.map F)) =
      ComposableArrows.mk₁ (Φ.map (X := FinPtd.of X.1) (Y := FinPtd.of Y.1) (Fam.Hom.index F))) :
    famNerveMap hG ≫ proj U' hC' = proj U hC ≫ indexMap Φ := by
  refine nerve_hom_ext_of_edges fun e => ?_
  obtain ⟨X, Y, F, rfl⟩ := exists_eq_edge e
  refine (congrArg ((proj U' hC').app _) (famNerveMap_app_edge hG F)).trans ((h F).trans ?_)
  refine (CoherentNerve.mk₁_comp _ Φ).symm.trans ?_
  exact (congrArg (fun x => (indexMap Φ).app (op ⦋1⦌) x) (proj_app_edge F).symm)

/-- Components natural for two functors of families are natural on all simplices of maps. -/
theorem isNatural_of_natTrans (hG₀ : IsContinuousOnHoms G₀) (hG₁ : IsContinuousOnHoms G₁)
    (η : G₀ ⟶ G₁) :
    CoherentNerve.IsNatural (F₀ := famEnriched hG₀) (F₁ := famEnriched hG₁) η.app := by
  intro X Y d x
  refine Fam.simplexMap_injective (ContinuousMap.ext fun t => ?_)
  have hX := Fam.simplexMap_constSimplex (η.app X) d t
  have hY := Fam.simplexMap_constSimplex (η.app Y) d t
  refine (Fam.simplexMap_sComp _ _ t).trans (Eq.trans ?_ (Fam.simplexMap_sComp _ _ t).symm)
  refine (congrArg (· ≫ G₁.map (Fam.simplexMap x t)) hX).trans ?_
  exact (η.naturality (Fam.simplexMap x t)).symm.trans
    (congrArg (G₀.map (Fam.simplexMap x t) ≫ ·) hY).symm

/-- The homotopy of operadic nerves of a natural transformation. -/
def famNerveHomotopy (hG₀ : IsContinuousOnHoms G₀) (hG₁ : IsContinuousOnHoms G₁)
    (η : G₀ ⟶ G₁) : OperadicNerve U hC ⊗ Δ[1] ⟶ OperadicNerve U' hC' :=
  CoherentNerve.transformation (F₀ := famEnriched hG₀) (F₁ := famEnriched hG₁) η.app
    (isNatural_of_natTrans hG₀ hG₁ η)

section Homotopy

variable (hG₀ : IsContinuousOnHoms G₀) (hG₁ : IsContinuousOnHoms G₁) (η : G₀ ⟶ G₁)

/-- The homotopy starts at the map of the source. -/
theorem ι₀_famNerveHomotopy : ι₀ ≫ famNerveHomotopy hG₀ hG₁ η = famNerveMap hG₀ :=
  CoherentNerve.ι₀_comp_transformation _ _

/-- The homotopy ends at the map of the target. -/
theorem ι₁_famNerveHomotopy : ι₁ ≫ famNerveHomotopy hG₀ hG₁ η = famNerveMap hG₁ :=
  CoherentNerve.ι₁_comp_transformation _ _

/-- The edge of the homotopy at a family is that of the component. -/
theorem famNerveHomotopy_app_edge (v : (OperadicNerve U hC) _⦋0⦌) :
    (famNerveHomotopy hG₀ hG₁ η).app _ ((OperadicNerve U hC).σ 0 v, stdSimplex.objMk₁ 1) =
      edge (η.app (family v)) :=
  CoherentNerve.transformation_app_edge _ _ v

/-- The component at a vertex of a cylinder, as a pair. -/
theorem yonedaEquiv_lift_const {K : SSet.{u + 1}} (k : K _⦋0⦌) :
    SSet.yonedaEquiv (lift (SSet.const k) (𝟙 (Δ[1] : SSet.{u + 1}))) =
      (K.σ 0 k, stdSimplex.objMk₁ 1) :=
  Prod.ext (const_app_one (A := (Δ[1] : SSet.{u + 1})) k (SSet.yonedaEquiv (𝟙 Δ[1])))
    (stdSimplex.objEquiv.injective
      (SimplexCategory.Hom.ext _ _ (by ext l; fin_cases l <;> rfl)))

/-- The component of the homotopy at a family is the edge of the component. -/
theorem component_famNerveHomotopy (v : (OperadicNerve U hC) _⦋0⦌) :
    SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ famNerveHomotopy hG₀ hG₁ η) =
      edge (η.app (family v)) := by
  rw [SSet.yonedaEquiv_comp, yonedaEquiv_lift_const]
  exact famNerveHomotopy_app_edge hG₀ hG₁ η v

variable {Φ₀ Φ₁ : FinPtd.{u + 1} ⥤ FinPtd.{u + 1}}

/-- Components over a transformation of pointed finite sets give a homotopy over its nerve. -/
theorem famNerveHomotopy_comp_proj (ν : Φ₀ ⟶ Φ₁)
    (h₀ : famNerveMap hG₀ ≫ proj U' hC' = proj U hC ≫ indexMap Φ₀)
    (h₁ : famNerveMap hG₁ ≫ proj U' hC' = proj U hC ≫ indexMap Φ₁)
    (hη : ∀ X : Fam U hC, (proj U' hC').app _ (edge (η.app X)) =
      ComposableArrows.mk₁ (ν.app (FinPtd.of X.1))) :
    famNerveHomotopy hG₀ hG₁ η ≫ proj U' hC' = proj U hC ▷ Δ[1] ≫ indexHomotopy ν := by
  refine nerve_cylinder_hom_ext ?_ ?_ fun v => ?_
  · refine (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ proj U' hC') (ι₀_famNerveHomotopy hG₀ hG₁ η)).trans (h₀.trans ?_))
    exact ((ι₀_comp_assoc _ _).trans (congrArg (_ ≫ ·) (ι₀_indexHomotopy ν))).symm
  · refine (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ proj U' hC') (ι₁_famNerveHomotopy hG₀ hG₁ η)).trans (h₁.trans ?_))
    exact ((ι₁_comp_assoc _ _).trans (congrArg (_ ≫ ·) (ι₁_indexHomotopy ν))).symm
  · refine (congrArg ((proj U' hC').app _) (famNerveHomotopy_app_edge hG₀ hG₁ η v)).trans
      ((hη (family v)).trans ?_)
    have hv : (proj U hC).app _ v = NFin.pt (family v).1 :=
      (congrArg ((proj U hC).app _) (vertex_family v)).symm.trans (proj_app_vertex (family v))
    refine ((InfinityCat.component_nerveHomotopy ν (FinPtd.of (family v).1)).symm.trans ?_)
    refine ((SSet.yonedaEquiv_comp _ _).trans (congrArg ((InfinityCat.nerveHomotopy ν).app _)
      (yonedaEquiv_lift_const (K := NFin.{u + 1}) (NFin.pt (family v).1)))).trans ?_
    refine congrArg ((indexHomotopy ν).app (op ⦋1⦌)) (Prod.ext ?_ rfl)
    change NFin.σ 0 (NFin.pt (family v).1) = (proj U hC).app _ ((OperadicNerve U hC).σ 0 v)
    rw [SSet.σ_naturality_apply, hv]

/-- A transformation over one of pointed finite sets with coCartesian components is a
pushforward. -/
theorem isPushforward_famNerveHomotopy (ν : Φ₀ ⟶ Φ₁)
    (h₀ : famNerveMap hG₀ ≫ proj U' hC' = proj U hC ≫ indexMap Φ₀)
    (h₁ : famNerveMap hG₁ ≫ proj U' hC' = proj U hC ≫ indexMap Φ₁)
    (hη : ∀ X : Fam U hC, (proj U' hC').app _ (edge (η.app X)) =
      ComposableArrows.mk₁ (ν.app (FinPtd.of X.1)))
    (hc : ∀ X : Fam U hC, IsCoCartesianEdge (proj U' hC') (edge (η.app X))) :
    IsPushforward (proj U' hC') (proj U hC) ν (famNerveMap hG₀) (famNerveMap hG₁) :=
  ⟨famNerveHomotopy hG₀ hG₁ η, ι₀_famNerveHomotopy hG₀ hG₁ η, ι₁_famNerveHomotopy hG₀ hG₁ η,
    famNerveHomotopy_comp_proj hG₀ hG₁ η ν h₀ h₁ hη,
    fun v => (component_famNerveHomotopy hG₀ hG₁ η v).symm ▸ hc _⟩

end Homotopy

/-- A functor that is the identity on all families and morphisms gives the identity. -/
theorem famNerveMap_id (h : IsContinuousOnHoms (𝟭 (Fam U hC))) :
    famNerveMap h = 𝟙 (OperadicNerve U hC) := by
  refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun σ => ?_
  refine EnrichedFunctor.ext _ (fun _ => rfl) fun i j => ?_
  refine (Category.comp_id _).trans ?_
  exact (congrArg (σ.map i j ≫ ·) (TopCat.toSSet.map_id _)).trans (Category.comp_id _)

/-- Composites of functors give composites of maps. -/
theorem famNerveMap_comp (hG : IsContinuousOnHoms G) {H : Fam U' hC' ⥤ Fam U'' hC''}
    (hH : IsContinuousOnHoms H) (hGH : IsContinuousOnHoms (G ⋙ H)) :
    famNerveMap hG ≫ famNerveMap hH = famNerveMap hGH := by
  refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun σ => ?_
  refine EnrichedFunctor.ext _ (fun _ => rfl) fun i j => ?_
  refine (Category.comp_id _).trans ?_
  refine (Category.assoc _ _ _).trans (congrArg (σ.map i j ≫ ·) ?_)
  exact (TopCat.toSSet.map_comp _ _).symm.trans (congrArg TopCat.toSSet.map rfl)

/-- The nerve map along a functor that keeps disjointness is that of its functor of families. -/
theorem operadicNerveMap_eq_famNerveMap {H : C ⥤ C'} (hH : KeepsDisjoint U U' H)
    (hcont : ∀ X Y : C, Continuous fun f : X ⟶ Y => H.map f) :
    operadicNerveMap (hC := hC) (hC' := hC') hH hcont =
      famNerveMap (G := familyFunctor hH) (continuous_familyFunctor_map hH hcont) :=
  rfl

/-- The edge of an isomorphism of families is invertible. -/
theorem isInvertibleEdge_edge_iso {X Y : Fam U hC} (i : X ≅ Y) :
    IsInvertibleEdge (Edge.mk' (edge i.hom)) :=
  isInvertibleEdge_of_edge_eq (f := (nerve.edgeMk i.hom).map (CoherentNerve.ofNerve _)) rfl
    (IsInvertibleEdge.map ((isInvertibleEdge_iff_edge (nerve.edgeMk i.hom)).2
      (isInvertibleEdge_nerve_mk₁ i.hom)) _)

/-- Isomorphic functors over one functor of pointed finite sets, by an isomorphism that does not
move the indices, give naturally equivalent maps over pointed finite sets. -/
theorem areNaturallyEquivalentOver_famNerveMap (hG₀ : IsContinuousOnHoms G₀)
    (hG₁ : IsContinuousOnHoms G₁) (η : G₀ ≅ G₁) {Φ : FinPtd.{u + 1} ⥤ FinPtd.{u + 1}}
    (h₀ : famNerveMap hG₀ ≫ proj U' hC' = proj U hC ≫ indexMap Φ)
    (h₁ : famNerveMap hG₁ ≫ proj U' hC' = proj U hC ≫ indexMap Φ)
    (hη : ∀ X : Fam U hC, (proj U' hC').app _ (edge (η.hom.app X)) =
      ComposableArrows.mk₁ (𝟙 (Φ.obj (FinPtd.of X.1)))) :
    AreNaturallyEquivalentOver (proj U' hC') (famNerveMap hG₀) (famNerveMap hG₁) := by
  have : InnerFibration (proj U' hC') :=
    innerFibration_of_quasicategory_nerve (D := FinPtd.{u + 1}) _
  refine areNaturallyEquivalentOver_of_transformation (famNerveHomotopy hG₀ hG₁ η.hom)
    (ι₀_famNerveHomotopy _ _ _) (ι₁_famNerveHomotopy _ _ _) ?_ fun v => ?_
  · rw [famNerveHomotopy_comp_proj hG₀ hG₁ η.hom (𝟙 Φ) h₀ h₁ hη, indexHomotopy_id,
      whiskerRight_fst_assoc, h₀]
  · refine isInvertibleEdge_of_edge_eq ?_ (isInvertibleEdge_edge_iso (η.app (family v)))
    exact (component_famNerveHomotopy hG₀ hG₁ η.hom v).symm

end FieldTheoryResults.DefectTriple
