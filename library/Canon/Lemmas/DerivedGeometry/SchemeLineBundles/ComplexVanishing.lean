import Canon.Lemmas.DerivedGeometry.DG.UnaryPart
import Canon.Lemmas.DerivedGeometry.DGModule.QuasiIsoHomology
import Canon.Lemmas.DerivedGeometry.SchemeLineBundles.PointEdges
import Canon.Lemmas.InfinityCat.EquivalentOver
import Canon.Lemmas.LanglandsTheory.Spherical.ConstantEdge

/-!
# Vanishing of homology for modules of complexes at affine points

The modules of a K-flat complex at affine points have no homology in a degree in which the complex
is zero.

## Main results

* `DerivedGeometry.ModuleTuple.homologyVanishes_of_iso`: isomorphisms of tuples;
* `DerivedGeometry.ModuleTuple.homologyVanishes_toSemifreeTuples`: semifree replacements;
* `DerivedGeometry.homologyVanishes_tupleValues_single`: complexes on a scheme.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  InfinityCat InfinityCat.RelativeLocalization SSet DerivedGeometry.Koszul

noncomputable section

namespace DerivedGeometry.ModuleTuple

section

variable {k : Type u} [CommRing k] {A B : ModuleTuple.{u} k}

/-- An isomorphism of tuples has one position over each position. -/
theorem exists_fibre_eq_of_iso (e : A ≅ B) (b : Fin B.index.card) :
    ∃ a, Koszul.fibre e.hom.indexHom b = {a} ∧ Koszul.fibre e.inv.indexHom a = {b} := by
  have h₁ : ∀ b, (e.inv.indexHom b).bind e.hom.indexHom = some b := fun b =>
    congrFun (congrArg Hom.indexHom e.inv_hom_id) b
  have h₂ : ∀ a, (e.hom.indexHom a).bind e.inv.indexHom = some a := fun a =>
    congrFun (congrArg Hom.indexHom e.hom_inv_id) a
  obtain ⟨a, ha, hb⟩ := Option.bind_eq_some_iff.1 (h₁ b)
  refine ⟨a, Finset.ext fun a' => ?_, Finset.ext fun b' => ?_⟩
  · rw [mem_fibre, Finset.mem_singleton]
    refine ⟨fun h => Option.some_injective _ ?_, fun h => h ▸ hb⟩
    rw [← h₂ a', h, ← ha, Option.bind_some]
  · rw [mem_fibre, Finset.mem_singleton]
    refine ⟨fun h => Option.some_injective _ ?_, fun h => h ▸ ha⟩
    rw [← h₁ b', h, ← hb, Option.bind_some]

/-- Vanishing of homology passes along isomorphisms of tuples. -/
theorem homologyVanishes_of_iso (e : A ≅ B) {n : ℤ} (h : ∀ a, (A.obj a).HomologyVanishes n) :
    ∀ b, (B.obj b).HomologyVanishes n := by
  intro b
  obtain ⟨a, ha, hb⟩ := exists_fibre_eq_of_iso e b
  exact DGModule.HomologyVanishes.of_injOn _ (quasiIsomorphisms_unaryPart_iso e.symm rfl hb ha n).2
    (h a)

end

/-- The semifree replacement of a tuple has no homology where the tuple has none. -/
theorem homologyVanishes_toSemifreeTuples {k : Type u} [Field k] [CharZero k]
    {A : ModuleTuple.{u} k} {n : ℤ} (h : ∀ a, (A.obj a).HomologyVanishes n) :
    ∀ a, (((toSemifreeTuples k).obj A).obj a).toDGModule.HomologyVanishes n := by
  intro a
  let F := (toSemifreeTuplesMap k).app A
  have hi : F.indexHom = 𝟙 A.index := (congrArg Hom.indexHom (replacementAlongMap_app
    (resolutionProjNat k) A)).trans (Category.id_comp _)
  have hl : Koszul.fibre F.indexHom a = {a} := by rw [hi]; exact fibre_id a
  exact DGModule.HomologyVanishes.of_injOn _ (quasiIsomorphisms_unaryPart F rfl hl
    ((isQuasiIso_toSemifreeTuplesMap k A).2 a a (congrFun hi a)) n).2 (h a)

end DerivedGeometry.ModuleTuple

namespace DerivedGeometry

attribute [local instance] Scheme.functionsAlgebraStructure

/-- The dg module of a complex has no homology in a degree in which the complex is zero. -/
theorem DGModule.homologyVanishes_ofComplex_of_eq_zero {k A : Type u} [CommRing k] [CommRing A]
    [Algebra k A] (L : CochainComplex (ModuleCat.{u} A) ℤ) {n : ℤ} (h : ∀ y : L.X (-n), y = 0) :
    (ofComplex k L).HomologyVanishes n := by
  rintro _ ⟨⟨y, rfl⟩, -⟩
  rw [h y, map_zero]
  exact zero_mem _

/-- The module of global sections of a complex has no homology in a degree in which the complex is
zero. -/
theorem homologyVanishes_sectionsModule {k : Type u} [CommRing k]
    {X : Over (Spec (CommRingCat.of k))} {K : CochainComplex X.left.Modules ℤ} {n : ℤ}
    (h : Limits.IsZero (K.X (-n))) : (Scheme.sectionsModule X K).HomologyVanishes n := by
  have : Subsingleton ((Scheme.sectionsComplex K ⊤).X (-n)) := ModuleCat.subsingleton_of_isZero
    ((Scheme.Modules.toPresheafOfModules X.left ⋙
      PresheafOfModules.evaluation _ (op ⊤)).map_isZero h)
  exact DGModule.homologyVanishes_ofComplex_of_eq_zero _ fun z => Subsingleton.elim z 0

variable {k : Type u} [Field k] [CharZero k]
  (c : CocartesianLifts (Scheme.KFlatTuple.proj (P := qcsSchemes k)))
  {X : (qcsSchemes k).FullSubcategory}

/-- The module of a complex at an affine point has no homology in a degree in which the complex is
zero. -/
theorem homologyVanishes_tupleValues_single
    (K : (Scheme.isKFlatQuasicoherent X.obj.left).FullSubcategory)
    (x : ((Scheme.schemePoints (CommRingCat.of k)).obj X.obj).Elements)
    (w : (nerve ((Scheme.schemePoints (CommRingCat.of k)).obj X.obj).Elements ⊗
      kFlatFibre X : SSet.{u + 1}) _⦋0⦌) (hx : w.1 = ComposableArrows.mk₀ x)
    (hK : w.2.1 = ComposableArrows.mk₀ ((Scheme.KFlatTuple.single X).obj K)) {n : ℤ}
    (h : Limits.IsZero (K.obj.X (-n))) :
    ∀ a, ((tupleOf ((tupleValues c X).app (op ⦋0⦌) w)).obj a).toDGModule.HomologyVanishes n := by
  let y := (TuplePoint.single le_rfl X).obj (x, K)
  have hv : (tupleValues c X).app (op ⦋0⦌) w = (TuplePoint.family le_rfl c).app (op ⦋0⦌)
      (nerveEquiv.symm y) := by
    let v : (nerve ((Scheme.schemePoints (CommRingCat.of k)).obj X.obj).Elements ⊗
        nerve (Scheme.isKFlatQuasicoherent X.obj.left).FullSubcategory : SSet.{u + 1}) _⦋0⦌ :=
      (ComposableArrows.mk₀ x, ComposableArrows.mk₀ K)
    have h₀ : (pointPairs.atScheme X).app (op ⦋0⦌) w = (pointPairs.single X).app (op ⦋0⦌) v :=
      Subtype.ext (Prod.ext (hK.trans (ComposableArrows.ext₀ rfl)) (congrArg
        ((diagramMappingSimplex.inclusion (affinePointsDiagram (qcsSchemes k)) X).app _) hx))
    have h₁ : (pointPairs.toTuplePoint _ le_rfl).app (op ⦋0⦌)
        ((pointPairs.atScheme X).app (op ⦋0⦌) w) = nerveEquiv.symm y :=
      h₀ ▸ (congrArg (fun f => f.app (op ⦋0⦌) v) (pointPairs.single_toTuplePoint le_rfl X)).trans
        (ComposableArrows.ext₀ rfl)
    rw [tupleValues, pointPairs.family, NatTrans.comp_app_apply, NatTrans.comp_app_apply, h₁]
  rw [hv]
  change ∀ a, (((ModuleTuple.toSemifreeTuples k).obj ((affineTuples _ _
    (TuplePoint.pullback_proj le_rfl c)).obj y)).obj a).toDGModule.HomologyVanishes n
  refine ModuleTuple.homologyVanishes_toSemifreeTuples (ModuleTuple.homologyVanishes_of_iso
    ((affineTuplesIso _ _ (TuplePoint.pullback_proj le_rfl c)).app y) ?_)
  obtain ⟨e, -, -⟩ := TuplePoint.exists_pullback_map_single c (𝟙 K) x
  refine ModuleTuple.homologyVanishes_of_iso ((Scheme.KFlatTuple.globalSections _).mapIso e.symm)
    fun a => homologyVanishes_sectionsModule
      ((Scheme.Modules.pullback (affinePointHom x).hom.left).map_isZero h)

/-- Vanishing of homology passes along natural equivalences over the base. -/
theorem homologyVanishes_of_areNaturallyEquivalentOver {k : Type u} [Field k] [CharZero k]
    {C : SSet.{u + 1}} {F G : C ⟶ moduleFamily k}
    (h : AreNaturallyEquivalentOver (moduleFamilyProj k) F G) (x : C _⦋0⦌)
    (hx : (moduleFamilyToNFin k).app _ (F.app _ x) = NFin.pt 1) {n : ℤ}
    (hF : ∀ a, ((tupleOf (F.app _ x)).obj a).toDGModule.HomologyVanishes n) :
    ∀ a, ((tupleOf (G.app _ x)).obj a).toDGModule.HomologyVanishes n := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have : Quasicategory (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1}) := quasicategory_tensor_NFin _
  have := h.innerFibration
  have := quasicategory_of_innerFibration (moduleFamilyProj k)
  obtain ⟨H, rfl, rfl, hq, hH⟩ := h.exists_invertibleTransformation
  have he := app_component_eq hq x
  refine LanglandsTheory.homologyVanishes_of_constantEdge (SSet.Edge.mk
    (yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ H)) (δ_one_component _ _) (δ_zero_component _ _))
    (isCoCartesianEdge_of_isInvertibleEdge h.innerFibration (Edge.mk' _)
      ((isInvertibleEdge_iff_edge _).1 (hH x)))
    (v := (moduleFamilyToAlgebra k).app _ ((ι₀ ≫ H).app _ x)) ?_ ?_ hF
  · exact congrArg Prod.fst he
  · refine (congrArg Prod.snd he).trans ?_
    exact congrArg (NFin.{u + 1}.σ 0) hx

end DerivedGeometry
