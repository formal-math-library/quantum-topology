import Canon.AlgebraicGeometry.Spectral.CotangentComplex
import Canon.AlgebraicGeometry.Spectral.MappingSpace.Sanity
import Canon.HT.Witnesses.AlgebraicTopology.KTheory.StableCategory.Exact
import Canon.Lemmas.Checks.InfinityCat.PresentableForms
import Canon.Lemmas.InfinityCat.MultilinearCurrying
import Canon.Lemmas.InfinityCat.Stable.StableIso
import Canon.Lemmas.InfinityCat.Transport.TrivialFibrationPresentable
import Canon.Lemmas.FurtherTheorems.PerfectStacks.SmallTensor.Objects
import Canon.Lemmas.SSet.FunctorComplexVertex
import Canon.Lemmas.SSet.IsofibrationExamples

/-!
# The tangent bundle of the point

Over the zero ring every algebra is zero, and so is every module over it: the ∞-category of algebras
is a point and its tangent bundle is the identity.  This gives the setting for good bimodules over
the zero ring, with any presentable ∞-category of coefficients.

## Main definitions and results

* `ComplementaryLemmas.PointTangentBundle.isTangentBundle_point`: the tangent bundle of the point.
* `ComplementaryLemmas.PointTangentBundle.zeroRing`: the setting for good bimodules over the zero ring.
* `ComplementaryLemmas.PointTangentBundle.isGood_zeroRing`: with zero coefficients as well, every bimodule
  is good.
-/

universe w u

noncomputable section

open CategoryTheory SimplicialCategory Simplicial SSet MonoidalCategory CartesianMonoidalCategory
  Limits Opposite
open SSet.ExactSequenceSanity ComplementaryLemmas.CotangentComplex
open HT.Witnesses.AlgebraicTopology.KTheory.StableCategory.Exact

namespace ComplementaryLemmas.PointTangentBundle

variable {X Y : SSet.{u}}

section Isomorphisms

variable (f : X ⟶ Y) [IsIso f]

/-- Every edge is Cartesian over an isomorphism. -/
theorem isCartesianEdge_of_isIso (e : X _⦋1⦌) : IsCartesianEdge f e := fun _ σ τ _ sq =>
  ⟨⟨⟨τ ≫ inv f, by rw [← Category.assoc, ← sq.w]; simp, by simp⟩⟩⟩

/-- Every edge is coCartesian over an isomorphism. -/
theorem isCocartesianEdge_of_isIso (e : X _⦋1⦌) : IsCocartesianEdge f e := fun _ σ τ _ sq =>
  ⟨⟨⟨τ ≫ inv f, by rw [← Category.assoc, ← sq.w]; simp, by simp⟩⟩⟩

/-- The lift of an edge along an isomorphism has the given end. -/
theorem inv_edge_eq (i : Fin 2) (e : Y _⦋1⦌) (x : X _⦋0⦌) (h : f.app _ x = Y.δ i e) :
    X.δ i ((inv f).app _ e) = x ∧ f.app _ ((inv f).app _ e) = e := by
  have he : f.app _ ((inv f).app _ e) = e := by
    rw [← NatTrans.comp_app_apply, IsIso.inv_hom_id]
    rfl
  refine ⟨((isIso_iff_bijective _).1 (inferInstance : IsIso (f.app _))).1 ?_, he⟩
  exact (δ_naturality_apply f i _).trans ((congrArg _ he).trans h.symm)

/-- An isomorphism is a biCartesian fibration. -/
theorem isBicartesianFibration_of_isIso : IsBicartesianFibration f where
  innerFibration := ⟨(isIsofibration_of_isIso f).1⟩
  exists_cartesian e y h := ⟨_, isCartesianEdge_of_isIso f _, inv_edge_eq f 0 e y h⟩
  exists_cocartesian e y h := ⟨_, isCocartesianEdge_of_isIso f _, inv_edge_eq f 1 e y h⟩

/-- An isomorphism is a categorical equivalence. -/
theorem isCategoricalEquivalence_of_isIso : IsCategoricalEquivalence f := fun A => by
  have : IsIso (eHomWhiskerLeft SSet A f) :=
    ⟨eHomWhiskerLeft SSet A (inv f), by simp [← eHomWhiskerLeft_comp],
      by simp [← eHomWhiskerLeft_comp]⟩
  exact (Cat.equivOfIso (asIso (hoFunctor.map (eHomWhiskerLeft SSet A f)))).isEquivalence_functor

end Isomorphisms

section Subterminal

/-- Families in a subterminal simplicial set are equal. -/
theorem subterminal_ihom (hX : Subterminal X) (E : SSet.{u}) : Subterminal ((ihom E).obj X) :=
  fun _ _ _ => MonoidalClosed.uncurry_injective (hX _ _)

/-- Families in a subterminal simplicial set are equal, in the enriched form. -/
theorem subterminal_sHom (hX : Subterminal X) (E : SSet.{u}) : Subterminal (sHom E X) :=
  fun _ _ _ => by
    ext n a
    exact Functor.functorHom_ext fun _ _ => by
      ext x
      exact yonedaEquiv.symm.injective (hX _ _)

/-- A product of subterminal simplicial sets is subterminal. -/
theorem subterminal_tensor (hX : Subterminal X) (hY : Subterminal Y) :
    Subterminal (X ⊗ Y : SSet.{u}) :=
  fun _ _ _ => CartesianMonoidalCategory.hom_ext _ _ (hX _ _) (hY _ _)

/-- A part of a subterminal simplicial set is subterminal. -/
theorem subterminal_subcomplex (hX : Subterminal X) (S : X.Subcomplex) :
    Subterminal (S : SSet.{u}) :=
  fun _ a b => by rw [← cancel_mono S.ι, hX (a ≫ S.ι) (b ≫ S.ι)]

/-- Functors in both directions between subterminal ∞-categories are adjoint. -/
theorem isRightAdjoint_of_subterminal {C D : QCat.{u}} (hC : Subterminal C.obj)
    (hD : Subterminal D.obj) (q : C ⟶ D) (l : D ⟶ C) : Bicategory.IsRightAdjoint q := by
  have h₁ : 𝟙 D = l ≫ q := ObjectProperty.hom_ext _ (hD _ _)
  have h₂ : q ≫ l = 𝟙 C := ObjectProperty.hom_ext _ (hC _ _)
  let e := Bicategory.Equivalence.mkOfAdjointifyCounit (eqToIso h₁) (eqToIso h₂)
  exact ⟨⟨l, ⟨e.unit.hom, e.counit.hom, e.left_triangle_hom, e.right_triangle_hom⟩⟩⟩

end Subterminal

/-- A point: a simplicial set with one simplex in each dimension. -/
structure IsPoint (X : SSet.{u}) : Prop where
  /-- There is at most one simplex in each dimension. -/
  subterminal : Subterminal X
  /-- There is a vertex. -/
  vertex : Nonempty (X _⦋0⦌)

namespace IsPoint

/-- The standard point. -/
theorem stdSimplex_zero : IsPoint (Δ[0] : SSet.{u}) :=
  ⟨sub_point, ⟨yonedaEquiv (𝟙 _)⟩⟩

/-- A point is isomorphic to the standard point. -/
theorem nonempty_iso (hX : IsPoint X) : Nonempty (Δ[0] ≅ X) := by
  obtain ⟨x⟩ := hX.vertex
  exact ⟨⟨yonedaEquiv.symm x, stdSimplex.isTerminalObj₀.from X, sub_point _ _,
    hX.subterminal _ _⟩⟩

/-- A simplicial set isomorphic to a point is a point. -/
theorem of_isIso (hX : IsPoint X) (f : Y ⟶ X) [IsIso f] : IsPoint Y := by
  obtain ⟨x⟩ := hX.vertex
  exact ⟨fun _ a b => by rw [← cancel_mono f, hX.subterminal (a ≫ f) (b ≫ f)],
    ⟨(inv f).app _ x⟩⟩

/-- The vertices of a point are equal. -/
theorem eq (hX : IsPoint X) (x y : X _⦋0⦌) : x = y :=
  yonedaEquiv.symm.injective (hX.subterminal _ _)

/-- A map of points is an isomorphism. -/
theorem isIso (hX : IsPoint X) (hY : IsPoint Y) (f : X ⟶ Y) : IsIso f := by
  obtain ⟨x⟩ := hX.vertex
  exact ⟨const x, hX.subterminal _ _, hY.subterminal _ _⟩

/-- A pullback of points is a point. -/
theorem pullback (hX : IsPoint X) (hY : IsPoint Y) {Z : SSet.{u}} (hZ : Subterminal Z)
    (f : X ⟶ Z) (g : Y ⟶ Z) : IsPoint (pullback f g) := by
  obtain ⟨x⟩ := hX.vertex
  obtain ⟨y⟩ := hY.vertex
  exact ⟨fun _ _ _ => pullback.hom_ext (hX.subterminal _ _) (hY.subterminal _ _),
    ⟨yonedaEquiv (pullback.lift (yonedaEquiv.symm x) (yonedaEquiv.symm y) (hZ _ _))⟩⟩

/-- The functors to a point form a point. -/
theorem ihom (hX : IsPoint X) (E : SSet.{u}) : IsPoint ((ihom E).obj X) := by
  obtain ⟨x⟩ := hX.vertex
  exact ⟨subterminal_ihom hX.subterminal E, ⟨diagramVertex (const x)⟩⟩

/-- The mapping spaces of a point are points. -/
theorem homSpace (hX : IsPoint X) (x y : X _⦋0⦌) : IsPoint (homSpace X x y) :=
  (hX.ihom _).pullback stdSimplex_zero (subterminal_tensor hX.subterminal hX.subterminal) _ _

/-- Every vertex of a point is initial. -/
theorem isHomInitial (hX : IsPoint X) (x : X _⦋0⦌) : IsHomInitial X x := fun y => by
  obtain ⟨v⟩ := (hX.homSpace x y).vertex
  have : IsIso (toUnit (SSet.homSpace X x y)) :=
    ⟨const v, (hX.homSpace x y).subterminal _ _, toUnit_unique _ _⟩
  exact trivialFibrations_of_isIso _

/-- The comma object of points is a point. -/
theorem comma {E F B : SSet.{u}} (hE : IsPoint E) (hF : IsPoint F) (hB : IsPoint B)
    (p : E ⟶ B) (q : F ⟶ B) : IsPoint (comma p q) := by
  obtain ⟨x⟩ := hE.vertex
  obtain ⟨y⟩ := hF.vertex
  obtain ⟨b⟩ := hB.vertex
  exact IsPoint.pullback ⟨subterminal_sHom hB.subterminal _, ⟨homEquiv' _ _ (const b)⟩⟩
    ⟨subterminal_tensor hE.subterminal hF.subterminal, ⟨(x, y)⟩⟩
    (subterminal_tensor (subterminal_sHom hB.subterminal _) (subterminal_sHom hB.subterminal _)) _ _

/-- A point is truncated. -/
theorem isTruncatedKan (hX : IsPoint X) (n : ℕ) : X.IsTruncatedKan n := by
  obtain ⟨e⟩ := hX.nonempty_iso
  have : Subsingleton (toTop.obj (Δ[0] : SSet.{u})) :=
    (TopCat.homeoOfIso (toTopSimplex.{u}.app ⦋0⦌)).injective.subsingleton
  have : Subsingleton (toTop.obj X) :=
    (TopCat.homeoOfIso (toTop.mapIso e)).symm.injective.subsingleton
  refine ⟨fun h => absurd h (by omega), fun v i _ => ⟨fun a b => ?_⟩⟩
  induction a using Quotient.inductionOn
  induction b using Quotient.inductionOn
  exact congrArg _ (GenLoop.ext _ _ fun _ => Subsingleton.elim _ _)

/-- A point is contractible. -/
theorem isContractible (hX : IsPoint X) : IsContractible X := by
  have := hX.isIso stdSimplex_zero (stdSimplex.isTerminalObj₀.from X)
  exact SSet.isWeakEquivalence_of_isIso _

/-- A point is a presentable ∞-category. -/
theorem isPresentable (hX : IsPoint X) : SSet.IsPresentable.{w} X := by
  obtain ⟨e⟩ := hX.nonempty_iso
  have : Quasicategory X := InfinityCat.quasicategory_of_iso e
  exact Checks.isPresentable_iff_sset.1 ((InfinityCat.isPresentable_iff_of_trivialFibration
    (trivialFibrations_of_isIso e.hom)).1 (Checks.isPresentable_iff_sset.2
      isPresentable_stdSimplex_zero))

end IsPoint

section TangentBundle

/-- Composition with a right adjoint preserves right adjoints. -/
theorem exists_funRightAdjoint_map {E : SSet.{u}} [hE : E.Quasicategory] [hX : X.Quasicategory]
    [hY : Y.Quasicategory] (q : X ⟶ Y)
    (hq : Bicategory.IsRightAdjoint (ObjectProperty.homMk q : (⟨X, hX⟩ : QCat) ⟶ ⟨Y, hY⟩)) :
    ∃ φ : (funRightAdjoint E X : SSet.{u}) ⟶ funRightAdjoint E Y,
      φ ≫ Subcomplex.ι _ = Subcomplex.ι _ ≫ (ihom E).map q := by
  refine ⟨Subcomplex.lift (Subcomplex.ι _ ≫ (ihom E).map q) ?_, Subcomplex.lift_ι _ _⟩
  rintro n _ ⟨σ, rfl⟩ f
  obtain ⟨⟨l⟩⟩ := σ.2 f
  obtain ⟨⟨m⟩⟩ := hq
  have h := Bicategory.IsRightAdjoint.mk (m.adj.comp l.adj)
  have e := InfinityCat.homOfVertex_map q (((ihom E).obj X).map f.op σ.1)
  rw [← NatTrans.naturality_apply]
  exact (congrArg (fun F => Bicategory.IsRightAdjoint
    (ObjectProperty.homMk F : (⟨E, hE⟩ : QCat.{u}) ⟶ ⟨Y, hY⟩)) e).mpr h

/-- A map of points is a stable envelope. -/
theorem isStableEnvelope (hX : IsPoint X) (hY : IsPoint Y) (q : X ⟶ Y) :
    IsStableEnvelope.{w} q := by
  obtain ⟨e⟩ := hX.nonempty_iso
  have : IsIso q := hX.isIso hY q
  have : X.Quasicategory := (hX.isPresentable.{0}).1
  have : Y.Quasicategory := (hY.isPresentable.{0}).1
  exact {
    presentable := hY.isPresentable
    isIsofibration := isIsofibration_of_isIso q
    stable := InfinityCat.isStableCategory_of_iso e isStableCategory_stdSimplex_zero
    presentable_source := hX.isPresentable
    isRightAdjoint := isRightAdjoint_of_subterminal hX.subterminal hY.subterminal _
      (ObjectProperty.homMk (inv q))
    equivalence := fun E hE _ => by
      have := hE.quasicategory
      obtain ⟨φ, hφ⟩ := exists_funRightAdjoint_map (E := E) q (isRightAdjoint_of_subterminal
        hX.subterminal hY.subterminal _ (ObjectProperty.homMk (inv q)))
      obtain ⟨ψ, -⟩ := exists_funRightAdjoint_map (E := E) (inv q) (isRightAdjoint_of_subterminal
        hY.subterminal hX.subterminal _ (ObjectProperty.homMk q))
      have : IsIso φ := ⟨ψ, subterminal_subcomplex (subterminal_ihom hX.subterminal E) _ _ _,
        subterminal_subcomplex (subterminal_ihom hY.subterminal E) _ _ _⟩
      exact ⟨φ, hφ, isCategoricalEquivalence_of_isIso φ⟩ }

/-- A map of points is a presentable fibration. -/
theorem isPresentableFibration (hX : IsPoint X) (hY : IsPoint Y) (f : X ⟶ Y) :
    IsPresentableFibration.{w} f := by
  have := hX.isIso hY f
  exact ⟨isBicartesianFibration_of_isIso f, fun _ =>
    (hX.pullback .stdSimplex_zero hY.subterminal _ _).isPresentable⟩

/-- The tangent bundle of the point is the identity. -/
theorem isTangentBundle_point :
    IsTangentBundle.{w} (Δ[0] : SSet.{u}) (𝟙 ((CategoryTheory.ihom Δ[1]).obj Δ[0])) where
  presentable := IsPoint.stdSimplex_zero.isPresentable
  isStableEnvelopeOver := by
    have h : IsPoint ((CategoryTheory.ihom Δ[1]).obj (Δ[0] : SSet.{u})) := .ihom .stdSimplex_zero _
    have := h.isIso .stdSimplex_zero (evalAt (K := Δ[1]) _ (stdSimplex.obj₀Equiv.symm 1))
    exact {
      presentableFibration := isPresentableFibration h .stdSimplex_zero _
      isIsofibration := isIsofibration_of_isIso _
      presentableFibration_comp := isPresentableFibration h .stdSimplex_zero _
      preservesCartesian := fun _ _ _ => isCartesianEdge_of_isIso _ _
      isStableEnvelope_fiber := fun _ => isStableEnvelope
        (h.pullback .stdSimplex_zero sub_point _ _) (h.pullback .stdSimplex_zero sub_point _ _) _ }

/-- The setting for good bimodules over the zero ring: `CAlg_0` is a point, and the ∞-category of
`Λ`-modules is any presentable one. -/
def zeroRing (D : SSet.{u}) (hD : SSet.IsPresentable.{w} D) :
    AlgebraicGeometry.Spectral.BimoduleContext.{w, u} where
  algebras := Δ[0]
  algebraModules := (CategoryTheory.ihom Δ[1]).obj Δ[0]
  squareZero := 𝟙 _
  isTangentBundle := isTangentBundle_point
  modules := D
  isPresentable_modules := hD

end TangentBundle

section Good

variable {C T Z : SSet.{u}} (hC : IsPoint C) (hT : IsPoint T) (hZ : IsPoint Z)
  (τ : T ⟶ (ihom Δ[1]).obj C) (p : Z ⟶ C)

include hC hT hZ in
/-- The derivations of a functor from the point to the point form a point. -/
theorem isPoint_derivations : IsPoint (derivations τ p) :=
  hT.pullback (hZ.ihom _) (subterminal_ihom hC.subterminal _) _ _

include hC hT hZ in
/-- All of them are universal. -/
theorem isUniversalDerivation_of_isPoint (d : (derivations τ p) _⦋0⦌) :
    IsUniversalDerivation τ p d := by
  have h := (isPoint_derivations hC hT hZ τ p).pullback .stdSimplex_zero hZ.subterminal
    (derivations.point τ p) (const ((derivations.point τ p).app _ d))
  obtain ⟨v⟩ := h.vertex
  exact ⟨v, (isPoint_derivations hC hT hZ τ p).eq _ _, h.isHomInitial v⟩

include hC hT hZ in
/-- The cotangent complex is zero. -/
theorem hasConnectiveCotangentComplex_of_isPoint : HasConnectiveCotangentComplex τ p := by
  obtain ⟨d⟩ := (isPoint_derivations hC hT hZ τ p).vertex
  exact ⟨fun η => ⟨d, hZ.eq _ _, isUniversalDerivation_of_isPoint hC hT hZ τ p d⟩,
    fun _ _ _ => isUniversalDerivation_of_isPoint hC hT hZ τ p _⟩

include hC hT in
/-- The zero module is almost perfect. -/
theorem isAlmostPerfect_of_isPoint (L : T _⦋0⦌) : IsAlmostPerfect.{w} τ L := by
  have hM : IsPoint (modulesOver τ ((τ ≫ evalAt C (stdSimplex.obj₀Equiv.symm 1)).app _ L)) :=
    hT.pullback .stdSimplex_zero hC.subterminal _ _
  obtain ⟨v⟩ := hM.vertex
  have hv : v ∈ (connectiveModules τ _).obj _ := (vertex_mem_fullSubcomplex_iff_pred _ _).2
    fun N _ => (hM.homSpace v N).isContractible
  have hc : IsPoint (connectiveModules τ _ : SSet.{u}) :=
    ⟨subterminal_subcomplex hM.subterminal _, ⟨⟨v, hv⟩⟩⟩
  refine ⟨v, hT.eq _ _, fun n => ?_⟩
  have ht : IsPoint (truncatedModules τ _ n : SSet.{u}) :=
    ⟨subterminal_subcomplex hc.subterminal _, ⟨⟨⟨v, hv⟩, (vertex_mem_fullSubcomplex_iff_pred _ _).2
      fun N => (hc.homSpace N _).isTruncatedKan n⟩⟩⟩
  have h := IsPoint.stdSimplex_zero.comma ht hM (const v : Δ[0] ⟶ _)
    ((truncatedModules τ _ n).ι ≫ (connectiveModules τ _).ι)
  obtain ⟨t⟩ := h.vertex
  have := (ht.isPresentable.{0}).1
  exact ⟨t, h.isHomInitial t,
    FurtherTheorems.PerfectStacks.isCardinalCompact_of_isHomInitial (ht.isHomInitial _)⟩

open AlgebraicGeometry.Spectral.MappingSpaceSanity in
/-- Over the zero ring and with zero coefficients every bimodule is good. -/
theorem isGood_zeroRing (h : SSet.IsPresentable.{w} (Δ[0] : SSet.{u}))
    (F G : (Δ[0] : SSet.{u}) ⟶ Δ[0]) (M : (zeroRing.{w} Δ[0] h).Bimodule) :
    (zeroRing.{w} Δ[0] h).IsGood F G M := by
  have : IsIso (relativeMappingSpace.proj (F ≫ M.1) G) := by
    rw [NatTrans.isIso_iff_isIso_app]
    exact fun n => (isIso_iff_bijective _).2
      (relativeMappingSpace_proj_bijective_of_isTerminal stdSimplex.isTerminalObj₀ _ _ n)
  exact ⟨hasConnectiveCotangentComplex_of_isPoint .stdSimplex_zero (.ihom .stdSimplex_zero _)
    (.of_isIso .stdSimplex_zero (relativeMappingSpace.proj (F ≫ M.1) G)) _ _, fun _ _ =>
      isAlmostPerfect_of_isPoint .stdSimplex_zero (.ihom .stdSimplex_zero _) _ _⟩

end Good

end ComplementaryLemmas.PointTangentBundle

end
