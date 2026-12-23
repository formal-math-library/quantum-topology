/-
Factorization homology as a left adjoint and as a colimit over the cubes in a manifold.
-/
import Canon.ChainFactorization.DefectTriple.Proofs.FactorizationHomology
import Canon.ChainFactorization.DefectTriple.Proofs.FunTensorDetection
import Canon.Lemmas.Checks.FactorizationHomology.Proofs.FramedOperad
import Canon.Lemmas.FactorizationHomology.ChiralFunctorUnderlying
import Canon.Lemmas.InfinityCat.ColimitHomotopyCategory
import Canon.Lemmas.InfinityCat.EquivalenceOverFibres
import Canon.Lemmas.InfinityCat.FamilyColimitExistence.Colimit
import Canon.Lemmas.InfinityCat.Monadicity.EquivalentDiagrams
import Canon.Lemmas.FieldTheoryResults.DefectTriple.UncurriedEquivalence

/-!
# The two descriptions of factorization homology

Let the target have small sifted colimits, preserved by its tensor products.  A functor that gives
each algebra over the little cubes a symmetric monoidal functor on framed manifolds is left adjoint
to restriction exactly when its values at manifolds are colimits over the cubes in them and its
restriction to cubes is equivalent to the identity.

See more: Ayala, Francis and Tanaka, *Factorization homology of stratified spaces*, Theorem 2.15.

## Main result

* `FieldTheoryResults.DefectTriple.isFactorizationHomology_iff_isPointwiseChiralHomology`
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat HomologyTheories FactorizationHomology
open ChainFactorization (IsFactorizationHomology IsRestrictionAlong)

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {n : ℕ} {V : SSet.{1}} {q : V ⟶ NFin.{1}}

section Morphisms

variable {x y : (FunTensor (FrOp.proj.{1} n) q : SSet.{1}) _⦋0⦌} (ε : Edge x y)
  {F G : (underlying (FrOp.proj.{1} n) : SSet.{1}) ⟶ (underlying q : SSet.{1})}

/-- A morphism of symmetric monoidal functors is a transformation of functors. -/
private def transformation :
    (underlying (FrOp.proj.{1} n) : SSet.{1}) ⊗ Δ[1] ⟶ (underlying q : SSet.{1}) :=
  Subcomplex.lift (((underlying (FrOp.proj.{1} n)).ι ⊗ₘ SSet.yonedaEquiv.symm ε.edge) ≫
    evalFun (FrOp.proj n) q) (range_le_fibre _ _ _ (by
      rw [Category.assoc, uncurry_funTensor_ι_comp, tensorHom_fst_assoc, fibre_ι_comp, comp_const]))

/-- The two ends of the transformation. -/
private theorem comp_transformation {z : (FunTensor (FrOp.proj.{1} n) q : SSet.{1}) _⦋0⦌}
    {i : (underlying (FrOp.proj.{1} n) : SSet.{1}) ⟶ (underlying (FrOp.proj n) : SSet.{1}) ⊗ Δ[1]}
    (hi : i ≫ fst _ _ = 𝟙 _) (hz : i ≫ snd _ _ ≫ SSet.yonedaEquiv.symm ε.edge = SSet.const z)
    (hF : F ≫ (underlying q).ι = (underlying (FrOp.proj n)).ι ≫ (homVertexEquiv _ _).symm z.1) :
    i ≫ transformation ε = F := by
  have h := homVertexEquiv_symm_eq_atVertex_comp (𝟙 _) z
  rw [Category.id_comp] at h
  rw [← cancel_mono (underlying q).ι, hF, Category.assoc, transformation, Subcomplex.lift_ι,
    ← Category.assoc]
  refine Eq.trans ?_ (congrArg ((underlying (FrOp.proj n)).ι ≫ ·) h).symm
  rw [← Category.assoc]
  congr 1
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, tensorHom_fst, ← Category.assoc, hi]
    rfl
  · rw [Category.assoc, tensorHom_snd, hz]
    rfl

private theorem component_transformation
    (c : (underlying (FrOp.proj.{1} n) : SSet.{1}) _⦋0⦌) :
    (SSet.yonedaEquiv (lift (SSet.const c) (𝟙 Δ[1]) ≫ transformation ε)).1 =
      (valueEdge ε c.1).edge := by
  refine (congrArg (fun ψ => SSet.yonedaEquiv (lift (SSet.const c) (𝟙 Δ[1]) ≫ ψ))
    (Subcomplex.lift_ι _ _ : transformation ε ≫ (underlying q).ι = _)).trans ?_
  have h : lift (SSet.const c) (𝟙 Δ[1]) ≫ ((underlying (FrOp.proj n)).ι ⊗ₘ
      SSet.yonedaEquiv.symm ε.edge) = lift (SSet.const c.1) (SSet.yonedaEquiv.symm ε.edge) := by
    ext : 1 <;> simp
  rw [← Category.assoc, h, SSet.yonedaEquiv_comp]
  refine congrArg ((evalFun (FrOp.proj n) q).app _) (Prod.ext ?_ ?_)
  · exact const_app_one (A := Δ[1]) c.1 _
  · exact SSet.yonedaEquiv.apply_symm_apply ε.edge

variable
  (hF : F ≫ (underlying q).ι = (underlying (FrOp.proj n)).ι ≫ (homVertexEquiv _ _).symm x.1)
  (hG : G ≫ (underlying q).ι = (underlying (FrOp.proj n)).ι ≫ (homVertexEquiv _ _).symm y.1)
  (hε : ∀ c ∈ (cubeFamilies.{1} n).obj (op ⦋0⦌), V.IsInvertibleEdge (valueEdge ε c).edge)
include hF hG hε

/-- A morphism that is invertible at unions of cubes is invertible at a manifold where the two
functors are colimits over the cubes inside. -/
private theorem isInvertibleEdge_valueEdge (hq : IsCoCartesianFibration q) [Quasicategory V]
    (M : FramedManifold n) (hF' : IsColimitCocone (IsChiralHomology.cubesCocone M ≫ F)
      (F.app _ (IsChiralHomology.pieceVertex (Sum.inr M))))
    (hG' : IsColimitCocone (IsChiralHomology.cubesCocone M ≫ G)
      (G.app _ (IsChiralHomology.pieceVertex (Sum.inr M)))) :
    V.IsInvertibleEdge (valueEdge ε (IsChiralHomology.pieceVertex (Sum.inr M)).1).edge := by
  have := hq.1
  have : Quasicategory NFin.{1} := inferInstanceAs (Quasicategory (nerve FinPtd.{1}))
  have : Quasicategory (underlying q : SSet.{1}) := quasicategory_fibre q _
  obtain rfl := comp_transformation ε (i := ι₀) rfl (ι₀_constEdge ε) hF
  obtain rfl := comp_transformation ε (i := ι₁) rfl (ι₁_constEdge ε) hG
  have h := IsColimitCocone.isInvertibleEdge_component (h := IsChiralHomology.cubesCocone M)
    (x := IsChiralHomology.pieceVertex (Sum.inr M)) (transformation ε)
    (by rw [IsChiralHomology.cubesCocone, ι₁_comp_assoc, altSliceOver.ι₁_cocone, comp_const])
    hF' hG' fun k => by
      refine Straightening.isInvertibleEdge_fibre hq _ ?_
      rw [component_transformation]
      refine isCoCartesianEdge_of_isInvertibleEdge hq.1 (valueEdge ε _) (hε _ ?_)
      rw [IsChiralHomology.cubesCocone, ι₀_comp_assoc, altSliceOver.ι₀_cocone]
      exact k.2.2
  rw [← component_transformation]
  exact (isInvertibleEdge_iff_edge _).1 (h.map (underlying q).ι)

/-- A morphism of symmetric monoidal functors whose values at manifolds are colimits over the cubes
inside is invertible if it is invertible at unions of cubes. -/
private theorem isInvertibleEdge_of_cubes [IsSymmetricMonoidal q]
    (hF' : ∀ M, IsColimitCocone (IsChiralHomology.cubesCocone M ≫ F)
      (F.app _ (IsChiralHomology.pieceVertex (Sum.inr M))))
    (hG' : ∀ M, IsColimitCocone (IsChiralHomology.cubesCocone M ≫ G)
      (G.app _ (IsChiralHomology.pieceVertex (Sum.inr M)))) :
    IsInvertibleEdge ε := by
  have hq : IsCoCartesianFibration q := IsSymmetricMonoidal.isCoCartesianFibration
  have := hq.1
  have : Quasicategory NFin.{1} := inferInstanceAs (Quasicategory (nerve FinPtd.{1}))
  have : Quasicategory V := quasicategory_of_innerFibration q
  refine isInvertibleEdge_funTensor_of_forall ε fun c => ?_
  obtain ⟨m, hm⟩ : ∃ m, (FrOp.proj n).app _ c = NFin.pt m :=
    ⟨_, (congrArg _ (FrOp.vertex_family c).symm).trans (FrOp.proj_vertex _)⟩
  choose φ h₁ h₂ h₃ using fun i : Fin m =>
    (Checks.isSymmetricMonoidal_proj n).isCoCartesianFibration.2 c (NFin.rho m i).edge
      ((NFin.rho m i).src_eq.trans hm.symm)
  refine isInvertibleEdge_value_of_segal ε hm (fun i => Edge.mk (φ i) (h₁ i) rfl) h₃ h₂ fun i => ?_
  have h : (FrOp.proj n).app _ ((FrOp n).δ 0 (φ i)) = NFin.pt 1 := by
    rw [δ_naturality_apply, h₂, (NFin.rho m i).tgt_eq]
  rw [← FrOp.vertex_family ((FrOp n).δ 0 (φ i)), FrOp.proj_vertex] at h
  rw [← FrOp.vertex_family ((FrOp n).δ 0 (φ i))]
  have key (X : FrFam.{1} n) (hX : X.card = 1) :
      V.IsInvertibleEdge (valueEdge ε (FrOp.vertex X)).edge := by
    obtain ⟨⟨k⟩, P⟩ := X
    obtain rfl : k = 1 := hX
    obtain ⟨P, rfl⟩ : ∃ Q, P = fun _ => Q :=
      ⟨P 0, funext fun j => congrArg P (Subsingleton.elim j 0)⟩
    rcases P with k | M
    · exact hε _ ((vertex_mem_cubeFamilies_iff _).2 fun _ => ⟨k, rfl⟩)
    · exact isInvertibleEdge_valueEdge ε hF hG hε hq M (hF' M) (hG' M)
  exact key _ (congrArg (fun z => (nerveEquiv z).card) h)

end Morphisms

/-- Symmetric monoidal functors lie over one map to the pointed finite sets. -/
private theorem funTensor_ι_comp {C : SSet.{1}} (p : C ⟶ NFin.{1}) :
    (FunTensor p q).ι ≫ (ihom C).map q = SSet.const (homVertexEquiv C NFin.{1} p) :=
  (congrArg (Subcomplex.homOfLE (inf_le_left : FunTensor p q ≤ fibre _ _) ≫ ·)
    (fibre_ι_comp _ _)).trans (comp_const _ _)

variable {G G' : (FunTensor (cubeFamilies.proj.{1} n) q : SSet.{1}) ⟶
    (FunTensor (FrOp.proj.{1} n) q : SSet.{1})}
  {res : (FunTensor (FrOp.proj.{1} n) q : SSet.{1}) ⟶
    (FunTensor (cubeFamilies.proj.{1} n) q : SSet.{1})}

/-- All functors that are pointwise topological chiral homology and restrict to the identity are
equivalent. -/
private theorem exists_forall_areNaturallyEquivalent (hq : IsGood q)
    (hres : IsRestrictionAlong (cubeFamilies.proj n) (FrOp.proj n) q (cubeFamilies n).ι res) :
    ∃ L : (FunTensor (cubeFamilies.proj.{1} n) q : SSet.{1}) ⟶
        (FunTensor (FrOp.proj.{1} n) q : SSet.{1}),
      ∀ G, IsPointwiseChiralHomology q G → AreNaturallyEquivalent (𝟙 _) (G ≫ res) →
        AreNaturallyEquivalent L G := by
  have := hq.isSymmetricMonoidal
  have hin : InnerFibration q := this.isCoCartesianFibration.1
  have : InnerFibration (show V ⟶ nerve FinPtd.{1} from q) := hin
  have : Quasicategory V := quasicategory_of_innerFibration (show V ⟶ nerve FinPtd.{1} from q)
  let A : SSet.{1} := FunTensor (cubeFamilies.proj.{1} n) q
  obtain ⟨P, hP, -, hP', univ⟩ := exists_chiralFamily hq.isSymmetricMonoidal hq.isGood_straighten
    (MonoidalClosed.uncurry (FunTensor (cubeFamilies.proj.{1} n) q).ι)
    (uncurry_funTensor_ι_comp _ q) fun a =>
      (congrArg (IsSymMonFunctor (cubeFamilies.proj n) q)
        (homVertexEquiv_symm_app_eq_lift_comp_uncurry _ a)).mp
          ((vertex_mem_fullSubcomplex_iff _).1 a.2.2)
  let L : A ⟶ (FunTensor (FrOp.proj.{1} n) q : SSet.{1}) := Subcomplex.lift
    (MonoidalClosed.curry P) (range_curry_le_funTensor P hP fun a => (hP' a).1)
  have hL : MonoidalClosed.uncurry (L ≫ (FunTensor (FrOp.proj.{1} n) q).ι) = P := by
    rw [Subcomplex.lift_ι, MonoidalClosed.uncurry_curry]
  refine ⟨L, fun G hG hr => ?_⟩
  have h1 := areNaturallyEquivalentOver_uncurry (q := q) _ _
    (funTensor_ι_comp (q := q) (cubeFamilies.proj n)) hr
  rw [Category.id_comp, Category.assoc, hres, ← Category.assoc, MonoidalClosed.uncurry_pre_app]
    at h1
  obtain ⟨H, H₀, H₁, Hq, Hi⟩ := univ (MonoidalClosed.uncurry (G ≫ (FunTensor (FrOp.proj n) q).ι))
    (by rw [MonoidalClosed.uncurry_natural_left, Category.assoc, uncurry_funTensor_ι_comp,
      whiskerLeft_fst_assoc]) h1.symm_of_nerve
  obtain ⟨T, T₀, T₁, hT⟩ := exists_transformation_of_family (f := L) (g := G) H
    (H₀.trans hL.symm) H₁ Hq
  refine ⟨T, T₀, T₁, fun a => ?_⟩
  obtain ⟨F, hF, hF'⟩ := (hP' a).2.1
  obtain ⟨K, hK, hK', -⟩ := hG a
  refine isInvertibleEdge_of_edge_eq (f := MapEdge.component T T₀ T₁ a) rfl
    (isInvertibleEdge_of_cubes _ (F := F) (G := K) ?_ hK (fun c hc => ?_) hF'.2.2.2 hK'.2.2.2)
  · rw [homVertexEquiv_symm_eq_atVertex_comp, hL, hF]
  · refine (isInvertibleEdge_iff_edge (valueEdge _ c)).1
      (isInvertibleEdge_of_edge_eq (f := Edge.mk' _) ?_
        ((isInvertibleEdge_iff_isEquivalenceEdge _).2 (Hi c a (Or.inl hc))))
    have h2 : SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{1})) = stdSimplex.objMk₁ 1 := by decide
    have h3 : (MapEdge.component T T₀ T₁ a).edge = T.app _ (A.σ 0 a, stdSimplex.objMk₁ 1) :=
      (SSet.yonedaEquiv_comp _ _).trans (congrArg (T.app _)
        (Prod.ext (const_app_one (A := Δ[1]) a _) h2))
    rw [← hT, MonoidalClosed.uncurry_natural_left]
    exact congrArg (fun z => (evalFun (FrOp.proj n) q).app _ ((FrOp n).σ 0 c, z)) h3.symm

/-- A functor equivalent to pointwise topological chiral homology is so too. -/
private theorem isPointwiseChiralHomology_of_areNaturallyEquivalent
    (hG : IsPointwiseChiralHomology q G) (h : AreNaturallyEquivalent G G') :
    IsPointwiseChiralHomology q G' := fun a => by
  obtain ⟨F, hF, hc, he⟩ := hG a
  have := hc.1
  have hin : InnerFibration q := (IsSymmetricMonoidal.isCoCartesianFibration (p := q)).1
  have : InnerFibration (show V ⟶ nerve FinPtd.{1} from q) := hin
  have : Quasicategory NFin.{1} := inferInstanceAs (Quasicategory (nerve FinPtd.{1}))
  have : Quasicategory V := quasicategory_of_innerFibration q
  have : Quasicategory (underlying q : SSet.{1}) := quasicategory_fibre q _
  have hm (x : (FunTensor (FrOp.proj.{1} n) q : SSet.{1}) _⦋0⦌) :
      IsSymMonFunctor (FrOp.proj n) q ((homVertexEquiv _ V).symm x.1) :=
    (vertex_mem_fullSubcomplex_iff _).1 x.2.2
  have h1 : AreNaturallyEquivalentOver q ((homVertexEquiv _ V).symm (G.app _ a).1)
      ((homVertexEquiv _ V).symm (G'.app _ a).1) := by
    rw [homVertexEquiv_symm_eq_atVertex_comp, homVertexEquiv_symm_eq_atVertex_comp]
    exact (areNaturallyEquivalentOver_uncurry (q := q) _ _
      (funTensor_ι_comp (q := q) (FrOp.proj n)) h).precomp_of_quasicategory _
  obtain rfl := eq_underlyingMap (hm (G.app _ a)).1 hF
  refine ⟨underlyingMap _ (hm (G'.app _ a)).1, underlyingMap_ι _ _, ⟨inferInstance,
    ⟨by rw [Category.assoc, (hm _).1],
      fun e he => (hm _).2 _ ((isSymMonFunctor_cubeFamilies_ι n).2 e he)⟩,
    by rw [underlyingMap_ι]; rfl, fun M => ?_⟩,
    (h1.symm_of_nerve.precomp_of_quasicategory (cubeFamilies n).ι).trans_of_nerve he⟩
  have h2 : AreNaturallyEquivalent (underlyingMap _ (hm (G.app _ a)).1)
      (underlyingMap _ (hm (G'.app _ a)).1) :=
    h1.fibreMap (hF := (hm _).1) (hG := (hm _).1) (NFin.pt 1)
  refine (IsColimitCocone.comp_iff_of_areNaturallyEquivalent h2 ?_).1 (hc.2.2.2 M)
  rw [IsChiralHomology.cubesCocone, ι₁_comp_assoc, altSliceOver.ι₁_cocone, comp_const]

attribute [local instance] TwoCells.homCategoryQCat in
/-- **Factorization homology is topological chiral homology.**  A functor from algebras over the
little cubes to symmetric monoidal functors on framed manifolds is left adjoint to restriction if
and only if its values at framed manifolds are colimits over the cubes inside and its restriction to
the cubes is equivalent to the identity. -/
theorem isFactorizationHomology_iff_isPointwiseChiralHomology (hq : IsGood q)
    (hres : IsRestrictionAlong (cubeFamilies.proj n) (FrOp.proj n) q (cubeFamilies n).ι res) :
    IsFactorizationHomology q G ↔
      IsPointwiseChiralHomology q G ∧ AreNaturallyEquivalent (𝟙 _) (G ≫ res) := by
  obtain ⟨G₀, hG₀, h1, h2⟩ :=
    exists_isFactorizationHomology_isPointwiseChiralHomology_of_isGood (n := n)
      hq.isSymmetricMonoidal hq.isGood_straighten
  have hV := hq.isSymmetricMonoidal
  have : InnerFibration q := by
    first
    | exact hV.1.1
    | exact hV.1
    | exact hV.innerFibration
    | infer_instance
    | (have := hV.1; infer_instance)
    | (have := hV.1.1; infer_instance)
    | (obtain ⟨h, -⟩ := hV; exact h)
    | (obtain ⟨⟨h, -⟩, -⟩ := hV; exact h)
    | (obtain ⟨⟨⟨h, -⟩, -⟩, -⟩ := hV; exact h)
  obtain ⟨res₀, hA, hD, hres₀, ⟨adj₀⟩⟩ :=
    open ChainFactorization in RefinedNotions.isFactorizationHomology_iff.1 hG₀
  obtain rfl : res₀ = res := (cancel_mono _).1 (hres₀.trans hres.symm)
  refine Iff.trans (open ChainFactorization in RefinedNotions.isFactorizationHomology_iff) ?_
  constructor
  · rintro ⟨res₁, hA', hD', hres₁, ⟨adj₁⟩⟩
    obtain rfl : res₁ = res₀ := (cancel_mono _).1 (hres₁.trans hres.symm)
    have h3 := adj₀.areNaturallyEquivalent_of_rightAdjoint adj₁
    exact ⟨isPointwiseChiralHomology_of_areNaturallyEquivalent h1 h3,
      (h2 _ hres).trans (h3.comp_right _)⟩
  · rintro ⟨h3, h4⟩
    obtain ⟨L, hL⟩ := exists_forall_areNaturallyEquivalent hq hres
    obtain ⟨i⟩ := nonempty_iso_of_areNaturallyEquivalent (C := ⟨_, hA⟩) (D := ⟨_, hD⟩)
      (f := ObjectProperty.homMk G₀) (g := ObjectProperty.homMk G)
      ((hL G₀ h1 (h2 _ hres)).symm.trans (hL G h3 h4))
    obtain ⟨a⟩ := (Adjunction.nonempty_iff_bicategory _ _).1 ⟨adj₀⟩
    exact ⟨res₀, hA, hD, hres, (Adjunction.nonempty_iff_bicategory _ _).2 (a.nonempty_of_isoLeft i)⟩

end FieldTheoryResults.DefectTriple
