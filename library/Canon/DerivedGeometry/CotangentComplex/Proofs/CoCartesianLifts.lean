import Canon.Bridge.Proofs.DerivedGeometry.ProductPreserving.Colimits
import Canon.Lemmas.DerivedGeometry.Cotangent.Formal.ProductInvariance
import Canon.Lemmas.DerivedGeometry.Cotangent.Formal.ZeroSectionFinal
import Canon.Lemmas.InfinityCat.CatTransfer.Uniqueness
import Canon.Lemmas.InfinityCat.CoCartesianOfPushout
import Canon.Lemmas.InfinityCat.InnerFibrationInverse
import Canon.Lemmas.InfinityCat.PrLLimits.InvertiblePart
import Canon.Lemmas.InfinityCat.RestrictionInvertibleLift
import Canon.Lemmas.InfinityCat.SpacesPointwiseProducts
import Canon.Lemmas.InfinityCat.Stable.DegenerateSquare
import Canon.Lemmas.InfinityCat.Stable.Sign.Families
import Canon.Lemmas.InfinityCat.Stable.SquareExistence

/-!
# Base change of connective modules along a map of animated algebras

For a map `g : A ⟶ B` of animated algebras and a module `M` over `A`, the pushout in pairs of
`(A, M) ⟵ (A, 0) ⟶ (B, 0)` lies over a pushout of algebras, so over a map equivalent to `g`, and
its side out of `(A, M)` is coCartesian.  The projection to algebras is an isofibration, so this
coCartesian map moves to one lying over `g` itself.

## Main results

* `DerivedGeometry.Cotangent.exists_isCoCartesianEdge_toAlgebra`: coCartesian lifts.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite

noncomputable section

namespace DerivedGeometry.Cotangent

open InfinityCat CoCartesianOfPushout CatTransfer
open SSet

attribute [local instance] SSet.quasicategory_infinityCategoryOfSpaces

variable {k : Type u} [CommRing k]

/-- An invertible map out of the algebra of a pair lifts to an invertible map of pairs. -/
theorem exists_invertible_lift_toAlgebra {m : (animatedModules k) _⦋0⦌}
    {B : (animatedAlgebras k) _⦋0⦌} (e : Edge ((animatedModules.toAlgebra k).app _ m) B)
    (I : e.InvStruct) :
    ∃ (m' : (animatedModules k) _⦋0⦌) (e' : Edge m m'), Nonempty e'.InvStruct ∧
      (animatedModules.toAlgebra k).app _ e'.edge = e.edge := by
  have := mono_opIndexMap_zeroModule k
  have hiso : InfinityCat.IsIsofibration (animatedModules.ι k ≫
      (pre (opIndexMap (PolynomialModuleCat.zeroModule k))).app
        SSet.infinityCategoryOfSpaces.{u}) :=
    (isIsofibration_pre _).comp_fullSubcomplex_ι
      (P := {F | IsProductPreservingModule k (SSet.homOfVertex F)}) fun f hf hx => by
      obtain ⟨J⟩ := IsInvertibleEdge.nonempty_invStruct hf
      exact isProductPreservingModule_of_invertible f J hx
  rw [← toAlgebra_ι] at hiso
  obtain ⟨m', e', J, he⟩ := hiso.2.2.2 m _ (e.map (animatedAlgebras.ι k))
    ⟨I.map (animatedAlgebras.ι k)⟩
  exact ⟨m', e', J, Subtype.ext he⟩

/-- A pushout of pairs over a square of algebras with the two sides of the span prescribed. -/
theorem exists_pushout_span {A : (animatedAlgebras k) _⦋0⦌} {m : (animatedModules k) _⦋0⦌}
    (g : (Δ[1] : SSet.{u + 1}) ⟶ animatedAlgebras k)
    (hA : g.app _ (stdSimplex.obj₀Equiv.symm 0) = A)
    (hm : (animatedModules.toAlgebra k).app _ m = A) :
    ∃ z : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ animatedModules k,
      IsInitialExtension squareSpan.ι z ∧
        (∀ i : Fin 2, IsInitialOver (animatedModules.toAlgebra k)
          (z.app _ (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm i))) ∧
        z.app _ (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 0) = m ∧
        squareSpan.ι ≫ z ≫ animatedModules.toAlgebra k = squareSpan.ι ≫ snd _ _ ≫ g := by
  let E := animatedModules k
  obtain ⟨e, he⟩ := (isInitialOver_zeroSection A).exists_edge
    (z' := m) ((Edge.id A).ofEq
      (congrArg (fun φ => φ.app _ A) (zeroSection_toAlgebra k)).symm hm.symm)
  let f₁ : (Δ[1] : SSet.{u + 1}) ⟶ E := SSet.yonedaEquiv.symm e.edge
  let f₀ : (Δ[1] : SSet.{u + 1}) ⟶ E := g ≫ zeroSection k
  let P₀ : ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1] : SSet.{u + 1}).Subcomplex :=
    (vertexPart 1 0).preimage (fst _ _)
  let P₁ : ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1] : SSet.{u + 1}).Subcomplex :=
    (vertexPart 1 0).preimage (snd _ _)
  have hf₁ : f₁.app _ (stdSimplex.obj₀Equiv.symm 0) = (zeroSection k).app _ A := by
    refine Eq.trans ?_ e.src_eq
    rw [← δ_one_yonedaEquiv, Equiv.apply_symm_apply]
  have hf₁' : f₁.app _ (stdSimplex.obj₀Equiv.symm 1) = m := by
    refine Eq.trans ?_ e.tgt_eq
    rw [← δ_zero_yonedaEquiv, Equiv.apply_symm_apply]
  have hf₁a : f₁ ≫ animatedModules.toAlgebra k = SSet.const A :=
    SSet.yonedaEquiv.injective (by
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const_one]
      exact he.trans (Edge.id_edge A))
  have hf₀a : f₀ ≫ animatedModules.toAlgebra k = g := by
    rw [Category.assoc, zeroSection_toAlgebra, Category.comp_id]
  obtain ⟨q, hq₀, hq₁⟩ := exists_glue P₀ P₁ squareSpan (fun _ _ hx => hx)
    (P₀.ι ≫ snd _ _ ≫ f₀) (P₁.ι ≫ fst _ _ ≫ f₁) (fun d x h₀ h₁ => by
      have hx : ∀ {t : (Δ[1] : SSet.{u + 1}).obj d}, t ∈ (vertexPart 1 0).obj d →
          t = (Δ[1] : SSet.{u + 1}).map (SimplexCategory.const d.unop ⦋0⦌ 0).op
            (stdSimplex.obj₀Equiv.symm 0) := fun ht =>
        SSet.stdSimplex.ext _ _ fun l => ht l
      change f₀.app d x.2 = f₁.app d x.1
      rw [hx (show x.2 ∈ _ from h₁), hx (show x.1 ∈ _ from h₀), NatTrans.naturality_apply,
        NatTrans.naturality_apply, hf₁, NatTrans.comp_app_apply, hA])
  obtain ⟨h, x, hh₀, hh⟩ := animatedModules.hasColimitsOfShape (k := k)
    (K := (squareSpan : SSet.{u + 1})) (fun n => by
      have : ∀ d, Small.{u} ((Δ[1] : SSet.{u + 1}).obj d) := fun d =>
        small_of_injective stdSimplex.objEquiv.injective
      have : Small.{u} (((Δ[1] : SSet.{u + 1}) ⊗ Δ[1] : SSet.{u + 1}).obj n) :=
        inferInstanceAs (Small.{u} ((Δ[1] : SSet.{u + 1}).obj n × (Δ[1] : SSet.{u + 1}).obj n))
      exact small_of_injective Subtype.val_injective) q
  obtain ⟨z, hz, -, hpo⟩ := exists_pushoutSquare hh
  rw [hh₀] at hz
  have hv : ∀ (b : ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1] : SSet.{u + 1}) _⦋0⦌) (hb : b ∈ _),
      z.app _ b = q.app _ ⟨b, hb⟩ := fun b hb =>
    congrArg (fun φ => φ.app _ (⟨b, hb⟩ : (squareSpan : SSet.{u + 1}) _⦋0⦌)) hz
  refine ⟨z, isInitialExtension_squareSpan_of_isPushoutSquare z hpo, fun i => ?_, ?_, ?_⟩
  · refine (congrArg (IsInitialOver _) ((hv _ (Or.inl fun _ => rfl)).trans
      (hq₀ _ _ (Or.inl fun _ => rfl) fun _ => rfl))).mpr ?_
    exact isInitialOver_zeroSection (g.app _ (stdSimplex.obj₀Equiv.symm i))
  · exact ((hv _ (Or.inr fun _ => rfl)).trans
      (hq₁ _ _ (Or.inr fun _ => rfl) fun _ => rfl)).trans hf₁'
  · rw [reassoc_of% hz]
    ext d ⟨b, hb⟩
    rcases hb with h' | h'
    · refine (congrArg ((animatedModules.toAlgebra k).app d) (hq₀ d b _ h')).trans ?_
      exact congrArg (fun φ => φ.app d b.2) hf₀a
    · refine (congrArg ((animatedModules.toAlgebra k).app d) (hq₁ d b _ h')).trans ?_
      refine (congrArg (fun φ => φ.app d b.1) hf₁a).trans ?_
      refine Eq.trans ?_ (congrArg (g.app d) (SSet.stdSimplex.ext
        ((Δ[1] : SSet.{u + 1}).map (SimplexCategory.const d.unop ⦋0⦌ 0).op
          (stdSimplex.obj₀Equiv.symm 0)) b.2 fun l => (h' l).symm))
      rw [NatTrans.naturality_apply, hA]
      rfl

/-- **The projection to algebras has coCartesian lifts.** -/
theorem exists_isCoCartesianEdge_toAlgebra (g : (animatedAlgebras k) _⦋1⦌)
    (m : (animatedModules k) _⦋0⦌)
    (hm : (animatedModules.toAlgebra k).app _ m = (animatedAlgebras k).δ 1 g) :
    ∃ c, IsCoCartesianEdge (animatedModules.toAlgebra k) c ∧
      (animatedModules.toAlgebra k).app _ c = g ∧ (animatedModules k).δ 1 c = m := by
  have := innerFibration_toAlgebra (k := k)
  have := quasicategory_animatedAlgebras k
  have : SSet.Quasicategory (animatedModules k) :=
    inferInstanceAs (SSet.Quasicategory (InfinityCat.fullSubcomplex
      ((ihom (opIndex (PolynomialModuleCat k))).obj SSet.infinityCategoryOfSpaces.{u}) _ :
        SSet.{u + 1}))
  let p := animatedModules.toAlgebra k
  let gA : (Δ[1] : SSet.{u + 1}) ⟶ animatedAlgebras k := SSet.yonedaEquiv.symm g
  have hg₀ : gA.app _ (stdSimplex.obj₀Equiv.symm 0) = (animatedAlgebras k).δ 1 g := by
    rw [← δ_one_yonedaEquiv, Equiv.apply_symm_apply]
  obtain ⟨z, hz, h₀, hzm, hspan⟩ := exists_pushout_span gA hg₀ hm
  have hzp : IsInitialExtension squareSpan.ι (z ≫ p) := isInitialExtension_toAlgebra hz
  have hc := isCoCartesianEdge_of_isPushoutSquare (p := p) z hz hzp h₀
  -- the square of algebras is equivalent to the constant one relative to the span
  let y := snd (Δ[1] : SSet.{u + 1}) Δ[1] ≫ gA
  have hy : IsInitialExtension squareSpan.ι y := isInitialExtension_firstColumn_span gA
  obtain ⟨H, H₀, H₁, Hs⟩ := hzp.exists_family (z' := y)
    (fst _ Δ[1] ≫ squareSpan.ι ≫ z ≫ p) (ι₀_fst_assoc _ _)
    ((ι₁_fst_assoc _ _).trans hspan)
  have : IsIso (MapEdge.cls H H₀ H₁) := by
    let F := (pre (squareSpan.{u + 1}).ι).app (animatedAlgebras k)
    have hv : ∀ w : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ animatedAlgebras k,
        MapEdge.mapVertex w = homVertexEquiv _ (animatedAlgebras k) w := fun w =>
      Functor.functorHom_ext fun _ _ => rfl
    let M : Edge (X := (ihom ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1])).obj (animatedAlgebras k))
        (homVertexEquiv _ _ (z ≫ p)) (homVertexEquiv _ _ y) :=
      (MapEdge.mapEdge H H₀ H₁).ofEq (hv _) (hv _)
    have hM : F.app _ M.edge =
        (Edge.id (F.app _ (homVertexEquiv _ _ (z ≫ p)))).edge := by
      refine (edge_mapEdge_pre squareSpan.ι H H₀ H₁).trans ?_
      rw [pre_app_homVertexEquiv]
      apply Functor.functorHom_ext
      intro d f
      ext x
      exact congrArg (fun φ => φ.app d (x, stdSimplex.objEquiv.symm f.unop)) Hs
    obtain ⟨J⟩ := IsInitialOver.isInvertibleEdge hzp hy M
      ((Edge.InvStruct.invStructId _).ofEq hM.symm)
    exact isIso_homMk_of_invStruct (e := MapEdge.mapEdge H H₀ H₁) (J.ofEq rfl)
  -- the side of the homotopy
  let Φ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ animatedAlgebras k :=
    lift (fst _ _ ≫ pushoutSide) (snd _ _) ≫ H
  let v₁₀ : ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1] : SSet.{u + 1}) _⦋0⦌ :=
    (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 0)
  let v₁₁ : ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1] : SSet.{u + 1}) _⦋0⦌ :=
    (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 1)
  let c₀ : Edge (z.app _ v₁₀) (z.app _ v₁₁) :=
    Edge.mk (SSet.yonedaEquiv (pushoutSide ≫ z))
      ((δ_one_yonedaEquiv _).trans rfl)
      ((δ_zero_yonedaEquiv _).trans rfl)
  let ε : Edge (p.app _ (z.app _ v₁₁)) (y.app _ v₁₁) := MapEdge.component H H₀ H₁ v₁₁
  have hε : IsIso (Truncated.HomotopyCategory.homMk ε.toTruncated) :=
    MapEdge.isIso_component_of_isIso_cls H H₀ H₁ v₁₁
  obtain ⟨I⟩ := nonempty_invStruct_of_isIso_homMk _ hε
  let f₀ : Edge (p.app _ (z.app _ v₁₀)) (y.app _ v₁₀) := MapEdge.component H H₀ H₁ v₁₀
  let f₁ : Edge (y.app _ v₁₀) (y.app _ v₁₁) := Edge.mk g hg₀.symm (by
    refine Eq.trans ?_ (δ_zero_yonedaEquiv gA)
    rw [Equiv.apply_symm_apply])
  have hf₀ : f₀.edge = (animatedAlgebras k).σ 0 (p.app _ (z.app _ v₁₀)) := by
    refine (component_whiskerRight_edge squareSpan.ι H
      (h₀ := (ι₀_comp_assoc _ _).trans (congrArg (_ ≫ ·) H₀))
      (h₁ := (ι₁_comp_assoc _ _).trans (congrArg (_ ≫ ·) H₁)) H₀ H₁
      ⟨v₁₀, Or.inr fun _ => rfl⟩).symm.trans ?_
    refine (congrArg (fun φ => SSet.yonedaEquiv (lift (SSet.const _) (𝟙 _) ≫ φ)) Hs).trans ?_
    exact component_fst_comp _ _
  have hidx : ∀ a : Fin 2, intervalEdge.{u + 1} a a le_rfl = endSimplex (op ⦋1⦌) a := fun a =>
    SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl
  have hΦ : ∀ a b : (Δ[1] : SSet.{u + 1}) _⦋1⦌,
      Φ.app _ (a, b) = H.app _ (pushoutSide.app _ a, b) := fun _ _ => rfl
  have hside : ∀ a : Fin 2, pushoutSide.app _ (intervalEdge.{u + 1} a a le_rfl) =
      ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1] : SSet.{u + 1}).σ 0
        (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm a) := fun a => by
    refine Prod.ext (SSet.stdSimplex.ext _ _ fun _ => rfl) (SSet.stdSimplex.ext _ _ fun l => ?_)
    fin_cases l <;> rfl
  obtain ⟨d, ⟨s₁⟩, ⟨s₂⟩⟩ := exists_compStruct_square Φ (e₀ := c₀.map p) (e₁ := ε) (f₀ := f₀)
    (f₁ := f₁)
    (by
      rw [hΦ, intervalEdge_zero_one]
      rw [hidx 0]
      exact congrArg (fun φ => φ.app _ (pushoutSide.app _ (SSet.yonedaEquiv (𝟙 Δ[1])))) H₀)
    (by
      rw [hΦ, intervalEdge_zero_one, hside]
      rfl)
    (by
      rw [hΦ, intervalEdge_zero_one, hside]
      rfl)
    (by
      rw [hΦ, intervalEdge_zero_one]
      rw [hidx 1]
      refine (congrArg (fun φ => φ.app _ (pushoutSide.app _ (SSet.yonedaEquiv (𝟙 Δ[1])))) H₁).trans ?_
      exact SSet.yonedaEquiv_symm_app_id g)
  have hyp : p.app _ (z.app _ v₁₀) = y.app _ v₁₀ := congrArg
    (fun φ => φ.app _ (⟨v₁₀, Or.inr fun _ => rfl⟩ : (squareSpan : SSet.{u + 1}) _⦋0⦌)) hspan
  let g' : Edge (p.app _ (z.app _ v₁₀)) (y.app _ v₁₁) := f₁.ofEq hyp.symm rfl
  have hid : f₀ = (Edge.id (p.app _ (z.app _ v₁₀))).ofEq rfl hyp :=
    Edge.ext (hf₀.trans (Edge.id_edge _).symm)
  have hcomp : Truncated.HomotopyCategory.homMk (c₀.map p).toTruncated ≫
      Truncated.HomotopyCategory.homMk ε.toTruncated =
        Truncated.HomotopyCategory.homMk g'.toTruncated := by
    rw [Truncated.HomotopyCategory.homMk_comp_homMk s₁.toTruncated,
      ← Truncated.HomotopyCategory.homMk_comp_homMk (s₂.ofEq (f₀₁ := Edge.id _) (f₁₂ := g')
        (f₀₂ := d) (hid ▸ rfl) rfl rfl).toTruncated,
      show (Edge.id (p.app _ (z.app _ v₁₀))).toTruncated = Truncated.Edge.id _ from rfl]
    exact (congrArg (· ≫ _) (Truncated.HomotopyCategory.homMk_id _)).trans (Category.id_comp _)
  obtain ⟨τ⟩ := (TwoCells.nonempty_compStruct_iff (c₀.map p) ε g').2 hcomp
  -- the lifted equivalence
  obtain ⟨m', e', ⟨J⟩, he'⟩ := exists_invertible_lift_toAlgebra ε I
  obtain ⟨σ, hσ₂, hσ₀, hσ⟩ := exists_triangle_over (q := p) c₀.edge e'.edge
    (c₀.tgt_eq.trans e'.src_eq.symm) τ.simplex τ.d₂ (τ.d₀.trans he'.symm)
  refine ⟨(animatedModules k).δ 1 σ, ?_, ?_, ?_⟩
  · refine IsCoCartesianEdge.long_of_triangle inferInstance σ (hσ₂ ▸ hc) (hσ₀ ▸ ?_)
    exact isCoCartesianEdge_of_isInvertibleEdge inferInstance e' ⟨J.ofEq rfl⟩
  · rw [δ_naturality_apply, hσ]
    exact τ.d₁
  · exact (δ_comp_δ_self_apply (i := (1 : Fin 2)) σ).trans
      ((congrArg _ hσ₂).trans (c₀.src_eq.trans hzm))

end DerivedGeometry.Cotangent
