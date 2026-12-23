import Canon.Bridge.Proofs.HigherCat.Morita.EquivalenceInvariance
import Canon.Bridge.Proofs.HigherCat.Morita.PredicateFamily
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.CoreProducts
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.Fibres
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.FullEssential
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.TrivialFibrationColimits

/-!
# Images of composite algebras along equivalences

Let a square of maps over `N((Δⁿ)ᵒᵖ)` have categorical equivalences as horizontal maps. Then
composition gives weak equivalences from the chains of maps whose vertices are images of composite
algebras along one vertical map to those of images of corresponding algebras along the other,
although neither kind of vertex is closed under natural equivalence.

## Main results

* `HigherCat.Bridge.ImagePred`, `HigherCat.Bridge.predStable_imagePred`
* `HigherCat.Bridge.exists_isComposite_equivalent`
* `HigherCat.Bridge.isWeakEquivalence_predUpleMap_of_essential`
* `HigherCat.Bridge.isWeakEquivalence_predUpleMap_imagePred`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite InfinityCat
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

namespace HigherCat.Bridge

variable {n : ℕ} {C E : SSet.{u}} {p : C ⟶ NDelta.{u} n} {q : E ⟶ NDelta.{u} n}
  {P : ∀ I : Fin n → SimplexCategory, (NDelta.over.{u} I ⟶ C) → Prop}
  {Q : ∀ I : Fin n → SimplexCategory, (NDelta.over.{u} I ⟶ E) → Prop}

/-- The images under `σ` of the maps over the base with a property. -/
def ImagePred (σ : E ⟶ C) (q : E ⟶ NDelta.{u} n)
    (Q : ∀ I : Fin n → SimplexCategory, (NDelta.over.{u} I ⟶ E) → Prop)
    (I : Fin n → SimplexCategory) (M : NDelta.over.{u} I ⟶ C) : Prop :=
  ∃ M' : NDelta.over.{u} I ⟶ E, M' ≫ q = NDelta.overProj.{u} I ∧ Q I M' ∧ M' ≫ σ = M

/-- Images of a stable property are stable. -/
theorem predStable_imagePred (σ : E ⟶ C) (hQ : PredStable q Q) :
    PredStable p (ImagePred σ q Q) := by
  rintro I J f M - ⟨M', hM', hQ', rfl⟩
  exact ⟨_, (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) hM').trans (overFunctor_map_overProj f)), hQ f M' hM' hQ',
    Category.assoc _ _ _⟩

variable {I : Fin n → SimplexCategory}

/-- A map over the base is a vertex of the simplicial set of such maps. -/
noncomputable def overVertex (M : NDelta.over.{u} I ⟶ C) (hM : M ≫ p = NDelta.overProj.{u} I) :
    (overHom (NDelta.overProj.{u} I) p : SSet.{u}) _⦋0⦌ :=
  ⟨homVertexEquiv _ C M, (vertex_mem_fibre_iff _ _ _).2
    (congrArg (homVertexEquiv _ (NDelta.{u} n)) hM)⟩

/-- A vertex of the simplicial set of maps over the base is a map over the base. -/
theorem exists_overVertex_eq (x : (overHom (NDelta.overProj.{u} I) p : SSet.{u}) _⦋0⦌) :
    ∃ M hM, overVertex M hM = x := by
  obtain ⟨x, hx⟩ := x
  obtain ⟨M, rfl⟩ := (homVertexEquiv _ C).surjective x
  exact ⟨M, (homVertexEquiv _ (NDelta.{u} n)).injective ((vertex_mem_fibre_iff _ _ _).1 hx), rfl⟩

theorem overHomMap_overVertex (f : E ⟶ C) (hf : f ≫ p = q) (M : NDelta.over.{u} I ⟶ E)
    (hM : M ≫ q = NDelta.overProj.{u} I) :
    (overHomMap (NDelta.overProj.{u} I) f hf).app _ (overVertex M hM) =
      overVertex (M ≫ f) ((Category.assoc _ _ _).trans ((congrArg (M ≫ ·) hf).trans hM)) :=
  Subtype.ext rfl

/-- Up to equivalence over the base every composite algebra comes from one along a categorical
equivalence over the base. -/
theorem exists_isComposite_equivalent [InnerFibration p] [InnerFibration q] (f : E ⟶ C)
    (hbase : f ≫ p = q) (hf : IsCategoricalEquivalence_o f) {M : NDelta.over.{u} I ⟶ C}
    (hM : M ≫ p = NDelta.overProj.{u} I) (hc : DeltaAlg.IsComposite p I M) :
    ∃ (M' : NDelta.over.{u} I ⟶ E) (hM' : M' ≫ q = NDelta.overProj.{u} I)
      (e : Edge ((overHomMap (NDelta.overProj.{u} I) f hbase).app _ (overVertex M' hM'))
        (overVertex M hM)),
      DeltaAlg.IsComposite q I M' ∧ IsEquivalenceEdge_o e := by
  subst hbase
  obtain ⟨R, σ, τ, c, hσ, hτ, hb, hcσ, hcτ⟩ := exists_span_of_isCategoricalEquivalence p f hf
  obtain ⟨L, rfl⟩ := exists_lift_over hτ M
  have hL : L ≫ σ ≫ f ≫ p = NDelta.overProj.{u} I := by rw [← hb, ← Category.assoc, hM]
  have hM' : (L ≫ σ) ≫ f ≫ p = NDelta.overProj.{u} I := (Category.assoc _ _ _).trans hL
  have hc' : c ≫ σ ≫ f ≫ p = f ≫ p := by rw [← Category.assoc, hcσ, Category.id_comp]
  let t := NDelta.overProj.{u} I
  let x := (overHomMap t c hc').app _ (overVertex (L ≫ σ) hM')
  have hxy : (overHomMap t σ rfl).app _ x =
      (overHomMap t σ rfl).app _ (overVertex L hL) := by
    dsimp only [x]
    rw [overHomMap_overVertex, overHomMap_overVertex, overHomMap_overVertex]
    refine Subtype.ext (congrArg (homVertexEquiv (NDelta.over.{u} I) E) ?_)
    rw [Category.assoc (L ≫ σ), hcσ, Category.comp_id]
  have hrlp := rlp_overHomMap t σ (p := f ≫ p) (q := σ ≫ f ≫ p) rfl hσ
  obtain ⟨e, he⟩ := exists_edge_of_rlp hrlp
    ((Edge.id ((overHomMap t σ rfl).app _ x)).ofEq rfl hxy)
  have heq : IsEquivalenceEdge_o e := isEquivalenceEdge_of_rlp hrlp
    (isEquivalenceEdge_of_edge_eq (e := Edge.id ((overHomMap t σ rfl).app _ x))
      he.symm ⟨Edge.InvStruct.invStructId _⟩)
  refine ⟨L ≫ σ, hM', (e.map (overHomMap t τ hb)).ofEq (Subtype.ext ?_) (Subtype.ext rfl), ?_, ?_⟩
  · show homVertexEquiv _ C (((L ≫ σ) ≫ c) ≫ τ) = homVertexEquiv _ C ((L ≫ σ) ≫ f)
    rw [Category.assoc (L ≫ σ), hcτ]
  · rw [← DeltaAlg.isComposite_comp_iff_of_rlp hσ (f ≫ p) I L, ← hb]
    exact (DeltaAlg.isComposite_comp_iff_of_rlp hτ p I L).2 hc
  · exact isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) rfl
      (isEquivalenceEdge_mk'_app (e := e.edge) (isEquivalenceEdge_of_edge_eq (e := e) rfl heq)
        (overHomMap t τ hb))

variable [InnerFibration p] [InnerFibration q] {f : E ⟶ C}

/-- A categorical equivalence over the base sending the vertices of one kind onto those of the
other up to equivalence gives a categorical equivalence of algebras. -/
theorem isCategoricalEquivalence_lift_predAlg (hbase : f ≫ p = q)
    (hf : IsCategoricalEquivalence_o f)
    (hQP : ∀ I (M : NDelta.over.{u} I ⟶ E), M ≫ q = NDelta.overProj.{u} I → Q I M →
      P I (M ≫ f))
    (hs : ∀ (M : NDelta.over.{u} I ⟶ C) (hM : M ≫ p = NDelta.overProj.{u} I), P I M →
      ∃ (M' : NDelta.over.{u} I ⟶ E) (hM' : M' ≫ q = NDelta.overProj.{u} I)
        (e : Edge ((overHomMap (NDelta.overProj.{u} I) f hbase).app _ (overVertex M' hM'))
          (overVertex M hM)), Q I M' ∧ IsEquivalenceEdge_o e) :
    IsCategoricalEquivalence_o (Subcomplex.lift _ (range_mapAlg_le f hbase hQP I) :
      (predAlg q Q I : SSet.{u}) ⟶ (predAlg p P I : SSet.{u})) := by
  let t := NDelta.overProj.{u} I
  have key : ∀ {D : SSet.{u}} (r : D ⟶ NDelta.{u} n) (R : (NDelta.over.{u} I ⟶ D) → Prop),
      ∃ i : ((overHom t r : SSet.{u}).fullSubcomplex_o
          fun x => R ((homVertexEquiv _ D).symm x.1) : SSet.{u}) ≅
          ((overHom t r ⊓ fullSubcomplex _ {x | R ((homVertexEquiv _ D).symm x)} :
            ((ihom (NDelta.over.{u} I)).obj D).Subcomplex) : SSet.{u}),
        i.hom ≫ Subcomplex.ι _ = Subcomplex.ι _ ≫ (overHom t r).ι := fun {D} r R => by
    have h₁ : Subcomplex.range (((overHom t r : SSet.{u}).fullSubcomplex_o
        fun x => R ((homVertexEquiv _ D).symm x.1)).ι ≫ (overHom t r).ι) ≤
          overHom t r ⊓ fullSubcomplex _ {x | R ((homVertexEquiv _ D).symm x)} := by
      rintro Δ _ ⟨⟨⟨x, hx⟩, hx'⟩, rfl⟩
      refine ⟨hx, fun v => ?_⟩
      have h := hx' (v.toOrderHom 0)
      rw [← SimplexCategory.eq_const_of_zero v] at h
      exact h
    let T : ((ihom (NDelta.over.{u} I)).obj D).Subcomplex :=
      overHom t r ⊓ fullSubcomplex _ {x | R ((homVertexEquiv _ D).symm x)}
    have h₂ : T ≤ overHom t r := inf_le_left
    have h₃ : Subcomplex.range (Subcomplex.homOfLE h₂) ≤ (overHom t r : SSet.{u}).fullSubcomplex_o
        fun x => R ((homVertexEquiv _ D).symm x.1) := by
      rintro Δ _ ⟨x, rfl⟩ i
      exact x.2.2 (SimplexCategory.const ⦋0⦌ Δ.unop i)
    exact ⟨⟨Subcomplex.lift _ h₁, Subcomplex.lift _ h₃,
      SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl,
      SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl⟩, Subcomplex.lift_ι _ h₁⟩
  obtain ⟨i, hi⟩ := key q (Q I)
  obtain ⟨j, hj⟩ := key p (P I)
  have := quasicategory_of_innerFibration_nDelta p
  have := quasicategory_of_innerFibration_nDelta q
  have hPQ : ∀ a : (overHom t q : SSet.{u}) _⦋0⦌, Q I ((homVertexEquiv _ E).symm a.1) →
      P I ((homVertexEquiv _ C).symm ((overHomMap t f hbase).app _ a).1) := fun a ha => by
    obtain ⟨M, hM, rfl⟩ := exists_overVertex_eq a
    rw [overHomMap_overVertex]
    simp only [overVertex, Equiv.symm_apply_apply] at ha ⊢
    exact hQP I M hM ha
  have hE := SSet.isCategoricalEquivalence_fullPartMap
    (P := fun a : (overHom t q : SSet.{u}) _⦋0⦌ => Q I ((homVertexEquiv _ E).symm a.1))
    (Q := fun b : (overHom t p : SSet.{u}) _⦋0⦌ => P I ((homVertexEquiv _ C).symm b.1))
    (isCategoricalEquivalence_overHomMap t f hbase hf) hPQ fun b hb => by
      obtain ⟨M, hM, rfl⟩ := exists_overVertex_eq b
      simp only [overVertex, Equiv.symm_apply_apply] at hb
      obtain ⟨M', hM', e, hQ', he⟩ := hs M hM hb
      exact ⟨_, e, by simpa only [overVertex, Equiv.symm_apply_apply] using hQ', he⟩
  have hfull : ∀ {D : SSet.{u}} (r : D ⟶ NDelta.{u} n) [InnerFibration r] R,
      Quasicategory ((overHom t r : SSet.{u}).fullSubcomplex_o R : SSet.{u}) :=
    fun {D} r _ R => SSet.quasicategory_fullSubcomplex R
  have := hfull q fun a => Q I ((homVertexEquiv _ E).symm a.1)
  have := hfull p fun b => P I ((homVertexEquiv _ C).symm b.1)
  have hiso : ∀ {X Y : SSet.{u}} [Quasicategory Y] (g : X ≅ Y),
      IsCategoricalEquivalence_o g.hom := fun g =>
    isCategoricalEquivalence_of_rlp (MorphismProperty.of_isIso _ g.hom)
  have : Quasicategory (predAlg q Q I : SSet.{u}) := quasicategory_inf_fullSubcomplex _ _
  have : Quasicategory (predAlg p P I : SSet.{u}) := quasicategory_inf_fullSubcomplex _ _
  have : Quasicategory ((overHom t q ⊓ fullSubcomplex _ {x | Q I ((homVertexEquiv _ E).symm x)} :
      ((ihom (NDelta.over.{u} I)).obj E).Subcomplex) : SSet.{u}) :=
    quasicategory_inf_fullSubcomplex _ _
  have : Quasicategory ((overHom t p ⊓ fullSubcomplex _ {x | P I ((homVertexEquiv _ C).symm x)} :
      ((ihom (NDelta.over.{u} I)).obj C).Subcomplex) : SSet.{u}) :=
    quasicategory_inf_fullSubcomplex _ _
  refine .of_comp_left (hiso i) ?_
  have e : i.hom ≫ Subcomplex.lift _ (range_mapAlg_le f hbase hQP I) =
      fullPartMap (overHomMap t f hbase) hPQ ≫ j.hom := by
    refine (cancel_mono (predAlg p P I).ι).1 ?_
    show _ = (fullPartMap (overHomMap t f hbase) hPQ ≫ j.hom) ≫ _
    refine (congrArg (i.hom ≫ ·)
      (Subcomplex.lift_ι _ (range_mapAlg_le f hbase hQP I))).trans ?_
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hj)).symm
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hi).trans rfl)
  exact e ▸ hE.comp (hiso j)

/-- A categorical equivalence over the base sending the vertices of one kind onto those of the
other up to equivalence gives weak equivalences of the spaces of chains. -/
theorem isWeakEquivalence_predUpleMap_of_essential (hbase : f ≫ p = q)
    (hf : IsCategoricalEquivalence_o f) (hQ : PredStable q Q) (hP : PredStable p P)
    (hQP : ∀ I (M : NDelta.over.{u} I ⟶ E), M ≫ q = NDelta.overProj.{u} I → Q I M →
      P I (M ≫ f))
    (hs : ∀ I (M : NDelta.over.{u} I ⟶ C) (hM : M ≫ p = NDelta.overProj.{u} I), P I M →
      ∃ (M' : NDelta.over.{u} I ⟶ E) (hM' : M' ≫ q = NDelta.overProj.{u} I)
        (e : Edge ((overHomMap (NDelta.overProj.{u} I) f hbase).app _ (overVertex M' hM'))
          (overVertex M hM)), Q I M' ∧ IsEquivalenceEdge_o e)
    (K : (Fin (n + 1) → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((predUpleMap f hQ hP hbase hQP).app K) := by
  have : Quasicategory (predAlg q Q ((initFunctor n).obj K.unop) : SSet.{u}) :=
    quasicategory_inf_fullSubcomplex _ _
  have : Quasicategory (predAlg p P ((initFunctor n).obj K.unop) : SSet.{u}) :=
    quasicategory_inf_fullSubcomplex _ _
  exact isWeakEquivalence_coreMap_of_isCategoricalEquivalence
    ((isCategoricalEquivalence_lift_predAlg hbase hf hQP (hs _)).ihom _)

section Square

variable {C₀ E₀ : SSet.{u}} {p₀ : C₀ ⟶ NDelta.{u} n} {q₀ : E₀ ⟶ NDelta.{u} n}
  [InnerFibration p₀] [InnerFibration q₀]
  {P₀ : ∀ I : Fin n → SimplexCategory, (NDelta.over.{u} I ⟶ C₀) → Prop}
  {a : E₀ ⟶ C₀} (ha : a ≫ p₀ = q₀) (ea : IsCategoricalEquivalence_o a)
  {σ : E₀ ⟶ E} {τ : C₀ ⟶ C} (hσ : σ ≫ q = q₀) (hτ : τ ≫ p = p₀) (w : σ ≫ f = a ≫ τ)
  (hP₀ : ∀ I M, M ≫ p₀ = NDelta.overProj.{u} I → (DeltaAlg.IsComposite p₀ I M ↔ P₀ I M))

include ha ea hσ hτ w hP₀

omit [InnerFibration p] [InnerFibration q] hτ in
/-- Images of composite algebras correspond along a square with categorical equivalences. -/
theorem imagePred_comp (I : Fin n → SimplexCategory) (M : NDelta.over.{u} I ⟶ E)
    (h : ImagePred σ q₀ (DeltaAlg.IsComposite q₀) I M) :
    ImagePred τ p₀ P₀ I (M ≫ f) := by
  subst ha
  obtain ⟨M', hM', hc, rfl⟩ := h
  have hMa : (M' ≫ a) ≫ p₀ = NDelta.overProj.{u} I := (Category.assoc _ _ _).trans hM'
  exact ⟨M' ≫ a, hMa,
    (hP₀ I _ hMa).1 ((DeltaAlg.isComposite_comp_iff_of_isCategoricalEquivalence p₀ a ea I M').1 hc),
    by rw [Category.assoc, Category.assoc, w]⟩

/-- A square with categorical equivalences over the base gives weak equivalences of the spaces
of chains of maps with images of composite algebras as vertices. -/
theorem isWeakEquivalence_predUpleMap_imagePred (hbase : f ≫ p = q)
    (hf : IsCategoricalEquivalence_o f)
    (hQ : PredStable q (ImagePred σ q₀ (DeltaAlg.IsComposite q₀)))
    (hP : PredStable p (ImagePred τ p₀ P₀)) (K : (Fin (n + 1) → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((predUpleMap f hQ hP hbase
      fun I M _ => imagePred_comp ha ea hσ w hP₀ I M).app K) := by
  refine isWeakEquivalence_predUpleMap_of_essential hbase hf hQ hP _ ?_ K
  rintro I _ hM ⟨c, hc, hPc, rfl⟩
  obtain ⟨M', hM', e, hcomp, he⟩ :=
    exists_isComposite_equivalent a ha ea hc ((hP₀ I c hc).2 hPc)
  refine ⟨M' ≫ σ, (Category.assoc _ _ _).trans ((congrArg (M' ≫ ·) hσ).trans hM'),
    (e.map (overHomMap (NDelta.overProj.{u} I) τ hτ)).ofEq (Subtype.ext ?_) (Subtype.ext rfl),
    ⟨M', hM', hcomp, rfl⟩, ?_⟩
  · show homVertexEquiv _ C ((M' ≫ a) ≫ τ) = homVertexEquiv _ C ((M' ≫ σ) ≫ f)
    rw [Category.assoc, Category.assoc, w]
  · exact isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) rfl
      (isEquivalenceEdge_mk'_app (e := e.edge) (isEquivalenceEdge_of_edge_eq (e := e) rfl he)
        (overHomMap (NDelta.overProj.{u} I) τ hτ))

/-- A square with categorical equivalences over the base transfers the Segal conditions of the
spaces of chains of maps with images of composite algebras as vertices. -/
theorem isSegalSpace_predUple_imagePred_iff (hbase : f ≫ p = q)
    (hf : IsCategoricalEquivalence_o f)
    (hQ : PredStable q (ImagePred σ q₀ (DeltaAlg.IsComposite q₀)))
    (hP : PredStable p (ImagePred τ p₀ P₀)) (i : Fin (n + 1))
    (K : Fin (n + 1) → SimplexCategory) :
    IsSegalSpace ((predUple hQ).slice i K) ↔ IsSegalSpace ((predUple hP).slice i K) :=
  isSegalSpace_iff_of_levelwise
    (Functor.whiskerLeft (sliceFunctor i K).op (predUpleMap f hQ hP hbase
      fun I M _ => imagePred_comp ha ea hσ w hP₀ I M))
    (fun _ => kanComplex_predUple_obj hQ _) (fun _ => kanComplex_predUple_obj hP _)
    fun _ => isWeakEquivalence_predUpleMap_imagePred ha ea hσ hτ w hP₀ hbase hf hQ hP _

end Square

end HigherCat.Bridge
