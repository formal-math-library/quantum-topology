import Canon.Lemmas.Checks.Proofs.MoritaMappingSpaces.Bimodules.Arrows
import Canon.Lemmas.Checks.Proofs.MoritaMappingSpaces.Bimodules.CoCartesianEdges
import Canon.Lemmas.Checks.Proofs.MoritaMappingSpaces.Bimodules.KanFamilies
import Canon.Lemmas.Checks.Proofs.MoritaMappingSpaces.ShortShapes
import Canon.Lemmas.HigherCat.Proofs.IteratedAlgebra.Basic
import Canon.Lemmas.HigherCat.Proofs.MoritaPresentation
import Canon.Lemmas.InfinityCat.KanExtension.PairCones
import Canon.Lemmas.InfinityCat.ModuleCategory.EquivalentModules
import Canon.Lemmas.PointedMorita.Proofs.CompositeExtension

/-!
# Composite algebras in the bimodules

An algebra of shape `I'` in the bimodules between two algebras is composite exactly when it is
composite as an algebra of shape `([1], I')`.

## Main results

* `Checks.MoritaMapping.isDeltaAlg_proj_iff`
* `Checks.MoritaMapping.isComposite_proj_iff`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open HigherCat HigherCat.Bridge InfinityCat
open InfinityCat.KanExtension (cone)

noncomputable section

namespace Checks.MoritaMapping

variable {m : ℕ} {C : SSet.{u}} {p : C ⟶ NDelta.{u} (m + 1)} (k : Fin (m + 1) → SimplexCategory)

/-- A map of two variables as a map on the objects over the longer shape, at an object over the
interval. -/
theorem sectR_comp_overCons (ζ : interval.{u} _⦋0⦌)
    (N : NDelta.over.{u} (levelShape ⦋1⦌ k) ⟶ C) :
    nerveMap (Prod.sectR (ζ.obj 0) _) ≫ nerveMap (DeltaN.overCons.{u} (levelShape ⦋1⦌ k)) ≫ N =
      lift (SSet.const ζ) (𝟙 _) ≫ arrowPair.{u} k ≫ N := by
  have h : nerveMap (Prod.sectR (ζ.obj 0) _) ≫ nerveMap (DeltaN.overCons.{u} (levelShape ⦋1⦌ k)) =
      lift (SSet.const ζ) (𝟙 _) ≫ arrowPair.{u} k := by
    obtain ⟨a, rfl⟩ : ∃ a, ComposableArrows.mk₀ a = ζ := ⟨_, ComposableArrows.ext₀ rfl⟩
    rfl
  exact congrArg (· ≫ N) h

/-- Objects over the longer shape are pairs. -/
theorem exists_overCons_eq (b : (Over (DeltaN.of.{u} (levelShape ⦋1⦌ k)))ᵒᵖ) :
    ∃ (ζ : interval.{u} _⦋0⦌) (c : (Over (DeltaN.of.{u} ((initFunctor m).obj k)))ᵒᵖ),
      (DeltaN.overCons.{u} _).obj (ζ.obj 0, c) = b := by
  obtain ⟨⟨a, c⟩, h⟩ := (DeltaN.bijective_overCons_obj.{u} (levelShape ⦋1⦌ k)).2 b
  exact ⟨ComposableArrows.mk₀ a, c, h⟩

/-- A pair is cellular over the longer shape when its second component is cellular. -/
theorem cellular_overCons_iff (z) : (DeltaN.cellular.{u} (levelShape ⦋1⦌ k)).op
    ((DeltaN.overCons.{u} (levelShape ⦋1⦌ k)).obj z) ↔
      (DeltaN.cellular.{u} ((initFunctor m).obj k)).op z.2 :=
  (DeltaN.cellular_overCons_iff _ z).trans (and_iff_right fun _ => DeltaN.isCellularMap_one _)

/-- Left Kan extensions on the objects over the longer shape are left Kan extensions at every object
over the interval. -/
theorem isColimitOver_arrows_iff [InnerFibration p] (N : NDelta.over.{u} (levelShape ⦋1⦌ k) ⟶ C)
    (ζ : interval.{u} _⦋0⦌) (b : (Over (DeltaN.of.{u} ((initFunctor m).obj k)))ᵒᵖ) :
    NerveCone.IsColimitOver p (nerveMap (cone (DeltaN.cellular _).op
        (ComposableArrows.mk₀ ((DeltaN.overCons.{u} _).obj (ζ.obj 0, b)))) ≫ N) ↔
      NerveCone.IsColimitOver p (nerveMap (cone (DeltaN.cellular _).op (ComposableArrows.mk₀ b)) ≫
        lift (SSet.const ζ) (𝟙 _) ≫ arrowPair.{u} k ≫ N) := by
  have : Quasicategory (NDelta.{u} (m + 1)) := inferInstanceAs (Quasicategory (nerve _))
  rw [← KanExtension.isColimitOver_cone_comp_iff _ (DeltaN.bijective_overCons_obj.{u} _),
    funext fun z => propext (cellular_overCons_iff k z), ← sectR_comp_overCons]
  exact KanExtension.isColimitOver_cone_prod_iff _ _ _ _

/-- Maps of two variables that agree on the cellular objects, as maps on the objects over the longer
shape that agree on the cellular ones. -/
theorem cellular_comp_eq_iff {N N' : NDelta.over.{u} (levelShape ⦋1⦌ k) ⟶ C} :
    nerveMap (ObjectProperty.ι (DeltaN.cellular.{u} (levelShape ⦋1⦌ k)).op) ≫ N =
        nerveMap (ObjectProperty.ι _) ≫ N' ↔
      interval.{u} ◁ nerveMap (ObjectProperty.ι (DeltaN.cellular.{u} ((initFunctor m).obj k)).op) ≫
          arrowPair.{u} k ≫ N =
        interval.{u} ◁ nerveMap (ObjectProperty.ι _) ≫ arrowPair.{u} k ≫ N' := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · ext d x
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h d) (ObjectProperty.lift _
      ((arrowPair.{u} k).app d (x.1, (nerveMap (ObjectProperty.ι _)).app d x.2))
        fun i => (cellular_overCons_iff k _).2 (x.2.obj i).property)
  · ext d x
    obtain ⟨y, hy⟩ := ((isIso_iff_bijective ((arrowPair.{u} k).app d)).1 inferInstance).2
      ((nerveMap (ObjectProperty.ι _)).app d x)
    have hc (i) : (DeltaN.cellular.{u} ((initFunctor m).obj k)).op (y.2.obj i) :=
      (cellular_overCons_iff k (y.1.obj i, y.2.obj i)).1
        ((congrArg (DeltaN.cellular.{u} _).op (Functor.congr_obj hy i)).mpr (x.obj i).property)
    let z : (interval.{u} ⊗
        nerve (DeltaN.cellular.{u} ((initFunctor m).obj k)).op.FullSubcategory).obj d :=
      (y.1, ObjectProperty.lift _ y.2 hc)
    have hz : (interval.{u} ◁ nerveMap (ObjectProperty.ι _)).app d z = y := rfl
    have h' := ConcreteCategory.congr_hom (NatTrans.congr_app h d) z
    simp only [NatTrans.comp_app_apply, hz, hy] at h'
    exact h'

/-- The value of a map of two variables at a pair of edges is coCartesian if its values at each of
them, with one of the variables fixed, are. -/
theorem isCoCartesianEdge_app_of_edges (hp : InnerFibration p) {S T : SSet.{u}} (G : S ⊗ T ⟶ C)
    (s : S _⦋1⦌) (t : T _⦋1⦌) (hs : IsCoCartesianEdge p (G.app _ (s, T.σ 0 (T.δ 1 t))))
    (ht : IsCoCartesianEdge p (G.app _ (S.σ 0 (S.δ 0 s), t))) :
    IsCoCartesianEdge p (G.app _ (s, t)) := by
  let x : (S ⊗ T) _⦋2⦌ := (S.σ 1 s, T.σ 0 t)
  have h₂ : (S ⊗ T).δ 2 x = (s, T.σ 0 (T.δ 1 t)) := Prod.ext (δ_comp_σ_succ_apply (S := S) 1 s)
    (δ_comp_σ_of_gt_apply (S := T) (i := (1 : Fin 2)) (j := 0) (by decide) t)
  have h₁ : (S ⊗ T).δ 1 x = (s, t) :=
    Prod.ext (δ_comp_σ_self_apply (S := S) 1 s) (δ_comp_σ_succ_apply (S := T) 0 t)
  have h₀ : (S ⊗ T).δ 0 x = (S.σ 0 (S.δ 0 s), t) :=
    Prod.ext (δ_comp_σ_of_le_apply (S := S) (i := (0 : Fin 2)) (j := 0) (by decide) s)
      (δ_comp_σ_self_apply (S := T) 0 t)
  have h := IsCoCartesianEdge.comp_triangle hp (G.app _ x)
  rw [← δ_naturality_apply, ← δ_naturality_apply, ← δ_naturality_apply, h₀, h₁, h₂] at h
  exact h hs ht

/-- An edge over a pair is inert exactly when both coordinates are. -/
theorem isInertEdge_arrowPair_iff
    (x : (interval.{u} ⊗ NDelta.over.{u} ((initFunctor m).obj k)) _⦋1⦌) :
    NDelta.IsInertEdge
        ((NDelta.overProj.{u} (levelShape ⦋1⦌ k)).app _ ((arrowPair.{u} k).app _ x)) ↔
      NDelta.IsInertEdge ((NDelta.overProj.{u} fun _ : Fin 1 => ⦋1⦌).app _ x.1) ∧
        NDelta.IsInertEdge ((NDelta.overProj.{u} ((initFunctor m).obj k)).app _ x.2) :=
  Fin.forall_fin_succ.trans (and_congr ⟨fun h j => by
    obtain rfl : j = 0 := Subsingleton.elim _ _
    exact h, fun h => h 0⟩ Iff.rfl)

/-- The algebras on the objects over a shape. -/
theorem isDeltaAlg_overProj_iff {n : ℕ} {q : C ⟶ NDelta.{u} n} {I : Fin n → SimplexCategory}
    {M : NDelta.over.{u} I ⟶ C} : IsDeltaAlg (NDelta.overProj.{u} I) q M ↔
      M ≫ q = NDelta.overProj.{u} I ∧ ∀ e, NDelta.IsInertEdge ((NDelta.overProj.{u} I).app _ e) →
        IsCoCartesianEdge q (M.app _ e) := by
  refine and_congr_right fun _ => forall_congr' fun e => ?_
  obtain ⟨x, y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  exact forall_prop_of_true (isCoCartesianEdge_nerveMap_over_forget_op _ f)

variable {k} {A B : NDelta.{u} (m + 1) ⟶ C}

/-- The algebras in the bimodules are the algebras of the longer shape. -/
theorem isDeltaAlg_proj_iff (hp : IsCoCartesianFibration p)
    (hA : IsDeltaAlg (𝟙 (NDelta.{u} (m + 1))) p A) (hB : IsDeltaAlg (𝟙 (NDelta.{u} (m + 1))) p B)
    {M : NDelta.over.{u} ((initFunctor m).obj k) ⟶ (deltaBimodules p A B : SSet.{u})}
    (hM : M ≫ deltaBimodules.proj p A B = NDelta.overProj.{u} _)
    {N : NDelta.over.{u} (levelShape ⦋1⦌ k) ⟶ C} (hN : arrowPair.{u} k ≫ N = family M) :
    IsDeltaAlg (NDelta.overProj.{u} _) (deltaBimodules.proj p A B) M ↔
      IsDeltaAlg (NDelta.overProj.{u} _) p N := by
  have hbase : N ≫ p = NDelta.overProj.{u} _ := by
    rw [← cancel_epi (arrowPair.{u} k), reassoc_of% hN, family_comp, hM, arrowPair_comp_overProj]
  have hval (x) : N.app (op ⦋1⦌) ((arrowPair.{u} k).app _ x) = (family M).app _ x :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hN (op ⦋1⦌)) x
  rw [isDeltaAlg_overProj_iff, isDeltaAlg_overProj_iff, and_iff_right hM, and_iff_right hbase]
  refine ⟨fun h e => ?_, fun h e he => ?_⟩
  · obtain ⟨x, rfl⟩ := (isIso_iff_bijective ((arrowPair.{u} k).app (op ⦋1⦌))).1 inferInstance |>.2 e
    rw [isInertEdge_arrowPair_iff, hval]
    intro hx
    refine isCoCartesianEdge_app_of_edges hp.1 (family M) x.1 x.2
      (isCoCartesianEdge_family M hx.1 ((NDelta.over.{u} _).δ 1 x.2)) ?_
    exact (isCoCartesianEdge_proj_iff hp hA hB (M.app _ x.2) (by
      rw [← NatTrans.comp_app_apply, hM]
      exact hx.2)).1 (h _ hx.2) _
  · refine isCoCartesianEdge_proj_of_values hp hA.1 hB.1 _ fun ζ => ?_
    exact (congrArg (IsCoCartesianEdge p) (hval (interval.{u}.σ 0 ζ, e))).mp (h _
      ((isInertEdge_arrowPair_iff k _).2
        ⟨isInertEdge_degenerate 1 ((NDelta.overProj.{u} _).app _ ζ), he⟩))

/-- An algebra, with no dependence on the map to a shape, is composite of every shape. -/
theorem isComposite_overProj_comp {n : ℕ} {q : C ⟶ NDelta.{u} n} (hq : IsDeltaMonoidal n q)
    (hg : ∀ (k : Fin n) (E : SSet.{u}) (r : E ⟶ NDelta.{u} 1),
      IsUnderlyingMonoidal q k r → HasGoodRelativeTensorProducts r) {A : NDelta.{u} n ⟶ C}
    (hA : IsDeltaAlg (𝟙 (NDelta.{u} n)) q A) (I : Fin n → SimplexCategory) :
    DeltaAlg.IsComposite q I (NDelta.overProj.{u} I ≫ A) := by
  obtain ⟨X, ⟨P⟩⟩ := HigherCat.exists_moritaPresentation hq hg
  have h := FurtherTheory.isComposite_overProj_zero_comp_of_isDeltaAlg hq hg hA
  exact predStable_isComposite P.isAlgEmbedding
    (fun i => SimplexCategory.const (I i) ⦋0⦌ 0 : I ⟶ fun _ => ⦋0⦌) _ h.2.2.1.1 h

variable (hp : IsDeltaMonoidal (m + 1) p) (hr : IsDeltaMonoidal m (deltaBimodules.proj p A B))
  (hA : IsDeltaAlg (𝟙 (NDelta.{u} (m + 1))) p A) (hB : IsDeltaAlg (𝟙 (NDelta.{u} (m + 1))) p B)
  {M : NDelta.over.{u} ((initFunctor m).obj k) ⟶ (deltaBimodules p A B : SSet.{u})}
  (hM : M ≫ deltaBimodules.proj p A B = NDelta.overProj.{u} _)

include hp hr hA hB hM

/-- An algebra of bimodules that is composite as an algebra of the longer shape is composite. -/
theorem isComposite_proj_of_arrows
    (hg : ∀ (k : Fin m) (E : SSet.{u}) (r : E ⟶ NDelta.{u} 1),
      IsUnderlyingMonoidal (deltaBimodules.proj p A B) k r → HasGoodRelativeTensorProducts r)
    {N : NDelta.over.{u} (levelShape ⦋1⦌ k) ⟶ C}
    (hN : arrowPair.{u} k ≫ N = family M) (h : DeltaAlg.IsComposite p _ N) :
    DeltaAlg.IsComposite (deltaBimodules.proj p A B) _ M := by
  have := hp.isCoCartesianFibration.1
  have := hr.isCoCartesianFibration.1
  obtain ⟨M', hM', hc⟩ := DeltaAlg.exists_isComposite hr hg
    (nerveMap (DeltaN.cellular.{u} _).ι.op ≫ M)
    (Checks.OperadicExtension.isDeltaAlg_cellular
      ((isDeltaAlg_proj_iff hp.isCoCartesianFibration hA hB hM hN).2 h.2.2.1))
  have e := areNaturallyEquivalentOver_of_isColimitOver_values (DeltaN.cellular.{u} _).op hA.1 hB.1
    (hM.trans hc.2.2.1.1.symm)
    (congrArg (nerveMap (DeltaN.cellular _).opEquivalence.functor ≫ ·) hM'.symm)
    (fun ζ _ b _ => by
      rw [← hN, ← isColimitOver_arrows_iff]
      exact h.isColimitOver _)
    fun b _ => hc.isColimitOver b
  exact (DeltaAlg.isComposite_iff_of_areNaturallyEquivalent _ _ e.areNaturallyEquivalent).2 hc

/-- A composite algebra of bimodules is composite as an algebra of the longer shape. -/
theorem isComposite_arrows_of_proj
    (hg : ∀ (k : Fin (m + 1)) (E : SSet.{u}) (r : E ⟶ NDelta.{u} 1),
      IsUnderlyingMonoidal p k r → HasGoodRelativeTensorProducts r)
    {N : NDelta.over.{u} (levelShape ⦋1⦌ k) ⟶ C}
    (hN : arrowPair.{u} k ≫ N = family M)
    (h : DeltaAlg.IsComposite (deltaBimodules.proj p A B) _ M) : DeltaAlg.IsComposite p _ N := by
  have := hp.isCoCartesianFibration.1
  have := hr.isCoCartesianFibration.1
  have hAB : ∀ v : Fin 2, IsDeltaAlg (𝟙 (NDelta.{u} (m + 1))) p (![A, B] v) := fun v => by
    fin_cases v
    exacts [hA, hB]
  -- the composite extension of the cellular part, with the given ends
  obtain ⟨N', hN', hc⟩ := DeltaAlg.exists_isComposite hp hg
    (nerveMap (DeltaN.cellular.{u} _).ι.op ≫ N)
    (Checks.OperadicExtension.isDeltaAlg_cellular
      ((isDeltaAlg_proj_iff hp.isCoCartesianFibration hA hB hM hN).1 h.2.2.1))
  have hY := (cellular_comp_eq_iff k).1
    (congrArg (nerveMap (DeltaN.cellular _).opEquivalence.functor ≫ ·) hN')
  rw [hN] at hY
  obtain ⟨F, hF, hFY, hFe, hFζ⟩ := exists_given_ends (Y := (DeltaN.cellular.{u} _).op) hA.1 hB.1
    (NDelta.overProj.{u} _) (arrowPair.{u} k ≫ N')
    (by rw [Category.assoc, hc.2.2.1.1, arrowPair_comp_overProj])
    (fun v => by
      rw [hY, ← whisker_exchange_assoc, endpoint_family, hM, whiskerLeft_comp_assoc])
    fun ζ _ b _ => (isColimitOver_arrows_iff k N' ζ b).1 (hc.isColimitOver _)
  have hcolim (ζ : interval.{u} _⦋0⦌) (b) : NerveCone.IsColimitOver p
      (nerveMap (cone (DeltaN.cellular _).op (ComposableArrows.mk₀ b)) ≫
        lift (SSet.const ζ) (𝟙 _) ≫ F) := by
    by_cases hζ : ζ ∈ intervalEnds.{u}.obj _
    · obtain ⟨v, x, rfl⟩ := mem_intervalEnds_iff.1 hζ
      have hx : lift (SSet.const ((NDelta.endpoint.{u} v).app _ x)) (𝟙 _) ≫ F =
          lift (SSet.const ((NDelta.endpoint.{u} v).app _ x)) (𝟙 _) ≫ arrowPair.{u} k ≫
            NDelta.overProj.{u} _ ≫ ![A, B] v := by
        rw [← SSet.const_comp, ← Category.comp_id (𝟙 (nerve _)), ← lift_whiskerRight,
          Category.comp_id, Category.assoc, Category.assoc, hFe,
          reassoc_of% arrowPair_comp_overProj, intervalBase, ← whisker_exchange_assoc]
        rfl
      rw [hx, ← isColimitOver_arrows_iff]
      exact (isComposite_overProj_comp hp hg (hAB v) _).isColimitOver _
    · let Z := InfinityCat.fullSubcomplex interval.{u} {ζ | ζ ∉ intervalEnds.{u}.obj _}
      have hx : lift (SSet.const ζ) (𝟙 _) ≫ F = lift (SSet.const ζ) (𝟙 _) ≫ arrowPair.{u} k ≫ N' :=
        congrArg (lift (SSet.const (Y := (Z : SSet.{u}))
          ⟨ζ, (vertex_mem_fullSubcomplex_iff _).2 hζ⟩) (𝟙 _) ≫ ·) hFζ
      rw [hx, ← isColimitOver_arrows_iff]
      exact hc.isColimitOver _
  -- it is composite, and a family of bimodules
  obtain ⟨N'', hN''⟩ : ∃ N'', arrowPair.{u} k ≫ N'' = F := ⟨inv (arrowPair.{u} k) ≫ F, by simp⟩
  have hp'' : N'' ≫ p = NDelta.overProj.{u} _ := by
    rw [← cancel_epi (arrowPair.{u} k), arrowPair_comp_overProj, ← hF, ← hN'']
    exact (Category.assoc _ _ _).symm
  have hcolim'' (b) : NerveCone.IsColimitOver p
      (nerveMap (cone (DeltaN.cellular _).op (ComposableArrows.mk₀ b)) ≫ N'') := by
    obtain ⟨ζ, c, rfl⟩ := exists_overCons_eq k b
    rw [isColimitOver_arrows_iff, hN'']
    exact hcolim ζ c
  have e₀ : AreNaturallyEquivalentOver p
      (nerveMap (ObjectProperty.ι (DeltaN.cellular.{u} _).op) ≫ N'')
      (nerveMap (ObjectProperty.ι (DeltaN.cellular.{u} _).op) ≫ N') := by
    rw [(cellular_comp_eq_iff k).2 ((congrArg _ hN'').trans hFY)]
    exact .refl _ _
  have hcF : DeltaAlg.IsComposite p _ N'' := by
    refine (DeltaAlg.isComposite_iff_of_areNaturallyEquivalent _ _
      (KanExtension.areNaturallyEquivalentOver_of_isColimitOver (Y := (DeltaN.cellular.{u} _).op)
        hp.isCoCartesianFibration ?_ (fun b _ => ?_) (fun b _ => hc.isColimitOver b)
          e₀).areNaturallyEquivalent).2 hc
    exacts [hc.2.2.1.1.trans hp''.symm, hcolim'' b]
  obtain ⟨M', hM', hM'p⟩ := exists_family (A := A) (B := B) F (NDelta.overProj.{u} _) hF hFe
    fun e t he => by
      have h := (isDeltaAlg_overProj_iff.1 hcF.2.2.1).2
        ((arrowPair.{u} k).app _ (e, (NDelta.over.{u} _).σ 0 t)) ((isInertEdge_arrowPair_iff k _).2
          ⟨he, isInertEdge_degenerate m ((NDelta.overProj.{u} _).app _ t)⟩)
      rw [← hN'']
      exact h
  have e := areNaturallyEquivalentOver_of_isColimitOver_values (DeltaN.cellular.{u} _).op hA.1 hB.1
    (hM'p.trans hM.symm)
    (hom_deltaBimodules_ext (by rw [family_precomp, family_precomp, hM', hFY, hY])
      (by rw [Category.assoc, Category.assoc, hM'p, hM]))
    (fun ζ _ b _ => by
      rw [hM']
      exact hcolim ζ b)
    fun b _ => h.isColimitOver b
  have e' := ((e.areNaturallyEquivalent.comp_right
    ((deltaBimodules p A B).ι ≫ fst _ _)).uncurry).comp_left (inv (arrowPair.{u} k))
  refine (DeltaAlg.isComposite_iff_of_areNaturallyEquivalent _ _ ?_).1 hcF
  rw [← (IsIso.inv_comp_eq _).2 hN.symm, ← (IsIso.inv_comp_eq _).2 hN''.symm, ← hM']
  exact e'

/-- **The composite algebras in the bimodules** between two algebras are the composite algebras of
the longer shape. -/
theorem isComposite_proj_iff
    (hg : ∀ (k : Fin (m + 1)) (E : SSet.{u}) (r : E ⟶ NDelta.{u} 1),
      IsUnderlyingMonoidal p k r → HasGoodRelativeTensorProducts r)
    (hgr : ∀ (k : Fin m) (E : SSet.{u}) (r : E ⟶ NDelta.{u} 1),
      IsUnderlyingMonoidal (deltaBimodules.proj p A B) k r → HasGoodRelativeTensorProducts r) :
    DeltaAlg.IsComposite (deltaBimodules.proj p A B) _ M ↔
      DeltaAlg.IsComposite p _ (inv (arrowPair.{u} k) ≫ family M) :=
  ⟨isComposite_arrows_of_proj hp hr hA hB hM hg (IsIso.hom_inv_id_assoc _ _),
    isComposite_proj_of_arrows hp hr hA hB hM hgr (IsIso.hom_inv_id_assoc _ _)⟩

end Checks.MoritaMapping

end
