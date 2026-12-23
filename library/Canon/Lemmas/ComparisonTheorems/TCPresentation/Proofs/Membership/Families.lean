/-
Families of chains of maps between algebras as points of a Γ-object of composite algebras.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Membership.CompositeValues
import Canon.Lemmas.ComparisonTheorems.TCPresentation.StrongArrows.AmbientPoints

/-!
# Points of a `Γ`-object of composite algebras from families

A map of three variables to a row, over the category of pointed finite sets, whose edges in the
direction of the pointed finite sets are coCartesian is a chain of maps into a power of the row.  It
is a point of the `Γ`-object of composite algebras if the values at the ends of these maps, at the
maps `⟨m⟩ ⟶ ⟨1⟩` of Segal, are composite algebras.

## Main results

* `ComparisonTheorems.TCPresentation.exists_isComposite_of_family`
* `ComparisonTheorems.TCPresentation.exists_point_of_family`
* `ComparisonTheorems.TCPresentation.eq_ambientPoint`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite Limits
open CartesianMonoidalCategory (fst snd lift)
open InfinityCat HigherCat

namespace ComparisonTheorems.TCPresentation

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}} {n : ℕ} {I : Fin n → SimplexCategory}

/-- At a map to `⟨1⟩` the projection of a power is the cut map. -/
theorem lift_const_gammaVertex_comp {m : SegalGamma}
    (f : FinPtd.ofGamma.{u}.obj m ⟶ FinPtd.ofGamma.{u}.obj (1 : ℕ)) :
    lift (SSet.const (gammaVertex f)) (𝟙 _) ≫ gammaBase.{u} n m = NDelta.cut.{u} n := by
  have h := lift_const_comp_nerveProd (B := (DeltaN.{u} n)ᵒᵖ) (Under.mk f)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans ?_)
  exact congrArg (fun F => nerveMap (DeltaN.cut.{u} n ⋙ F)) FinPtd.sectR_comp_smash

/-- A family over the base whose edges in the direction of the pointed finite sets are coCartesian
is a map into the power, and it is a composite algebra if its values at the maps `⟨m⟩ ⟶ ⟨1⟩` of
Segal are composite algebras. -/
theorem exists_isComposite_of_family (hq : InfinityCat.IsSymmetricMonoidal q)
    (hgood : ∀ (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
      IsDeltaOfSymmetric q r → HasGoodRelativeTensorProducts r) (hn : 1 ≤ n) {C : SSet.{u}}
    {t : C ⟶ V} {p : C ⟶ NDelta.{u} n} (sq : IsPullback t p q (NDelta.cut.{u} n)) {m : ℕ}
    {w : gammaUnder.{u}.obj (op (m : SegalGamma)) ⊗ NDelta.over.{u} I ⟶ V}
    (hw : w ≫ q = _ ◁ NDelta.overProj.{u} I ≫ gammaBase.{u} n (m : ℕ))
    (hΓ : ∀ (x : (NDelta.over.{u} I) _⦋0⦌) (e : (gammaUnder.{u}.obj (op (m : SegalGamma))) _⦋1⦌),
      IsCoCartesianEdge q (w.app _ (e, (NDelta.over.{u} I).σ 0 x)))
    (h : ∀ (β : Fin m) (M : NDelta.over.{u} I ⟶ C), M ≫ p = NDelta.overProj.{u} I →
      M ≫ t = lift (SSet.const (gammaVertex (FinPtd.ofGamma.{u}.map
        (SegalGamma.segalMorphism m β)))) (𝟙 _) ≫ w → DeltaAlg.IsComposite p I M) :
    ∃ c : NDelta.over.{u} I ⟶ (deltaPower q n (m : ℕ) : SSet.{u}),
      DeltaAlg.IsComposite (deltaPower.proj q n (m : ℕ)) I c ∧
        MonoidalClosed.uncurry (c ≫ (deltaPower q n (m : ℕ)).ι ≫ fst _ _) = w := by
  let X := lift (MonoidalClosed.curry w) (NDelta.overProj.{u} I)
  have hX : Subcomplex.range X ≤ deltaPower q n (m : ℕ) := by
    refine le_inf ?_ ?_
    · have e : X ≫ fst _ _ ≫ (ihom _).map q =
          X ≫ snd _ _ ≫ MonoidalClosed.curry (gammaBase.{u} n (m : ℕ)) := by
        rw [CartesianMonoidalCategory.lift_fst_assoc, CartesianMonoidalCategory.lift_snd_assoc,
          ← MonoidalClosed.curry_natural_right, hw, MonoidalClosed.curry_natural_left]
      rintro Δ _ ⟨x, rfl⟩
      exact congrArg (fun φ => φ.app Δ x) e
    · have e := range_le_fullSubcomplex (P := {x | ∀ e : (gammaUnder.{u}.obj (op (m : ℕ))) _⦋1⦌,
        IsCoCartesianEdge q (((homVertexEquiv _ V).symm x).app _ e)}) (X ≫ fst _ _) fun x e => by
        rw [StrongArrows.homVertexEquiv_symm_app_eq, CartesianMonoidalCategory.lift_fst,
          MonoidalClosed.uncurry_curry]
        have hx : (SSet.const x : gammaUnder.{u}.obj (op (m : ℕ)) ⟶ _).app _ e =
            (NDelta.over.{u} I).σ 0 x :=
          congrArg (fun f : ⦋1⦌ ⟶ ⦋0⦌ => (NDelta.over.{u} I).map f.op x)
            (SimplexCategory.isTerminalZero.hom_ext _ _)
        exact (congrArg (fun y => IsCoCartesianEdge q (w.app _ (e, y))) hx).mpr (hΓ x e)
      rintro Δ _ ⟨x, rfl⟩
      exact e _ ⟨x, rfl⟩
  let c : NDelta.over.{u} I ⟶ (deltaPower q n (m : ℕ) : SSet.{u}) := Subcomplex.lift X hX
  have hc : c ≫ (deltaPower q n (m : ℕ)).ι ≫ fst _ _ = MonoidalClosed.curry w := by
    rw [← Category.assoc, Subcomplex.lift_ι, CartesianMonoidalCategory.lift_fst]
  have hc' : c ≫ deltaPower.proj q n (m : ℕ) = NDelta.overProj.{u} I := by
    rw [deltaPower.proj, ← Category.assoc, Subcomplex.lift_ι, CartesianMonoidalCategory.lift_snd]
  have hwc : MonoidalClosed.uncurry (c ≫ (deltaPower q n (m : ℕ)).ι ≫ fst _ _) = w := by
    rw [hc, MonoidalClosed.uncurry_curry]
  let f (β : Fin m) := FinPtd.ofGamma.{u}.map (SegalGamma.segalMorphism m β)
  have hM (β : Fin m) : (lift (SSet.const (gammaVertex (f β))) (𝟙 _) ≫ w) ≫ q =
      NDelta.overProj.{u} I ≫ NDelta.cut.{u} n := by
    rw [Category.assoc, hw, CartesianMonoidalCategory.lift_whiskerLeft_assoc, Category.id_comp,
      ← lift_const_gammaVertex_comp (f β), CartesianMonoidalCategory.comp_lift_assoc,
      SSet.comp_const, Category.comp_id]
  refine ⟨c, isComposite_deltaPower_of_values hq hgood hn sq hc'
    (fun β => sq.lift _ _ (hM β)) (fun β => sq.lift_snd _ _ _)
    (fun β => (sq.lift_fst _ _ _).trans (congrArg (_ ≫ ·) hwc.symm))
    fun β => h β _ (sq.lift_snd _ _ _) (sq.lift_fst _ _ _), hwc⟩

open StrongArrows

variable {a : ℕ} {𝒱 : (Fin a → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
  {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}} {Y : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + a)}
  {ι : Y ⟶ rowsAmbient 𝒱 n} {K : Fin (n + 1 + a) → SimplexCategory}

/-- A family of chains of maps in a row is a point of the `Γ`-object of composite algebras if it is
constant over the pointed finite sets and its values at the vertices are composite algebras of the
row at `(0, …, 0)`. -/
theorem exists_point_of_family (hι : IsAlgRowsEmbedding π ι)
    (hq : InfinityCat.IsSymmetricMonoidal (π.app (op (zeroIndex a))))
    (hgood : ∀ (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
      IsDeltaOfSymmetric (π.app (op (zeroIndex a))) r → HasGoodRelativeTensorProducts r)
    (hn : 1 ≤ n) {C : SSet.{u}} {t : C ⟶ 𝒱.obj (op (zeroIndex a))} {p : C ⟶ NDelta.{u} n}
    (sq : IsPullback t p (π.app (op (zeroIndex a))) (NDelta.cut.{u} n)) {m : ℕ}
    {F : gammaUnder.{u}.obj (op (m : SegalGamma)) ⊗
        NDelta.over.{u} ((initFunctor n).obj ((takeFunctor (n + 1) a).obj K)) ⟶
      (ihom (stdSimplex.{u}.obj ((takeFunctor (n + 1) a).obj K (Fin.last n)))).obj
        (𝒱.obj (op ((dropFunctor (n + 1) a).obj K)))}
    (hF : F ≫ (ihom _).map (π.app _) = (_ ◁ NDelta.overProj.{u} _ ≫ gammaBase.{u} n (m : ℕ)) ≫
      MonoidalClosed.curry (snd _ _))
    (h : ∀ v, ∃ w : gammaUnder.{u}.obj (op (m : SegalGamma)) ⊗ NDelta.over.{u} _ ⟶
        𝒱.obj (op (zeroIndex a)), F ≫ evalVertex _ v = w ≫ 𝒱.map (toZero _).op ∧
      w ≫ π.app _ = _ ◁ NDelta.overProj.{u} _ ≫ gammaBase.{u} n (m : ℕ) ∧
      (∀ (x : (NDelta.over.{u} _) _⦋0⦌) (e : (gammaUnder.{u}.obj (op (m : SegalGamma))) _⦋1⦌),
        IsCoCartesianEdge (π.app (op (zeroIndex a))) (w.app _ (e, (NDelta.over.{u} _).σ 0 x))) ∧
      ∀ (β : Fin m) (M : NDelta.over.{u} _ ⟶ C), M ≫ p = NDelta.overProj.{u} _ →
        M ≫ t = lift (SSet.const (gammaVertex (FinPtd.ofGamma.{u}.map
          (SegalGamma.segalMorphism m β)))) (𝟙 _) ≫ w → DeltaAlg.IsComposite p _ M) :
    ∃ y, family (chainMap (((ι.app (m : ℕ)).app (op K)).app _ y)) = F := by
  have hr : Subcomplex.range F ≤ strongArrows π _ _ := by
    refine le_inf ?_ (le_iInf fun v => ?_)
    · rintro Δ _ ⟨x, rfl⟩
      exact ⟨_, (congrArg (fun φ => φ.app Δ x) hF).symm⟩
    · obtain ⟨w, hw, -⟩ := h v
      rintro Δ _ ⟨x, rfl⟩
      exact ⟨_, (congrArg (fun φ => φ.app Δ x) hw).symm⟩
  obtain ⟨y, -, hy⟩ := (bijOn_family hι (m : ℕ) K).2.2
    ⟨Subcomplex.lift F hr, Subcomplex.lift_ι _ _, fun v => by
      obtain ⟨w, hw, hb, hΓ, h⟩ := h v
      obtain ⟨c, hc, hcw⟩ := exists_isComposite_of_family hq hgood hn sq hb hΓ h
      refine ⟨c, hc, hw.trans ?_⟩
      rw [← hcw, ← MonoidalClosed.uncurry_natural_right]
      simp only [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst]⟩
  exact ⟨y, hy⟩

/-- A point of the `Γ`-object of composite algebras is determined by its family of algebras. -/
theorem eq_ambientPoint (hι : IsAlgRowsEmbedding π ι) {k : SegalGamma}
    {y : ((Y.obj k).obj (op K)) _⦋0⦌}
    {w : stdSimplex.{u}.obj ((takeFunctor (n + 1) a).obj K (Fin.last n)) ⊗
      (gammaUnder.{u}.obj (op k) ⊗
        NDelta.over.{u} ((initFunctor n).obj ((takeFunctor (n + 1) a).obj K))) ⟶
      𝒱.obj (op ((dropFunctor (n + 1) a).obj K))}
    (h : family (chainMap (((ι.app k).app (op K)).app _ y)) = MonoidalClosed.curry w) :
    ((ι.app k).app (op K)).app _ y = ambientPoint w := by
  obtain ⟨G, hG⟩ := (exists_cell_iff hι _).1 ⟨y, rfl⟩
  refine (Equiv.eq_symm_apply chainMap).2 ?_
  rw [← h, ← hG]
  exact (ofFamily_family _ _ (uncurry_comp_powerMaps rowAlg_le G)).symm

end ComparisonTheorems.TCPresentation
