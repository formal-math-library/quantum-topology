import Canon.Bridge.Proofs.HigherBord.ChiralFieldTheory.GammaSpan
import Canon.Bridge.Proofs.InfinityCat.Powers.SymmetricDirections
import Canon.Lemmas.HigherCat.AlgGammaUnique
import Canon.Lemmas.HigherCat.UnderlyingSegalIdempotent
import Canon.Bridge.Proofs.HigherCat.Duals.Reflect

/-!
# Adjoints of composite algebras and the Morita diagram of the rectification

Let `q` be a symmetric monoidal infinity-category with good relative tensor products.  Its
rectification has good relative tensor products in every dimension `n`, and for `n ≥ 1` every
`Γ`-object of composite algebras of `q` is joined to the Morita diagram of the rectification by a
natural span of levelwise weak equivalences.  So the two have duals for objects and adjoints for
cells of their underlying fold Segal spaces up to paths simultaneously.

## Main results

* `HigherCat.Bridge.hasGoodEnRelativeTensorProducts_symmetricMonoidal`
* `HigherCat.Bridge.exists_moritaGamma_span`
* `HigherCat.Bridge.admitsAdjointCells_underlyingSegal_iff_moritaGamma`
* `HigherCat.Bridge.admitsAdjointCells_deloopingSpace_iff_moritaGamma`
-/

universe u

open CategoryTheory Simplicial Opposite Limits InfinityCat
open Canon (MultiSimplex HasGoodEnRelativeTensorProducts)
open InfinityCat.Rectification
open scoped SSet.modelCategoryQuillen

namespace Canon.SymmetricMonoidalQuasicategory

variable (S : Canon.SymmetricMonoidalQuasicategory.{u}) {n : ℕ}
  (hgood : HasGoodEnRelativeTensorProducts (S.underlyingEn n))

include hgood

/-- With good relative tensor products in the underlying `E_n`-monoidal quasicategory, the
diagrams of grids are `E_n`-monoidal with bar colimits in every direction. -/
theorem exists_enMonoidal_gridDiagram_of_good (m : Canon.SegalGamma) :
    ∃ E : Canon.EnMonoidalQuasicategory.{u} n, E.diagram = (S.gridDiagram n).obj m ∧
      ∀ j, HasBarColimits ((MultiSimplex.lineThrough j).op ⋙ E.diagram) := by
  have hF : ∀ a k, SSet.Quasicategory (((S.gridDiagram n).obj a).obj k) :=
    fun _ _ => S.isQuasicategory _
  obtain ⟨E, hE⟩ := exists_enMonoidal_of_segal (fun β : Fin m.card => SegalGamma.proj m.card β)
    hF (S.segal_gridDiagram m.card) (S.underlyingEn n) rfl
  refine ⟨E, hE, fun j => ?_⟩
  rw [hE]
  exact hasBarColimits_of_isCategoricalEquivalence_pi (ι := Fin m.card)
    (F := (MultiSimplex.lineThrough j).op ⋙ (S.gridDiagram n).obj m)
    (G := fun _ => (MultiSimplex.lineThrough j).op ⋙ (S.gridDiagram n).obj (SegalGamma.mk 1))
    (fun _ _ => hF _ _)
    (fun β => Functor.whiskerLeft _ ((S.gridDiagram n).map (SegalGamma.proj m.card β)))
    (fun _ => hF _ _) (fun _ => S.segal_gridDiagram m.card _)
    fun _ => hgood j

/-- With good relative tensor products in the underlying `E_n`-monoidal quasicategory, the
composite algebras of the relative nerves of the grids are the stably composite sections. -/
theorem isComposite_gridDiagram_iff_of_good (hn : 1 ≤ n) (m : Canon.SegalGamma)
    (I : Fin n → SimplexCategory)
    (M : NDelta.over.{u} I ⟶ relativeNerve ((S.gridDiagram n).obj m))
    (hM : M ≫ HigherCat.Bridge.diagramBase ((S.gridDiagram n).obj m) =
      NDelta.overProj.{u} I) :
    DeltaAlg.IsComposite (HigherCat.Bridge.diagramBase ((S.gridDiagram n).obj m)) I M ↔
      HigherCat.Bridge.IsStableAlg ((S.gridDiagram n).obj m) I M := by
  obtain ⟨E, hE, hbar⟩ := S.exists_enMonoidal_gridDiagram_of_good hgood m
  revert M
  rw [← hE]
  have := isDeltaMonoidal_diagramBase E
  exact HigherCat.Bridge.isComposite_iff_isStableAlg hn E
    (fun j _ _ hr => hasGoodRelativeTensorProducts_iff_hasBarColimits E j hr) hbar I

end Canon.SymmetricMonoidalQuasicategory

namespace HigherCat.Bridge

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}} (hq : InfinityCat.IsSymmetricMonoidal q)
  (hgood : ∀ (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
    IsDeltaOfSymmetric q r → HasGoodRelativeTensorProducts r) {n : ℕ}

include hgood

/-- The rectification of a symmetric monoidal infinity-category with good relative tensor
products has good relative tensor products in every dimension. -/
theorem hasGoodEnRelativeTensorProducts_symmetricMonoidal :
    HasGoodEnRelativeTensorProducts ((symmetricMonoidal hq).underlyingEn n) := by
  let S := symmetricMonoidal hq
  have hpq : IsDeltaOfSymmetric q (pullback.snd q (NDelta.cut.{u} n)) :=
    ⟨_, IsPullback.of_hasPullback _ _⟩
  have hbar := hasBarColimits_gammaDiagrams_one hq
    (fun m => isCategoricalEquivalence_gammaToRelative hq.isCoCartesianFibration n m) hpq
    fun k D r hr => hgood D r (hpq.of_isUnderlyingMonoidal hr)
  exact fun i => (Canon.hasBarColimits_iff_of_isCategoricalEquivalence
    (F := (MultiSimplex.lineThrough i).op ⋙ (S.underlyingEn n).diagram)
    (G := (MultiSimplex.lineThrough i).op ⋙ (gammaDiagrams q n).obj (1 : ℕ))
    (fun _ => S.isQuasicategory _)
    (fun _ => quasicategory_gammaDiagrams hq (1 : ℕ) _)
    (Functor.whiskerLeft _ ((gammaDiagramsIso hq n).app (1 : ℕ)).hom)
    fun k => SSet.isCategoricalEquivalence_of_rlp (MorphismProperty.of_isIso _
      ((((gammaDiagramsIso hq n).app (1 : ℕ)).app _).hom))).2 (hbar i)

variable (hn : 1 ≤ n) {Y : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)}
  (hY : IsAlgGamma q n Y)

include hn hY

/-- Every `Γ`-object of composite algebras of `q` is joined to the Morita diagram of the
rectification by a natural span of levelwise weak equivalences between Kan complexes. -/
theorem exists_moritaGamma_span :
    ∃ (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)) (θ₁ : A ⟶ Y)
      (θ₂ : A ⟶ ofGammaSpace ((symmetricMonoidal hq).moritaGamma n)),
      (∀ m K, SSet.KanComplex ((A.obj m).obj K)) ∧
      (∀ m K, SSet.KanComplex ((Y.obj m).obj K)) ∧
      (∀ m K, SSet.KanComplex
        (((ofGammaSpace ((symmetricMonoidal hq).moritaGamma n)).obj m).obj K)) ∧
      (∀ m K, IsWeakEquivalence ((θ₁.app m).app K)) ∧
      ∀ m K, IsWeakEquivalence ((θ₂.app m).app K) := by
  let S := symmetricMonoidal hq
  have hS := hasGoodEnRelativeTensorProducts_symmetricMonoidal hq hgood (n := n)
  let γ := diagramFamilyIso (HigherBord.gridDiagramIso hq n)
  let φ := Functor.whiskerLeft fromCanonGamma (gammaToPower q n)
  let ψ : fromCanonGamma ⋙ gammaSections q n ⟶ diagramFamily (S.gridDiagram n) :=
    Functor.whiskerLeft fromCanonGamma (gammaToRelative q n) ≫ γ.hom
  let π : ∀ m, (fromCanonGamma ⋙ deltaPowerFunctor q n).obj m ⟶ NDelta.{u} n :=
    fun m => deltaPower.proj q n (fromCanonGamma.obj m)
  have hπ : ∀ {m k : Canon.SegalGamma} (f : m ⟶ k),
      (fromCanonGamma ⋙ deltaPowerFunctor q n).map f ≫ π k = π m :=
    fun f => deltaPowerMap_proj q n _
  have hψb : ∀ m, ψ.app m ≫ diagramBase ((S.gridDiagram n).obj m) =
      gammaSections.proj q n (fromCanonGamma.obj m) := fun m =>
    (congrArg (· ≫ diagramBase ((S.gridDiagram n).obj m))
      (NatTrans.comp_app (Functor.whiskerLeft fromCanonGamma (gammaToRelative q n)) γ.hom m)).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (diagramFamilyIso_hom_app_diagramBase (HigherBord.gridDiagramIso hq n) m)).trans
      (gammaToRelative_diagramBase q n (fromCanonGamma.obj m))))
  have : ∀ m, SSet.InnerFibration (π m) := fun m =>
    innerFibration_deltaPower_proj hq _
  have : ∀ m, SSet.InnerFibration (ψ.app m ≫ diagramBase ((S.gridDiagram n).obj m)) := fun m => by
    rw [hψb]
    exact innerFibration_gammaSections hq _
  have : ∀ m, SSet.Quasicategory ((gammaSections q n).obj (fromCanonGamma.obj m)) := fun m =>
    have := innerFibration_gammaSections hq (n := n) (fromCanonGamma.obj m)
    quasicategory_of_innerFibration_nDelta (gammaSections.proj q n (fromCanonGamma.obj m))
  have : ∀ m, SSet.Quasicategory ((diagramFamily (S.gridDiagram n)).obj m) := fun m =>
    Canon.RelativeNerve.quasicategory_relativeNerve ((S.gridDiagram n).obj m)
      fun _ => S.isQuasicategory _
  obtain ⟨h, hmap, A, θ₁, θ₂, -, -, -, kA, kX, kM, w₁, w₂⟩ :=
    exists_predFamily_moritaSpace_span (F := S.gridDiagram n)
      (fun _ _ => S.isQuasicategory _) (S.hasStableFamilies_gridDiagram_of_good hn hS)
      (S.isComposite_gridDiagram_iff_of_good hS hn) hπ φ ψ
      (fun m => (gammaToPower_proj q n (fromCanonGamma.obj m)).trans (hψb m).symm)
      (fun m => isCategoricalEquivalence_gammaToPower q n hq.isCoCartesianFibration _)
      (fun m => (isCategoricalEquivalence_gammaToRelative hq.isCoCartesianFibration n
        (fromCanonGamma.obj m)).comp
          (SSet.isCategoricalEquivalence_of_rlp (MorphismProperty.of_isIso _ (γ.hom.app m))))
  have hmap' : ∀ {m k : SegalGamma} (f : m ⟶ k) I
      (M : NDelta.over.{u} I ⟶ (deltaPowerFunctor q n).obj m),
      M ≫ deltaPower.proj q n m = NDelta.overProj.{u} I →
        DeltaAlg.IsComposite (deltaPower.proj q n m) I M →
          DeltaAlg.IsComposite (deltaPower.proj q n k) I
            (M ≫ (deltaPowerFunctor q n).map f) := fun {m k} f I M hM hc => by
    rw [← fromCanonGamma_map_toCanonGamma f]
    exact hmap (toCanonGamma.map f) I M hM hc
  obtain ⟨e⟩ := hY.exists_natIso
    (isAlgGamma_predFamily q (fun m => h (toCanonGamma.obj m)) hmap')
  let η : toCanonGamma ⋙ fromCanonGamma ≅ 𝟭 SegalGamma :=
    NatIso.ofComponents (fun _ => Iso.refl _) fun f => by
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      exact fromCanonGamma_map_toCanonGamma f
  let χ := Functor.whiskerLeft toCanonGamma θ₁ ≫
    Functor.whiskerRight η.hom (predFamily (X := deltaPowerFunctor q n)
      (π := fun m => deltaPower.proj q n m) (fun f => deltaPowerMap_proj q n f)
      (fun m => h (toCanonGamma.obj m)) hmap') ≫ e.inv
  have kan : ∀ {X X' : SSet.{u}} (_ : X ≅ X') (_ : SSet.KanComplex X'), SSet.KanComplex X :=
    fun {X X'} i hX' =>
      have : HomotopicalAlgebra.IsFibrant X' := hX'
      HomotopicalAlgebra.isFibrant_of_fibration i.hom
  refine ⟨toCanonGamma ⋙ A, χ, Functor.whiskerLeft toCanonGamma θ₂,
    fun m K => kA (toCanonGamma.obj m) K,
    fun m K => kan ((e.app m).app K) (kX (toCanonGamma.obj m) K),
    fun m K => kM (toCanonGamma.obj m) K, fun m K => ?_,
    fun m K => w₂ (toCanonGamma.obj m) K⟩
  exact (w₁ (toCanonGamma.obj m) K).comp ((isWeakEquivalence_of_isIso
    (((Functor.isoWhiskerRight η _).app m).app K).hom).comp
      (isWeakEquivalence_of_isIso ((e.symm.app m).app K).hom))

/-- In each dimension the underlying fold Segal spaces of composite algebras have adjoints up to
paths exactly when those of the Morita diagram of the rectification have them. -/
theorem admitsAdjointCells_underlyingSegal_iff_moritaGamma (m : SegalGamma) (j : ℕ) :
    AdmitsAdjointCells (((underlyingSegal (n + 1)).obj (Y.obj m)).cells j) ↔
      AdmitsAdjointCells (((underlyingSegal (n + 1)).obj
        ((ofGammaSpace ((symmetricMonoidal hq).moritaGamma n)).obj m)).cells j) := by
  obtain ⟨A, θ₁, θ₂, kA, kY, kM, w₁, w₂⟩ := exists_moritaGamma_span hq hgood hn hY
  have k := fun Z hZ => kanComplex_underlyingSegal_obj.{u} (n + 1) Z hZ
  exact (admitsAdjointCells_cells_iff j ((underlyingSegal (n + 1)).map (θ₁.app m))
      (k _ (kA m)) (k _ (kY m))
      (isWeakEquivalence_underlyingSegal_map_app _ _ _ _ (kA m) (kY m) (w₁ m))).symm.trans
    (admitsAdjointCells_cells_iff j ((underlyingSegal (n + 1)).map (θ₂.app m))
      (k _ (kA m)) (k _ (kM m))
      (isWeakEquivalence_underlyingSegal_map_app _ _ _ _ (kA m) (kM m) (w₂ m)))

/-- The composite algebras have duals for objects up to paths exactly when the Morita diagram of
the rectification has them. -/
theorem admitsAdjointCells_deloopingSpace_iff_moritaGamma :
    AdmitsAdjointCells ((deloopingSpace Y).cells 1) ↔
      AdmitsAdjointCells
        ((deloopingSpace (ofGammaSpace ((symmetricMonoidal hq).moritaGamma n))).cells 1) := by
  obtain ⟨A, θ₁, θ₂, kA, kY, kM, w₁, w₂⟩ := exists_moritaGamma_span hq hgood hn hY
  exact (admitsAdjointCells_cells_iff 1 ((deloopingSpaceFunctor (n + 1)).map θ₁)
      (fun _ => kA _ _) (fun _ => kY _ _) (fun _ => w₁ _ _)).symm.trans
    (admitsAdjointCells_cells_iff 1 ((deloopingSpaceFunctor (n + 1)).map θ₂)
      (fun _ => kA _ _) (fun _ => kM _ _) (fun _ => w₂ _ _))

end HigherCat.Bridge
