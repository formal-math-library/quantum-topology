import Canon.Bridge.Proofs.HigherCat.Completion.Extension
import Canon.Bridge.Proofs.HigherCat.HomotopyCategory.Monoidal
import Canon.Bridge.Proofs.HigherCat.Morita.FamilySpan
import Canon.Bridge.Proofs.HigherCat.Morita.GammaFamily
import Canon.Bridge.Proofs.InfinityCat.GoodBridge.Straightened
import Canon.Bridge.Proofs.InfinityCat.Rectification.ElementsEquivalence
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.ModelExistence

/-!
# The span from composite algebras of the powers to the Morita diagram of the grids

For a good symmetric monoidal infinity-category the composite algebras of its powers form a
`Γ`-object of uple Segal spaces with product conditions, in every dimension, zero included. A span
of levelwise weak equivalences joins it to the spaces of composite algebras in the grids of the
rectification. At a vertex of its apex the two images come from one chain of slice sections along
the smash product with the cut functor, by its value at the power and by its comparison with the
relative nerve.

## Main results

* `Canon.SymmetricMonoidalQuasicategory.IsGood.isComposite_gridDiagram_iff`
* `HigherBord.exists_gammaSpan`
-/

universe u

open CategoryTheory Simplicial Opposite Limits InfinityCat
open HigherCat.Bridge (fromCanonGamma toCanonGamma toGammaSpace diagramBase diagramFamily
  IsStableAlg PredStable predFamily predUpleIncl moritaSpaceIncl)
open scoped SSet.modelCategoryQuillen

namespace HigherCat.Bridge

variable {n : ℕ} {J : Type} [SmallCategory J]
  {F G : J ⥤ (Canon.MultiSimplex n)ᵒᵖ ⥤ SSet.{u}}

/-- An isomorphism of families of diagrams gives one of their relative nerves. -/
noncomputable def diagramFamilyIso (γ : F ≅ G) : diagramFamily F ≅ diagramFamily G :=
  NatIso.ofComponents
    (fun j =>
      { hom := Canon.RelativeNerve.mapNat (γ.hom.app j)
        inv := Canon.RelativeNerve.mapNat (γ.inv.app j)
        hom_inv_id := SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun s =>
          show (Canon.RelativeNerve.mapNat (γ.inv.app j)).app m
            ((Canon.RelativeNerve.mapNat (γ.hom.app j)).app m s) = s from
          Canon.RelativeNerve.Simplex.ext rfl (heq_of_eq (funext fun i =>
            ConcreteCategory.congr_hom (NatTrans.congr_app
              (NatTrans.congr_app (γ.hom_inv_id_app j) (s.base.obj i)) _) (s.fibre i)))
        inv_hom_id := SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun s =>
          show (Canon.RelativeNerve.mapNat (γ.hom.app j)).app m
            ((Canon.RelativeNerve.mapNat (γ.inv.app j)).app m s) = s from
          Canon.RelativeNerve.Simplex.ext rfl (heq_of_eq (funext fun i =>
            ConcreteCategory.congr_hom (NatTrans.congr_app
              (NatTrans.congr_app (γ.inv_hom_id_app j) (s.base.obj i)) _) (s.fibre i))) })
    fun {j j'} f => SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun s =>
      show (Canon.RelativeNerve.mapNat (γ.hom.app j')).app m
          ((Canon.RelativeNerve.mapNat (F.map f)).app m s) =
        (Canon.RelativeNerve.mapNat (G.map f)).app m
          ((Canon.RelativeNerve.mapNat (γ.hom.app j)).app m s) from
      Canon.RelativeNerve.Simplex.ext rfl (heq_of_eq (funext fun i =>
        ConcreteCategory.congr_hom (NatTrans.congr_app
          (NatTrans.congr_app (γ.hom.naturality f) (s.base.obj i)) _) (s.fibre i)))

/-- The isomorphism of relative nerves is over the base. -/
theorem diagramFamilyIso_hom_app_diagramBase (γ : F ≅ G) (j : J) :
    (diagramFamilyIso γ).hom.app j ≫ diagramBase (G.obj j) = diagramBase (F.obj j) :=
  mapNat_diagramBase (γ.hom.app j)

/-- An equation of maps into chains, read at a vertex. -/
theorem app_eq_of_comp_eq {A P : J ⥤ HigherCat.NUpleSimplicialSpace.{u} n} {W X : J ⥤ SSet.{u}}
    {F : SSet.{u} ⥤ HigherCat.NUpleSimplicialSpace.{u} n} {θ : A ⟶ P} {ι : P ⟶ X ⋙ F}
    {l : A ⟶ W ⋙ F} {φ : W ⟶ X} (h : θ ≫ ι = l ≫ Functor.whiskerRight φ F) (j : J)
    (K : (Fin n → SimplexCategory)ᵒᵖ) (x : ((A.obj j).obj K) _⦋0⦌) :
    ((F.map (φ.app j)).app K).app _ (((l.app j).app K).app _ x) =
      ((ι.app j).app K).app _ (((θ.app j).app K).app _ x) :=
  (ConcreteCategory.congr_hom
    (NatTrans.congr_app (NatTrans.congr_app (NatTrans.congr_app h j) K) _) x).symm

end HigherCat.Bridge

namespace Canon.SymmetricMonoidalQuasicategory.IsGood

variable {S : Canon.SymmetricMonoidalQuasicategory.{u + 1}}

/-- In a good symmetric monoidal quasicategory the diagrams of grids are `E_n`-monoidal with bar
colimits in every direction. -/
theorem exists_enMonoidal_gridDiagram (hS : S.IsGood) (n : ℕ) (m : Canon.SegalGamma) :
    ∃ E : Canon.EnMonoidalQuasicategory.{u + 1} n, E.diagram = (S.gridDiagram n).obj m ∧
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
    fun _ => hS.hasGoodEnRelativeTensorProducts n j

/-- In a good symmetric monoidal quasicategory the composite algebras of the relative nerves of
the grids are the stably composite sections, in every dimension, zero included. -/
theorem isComposite_gridDiagram_iff (hS : S.IsGood) {n : ℕ} (m : Canon.SegalGamma)
    (I : Fin n → SimplexCategory)
    (M : NDelta.over.{u + 1} I ⟶ relativeNerve ((S.gridDiagram n).obj m))
    (hM : M ≫ diagramBase ((S.gridDiagram n).obj m) = NDelta.overProj.{u + 1} I) :
    DeltaAlg.IsComposite (diagramBase ((S.gridDiagram n).obj m)) I M ↔
      IsStableAlg ((S.gridDiagram n).obj m) I M := by
  obtain ⟨E, hE, hbar⟩ := hS.exists_enMonoidal_gridDiagram n m
  revert M
  rw [← hE]
  have := isDeltaMonoidal_diagramBase E
  have hline : E.HasLineBarColimits := by
    obtain rfl | hn := Nat.eq_zero_or_pos n
    · exact fun j => j.elim0
    · exact EnMonoidalQuasicategory.hasLineBarColimits_of_hasBarColimits hn E hbar
  exact HigherCat.Bridge.isComposite_iff_isStableAlg_of_hasLineBarColimits E hline
    (fun j _ _ hr => (hasGoodRelativeTensorProducts_iff_hasBarColimits E j hr).2 (hbar j)) I

end Canon.SymmetricMonoidalQuasicategory.IsGood

namespace HigherBord

open InfinityCat.Rectification

variable {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}}

/-- The rectified diagrams on the smash products are, along the other form of Segal's category,
the grids of the rectified symmetric monoidal quasicategory. -/
noncomputable def gridDiagramIso {V : SSet.{u}} {q : V ⟶ NFin.{u}}
    (hq : IsSymmetricMonoidal q) (n : ℕ) :
    fromCanonGamma ⋙ gammaDiagrams q n ≅ (symmetricMonoidal hq).gridDiagram n :=
  Functor.isoWhiskerLeft fromCanonGamma (gammaDiagramsIso hq n).symm ≪≫
    NatIso.ofComponents (fun _ => Iso.refl _) fun {m k} f => by
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      exact congrArg ((symmetricMonoidal hq).gridDiagram n).map
        (HigherCat.Bridge.toCanonGamma_map_fromCanonGamma f)

/-- A natural map to a functor on Segal's category as a map of diagrams to its one. -/
private def uncurryToGammaSpace {k : ℕ}
    {A : Canon.SegalGamma ⥤ HigherCat.NUpleSimplicialSpace.{u} k}
    {B : HigherCat.SegalGamma ⥤ HigherCat.NUpleSimplicialSpace.{u} k}
    (θ : A ⟶ fromCanonGamma ⋙ B) : Functor.uncurry.obj A ⟶ toGammaSpace B :=
  Functor.uncurry.map θ

/-- **The span of composite algebras.** The composite algebras of the powers of a good symmetric
monoidal infinity-category form uple Segal spaces with product conditions, joined to the Morita
diagram of the rectification by a span of levelwise weak equivalences whose two legs are, on
chains, the maps from the slice sections along the smash products. -/
theorem exists_gammaSpan (hq : IsGood q) (n : ℕ) :
    ∃ (h : ∀ m : HigherCat.SegalGamma,
        PredStable (deltaPower.proj q n m) (DeltaAlg.IsComposite (deltaPower.proj q n m)))
      (hmap : ∀ {m k : HigherCat.SegalGamma} (f : m ⟶ k) I
        (M : NDelta.over.{u + 1} I ⟶ (deltaPowerFunctor q n).obj m),
        M ≫ deltaPower.proj q n m = NDelta.overProj.{u + 1} I →
          DeltaAlg.IsComposite (deltaPower.proj q n m) I M →
            DeltaAlg.IsComposite (deltaPower.proj q n k) I
              (M ≫ (deltaPowerFunctor q n).map f)),
      let Y := predFamily (X := deltaPowerFunctor q n) (π := fun m => deltaPower.proj q n m)
        (fun f => deltaPowerMap_proj q n f) h hmap
      (∀ m, HigherCat.IsNUpleSegal (Y.obj m)) ∧
      (∀ (m : ℕ) (K : (Fin (n + 1) → SimplexCategory)ᵒᵖ), HigherCat.IsWeakEquivalence
        (Pi.lift fun β : Fin m => (Y.map (HigherCat.SegalGamma.segalMorphism m β)).app K)) ∧
      ∃ (Z : Canon.GammaSpace.{u + 1} (n + 1)) (χ₁ : Z ⟶ toGammaSpace Y)
        (χ₂ : Z ⟶ (symmetricMonoidal hq.isSymmetricMonoidal).moritaGamma n),
        (∀ p, SSet.KanComplex (Z.obj p)) ∧ (∀ p, SSet.KanComplex ((toGammaSpace Y).obj p)) ∧
        (∀ p, SSet.KanComplex
          (((symmetricMonoidal hq.isSymmetricMonoidal).moritaGamma n).obj p)) ∧
        Canon.IsLevelwiseWeakEquivalence χ₁ ∧ Canon.IsLevelwiseWeakEquivalence χ₂ ∧
        ∀ (K : Fin (n + 1) → SimplexCategory)
          (w : (Z.obj (Canon.SegalGamma.mk 1, op K)) _⦋0⦌),
          ∃ l : (((HigherCat.algAmbient n).obj ((gammaSections q n).obj (1 : ℕ))).obj (op K)) _⦋0⦌,
            (((HigherCat.algAmbient n).map ((gammaToPower q n).app (1 : ℕ))).app (op K)).app _ l =
              ((predUpleIncl (h (1 : ℕ))).app (op K)).app _
                ((χ₁.app (Canon.SegalGamma.mk 1, op K)).app _ w) ∧
            (((HigherCat.algAmbient n).map ((gammaToRelative q n).app (1 : ℕ) ≫
              Canon.RelativeNerve.mapNat ((gridDiagramIso hq.isSymmetricMonoidal n).hom.app
                (Canon.SegalGamma.mk 1)))).app (op K)).app _ l =
              (((moritaSpaceIncl
                ((symmetricMonoidal hq.isSymmetricMonoidal).gridDiagram n)).app
                  (Canon.SegalGamma.mk 1)).app (op K)).app _
                ((χ₂.app (Canon.SegalGamma.mk 1, op K)).app _ w) := by
  have hm := hq.isSymmetricMonoidal
  let S := symmetricMonoidal hm
  have hS : S.IsGood := hq.isGood_straighten
  let X : Canon.SegalGamma ⥤ SSet.{u + 1} := fromCanonGamma ⋙ deltaPowerFunctor q n
  let W : Canon.SegalGamma ⥤ SSet.{u + 1} := fromCanonGamma ⋙ gammaSections q n
  let π : ∀ m, X.obj m ⟶ NDelta.{u + 1} n := fun m => deltaPower.proj q n (fromCanonGamma.obj m)
  let γ := HigherCat.Bridge.diagramFamilyIso (gridDiagramIso hm n)
  let φ : W ⟶ X := Functor.whiskerLeft fromCanonGamma (gammaToPower q n)
  let ψ : W ⟶ diagramFamily (S.gridDiagram n) :=
    Functor.whiskerLeft fromCanonGamma (gammaToRelative q n) ≫ γ.hom
  have hπ : ∀ {m k : Canon.SegalGamma} (f : m ⟶ k), X.map f ≫ π k = π m :=
    fun f => deltaPowerMap_proj q n _
  have hψb : ∀ m, ψ.app m ≫ diagramBase ((S.gridDiagram n).obj m) =
      gammaSections.proj q n (fromCanonGamma.obj m) := fun m =>
    (congrArg (· ≫ diagramBase ((S.gridDiagram n).obj m))
      (NatTrans.comp_app (Functor.whiskerLeft fromCanonGamma (gammaToRelative q n)) γ.hom m)).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (HigherCat.Bridge.diagramFamilyIso_hom_app_diagramBase (gridDiagramIso hm n) m)).trans
      (gammaToRelative_diagramBase q n (fromCanonGamma.obj m))))
  have : ∀ m, SSet.InnerFibration (π m) := fun m =>
    HigherCat.Bridge.innerFibration_deltaPower_proj hm _
  have : ∀ m, SSet.InnerFibration (ψ.app m ≫ diagramBase ((S.gridDiagram n).obj m)) := fun m => by
    rw [hψb]
    exact HigherCat.Bridge.innerFibration_gammaSections hm _
  have : ∀ m, SSet.Quasicategory ((gammaSections q n).obj (fromCanonGamma.obj m)) := fun m =>
    have := HigherCat.Bridge.innerFibration_gammaSections hm (n := n) (fromCanonGamma.obj m)
    quasicategory_of_innerFibration_nDelta (gammaSections.proj q n (fromCanonGamma.obj m))
  have : ∀ m, SSet.Quasicategory ((diagramFamily (S.gridDiagram n)).obj m) := fun m =>
    Canon.RelativeNerve.quasicategory_relativeNerve ((S.gridDiagram n).obj m)
      fun _ => S.isQuasicategory _
  have hiso : ∀ m, SSet.IsCategoricalEquivalence_o (γ.hom.app m) := fun m =>
    SSet.isCategoricalEquivalence_of_rlp (MorphismProperty.of_isIso _ _)
  obtain ⟨h, hmap, A, θ₁, θ₂, l, hl₁, hl₂, kA, kX, kM, w₁, w₂⟩ :=
    HigherCat.Bridge.exists_predFamily_moritaSpace_span (F := S.gridDiagram n)
      (fun _ _ => S.isQuasicategory _) (hS.hasStableFamilies_gridDiagram n)
      hS.isComposite_gridDiagram_iff hπ φ ψ
      (fun m => (gammaToPower_proj q n (fromCanonGamma.obj m)).trans (hψb m).symm)
      (fun m => isCategoricalEquivalence_gammaToPower q n hm.isCoCartesianFibration _)
      (fun m => (isCategoricalEquivalence_gammaToRelative hm.isCoCartesianFibration n
        (fromCanonGamma.obj m)).comp (hiso m))
  let h' : ∀ m : HigherCat.SegalGamma, PredStable (deltaPower.proj q n m)
      (DeltaAlg.IsComposite (deltaPower.proj q n m)) := fun m => h (toCanonGamma.obj m)
  have hmap' : ∀ {m k : HigherCat.SegalGamma} (f : m ⟶ k) I
      (M : NDelta.over.{u + 1} I ⟶ (deltaPowerFunctor q n).obj m),
      M ≫ deltaPower.proj q n m = NDelta.overProj.{u + 1} I →
        DeltaAlg.IsComposite (deltaPower.proj q n m) I M →
          DeltaAlg.IsComposite (deltaPower.proj q n k) I
            (M ≫ (deltaPowerFunctor q n).map f) := fun {m k} f I M hM hc => by
    rw [← HigherCat.Bridge.fromCanonGamma_map_toCanonGamma f]
    exact hmap (toCanonGamma.map f) I M hM hc
  let Y := predFamily (X := deltaPowerFunctor q n) (π := fun m => deltaPower.proj q n m)
    (fun f => deltaPowerMap_proj q n f) h' hmap'
  let G : Canon.GammaSpace.{u + 1} (n + 1) := S.moritaGamma n
  let ε : Functor.uncurry.obj (Functor.curry.obj G) ≅ G :=
    NatIso.ofComponents (fun _ => Iso.refl _) fun {a b} g => by
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      exact (G.map_comp _ _).symm.trans
        (congrArg G.map (Prod.ext (Category.comp_id g.1) (Category.id_comp g.2)))
  let χ₁ : Functor.uncurry.obj A ⟶ toGammaSpace Y := uncurryToGammaSpace θ₁
  let χ₂ : Functor.uncurry.obj A ⟶ G := Functor.uncurry.map θ₂ ≫ ε.hom
  have hgrid := hS.segalSpace_moritaGamma n
  refine ⟨h', hmap', fun m => ?_, fun m K => ?_, Functor.uncurry.obj A, χ₁, χ₂,
    fun p => kA p.1 p.2, fun p => kX p.1 p.2, fun p => kM p.1 p.2,
    fun p => (HigherCat.Bridge.isWeakEquivalence_iff _).2 (w₁ p.1 p.2), fun p => ?_, fun K w => ?_⟩
  · exact (HigherCat.Bridge.isNUpleSegal_obj_iff_of_levelwise θ₁ kA kX w₁ (toCanonGamma.obj m)).1
      ((HigherCat.Bridge.isNUpleSegal_obj_iff_of_levelwise θ₂ kA kM w₂ (toCanonGamma.obj m)).2
        (HigherCat.Bridge.isNUpleSegal_of_canon (hgrid.1 m)))
  · have e : ∀ β : Fin m, fromCanonGamma.map (Canon.SegalGamma.proj m β) =
        HigherCat.SegalGamma.segalMorphism m β := fun β => by
      rw [← HigherCat.Bridge.toCanonGamma_map_segalMorphism]
      exact HigherCat.Bridge.fromCanonGamma_map_toCanonGamma _
    simp only [← e]
    exact (HigherCat.Bridge.isWeakEquivalence_piLift_iff_of_levelwise θ₁ kA kX w₁
      (fun β : Fin m => Canon.SegalGamma.proj m β) K).1
      ((HigherCat.Bridge.isWeakEquivalence_piLift_iff_of_levelwise θ₂ kA kM w₂
        (fun β : Fin m => Canon.SegalGamma.proj m β) K).2
          ((HigherCat.Bridge.isWeakEquivalence_iff _).1 (hgrid.2 m K)))
  · exact ((HigherCat.Bridge.isWeakEquivalence_iff _).2 (w₂ p.1 p.2)).comp
      (Canon.IsWeakEquivalence.of_isIso (ε.app p).hom)
  · refine ⟨((l.app (Canon.SegalGamma.mk 1)).app (op K)).app _ w, ?_, ?_⟩
    · exact HigherCat.Bridge.app_eq_of_comp_eq hl₁ (Canon.SegalGamma.mk 1) (op K) w
    · exact HigherCat.Bridge.app_eq_of_comp_eq hl₂ (Canon.SegalGamma.mk 1) (op K) w

end HigherBord
