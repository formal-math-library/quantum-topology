import Canon.Bridge.Proofs.HigherCat.Morita.OuterDiagram
import Canon.Bridge.Proofs.InfinityCat.Rectification.GammaPowers
import Canon.Bridge.Proofs.InfinityCat.Rectification.GridIndex
import Canon.Bridge.Proofs.InfinityCat.RelativeNerveComposite.Good

/-!
# The rectified diagrams of the powers of a symmetric monoidal infinity-category

Up to a natural isomorphism the rectified diagrams on the smash products with the cut functor are
the grids of the rectified symmetric monoidal quasicategory. When the one at `⟨1⟩` has bar
colimits in every direction, composite algebras in their relative nerves are the stably composite
sections, they stay composite along all maps, and their spaces are uple Segal spaces with product
conditions.

## Main results

* `InfinityCat.Rectification.gammaDiagramsIso`
* `HigherCat.Bridge.isComposite_iff_isStableAlg_gammaDiagrams`
* `HigherCat.Bridge.isNUpleSegal_moritaSpace_gammaDiagrams`
* `HigherCat.Bridge.isWeakEquivalence_moritaSpace_segal`
-/

universe u

open CategoryTheory Simplicial Opposite Limits InfinityCat
open Canon (MultiSimplex moritaSpace HasStableFamilies)

namespace SSet

/-- A map to a product of quasicategories stays a categorical equivalence when the source and the
factors are replaced by isomorphic ones. -/
theorem isCategoricalEquivalence_piLift_of_iso {ι : Type} [Finite ι] {X X' : SSet.{u}}
    {A A' : ι → SSet.{u}} [Quasicategory X'] [∀ i, Quasicategory (A i)]
    [∀ i, Quasicategory (A' i)] (e : X' ≅ X) (e' : ∀ i, A i ≅ A' i) (f : ∀ i, X ⟶ A i)
    (g : ∀ i, X' ⟶ A' i) (w : ∀ i, e.hom ≫ f i ≫ (e' i).hom = g i)
    (h : IsCategoricalEquivalence_o (Pi.lift f)) : IsCategoricalEquivalence_o (Pi.lift g) := by
  have hiso : ∀ {Y Z : SSet.{u}} (r : Y ⟶ Z) [IsIso r], IsCategoricalEquivalence_o r :=
    fun r _ => isCategoricalEquivalence_of_rlp (MorphismProperty.of_isIso _ r)
  have : Quasicategory (∏ᶜ A) := quasicategory_pi
  have : Quasicategory (∏ᶜ A') := quasicategory_pi
  have e₀ : Pi.lift g = (e.hom ≫ Pi.lift f) ≫ Limits.Pi.map fun i => (e' i).hom :=
    Pi.hom_ext _ _ fun i => by simp [w i]
  rw [e₀]
  exact ((hiso e.hom).comp h).comp (hiso _)

end SSet

namespace Canon

variable {n : ℕ} {J J' : Type} [SmallCategory J] [SmallCategory J']

/-- Composite algebras stay composite along the maps of a diagram isomorphic to one in which they
do. -/
theorem HasStableFamilies.of_iso {P Q : J ⥤ (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}} (γ : P ≅ Q) {j : J}
    (h : HasStableFamilies P j) : HasStableFamilies Q j := fun s hs =>
  (isMoritaFamily_push_iff (β := γ.inv) (fun _ _ => MorphismProperty.of_isIso _ _) s).1
    (h _ ((isMoritaFamily_push_iff (β := (Functor.const (Discrete PUnit.{1})).map (γ.inv.app j))
      (j := ⟨⟨⟩⟩) (fun _ _ => MorphismProperty.of_isIso _ _) s).2 hs))

/-- Composite algebras stay composite along the maps coming from another category. -/
theorem HasStableFamilies.comp {G : J' ⥤ (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}} (K : J ⥤ J') {j : J}
    (h : HasStableFamilies G (K.obj j)) : HasStableFamilies (K ⋙ G) j := fun s hs => by
  obtain ⟨h₁, h₂, h₃⟩ := h s hs
  exact ⟨h₁, h₂, fun _ f => h₃ (K.map f)⟩

/-- A diagram isomorphic to that of an `E_n`-monoidal quasicategory is one of such. -/
theorem EnMonoidalQuasicategory.exists_of_iso (C : EnMonoidalQuasicategory.{u} n)
    {G : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}} (e : C.diagram ≅ G) :
    ∃ E : EnMonoidalQuasicategory.{u} n, E.diagram = G := by
  have hC := C.isQuasicategory
  have hG : ∀ k, SSet.Quasicategory (G.obj k) := fun k =>
    SSet.quasicategory_of_rlp (Y := C.diagram.obj k)
      (p := (e.app k).inv) (MorphismProperty.of_isIso _ _)
  exact ⟨⟨G, hG, fun k => SSet.isCategoricalEquivalence_piLift_of_iso (e.app (op k)).symm
    (fun _ => e.app _) _ _ (fun c => by
      show (e.inv.app (op k)) ≫ C.diagram.map _ ≫ e.hom.app _ = _
      rw [e.hom.naturality, e.inv_hom_id_app_assoc]) (C.segal k)⟩, rfl⟩

end Canon

namespace InfinityCat.Rectification

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}} (hq : IsSymmetricMonoidal q) (n : ℕ)

open HigherCat.Bridge (toCanonGamma)

/-- The rectified diagrams on the smash products with the cut functor are the grids of the
rectified symmetric monoidal quasicategory. -/
noncomputable def gammaDiagramsIso :
    toCanonGamma ⋙ (symmetricMonoidal hq).gridDiagram n ≅ gammaDiagrams q n :=
  NatIso.ofComponents
    (fun m => NatIso.ofComponents
      (fun a => (straighten q).mapIso ((gridIndexIso.{u} n).app (m, a))) fun {a b} g => by
        have h := (gridIndexIso.{u} n).hom.naturality (Prod.mkHom (𝟙 m) g)
        refine ((straighten q).map_comp _ _).symm.trans (Eq.trans ?_ ((straighten q).map_comp _ _))
        refine congrArg (straighten q).map (Eq.trans ?_ h)
        exact congrArg (fun t => FinPtd.ofSegal.map (Canon.SegalGamma.smash.map
          (Prod.mkHom t ((Canon.SegalGamma.ofSimplices n).map g))) ≫ _)
          (toCanonGamma.map_id m).symm)
    fun {m m'} f => NatTrans.ext (funext fun a => by
      have h := (gridIndexIso.{u} n).hom.naturality (Prod.mkHom f (𝟙 a))
      refine ((straighten q).map_comp _ _).symm.trans (Eq.trans ?_ ((straighten q).map_comp _ _))
      refine congrArg (straighten q).map (h.trans (congrArg (_ ≫ ·) ?_))
      exact congrArg (fun t => FinPtd.smash.map (Prod.mkHom (FinPtd.ofGamma.{u}.map f) t))
        ((((DeltaN.lift.{u} n).op ⋙ DeltaN.cut.{u} n).map_id a).trans
          ((DeltaN.cut.{u} n).map_id _).symm))

end InfinityCat.Rectification

namespace HigherCat.Bridge

open InfinityCat.Rectification

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}} (hq : InfinityCat.IsSymmetricMonoidal q) {n : ℕ}

include hq

/-- The values of the rectified diagrams are quasicategories. -/
theorem quasicategory_gammaDiagrams (m : SegalGamma) (a : (MultiSimplex n)ᵒᵖ) :
    SSet.Quasicategory (((gammaDiagrams q n).obj m).obj a) :=
  quasicategory_straightenObj hq.isCoCartesianFibration _

/-- The rectified diagram at `⟨m⟩` is levelwise the `m`-th power of the one at `⟨1⟩`. -/
theorem segal_gammaDiagrams (m : ℕ) (a : (MultiSimplex n)ᵒᵖ) :
    SSet.IsCategoricalEquivalence_o (Pi.lift fun β : Fin m =>
      ((gammaDiagrams q n).map (SegalGamma.segalMorphism m β)).app a) := by
  let S := symmetricMonoidal hq
  have := quasicategory_gammaDiagrams hq (n := n)
  have : ∀ j b, SSet.Quasicategory (((toCanonGamma ⋙ S.gridDiagram n).obj j).obj b) :=
    fun _ _ => S.isQuasicategory _
  refine SSet.isCategoricalEquivalence_piLift_of_iso
    (((gammaDiagramsIso hq n).app (m : SegalGamma)).app a).symm
    (fun _ => ((gammaDiagramsIso hq n).app (1 : ℕ)).app a) _ _ (fun β => ?_)
    (S.segal_gridDiagram m a)
  have h := congrArg (fun t => t.app a)
    ((gammaDiagramsIso hq n).hom.naturality (SegalGamma.segalMorphism m β))
  simp only [Functor.comp_map, toCanonGamma_map_segalMorphism, NatTrans.comp_app] at h
  exact (congrArg (_ ≫ ·) h).trans (Iso.inv_hom_id_assoc
    (((gammaDiagramsIso hq n).app (m : SegalGamma)).app a) _)

/-- The rectified diagram at `⟨1⟩` is one of an `E_n`-monoidal quasicategory. -/
theorem exists_gammaDiagrams_one : ∃ E : Canon.EnMonoidalQuasicategory.{u} n,
    E.diagram = (gammaDiagrams q n).obj (1 : ℕ) :=
  ((symmetricMonoidal hq).underlyingEn n).exists_of_iso ((gammaDiagramsIso hq n).app (1 : ℕ))

variable (hbar : ∀ i, Canon.HasBarColimits
  ((MultiSimplex.lineThrough i).op ⋙ (gammaDiagrams q n).obj (1 : ℕ)))

include hbar

/-- Every rectified diagram is one of an `E_n`-monoidal quasicategory with bar colimits in every
direction. -/
theorem exists_gammaDiagrams_value (m : SegalGamma) : ∃ E : Canon.EnMonoidalQuasicategory.{u} n,
    E.diagram = (gammaDiagrams q n).obj m ∧
      ∀ i, Canon.HasBarColimits ((MultiSimplex.lineThrough i).op ⋙ E.diagram) := by
  obtain ⟨D, hD⟩ := exists_gammaDiagrams_one hq (n := n)
  obtain ⟨E, hE⟩ := Canon.exists_enMonoidal_of_segal (F := gammaDiagrams q n)
    (fun β : Fin m => SegalGamma.segalMorphism m β) (quasicategory_gammaDiagrams hq)
    (segal_gammaDiagrams hq m) D hD
  refine ⟨E, hE, fun i => ?_⟩
  rw [hE]
  exact Canon.hasBarColimits_of_isCategoricalEquivalence_pi (ι := Fin m)
    (F := (MultiSimplex.lineThrough i).op ⋙ (gammaDiagrams q n).obj m)
    (G := fun _ => (MultiSimplex.lineThrough i).op ⋙ (gammaDiagrams q n).obj (1 : ℕ))
    (fun _ _ => quasicategory_gammaDiagrams hq (1 : ℕ) _)
    (fun β => Functor.whiskerLeft _ ((gammaDiagrams q n).map (SegalGamma.segalMorphism m β)))
    (fun _ => quasicategory_gammaDiagrams hq m _) (fun _ => segal_gammaDiagrams hq m _)
    fun _ => hbar i

variable (hn : 1 ≤ n)

include hn

/-- Composite algebras stay composite along the maps of Segal's category. -/
theorem hasStableFamilies_gammaDiagrams (m : SegalGamma) :
    HasStableFamilies (gammaDiagrams q n) m := by
  let S := symmetricMonoidal hq
  have hgood : Canon.HasGoodEnRelativeTensorProducts (S.underlyingEn n) := fun i =>
    (Canon.hasBarColimits_iff_of_isCategoricalEquivalence
      (F := (MultiSimplex.lineThrough i).op ⋙ (S.underlyingEn n).diagram)
      (G := (MultiSimplex.lineThrough i).op ⋙ (gammaDiagrams q n).obj (1 : ℕ))
      (fun _ => S.isQuasicategory _)
      (fun _ => quasicategory_gammaDiagrams hq (1 : ℕ) _)
      (Functor.whiskerLeft _ ((gammaDiagramsIso hq n).app (1 : ℕ)).hom)
      fun k => SSet.isCategoricalEquivalence_of_rlp (MorphismProperty.of_isIso _
        ((((gammaDiagramsIso hq n).app (1 : ℕ)).app _).hom))).2 (hbar i)
  exact @Canon.HasStableFamilies.of_iso n SegalGamma _ _ _ (gammaDiagramsIso hq n) m
    (@Canon.HasStableFamilies.comp n SegalGamma Canon.SegalGamma _ _ _ toCanonGamma m
      (S.hasStableFamilies_gridDiagram_of_good hn hgood _))

/-- Composite algebras in the relative nerves are the stably composite sections. -/
theorem isComposite_iff_isStableAlg_gammaDiagrams (m : SegalGamma) (I : Fin n → SimplexCategory)
    (M : NDelta.over.{u} I ⟶ (diagramFamily (gammaDiagrams q n)).obj m)
    (hM : M ≫ diagramBase ((gammaDiagrams q n).obj m) = NDelta.overProj.{u} I) :
    DeltaAlg.IsComposite (diagramBase ((gammaDiagrams q n).obj m)) I M ↔
      IsStableAlg ((gammaDiagrams q n).obj m) I M := by
  obtain ⟨E, hE, hline⟩ := exists_gammaDiagrams_value hq hbar m
  revert M
  show ∀ M : NDelta.over.{u} I ⟶ Canon.relativeNerve ((gammaDiagrams q n).obj m),
    M ≫ diagramBase ((gammaDiagrams q n).obj m) = NDelta.overProj.{u} I → _
  generalize (gammaDiagrams q n).obj m = G at hE ⊢
  subst hE
  have := isDeltaMonoidal_diagramBase E
  exact isComposite_iff_isStableAlg hn E
    (fun j _ _ hr => hasGoodRelativeTensorProducts_iff_hasBarColimits E j hr) hline I

/-- The spaces of composite algebras are uple Segal spaces. -/
theorem isNUpleSegal_moritaSpace_gammaDiagrams (m : SegalGamma) :
    IsNUpleSegal ((Functor.curry.obj (moritaSpace (gammaDiagrams q n)) :
      SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)).obj m) := by
  have hst := hasStableFamilies_gammaDiagrams hq hbar hn
  obtain ⟨E, hE, hline⟩ := exists_gammaDiagrams_value hq hbar m
  obtain ⟨e⟩ := Canon.nonempty_moritaSpace_iso_moritaUple E hE fun s hs => hst m s hs
  have kM : ∀ K, SSet.KanComplex (((Functor.curry.obj (moritaSpace (gammaDiagrams q n)) :
      SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)).obj m).obj K) :=
    Canon.kanComplex_moritaSpace_obj E hE (hst m)
  refine (isNUpleSegal_iff_of_eqvGen (.rel _ _ (levelwiseLink_of_iso kM e))).2 ?_
  exact isNUpleSegal_of_canon
    (Canon.EnMonoidalQuasicategory.hasLineBarColimits_of_hasBarColimits hn E
      hline).isNUpleSegalSpace

/-- The space of composite algebras at `⟨m⟩` is the `m`-th power of the one at `⟨1⟩`. -/
theorem isWeakEquivalence_moritaSpace_segal (m : ℕ)
    (K : (Fin (n + 1) → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (Pi.lift fun β : Fin m =>
      ((Functor.curry.obj (moritaSpace (gammaDiagrams q n)) :
        SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)).map
          (SegalGamma.segalMorphism m β)).app K) :=
  (isWeakEquivalence_iff _).1 (Canon.isWeakEquivalence_moritaSpace_lift
    (F := gammaDiagrams q n) (fun β : Fin m => SegalGamma.segalMorphism m β)
    (quasicategory_gammaDiagrams hq) (segal_gammaDiagrams hq m)
    (hasStableFamilies_gammaDiagrams hq hbar hn _) (hasStableFamilies_gammaDiagrams hq hbar hn _) K)

end HigherCat.Bridge
