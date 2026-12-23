import Canon.Bridge.Proofs.InfinityCat.ExteriorProduct.AssociatedFunctors
import Canon.Bridge.Proofs.InfinityCat.PresentableAlgebras.DiagramShapes
import Canon.Bridge.Proofs.InfinityCat.PresentableAlgebras.ProductShapes
import Canon.Bridge.Proofs.InfinityCat.PresentableAlgebras.StageCones
import Canon.Lemmas.InfinityCat.SectionsSmall.SmallBases
import Mathlib.Logic.Small.Basic
import Mathlib.Data.Countable.Basic

/-!
# The colimits of the free algebras exist in the presentable case

Let `p : X ⟶ N(B)` be a base change of a presentably symmetric monoidal infinity-category along
a map to pointed finite sets, `b` an object over `⟨m⟩` and `ρ i : b ⟶ c` arrows over the maps to
`⟨1⟩`, which split the active objects below `b` into families below `c`, of which there is an
initial one.  Then the diagrams below `b` whose components come from one diagram below `c` have
colimits, preserved by all associated functors: they live on a product of weakly contractible
shapes with one component per factor (Lurie, *Higher algebra*, proof of Proposition 3.1.3.3).

## Main results

* `InfinityCat.SectionKan.isEquivalence_split_comp`
* `InfinityCat.SectionKan.hasPreservedColimits_of_isPullback`
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

noncomputable section

namespace InfinityCat.SectionKan

variable {B : Type u} [Category.{0} B] {O : B → Prop} {W act : MorphismProperty B}
  [W.IsMultiplicative]

/-- The active objects below an object have countably many objects if the category has
countably many objects and arrows. -/
theorem countable_activeBelow [Countable B] [∀ a a' : B, Countable (a ⟶ a')] (b : B) :
    Countable (activeBelow O W act b).FullSubcategory ∧
      ∀ A A' : (activeBelow O W act b).FullSubcategory, Countable (A ⟶ A') := by
  refine ⟨Function.Injective.countable (β := Σ a : B, (a ⟶ b))
    (f := fun A ↦ ⟨A.obj.left.obj.obj, A.obj.hom.1⟩) ?_, fun A A' ↦
      Function.Injective.countable (β := A.obj.left.obj.obj ⟶ A'.obj.left.obj.obj)
        (f := fun k ↦ k.hom.left.hom.1) fun k k' h ↦ ObjectProperty.hom_ext _
          (CostructuredArrow.hom_ext _ _ (ObjectProperty.hom_ext _ (Stage.hom_ext h)))⟩
  rintro ⟨⟨⟨⟨a, t, ht⟩, hg⟩, ⟨⟨⟩⟩, f, hf⟩, hA⟩ ⟨⟨⟨⟨a', t', ht'⟩, hg'⟩, ⟨⟨⟩⟩, f', hf'⟩, hA'⟩ h
  obtain rfl : t = 0 := hg
  obtain rfl : t' = 0 := hg'
  obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
  obtain rfl : f = f' := eq_of_heq h
  rfl

/-- The active objects below an object, for the countability of their diagrams. -/
theorem countable_active [Countable B] [∀ a a' : B, Countable (a ⟶ a')] (b : B) :
    Countable (ActiveParts.Active W act b) ∧
      ∀ A A' : ActiveParts.Active W act b, Countable (A ⟶ A') := by
  refine ⟨Function.Injective.countable (β := Σ a : B, (a ⟶ b))
    (f := fun A ↦ ⟨A.obj.left.obj, A.obj.hom⟩) ?_, fun A A' ↦
      Function.Injective.countable (β := A.obj.left.obj ⟶ A'.obj.left.obj)
        (f := fun k ↦ k.hom.left.hom) fun k k' h ↦ ObjectProperty.hom_ext _
          (ActiveParts.Below.hom_ext h)⟩
  rintro ⟨⟨⟨a⟩, ⟨⟨⟩⟩, f⟩, hA⟩ ⟨⟨⟨a'⟩, ⟨⟨⟩⟩, f'⟩, hA'⟩ h
  obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
  obtain rfl : f = f' := eq_of_heq h
  rfl

/-- The splitting along a renumbered family of maps is an equivalence with the one along the
family. -/
theorem isEquivalence_split_comp (F : ∀ {a b : B} (f : a ⟶ b), ActiveParts.Factor W act f)
    {b c : B} {ι ι' : Type} (e : ι' ≃ ι) (ρ : ι → (b ⟶ c))
    (h : (ActiveParts.split F ρ).IsEquivalence) :
    (ActiveParts.split F fun i ↦ ρ (e i)).IsEquivalence := by
  let A := ActiveParts.Active W act c
  have : (Pi.comap (fun _ : ι ↦ A) e).IsEquivalence :=
    (CategoryTheory.Equivalence.mk (Pi.comap (fun _ : ι ↦ A) e) (Pi.comap (fun _ : ι' ↦ A) e.symm)
      (((Pi.comapComp (C := fun _ : ι ↦ A) e.symm e) ≪≫
        eqToIso (congrArg (Pi.comap (fun _ : ι ↦ A)) (funext e.apply_symm_apply)) ≪≫
          Pi.comapId (I := ι) (C := fun _ ↦ A)).symm)
      ((Pi.comapComp (C := fun _ : ι' ↦ A) e e.symm) ≪≫
        eqToIso (congrArg (Pi.comap (fun _ : ι' ↦ A)) (funext e.symm_apply_apply)) ≪≫
          Pi.comapId (I := ι') (C := fun _ ↦ A))).isEquivalence_functor
  exact @Functor.isEquivalence_trans _ _ _ _ _ _ (ActiveParts.split F ρ)
    (Pi.comap (fun _ : ι ↦ A) e) h this

variable [Countable B] [∀ a a' : B, Countable (a ⟶ a')] {X : SSet.{u}} {p : X ⟶ nerve B}
  (hO : ∀ a, O a) (F : ∀ {a b : B} (f : a ⟶ b), ActiveParts.Factor W act f)

/-- An isomorphism of fibres over the top map of a pullback square, at a named vertex. -/
theorem exists_fibreIso {X' X S' S : SSet.{u}} {t : X' ⟶ X} {p' : X' ⟶ S'} {q : X ⟶ S}
    {g : S' ⟶ S} (sq : IsPullback t p' q g) {s : S' _⦋0⦌} {v : S _⦋0⦌} (hs : g.app _ s = v) :
    ∃ e : (fibre p' s : SSet.{u}) ≅ (fibre q v : SSet.{u}),
      e.hom ≫ (fibre q v).ι = (fibre p' s).ι ≫ t := by
  subst hs
  exact ⟨fibreIsoOfIsPullback sq s, fibreIsoOfIsPullback_hom_ι sq s⟩

include hO in
/-- **The colimits of the free algebras exist and are preserved**, over a base change of a
presentably symmetric monoidal infinity-category. -/
theorem hasPreservedColimits_of_isPullback {C : SymmetricMonoidalInfinityCategory.{u}}
    (hC : C.IsPresentablySymmetricMonoidal.{w}) {top : X ⟶ C.total} {g : nerve B ⟶ NFin.{u}}
    (sq : IsPullback top p C.proj g) {b c : B} {m : ℕ} (ρ : Fin m → (b ⟶ c))
    (hb : g.app (op ⦋0⦌) (nerveEquiv.symm b) = NFin.pt m)
    (hc : g.app (op ⦋0⦌) (nerveEquiv.symm c) = NFin.pt 1)
    (hρ : ∀ i, g.app _ (nerve.edgeMk (ρ i)).edge = (NFin.rho m i).edge)
    (hsplit : (ActiveParts.split F ρ).IsEquivalence) {z : ActiveParts.Active W act c}
    (hz : IsInitial z) : HasPreservedColimits (O := O) p F ρ := by
  intro d d' hd
  let J := (activeBelow O W act b).FullSubcategory
  have hJ := countable_activeBelow (O := O) (W := W) (act := act) b
  have := hJ.1
  have := hJ.2
  obtain ⟨_, _⟩ := countable_active (W := W) (act := act) c
  have hp : IsCoCartesianFibration p :=
    C.isSymmetricMonoidal.isCoCartesianFibration.of_isPullback sq
  have hKs : ∀ n, Small.{w} ((nerve J).obj n) := fun n ↦
    have := countable_nerve_obj (C := J) n
    Countable.toSmall _
  have : ∀ v, Quasicategory (fibre C.proj v : SSet.{u}) :=
    haveI := C.isSymmetricMonoidal.isCoCartesianFibration.1; fun _ ↦ quasicategory_fibre _ _
  have := hp.1
  have hq : ∀ a : B, Quasicategory (fibre p (nerveEquiv.symm a) : SSet.{u}) :=
    fun _ ↦ quasicategory_fibre _ _
  obtain ⟨Eb, hEb⟩ := exists_fibreIso sq hb
  obtain ⟨Ec, hEc⟩ := exists_fibreIso sq hc
  refine ⟨?_, ?_⟩
  · obtain ⟨k, x, hk₀, hk⟩ := hC.fibre_colimits hKs _ (d ≫ Eb.hom)
    refine ⟨k ≫ Eb.inv, Eb.inv.app _ x, ?_, isColimitCocone_iff_isColimitCylinder.1
      (preservesColimitsOfShape_of_isIso Eb.inv k x hk)⟩
    rw [← Category.assoc, hk₀, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  intro t φ G hG
  have := hq b
  have := hq c
  have := hq t
  choose G' hG' using fun i ↦
    C.isSymmetricMonoidal.isCoCartesianFibration.exists_isAssociatedFunctor (NFin.rho.{u} m i)
  let E : J ⥤ ∀ _ : Fin m, ActiveParts.Active W act c :=
    toActive act ((Stage.top O W).obj b) ⋙ ActiveParts.split F ρ
  have : E.IsEquivalence := by
    have := isEquivalence_toActive.{0, u} act hO (not_isBottom_top O W b)
    exact @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ this hsplit
  have hcoord : ∀ i, AreEquivalentMaps (((DiagramShapes.ofFactors E ≫ d) ≫ Eb.hom) ≫ G' i)
      (piShape.proj _ i ≫ (d' ≫ Ec.hom)) := fun i ↦ by
    obtain ⟨H, hH⟩ := areNaturallyEquivalent_iff.1 (hd i
      (IsAssociatedFunctor.of_isPullback_named sq (nerve.edgeMk (ρ i)) (NFin.rho m i) (hρ i) hb hc
        hEb hEc (hG' i)))
    have h := (AreEquivalentMaps.of_homotopy H hH).postcomp Ec.hom
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at h
    have h' := DiagramShapes.areEquivalentMaps_ofFactors_comp E (d := d) (P := Eb.hom ≫ G' i)
      (j := i) (a := d' ≫ Ec.hom) h
    simpa only [Category.assoc] using h'
  obtain ⟨G₀, hG₀, hpres⟩ := hC.exists_preservesColimitOf_product_of_isPullback sq
    (L := fun _ : Fin m ↦ nerve (ActiveParts.Active W act c))
    (fun _ n ↦
      have := countable_nerve_obj (C := ActiveParts.Active W act c) n
      Countable.toSmall _) (fun _ ↦ ⟨nerveEquiv.symm z⟩)
    (fun _ ↦ DiagramShapes.isWeakEquivalence_toPt_nerve_of_isInitial hz)
    (π := fun i ↦ piShape.proj _ i) (fun n ↦ Function.bijective_id) (fun _ ↦ d' ≫ Ec.hom)
    hG' hb Eb hEb hcoord (nerve.edgeMk φ)
  obtain ⟨T, hT, hT₀, hT₁⟩ := hG₀
  have hG₀G := hG.areEquivalentMaps_of_transformation hp hT (a := 𝟙 _)
    (by rw [hT₀, Category.id_comp]) hT₁
  rw [Category.id_comp] at hG₀G
  exact (DiagramShapes.preservesColimitOf_of_ofFactors E hpres).congr_map hG₀G

end InfinityCat.SectionKan
