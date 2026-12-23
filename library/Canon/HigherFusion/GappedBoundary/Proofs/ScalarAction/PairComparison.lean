/-
Products with scalars compared along composition of bimodule categories.
-/
import Canon.FusionFieldTheory.Framed.Proofs.Converse.ArrowClasses
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.Whisker
import Canon.HigherFusion.GappedBoundary.Proofs.ScalarAction.FreeTransport
import Canon.HigherFusion.GappedBoundary.Proofs.ScalarAction.Horizontal
import Canon.Lemmas.HigherFusion.GappedBoundary.ScalarAction.InducedPair

/-!
# Scalars along composition of bimodule categories

Let `Q` be a composite of `M` and `N`. In a presentation, composition along objects takes pairs of
3-morphisms, read among the 2-morphisms with free ends, to the induced transformations, naturally
in all diagrams of induced functors. So if products with an endomorphism of the unit are
`z`-multiples on the identity of `M`, they are on that of `N`, when composition with `M` is
faithful and both categories of endofunctors have biproducts.

* `HigherFusion.isEquivalence_freePair`: pairs of composable 2-morphisms with free ends.
* `HigherFusion.eq_smul_of_composite`: the comparison.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace TensorCat
open MonoidalCategory CartesianMonoidalCategory
open FusionFieldTheory (threeFunctor isEquivalence_threeFunctor)
open TensorCat.TCPresentation (homSpaceArrow)
open scoped CategoryTheory.Prod

noncomputable section

namespace HigherFusion

universe u₁ u₂ u₃ u₄ u₅ v₁ v₂ v₃ v₄ v₅

/-- The composite of a pair with free ends, read on a diagram of witnesses. -/
theorem nonempty_iso_of_witnesses {J : Type u₁} [Category.{v₁} J] {W : Type u₂} [Category.{v₂} W]
    {V₁ : Type u₃} [Category.{v₃} V₁] {V₂ : Type u₄} [Category.{v₄} V₂] {V₃ : Type u₅}
    [Category.{v₅} V₃] (p₁ : W ⥤ V₁) (p₂ : W ⥤ V₂) (p₃ : W ⥤ V₃) [(p₁.prod' p₂).IsEquivalence]
    (Q₁ : J ⥤ V₁) (Q₂ : J ⥤ V₂) (Q₃ : J ⥤ V₃) (t : J → W)
    (a : ∀ j, p₁.obj (t j) ≅ Q₁.obj j) (b : ∀ j, p₂.obj (t j) ≅ Q₂.obj j)
    (c : ∀ j, p₃.obj (t j) ≅ Q₃.obj j)
    (h : ∀ {j j' : J} (s : j ⟶ j'), ∃ u : t j ⟶ t j',
      p₁.map u ≫ (a j').hom = (a j).hom ≫ Q₁.map s ∧
      p₂.map u ≫ (b j').hom = (b j).hom ≫ Q₂.map s ∧
      p₃.map u ≫ (c j').hom = (c j).hom ≫ Q₃.map s) :
    Nonempty (Q₁.prod' Q₂ ⋙ (p₁.prod' p₂).inv ⋙ p₃ ≅ Q₃) := by
  let E := (p₁.prod' p₂).asEquivalence
  let m := fun j =>
    (Iso.prod (a j) (b j) : E.functor.obj (t j) ≅ (Q₁.prod' Q₂).obj j)
  let ι := fun j => E.inverse.mapIso (m j).symm ≪≫ E.unitIso.symm.app (t j)
  refine ⟨NatIso.ofComponents (fun j => p₃.mapIso (ι j) ≪≫ c j) fun {j j'} s => ?_⟩
  obtain ⟨u, h₁, h₂, h₃⟩ := h s
  have hm : (Q₁.prod' Q₂).map s ≫ (m j').inv = (m j).inv ≫ E.functor.map u := by
    have hu : E.functor.map u ≫ (m j').hom = (m j).hom ≫ (Q₁.prod' Q₂).map s := Prod.ext h₁ h₂
    exact (Iso.comp_inv_eq _).2 (((Category.assoc _ _ _).trans
      ((congrArg ((m j).inv ≫ ·) hu).trans (Iso.inv_hom_id_assoc _ _))).symm)
  have hι : E.inverse.map ((Q₁.prod' Q₂).map s) ≫ (ι j').hom = (ι j).hom ≫ u := by
    have hn : E.inverse.map (E.functor.map u) ≫ E.unitInv.app (t j') =
        E.unitInv.app (t j) ≫ u := E.unitInv.naturality u
    change E.inverse.map _ ≫ E.inverse.map (m j').inv ≫ E.unitInv.app _ =
      (E.inverse.map (m j).inv ≫ E.unitInv.app _) ≫ u
    exact ((E.inverse.map_comp_assoc _ _ _).symm.trans (congrArg (fun r => E.inverse.map r ≫ _) hm)
      ).trans ((E.inverse.map_comp_assoc _ _ _).trans
        ((congrArg (_ ≫ ·) hn).trans (Category.assoc _ _ _).symm))
  change p₃.map (E.inverse.map ((Q₁.prod' Q₂).map s)) ≫
      p₃.map (ι j').hom ≫ (c j').hom = (p₃.map (ι j).hom ≫ (c j).hom) ≫ Q₃.map s
  rw [← p₃.map_comp_assoc, hι, p₃.map_comp_assoc, h₃, Category.assoc]

/-- Composition of pairs with given ends is composition of pairs with free ends. -/
theorem nonempty_iso_of_squares {W : Type u₂} [Category.{v₂} W] {W' : Type u₁} [Category.{v₁} W']
    {L₁ : Type u₃} [Category.{v₃} L₁] {L₂ : Type u₄} [Category.{v₄} L₂] {L₃ : Type u₅}
    [Category.{v₅} L₃] {V₁ : Type u₃} [Category.{v₃} V₁] {V₂ : Type u₄} [Category.{v₄} V₂]
    {V₃ : Type u₅} [Category.{v₅} V₃] (π₁ : W ⥤ L₁) (π₂ : W ⥤ L₂) (π₃ : W ⥤ L₃) (p₁ : W' ⥤ V₁)
    (p₂ : W' ⥤ V₂) (p₃ : W' ⥤ V₃) [(π₁.prod' π₂).IsEquivalence] [(p₁.prod' p₂).IsEquivalence]
    (U : W ⥤ W') (U₁ : L₁ ⥤ V₁) (U₂ : L₂ ⥤ V₂) (U₃ : L₃ ⥤ V₃) (h₁ : π₁ ⋙ U₁ = U ⋙ p₁)
    (h₂ : π₂ ⋙ U₂ = U ⋙ p₂) (h₃ : π₃ ⋙ U₃ = U ⋙ p₃) :
    Nonempty (((π₁.prod' π₂).inv ⋙ π₃) ⋙ U₃ ≅ U₁.prod U₂ ⋙ (p₁.prod' p₂).inv ⋙ p₃) :=
  ⟨Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (eqToIso h₃) ≪≫
    Functor.isoWhiskerLeft _ (Functor.isoWhiskerLeft U
      ((Functor.leftUnitor _).symm ≪≫
        Functor.isoWhiskerRight (p₁.prod' p₂).asEquivalence.unitIso _ ≪≫
        Functor.associator _ _ _)) ≪≫
    Functor.isoWhiskerLeft _ ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (eqToIso (show U ⋙ p₁.prod' p₂ = π₁.prod' π₂ ⋙ U₁.prod U₂ from
        congrArg₂ Functor.prod' h₁.symm h₂.symm)) _ ≪≫ Functor.associator _ _ _) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (π₁.prod' π₂).asEquivalence.counitIso _ ≪≫ Functor.leftUnitor _⟩

/-- Functors isomorphic in both factors give isomorphic pairs. -/
def pairCompositeIso {J : Type u₁} [Category.{v₁} J] {L₁ : Type u₂} [Category.{v₂} L₁]
    {L₂ : Type u₃}
    [Category.{v₃} L₂] {F F' : J ⥤ L₁} {G G' : J ⥤ L₂} (α : F ≅ F') (β : G ≅ G') :
    F.prod' G ≅ F'.prod' G' :=
  NatIso.ofComponents (fun i => Iso.prod (α.app i) (β.app i))
    fun r => Prod.ext (α.hom.naturality r) (β.hom.naturality r)

/-- Composition with given ends, carried to equivalent ends, is composition with free ends. -/
theorem nonempty_iso_of_transport {J : Type u₁} [Category.{v₁} J] {K : Type u₁} [Category.{v₁} K]
    {L₁ L₁' : Type u₃} [Category.{v₃} L₁] [Category.{v₃} L₁'] {L₂ L₂' : Type u₄}
    [Category.{v₄} L₂] [Category.{v₄} L₂'] {L₃ L₃' : Type u₅} [Category.{v₅} L₃]
    [Category.{v₅} L₃'] {V₁ : Type u₃} [Category.{v₃} V₁] {V₂ : Type u₄} [Category.{v₄} V₂]
    {V₃ : Type u₅} [Category.{v₅} V₃] (R₁ : J ⥤ L₁) (R₂ : J ⥤ L₂) {Θ₁ : L₁ ⥤ L₁'}
    {Θ₂ : L₂ ⥤ L₂'} {Θ₃ : L₃ ⥤ L₃'} (T : K ⥤ L₃) [(T ⋙ Θ₃).IsEquivalence] {U₁ : L₁ ⥤ V₁}
    {U₂ : L₂ ⥤ V₂} {U₃ : L₃ ⥤ V₃} {W₁ : L₁' ⥤ V₁} {W₂ : L₂' ⥤ V₂} {W₃ : L₃' ⥤ V₃}
    (v₁ : Θ₁ ⋙ W₁ ≅ U₁) (v₂ : Θ₂ ⋙ W₂ ≅ U₂) (v₃ : Θ₃ ⋙ W₃ ≅ U₃) {H : L₁' × L₂' ⥤ L₃'}
    {S : V₁ × V₂ ⥤ V₃} (κ : H ⋙ W₃ ≅ W₁.prod W₂ ⋙ S) {Φ : J ⥤ K}
    (ω : (R₁ ⋙ U₁).prod' (R₂ ⋙ U₂) ⋙ S ≅ Φ ⋙ T ⋙ U₃) :
    Nonempty (((R₁ ⋙ Θ₁).prod' (R₂ ⋙ Θ₂) ⋙ H ⋙ (T ⋙ Θ₃).inv) ⋙ T ⋙ U₃ ≅ Φ ⋙ T ⋙ U₃) :=
  ⟨Functor.isoWhiskerLeft _ (Functor.isoWhiskerLeft T v₃.symm) ≪≫
    Functor.isoWhiskerLeft ((R₁ ⋙ Θ₁).prod' (R₂ ⋙ Θ₂)) (Functor.isoWhiskerLeft H
      ((Functor.associator _ (T ⋙ Θ₃) W₃).symm ≪≫
        Functor.isoWhiskerRight (T ⋙ Θ₃).asEquivalence.counitIso W₃ ≪≫
        Functor.leftUnitor _)) ≪≫
    Functor.isoWhiskerLeft ((R₁ ⋙ Θ₁).prod' (R₂ ⋙ Θ₂)) κ ≪≫
    Functor.isoWhiskerRight (pairCompositeIso (Functor.isoWhiskerLeft R₁ v₁)
      (Functor.isoWhiskerLeft R₂ v₂)) S ≪≫ ω⟩

/-- Two maps of 1-uple simplicial spaces act as their composite. -/
theorem hoCat_map_map_map {U V W : NUpleSimplicialSpace.{0} 1} (F : U ⟶ V) (F' : V ⟶ W)
    {u u' : hoCat U} (r : u ⟶ u') :
    (hoCat.map F').map ((hoCat.map F).map r) = (hoCat.map (F ≫ F')).map r :=
  eq_of_heq (congr_arg_heq (fun H : hoCat U ⥤ hoCat W => H.map r) (hoCat.map_comp F F')).symm

/-- Pairs of composable 2-morphisms with free ends are witnesses with free ends. -/
theorem isEquivalence_freePair {X : NUpleSimplicialSpace.{0} 3} (hX : IsCompleteNFoldSegal X)
    (x y z : X.Obj) :
    ((hoCat.map ((curryMap (X.compFirst x y z)).app (op ⦋1⦌))).prod'
      (hoCat.map ((curryMap (X.compSecond x y z)).app (op ⦋1⦌)))).IsEquivalence := by
  have kX : ∀ M, SSet.KanComplex (X.obj M) := fun M => hX.2.1 M.unop
  have h₀ := (hX.1.compSpace x y z).curry_obj ⦋1⦌
  have h₁ := (hX.1.homSpace x y).curry_obj ⦋1⦌
  have h₂ := (hX.1.homSpace y z).curry_obj ⦋1⦌
  have := FusionFieldTheory.Core.isEquivalence_hoCatPair h₁ h₂
  let Φ := lift ((curryMap (X.compFirst x y z)).app (op ⦋1⦌))
    ((curryMap (X.compSecond x y z)).app (op ⦋1⦌))
  have : (hoCat.map Φ).IsEquivalence :=
    HoCatSanity.hoCat.map_isEquivalence_of_isNFoldSegal h₀ (isNFoldSegal_tensor h₁ h₂) Φ
      (isDwyerKanEquivalence_of_forall_isWeakEquivalence _
        (fun K => kanComplex_compSpace_obj kX x y z
          (op ((consFunctor 1).obj (⦋1⦌, K.unop))))
        (fun K =>
          have : SSet.KanComplex (((X.homSpace x y).curry _⦋1⦌).obj K) :=
            kanComplex_homSpace_obj kX x y (op ((consFunctor 1).obj (⦋1⦌, K.unop)))
          have : SSet.KanComplex (((X.homSpace y z).curry _⦋1⦌).obj K) :=
            kanComplex_homSpace_obj kX y z (op ((consFunctor 1).obj (⦋1⦌, K.unop)))
          kanComplex_tensor _ _)
        fun K => FusionFieldTheory.Colour.isWeakEquivalence_compEdges_app hX x y z
          (op ((consFunctor 1).obj (⦋1⦌, K.unop))))
  have e : hoCat.map Φ ⋙ FusionFieldTheory.Core.hoCatPair _ _ =
      (hoCat.map ((curryMap (X.compFirst x y z)).app (op ⦋1⦌))).prod'
        (hoCat.map ((curryMap (X.compSecond x y z)).app (op ⦋1⦌))) :=
    congrArg₂ Functor.prod' ((hoCat.map_comp _ _).symm.trans (congrArg hoCat.map (lift_fst _ _)))
      ((hoCat.map_comp _ _).symm.trans (congrArg hoCat.map (lift_snd _ _)))
  rw [← e]
  infer_instance

section Multiples

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}

/-- Composition at a witness takes products in one factor to products, given the statement on
witnesses. -/
theorem IsUnitMultiple.of_pair (hC : IsSymmetricMonoidalComplete A) {W : Type u₁} [Category.{v₁} W]
    {K : Type u₂} [Category.{v₂} K] {x y x' y' : (A.obj (1 : ℕ)).Obj}
    {f f' : ((A.obj (1 : ℕ)).homSpace x y).Obj} {h h' : ((A.obj (1 : ℕ)).homSpace x' y').Obj}
    (E₁ : W ⥤ hoCat (((A.obj (1 : ℕ)).homSpace x y).homSpace f f')) (E₂ : W ⥤ K)
    [(E₁.prod' E₂).IsEquivalence]
    (H : W ⥤ hoCat (((A.obj (1 : ℕ)).homSpace x' y').homSpace h h'))
    {a : hoCat (closedTwo (A.map (SegalGamma.unitHom (1 : ℕ))))} {φ : a ⟶ a}
    (hH : ∀ {p q : W} (w w' : p ⟶ q), E₂.map w = E₂.map w' →
      IsUnitMultiple φ (E₁.map w) (E₁.map w') → IsUnitMultiple φ (H.map w) (H.map w'))
    {g g'} {η θ : g ⟶ g'} (hη : IsUnitMultiple φ η θ) {l l' : K} (ξ : l ⟶ l') :
    IsUnitMultiple φ (H.map ((E₁.prod' E₂).inv.map (Prod.mkHom η ξ)))
      (H.map ((E₁.prod' E₂).inv.map (Prod.mkHom θ ξ))) := by
  let e := (E₁.prod' E₂).asEquivalence
  have hp : ∀ μ : g ⟶ g', (E₁.prod' E₂).map (e.inverse.map (Prod.mkHom μ ξ)) =
      e.counit.app _ ≫ Prod.mkHom μ ξ ≫ e.counitInv.app _ := fun μ => e.fun_inv_map _ _ _
  refine hH _ _ ((congrArg Prod.snd (hp η)).trans (congrArg Prod.snd (hp θ)).symm) ?_
  rw [show E₁.map ((E₁.prod' E₂).inv.map (Prod.mkHom η ξ)) = _ from congrArg Prod.fst (hp η),
    show E₁.map ((E₁.prod' E₂).inv.map (Prod.mkHom θ ξ)) = _ from congrArg Prod.fst (hp θ)]
  exact hη.comp hC _ _

variable (P : TCPresentation ℂ A) {B C D : FinTensorCat.{0, 0, 1} ℂ}
  {M : FinBimodCat ℂ B C} {N : FinBimodCat ℂ C D} {Q : FinBimodCat ℂ B D}

/-- A witness of a composite of bimodule categories, with sides equivalent to the three. -/
theorem exists_witness_one (c : FinBimodCat.Composite M N Q) :
    ∃ T : ((A.obj (1 : ℕ)).compSpace (P.obj B) (P.obj C) (P.obj D)).Obj,
      IsEquivalentObj (oneHom (A.obj (1 : ℕ)) (P.obj B) (P.obj C)) (P.one M)
          (objMap ((A.obj (1 : ℕ)).compFirst (P.obj B) (P.obj C) (P.obj D)) T) ∧
        IsEquivalentObj (oneHom (A.obj (1 : ℕ)) (P.obj C) (P.obj D)) (P.one N)
            (objMap ((A.obj (1 : ℕ)).compSecond (P.obj B) (P.obj C) (P.obj D)) T) ∧
          IsEquivalentObj (oneHom (A.obj (1 : ℕ)) (P.obj B) (P.obj D)) (P.one Q)
            (objMap ((A.obj (1 : ℕ)).compComposite (P.obj B) (P.obj C) (P.obj D)) T) := by
  obtain ⟨t, ⟨a, b, e, hinv, -⟩, -⟩ := P.composition B C D
  have eqv : ∀ {Y : NUpleSimplicialSpace.{0} 2} {u u' : Y.Obj}, IsCompleteNFoldSegal Y →
      ∀ r : (Y.homSpace u u').Obj, IsIso (hoCat.homMk r) → IsEquivalentObj Y u' u :=
    fun hY r hr => isEquivalentObj_of_hoCat_iso hY (@asIso _ _ _ _ _ hr).symm
  have hh := fun u v => isCompleteNFoldSegal_homSpace P.complete u v
  exact ⟨t ⟨M, N, Q, c⟩,
    eqv (hh _ _) _ (HigherCat.isIso_hoCat_homMk_of_isInvertibleArrow (hinv ⟨M, N, Q, c⟩).1),
    eqv (hh _ _) _ (HigherCat.isIso_hoCat_homMk_of_isInvertibleArrow (hinv ⟨M, N, Q, c⟩).2.1),
    eqv (hh _ _) _ (HigherCat.isIso_hoCat_homMk_of_isInvertibleArrow (hinv ⟨M, N, Q, c⟩).2.2)⟩

/-- Composition with free ends takes induced pairs to induced transformations, naturally. -/
theorem nonempty_iso_freeComposite (c : FinBimodCat.Composite M N Q)
    {J : Type 1} [Category.{1} J] {Φ₁ : J ⥤ (M ⟶ M)} {Φ₂ : J ⥤ (N ⟶ N)} {Φ₃ : J ⥤ (Q ⟶ Q)}
    (hΦ : SubThreeCat.IsInducedDiagram c c Φ₁ Φ₂ Φ₃) :
    haveI := isEquivalence_freePair P.complete (P.obj B) (P.obj C) (P.obj D)
    Nonempty ((Φ₁ ⋙ threeFunctor P M M ⋙ hoCat.map (homSpaceArrow _ (P.one M) (P.one M))).prod'
        (Φ₂ ⋙ threeFunctor P N N ⋙ hoCat.map (homSpaceArrow _ (P.one N) (P.one N))) ⋙
      ((hoCat.map ((curryMap ((A.obj (1 : ℕ)).compFirst (P.obj B) (P.obj C) (P.obj D))).app
          (op ⦋1⦌))).prod' (hoCat.map ((curryMap ((A.obj (1 : ℕ)).compSecond (P.obj B) (P.obj C)
          (P.obj D))).app (op ⦋1⦌)))).inv ⋙
        hoCat.map ((curryMap ((A.obj (1 : ℕ)).compComposite (P.obj B) (P.obj C) (P.obj D))).app
          (op ⦋1⦌)) ≅
      Φ₃ ⋙ threeFunctor P Q Q ⋙ hoCat.map (homSpaceArrow _ (P.one Q) (P.one Q))) := by
  obtain ⟨t, -, h3⟩ := P.composition B C D
  obtain ⟨t', ht'⟩ := h3 hΦ
  obtain ⟨a', b', c', hu⟩ := FusionFieldTheory.exists_natIso_of_isNaturalCompositeAt ht'
  have := isEquivalence_freePair P.complete (P.obj B) (P.obj C) (P.obj D)
  let VW := hoCat.map (homSpaceArrow _ (t ⟨M, N, Q, c⟩) (t ⟨M, N, Q, c⟩))
  refine nonempty_iso_of_witnesses _ _ _ _ _ _ (fun j => VW.obj (hoCat.mk (t' j))) a' b' c'
    fun {j j'} s => ?_
  obtain ⟨u, hu₁, hu₂, hu₃⟩ := hu s
  exact ⟨VW.map u,
    ((congrArg (· ≫ _) (hoCat_map_map_map _ _ u)).trans hu₁).trans
      (congrArg (_ ≫ ·) (hoCat.map_map_homMk _ _).symm),
    ((congrArg (· ≫ _) (hoCat_map_map_map _ _ u)).trans hu₂).trans
      (congrArg (_ ≫ ·) (hoCat.map_map_homMk _ _).symm),
    ((congrArg (· ≫ _) (hoCat_map_map_map _ _ u)).trans hu₃).trans
      (congrArg (_ ≫ ·) (hoCat.map_map_homMk _ _).symm)⟩

/-- The diagram of induced pairs, compared with composition at a witness, which does not
distinguish two products of `φ` with an identity. -/
theorem exists_pairComparison (c : FinBimodCat.Composite M N Q)
    {Φ : (M ⟶ M) × (N ⟶ N) ⥤ (Q ⟶ Q)}
    (hΦ : SubThreeCat.IsInducedDiagram c c (CategoryTheory.Prod.fst _ _)
      (CategoryTheory.Prod.snd _ _) Φ)
    {a : hoCat (closedTwo (A.map (SegalGamma.unitHom (1 : ℕ))))} {φ : a ⟶ a}
    {z : ℂ} (hM : IsUnitMultiple φ ((threeFunctor P M M).map (𝟙 (𝟙 M)))
      ((threeFunctor P M M).map (z • 𝟙 (𝟙 M))))
    {ε : (𝟙 N) ⟶ 𝟙 N}
    (hN : IsUnitMultiple φ ((threeFunctor P N N).map (𝟙 (𝟙 N))) ((threeFunctor P N N).map ε)) :
    ∃ G : (M ⟶ M) × (N ⟶ N) ⥤ (Q ⟶ Q),
      Nonempty (G ⋙ threeFunctor P Q Q ⋙ hoCat.map (homSpaceArrow _ (P.one Q) (P.one Q)) ≅
        Φ ⋙ threeFunctor P Q Q ⋙ hoCat.map (homSpaceArrow _ (P.one Q) (P.one Q))) ∧
      G.map (Prod.mkHom (z • 𝟙 (𝟙 M)) (𝟙 (𝟙 N)) : (𝟙 M, 𝟙 N) ⟶ (𝟙 M, 𝟙 N)) =
        G.map (Prod.mkHom (𝟙 (𝟙 M)) ε : (𝟙 M, 𝟙 N) ⟶ (𝟙 M, 𝟙 N)) := by
  obtain ⟨T, e₁, e₂, e₃⟩ := exists_witness_one P c
  have hX : IsCompleteNFoldSegal (A.obj (1 : ℕ)) := P.complete
  have hh := fun u v => isCompleteNFoldSegal_homSpace hX u v
  let F₁ := (A.obj (1 : ℕ)).compFirst (P.obj B) (P.obj C) (P.obj D)
  let F₂ := (A.obj (1 : ℕ)).compSecond (P.obj B) (P.obj C) (P.obj D)
  let F₃ := (A.obj (1 : ℕ)).compComposite (P.obj B) (P.obj C) (P.obj D)
  let π₁ := hoCat.map (homSpaceMap F₁ T T)
  let π₂ := hoCat.map (homSpaceMap F₂ T T)
  let π₃ := hoCat.map (homSpaceMap F₃ T T)
  let p₁ := hoCat.map ((curryMap F₁).app (op ⦋1⦌))
  let p₂ := hoCat.map ((curryMap F₂).app (op ⦋1⦌))
  let p₃ := hoCat.map ((curryMap F₃).app (op ⦋1⦌))
  have : (π₁.prod' π₂).IsEquivalence :=
    FusionFieldTheory.Colour.isEquivalence_witnessHomPair hX _ _ _ T T
  have : (p₁.prod' p₂).IsEquivalence := isEquivalence_freePair hX _ _ _
  obtain ⟨ω⟩ := nonempty_iso_freeComposite P c hΦ
  obtain ⟨Θ₁, eΘ₁, ⟨v₁⟩, hm₁⟩ := exists_freeTransport P.monoidal e₁
  obtain ⟨Θ₂, eΘ₂, ⟨v₂⟩, hm₂⟩ := exists_freeTransport P.monoidal e₂
  obtain ⟨Θ₃, eΘ₃, ⟨v₃⟩, -⟩ := exists_freeTransport P.monoidal e₃
  have sq : ∀ {Y Y' : NUpleSimplicialSpace.{0} 2} (F : Y ⟶ Y') (u : Y.Obj),
      hoCat.map (homSpaceMap F u u) ⋙ hoCat.map (homSpaceArrow Y' (objMap F u) (objMap F u)) =
        hoCat.map (homSpaceArrow Y u u) ⋙ hoCat.map ((curryMap F).app (op ⦋1⦌)) := fun F u => by
    rw [← hoCat.map_comp, ← hoCat.map_comp, ← homSpaceMapOfEq_rfl,
      homSpaceMapOfEq_comp_homSpaceArrow]
  obtain ⟨κ⟩ := nonempty_iso_of_squares π₁ π₂ π₃ p₁ p₂ p₃ (hoCat.map (homSpaceArrow _ T T)) _ _ _
    (sq F₁ T) (sq F₂ T) (sq F₃ T)
  have := isEquivalence_threeFunctor P Q Q
  let T₃ := threeFunctor P Q Q ⋙ Θ₃
  let R := ((CategoryTheory.Prod.fst (M ⟶ M) (N ⟶ N) ⋙ threeFunctor P M M) ⋙ Θ₁).prod'
    ((CategoryTheory.Prod.snd (M ⟶ M) (N ⟶ N) ⋙ threeFunctor P N N) ⋙ Θ₂)
  let H := (π₁.prod' π₂).inv ⋙ π₃
  let G : (M ⟶ M) × (N ⟶ N) ⥤ (Q ⟶ Q) := R ⋙ H ⋙ T₃.inv
  let Λ := threeFunctor P Q Q ⋙ hoCat.map (homSpaceArrow _ (P.one Q) (P.one Q))
  let W₃ := hoCat.map (homSpaceArrow _ (objMap F₃ T) (objMap F₃ T))
  obtain ⟨χ⟩ : Nonempty (G ⋙ Λ ≅ Φ ⋙ Λ) :=
    nonempty_iso_of_transport (CategoryTheory.Prod.fst (M ⟶ M) (N ⟶ N) ⋙ threeFunctor P M M)
      (CategoryTheory.Prod.snd (M ⟶ M) (N ⟶ N) ⋙ threeFunctor P N N) (threeFunctor P Q Q)
      v₁ v₂ v₃ κ ω
  refine ⟨G, ⟨χ⟩, ?_⟩
  let e : (𝟙 M, 𝟙 N) ⟶ (𝟙 M, 𝟙 N) := Prod.mkHom (z • 𝟙 _) (𝟙 _)
  let e' : (𝟙 M, 𝟙 N) ⟶ (𝟙 M, 𝟙 N) := Prod.mkHom (𝟙 _) ε
  -- both are the product of `φ` with the identity
  change G.map e = G.map e'
  refine congrArg T₃.inv.map ?_
  have h₁ := hm₁ φ _ _ hM
  have h₂ := hm₂ φ _ _ hN
  have one₁ : IsUnitMultiple φ (H.map (Prod.mkHom (Θ₁.map ((threeFunctor P M M).map (𝟙 (𝟙 M))))
      (Θ₂.map ((threeFunctor P N N).map (𝟙 (𝟙 N)))))) (H.map (R.map e)) :=
    IsUnitMultiple.of_pair P.monoidal π₁ π₂ π₃
      (fun w w' => (isUnitMultiple_horizontal P.monoidal rfl rfl rfl rfl rfl rfl w w' φ).1) h₁ _
  have swap : ∀ {p q} (w w' : p ⟶ q), π₁.map w = π₁.map w' →
      IsUnitMultiple φ (π₂.map w) (π₂.map w') → IsUnitMultiple φ (π₃.map w) (π₃.map w') :=
    fun w w' => (isUnitMultiple_horizontal P.monoidal rfl rfl rfl rfl rfl rfl w w' φ).2
  let ec := (π₁.prod' π₂).asEquivalence
  have hp : ∀ {u u'} (r : u ⟶ u'), (π₁.prod' π₂).map (ec.inverse.map r) =
      ec.counit.app _ ≫ r ≫ ec.counitInv.app _ := fun r => ec.fun_inv_map _ _ r
  have one₂ : IsUnitMultiple φ (H.map (Prod.mkHom (Θ₁.map ((threeFunctor P M M).map (𝟙 (𝟙 M))))
      (Θ₂.map ((threeFunctor P N N).map (𝟙 (𝟙 N)))))) (H.map (R.map e')) := by
    refine swap _ _ ((congrArg Prod.fst (hp _)).trans (congrArg Prod.fst (hp (R.map e'))).symm) ?_
    rw [show π₂.map ((π₁.prod' π₂).inv.map (Prod.mkHom
        (Θ₁.map ((threeFunctor P M M).map (𝟙 (𝟙 M))))
        (Θ₂.map ((threeFunctor P N N).map (𝟙 (𝟙 N)))))) = _ from congrArg Prod.snd (hp _),
      show π₂.map ((π₁.prod' π₂).inv.map (R.map e')) = _ from
        congrArg Prod.snd (hp (R.map e'))]
    exact h₂.comp P.monoidal _ _
  exact one₁.unique P.monoidal one₂

/-- **Scalars along composition.** -/
theorem eq_smul_of_composite (c : FinBimodCat.Composite M N Q)
    [Limits.HasBinaryBiproducts (M ⟶ M)] [Limits.HasBinaryBiproducts (N ⟶ N)]
    (faith : ∀ β : (𝟙 N) ⟶ 𝟙 N,
      (∀ m n, (c.functor.functor.obj m).map (β.1.app n) = 0) → β = 0)
    {a : hoCat (closedTwo (A.map (SegalGamma.unitHom (1 : ℕ))))} {φ : a ⟶ a}
    {z : ℂ} (hM : IsUnitMultiple φ ((threeFunctor P M M).map (𝟙 (𝟙 M)))
      ((threeFunctor P M M).map (z • 𝟙 (𝟙 M))))
    {ε : (𝟙 N) ⟶ 𝟙 N}
    (hN : IsUnitMultiple φ ((threeFunctor P N N).map (𝟙 (𝟙 N))) ((threeFunctor P N N).map ε)) :
    ε = z • 𝟙 _ := by
  obtain ⟨Φ, hΦ, addl, addr, smull, smulr, hfaith⟩ := exists_inducedPairFunctor c c
  obtain ⟨G, ⟨χ⟩, hG⟩ := exists_pairComparison P c hΦ hM hN
  have := isEquivalence_threeFunctor P Q Q
  have hh := fun u v => isCompleteNFoldSegal_homSpace P.complete u v
  let Λ := threeFunctor P Q Q ⋙ hoCat.map (homSpaceArrow _ (P.one Q) (P.one Q))
  have hlift : LiftsConjugates Λ :=
    LiftsConjugates.fullyFaithful_comp (liftsConjugates_homSpaceArrow (hh _ _) _ _) _
  have hzero : DetectsZero Λ := detectsZero_homSpaceArrow (hh _ _) _ _ (threeFunctor P Q Q)
  -- the two doubles
  have hzl : ∀ {F F' : M ⟶ M} {G G' : N ⟶ N} (β : G ⟶ G'),
      Φ.map (Prod.mkHom (0 : F ⟶ F') β) = 0 := fun β => by
    simpa using addl 0 0 β
  have hzr : ∀ {F F' : M ⟶ M} {G G' : N ⟶ N} (α : F ⟶ F'),
      Φ.map (Prod.mkHom α (0 : G ⟶ G')) = 0 := fun α => by
    simpa using addr α 0 0
  let j : (M ⟶ M) × (N ⟶ N) := (𝟙 M, 𝟙 N)
  let o : j ⟶ j := Prod.mkHom 0 (𝟙 _)
  let o' : j ⟶ j := Prod.mkHom (𝟙 _) 0
  let e : j ⟶ j := Prod.mkHom (z • 𝟙 _) (𝟙 _)
  let e' : j ⟶ j := Prod.mkHom (𝟙 _) ε
  let d : Doubling o e :=
    { double := (𝟙 M ⊞ 𝟙 M, 𝟙 N)
      inl := Prod.mkHom Limits.biprod.inl (𝟙 _)
      inr := Prod.mkHom Limits.biprod.inr (𝟙 _)
      fst := Prod.mkHom Limits.biprod.fst (𝟙 _)
      snd := Prod.mkHom Limits.biprod.snd (𝟙 _)
      diag := Prod.mkHom (Limits.biprod.map (z • 𝟙 _) (𝟙 _)) (𝟙 _)
      inl_fst := by ext <;> simp [j]
      inr_snd := by ext <;> simp [j]
      inl_snd := by ext <;> simp [j, o]
      inr_fst := by ext <;> simp [j, o]
      inl_diag := by ext <;> simp [j, e]
      inr_diag := by ext <;> simp [j] }
  let d' : Doubling o' e' :=
    { double := (𝟙 M, 𝟙 N ⊞ 𝟙 N)
      inl := Prod.mkHom (𝟙 _) Limits.biprod.inl
      inr := Prod.mkHom (𝟙 _) Limits.biprod.inr
      fst := Prod.mkHom (𝟙 _) Limits.biprod.fst
      snd := Prod.mkHom (𝟙 _) Limits.biprod.snd
      diag := Prod.mkHom (𝟙 _) (Limits.biprod.map ε (𝟙 _))
      inl_fst := by ext <;> simp [j]
      inr_snd := by ext <;> simp [j]
      inl_snd := by ext <;> simp [j, o']
      inr_fst := by ext <;> simp [j, o']
      inl_diag := by ext <;> simp [j, e']
      inr_diag := by ext <;> simp [j] }
  have hd : Φ.map (d.fst ≫ d.inl) + Φ.map (d.snd ≫ d.inr) = 𝟙 _ := by
    refine ((addl _ _ _).symm.trans ?_).trans (Φ.map_id _)
    exact congrArg Φ.map (Prod.ext Limits.biprod.total (Category.comp_id _))
  have hd' : Φ.map (d'.fst ≫ d'.inl) + Φ.map (d'.snd ≫ d'.inr) = 𝟙 _ := by
    refine ((addr _ _ _).symm.trans ?_).trans (Φ.map_id _)
    exact congrArg Φ.map (Prod.ext (Category.comp_id _) Limits.biprod.total)
  have key := eq_smul_of_doublings hlift hzero χ (hzl _) (hzr _) d hd d' hd' hG z
    ((smull z _ _).trans (congrArg (z • ·) (Φ.map_id j)))
  refine sub_eq_zero.1 (faith _ fun m n => hfaith (F := 𝟙 M) _ ?_ m n)
  have := addr (𝟙 (𝟙 M)) (ε - z • 𝟙 _) (z • 𝟙 _)
  rw [sub_add_cancel, key, smulr, show Φ.map (Prod.mkHom (𝟙 (𝟙 M)) (𝟙 (𝟙 N))) = 𝟙 _ from
    Φ.map_id j] at this
  exact (add_eq_right.1 this.symm)

end Multiples

end HigherFusion

end
