/-
The associator of two left whiskers as an invertible 2-morphism.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.Associators
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.HassocTransformation
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalWhiskers.LeftAssociator

/-!
# The associator of two left whiskers as a 2-morphism

For presentations of fused vacuum sectors that are natural and multiplicative, the associators of
two left whiskers are natural and respect tensor products, so they form an invertible 2-morphism.

## Main results

* `FieldTheoryResults.ConformalNets.Operations.whiskerAssocLeftIso_comparison`: the associator respects
  comparisons with tensor products.
* `FieldTheoryResults.ConformalNets.Operations.whiskerAssocLeftIso_isTwoIso`: the invertible 2-morphism.
-/

open CategoryTheory MonoidalCategory ConformalNet VonNeumannAlgebra
open FieldTheoryResults.ConcreteTwoCategory (smc lift fst snd)

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar
  FiniteNet.monoidalCategory FiniteNet.symmetricCategory DefectObj.monoidalCategory
  DefectObj.symmetricCategory SectorObj.monoidalCategory SectorObj.symmetricCategory
  DefectObj.srcBraided DefectObj.tgtBraided SectorObj.upperBraided SectorObj.lowerBraided
  Operations.compBraided ConcreteTwoCategory.liftBraided

namespace Operations

open SectorObj (upperFunctor lowerFunctor)

variable (O : Operations) (M : O.MiddleSplitting)

/-- Equal arguments have equal left whiskers. -/
theorem whiskerLeftMap_congr {Y Y' : DefectObj} {H H' : SectorObj} {e : Y.tgt = H.src}
    {e' : Y'.tgt = H'.src} {g g' : Y ⟶ Y'} {f f' : H ⟶ H'} (hg : g = g') (hf : f = f')
    (w : g.tgt ≫ eqToHom e' = eqToHom e ≫ f.src)
    (w' : g'.tgt ≫ eqToHom e' = eqToHom e ≫ f'.src) :
    O.whiskerLeftMap e e' g f w = O.whiskerLeftMap e e' g' f' w' := by
  subst hg hf
  rfl

/-- The left whisker of two isomorphisms is an isomorphism. -/
theorem isIso_whiskerLeftMap {Y Y' : DefectObj} {H H' : SectorObj} (e : Y.tgt = H.src)
    (e' : Y'.tgt = H'.src) (g : Y ⟶ Y') (f : H ⟶ H') [IsIso f]
    (w : g.tgt ≫ eqToHom e' = eqToHom e ≫ f.src) : IsIso (O.whiskerLeftMap e e' g f w) :=
  have : IsIso g := IsGroupoid.all_isIso _
  (O.whiskerLeftFunctor.mapIso (StrictPullback.isoMk (F := DefectObj.tgtFunctor)
    (G := upperFunctor ⋙ DefectObj.srcFunctor) (x := ⟨Y, H, e⟩) (y := ⟨Y', H', e'⟩) (asIso g)
    (asIso f) w)).isIso_hom

/-- **The associator of two left whiskers respects comparisons**: on tensor products it is the
tensor product of the associators, for comparisons given on whiskers and composites. -/
theorem whiskerAssocLeftIso_comparison {p₀ : O.PresentationFamily}
    (hn : O.IsNaturalFamily p₀) (hm : O.IsMultiplicativeFamily M p₀)
    {X Y X' Y' P Q : DefectObj} {H H' R : SectorObj} (e₁ : X.tgt = Y.src)
    (e₂ : Y.tgt = H.src) (e₁' : X'.tgt = Y'.src) (e₂' : Y'.tgt = H'.src) (p : P.tgt = Q.src)
    (q : Q.tgt = R.src) (f : DefectObj.tensor X X' ⟶ P) (g : DefectObj.tensor Y Y' ⟶ Q)
    (h : SectorObj.tensor H H' ⟶ R)
    (w₁ : f.tgt ≫ eqToHom p = eqToHom (tensor_composable e₁ e₁') ≫ g.src)
    (w₂ : g.tgt ≫ eqToHom q = eqToHom (tensor_leftWhiskerable e₂ e₂') ≫ h.src)
    (a : DefectObj.tensor (O.compObj X Y e₁) (O.compObj X' Y' e₁') ⟶ O.compObj P Q p)
    (ha : O.splitTensor e₁ e₁' ≫ a = O.compMap (tensor_composable e₁ e₁') p f g w₁)
    (b : SectorObj.tensor (O.whiskerLeftObj Y H e₂) (O.whiskerLeftObj Y' H' e₂') ⟶
      O.whiskerLeftObj Q R q)
    (hb : O.splitWhiskerLeft M e₂ e₂' ≫ b =
      O.whiskerLeftMap (tensor_leftWhiskerable e₂ e₂') q g h w₂)
    (wa : a.tgt ≫ eqToHom q = eqToHom (tensor_leftWhiskerable (Y := O.compObj X Y e₁)
      (Y' := O.compObj X' Y' e₁') e₂ e₂') ≫ h.src)
    (wb : f.tgt ≫ eqToHom p = eqToHom (tensor_leftWhiskerable (H := O.whiskerLeftObj Y H e₂)
      (H' := O.whiskerLeftObj Y' H' e₂') e₁ e₁') ≫ b.src)
    (d : SectorObj.tensor (O.whiskerLeftObj X (O.whiskerLeftObj Y H e₂) e₁)
        (O.whiskerLeftObj X' (O.whiskerLeftObj Y' H' e₂') e₁') ⟶
      O.whiskerLeftObj P (O.whiskerLeftObj Q R q) p)
    (hd : O.splitWhiskerLeft M (H := O.whiskerLeftObj Y H e₂)
        (H' := O.whiskerLeftObj Y' H' e₂') e₁ e₁' ≫ d =
      O.whiskerLeftMap (H' := O.whiskerLeftObj Q R q)
        (tensor_leftWhiskerable (H := O.whiskerLeftObj Y H e₂)
          (H' := O.whiskerLeftObj Y' H' e₂') e₁ e₁') p f b wb) :
    O.whiskerLeftMap (Y' := O.compObj P Q p)
          (tensor_leftWhiskerable (Y := O.compObj X Y e₁) (Y' := O.compObj X' Y' e₁') e₂ e₂') q
          a h wa ≫
        (whiskerAssocLeftIso p₀ P Q R p q).hom =
      O.splitWhiskerLeft M (Y := O.compObj X Y e₁) (Y' := O.compObj X' Y' e₁') e₂ e₂' ≫
        SectorObj.tensorMap (whiskerAssocLeftIso p₀ X Y H e₁ e₂).hom
          (whiskerAssocLeftIso p₀ X' Y' H' e₁' e₂').hom ≫ d := by
  let s₁ := O.splitTensor e₁ e₁'
  let s₂ := O.splitWhiskerLeft M e₂ e₂'
  let K := tensor_leftWhiskerable (Y := O.compObj X Y e₁) (Y' := O.compObj X' Y' e₁') e₂ e₂'
  let L := tensor_leftWhiskerable (H := O.whiskerLeftObj Y H e₂)
    (H' := O.whiskerLeftObj Y' H' e₂') e₁ e₁'
  let T := tensor_leftWhiskerable e₂ e₂'
  let T' := tensor_composable e₁ e₁'
  have hs₁ : s₁.tgt = NetIso.id _ := O.splitTensor_tgt e₁ e₁'
  have hs₂ : SectorHom.src s₂ = NetIso.id _ :=
    (congrArg DefectHom.src (O.upper_splitWhiskerLeft M e₂ e₂')).trans (O.splitTensor_src _ _)
  have v₁ : s₁.tgt ≫ eqToHom K = eqToHom T ≫ SectorHom.src (𝟙 (SectorObj.tensor H H')) := by
    rw [hs₁]
    exact ((Category.id_comp _).trans (Category.comp_id _).symm)
  have v₂ : DefectHom.tgt (𝟙 (DefectObj.tensor X X')) ≫ eqToHom L =
      eqToHom T' ≫ SectorHom.src s₂ := by
    rw [hs₂]
    exact ((Category.id_comp _).trans (Category.comp_id _).symm)
  let P₀ := O.compObj (DefectObj.tensor X X') (DefectObj.tensor Y Y') T'
  have := O.isIso_whiskerLeftMap (Y := P₀) T K s₁ (𝟙 (SectorObj.tensor H H')) v₁
  rw [← cancel_epi (O.whiskerLeftMap (Y := P₀) T K s₁ (𝟙 (SectorObj.tensor H H')) v₁),
    ← Category.assoc,
    ← O.whiskerLeftMap_comp (Y := P₀) (Y'' := O.compObj P Q p)
      T K q s₁ (𝟙 (SectorObj.tensor H H')) a h v₁ wa (by
        rw [ha, Category.id_comp]
        exact w₂)]
  have ht := O.whiskerAssocLeftIso_tensor M hm e₁ e₂ e₁' e₂' v₂ v₁
  have w₃ : f.tgt ≫ eqToHom p = eqToHom T' ≫ SectorHom.src (O.whiskerLeftMap T q g h w₂) :=
    w₁.trans (congrArg (CategoryStruct.comp _) (congrArg DefectHom.src
      (O.upper_whiskerLeftMap T q g h w₂)).symm)
  have hN := O.whiskerAssocLeftIso_natural hn (X := DefectObj.tensor X X')
    (Y := DefectObj.tensor Y Y') (H := SectorObj.tensor H H')
    (X' := P) (Y' := Q) (H' := R) T' T p q f g h w₁ w₂ w₃
  rw [← Category.assoc, ← Category.assoc] at ht
  calc
    _ = O.whiskerLeftMap (Y := P₀) (Y' := O.compObj P Q p) T q
          (O.compMap T' p f g w₁) h w₂ ≫ (whiskerAssocLeftIso p₀ P Q R p q).hom := by
      exact congrArg (· ≫ _) (O.whiskerLeftMap_congr ha (Category.id_comp h) _ _)
    _ = (whiskerAssocLeftIso p₀ (DefectObj.tensor X X') (DefectObj.tensor Y Y')
            (SectorObj.tensor H H') T' T).hom ≫
          O.whiskerLeftMap
            (H := O.whiskerLeftObj (DefectObj.tensor Y Y') (SectorObj.tensor H H') T)
            (H' := O.whiskerLeftObj Q R q) T' p f (O.whiskerLeftMap T q g h w₂) w₃ := hN
    _ = (whiskerAssocLeftIso p₀ (DefectObj.tensor X X') (DefectObj.tensor Y Y')
            (SectorObj.tensor H H') T' T).hom ≫
          O.whiskerLeftMap
              (H := O.whiskerLeftObj (DefectObj.tensor Y Y') (SectorObj.tensor H H') T)
              T' L (𝟙 (DefectObj.tensor X X')) s₂ v₂ ≫
            O.whiskerLeftMap (H' := O.whiskerLeftObj Q R q) L p f b wb := by
      refine congrArg (_ ≫ ·) ?_
      rw [← O.whiskerLeftMap_comp
          (H := O.whiskerLeftObj (DefectObj.tensor Y Y') (SectorObj.tensor H H') T)
          (H'' := O.whiskerLeftObj Q R q) T' L p (𝟙 (DefectObj.tensor X X')) s₂ f b v₂ wb (by
        rw [hb, Category.id_comp]
        exact w₃)]
      exact O.whiskerLeftMap_congr (Category.id_comp f).symm hb.symm _ _
    _ = _ := by
      rw [← hd, ← Category.assoc, ← Category.assoc, ← Category.assoc, ht]
      simp only [Category.assoc]
      rfl

/-- The source of a sector on its upper side is an isofibration onto nets. -/
theorem isIsofibration_upperSource : IsIsofibration (netCells.s₁ ≫ netCells.s₀).toFunctor :=
  inferInstanceAs (IsIsofibration (upperFunctor ⋙ DefectObj.srcFunctor))

attribute [local instance] isIsofibration_upperSource

/-- Two composable defects with a sector on their black side. -/
abbrev LeftTriples : Type 1 :=
  StrictPullback
    (StrictPullback.π₂ DefectObj.tgtFunctor DefectObj.srcFunctor ⋙ DefectObj.tgtFunctor)
    (upperFunctor ⋙ DefectObj.srcFunctor)

/-- Composable defects with a sector on their black side, as an object. -/
abbrev leftTriples : smc.{1, 0}.Obj :=
  ConcreteTwoCategory.pullback (snd netCells.t₀ netCells.s₀ ≫ netCells.t₀)
    (netCells.s₁ ≫ netCells.s₀)

/-- The two defects. -/
abbrev leftTriplePair : leftTriples ⟶ netCells.H :=
  fst (snd netCells.t₀ netCells.s₀ ≫ netCells.t₀) (netCells.s₁ ≫ netCells.s₀)

/-- The sector. -/
abbrev leftTripleLast : leftTriples ⟶ netCells.C₂ :=
  snd (snd netCells.t₀ netCells.s₀ ≫ netCells.t₀) (netCells.s₁ ≫ netCells.s₀)

open StrictPullback (tensorIso) in
open Functor.LaxMonoidal (μ) in
set_option maxHeartbeats 3200000 in
-- the composites of lifts into pairs with one image make the unifications slow
/-- **The associator of two left whiskers is an invertible 2-morphism.** -/
theorem whiskerAssocLeftIso_isTwoIso {p₀ : O.PresentationFamily} (hn : O.IsNaturalFamily p₀)
    (hm : O.IsMultiplicativeFamily M p₀)
    (wL : (leftTriplePair ≫ O.compHom) ≫ netCells.t₀ =
      leftTripleLast ≫ netCells.s₁ ≫ netCells.s₀)
    (wN : (leftTriplePair ≫ snd netCells.t₀ netCells.s₀) ≫ netCells.t₀ =
      leftTripleLast ≫ netCells.s₁ ≫ netCells.s₀)
    (wM : (leftTriplePair ≫ fst netCells.t₀ netCells.s₀) ≫ netCells.t₀ =
      ((lift (leftTriplePair ≫ snd netCells.t₀ netCells.s₀) leftTripleLast wN :
          leftTriples ⟶ netCells.L) ≫ O.whiskerLeftHom M) ≫ netCells.s₁ ≫ netCells.s₀) :
    ConcreteTwoCategory.IsTwoIso
      ((lift (leftTriplePair ≫ O.compHom) leftTripleLast wL : leftTriples ⟶ netCells.L) ≫
        O.whiskerLeftHom M)
      ((lift (leftTriplePair ≫ fst netCells.t₀ netCells.s₀)
          ((lift (leftTriplePair ≫ snd netCells.t₀ netCells.s₀) leftTripleLast
            wN : leftTriples ⟶ netCells.L) ≫ O.whiskerLeftHom M) wM : leftTriples ⟶ netCells.L) ≫
        O.whiskerLeftHom M)
      fun x => whiskerAssocLeftIso p₀ x.fst.fst x.fst.snd x.snd x.fst.eq x.eq := by
  refine ConcreteTwoCategory.isTwoIso_smc _ _ _ (fun {x y} m =>
    O.whiskerAssocLeftIso_natural hn (X := x.fst.fst) (Y := x.fst.snd) (H := x.snd)
      (X' := y.fst.fst) (Y' := y.fst.snd) (H' := y.snd) x.fst.eq x.eq y.fst.eq y.eq m.fst.fst
      m.fst.snd m.snd m.fst.w m.w ?_) ?_
  · exact m.fst.w.trans (congrArg (CategoryStruct.comp _) (congrArg DefectHom.src
      (O.upper_whiskerLeftMap x.eq y.eq m.fst.snd m.snd m.w)).symm)
  let hL : leftTriples ⟶ netCells.L := lift (leftTriplePair ≫ O.compHom) leftTripleLast wL
  let hN : leftTriples ⟶ netCells.L :=
    lift (leftTriplePair ≫ snd netCells.t₀ netCells.s₀) leftTripleLast wN
  let hM : leftTriples ⟶ netCells.L :=
    lift (leftTriplePair ≫ fst netCells.t₀ netCells.s₀) (hN ≫ O.whiskerLeftHom M) wM
  let L : LeftTriples ⥤ LeftWhiskerPairs := hL.toFunctor
  let N : LeftTriples ⥤ LeftWhiskerPairs := hN.toFunctor
  let K : LeftTriples ⥤ LeftWhiskerPairs := hM.toFunctor
  let : L.Braided := hL.str
  let : N.Braided := hN.str
  let : K.Braided := hM.str
  let : O.whiskerLeftFunctor.Braided := O.whiskerLeftBraided M
  let p₁ := StrictPullback.π₁
    (StrictPullback.π₂ DefectObj.tgtFunctor DefectObj.srcFunctor ⋙ DefectObj.tgtFunctor)
    (upperFunctor ⋙ DefectObj.srcFunctor)
  let p₂ := StrictPullback.π₂
    (StrictPullback.π₂ DefectObj.tgtFunctor DefectObj.srcFunctor ⋙ DefectObj.tgtFunctor)
    (upperFunctor ⋙ DefectObj.srcFunctor)
  have sL : (⟨(p₁ ⋙ O.compFunctor) ⋙ DefectObj.tgtFunctor, inferInstance⟩ :
      Σ J : LeftTriples ⥤ FiniteNet, J.Braided) =
      ⟨p₂ ⋙ upperFunctor ⋙ DefectObj.srcFunctor, inferInstance⟩ :=
    congrArg (fun k : leftTriples ⟶ netCells.C₀ => (⟨k.toFunctor, k.str⟩ :
      Σ J : LeftTriples ⥤ FiniteNet, J.Braided)) wL
  have sN : (⟨(p₁ ⋙ StrictPullback.π₂ DefectObj.tgtFunctor DefectObj.srcFunctor) ⋙
      DefectObj.tgtFunctor, inferInstance⟩ : Σ J : LeftTriples ⥤ FiniteNet, J.Braided) =
      ⟨p₂ ⋙ upperFunctor ⋙ DefectObj.srcFunctor, inferInstance⟩ :=
    congrArg (fun k : leftTriples ⟶ netCells.C₀ => (⟨k.toFunctor, k.str⟩ :
      Σ J : LeftTriples ⥤ FiniteNet, J.Braided)) wN
  have sM : (⟨(p₁ ⋙ StrictPullback.π₁ DefectObj.tgtFunctor DefectObj.srcFunctor) ⋙
      DefectObj.tgtFunctor, inferInstance⟩ : Σ J : LeftTriples ⥤ FiniteNet, J.Braided) =
      ⟨(N ⋙ O.whiskerLeftFunctor) ⋙ upperFunctor ⋙ DefectObj.srcFunctor, inferInstance⟩ :=
    congrArg (fun k : leftTriples ⟶ netCells.C₀ => (⟨k.toFunctor, k.str⟩ :
      Σ J : LeftTriples ⥤ FiniteNet, J.Braided)) wM
  refine StrictPullback.Splitting.isMonoidal_comp (O.whiskerLeftSplitting M) L
    (K := K ⋙ O.whiskerLeftFunctor) (NatIso.ofComponents _ _) fun x y => ?_
  let n := (tensorIso x.fst y.fst).inv ≫ μ p₁ x y
  let cL := (tensorIso (L.obj x) (L.obj y)).inv ≫ μ L x y
  let cN := (tensorIso (N.obj x) (N.obj y)).inv ≫ μ N x y
  let cM := (tensorIso (K.obj x) (K.obj y)).inv ≫ μ K x y
  have hLf : cL.fst = μ (p₁ ⋙ O.compFunctor) x y :=
    have := ConcreteTwoCategory.isMonoidal_of_sigma_eq sL
    StrictPullback.lift_μ_fst (congrArg Sigma.fst sL) x y
  have hLs : cL.snd = μ p₂ x y :=
    have := ConcreteTwoCategory.isMonoidal_of_sigma_eq sL
    StrictPullback.lift_μ_snd (congrArg Sigma.fst sL) x y
  have hNf : cN.fst = n.snd := by
    have := ConcreteTwoCategory.isMonoidal_of_sigma_eq sN
    refine (StrictPullback.lift_μ_fst (congrArg Sigma.fst sN) x y).trans ?_
    exact congrArg (· ≫ (μ p₁ x y).snd) (StrictPullback.μ_snd _ _)
  have hNs : cN.snd = μ p₂ x y :=
    have := ConcreteTwoCategory.isMonoidal_of_sigma_eq sN
    StrictPullback.lift_μ_snd (congrArg Sigma.fst sN) x y
  have hMf : cM.fst = n.fst := by
    have := ConcreteTwoCategory.isMonoidal_of_sigma_eq sM
    refine (StrictPullback.lift_μ_fst (congrArg Sigma.fst sM) x y).trans ?_
    exact congrArg (· ≫ (μ p₁ x y).fst) (StrictPullback.μ_fst _ _)
  have hMs : cM.snd = μ (N ⋙ O.whiskerLeftFunctor) x y :=
    have := ConcreteTwoCategory.isMonoidal_of_sigma_eq sM
    StrictPullback.lift_μ_snd (congrArg Sigma.fst sM) x y
  let S := O.whiskerLeftSplitting M
  let S' := O.compSplitting
  have ha : (S'.split x.fst y.fst).hom ≫ μ (p₁ ⋙ O.compFunctor) x y = O.compFunctor.map n := by
    show (S'.split x.fst y.fst).hom ≫ ((S'.split x.fst y.fst).inv ≫
      O.compFunctor.map (tensorIso x.fst y.fst).inv) ≫ O.compFunctor.map (μ p₁ x y) = _
    rw [Category.assoc, Iso.hom_inv_id_assoc]
    exact (O.compFunctor.map_comp _ _).symm
  have hb : (S.split (N.obj x) (N.obj y)).hom ≫ μ (N ⋙ O.whiskerLeftFunctor) x y =
      O.whiskerLeftFunctor.map cN := by
    show (S.split (N.obj x) (N.obj y)).hom ≫ ((S.split (N.obj x) (N.obj y)).inv ≫
      O.whiskerLeftFunctor.map (tensorIso (N.obj x) (N.obj y)).inv) ≫
        O.whiskerLeftFunctor.map (μ N x y) = _
    rw [Category.assoc, Iso.hom_inv_id_assoc]
    exact (O.whiskerLeftFunctor.map_comp _ _).symm
  have hd : (S.split (K.obj x) (K.obj y)).hom ≫ μ (K ⋙ O.whiskerLeftFunctor) x y =
      O.whiskerLeftFunctor.map cM := by
    show (S.split (K.obj x) (K.obj y)).hom ≫ ((S.split (K.obj x) (K.obj y)).inv ≫
      O.whiskerLeftFunctor.map (tensorIso (K.obj x) (K.obj y)).inv) ≫
        O.whiskerLeftFunctor.map (μ K x y) = _
    rw [Category.assoc, Iso.hom_inv_id_assoc]
    exact (O.whiskerLeftFunctor.map_comp _ _).symm
  have wl := cL.w
  rw [hLf, hLs] at wl
  have wn := cN.w
  rw [hNf, hNs] at wn
  have wm := cM.w
  rw [hMf, hMs] at wm
  show O.whiskerLeftFunctor.map cL ≫ _ = _
  refine Eq.trans (congrArg (· ≫ _) (O.whiskerLeftMap_congr hLf hLs _ wl)) ?_
  exact O.whiskerAssocLeftIso_comparison M hn hm x.fst.eq x.eq y.fst.eq y.eq (x ⊗ y).fst.eq
    (x ⊗ y).eq n.fst n.snd (μ p₂ x y) n.w wn (μ (p₁ ⋙ O.compFunctor) x y) ha
    (μ (N ⋙ O.whiskerLeftFunctor) x y) (hb.trans (O.whiskerLeftMap_congr hNf hNs _ _)) wl wm
    (μ (K ⋙ O.whiskerLeftFunctor) x y)
    (hd.trans (O.whiskerLeftMap_congr hMf hMs _ _))

end Operations

end FieldTheoryResults.ConformalNets

end
