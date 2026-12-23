/-
The associator of two right whiskers as an invertible 2-morphism.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.AssociatorCoherence
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.HassocTransformation
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalWhiskers.GapPositive
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalWhiskers.RightAssociator

/-!
# The associator of two right whiskers as a 2-morphism

For presentations of fused vacuum sectors that are natural and multiplicative, the associators of
two right whiskers are natural and respect tensor products, so they form an invertible 2-morphism.

## Main results

* `FieldTheoryResults.ConformalNets.Operations.whiskerAssocRightIso_comparison`: the associator respects
  comparisons with tensor products.
* `FieldTheoryResults.ConformalNets.Operations.whiskerAssocRightIso_isTwoIso`: the invertible 2-morphism.
* `FieldTheoryResults.ConformalNets.Choices.isMultiplicativeFamily_presentationFamily`: the chosen
  presentations are multiplicative.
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

/-- Equal arguments have equal right whiskers. -/
theorem whiskerRightMap_congr {H H' : SectorObj} {Y Y' : DefectObj} {e : H.tgt = Y.src}
    {e' : H'.tgt = Y'.src} {f f' : H ⟶ H'} {g g' : Y ⟶ Y'} (hf : f = f') (hg : g = g')
    (w : f.tgt ≫ eqToHom e' = eqToHom e ≫ g.src)
    (w' : f'.tgt ≫ eqToHom e' = eqToHom e ≫ g'.src) :
    O.whiskerRightMap e e' f g w = O.whiskerRightMap e e' f' g' w' := by
  subst hf hg
  rfl

/-- The whisker of two isomorphisms is an isomorphism. -/
theorem isIso_whiskerRightMap {H H' : SectorObj} {Y Y' : DefectObj} (e : H.tgt = Y.src)
    (e' : H'.tgt = Y'.src) (f : H ⟶ H') [IsIso f] (g : Y ⟶ Y')
    (w : f.tgt ≫ eqToHom e' = eqToHom e ≫ g.src) : IsIso (O.whiskerRightMap e e' f g w) :=
  have : IsIso g := IsGroupoid.all_isIso _
  (O.whiskerRightFunctor.mapIso (StrictPullback.isoMk (F := lowerFunctor ⋙ DefectObj.tgtFunctor)
    (G := DefectObj.srcFunctor) (x := ⟨H, Y, e⟩) (y := ⟨H', Y', e'⟩) (asIso f) (asIso g)
    w)).isIso_hom

/-- **The associator of two right whiskers respects comparisons**: on tensor products it is the
tensor product of the associators, for comparisons given on whiskers and composites. -/
theorem whiskerAssocRightIso_comparison {p₀ : O.PresentationFamily}
    (hn : O.IsNaturalFamily p₀) (hm : O.IsMultiplicativeFamily M p₀)
    {H H' P : SectorObj} {Y Z Y' Z' Q R : DefectObj} (e₁ : H.tgt = Y.src)
    (e₂ : Y.tgt = Z.src) (e₁' : H'.tgt = Y'.src) (e₂' : Y'.tgt = Z'.src) (p : P.tgt = Q.src)
    (q : Q.tgt = R.src) (f : SectorObj.tensor H H' ⟶ P) (g : DefectObj.tensor Y Y' ⟶ Q)
    (h : DefectObj.tensor Z Z' ⟶ R)
    (w₁ : f.tgt ≫ eqToHom p = eqToHom (tensor_whiskerable e₁ e₁') ≫ g.src)
    (w₂ : g.tgt ≫ eqToHom q = eqToHom (tensor_composable e₂ e₂') ≫ h.src)
    (a : SectorObj.tensor (O.whiskerRightObj H Y e₁) (O.whiskerRightObj H' Y' e₁') ⟶
      O.whiskerRightObj P Q p)
    (ha : O.splitWhiskerRight M e₁ e₁' ≫ a =
      O.whiskerRightMap (tensor_whiskerable e₁ e₁') p f g w₁)
    (b : DefectObj.tensor (O.compObj Y Z e₂) (O.compObj Y' Z' e₂') ⟶ O.compObj Q R q)
    (hb : O.splitTensor e₂ e₂' ≫ b = O.compMap (tensor_composable e₂ e₂') q g h w₂)
    (wa : a.tgt ≫ eqToHom q = eqToHom (tensor_whiskerable (H := O.whiskerRightObj H Y e₁)
      (H' := O.whiskerRightObj H' Y' e₁') e₂ e₂') ≫ h.src)
    (wb : f.tgt ≫ eqToHom p = eqToHom (tensor_whiskerable (Y := O.compObj Y Z e₂)
      (Y' := O.compObj Y' Z' e₂') e₁ e₁') ≫ b.src)
    (d : SectorObj.tensor (O.whiskerRightObj H (O.compObj Y Z e₂) e₁)
        (O.whiskerRightObj H' (O.compObj Y' Z' e₂') e₁') ⟶
      O.whiskerRightObj P (O.compObj Q R q) p)
    (hd : O.splitWhiskerRight M (Y := O.compObj Y Z e₂) (Y' := O.compObj Y' Z' e₂') e₁ e₁' ≫ d =
      O.whiskerRightMap (Y' := O.compObj Q R q) (tensor_whiskerable (Y := O.compObj Y Z e₂)
        (Y' := O.compObj Y' Z' e₂') e₁ e₁') p f b wb) :
    O.whiskerRightMap (H' := O.whiskerRightObj P Q p)
          (tensor_whiskerable (H := O.whiskerRightObj H Y e₁)
            (H' := O.whiskerRightObj H' Y' e₁') e₂ e₂') q a h wa ≫
        (whiskerAssocRightIso p₀ P Q R p q).hom =
      O.splitWhiskerRight M (H := O.whiskerRightObj H Y e₁) (H' := O.whiskerRightObj H' Y' e₁')
          e₂ e₂' ≫
        SectorObj.tensorMap (whiskerAssocRightIso p₀ H Y Z e₁ e₂).hom
          (whiskerAssocRightIso p₀ H' Y' Z' e₁' e₂').hom ≫ d := by
  let s₁ := O.splitWhiskerRight M e₁ e₁'
  let s₂ := O.splitTensor e₂ e₂'
  let K := tensor_whiskerable (H := O.whiskerRightObj H Y e₁)
    (H' := O.whiskerRightObj H' Y' e₁') e₂ e₂'
  let L := tensor_whiskerable (Y := O.compObj Y Z e₂) (Y' := O.compObj Y' Z' e₂') e₁ e₁'
  let T := tensor_composable e₂ e₂'
  let T' := tensor_whiskerable e₁ e₁'
  have hs₁ : SectorHom.tgt s₁ = NetIso.id _ :=
    (congrArg DefectHom.tgt (O.upper_splitWhiskerRight M e₁ e₁')).trans (O.splitTensor_tgt _ _)
  have hs₂ : s₂.src = NetIso.id _ := O.splitTensor_src e₂ e₂'
  have v₁ : SectorHom.tgt s₁ ≫ eqToHom K =
      eqToHom T ≫ DefectHom.src (𝟙 (DefectObj.tensor Z Z')) := by
    rw [hs₁]
    exact ((Category.id_comp _).trans (Category.comp_id _).symm)
  have v₂ : SectorHom.tgt (𝟙 (SectorObj.tensor H H')) ≫ eqToHom L = eqToHom T' ≫ s₂.src := by
    rw [hs₂]
    exact ((Category.id_comp _).trans (Category.comp_id _).symm)
  let R₀ := O.whiskerRightObj (SectorObj.tensor H H') (DefectObj.tensor Y Y') T'
  have : IsIso s₁ := O.isIso_splitWhiskerRight M e₁ e₁'
  have := O.isIso_whiskerRightMap (H := R₀) T K s₁ (𝟙 (DefectObj.tensor Z Z')) v₁
  rw [← cancel_epi (O.whiskerRightMap (H := R₀) T K s₁ (𝟙 (DefectObj.tensor Z Z')) v₁),
    ← Category.assoc,
    ← O.whiskerRightMap_comp (H := R₀) (H'' := O.whiskerRightObj P Q p)
      T K q s₁ (𝟙 (DefectObj.tensor Z Z')) a h v₁ wa (by
        rw [ha, Category.id_comp]
        exact (congrArg (· ≫ _) (congrArg DefectHom.tgt
          (O.upper_whiskerRightMap T' p f g w₁))).trans w₂)]
  have ht := O.whiskerAssocRightIso_tensor M hm e₁ e₂ e₁' e₂' v₂ v₁
  have w₃ : SectorHom.tgt (O.whiskerRightMap T' p f g w₁) ≫ eqToHom q = eqToHom T ≫ h.src :=
    (congrArg (· ≫ _) (congrArg DefectHom.tgt (O.upper_whiskerRightMap T' p f g w₁))).trans w₂
  have hN := O.whiskerAssocRightIso_natural hn (H := SectorObj.tensor H H')
    (Y := DefectObj.tensor Y Y') (Z := DefectObj.tensor Z Z')
    (H' := P) (Y' := Q) (Z' := R) T' T p q f g h w₁ w₂ w₃
  rw [← Category.assoc, ← Category.assoc] at ht
  calc
    _ = O.whiskerRightMap (H := R₀) (H' := O.whiskerRightObj P Q p) T q
          (O.whiskerRightMap T' p f g w₁) h w₃ ≫ (whiskerAssocRightIso p₀ P Q R p q).hom := by
      exact congrArg (· ≫ _) (O.whiskerRightMap_congr ha (Category.id_comp h) _ _)
    _ = (whiskerAssocRightIso p₀ (SectorObj.tensor H H') (DefectObj.tensor Y Y')
            (DefectObj.tensor Z Z') T' T).hom ≫
          O.whiskerRightMap (Y := O.compObj (DefectObj.tensor Y Y') (DefectObj.tensor Z Z') T)
            (Y' := O.compObj Q R q) T' p f (O.compMap T q g h w₂) w₁ := hN
    _ = (whiskerAssocRightIso p₀ (SectorObj.tensor H H') (DefectObj.tensor Y Y')
            (DefectObj.tensor Z Z') T' T).hom ≫
          O.whiskerRightMap (Y := O.compObj (DefectObj.tensor Y Y') (DefectObj.tensor Z Z') T)
              T' L (𝟙 (SectorObj.tensor H H')) s₂ v₂ ≫
            O.whiskerRightMap (Y' := O.compObj Q R q) L p f b wb := by
      refine congrArg (_ ≫ ·) ?_
      rw [← O.whiskerRightMap_comp (Y := O.compObj (DefectObj.tensor Y Y')
          (DefectObj.tensor Z Z') T) (Y'' := O.compObj Q R q) T' L p
          (𝟙 (SectorObj.tensor H H')) s₂ f b v₂ wb (by
        rw [hb, Category.id_comp]
        exact w₁)]
      exact O.whiskerRightMap_congr (Category.id_comp f).symm hb.symm _ _
    _ = _ := by
      rw [← hd, ← Category.assoc, ← Category.assoc, ← Category.assoc, ht]
      simp only [Category.assoc]
      rfl

/-- A sector with two composable defects on its black side. -/
abbrev RightTriples : Type 1 :=
  StrictPullback
    (StrictPullback.π₂ (lowerFunctor ⋙ DefectObj.tgtFunctor) DefectObj.srcFunctor ⋙
      DefectObj.tgtFunctor)
    DefectObj.srcFunctor

/-- Sectors with two composable defects on their black side, as an object. -/
abbrev rightTriples : smc.{1, 0}.Obj :=
  ConcreteTwoCategory.pullback (snd (netCells.t₁ ≫ netCells.t₀) netCells.s₀ ≫ netCells.t₀)
    netCells.s₀

/-- The sector and the first defect. -/
abbrev rightTriplePair : rightTriples ⟶ netCells.R :=
  fst (snd (netCells.t₁ ≫ netCells.t₀) netCells.s₀ ≫ netCells.t₀) netCells.s₀

/-- The last defect. -/
abbrev rightTripleLast : rightTriples ⟶ netCells.C₁ :=
  snd (snd (netCells.t₁ ≫ netCells.t₀) netCells.s₀ ≫ netCells.t₀) netCells.s₀

open StrictPullback (tensorIso) in
open Functor.LaxMonoidal (μ) in
set_option maxHeartbeats 3200000 in
-- the composites of lifts into pairs with one image make the unifications slow
/-- **The associator of two right whiskers is an invertible 2-morphism.** -/
theorem whiskerAssocRightIso_isTwoIso {p₀ : O.PresentationFamily} (hn : O.IsNaturalFamily p₀)
    (hm : O.IsMultiplicativeFamily M p₀)
    (wL : (rightTriplePair ≫ O.whiskerRightHom M) ≫ netCells.t₁ ≫ netCells.t₀ =
      rightTripleLast ≫ netCells.s₀)
    (wN : (rightTriplePair ≫ snd (netCells.t₁ ≫ netCells.t₀) netCells.s₀) ≫ netCells.t₀ =
      rightTripleLast ≫ netCells.s₀)
    (wM : (rightTriplePair ≫ fst (netCells.t₁ ≫ netCells.t₀) netCells.s₀) ≫
        netCells.t₁ ≫ netCells.t₀ =
      ((lift (rightTriplePair ≫ snd (netCells.t₁ ≫ netCells.t₀) netCells.s₀) rightTripleLast wN :
          rightTriples ⟶ netCells.H) ≫ O.compHom) ≫ netCells.s₀) :
    ConcreteTwoCategory.IsTwoIso
      ((lift (rightTriplePair ≫ O.whiskerRightHom M) rightTripleLast wL :
          rightTriples ⟶ netCells.R) ≫ O.whiskerRightHom M)
      ((lift (rightTriplePair ≫ fst (netCells.t₁ ≫ netCells.t₀) netCells.s₀)
          ((lift (rightTriplePair ≫ snd (netCells.t₁ ≫ netCells.t₀) netCells.s₀) rightTripleLast
            wN : rightTriples ⟶ netCells.H) ≫ O.compHom) wM : rightTriples ⟶ netCells.R) ≫
        O.whiskerRightHom M)
      fun x => whiskerAssocRightIso p₀ x.fst.fst x.fst.snd x.snd x.fst.eq x.eq := by
  let hL : rightTriples ⟶ netCells.R := lift (rightTriplePair ≫ O.whiskerRightHom M)
    rightTripleLast wL
  let hN : rightTriples ⟶ netCells.H :=
    lift (rightTriplePair ≫ snd (netCells.t₁ ≫ netCells.t₀) netCells.s₀) rightTripleLast wN
  let hM : rightTriples ⟶ netCells.R :=
    lift (rightTriplePair ≫ fst (netCells.t₁ ≫ netCells.t₀) netCells.s₀) (hN ≫ O.compHom) wM
  let L : RightTriples ⥤ RightWhiskerPairs := hL.toFunctor
  let N : RightTriples ⥤ DefectPairs := hN.toFunctor
  let K : RightTriples ⥤ RightWhiskerPairs := hM.toFunctor
  let : L.Braided := hL.str
  let : N.Braided := hN.str
  let : K.Braided := hM.str
  let : O.whiskerRightFunctor.Braided := O.whiskerRightBraided M
  refine ConcreteTwoCategory.isTwoIso_smc _ _ _ (fun {x y} m =>
    O.whiskerAssocRightIso_natural hn (H := x.fst.fst) (Y := x.fst.snd) (Z := x.snd)
      (H' := y.fst.fst) (Y' := y.fst.snd) (Z' := y.snd) x.fst.eq x.eq y.fst.eq y.eq m.fst.fst
      m.fst.snd m.snd m.fst.w m.w (L.map m).w) ?_
  let p₁ := StrictPullback.π₁
    (StrictPullback.π₂ (lowerFunctor ⋙ DefectObj.tgtFunctor) DefectObj.srcFunctor ⋙
      DefectObj.tgtFunctor)
    DefectObj.srcFunctor
  let p₂ := StrictPullback.π₂
    (StrictPullback.π₂ (lowerFunctor ⋙ DefectObj.tgtFunctor) DefectObj.srcFunctor ⋙
      DefectObj.tgtFunctor)
    DefectObj.srcFunctor
  have sL : (⟨(p₁ ⋙ O.whiskerRightFunctor) ⋙ lowerFunctor ⋙ DefectObj.tgtFunctor,
      inferInstance⟩ : Σ J : RightTriples ⥤ FiniteNet, J.Braided) =
      ⟨p₂ ⋙ DefectObj.srcFunctor, inferInstance⟩ :=
    congrArg (fun k : rightTriples ⟶ netCells.C₀ => (⟨k.toFunctor, k.str⟩ :
      Σ J : RightTriples ⥤ FiniteNet, J.Braided)) wL
  have sN : (⟨(p₁ ⋙ StrictPullback.π₂ (lowerFunctor ⋙ DefectObj.tgtFunctor)
      DefectObj.srcFunctor) ⋙ DefectObj.tgtFunctor, inferInstance⟩ :
        Σ J : RightTriples ⥤ FiniteNet, J.Braided) =
      ⟨p₂ ⋙ DefectObj.srcFunctor, inferInstance⟩ :=
    congrArg (fun k : rightTriples ⟶ netCells.C₀ => (⟨k.toFunctor, k.str⟩ :
      Σ J : RightTriples ⥤ FiniteNet, J.Braided)) wN
  have sM : (⟨(p₁ ⋙ StrictPullback.π₁ (lowerFunctor ⋙ DefectObj.tgtFunctor)
      DefectObj.srcFunctor) ⋙ lowerFunctor ⋙ DefectObj.tgtFunctor, inferInstance⟩ :
        Σ J : RightTriples ⥤ FiniteNet, J.Braided) =
      ⟨(N ⋙ O.compFunctor) ⋙ DefectObj.srcFunctor, inferInstance⟩ :=
    congrArg (fun k : rightTriples ⟶ netCells.C₀ => (⟨k.toFunctor, k.str⟩ :
      Σ J : RightTriples ⥤ FiniteNet, J.Braided)) wM
  refine StrictPullback.Splitting.isMonoidal_comp (O.whiskerRightSplitting M) L
    (K := K ⋙ O.whiskerRightFunctor) (NatIso.ofComponents _ _) fun x y => ?_
  let n := (tensorIso x.fst y.fst).inv ≫ μ p₁ x y
  let cL := (tensorIso (L.obj x) (L.obj y)).inv ≫ μ L x y
  let cN := (tensorIso (N.obj x) (N.obj y)).inv ≫ μ N x y
  let cM := (tensorIso (K.obj x) (K.obj y)).inv ≫ μ K x y
  have hLf : cL.fst = μ (p₁ ⋙ O.whiskerRightFunctor) x y :=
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
  have hMs : cM.snd = μ (N ⋙ O.compFunctor) x y :=
    have := ConcreteTwoCategory.isMonoidal_of_sigma_eq sM
    StrictPullback.lift_μ_snd (congrArg Sigma.fst sM) x y
  let S := O.whiskerRightSplitting M
  let S' := O.compSplitting
  have ha : (S.split x.fst y.fst).hom ≫ μ (p₁ ⋙ O.whiskerRightFunctor) x y =
      O.whiskerRightFunctor.map n := by
    show (S.split x.fst y.fst).hom ≫ ((S.split x.fst y.fst).inv ≫
      O.whiskerRightFunctor.map (tensorIso x.fst y.fst).inv) ≫
        O.whiskerRightFunctor.map (μ p₁ x y) = _
    rw [Category.assoc, Iso.hom_inv_id_assoc]
    exact (O.whiskerRightFunctor.map_comp _ _).symm
  have hb : (S'.split (N.obj x) (N.obj y)).hom ≫ μ (N ⋙ O.compFunctor) x y =
      O.compFunctor.map cN := by
    show (S'.split (N.obj x) (N.obj y)).hom ≫ ((S'.split (N.obj x) (N.obj y)).inv ≫
      O.compFunctor.map (tensorIso (N.obj x) (N.obj y)).inv) ≫ O.compFunctor.map (μ N x y) = _
    rw [Category.assoc, Iso.hom_inv_id_assoc]
    exact (O.compFunctor.map_comp _ _).symm
  have hd : (S.split (K.obj x) (K.obj y)).hom ≫ μ (K ⋙ O.whiskerRightFunctor) x y =
      O.whiskerRightFunctor.map cM := by
    show (S.split (K.obj x) (K.obj y)).hom ≫ ((S.split (K.obj x) (K.obj y)).inv ≫
      O.whiskerRightFunctor.map (tensorIso (K.obj x) (K.obj y)).inv) ≫
        O.whiskerRightFunctor.map (μ K x y) = _
    rw [Category.assoc, Iso.hom_inv_id_assoc]
    exact (O.whiskerRightFunctor.map_comp _ _).symm
  have wl := cL.w
  rw [hLf, hLs] at wl
  have wn := cN.w
  rw [hNf, hNs] at wn
  have wm := cM.w
  rw [hMf, hMs] at wm
  show O.whiskerRightFunctor.map cL ≫ _ = _
  refine Eq.trans (congrArg (· ≫ _) (O.whiskerRightMap_congr hLf hLs _ wl)) ?_
  exact O.whiskerAssocRightIso_comparison M hn hm x.fst.eq x.eq y.fst.eq y.eq (x ⊗ y).fst.eq
    (x ⊗ y).eq n.fst n.snd (μ p₂ x y) n.w wn (μ (p₁ ⋙ O.whiskerRightFunctor) x y) ha
    (μ (N ⋙ O.compFunctor) x y) (hb.trans (O.compMap_congr hNf hNs _ _)) wl wm
    (μ (K ⋙ O.whiskerRightFunctor) x y)
    (hd.trans (O.whiskerRightMap_congr hMf hMs _ _))

end Operations

namespace Choices

/-- **The chosen presentations are multiplicative** for the middle splitting of the choices, when
gap units are real and the presentations positive. -/
theorem isMultiplicativeFamily_presentationFamily (C : Choices)
    (hC : ∀ {A B N : FiniteNet} (D : Defect A B) (E : Defect B N),
      C.op.IsRealUnit B (C.leftGapUnit B) ∧
        C.op.IsPositive (C.leftGapUnit B) (C.presentation D E)) :
    C.op.IsMultiplicativeFamily C.middleSplitting C.presentationFamily :=
  fun D D' E E' => C.isHorizontalInterchange_presentation (hC D E).1 (hC D' E').1 (hC D E).2
    (hC D' E').2 (hC _ _).2

end Choices

end FieldTheoryResults.ConformalNets

end
