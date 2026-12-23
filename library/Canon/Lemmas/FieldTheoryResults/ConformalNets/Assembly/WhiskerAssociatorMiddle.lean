/-
The associator of a left and a right whisker as an invertible 2-morphism.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.WhiskerAssociatorLeft
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.WhiskerAssociatorRight
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalWhiskers.MiddleAssociator

/-!
# The associator of a left and a right whisker as a 2-morphism

The associators of a left and a right whisker are natural and respect tensor products, so they
form an invertible 2-morphism.

## Main results

* `FieldTheoryResults.ConformalNets.Operations.whiskerAssocMiddleIso_comparison`: the associator respects
  comparisons with tensor products.
* `FieldTheoryResults.ConformalNets.Operations.whiskerAssocMiddleIso_isTwoIso`: the invertible 2-morphism.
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
  ConcreteTwoCategory.liftBraided Operations.isIsofibration_upperSource

namespace Operations

open SectorObj (upperFunctor lowerFunctor)

variable (O : Operations) (M : O.MiddleSplitting)

/-- **The associator of a left and a right whisker respects comparisons**: on tensor products it
is the tensor product of the associators, for comparisons given on whiskers. -/
theorem whiskerAssocMiddleIso_comparison {X Z X' Z' P R : DefectObj} {H H' Q : SectorObj}
    (e₁ : X.tgt = H.src) (e₂ : H.tgt = Z.src) (e₁' : X'.tgt = H'.src) (e₂' : H'.tgt = Z'.src)
    (p : P.tgt = Q.src) (q : Q.tgt = R.src) (f : DefectObj.tensor X X' ⟶ P)
    (g : SectorObj.tensor H H' ⟶ Q) (h : DefectObj.tensor Z Z' ⟶ R)
    (w₁ : f.tgt ≫ eqToHom p = eqToHom (tensor_leftWhiskerable e₁ e₁') ≫ g.src)
    (w₂ : g.tgt ≫ eqToHom q = eqToHom (tensor_whiskerable e₂ e₂') ≫ h.src)
    (a : SectorObj.tensor (O.whiskerLeftObj X H e₁) (O.whiskerLeftObj X' H' e₁') ⟶
      O.whiskerLeftObj P Q p)
    (ha : O.splitWhiskerLeft M e₁ e₁' ≫ a =
      O.whiskerLeftMap (tensor_leftWhiskerable e₁ e₁') p f g w₁)
    (b : SectorObj.tensor (O.whiskerRightObj H Z e₂) (O.whiskerRightObj H' Z' e₂') ⟶
      O.whiskerRightObj Q R q)
    (hb : O.splitWhiskerRight M e₂ e₂' ≫ b =
      O.whiskerRightMap (tensor_whiskerable e₂ e₂') q g h w₂)
    (wa : a.tgt ≫ eqToHom q = eqToHom (tensor_whiskerable (H := O.whiskerLeftObj X H e₁)
      (H' := O.whiskerLeftObj X' H' e₁') e₂ e₂') ≫ h.src)
    (wb : f.tgt ≫ eqToHom p = eqToHom (tensor_leftWhiskerable (H := O.whiskerRightObj H Z e₂)
      (H' := O.whiskerRightObj H' Z' e₂') e₁ e₁') ≫ b.src)
    (d : SectorObj.tensor (O.whiskerLeftObj X (O.whiskerRightObj H Z e₂) e₁)
        (O.whiskerLeftObj X' (O.whiskerRightObj H' Z' e₂') e₁') ⟶
      O.whiskerLeftObj P (O.whiskerRightObj Q R q) p)
    (hd : O.splitWhiskerLeft M (H := O.whiskerRightObj H Z e₂)
        (H' := O.whiskerRightObj H' Z' e₂') e₁ e₁' ≫ d =
      O.whiskerLeftMap (H' := O.whiskerRightObj Q R q)
        (tensor_leftWhiskerable (H := O.whiskerRightObj H Z e₂)
          (H' := O.whiskerRightObj H' Z' e₂') e₁ e₁') p f b wb) :
    O.whiskerRightMap (H' := O.whiskerLeftObj P Q p)
          (tensor_whiskerable (H := O.whiskerLeftObj X H e₁) (H' := O.whiskerLeftObj X' H' e₁')
            e₂ e₂') q a h wa ≫
        (O.whiskerAssocMiddleIso P Q R p q).hom =
      O.splitWhiskerRight M (H := O.whiskerLeftObj X H e₁) (H' := O.whiskerLeftObj X' H' e₁')
          e₂ e₂' ≫
        SectorObj.tensorMap (O.whiskerAssocMiddleIso X H Z e₁ e₂).hom
          (O.whiskerAssocMiddleIso X' H' Z' e₁' e₂').hom ≫ d := by
  let s₁ := O.splitWhiskerLeft M e₁ e₁'
  let s₂ := O.splitWhiskerRight M e₂ e₂'
  let K := tensor_whiskerable (H := O.whiskerLeftObj X H e₁) (H' := O.whiskerLeftObj X' H' e₁')
    e₂ e₂'
  let L := tensor_leftWhiskerable (H := O.whiskerRightObj H Z e₂)
    (H' := O.whiskerRightObj H' Z' e₂') e₁ e₁'
  let T := tensor_whiskerable e₂ e₂'
  let T' := tensor_leftWhiskerable e₁ e₁'
  let X₀ := DefectObj.tensor X X'
  let Z₀ := DefectObj.tensor Z Z'
  let H₀ := SectorObj.tensor H H'
  let L₀ := O.whiskerLeftObj X₀ H₀ T'
  let R₀ := O.whiskerRightObj H₀ Z₀ T
  have hs₁ : SectorHom.tgt s₁ = NetIso.id _ :=
    (congrArg DefectHom.tgt (O.upper_splitWhiskerLeft M e₁ e₁')).trans (O.splitTensor_tgt _ _)
  have hs₂ : SectorHom.src s₂ = NetIso.id _ :=
    (congrArg DefectHom.src (O.upper_splitWhiskerRight M e₂ e₂')).trans (O.splitTensor_src _ _)
  have v₁ : SectorHom.tgt s₁ ≫ eqToHom K = eqToHom T ≫ DefectHom.src (𝟙 Z₀) := by
    rw [hs₁]
    exact ((Category.id_comp _).trans (Category.comp_id _).symm)
  have v₂ : DefectHom.tgt (𝟙 X₀) ≫ eqToHom L = eqToHom T' ≫ SectorHom.src (H := R₀) s₂ := by
    rw [hs₂]
    exact ((Category.id_comp _).trans (Category.comp_id _).symm)
  have : IsIso s₁ := O.isIso_splitWhiskerLeft M e₁ e₁'
  have := O.isIso_whiskerRightMap (H := L₀) T K s₁ (𝟙 Z₀) v₁
  have w₃ : SectorHom.tgt (O.whiskerLeftMap T' p f g w₁) ≫ eqToHom q = eqToHom T ≫ h.src :=
    (congrArg (· ≫ _) (congrArg DefectHom.tgt (O.upper_whiskerLeftMap T' p f g w₁))).trans w₂
  have w₄ : f.tgt ≫ eqToHom p =
      eqToHom T' ≫ (upperFunctor.map (O.whiskerRightMap T q g h w₂)).src :=
    w₁.trans (congrArg (CategoryStruct.comp _)
      (congrArg DefectHom.src (O.upper_whiskerRightMap T q g h w₂)).symm)
  rw [← cancel_epi (O.whiskerRightMap (H := L₀) T K s₁ (𝟙 Z₀) v₁), ← Category.assoc,
    ← O.whiskerRightMap_comp (H := L₀) (H'' := O.whiskerLeftObj P Q p) T K q s₁ (𝟙 Z₀) a h v₁
      wa (by
        rw [ha, Category.id_comp]
        exact w₃)]
  have ht := O.whiskerAssocMiddleIso_tensor M e₁ e₂ e₁' e₂' v₂ v₁
  have hN := O.whiskerAssocMiddleIso_natural (X := X₀) (H := H₀) (Z := Z₀) (X' := P) (H' := Q)
    (Z' := R) T' T p q f g h w₁ w₂ w₃ w₄
  rw [← Category.assoc, ← Category.assoc] at ht
  calc
    _ = O.whiskerRightMap (H := L₀) (H' := O.whiskerLeftObj P Q p) T q
          (O.whiskerLeftMap T' p f g w₁) h w₃ ≫ (O.whiskerAssocMiddleIso P Q R p q).hom := by
      exact congrArg (· ≫ _) (O.whiskerRightMap_congr ha (Category.id_comp h) _ _)
    _ = (O.whiskerAssocMiddleIso X₀ H₀ Z₀ T' T).hom ≫
          O.whiskerLeftMap (H := R₀) (H' := O.whiskerRightObj Q R q) T' p f
            (O.whiskerRightMap T q g h w₂) w₄ := hN
    _ = (O.whiskerAssocMiddleIso X₀ H₀ Z₀ T' T).hom ≫
          O.whiskerLeftMap (H := R₀) T' L (𝟙 X₀) s₂ v₂ ≫
            O.whiskerLeftMap (H' := O.whiskerRightObj Q R q) L p f b wb := by
      refine congrArg (_ ≫ ·) ?_
      rw [← O.whiskerLeftMap_comp (H := R₀) (H'' := O.whiskerRightObj Q R q) T' L p (𝟙 X₀) s₂ f b
          v₂ wb (by
        rw [hb, Category.id_comp]
        exact w₄)]
      exact O.whiskerLeftMap_congr (Category.id_comp f).symm hb.symm _ _
    _ = _ := by
      rw [← hd, ← Category.assoc, ← Category.assoc, ← Category.assoc, ht]
      simp only [Category.assoc]
      rfl

/-- A sector between two defects. -/
abbrev MiddleTriples : Type 1 :=
  StrictPullback
    (StrictPullback.π₂ DefectObj.tgtFunctor (upperFunctor ⋙ DefectObj.srcFunctor) ⋙
      lowerFunctor ⋙ DefectObj.tgtFunctor)
    DefectObj.srcFunctor

/-- Sectors between two defects, as an object. -/
abbrev middleTriples : smc.{1, 0}.Obj :=
  ConcreteTwoCategory.pullback
    (snd netCells.t₀ (netCells.s₁ ≫ netCells.s₀) ≫ netCells.t₁ ≫ netCells.t₀) netCells.s₀

/-- The first defect and the sector. -/
abbrev middleTriplePair : middleTriples ⟶ netCells.L :=
  fst (snd netCells.t₀ (netCells.s₁ ≫ netCells.s₀) ≫ netCells.t₁ ≫ netCells.t₀) netCells.s₀

/-- The last defect. -/
abbrev middleTripleLast : middleTriples ⟶ netCells.C₁ :=
  snd (snd netCells.t₀ (netCells.s₁ ≫ netCells.s₀) ≫ netCells.t₁ ≫ netCells.t₀) netCells.s₀

open StrictPullback (tensorIso) in
open Functor.LaxMonoidal (μ) in
set_option maxHeartbeats 3200000 in
-- the composites of lifts into pairs with one image make the unifications slow
/-- **The associator of a left and a right whisker is an invertible 2-morphism.** -/
theorem whiskerAssocMiddleIso_isTwoIso
    (wL : (middleTriplePair ≫ O.whiskerLeftHom M) ≫ netCells.t₁ ≫ netCells.t₀ =
      middleTripleLast ≫ netCells.s₀)
    (wN : (middleTriplePair ≫ snd netCells.t₀ (netCells.s₁ ≫ netCells.s₀)) ≫
        netCells.t₁ ≫ netCells.t₀ = middleTripleLast ≫ netCells.s₀)
    (wM : (middleTriplePair ≫ fst netCells.t₀ (netCells.s₁ ≫ netCells.s₀)) ≫ netCells.t₀ =
      ((lift (middleTriplePair ≫ snd netCells.t₀ (netCells.s₁ ≫ netCells.s₀)) middleTripleLast
          wN : middleTriples ⟶ netCells.R) ≫ O.whiskerRightHom M) ≫
        netCells.s₁ ≫ netCells.s₀) :
    ConcreteTwoCategory.IsTwoIso
      ((lift (middleTriplePair ≫ O.whiskerLeftHom M) middleTripleLast wL :
          middleTriples ⟶ netCells.R) ≫ O.whiskerRightHom M)
      ((lift (middleTriplePair ≫ fst netCells.t₀ (netCells.s₁ ≫ netCells.s₀))
          ((lift (middleTriplePair ≫ snd netCells.t₀ (netCells.s₁ ≫ netCells.s₀)) middleTripleLast
            wN : middleTriples ⟶ netCells.R) ≫ O.whiskerRightHom M) wM :
              middleTriples ⟶ netCells.L) ≫
        O.whiskerLeftHom M)
      fun x => O.whiskerAssocMiddleIso x.fst.fst x.fst.snd x.snd x.fst.eq x.eq := by
  let hL : middleTriples ⟶ netCells.R := lift (middleTriplePair ≫ O.whiskerLeftHom M)
    middleTripleLast wL
  let hN : middleTriples ⟶ netCells.R :=
    lift (middleTriplePair ≫ snd netCells.t₀ (netCells.s₁ ≫ netCells.s₀)) middleTripleLast wN
  let hM : middleTriples ⟶ netCells.L :=
    lift (middleTriplePair ≫ fst netCells.t₀ (netCells.s₁ ≫ netCells.s₀))
      (hN ≫ O.whiskerRightHom M) wM
  let L : MiddleTriples ⥤ RightWhiskerPairs := hL.toFunctor
  let N : MiddleTriples ⥤ RightWhiskerPairs := hN.toFunctor
  let K : MiddleTriples ⥤ LeftWhiskerPairs := hM.toFunctor
  let : L.Braided := hL.str
  let : N.Braided := hN.str
  let : K.Braided := hM.str
  let : O.whiskerRightFunctor.Braided := O.whiskerRightBraided M
  let : O.whiskerLeftFunctor.Braided := O.whiskerLeftBraided M
  refine ConcreteTwoCategory.isTwoIso_smc _ _ _ (fun {x y} m =>
    O.whiskerAssocMiddleIso_natural (X := x.fst.fst) (H := x.fst.snd) (Z := x.snd)
      (X' := y.fst.fst) (H' := y.fst.snd) (Z' := y.snd) x.fst.eq x.eq y.fst.eq y.eq m.fst.fst
      m.fst.snd m.snd m.fst.w m.w (L.map m).w (K.map m).w) ?_
  let p₁ := StrictPullback.π₁
    (StrictPullback.π₂ DefectObj.tgtFunctor (upperFunctor ⋙ DefectObj.srcFunctor) ⋙
      lowerFunctor ⋙ DefectObj.tgtFunctor)
    DefectObj.srcFunctor
  let p₂ := StrictPullback.π₂
    (StrictPullback.π₂ DefectObj.tgtFunctor (upperFunctor ⋙ DefectObj.srcFunctor) ⋙
      lowerFunctor ⋙ DefectObj.tgtFunctor)
    DefectObj.srcFunctor
  have sL : (⟨(p₁ ⋙ O.whiskerLeftFunctor) ⋙ lowerFunctor ⋙ DefectObj.tgtFunctor,
      inferInstance⟩ : Σ J : MiddleTriples ⥤ FiniteNet, J.Braided) =
      ⟨p₂ ⋙ DefectObj.srcFunctor, inferInstance⟩ :=
    congrArg (fun k : middleTriples ⟶ netCells.C₀ => (⟨k.toFunctor, k.str⟩ :
      Σ J : MiddleTriples ⥤ FiniteNet, J.Braided)) wL
  have sN : (⟨(p₁ ⋙ StrictPullback.π₂ DefectObj.tgtFunctor
      (upperFunctor ⋙ DefectObj.srcFunctor)) ⋙ lowerFunctor ⋙ DefectObj.tgtFunctor,
      inferInstance⟩ : Σ J : MiddleTriples ⥤ FiniteNet, J.Braided) =
      ⟨p₂ ⋙ DefectObj.srcFunctor, inferInstance⟩ :=
    congrArg (fun k : middleTriples ⟶ netCells.C₀ => (⟨k.toFunctor, k.str⟩ :
      Σ J : MiddleTriples ⥤ FiniteNet, J.Braided)) wN
  have sM : (⟨(p₁ ⋙ StrictPullback.π₁ DefectObj.tgtFunctor
      (upperFunctor ⋙ DefectObj.srcFunctor)) ⋙ DefectObj.tgtFunctor, inferInstance⟩ :
        Σ J : MiddleTriples ⥤ FiniteNet, J.Braided) =
      ⟨(N ⋙ O.whiskerRightFunctor) ⋙ upperFunctor ⋙ DefectObj.srcFunctor, inferInstance⟩ :=
    congrArg (fun k : middleTriples ⟶ netCells.C₀ => (⟨k.toFunctor, k.str⟩ :
      Σ J : MiddleTriples ⥤ FiniteNet, J.Braided)) wM
  refine StrictPullback.Splitting.isMonoidal_comp (O.whiskerRightSplitting M) L
    (K := K ⋙ O.whiskerLeftFunctor) (NatIso.ofComponents _ _) fun x y => ?_
  let n := (tensorIso x.fst y.fst).inv ≫ μ p₁ x y
  let cL := (tensorIso (L.obj x) (L.obj y)).inv ≫ μ L x y
  let cN := (tensorIso (N.obj x) (N.obj y)).inv ≫ μ N x y
  let cM := (tensorIso (K.obj x) (K.obj y)).inv ≫ μ K x y
  have hLf : cL.fst = μ (p₁ ⋙ O.whiskerLeftFunctor) x y :=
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
  have hMs : cM.snd = μ (N ⋙ O.whiskerRightFunctor) x y :=
    have := ConcreteTwoCategory.isMonoidal_of_sigma_eq sM
    StrictPullback.lift_μ_snd (congrArg Sigma.fst sM) x y
  let S := O.whiskerRightSplitting M
  let S' := O.whiskerLeftSplitting M
  have ha : (S'.split x.fst y.fst).hom ≫ μ (p₁ ⋙ O.whiskerLeftFunctor) x y =
      O.whiskerLeftFunctor.map n := by
    show (S'.split x.fst y.fst).hom ≫ ((S'.split x.fst y.fst).inv ≫
      O.whiskerLeftFunctor.map (tensorIso x.fst y.fst).inv) ≫
        O.whiskerLeftFunctor.map (μ p₁ x y) = _
    rw [Category.assoc, Iso.hom_inv_id_assoc]
    exact (O.whiskerLeftFunctor.map_comp _ _).symm
  have hb : (S.split (N.obj x) (N.obj y)).hom ≫ μ (N ⋙ O.whiskerRightFunctor) x y =
      O.whiskerRightFunctor.map cN := by
    show (S.split (N.obj x) (N.obj y)).hom ≫ ((S.split (N.obj x) (N.obj y)).inv ≫
      O.whiskerRightFunctor.map (tensorIso (N.obj x) (N.obj y)).inv) ≫
        O.whiskerRightFunctor.map (μ N x y) = _
    rw [Category.assoc, Iso.hom_inv_id_assoc]
    exact (O.whiskerRightFunctor.map_comp _ _).symm
  have hd : (S'.split (K.obj x) (K.obj y)).hom ≫ μ (K ⋙ O.whiskerLeftFunctor) x y =
      O.whiskerLeftFunctor.map cM := by
    show (S'.split (K.obj x) (K.obj y)).hom ≫ ((S'.split (K.obj x) (K.obj y)).inv ≫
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
  show O.whiskerRightFunctor.map cL ≫ _ = _
  refine Eq.trans (congrArg (· ≫ _) (O.whiskerRightMap_congr hLf hLs _ wl)) ?_
  exact O.whiskerAssocMiddleIso_comparison M x.fst.eq x.eq y.fst.eq y.eq (x ⊗ y).fst.eq
    (x ⊗ y).eq n.fst n.snd (μ p₂ x y) n.w wn (μ (p₁ ⋙ O.whiskerLeftFunctor) x y) ha
    (μ (N ⋙ O.whiskerRightFunctor) x y) (hb.trans (O.whiskerRightMap_congr hNf hNs _ _)) wl wm
    (μ (K ⋙ O.whiskerLeftFunctor) x y)
    (hd.trans (O.whiskerLeftMap_congr hMf hMs _ _))

end Operations

end FieldTheoryResults.ConformalNets

end
