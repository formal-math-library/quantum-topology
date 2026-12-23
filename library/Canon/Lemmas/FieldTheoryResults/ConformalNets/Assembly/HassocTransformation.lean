/-
The associator of composition of defects as an invertible 2-morphism.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.AssociatorTensor
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.Base
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.TwoIso
import Canon.Lemmas.FieldTheoryResults.Dicategory.StrictPairs.Monoidality

/-!
# The associator of composition as a 2-morphism

The associators of three composable defects are natural and respect tensor products, so they form
an invertible 2-morphism between the two composites of composition with itself on triples.

## Main results

* `FieldTheoryResults.ConformalNets.Operations.compAssocIso_comparison`: the associator respects
  comparisons with tensor products.
* `FieldTheoryResults.ConformalNets.Operations.compAssocIso_isTwoIso`: the invertible 2-morphism.
-/

open CategoryTheory MonoidalCategory ConformalNet VonNeumannAlgebra
open FieldTheoryResults.ConcreteTwoCategory (smc lift fst snd)

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar
  FiniteNet.monoidalCategory FiniteNet.symmetricCategory DefectObj.monoidalCategory
  DefectObj.symmetricCategory DefectObj.srcBraided DefectObj.tgtBraided
  Operations.compBraided ConcreteTwoCategory.liftBraided

namespace Operations

open DefectObj (tensor tensorMap)

variable (O : Operations)

/-- **The associator respects comparisons**: on tensor products of composable defects it is the
tensor product of the associators, for comparisons given on composites. -/
theorem compAssocIso_comparison {X Y Z X' Y' Z' P Q R : DefectObj} (e₁ : X.tgt = Y.src)
    (e₂ : Y.tgt = Z.src) (e₁' : X'.tgt = Y'.src) (e₂' : Y'.tgt = Z'.src) (p : P.tgt = Q.src)
    (q : Q.tgt = R.src) (f : tensor X X' ⟶ P) (g : tensor Y Y' ⟶ Q) (h : tensor Z Z' ⟶ R)
    (w₁ : f.tgt ≫ eqToHom p = eqToHom (tensor_composable e₁ e₁') ≫ g.src)
    (w₂ : g.tgt ≫ eqToHom q = eqToHom (tensor_composable e₂ e₂') ≫ h.src)
    (a : tensor (O.compObj X Y e₁) (O.compObj X' Y' e₁') ⟶ O.compObj P Q p)
    (ha : O.splitTensor e₁ e₁' ≫ a = O.compMap (tensor_composable e₁ e₁') p f g w₁)
    (b : tensor (O.compObj Y Z e₂) (O.compObj Y' Z' e₂') ⟶ O.compObj Q R q)
    (hb : O.splitTensor e₂ e₂' ≫ b = O.compMap (tensor_composable e₂ e₂') q g h w₂)
    (wa : a.tgt ≫ eqToHom q = eqToHom (tensor_composable (X := O.compObj X Y e₁)
      (X' := O.compObj X' Y' e₁') e₂ e₂') ≫ h.src)
    (wb : f.tgt ≫ eqToHom p = eqToHom (tensor_composable (Y := O.compObj Y Z e₂)
      (Y' := O.compObj Y' Z' e₂') e₁ e₁') ≫ b.src)
    (d : tensor (O.compObj X (O.compObj Y Z e₂) e₁) (O.compObj X' (O.compObj Y' Z' e₂') e₁') ⟶
      O.compObj P (O.compObj Q R q) p)
    (hd : O.splitTensor (Y := O.compObj Y Z e₂) (Y' := O.compObj Y' Z' e₂') e₁ e₁' ≫ d =
      O.compMap (Y' := O.compObj Q R q) (tensor_composable (Y := O.compObj Y Z e₂)
        (Y' := O.compObj Y' Z' e₂') e₁ e₁') p f b wb) :
    O.compMap (X' := O.compObj P Q p) (tensor_composable (X := O.compObj X Y e₁)
          (X' := O.compObj X' Y' e₁') e₂ e₂') q a h wa ≫ (O.compAssocIso P Q R p q).hom =
      O.splitTensor (X := O.compObj X Y e₁) (X' := O.compObj X' Y' e₁') e₂ e₂' ≫
        tensorMap (O.compAssocIso X Y Z e₁ e₂).hom (O.compAssocIso X' Y' Z' e₁' e₂').hom ≫ d := by
  let s₁ := O.splitTensor e₁ e₁'
  let s₂ := O.splitTensor e₂ e₂'
  let K := tensor_composable (X := O.compObj X Y e₁) (X' := O.compObj X' Y' e₁') e₂ e₂'
  let L := tensor_composable (Y := O.compObj Y Z e₂) (Y' := O.compObj Y' Z' e₂') e₁ e₁'
  let T := tensor_composable e₂ e₂'
  let T' := tensor_composable e₁ e₁'
  have hs₁ : s₁.tgt = NetIso.id _ := O.splitTensor_tgt e₁ e₁'
  have hs₂ : s₂.src = NetIso.id _ := O.splitTensor_src e₂ e₂'
  have v₁ : s₁.tgt ≫ eqToHom K = eqToHom T ≫ DefectHom.src (𝟙 (tensor Z Z')) := by
    rw [hs₁]
    exact ((Category.id_comp _).trans (Category.comp_id _).symm)
  have v₂ : DefectHom.tgt (𝟙 (tensor X X')) ≫ eqToHom L = eqToHom T' ≫ s₂.src := by
    rw [hs₂]
    exact ((Category.id_comp _).trans (Category.comp_id _).symm)
  have : IsIso (O.compMap (X := O.compObj (tensor X X') (tensor Y Y') T') T K s₁
      (𝟙 (tensor Z Z')) v₁) := IsGroupoid.all_isIso _
  rw [← cancel_epi (O.compMap (X := O.compObj (tensor X X') (tensor Y Y') T') T K s₁
    (𝟙 (tensor Z Z')) v₁), ← Category.assoc,
    ← O.compMap_comp (X := O.compObj (tensor X X') (tensor Y Y') T') (X'' := O.compObj P Q p)
      T K q s₁ (𝟙 (tensor Z Z')) a h v₁ wa (by
        rw [ha, Category.id_comp]
        exact w₂)]
  have ht := O.compAssocIso_tensor e₁ e₂ e₁' e₂' v₂ v₁
  have hN := O.compAssocIso_natural (X := tensor X X') (Y := tensor Y Y') (Z := tensor Z Z')
    (X' := P) (Y' := Q) (Z' := R) T' T p q f g h w₁ w₂
  rw [← Category.assoc, ← Category.assoc] at ht
  calc
    _ = O.compMap (X := O.compObj (tensor X X') (tensor Y Y') T') (X' := O.compObj P Q p) T q
          (O.compMap T' p f g w₁) h w₂ ≫ (O.compAssocIso P Q R p q).hom := by
      exact congrArg (· ≫ _) (O.compMap_congr ha (Category.id_comp h) _ _)
    _ = (O.compAssocIso (tensor X X') (tensor Y Y') (tensor Z Z') T' T).hom ≫
          O.compMap (Y := O.compObj (tensor Y Y') (tensor Z Z') T) (Y' := O.compObj Q R q) T' p f
            (O.compMap T q g h w₂) w₁ := hN
    _ = (O.compAssocIso (tensor X X') (tensor Y Y') (tensor Z Z') T' T).hom ≫
          O.compMap (Y := O.compObj (tensor Y Y') (tensor Z Z') T) T' L (𝟙 (tensor X X')) s₂ v₂ ≫
            O.compMap (Y' := O.compObj Q R q) L p f b wb := by
      refine congrArg (_ ≫ ·) ?_
      rw [← O.compMap_comp (Y := O.compObj (tensor Y Y') (tensor Z Z') T)
        (Y'' := O.compObj Q R q) T' L p (𝟙 (tensor X X')) s₂ f b v₂ wb (by
        rw [hb, Category.id_comp]
        exact w₁)]
      exact O.compMap_congr (Category.id_comp f).symm hb.symm _ _
    _ = _ := by
      rw [← hd, ← Category.assoc, ← Category.assoc, ← Category.assoc, ht]
      simp only [Category.assoc]
      rfl

/-- Composable triples of defects. -/
abbrev DefectTriples : Type 1 :=
  StrictPullback
    (StrictPullback.π₂ DefectObj.tgtFunctor DefectObj.srcFunctor ⋙ DefectObj.tgtFunctor)
    DefectObj.srcFunctor

/-- Composable triples of defects as an object of symmetric monoidal categories. -/
abbrev defectTriples : smc.{1, 0}.Obj :=
  ConcreteTwoCategory.pullback (snd netCells.t₀ netCells.s₀ ≫ netCells.t₀) netCells.s₀

/-- The first two defects of a composable triple. -/
abbrev triplePair : defectTriples ⟶ netCells.H :=
  fst (snd netCells.t₀ netCells.s₀ ≫ netCells.t₀) netCells.s₀

/-- The last defect of a composable triple. -/
abbrev tripleLast : defectTriples ⟶ netCells.C₁ :=
  snd (snd netCells.t₀ netCells.s₀ ≫ netCells.t₀) netCells.s₀

open StrictPullback (tensorIso) in
open Functor.LaxMonoidal (μ) in
/-- **The associator of composition is an invertible 2-morphism** from the composite of three
defects, left two first, to that with the right two first. -/
theorem compAssocIso_isTwoIso
    (wL : (triplePair ≫ O.compHom) ≫ netCells.t₀ = tripleLast ≫ netCells.s₀)
    (wN : (triplePair ≫ netCells.hRight) ≫ netCells.t₀ = tripleLast ≫ netCells.s₀)
    (wM : (triplePair ≫ netCells.hLeft) ≫ netCells.t₀ =
      ((lift (triplePair ≫ netCells.hRight) tripleLast wN : defectTriples ⟶ netCells.H) ≫
        O.compHom) ≫ netCells.s₀) :
    ConcreteTwoCategory.IsTwoIso
      ((lift (triplePair ≫ O.compHom) tripleLast wL : defectTriples ⟶ netCells.H) ≫ O.compHom)
      ((lift (triplePair ≫ netCells.hLeft)
          ((lift (triplePair ≫ netCells.hRight) tripleLast wN : defectTriples ⟶ netCells.H) ≫
            O.compHom) wM : defectTriples ⟶ netCells.H) ≫ O.compHom)
      fun x => O.compAssocIso x.fst.fst x.fst.snd x.snd x.fst.eq x.eq := by
  refine ConcreteTwoCategory.isTwoIso_smc _ _ _ (fun {x y} m =>
    O.compAssocIso_natural (X := x.fst.fst) (Y := x.fst.snd) (Z := x.snd) (X' := y.fst.fst)
      (Y' := y.fst.snd) (Z' := y.snd) x.fst.eq x.eq y.fst.eq y.eq m.fst.fst m.fst.snd m.snd
      m.fst.w m.w) ?_
  let hL : defectTriples ⟶ netCells.H := lift (triplePair ≫ O.compHom) tripleLast wL
  let hN : defectTriples ⟶ netCells.H := lift (triplePair ≫ netCells.hRight) tripleLast wN
  let hM : defectTriples ⟶ netCells.H :=
    lift (triplePair ≫ netCells.hLeft) (hN ≫ O.compHom) wM
  let L : DefectTriples ⥤ DefectPairs := hL.toFunctor
  let N : DefectTriples ⥤ DefectPairs := hN.toFunctor
  let M : DefectTriples ⥤ DefectPairs := hM.toFunctor
  let : L.Braided := hL.str
  let : N.Braided := hN.str
  let : M.Braided := hM.str
  let p₁ := StrictPullback.π₁
    (StrictPullback.π₂ DefectObj.tgtFunctor DefectObj.srcFunctor ⋙ DefectObj.tgtFunctor)
    DefectObj.srcFunctor
  let p₂ := StrictPullback.π₂
    (StrictPullback.π₂ DefectObj.tgtFunctor DefectObj.srcFunctor ⋙ DefectObj.tgtFunctor)
    DefectObj.srcFunctor
  have sL : (⟨(p₁ ⋙ O.compFunctor) ⋙ DefectObj.tgtFunctor, inferInstance⟩ :
      Σ J : DefectTriples ⥤ FiniteNet, J.Braided) = ⟨p₂ ⋙ DefectObj.srcFunctor, inferInstance⟩ :=
    congrArg (fun k : defectTriples ⟶ netCells.C₀ => (⟨k.toFunctor, k.str⟩ :
      Σ J : DefectTriples ⥤ FiniteNet, J.Braided)) wL
  have sN : (⟨(p₁ ⋙ StrictPullback.π₂ DefectObj.tgtFunctor DefectObj.srcFunctor) ⋙
      DefectObj.tgtFunctor, inferInstance⟩ : Σ J : DefectTriples ⥤ FiniteNet, J.Braided) =
      ⟨p₂ ⋙ DefectObj.srcFunctor, inferInstance⟩ :=
    congrArg (fun k : defectTriples ⟶ netCells.C₀ => (⟨k.toFunctor, k.str⟩ :
      Σ J : DefectTriples ⥤ FiniteNet, J.Braided)) wN
  have sM : (⟨(p₁ ⋙ StrictPullback.π₁ DefectObj.tgtFunctor DefectObj.srcFunctor) ⋙
      DefectObj.tgtFunctor, inferInstance⟩ : Σ J : DefectTriples ⥤ FiniteNet, J.Braided) =
      ⟨(N ⋙ O.compFunctor) ⋙ DefectObj.srcFunctor, inferInstance⟩ :=
    congrArg (fun k : defectTriples ⟶ netCells.C₀ => (⟨k.toFunctor, k.str⟩ :
      Σ J : DefectTriples ⥤ FiniteNet, J.Braided)) wM
  refine StrictPullback.Splitting.isMonoidal_comp O.compSplitting L
    (K := M ⋙ O.compFunctor) (NatIso.ofComponents _ _) fun x y => ?_
  let n := (tensorIso x.fst y.fst).inv ≫ μ p₁ x y
  let cL := (tensorIso (L.obj x) (L.obj y)).inv ≫ μ L x y
  let cN := (tensorIso (N.obj x) (N.obj y)).inv ≫ μ N x y
  let cM := (tensorIso (M.obj x) (M.obj y)).inv ≫ μ M x y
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
  have hMs : cM.snd = μ (N ⋙ O.compFunctor) x y :=
    have := ConcreteTwoCategory.isMonoidal_of_sigma_eq sM
    StrictPullback.lift_μ_snd (congrArg Sigma.fst sM) x y
  let S := O.compSplitting
  have ha : (S.split x.fst y.fst).hom ≫ μ (p₁ ⋙ O.compFunctor) x y = O.compFunctor.map n := by
    show (S.split x.fst y.fst).hom ≫ ((S.split x.fst y.fst).inv ≫
      O.compFunctor.map (tensorIso x.fst y.fst).inv) ≫ O.compFunctor.map (μ p₁ x y) = _
    rw [Category.assoc, Iso.hom_inv_id_assoc]
    exact (O.compFunctor.map_comp _ _).symm
  have hb : (S.split (N.obj x) (N.obj y)).hom ≫ μ (N ⋙ O.compFunctor) x y =
      O.compFunctor.map cN := by
    show (S.split (N.obj x) (N.obj y)).hom ≫ ((S.split (N.obj x) (N.obj y)).inv ≫
      O.compFunctor.map (tensorIso (N.obj x) (N.obj y)).inv) ≫ O.compFunctor.map (μ N x y) = _
    rw [Category.assoc, Iso.hom_inv_id_assoc]
    exact (O.compFunctor.map_comp _ _).symm
  have hd : (S.split (M.obj x) (M.obj y)).hom ≫ μ (M ⋙ O.compFunctor) x y =
      O.compFunctor.map cM := by
    show (S.split (M.obj x) (M.obj y)).hom ≫ ((S.split (M.obj x) (M.obj y)).inv ≫
      O.compFunctor.map (tensorIso (M.obj x) (M.obj y)).inv) ≫ O.compFunctor.map (μ M x y) = _
    rw [Category.assoc, Iso.hom_inv_id_assoc]
    exact (O.compFunctor.map_comp _ _).symm
  have wl := cL.w
  rw [hLf, hLs] at wl
  have wn := cN.w
  rw [hNf, hNs] at wn
  have wm := cM.w
  rw [hMf, hMs] at wm
  show O.compFunctor.map cL ≫ _ = _
  refine Eq.trans (congrArg (· ≫ _) (O.compMap_congr hLf hLs _ wl)) ?_
  exact O.compAssocIso_comparison x.fst.eq x.eq y.fst.eq y.eq (x ⊗ y).fst.eq (x ⊗ y).eq n.fst n.snd
    (μ p₂ x y) n.w wn (μ (p₁ ⋙ O.compFunctor) x y) ha (μ (N ⋙ O.compFunctor) x y)
    (hb.trans (O.compMap_congr hNf hNs _ _)) wl wm (μ (M ⋙ O.compFunctor) x y)
    (hd.trans (O.compMap_congr hMf hMs _ _))

end Operations

end FieldTheoryResults.ConformalNets

end
