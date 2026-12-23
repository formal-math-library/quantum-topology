/-
The unitors and the associator of vertical composition as invertible 2-morphisms.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.Operations
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.TwoIso
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.VerticalCells
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalCells.CellTensor
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.IdentityPairs
import Canon.Lemmas.FieldTheoryResults.Dicategory.StrictPairs.Monoidality

/-!
# The vertical identities and the vertical associator are invertible 2-morphisms

As families on sectors and composable triples of sectors the two vertical identities and the
vertical associator are natural and monoidal, for vertical composition with the structure of the
interchanges.

## Main results

* `FieldTheoryResults.ConformalNets.Operations.topIdIso_isTwoIso`,
  `FieldTheoryResults.ConformalNets.Operations.bottomIdIso_isTwoIso`: the vertical identities.
* `FieldTheoryResults.ConformalNets.Operations.vassocIso_comparison`: the associator respects comparisons
  with tensor products.
* `FieldTheoryResults.ConformalNets.Operations.vassocIso_isTwoIso`: the vertical associator.
-/

noncomputable section

open CategoryTheory MonoidalCategory ConformalNet VonNeumannAlgebra
open FieldTheoryResults.ConcreteTwoCategory (smc lift fst snd IsTwoIso)
open Functor.LaxMonoidal (μ)

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar
  FiniteNet.monoidalCategory FiniteNet.symmetricCategory DefectObj.monoidalCategory
  DefectObj.symmetricCategory SectorObj.monoidalCategory SectorObj.symmetricCategory
  DefectObj.srcBraided DefectObj.tgtBraided SectorObj.upperBraided SectorObj.lowerBraided
  Operations.vacuumBraided ConcreteTwoCategory.liftBraided

open SectorObj (upperFunctor lowerFunctor)

namespace Operations

variable {O : Operations} (b : O.VerticalBraiding)

/-- **The top identity is an invertible 2-morphism.** -/
theorem topIdIso_isTwoIso
    (w : (netCells.s₁ ≫ O.vacuumHom) ≫ netCells.t₁ = 𝟙 netCells.C₂ ≫ netCells.s₁) :
    IsTwoIso (lift (netCells.s₁ ≫ O.vacuumHom) (𝟙 _) w ≫ O.vertHom b) (𝟙 netCells.C₂)
      fun h => O.topIdIso h := by
  let L := lift (f := netCells.t₁) (g := netCells.s₁) (netCells.s₁ ≫ O.vacuumHom) (𝟙 _) w
  let L' : SectorObj ⥤ SectorPairs := L.toFunctor
  let : L'.Braided := L.str
  have hs : (⟨(upperFunctor ⋙ O.vacuumFunctor) ⋙ lowerFunctor, inferInstance⟩ :
      Σ J : SectorObj ⥤ DefectObj, J.Braided) = ⟨𝟭 SectorObj ⋙ upperFunctor, inferInstance⟩ :=
    congrArg (fun k : netCells.C₂ ⟶ netCells.C₁ => (⟨k.toFunctor, k.str⟩ :
      Σ J : SectorObj ⥤ DefectObj, J.Braided)) w
  have := ConcreteTwoCategory.isMonoidal_of_sigma_eq hs
  have hl := StrictPullback.lift_μ_fst (congrArg Sigma.fst hs)
  have hr := StrictPullback.lift_μ_snd (congrArg Sigma.fst hs)
  let e : L' ⋙ O.vertFunctor ≅ 𝟭 SectorObj :=
    NatIso.ofComponents (fun h => O.topIdIso h) fun {h k} m => O.topIdIso_natural m (L'.map m).w
  refine ConcreteTwoCategory.isTwoIso_smc _ _ _ (fun m => e.hom.naturality m) ?_
  refine b.splitting.isMonoidal_comp L' e fun x y => ?_
  let q : StrictPullback.tensorPair (L'.obj x) (L'.obj y) ⟶ L'.obj (SectorObj.tensor x y) :=
    { fst := O.vacuumComparison (upperFunctor.obj x) (upperFunctor.obj y)
      snd := 𝟙 (SectorObj.tensor x y)
      w := (congrArg (· ≫ _) (O.lower_vacuumComparison _ _)).trans
        ((Category.id_comp _).trans ((Category.comp_id _).symm.trans
          (congrArg (eqToHom _ ≫ ·) (upperFunctor.map_id _).symm))) }
  have hdec : (StrictPullback.tensorIso (L'.obj x) (L'.obj y)).inv ≫ μ L' x y = q := by
    refine StrictPullback.hom_ext ((hl x y).trans ?_) (hr x y)
    exact (congrArg (_ ≫ ·) (O.vacuumFunctor.map_id _)).trans (Category.comp_id _)
  refine (congrArg (O.vertFunctor.map · ≫ _) hdec).trans ?_
  rw [b.split_hom]
  exact (O.topIdIso_tensor x y q.w).trans (congrArg (_ ≫ ·) (Category.comp_id _).symm)

/-- **The bottom identity is an invertible 2-morphism.** -/
theorem bottomIdIso_isTwoIso
    (w : 𝟙 netCells.C₂ ≫ netCells.t₁ = (netCells.t₁ ≫ O.vacuumHom) ≫ netCells.s₁) :
    IsTwoIso (lift (𝟙 _) (netCells.t₁ ≫ O.vacuumHom) w ≫ O.vertHom b) (𝟙 netCells.C₂)
      fun h => O.bottomIdIso h := by
  let L := lift (f := netCells.t₁) (g := netCells.s₁) (𝟙 _) (netCells.t₁ ≫ O.vacuumHom) w
  let L' : SectorObj ⥤ SectorPairs := L.toFunctor
  let : L'.Braided := L.str
  have hs : (⟨𝟭 SectorObj ⋙ lowerFunctor, inferInstance⟩ :
      Σ J : SectorObj ⥤ DefectObj, J.Braided) =
      ⟨(lowerFunctor ⋙ O.vacuumFunctor) ⋙ upperFunctor, inferInstance⟩ :=
    congrArg (fun k : netCells.C₂ ⟶ netCells.C₁ => (⟨k.toFunctor, k.str⟩ :
      Σ J : SectorObj ⥤ DefectObj, J.Braided)) w
  have := ConcreteTwoCategory.isMonoidal_of_sigma_eq hs
  have hl := StrictPullback.lift_μ_fst (congrArg Sigma.fst hs)
  have hr := StrictPullback.lift_μ_snd (congrArg Sigma.fst hs)
  let e : L' ⋙ O.vertFunctor ≅ 𝟭 SectorObj :=
    NatIso.ofComponents (fun h => O.bottomIdIso h) fun {h k} m =>
      O.bottomIdIso_natural m (L'.map m).w
  refine ConcreteTwoCategory.isTwoIso_smc _ _ _ (fun m => e.hom.naturality m) ?_
  refine b.splitting.isMonoidal_comp L' e fun x y => ?_
  let q : StrictPullback.tensorPair (L'.obj x) (L'.obj y) ⟶ L'.obj (SectorObj.tensor x y) :=
    { fst := 𝟙 (SectorObj.tensor x y)
      snd := O.vacuumComparison (lowerFunctor.obj x) (lowerFunctor.obj y)
      w := (congrArg (· ≫ _) (lowerFunctor.map_id _)).trans
        ((Category.id_comp _).trans ((Category.comp_id _).symm.trans
          (congrArg (eqToHom _ ≫ ·)
            (O.upper_vacuumComparison (lowerFunctor.obj x) (lowerFunctor.obj y)).symm))) }
  have hdec : (StrictPullback.tensorIso (L'.obj x) (L'.obj y)).inv ≫ μ L' x y = q := by
    refine StrictPullback.hom_ext (hl x y) ((hr x y).trans ?_)
    exact (congrArg (_ ≫ ·) (O.vacuumFunctor.map_id _)).trans (Category.comp_id _)
  refine (congrArg (O.vertFunctor.map · ≫ _) hdec).trans ?_
  rw [b.split_hom]
  exact (O.bottomIdIso_tensor x y q.w).trans (congrArg (_ ≫ ·) (Category.comp_id _).symm)

omit b in
/-- Vertical composites of equal morphisms are equal. -/
theorem vertMap_congr {H K H' K' : SectorObj} {e : lowerFunctor.obj H = upperFunctor.obj K}
    {e' : lowerFunctor.obj H' = upperFunctor.obj K'} {f f' : H ⟶ H'} {g g' : K ⟶ K'}
    (hf : f = f') (hg : g = g')
    (w : lowerFunctor.map f ≫ eqToHom e' = eqToHom e ≫ upperFunctor.map g)
    (w' : lowerFunctor.map f' ≫ eqToHom e' = eqToHom e ≫ upperFunctor.map g') :
    O.vertMap e e' f g w = O.vertMap e e' f' g' w' := by
  subst hf hg
  rfl

omit b in
/-- **The associator respects comparisons**: on tensor products of composable sectors it is the
tensor product of the associators, for comparisons given on composites. -/
theorem vassocIso_comparison {h k l h' k' l' P Q R : SectorObj}
    (e : lowerFunctor.obj h = upperFunctor.obj k) (e₂ : lowerFunctor.obj k = upperFunctor.obj l)
    (e' : lowerFunctor.obj h' = upperFunctor.obj k')
    (e₂' : lowerFunctor.obj k' = upperFunctor.obj l')
    (p : lowerFunctor.obj P = upperFunctor.obj Q) (q : lowerFunctor.obj Q = upperFunctor.obj R)
    (f : SectorObj.tensor h h' ⟶ P) (g : SectorObj.tensor k k' ⟶ Q)
    (m : SectorObj.tensor l l' ⟶ R)
    (w : lowerFunctor.map f ≫ eqToHom p =
      eqToHom (tensor_vertComposable e e') ≫ upperFunctor.map g)
    (w' : lowerFunctor.map g ≫ eqToHom q =
      eqToHom (tensor_vertComposable e₂ e₂') ≫ upperFunctor.map m)
    (a : SectorObj.tensor (O.vertObj e) (O.vertObj e') ⟶ O.vertObj p)
    (ha : O.splitVert e e' ≫ a = O.vertMap (tensor_vertComposable e e') p f g w)
    (c : SectorObj.tensor (O.vertObj e₂) (O.vertObj e₂') ⟶ O.vertObj q)
    (hc : O.splitVert e₂ e₂' ≫ c = O.vertMap (tensor_vertComposable e₂ e₂') q g m w')
    (wa : lowerFunctor.map a ≫ eqToHom ((O.lower_vertObj p).trans q) =
      eqToHom (tensor_vertComposable ((O.lower_vertObj e).trans e₂)
        ((O.lower_vertObj e').trans e₂')) ≫ upperFunctor.map m)
    (wc : lowerFunctor.map f ≫ eqToHom (p.trans (O.upper_vertObj q).symm) =
      eqToHom (tensor_vertComposable (e.trans (O.upper_vertObj e₂).symm)
        (e'.trans (O.upper_vertObj e₂').symm)) ≫ upperFunctor.map c)
    (d : SectorObj.tensor (O.vertObj (e.trans (O.upper_vertObj e₂).symm))
        (O.vertObj (e'.trans (O.upper_vertObj e₂').symm)) ⟶
      O.vertObj (p.trans (O.upper_vertObj q).symm))
    (hd : O.splitVert (e.trans (O.upper_vertObj e₂).symm) (e'.trans (O.upper_vertObj e₂').symm) ≫
        d = O.vertMap _ _ f c wc) :
    O.vertMap _ _ a m wa ≫ (O.vassocIso P Q R p q).hom =
      O.splitVert ((O.lower_vertObj e).trans e₂) ((O.lower_vertObj e').trans e₂') ≫
        SectorObj.tensorMap (O.vassocIso h k l e e₂).hom (O.vassocIso h' k' l' e' e₂').hom ≫
          d := by
  let E := tensor_vertComposable e e'
  let E₂ := tensor_vertComposable e₂ e₂'
  let L := (O.lower_vertObj E).trans E₂
  let U := E.trans (O.upper_vertObj E₂).symm
  have v : lowerFunctor.map (O.splitVert e e') ≫ eqToHom (tensor_vertComposable
        ((O.lower_vertObj e).trans e₂) ((O.lower_vertObj e').trans e₂')) =
      eqToHom L ≫ upperFunctor.map (𝟙 (SectorObj.tensor l l')) := by
    obtain ⟨h₀, he⟩ := O.lower_splitVert e e'
    rw [he, upperFunctor.map_id, eqToHom_trans]
    exact (Category.comp_id _).symm
  have v' : lowerFunctor.map (𝟙 (SectorObj.tensor h h')) ≫ eqToHom (tensor_vertComposable
        (e.trans (O.upper_vertObj e₂).symm) (e'.trans (O.upper_vertObj e₂').symm)) =
      eqToHom U ≫ upperFunctor.map (O.splitVert e₂ e₂') := by
    obtain ⟨h₀, he⟩ := O.upper_splitVert e₂ e₂'
    rw [he, lowerFunctor.map_id, eqToHom_trans]
    exact Category.id_comp _
  have := O.isIso_splitVert e e'
  have : IsIso (O.vertMap L _ (O.splitVert e e') (𝟙 _) v) := O.isIso_vertMap _ _ _ _ _
  have w₁ : lowerFunctor.map (O.vertMap E p f g w) ≫ eqToHom ((O.lower_vertObj p).trans q) =
      eqToHom L ≫ upperFunctor.map m := by
    rw [← ha, Functor.map_comp, Category.assoc, wa, ← Category.assoc, v, upperFunctor.map_id,
      Category.comp_id]
  have w₂ : lowerFunctor.map f ≫ eqToHom (p.trans (O.upper_vertObj q).symm) =
      eqToHom U ≫ upperFunctor.map (O.vertMap E₂ q g m w') := by
    rw [← hc, Functor.map_comp, wc, ← Category.assoc, ← v', lowerFunctor.map_id,
      Category.id_comp]
  rw [← cancel_epi (O.vertMap L _ (O.splitVert e e') (𝟙 _) v), ← Category.assoc,
    ← O.vertMap_comp L _ _ (O.splitVert e e') (𝟙 _) a m v wa (by
      rw [ha, Category.id_comp]
      exact w₁)]
  have ht := O.vassocIso_tensor e e₂ e' e₂' v v'
  have hN := O.vassocIso_natural E E₂ p q f g m w w' w₁ w₂
  rw [← Category.assoc, ← Category.assoc] at ht
  calc
    _ = O.vertMap L ((O.lower_vertObj p).trans q) (O.vertMap E p f g w) m w₁ ≫
          (O.vassocIso P Q R p q).hom :=
      congrArg (· ≫ _) (vertMap_congr ha (Category.id_comp m) _ _)
    _ = (O.vassocIso (SectorObj.tensor h h') (SectorObj.tensor k k') (SectorObj.tensor l l')
          E E₂).hom ≫ O.vertMap U (p.trans (O.upper_vertObj q).symm) f
            (O.vertMap E₂ q g m w') w₂ := hN
    _ = (O.vassocIso (SectorObj.tensor h h') (SectorObj.tensor k k') (SectorObj.tensor l l')
          E E₂).hom ≫ O.vertMap U _ (𝟙 (SectorObj.tensor h h')) (O.splitVert e₂ e₂') v' ≫
            O.vertMap _ (p.trans (O.upper_vertObj q).symm) f c wc := by
      refine congrArg (_ ≫ ·) ?_
      rw [← O.vertMap_comp U _ _ (𝟙 (SectorObj.tensor h h')) (O.splitVert e₂ e₂') f c v' wc (by
        rw [hc, Category.id_comp]
        exact w₂)]
      exact vertMap_congr (Category.id_comp f).symm hc.symm _ _
    _ = _ := by
      rw [← hd, ← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc,
        Category.assoc _ _ (O.splitVert _ _)]
      exact (congrArg (· ≫ d) (by simpa only [Category.assoc] using ht.symm)).trans (by simp)

/-- After a splitting the comparison of a composite with vertical composition is the value at the
comparison of pairs. -/
theorem splitVert_comp_μ {T : Type 1} [Category.{0} T] [MonoidalCategory T] [SymmetricCategory T]
    (L : T ⥤ SectorPairs) [L.Braided] (x y : T) :
    letI := b.braided
    O.splitVert (L.obj x).eq (L.obj y).eq ≫ μ (L ⋙ O.vertFunctor) x y =
      O.vertFunctor.map ((StrictPullback.tensorIso (L.obj x) (L.obj y)).inv ≫ μ L x y) := by
  rw [← b.split_hom (L.obj x) (L.obj y)]
  exact b.splitting.split_comp_μ L x y

/-- Composable triples of sectors. -/
abbrev SectorTriples : Type 1 :=
  StrictPullback (StrictPullback.π₂ lowerFunctor upperFunctor ⋙ lowerFunctor) upperFunctor

/-- Composable triples of sectors as an object of symmetric monoidal categories. -/
abbrev sectorTriples : smc.{1, 0}.Obj :=
  ConcreteTwoCategory.pullback (snd netCells.t₁ netCells.s₁ ≫ netCells.t₁) netCells.s₁

/-- The upper two sectors of a composable triple. -/
abbrev sectorTriplePair : sectorTriples ⟶ netCells.V :=
  fst (snd netCells.t₁ netCells.s₁ ≫ netCells.t₁) netCells.s₁

/-- The lowest sector of a composable triple. -/
abbrev sectorTripleLast : sectorTriples ⟶ netCells.C₂ :=
  snd (snd netCells.t₁ netCells.s₁ ≫ netCells.t₁) netCells.s₁

set_option maxHeartbeats 400000 in
-- the composites of lifts into pairs with one image make the unifications slow
open StrictPullback (tensorIso) in
/-- **The vertical associator is an invertible 2-morphism** from the composite of three sectors,
upper two first, to that with the lower two first. -/
theorem vassocIso_isTwoIso
    (wL : (sectorTriplePair ≫ O.vertHom b) ≫ netCells.t₁ = sectorTripleLast ≫ netCells.s₁)
    (wN : (sectorTriplePair ≫ netCells.vLower) ≫ netCells.t₁ = sectorTripleLast ≫ netCells.s₁)
    (wM : (sectorTriplePair ≫ netCells.vUpper) ≫ netCells.t₁ =
      ((lift (sectorTriplePair ≫ netCells.vLower) sectorTripleLast wN :
          sectorTriples ⟶ netCells.V) ≫ O.vertHom b) ≫ netCells.s₁) :
    IsTwoIso
      ((lift (sectorTriplePair ≫ O.vertHom b) sectorTripleLast wL : sectorTriples ⟶ netCells.V) ≫
        O.vertHom b)
      ((lift (sectorTriplePair ≫ netCells.vUpper)
          ((lift (sectorTriplePair ≫ netCells.vLower) sectorTripleLast wN :
            sectorTriples ⟶ netCells.V) ≫ O.vertHom b) wM : sectorTriples ⟶ netCells.V) ≫
        O.vertHom b)
      fun x => O.vassocIso x.fst.fst x.fst.snd x.snd x.fst.eq x.eq := by
  let hL : sectorTriples ⟶ netCells.V := lift (sectorTriplePair ≫ O.vertHom b) sectorTripleLast wL
  let hN : sectorTriples ⟶ netCells.V :=
    lift (sectorTriplePair ≫ netCells.vLower) sectorTripleLast wN
  let hM : sectorTriples ⟶ netCells.V :=
    lift (sectorTriplePair ≫ netCells.vUpper) (hN ≫ O.vertHom b) wM
  let L : SectorTriples ⥤ SectorPairs := hL.toFunctor
  let N : SectorTriples ⥤ SectorPairs := hN.toFunctor
  let M : SectorTriples ⥤ SectorPairs := hM.toFunctor
  let e : L ⋙ O.vertFunctor ≅ M ⋙ O.vertFunctor :=
    NatIso.ofComponents (fun x => O.vassocIso x.fst.fst x.fst.snd x.snd x.fst.eq x.eq)
      fun {x y} m => by
        dsimp only [L, M, hL, hM, hN, lift, fst, snd, Functor.comp_map, Functor.comp_obj,
          StrictPullback.lift, StrictPullback.π₁, StrictPullback.π₂, vertFunctor, vertHom,
          CategoryStruct.comp, Functor.comp, sectorTriplePair, sectorTripleLast, netCells,
          Dicategory.Cells.vUpper, Dicategory.Cells.vLower]
        exact O.vassocIso_natural x.fst.eq x.eq y.fst.eq y.eq m.fst.fst m.fst.snd m.snd m.fst.w
          m.w _ _
  refine ConcreteTwoCategory.isTwoIso_smc _ _ _ (fun m => e.hom.naturality m) ?_
  let : O.vertFunctor.Braided := b.braided
  let : L.Braided := hL.str
  let : N.Braided := hN.str
  let : M.Braided := hM.str
  let p₁ := StrictPullback.π₁
    (StrictPullback.π₂ lowerFunctor upperFunctor ⋙ lowerFunctor) upperFunctor
  let p₂ := StrictPullback.π₂
    (StrictPullback.π₂ lowerFunctor upperFunctor ⋙ lowerFunctor) upperFunctor
  have sL : (⟨(p₁ ⋙ O.vertFunctor) ⋙ lowerFunctor, inferInstance⟩ :
      Σ J : SectorTriples ⥤ DefectObj, J.Braided) = ⟨p₂ ⋙ upperFunctor, inferInstance⟩ :=
    congrArg (fun k : sectorTriples ⟶ netCells.C₁ => (⟨k.toFunctor, k.str⟩ :
      Σ J : SectorTriples ⥤ DefectObj, J.Braided)) wL
  have sN : (⟨(p₁ ⋙ StrictPullback.π₂ lowerFunctor upperFunctor) ⋙ lowerFunctor,
      inferInstance⟩ : Σ J : SectorTriples ⥤ DefectObj, J.Braided) =
      ⟨p₂ ⋙ upperFunctor, inferInstance⟩ :=
    congrArg (fun k : sectorTriples ⟶ netCells.C₁ => (⟨k.toFunctor, k.str⟩ :
      Σ J : SectorTriples ⥤ DefectObj, J.Braided)) wN
  have sM : (⟨(p₁ ⋙ StrictPullback.π₁ lowerFunctor upperFunctor) ⋙ lowerFunctor,
      inferInstance⟩ : Σ J : SectorTriples ⥤ DefectObj, J.Braided) =
      ⟨(N ⋙ O.vertFunctor) ⋙ upperFunctor, inferInstance⟩ :=
    congrArg (fun k : sectorTriples ⟶ netCells.C₁ => (⟨k.toFunctor, k.str⟩ :
      Σ J : SectorTriples ⥤ DefectObj, J.Braided)) wM
  refine StrictPullback.Splitting.isMonoidal_comp b.splitting L
    (K := M ⋙ O.vertFunctor) (NatIso.ofComponents _ _) fun x y => ?_
  let n := (tensorIso x.fst y.fst).inv ≫ μ p₁ x y
  let cL := (tensorIso (L.obj x) (L.obj y)).inv ≫ μ L x y
  let cN := (tensorIso (N.obj x) (N.obj y)).inv ≫ μ N x y
  let cM := (tensorIso (M.obj x) (M.obj y)).inv ≫ μ M x y
  have hLf : cL.fst = μ (p₁ ⋙ O.vertFunctor) x y :=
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
  have hMs : cM.snd = μ (N ⋙ O.vertFunctor) x y :=
    have := ConcreteTwoCategory.isMonoidal_of_sigma_eq sM
    StrictPullback.lift_μ_snd (congrArg Sigma.fst sM) x y
  have ha : O.splitVert x.fst.eq y.fst.eq ≫ μ (p₁ ⋙ O.vertFunctor) x y =
      O.vertFunctor.map n := splitVert_comp_μ b p₁ x y
  have hb : O.splitVert (N.obj x).eq (N.obj y).eq ≫ μ (N ⋙ O.vertFunctor) x y =
      O.vertFunctor.map cN := splitVert_comp_μ b N x y
  have hd : O.splitVert (M.obj x).eq (M.obj y).eq ≫ μ (M ⋙ O.vertFunctor) x y =
      O.vertFunctor.map cM := splitVert_comp_μ b M x y
  have wl := cL.w
  rw [hLf, hLs] at wl
  have wn := cN.w
  rw [hNf, hNs] at wn
  have wm := cM.w
  rw [hMf, hMs] at wm
  have hd' : O.splitVert (M.obj x).eq (M.obj y).eq ≫ μ (M ⋙ O.vertFunctor) x y =
      O.vertMap (StrictPullback.tensorPair (M.obj x) (M.obj y)).eq (M.obj (x ⊗ y)).eq n.fst
        (μ (N ⋙ O.vertFunctor) x y) wm :=
    hd.trans (vertMap_congr hMf hMs _ _)
  have hb' : O.splitVert (N.obj x).eq (N.obj y).eq ≫ μ (N ⋙ O.vertFunctor) x y =
      O.vertMap (StrictPullback.tensorPair (N.obj x) (N.obj y)).eq (N.obj (x ⊗ y)).eq n.snd
        (μ p₂ x y) wn :=
    hb.trans (vertMap_congr hNf hNs _ _)
  let d : SectorObj.tensor
      (O.vertObj (K := O.vertObj x.eq) (x.fst.eq.trans (O.upper_vertObj x.eq).symm))
      (O.vertObj (K := O.vertObj y.eq) (y.fst.eq.trans (O.upper_vertObj y.eq).symm)) ⟶
      O.vertObj (K := O.vertObj (x ⊗ y).eq)
        ((x ⊗ y).fst.eq.trans (O.upper_vertObj (x ⊗ y).eq).symm) := μ (M ⋙ O.vertFunctor) x y
  have hd2 : O.splitVert (K := O.vertObj x.eq) (K' := O.vertObj y.eq)
      (x.fst.eq.trans (O.upper_vertObj x.eq).symm) (y.fst.eq.trans (O.upper_vertObj y.eq).symm) ≫
      d = O.vertMap (K := SectorObj.tensor (O.vertObj x.eq) (O.vertObj y.eq))
        (K' := O.vertObj (x ⊗ y).eq) (tensor_vertComposable
          (x.fst.eq.trans (O.upper_vertObj x.eq).symm) (y.fst.eq.trans (O.upper_vertObj y.eq).symm))
        ((x ⊗ y).fst.eq.trans (O.upper_vertObj (x ⊗ y).eq).symm) n.fst
        (μ (N ⋙ O.vertFunctor) x y) wm := by
    have h := hd'
    dsimp only [d, M, N, hM, hN, lift, fst, snd, StrictPullback.lift, StrictPullback.π₁,
      StrictPullback.π₂, StrictPullback.tensorPair, vertFunctor, vertHom, CategoryStruct.comp,
      Functor.comp, sectorTriplePair, sectorTripleLast, netCells, Dicategory.Cells.vUpper,
      Dicategory.Cells.vLower] at h ⊢
    exact h
  show O.vertFunctor.map cL ≫ _ = _
  refine Eq.trans (congrArg (· ≫ _) (vertMap_congr hLf hLs _ wl)) ?_
  rw [b.split_hom]
  have key := O.vassocIso_comparison x.fst.eq x.eq y.fst.eq y.eq (x ⊗ y).fst.eq (x ⊗ y).eq n.fst
    n.snd
    (μ p₂ x y) n.w wn (μ (p₁ ⋙ O.vertFunctor) x y) ha (μ (N ⋙ O.vertFunctor) x y)
    hb' wl wm d hd2
  dsimp only [d, e, L, M, N, hL, hM, hN, NatIso.ofComponents_hom_app, lift, fst, snd,
    StrictPullback.lift, StrictPullback.π₁, StrictPullback.π₂, StrictPullback.tensorPair,
    vertFunctor, vertHom, CategoryStruct.comp, Functor.comp, sectorTriplePair, sectorTripleLast,
    netCells, Dicategory.Cells.vUpper, Dicategory.Cells.vLower, p₁, p₂, n] at key ⊢
  exact key

end Operations

end FieldTheoryResults.ConformalNets

end
