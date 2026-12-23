import Canon.Lemmas.CircleCore.CommonModels
import Canon.Lemmas.CircleCore.States.SpaceSpans
import Canon.Lemmas.FurtherTheory.FusionLoops.Families.HoPullback
import Canon.Lemmas.FurtherTheory.FusionLoops.Scalars.Transfer
import Canon.Lemmas.HigherFusion.GappedBoundary.PairTheory
import Canon.Lemmas.HigherFusion.Pants.StrictModels

/-!
# Strict models of pairs

The cells over `⟨2⟩` of a symmetric monoidal higher category are the pairs of its cells, and pairs
form a symmetric monoidal higher category again. If the given one is injectively fibrant, then
there is an injectively fibrant model of the pairs with strict maps for the parts and the fold of a
pair. A construction that is natural in strict maps keeps products with endomorphisms of the unit,
as these are folds of pairs.

## Main definition

* `AdditionalLemmas.CircleCore.PairModel`

## Main results

* `AdditionalLemmas.CircleCore.nonempty_pairModel`
* `AdditionalLemmas.CircleCore.PairModel.isUnitMultiple_iff`: products as folds of pairs in the model.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits HigherCat
open HigherCat.NUpleSimplicialSpace HigherFusion
open Published3 (IsInjectivelyFibrant)
open PairScalars (pairTheory pairLeg)
open FurtherTheory.FusionLoops
open scoped Prod

noncomputable section

namespace AdditionalLemmas.CircleCore

/-- Images of simplices in a diagram agree where the source of the map has a single simplex. -/
theorem map_app_eq_of_subsingleton {J : Type*} [Category J] {G X : J ⥤ SSet.{u}} (η : G ⟶ X)
    {i j k : J} (a : i ⟶ k) (b : j ⟶ k) {L : SimplexCategoryᵒᵖ} [Subsingleton ((G.obj k).obj L)]
    (x : (G.obj i).obj L) (y : (G.obj j).obj L) :
    (X.map a).app L ((η.app i).app L x) = (X.map b).app L ((η.app j).app L y) := by
  have h {i : J} (a : i ⟶ k) (x : (G.obj i).obj L) :
      (X.map a).app L ((η.app i).app L x) = (η.app k).app L ((G.map a).app L x) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (η.naturality a) L) x).symm
  rw [h, h, Subsingleton.elim ((G.map a).app L x)]

/-- A functor from Segal's category with Kan levels and a point as value at `⟨0⟩` includes, by
levelwise weak equivalences, in an injectively fibrant one with a point as value at `⟨0⟩`. -/
theorem exists_fibrant_model {n : ℕ} {D : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (kD : ∀ m K, SSet.KanComplex ((D.obj m).obj K))
    (h₀ : ∀ K L, Nonempty (Unique (((D.obj (0 : ℕ)).obj K).obj L))) :
    ∃ (R : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) (k : D ⟶ R),
      IsInjectivelyFibrant (Functor.uncurry.obj R) ∧
      (∀ K L, Nonempty (Unique (((R.obj (0 : ℕ)).obj K).obj L))) ∧
      (∀ m K, Mono ((k.app m).app K)) ∧ ∀ m K, IsWeakEquivalence ((k.app m).app K) := by
  let X := cobar (Functor.uncurry.obj D)
  let η := cobar.unit (Functor.uncurry.obj D)
  have t (K) : IsTerminal ((D.obj (0 : ℕ)).obj K) := isTerminalOfUnique (h₀ K)
  have hD (K) : IsWeakEquivalence (toUnit ((D.obj (0 : ℕ)).obj K)) :=
    have : IsIso (toUnit ((D.obj (0 : ℕ)).obj K)) :=
      ⟨(t K).from _, (t K).hom_ext _ _, toUnit_unique _ _⟩
    isWeakEquivalence_of_isIso _
  obtain ⟨P, s, r, hsr, hr, hP, hs⟩ := HigherFusion.exists_pointed_retract kD hD
    ((t (op (zeroIndex n))).from Δ[0] ≫ η.app ((0 : ℕ), op (zeroIndex n)))
  have hη (j) : η.app j ≫ r.app j ≫ s.app j = η.app j := by
    ext L y
    obtain ⟨x, hx⟩ := hs j L (show (η.app j).app L y ∈ _ from by
      have : Subsingleton (((Functor.uncurry.obj D).obj ((0 : ℕ), j.2)).obj L) :=
        (h₀ j.2 L).some.instSubsingleton
      exact ⟨SSet.stdSimplex.objEquiv.symm (L.unop.const ⦋0⦌ 0),
        map_app_eq_of_subsingleton η (SegalGamma.unitHom (0 : ℕ) ×ₘ (toZero j.2.unop).op)
          (SegalGamma.zeroHom j.1 ×ₘ 𝟙 j.2) _ y⟩)
    have h := congrArg (fun q => (q.app j).app L x) hsr
    change (s.app j).app L ((r.app j).app L ((η.app j).app L y)) = (η.app j).app L y
    rw [← hx]
    exact congrArg ((s.app j).app L) h
  refine ⟨Functor.curry.obj P, curryHom η ≫ Functor.curry.map r,
    HigherFusion.isInjectivelyFibrant_of_retract (HigherFusion.isInjectivelyFibrant_of_retract
      (HigherFusion.isInjectivelyFibrant_cobar fun d => kD d.1 d.2) hsr)
      (Functor.currying.counitIso.app P).hom_inv_id, hP, fun m K => ?_, fun m K =>
      (cobar.isWeakEquivalence_unit_app _ (m, K)).comp (hr (m, K))⟩
  have : Mono ((η.app (m, K) ≫ r.app (m, K)) ≫ s.app (m, K)) := by
    rw [Category.assoc, hη]
    exact mono_of_mono_fac (cobar.unit_eval (Functor.uncurry.obj D) (m, K))
  exact mono_of_mono (η.app (m, K) ≫ r.app (m, K)) (s.app (m, K))

variable (R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3)

/-- The cells of a theory as pairs with trivial second part. -/
def pairIncl : R ⟶ pairTheory R :=
  Functor.whiskerRight (SegalGamma.smashRightOneIso.inv ≫ SegalGamma.smashRight.map inclSecond) R

/-- The pairs with trivial second part at `⟨1⟩`. -/
theorem pairIncl_app_one : (pairIncl R).app (1 : ℕ) = R.map inclSecond := by
  refine congrArg R.map ((Iso.inv_comp_eq (SegalGamma.smashRightOneIso.app (1 : ℕ))).2
    (SegalGamma.hom_ext fun j => Fin.ext ?_))
  have h : (SegalGamma.smashRightOneIso.hom.app (1 : ℕ)).hom.toFun j = j :=
    Fin.ext (SegalGamma.smashRightOneIso_hom_app_hom_toFun_val 1 j)
  refine Eq.trans ?_ (congrArg (fun t => (inclSecond.hom.toFun t).val) h.symm)
  clear h
  revert j
  decide

/-- Pairs with trivial second part, followed by a map along a morphism from `⟨2⟩` to `⟨1⟩`. -/
theorem pairIncl_comp_pairLeg (g : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ)) :
    pairIncl R ≫ pairLeg R g = Functor.whiskerRight (SegalGamma.smashRightOneIso.inv ≫
      SegalGamma.smashRight.map (inclSecond ≫ g) ≫ SegalGamma.smashRightOneIso.hom) R := by
  rw [pairIncl, pairLeg, ← Functor.whiskerRight_comp, Functor.map_comp]
  simp

/-- The first part and the fold of a pair with trivial second part. -/
theorem pairIncl_comp_pairLeg_eq_id {g : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ)}
    (hg : inclSecond ≫ g = 𝟙 _) : pairIncl R ≫ pairLeg R g = 𝟙 R := by
  rw [pairIncl_comp_pairLeg, hg, CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id]
  exact Functor.whiskerRight_id' R

/-- The second part of a pair with trivial second part. -/
theorem pairIncl_comp_pairLeg_zero (m : SegalGamma) :
    (pairIncl R ≫ pairLeg R (SegalGamma.segalMorphism 2 0)).app m =
      R.map (SegalGamma.zeroHom m ≫ SegalGamma.unitHom m) := by
  rw [pairIncl_comp_pairLeg, inclSecond_comp_segalMorphism_zero]
  refine congrArg R.map ?_
  have h₀ {f g : m ⟶ (0 : ℕ)} : f = g :=
    InducedCategory.hom_ext (Pointed.Hom.ext (funext fun _ => Subsingleton.elim (α := Fin 1) _ _))
  have h : (SegalGamma.smashRight.map (SegalGamma.ofFun (m' := 0) ![0] ≫
      SegalGamma.unitHom (1 : ℕ))).app m =
    (SegalGamma.smashRight.map (SegalGamma.ofFun (m' := 0) ![0])).app m ≫
      (SegalGamma.smashRight.map (SegalGamma.unitHom (1 : ℕ))).app m := by
    rw [Functor.map_comp, NatTrans.comp_app]
  refine (congrArg (fun t => SegalGamma.smashRightOneIso.inv.app m ≫ t ≫
    SegalGamma.smashRightOneIso.hom.app m) h).trans ?_
  rw [Category.assoc, ← Category.assoc]
  exact congrArg₂ (fun (a : m ⟶ (0 : ℕ)) (b : @Quiver.Hom SegalGamma _ (0 : ℕ) m) => a ≫ b)
    h₀ (SegalGamma.hom_zero_ext _ _)

/-- A model of the pairs of cells of a theory: a theory with strict maps for the parts and the fold
of a pair. -/
structure PairModel where
  /-- The theory of pairs. -/
  pairs : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3
  fibrant : IsInjectivelyFibrant (Functor.uncurry.obj pairs)
  point (K L) : Nonempty (Unique (((pairs.obj (0 : ℕ)).obj K).obj L))
  complete : IsSymmetricMonoidalComplete pairs
  /-- The cells over `⟨2⟩` as pairs. -/
  model : pairTheory R ⟶ pairs
  isWeakEquivalence_model (m K) : IsWeakEquivalence ((model.app m).app K)
  /-- The map along a morphism from `⟨2⟩` to `⟨1⟩`. -/
  leg (g : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ)) : pairs ⟶ R
  model_leg (g) : model ≫ leg g = pairLeg R g

variable {R} in
/-- The pairs of cells have a model. -/
theorem nonempty_pairModel (hR : IsInjectivelyFibrant (Functor.uncurry.obj R))
    (hR' : IsSymmetricMonoidalComplete R)
    (h₀ : ∀ K L, Nonempty (Unique (((R.obj (0 : ℕ)).obj K).obj L))) : Nonempty (PairModel R) := by
  have kR (m K) : SSet.KanComplex ((R.obj m).obj K) := kanComplex_obj hR (m, K)
  obtain ⟨P, k, hP, h₀', hk, hk'⟩ := exists_fibrant_model (D := pairTheory R)
    (fun m K => kR _ K) h₀
  choose leg hleg using fun g => exists_extension_gamma hR k hk hk' (pairLeg R g)
  exact ⟨⟨P, hP, h₀', CobordismLow.Local.isSymmetricMonoidalComplete_of_levelwise k
    (PairScalars.isSymmetricMonoidalComplete_pairTheory R hR')
    (fun m K => kanComplex_obj hP (m, K)) hk', k, hk', leg, hleg⟩⟩

namespace PairModel

variable {R} (M : PairModel R)

/-- The cells of the theory as pairs with trivial second part. -/
def incl : R ⟶ M.pairs :=
  pairIncl R ≫ M.model

/-- The first part and the fold of a pair with trivial second part. -/
theorem incl_comp_leg {g : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ)} (hg : inclSecond ≫ g = 𝟙 _) :
    M.incl ≫ M.leg g = 𝟙 R := by
  rw [incl, Category.assoc, M.model_leg, pairIncl_comp_pairLeg_eq_id R hg]

/-- The second part of a pair with trivial second part. -/
theorem incl_comp_leg_zero (m : SegalGamma) :
    (M.incl ≫ M.leg (SegalGamma.segalMorphism 2 0)).app m =
      R.map (SegalGamma.zeroHom m ≫ SegalGamma.unitHom m) := by
  rw [incl, Category.assoc, M.model_leg, pairIncl_comp_pairLeg_zero]

/-- The maps of pairs at `⟨1⟩`. -/
def pairMaps : PairMaps (R.map toZeroHom) (R.map (SegalGamma.unitHom (1 : ℕ)))
    (M.pairs.obj (1 : ℕ)) where
  incl := M.incl.app (1 : ℕ)
  first := (M.leg (SegalGamma.segalMorphism 2 1)).app (1 : ℕ)
  fold := (M.leg TensorCat.foldMorphism).app (1 : ℕ)
  side := (M.leg (SegalGamma.segalMorphism 2 0)).app (1 : ℕ)
  incl_first := NatTrans.congr_app (M.incl_comp_leg inclSecond_comp_segalMorphism_one) (1 : ℕ)
  incl_fold := NatTrans.congr_app (M.incl_comp_leg inclSecond_comp_foldMorphism) (1 : ℕ)
  incl_side := (M.incl_comp_leg_zero (1 : ℕ)).trans ((congrArg R.map (congrArg
    (· ≫ SegalGamma.unitHom (1 : ℕ)) (SegalGamma.hom_ext (by decide)))).trans (R.map_comp _ _))

variable (hR : IsSymmetricMonoidalComplete R) {x y : (R.obj (1 : ℕ)).Obj}
  {x' y' : (M.pairs.obj (1 : ℕ)).Obj} (hx : objMap (M.incl.app (1 : ℕ)) x = x')
  (hy : objMap (M.incl.app (1 : ℕ)) y = y') {f f' : ((R.obj (1 : ℕ)).homSpace x y).Obj}
  {k k' : ((M.pairs.obj (1 : ℕ)).homSpace x' y').Obj}
  (hf : objMap (homSpaceMapOfEq (M.incl.app (1 : ℕ)) hx hy) f = k)
  (hf' : objMap (homSpaceMapOfEq (M.incl.app (1 : ℕ)) hx hy) f' = k')
  {g h : hoCat (((R.obj (1 : ℕ)).homSpace x y).homSpace f f')}
  {a : hoCat (closedTwo (R.map (SegalGamma.unitHom (1 : ℕ))))} {φ : a ⟶ a} {η θ : g ⟶ h}

include hR in
/-- Products with endomorphisms of the unit are folds of pairs in a model of the pairs. -/
theorem isUnitMultiple_iff : IsUnitMultiple φ η θ ↔
    (M.pairMaps.homSpan hx hy hf hf').ho.IsMultiple φ η θ := by
  let κ : R.obj (2 : ℕ) ⟶ M.pairs.obj (1 : ℕ) := M.model.app (1 : ℕ)
  have hκ (g : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ))
      (hg : ∀ j, (((SegalGamma.smashRight.map g).app (1 : ℕ)).hom.toFun j).val =
        (g.hom.toFun j).val) : κ ≫ (M.leg g).app (1 : ℕ) = R.map g :=
    (NatTrans.congr_app (M.model_leg g) (1 : ℕ)).trans (PairScalars.pairLeg_app_one R g hg)
  have h₀ : (gammaPairs R).incl ≫ κ = M.pairMaps.incl :=
    congrArg (· ≫ κ) (pairIncl_app_one R).symm
  let F := PairMaps.homSpanMap (p := gammaPairs R) (q := M.pairMaps) rfl rfl (f := f) (f' := f')
    rfl rfl κ h₀ hx hy hf hf' (hκ _ (by decide)) (hκ _ (by decide)) (hκ _ (by decide))
  have : (hoCat.map F.pair).IsEquivalence :=
    HigherFusion.isEquivalence_map_twoHomMap κ (hR.2 (2 : ℕ)).1 (M.complete.2 (1 : ℕ)).1
      ((HigherCat.isDwyerKanEquivalence_of_forall_isWeakEquivalence κ
        (fun K => (hR.2 (2 : ℕ)).2.1 K.unop) (fun K => (M.complete.2 (1 : ℕ)).2.1 K.unop)
        (M.isWeakEquivalence_model (1 : ℕ))).2 _ _)
      (objMap_of_comp h₀ rfl hx) (objMap_of_comp h₀ rfl hy)
      (objMap_homSpaceMapOfEq_of_comp h₀ rfl rfl hx hy rfl hf)
      (objMap_homSpaceMapOfEq_of_comp h₀ rfl rfl hx hy rfl hf')
  have e : hoCat.map F.base = 𝟭 _ := hoCat.map_id _
  have : (hoCat.map F.base).Faithful := e ▸ inferInstance
  have key (W : hoCat (((R.obj (1 : ℕ)).homSpace x y).homSpace f f') ⥤ _) (hW : W = 𝟭 _) :
      (M.pairMaps.homSpan hx hy hf hf').ho.IsMultiple φ (W.map η) (W.map θ) ↔
        (M.pairMaps.homSpan hx hy hf hf').ho.IsMultiple φ η θ := by
    subst hW
    rfl
  exact (CircleCore.isUnitMultiple_iff hR).trans (F.isMultiple_iff.symm.trans (key _ e))

end PairModel

end AdditionalLemmas.CircleCore
