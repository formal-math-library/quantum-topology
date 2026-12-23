import Canon.HigherCat.DwyerKan.Witnesses.DwyerKanSegal
import Canon.Lemmas.HigherCat.CospanInvariance
import Canon.Lemmas.HigherCat.UnderlyingSegalGlobular
import Canon.Lemmas.HigherFusion.Condensation.EnrichedNerveSegal

/-!
# Objects and arrows of the nerve of an enriched category

The objects of the nerve of a category enriched in n-uple simplicial spaces are those of the
category, and its space of arrows between two of them is the object of morphisms.  So a map out of
the nerve is a Dwyer–Kan equivalence as soon as it meets every class of objects and is an
equivalence on the objects of morphisms.  When these are n-fold Segal spaces the nerve is an
(n+1)-fold Segal space.

## Main definitions

* `HigherFusion.enrichedNerveObj x`: an object of the category, as one of the nerve.
* `HigherFusion.homToHomSpace x y`: the morphisms as arrows of the nerve.

## Main results

* `HigherFusion.isWeakEquivalence_homToHomSpace`
* `HigherFusion.isNFoldSegal_enrichedNerve`
* `HigherFusion.isDwyerKanEquivalence_of_homs`
-/

universe u

open CategoryTheory Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory

namespace HigherFusion

open HigherCat HigherCat.NUpleSimplicialSpace

variable {n : ℕ} {C : Type u} [EnrichedCategory (NUpleSimplicialSpace.{u} n) C]

/-- An object of the category as an object of its nerve. -/
def enrichedNerveObj (x : C) : (enrichedNerve (n := n) C).Obj :=
  ComposableArrows.mk₀ (C := LevelCat C (op fun j : Fin n => zeroIndex (n + 1) j.succ) (op ⦋0⦌)) x

/-- Every object of the nerve is an object of the category. -/
theorem exists_enrichedNerveObj_eq (p : (enrichedNerve (n := n) C).Obj) :
    ∃ x : C, enrichedNerveObj x = p :=
  ⟨(p : ComposableArrows
      (LevelCat C (op fun j : Fin n => zeroIndex (n + 1) j.succ) (op ⦋0⦌)) 0).obj 0,
    ComposableArrows.ext₀ rfl⟩

/-- The morphisms as chains of one morphism, seen in the nerve. -/
def homToArrows (x y : C) :
    enrichedHom (n := n) x y ⟶ (enrichedNerve C).curry.obj (op ⦋1⦌) :=
  ({ app := fun k => sigmaSpace.ι (fun p : C × C => (enrichedHom (n := n) p.1 p.2).obj k) (x, y)
     naturality := fun _ _ _ => rfl } :
    enrichedHom (n := n) x y ⟶ sigmaNUple fun p : C × C => enrichedHom (n := n) p.1 p.2) ≫
    sigmaHomToChains C ≫ (joinFirstCurryObjIso (enrichedChainsObject C) ⦋1⦌).hom

/-- The morphisms to the point. -/
def homToPoint (x y : C) :
    enrichedHom (n := n) x y ⟶ (Functor.const _).obj (Δ[0] : SSet.{u}) where
  app k := SSet.stdSimplex.isTerminalObj₀.from ((enrichedHom (n := n) x y).obj k)
  naturality _ _ _ := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

/-- The morphisms from `x` to `y` are the chains with these ends. -/
theorem isPullback_homToArrows (x y : C) (k : (Fin n → SimplexCategory)ᵒᵖ) :
    IsPullback ((homToArrows x y).app k) ((homToPoint (n := n) x y).app k)
      ((lift ((enrichedNerve C).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        ((enrichedNerve C).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app k)
      ((lift ((enrichedNerve C).objPoint (enrichedNerveObj x))
        ((enrichedNerve C).objPoint (enrichedNerveObj y))).app k) := by
  refine IsPullback.of_forall_isPullback_app fun l => ?_
  rw [Types.isPullback_iff]
  refine ⟨?_, fun f g h => ?_, fun s pt h => ?_⟩
  · ext f
    exact Prod.ext (ComposableArrows.ext₀ (C := LevelCat C k l) rfl)
      (ComposableArrows.ext₀ (C := LevelCat C k l) rfl)
  · exact eq_of_heq (Sigma.mk.inj ((isIso_iff_bijective
      (((sigmaHomToChains C (n := n)).app k).app l)).1 inferInstance |>.1 h.1)).2
  · obtain ⟨⟨⟨a, b⟩, f⟩, rfl⟩ := ((isIso_iff_bijective
      (((sigmaHomToChains C (n := n)).app k).app l)).1 inferInstance).2 s
    obtain rfl : a = x := congrArg
      (fun t : ComposableArrows (LevelCat C k l) 0 => t.obj 0) (congrArg Prod.fst h)
    obtain rfl : b = y := congrArg
      (fun t : ComposableArrows (LevelCat C k l) 0 => t.obj 0) (congrArg Prod.snd h)
    exact ⟨f, rfl, SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _)⟩

/-- The morphisms as arrows of the nerve. -/
noncomputable def homToHomSpace (x y : C) :
    enrichedHom (n := n) x y ⟶
      homSpace (enrichedNerve (n := n) C) (enrichedNerveObj x) (enrichedNerveObj y) :=
  hoPullbackFunctor.lift (a := homToArrows x y) (b := homToPoint x y)
    (NatTrans.ext (funext fun k => (isPullback_homToArrows x y k).w))

/-- **The arrows of the nerve are the morphisms of the category.** -/
theorem isWeakEquivalence_homToHomSpace (x y : C) (k : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((homToHomSpace x y).app k) := by
  have hc := hasConstantPaths_of_iso
    ((asIso (chainsZeroLabel C) ≪≫ Iso.refl _).app k |>.trans (Iso.refl _))
  exact @isWeakEquivalence_of_isIso _ _ _ (isIso_hoPullback_lift_of_isPullback
    (hc.tensor hc) (isPullback_homToArrows x y k))

/-- A map out of the nerve is an equivalence on arrows between two objects when it is one on
their morphisms. -/
theorem isWeakEquivalence_homSpaceMap_enrichedNerve {B : NUpleSimplicialSpace.{u} (n + 1)}
    (s : enrichedNerve (n := n) C ⟶ B) (x y : C) (k : (Fin n → SimplexCategory)ᵒᵖ)
    (h : IsWeakEquivalence
      ((homToHomSpace x y ≫ homSpaceMap s (enrichedNerveObj x) (enrichedNerveObj y)).app k)) :
    IsWeakEquivalence ((homSpaceMap s (enrichedNerveObj x) (enrichedNerveObj y)).app k) :=
  IsWeakEquivalence.of_comp_left (isWeakEquivalence_homToHomSpace x y k) h

/-- **A map out of the nerve which is a weak equivalence on morphisms and meets every class of
objects is a Dwyer–Kan equivalence.** -/
theorem isDwyerKanEquivalence_of_homs {B : NUpleSimplicialSpace.{u} (n + 1)}
    (s : enrichedNerve (n := n) C ⟶ B)
    (hK : ∀ (x y : C) k, SSet.KanComplex ((enrichedHom (n := n) x y).obj k))
    (hB : ∀ K, SSet.KanComplex (B.obj K))
    (hobj : ∀ z : B.Obj, ∃ x : C, IsEquivalentObj B (objMap s (enrichedNerveObj x)) z)
    (h : ∀ (x y : C) k, IsWeakEquivalence
      ((homToHomSpace x y ≫ homSpaceMap s (enrichedNerveObj x) (enrichedNerveObj y)).app k)) :
    IsDwyerKanEquivalence s := by
  refine ⟨fun z => (hobj z).imp' enrichedNerveObj fun _ => id, fun p q => ?_⟩
  obtain ⟨x, rfl⟩ := exists_enrichedNerveObj_eq p
  obtain ⟨y, rfl⟩ := exists_enrichedNerveObj_eq q
  exact isDwyerKanEquivalence_of_forall_isWeakEquivalence _
    (kanComplex_homSpace_obj (kanComplex_enrichedNerve_obj hK) _ _)
    (kanComplex_homSpace_obj hB _ _)
    (fun k => isWeakEquivalence_homSpaceMap_enrichedNerve s x y k (h x y k))

/-- A structure map of a disjoint union is a weak equivalence when those of the members are. -/
theorem isWeakEquivalence_sigmaNUple_map {T : Type u} (F : T → NUpleSimplicialSpace.{u} n)
    {k k' : (Fin n → SimplexCategory)ᵒᵖ} (φ : k ⟶ k')
    (h : ∀ t, IsWeakEquivalence ((F t).map φ)) : IsWeakEquivalence ((sigmaNUple F).map φ) :=
  sigmaSpace.isWeakEquivalence_map (F := fun t => (F t).obj k) (G := fun t => (F t).obj k')
    (φ := fun t => (F t).map φ) h

variable (hK : ∀ (x y : C) k, SSet.KanComplex ((enrichedHom (n := n) x y).obj k))

include hK

/-- The spaces of chains are globular when the objects of morphisms are. -/
theorem isEssentiallyConstant_freezeFunctor_enrichedChains (i : Fin n)
    (K : Fin n → SimplexCategory)
    (h : ∀ x y : C, IsEssentiallyConstant ((freezeFunctor i K).op ⋙ enrichedHom (n := n) x y))
    (a : ℕ) : IsEssentiallyConstant ((freezeFunctor i K).op ⋙ enrichedChains (n := n) C a) := by
  let Φ := (freezeFunctor i K).op
  have h₀ : IsEssentiallyConstant (Φ ⋙ enrichedChains (n := n) C 0) :=
    (isEssentiallyConstant_iff_of_levelwise (Functor.whiskerLeft Φ (chainsZeroLabel C))
      fun _ => isWeakEquivalence_of_isIso ((chainsZeroLabel C).app _)).2
      fun _ => isWeakEquivalence_id _
  have hι : ∀ k, IsWeakEquivalence ((sigmaHomToChains C (n := n)).app k) := fun k =>
    @isWeakEquivalence_of_isIso _ _ _ ((asIso (sigmaHomToChains C (n := n))).app k).isIso_hom
  have h₁ : IsEssentiallyConstant (Φ ⋙ enrichedChains (n := n) C 1) := fun l => by
    have e := (sigmaHomToChains C (n := n)).naturality (Φ.map (toZero l).op)
    have hs := isWeakEquivalence_sigmaNUple_map (fun p : C × C => enrichedHom (n := n) p.1 p.2)
      (Φ.map (toZero l).op) fun p => h p.1 p.2 l
    exact IsWeakEquivalence.of_comp_left (hι _) (e ▸ hs.comp (hι _))
  induction a with
  | zero => exact h₀
  | succ a ih =>
    intro l
    have kC : ∀ b k, SSet.KanComplex (((enrichedChainsObject (n := n) C).obj b).obj k) :=
      fun b k => kanComplex_enrichedChains_obj hK b.unop.len k
    let f := (enrichedChainsObject (n := n) C).map
      (SimplexCategory.const ⦋0⦌ ⦋a⦌ (Fin.last a)).op
    let g := (enrichedChainsObject (n := n) C).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op
    let φ := Φ.map (toZero l).op
    have := kC (op ⦋a⦌) (Φ.obj (op (zeroIndex n)))
    have := kC (op ⦋1⦌) (Φ.obj (op (zeroIndex n)))
    have := kC (op ⦋0⦌) (Φ.obj (op (zeroIndex n)))
    have := kC (op ⦋a⦌) (Φ.obj (op l))
    have := kC (op ⦋1⦌) (Φ.obj (op l))
    have := kC (op ⦋0⦌) (Φ.obj (op l))
    have : SSet.KanComplex
        ((Φ ⋙ enrichedChains (n := n) C a).obj (op (zeroIndex n))) := kC (op ⦋a⦌) _
    have : SSet.KanComplex
        ((Φ ⋙ enrichedChains (n := n) C 1).obj (op (zeroIndex n))) := kC (op ⦋1⦌) _
    have : SSet.KanComplex
        ((Φ ⋙ enrichedChains (n := n) C 0).obj (op (zeroIndex n))) := kC (op ⦋0⦌) _
    have : SSet.KanComplex ((Φ ⋙ enrichedChains (n := n) C a).obj (op l)) := kC (op ⦋a⦌) _
    have : SSet.KanComplex ((Φ ⋙ enrichedChains (n := n) C 1).obj (op l)) := kC (op ⦋1⦌) _
    have : SSet.KanComplex ((Φ ⋙ enrichedChains (n := n) C 0).obj (op l)) := kC (op ⦋0⦌) _
    have hm := isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (ih l) (h₁ l) (h₀ l)
      (f.naturality φ).symm (g.naturality φ).symm
    have sq := fun k => isPullback_enrichedChains C (n := n) a 1 k
    have il := fun k => isIso_hoPullback_lift_of_isPullback (hasConstantPaths_chainsZero C k) (sq k)
    refine IsWeakEquivalence.of_comp_right
      (@isWeakEquivalence_of_isIso _ _ _ (il (Φ.obj (op l)))) ?_
    have e : (enrichedChains (n := n) C (a + 1)).map φ ≫ hoPullback.lift (sq (Φ.obj (op l))).w =
        hoPullback.lift (sq (Φ.obj (op (zeroIndex n)))).w ≫
          hoPullback.map _ _ _ (f.naturality φ).symm (g.naturality φ).symm := by
      exact (hoPullback.comp_lift _ _).trans ((hoPullback.lift_congr _
        (((enrichedChainsObject (n := n) C).map _).naturality φ)
        (((enrichedChainsObject (n := n) C).map _).naturality φ)).trans
          (hoPullback.lift_map _ _ _ _ _ _).symm)
    exact e ▸ (@isWeakEquivalence_of_isIso _ _ _ (il _)).comp hm

/-- **The nerve of a category enriched in n-fold Segal spaces is an (n+1)-fold Segal space.** -/
theorem isNFoldSegal_enrichedNerve (h : ∀ x y : C, IsNFoldSegal (enrichedHom (n := n) x y)) :
    IsNFoldSegal (enrichedNerve (n := n) C) := by
  refine ⟨isNUpleSegal_enrichedNerve hK fun x y => (h x y).1, fun i K => ?_⟩
  induction i using Fin.cases with
  | zero =>
    exact isEssentiallyConstant_freezeFunctor_zero_joinFirst _ K
      ((isEssentiallyConstant_iff_of_levelwise (chainsZeroLabel C)
        fun k => isWeakEquivalence_of_isIso ((chainsZeroLabel C).app k)).2
        fun _ => isWeakEquivalence_id _)
  | succ i =>
    exact isEssentiallyConstant_freezeFunctor_succ_joinFirst _ i K
      (isEssentiallyConstant_freezeFunctor_enrichedChains hK i _ (fun x y => (h x y).2 i _) _)

end HigherFusion
