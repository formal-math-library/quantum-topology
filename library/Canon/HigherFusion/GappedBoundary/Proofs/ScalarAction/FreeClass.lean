/-
2-morphisms in one class with free ends, compared along paths of their ends.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.ScalarAction.FreeTransport

/-!
# 2-morphisms in one class with free ends

Two 2-morphisms of a symmetric monoidal complete 3-fold Segal space that lie in one class of
2-morphisms with free ends differ by paths of their ends: an equivalence of the categories of
2-morphisms with the two pairs of ends carries the one to the other, products with an
endomorphism of the unit included.

* `HigherFusion.exists_pathArrow_of_freeClass`: the arrow of paths.
* `HigherFusion.exists_equivalence_of_freeClass`: the equivalence.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace TensorCat
open MonoidalCategory CartesianMonoidalCategory HomotopicalAlgebra SSet.modelCategoryQuillen
open FusionFieldTheory.Converse CobordismLow.DualLink
open TensorCat.TCPresentation (homSpaceArrow)

noncomputable section

namespace HigherFusion

/-- Two arrows in one class with free ends are the values at the two ends of an arrow of paths. -/
theorem exists_pathArrow_of_freeClass {Y : NUpleSimplicialSpace.{0} 2}
    (hY : IsCompleteNFoldSegal Y) {f g f' g' : Y.Obj} (p : (Y.homSpace f g).Obj)
    (q : (Y.homSpace f' g').Obj)
    (h : IsEquivalentObj (Y.curry _⦋1⦌) (objMap (homSpaceArrow _ f g) p)
      (objMap (homSpaceArrow _ f' g') q)) :
    ∃ (γ δ : (pathUple Y).Obj) (h₀ : objMap (pathUple.ev Y 0) γ = f)
      (h₁ : objMap (pathUple.ev Y 0) δ = g) (h₂ : objMap (pathUple.ev Y 1) γ = f')
      (h₃ : objMap (pathUple.ev Y 1) δ = g') (w : ((pathUple Y).homSpace γ δ).Obj),
      objMap (homSpaceMapOfEq (pathUple.ev Y 0) h₀ h₁) w = p ∧
        objMap (homSpaceMapOfEq (pathUple.ev Y 1) h₂ h₃) w = q := by
  have hP := FusionFieldTheory.ZeroUniverse.isCompleteNFoldSegal_curry_obj hY ⦋1⦌
  -- a path between the two among paired arrows
  let K : (Fin 1 → SimplexCategory)ᵒᵖ := op (zeroIndex 1)
  let zp := ((homSpaceToPaired Y f g).app K).app (op ⦋0⦌) p
  let zq := ((homSpaceToPaired Y f' g').app K).app (op ⦋0⦌) q
  have hι : SSet.π₀.mk zp = SSet.π₀.mk zq := by
    refine (isWeakEquivalence_pairedArrowsFst hY.1 K).bijective_mapπ₀.1 ?_
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
    refine Eq.trans ?_ (((isEquivalentObj_iff_of_isCompleteNFoldSegal hP _ _).1 h).trans ?_)
    · exact congrArg SSet.π₀.mk
        (congrArg (fun t => (t.app K).app (op ⦋0⦌) p) (homSpaceToPaired_fst Y f g))
    · exact congrArg SSet.π₀.mk
        (congrArg (fun t => (t.app K).app (op ⦋0⦌) q) (homSpaceToPaired_fst Y f' g')).symm
  have := kanComplex_pairedArrows hY.1 K
  obtain ⟨r⟩ := nonempty_edge_of_π₀_mk_eq _ hι
  let ρ : Δ[1] ⟶ (pairedArrows Y).obj K := SSet.yonedaEquiv.symm r.edge
  let π := hoPullback.snd ((endsMap Y).app K) ((pairsDegen Y).app K)
  let d := (objectsDegen Y).app K
  let γ : (pathUple Y).Obj := SSet.yonedaEquiv (pathSpace.ofHom (ρ ≫ π ≫ fst _ _))
  let δ : (pathUple Y).Obj := SSet.yonedaEquiv (pathSpace.ofHom (ρ ≫ π ≫ snd _ _))
  have hρ₀ : intervalVertex 0 ≫ ρ = SSet.const p ≫ (homSpaceToPaired Y f g).app K :=
    (intervalVertex_zero_comp_edge r).trans (SSet.const_comp _ _).symm
  have hρ₁ : intervalVertex 1 ≫ ρ = SSet.const q ≫ (homSpaceToPaired Y f' g').app K :=
    (intervalVertex_one_comp_edge r).trans (SSet.const_comp _ _).symm
  have ends : ∀ {e e' : Y.Obj} (i : Fin 2) (z : ((Y.homSpace e e').obj K) _⦋0⦌),
      intervalVertex i ≫ ρ = SSet.const z ≫ (homSpaceToPaired Y e e').app K →
        intervalVertex i ≫ ρ ≫ π = SSet.const ((e, e') : (Y.core ⊗ Y.core) _⦋0⦌) := by
    intro e e' i z hz
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ π) hz)).trans
      ((Category.assoc _ _ _).trans ?_)
    refine (congrArg (SSet.const z ≫ ·) (isPullback_homSpaceToPaired_app hY e e' K).w).trans ?_
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ (𝟙 _))).trans (Category.id_comp _))
  have hh₀ := ends 0 p hρ₀
  have hh₁ := ends 1 q hρ₁
  have evEq : ∀ (i : Fin 2) {e e' : Y.Obj},
      intervalVertex i ≫ ρ ≫ π = SSet.const ((e, e') : (Y.core ⊗ Y.core) _⦋0⦌) →
        objMap (pathUple.ev Y i) γ = e ∧ objMap (pathUple.ev Y i) δ = e' := by
    intro i e e' he
    constructor
    · refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
      refine (congrArg SSet.yonedaEquiv ((pathSpace.ofHom_ev _ i).trans
        (?_ : _ = SSet.const ((e, e') : (Y.core ⊗ Y.core) _⦋0⦌) ≫ fst _ _))).trans
        ((congrArg SSet.yonedaEquiv (SSet.const_comp _ _)).trans (SSet.yonedaEquiv_const _))
      exact ((congrArg (intervalVertex i ≫ ·) (Category.assoc ρ π _).symm).trans
        (Category.assoc _ _ _).symm).trans (congrArg (· ≫ fst _ _) he)
    · refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
      refine (congrArg SSet.yonedaEquiv ((pathSpace.ofHom_ev _ i).trans
        (?_ : _ = SSet.const ((e, e') : (Y.core ⊗ Y.core) _⦋0⦌) ≫ snd _ _))).trans
        ((congrArg SSet.yonedaEquiv (SSet.const_comp _ _)).trans (SSet.yonedaEquiv_const _))
      exact ((congrArg (intervalVertex i ≫ ·) (Category.assoc ρ π _).symm).trans
        (Category.assoc _ _ _).symm).trans (congrArg (· ≫ snd _ _) he)
  obtain ⟨hγ₀, hδ₀⟩ := evEq 0 hh₀
  obtain ⟨hγ₁, hδ₁⟩ := evEq 1 hh₁
  obtain ⟨w, hw⟩ := exists_point_of_path ((Y.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app K)
    ((Y.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app K) d ρ
    (((pathUple Y).objPoint γ).app K) (((pathUple Y).objPoint δ).app K)
    (SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans
      (SSet.yonedaEquiv_const _).symm))
    (SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans
      (SSet.yonedaEquiv_const _).symm))
  have evW : ∀ (i : Fin 2) {e e' : Y.Obj} (he : objMap (pathUple.ev Y i) γ = e)
      (he' : objMap (pathUple.ev Y i) δ = e') (z : ((Y.homSpace e e').obj K) _⦋0⦌),
      intervalVertex i ≫ ρ = SSet.const z ≫ (homSpaceToPaired Y e e').app K →
        ((homSpaceMapOfEq (pathUple.ev Y i) he he').app K).app (op ⦋0⦌) (SSet.yonedaEquiv w) =
          z := by
    intro i e e' he he' z hz
    have hwi : w ≫ (homSpaceMapOfEq (pathUple.ev Y i) he he').app K = SSet.const z :=
      hw i ((Y.objPoint e).app K) ((Y.objPoint e').app K) (SSet.const z)
        (SSet.const ((e, e') : (Y.core ⊗ Y.core) _⦋0⦌))
        ((Category.comp_id _).trans (CartesianMonoidalCategory.hom_ext _ _
          (SSet.const_comp _ _).symm (SSet.const_comp _ _).symm))
        hz.symm
        ((lift_map _ _ _ _).trans ((congrArg₂ CartesianMonoidalCategory.lift
          (pathSpace.map_ev _ i) (pathSpace.map_ev _ i)).trans (comp_lift _ _ _).symm))
        ((lift_map _ _ _ _).trans ((congrArg₂ CartesianMonoidalCategory.lift
          (congr_app ((objPoint_comp_curryMap (pathUple.ev Y i) γ).trans
            (congrArg Y.objPoint he)) K)
          (congr_app ((objPoint_comp_curryMap (pathUple.ev Y i) δ).trans
            (congrArg Y.objPoint he')) K)).trans (Category.id_comp _).symm))
    exact (SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv hwi).trans (SSet.yonedaEquiv_const _))
  exact ⟨γ, δ, hγ₀, hδ₀, hγ₁, hδ₁, SSet.yonedaEquiv w, evW 0 hγ₀ hδ₀ p hρ₀,
    evW 1 hγ₁ hδ₁ q hρ₁⟩

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {x y : (C.obj (1 : ℕ)).Obj}
  {f g f' g' : ((C.obj (1 : ℕ)).homSpace x y).Obj}

/-- Between the values at the two ends of 2-morphisms of paths the 2-morphisms correspond,
products included. -/
theorem exists_equivalence_of_pathEnds (hC : IsSymmetricMonoidalComplete C)
    {px py : ((pathGamma C).obj (1 : ℕ)).Obj}
    {k k' : (((pathGamma C).obj (1 : ℕ)).homSpace px py).Obj}
    (hx : ∀ i, objMap ((pathGamma.ev C i).app (1 : ℕ)) px = x)
    (hy : ∀ i, objMap ((pathGamma.ev C i).app (1 : ℕ)) py = y)
    (hk : objMap (homSpaceMapOfEq ((pathGamma.ev C 0).app (1 : ℕ)) (hx 0) (hy 0)) k = f)
    (hk' : objMap (homSpaceMapOfEq ((pathGamma.ev C 0).app (1 : ℕ)) (hx 0) (hy 0)) k' = g)
    (hl : objMap (homSpaceMapOfEq ((pathGamma.ev C 1).app (1 : ℕ)) (hx 1) (hy 1)) k = f')
    (hl' : objMap (homSpaceMapOfEq ((pathGamma.ev C 1).app (1 : ℕ)) (hx 1) (hy 1)) k' = g')
    [(hoCat.map (HigherFusion.twoHomMap ((pathGamma.ev C 0).app (1 : ℕ)) (hx 0) (hy 0)
      hk hk')).IsEquivalence]
    [(hoCat.map (HigherFusion.twoHomMap ((pathGamma.ev C 1).app (1 : ℕ)) (hx 1) (hy 1)
      hl hl')).IsEquivalence]
    (v : hoCat ((((pathGamma C).obj (1 : ℕ)).homSpace px py).homSpace k k'))
    (θ : hoCat.map (homSpaceMapOfEq ((pathGamma.ev C 0).app (1 : ℕ)) (hx 0) (hy 0)) ≅
      hoCat.map (homSpaceMapOfEq ((pathGamma.ev C 1).app (1 : ℕ)) (hx 1) (hy 1))) :
    ∃ Θ : hoCat (((C.obj (1 : ℕ)).homSpace x y).homSpace f g) ⥤
        hoCat (((C.obj (1 : ℕ)).homSpace x y).homSpace f' g'),
      Θ.IsEquivalence ∧ Nonempty (Θ.obj ((hoCat.map (HigherFusion.twoHomMap
          ((pathGamma.ev C 0).app (1 : ℕ)) (hx 0) (hy 0) hk hk')).obj v) ≅
        (hoCat.map (HigherFusion.twoHomMap ((pathGamma.ev C 1).app (1 : ℕ)) (hx 1) (hy 1)
          hl hl')).obj v) ∧
        (∀ {a : hoCat (closedTwo (C.map (SegalGamma.unitHom (1 : ℕ))))} (φ : a ⟶ a)
          {l l'} (η θ : l ⟶ l'), IsUnitMultiple φ η θ →
            IsUnitMultiple φ (Θ.map η) (Θ.map θ)) ∧
        ∃ (u : hoCat.mk f' ⟶ hoCat.mk f) (u' : hoCat.mk g ⟶ hoCat.mk g'),
          IsIso u ∧ IsIso u' ∧ ∀ e, hoCat.homMk (Θ.obj e).as = u ≫ hoCat.homMk e.as ≫ u' :=
  ⟨(hoCat.map (HigherFusion.twoHomMap ((pathGamma.ev C 0).app (1 : ℕ)) (hx 0) (hy 0) hk hk')).inv ⋙
    hoCat.map (HigherFusion.twoHomMap ((pathGamma.ev C 1).app (1 : ℕ)) (hx 1) (hy 1) hl hl'),
    Functor.isEquivalence_trans _ _,
    ⟨(hoCat.map (HigherFusion.twoHomMap ((pathGamma.ev C 1).app (1 : ℕ)) (hx 1) (hy 1)
      hl hl')).mapIso ((hoCat.map (HigherFusion.twoHomMap ((pathGamma.ev C 0).app (1 : ℕ))
        (hx 0) (hy 0) hk hk')).asEquivalence.unitIso.app v).symm⟩,
    fun _ _ _ _ _ H => H.pathEnds hC (hx 0) (hy 0) hk hk' (hx 1) (hy 1) hl hl',
    @exists_conj_of_iso _ _ (isCompleteNFoldSegal_homSpace (hC.2 (1 : ℕ)) x y)
      (homSpaceMapOfEq ((pathGamma.ev C 0).app (1 : ℕ)) (hx 0) (hy 0))
      (homSpaceMapOfEq ((pathGamma.ev C 1).app (1 : ℕ)) (hx 1) (hy 1)) θ k k' f g f' g'
      hk hk' hl hl' ‹(hoCat.map (HigherFusion.twoHomMap ((pathGamma.ev C 0).app (1 : ℕ)) (hx 0)
        (hy 0) hk hk')).IsEquivalence›⟩

/-- **2-morphisms in one class with free ends.** The equivalence acts on classes by
conjugation. -/
theorem exists_equivalence_of_freeClass (hC : IsSymmetricMonoidalComplete C)
    (p : (((C.obj (1 : ℕ)).homSpace x y).homSpace f g).Obj)
    (q : (((C.obj (1 : ℕ)).homSpace x y).homSpace f' g').Obj)
    (h : IsEquivalentObj (((C.obj (1 : ℕ)).homSpace x y).curry _⦋1⦌)
      (objMap (homSpaceArrow _ f g) p) (objMap (homSpaceArrow _ f' g') q)) :
    ∃ Θ : hoCat (((C.obj (1 : ℕ)).homSpace x y).homSpace f g) ⥤
        hoCat (((C.obj (1 : ℕ)).homSpace x y).homSpace f' g'),
      Θ.IsEquivalence ∧ Nonempty (Θ.obj (hoCat.mk p) ≅ hoCat.mk q) ∧
        (∀ {a : hoCat (closedTwo (C.map (SegalGamma.unitHom (1 : ℕ))))} (φ : a ⟶ a)
          {l l'} (η θ : l ⟶ l'), IsUnitMultiple φ η θ →
            IsUnitMultiple φ (Θ.map η) (Θ.map θ)) ∧
        ∃ (u : hoCat.mk f' ⟶ hoCat.mk f) (u' : hoCat.mk g ⟶ hoCat.mk g'),
          IsIso u ∧ IsIso u' ∧ ∀ e, hoCat.homMk (Θ.obj e).as = u ≫ hoCat.homMk e.as ≫ u' := by
  let Y := (C.obj (1 : ℕ)).homSpace x y
  have hX : IsCompleteNFoldSegal (C.obj (1 : ℕ)) := hC.2 (1 : ℕ)
  have hY : IsCompleteNFoldSegal Y := isCompleteNFoldSegal_homSpace hX x y
  obtain ⟨γ, δ, hγ₀, hδ₀, hγ₁, hδ₁, w₀, ev₀, ev₁⟩ := exists_pathArrow_of_freeClass hY p q h
  -- the paths of the ends as arrows of paths
  let px : (pathUple (C.obj (1 : ℕ))).Obj := objMap (pathUple.const (C.obj (1 : ℕ))) x
  let py : (pathUple (C.obj (1 : ℕ))).Obj := objMap (pathUple.const (C.obj (1 : ℕ))) y
  have hc : ∀ (i : Fin 2) (z : (C.obj (1 : ℕ)).Obj),
      objMap (pathUple.ev (C.obj (1 : ℕ)) i)
        (objMap (pathUple.const (C.obj (1 : ℕ))) z) = z := fun i z =>
    congrArg (fun F => objMap F z) (pathUple.const_ev (C.obj (1 : ℕ)) i)
  let Wp := (pathUple (C.obj (1 : ℕ))).homSpace px py
  let Ei : Fin 2 → (Wp ⟶ Y) := fun i =>
    homSpaceMapOfEq (pathUple.ev (C.obj (1 : ℕ)) i) (hc i x) (hc i y)
  let pow : pathUple Y ⟶ Wp := FusionFieldTheory.powerHomSpace (Δ[1] : SSet.{0}) (C.obj (1 : ℕ)) x y
  have hpow : ∀ i, pow ≫ Ei i = pathUple.ev Y i := fun i => by
    have hev : ∀ {n : ℕ} (Z : NUpleSimplicialSpace.{0} n),
        CobordismLow.DimensionOne.evalPower Z
          (SSet.stdSimplex.obj₀Equiv.symm i : (Δ[1] : SSet.{0}) _⦋0⦌) = pathUple.ev Z i :=
      fun Z => NatTrans.ext (funext fun _ => rfl)
    refine Eq.trans ?_ ((FusionFieldTheory.powerHomSpace_evalPower (Δ[1] : SSet.{0}) (C.obj (1 : ℕ))
      (SSet.stdSimplex.obj₀Equiv.symm i) x y
      (FusionFieldTheory.objMap_evalPower_constObj _ x)
      (FusionFieldTheory.objMap_evalPower_constObj _ y)).trans (hev Y))
    exact congrArg (pow ≫ ·) (homSpaceMapOfEq_congr (hev (C.obj (1 : ℕ))).symm _ _ _ _)
  have hk : ∀ (i : Fin 2) (c : (pathUple Y).Obj) {u : Y.Obj}, objMap (pathUple.ev Y i) c = u →
      objMap (Ei i) (objMap pow c) = u := fun i c u hu =>
    (congrArg (fun F => objMap F c) (hpow i)).trans hu
  let v : (Wp.homSpace (objMap pow γ) (objMap pow δ)).Obj := objMap (homSpaceMap pow γ δ) w₀
  have img : ∀ (i : Fin 2) {e e' : Y.Obj} (he : objMap (pathUple.ev Y i) γ = e)
      (he' : objMap (pathUple.ev Y i) δ = e'),
      objMap (homSpaceMapOfEq (Ei i) (hk i γ he) (hk i δ he')) v =
        objMap (homSpaceMapOfEq (pathUple.ev Y i) he he') w₀ := fun i e e' he he' => by
    refine congrArg (fun t => objMap t w₀) (?_ : homSpaceMap pow γ δ ≫ _ = _)
    rw [← homSpaceMapOfEq_rfl, ← homSpaceMapOfEq_comp pow (Ei i) rfl rfl (hk i γ he) (hk i δ he')
      (show objMap (pow ≫ Ei i) γ = e from hk i γ he)
      (show objMap (pow ≫ Ei i) δ = e' from hk i δ he')]
    exact homSpaceMapOfEq_congr (hpow i) _ _ _ _
  have hW := isCompleteNFoldSegal_homSpace
    (FusionFieldTheory.Core.isCompleteNFoldSegal_pathUple hX) px py
  have hE : ∀ (i : Fin 2) {e e' : Y.Obj} (he : objMap (Ei i) (objMap pow γ) = e)
      (he' : objMap (Ei i) (objMap pow δ) = e'),
      (hoCat.map (homSpaceMapOfEq (Ei i) he he')).IsEquivalence := fun i e e' he he' =>
    FusionFieldTheory.Core.isEquivalence_map_homSpaceMapOfEq hW hY
      (FusionFieldTheory.Core.isWeakEquivalence_homSpaceMapOfEq_ev hX i (hc i x) (hc i y)) he he'
  let σ : Y ⟶ Wp := homSpaceMap (pathUple.const (C.obj (1 : ℕ))) x y
  have hσ : ∀ i, hoCat.map σ ⋙ hoCat.map (Ei i) = 𝟭 _ := fun i => by
    refine (hoCat.map_comp _ _).symm.trans ((congrArg hoCat.map ?_).trans (hoCat.map_id _))
    exact ((congrArg (· ≫ Ei i) (homSpaceMapOfEq_rfl _ x y).symm).trans
      (homSpaceMapOfEq_comp (pathUple.const (C.obj (1 : ℕ))) (pathUple.ev (C.obj (1 : ℕ)) i)
        rfl rfl (hc i x) (hc i y)
        (hc i x) (hc i y)).symm).trans
      ((homSpaceMapOfEq_congr (pathUple.const_ev (C.obj (1 : ℕ)) i) _ _ _ _).trans
        (homSpaceMapOfEq_id x y rfl rfl))
  have hE₀ : (hoCat.map (Ei 0)).IsEquivalence :=
    HoCatSanity.hoCat.map_isEquivalence_of_isNFoldSegal hW.1 hY.1 _
      (isDwyerKanEquivalence_of_forall_isWeakEquivalence _ (fun K => hW.2.1 _)
        (fun K => hY.2.1 _) fun K =>
          FusionFieldTheory.Core.isWeakEquivalence_homSpaceMapOfEq_ev hX 0 (hc 0 x) (hc 0 y) K)
  let S := hoCat.map σ
  have : S.IsEquivalence := by
    have : (S ⋙ hoCat.map (Ei 0)).IsEquivalence := by rw [hσ 0]; infer_instance
    exact Functor.isEquivalence_of_comp_right S (hoCat.map (Ei 0))
  let θ : hoCat.map (Ei 0) ≅ hoCat.map (Ei 1) :=
    (Functor.leftUnitor _).symm ≪≫ Functor.isoWhiskerRight S.asEquivalence.counitIso.symm _ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (eqToIso ((hσ 0).trans (hσ 1).symm)) ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight S.asEquivalence.counitIso _ ≪≫
      Functor.leftUnitor _
  obtain ⟨Θ, hΘ, ⟨e⟩, hm, hu⟩ := @exists_equivalence_of_pathEnds C x y f g f' g' hC px py
    (objMap pow γ) (objMap pow δ) (fun i => hc i x) (fun i => hc i y) (hk 0 γ hγ₀) (hk 0 δ hδ₀)
    (hk 1 γ hγ₁) (hk 1 δ hδ₁) (hE 0 _ _) (hE 1 _ _) (hoCat.mk v) θ
  exact ⟨Θ, hΘ, ⟨Θ.mapIso (eqToIso (congrArg hoCat.mk ((img 0 hγ₀ hδ₀).trans ev₀).symm)) ≪≫
    e ≪≫ eqToIso (congrArg hoCat.mk ((img 1 hγ₁ hδ₁).trans ev₁))⟩, hm, hu⟩

end HigherFusion

end
