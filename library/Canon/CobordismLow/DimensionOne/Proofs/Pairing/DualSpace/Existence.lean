import Canon.CobordismLow.DimensionOne.Proofs.Pairing.DualSpace.Invariance
import Canon.CobordismLow.DimensionOne.Proofs.Pairing.DualSpace.Positive
import Canon.CobordismLow.DimensionOne.Proofs.Pairing.DualSpace.PowerComplete
import Canon.CobordismLow.DimensionOne.Proofs.Pairing.DualSpace.SameComponent

/-!
# Every dualizable object is the positive object of a good pairing

An object with a dual gives an object over `⟨2⟩` whose parts are the object and its dual, and the
evaluation is an arrow from its fold to the unit, which is realised by an arrow with these ends,
hence by a pairing.  A path from its positive object to the given one lifts to a path of
pairings, which keeps universality.

## Main results

* `CobordismLow.DimensionOne.exists_pairing_of_arrow`: arrows out of folds are pairings.
* `CobordismLow.DimensionOne.exists_isGoodPairing_over`: good pairings over dualizable objects.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
open HomotopicalAlgebra SSet.modelCategoryQuillen HigherCat.NUpleSimplicialSpace
open Canon (mapSpace)

namespace CobordismLow.DimensionOne

open Local

variable {G : Diagram}

/-- Into an injectively fibrant Segal diagram every morphism between objects at the label `1` is
the class of an arrow with these ends. -/
theorem exists_homOfEdge_ends_eq (hG : Canon.IsInjectivelyFibrant G)
    (hA : IsSymmetricMonoidal (levelsOf G)) {a b : ((levelsOf G).obj (1 : ℕ)).Obj}
    (g : hoCat.mk a ⟶ hoCat.mk b) :
    ∃ (e : (((levelsOf G).obj (1 : ℕ)).zeroSlice _⦋1⦌) _⦋0⦌) (hs ht : _ = _),
      hoCat.homOfEdge (x := a) (y := b) e hs ht = g := by
  let V := ((levelsOf G).obj (1 : ℕ)).zeroSlice
  let ends : V _⦋1⦌ ⟶ V _⦋0⦌ ⊗ V _⦋0⦌ :=
    lift (V.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op) (V.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)
  have : Fibration ends := fibration_edgeEnds hG
  let v : Δ[0] ⟶ V _⦋0⦌ ⊗ V _⦋0⦌ :=
    lift (SSet.const (((levelsOf G).obj (1 : ℕ)).objZero a))
      (SSet.const (((levelsOf G).obj (1 : ℕ)).objZero b))
  have sq := IsPullback.of_hasPullback ends v
  have := kanComplex_zeroSlice_levelsOf hG (1 : ℕ) 0
  have := kanComplex_zeroSlice_levelsOf hG (1 : ℕ) 1
  have := kanComplex_tensor (V _⦋0⦌) (V _⦋0⦌)
  obtain ⟨c, hc⟩ := (classHom_bijective (hA.1 (1 : ℕ)).isSegalSpace_zeroSlice a b).2 g
  obtain ⟨w, hw⟩ := (isWeakEquivalence_hoPullback_lift_of_fibration_fst sq).bijective_mapπ₀.2 c
  obtain ⟨z, rfl⟩ := SSet.π₀.mk_surjective w
  let e : (V _⦋1⦌) _⦋0⦌ := (Limits.pullback.fst ends v).app _ z
  have hz : SSet.yonedaEquiv.symm z ≫ Limits.pullback.fst ends v = SSet.const e :=
    (congrArg (· ≫ _) (eq_const_yonedaEquiv _)).trans ((SSet.const_comp _ _).trans
      (congrArg (fun t => SSet.const ((Limits.pullback.fst ends v).app _ t))
        (Equiv.apply_symm_apply _ _)))
  have hends : (SSet.const e : Δ[0] ⟶ _) ≫ ends = 𝟙 _ ≫ v := by
    rw [← hz, Category.assoc, Limits.pullback.condition, ← Category.assoc]
    exact congrArg (· ≫ v) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  have hv : ∀ q : (V _⦋0⦌) _⦋0⦌, SSet.yonedaEquiv (SSet.const q : Δ[0] ⟶ _) = q :=
    SSet.yonedaEquiv_const
  have hs := congrArg SSet.yonedaEquiv (congrArg (· ≫ fst _ _) hends)
  have ht := congrArg SSet.yonedaEquiv (congrArg (· ≫ snd _ _) hends)
  simp only [ends, v, Category.id_comp, lift_fst, lift_snd, SSet.const_comp, hv]
    at hs ht
  refine ⟨e, hs, ht, ?_⟩
  refine (classHom_mk_point e hs ht).symm.trans (Eq.trans ?_ hc)
  refine congrArg classHom (Eq.trans ?_ hw)
  refine Eq.trans ?_ (SSet.mapπ₀_mk _ _).symm
  refine congrArg SSet.π₀.mk (SSet.yonedaEquiv.symm.injective ?_)
  refine Eq.trans (Equiv.symm_apply_apply _ _) ?_
  refine Eq.trans ?_ (SSet.yonedaEquiv_symm_comp _ _)
  refine ((hoPullback.comp_lift _ _).trans (hoPullback.lift_congr _ hz
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))).symm

/-- An arrow from the fold of an object over `⟨2⟩` to the image of a point over `⟨0⟩` is that of a
pairing. -/
theorem exists_pairing_of_arrow (hG : Canon.IsInjectivelyFibrant G)
    (hA : IsSymmetricMonoidal (levelsOf G)) (t : ((levelsOf G).obj (2 : ℕ)).Obj)
    (u : ((levelsOf G).obj (0 : ℕ)).Obj)
    (g : (hoCat.map ((levelsOf G).map (SegalGamma.ofFun (m' := 1) ![1, 1]))).obj (hoCat.mk t) ⟶
      (hoCat.map ((levelsOf G).map (SegalGamma.ofFun (m' := 1) ![]))).obj (hoCat.mk u)) :
    ∃ p : (mapSpace dualBase G) _⦋0⦌, pairingPoints p = t ∧
      (IsUniversalArrow (levelsOf G) g → IsUniversalArrow (levelsOf G) (pairingHom p)) := by
  obtain ⟨e, hs, ht, hg⟩ := exists_homOfEdge_ends_eq hG hA g
  let A := levelsOf G
  have pb := isPullback_pairingSquare G
  let l : Δ[0] ⟶ mapSpace dualBase G := pb.lift (SSet.const e)
    (lift (SSet.const ((A.obj (2 : ℕ)).objZero t)) (SSet.const ((A.obj (0 : ℕ)).objZero u))) (by
      refine Eq.trans ?_ (lift_map _ _ _ _).symm
      refine (comp_lift _ _ _).trans (congrArg₂ lift ?_ ?_)
      · exact (SSet.const_comp _ _).trans ((congrArg SSet.const
          (hs.trans (app_objZero _ t).symm)).trans (SSet.const_comp _ _).symm)
      · exact (SSet.const_comp _ _).trans ((congrArg SSet.const
          (ht.trans (app_objZero _ u).symm)).trans (SSet.const_comp _ _).symm))
  let p := SSet.yonedaEquiv l
  have hl : ∀ {Y : SSet.{0}} (f : mapSpace dualBase G ⟶ Y) (y : Y _⦋0⦌),
      l ≫ f = SSet.const y → f.app _ p = y := fun f y h => by
    rw [← SSet.yonedaEquiv_comp, h, SSet.yonedaEquiv_const]
  have hobj : ∀ (m : ℕ), Function.Injective ((G.map (objectsLevel m)).app (op ⦋0⦌)) := fun m =>
    ((isIso_iff_bijective _).1 (inferInstanceAs (IsIso ((G.map (objectsLevel m)).app _)))).1
  have hp₂ : pairingPoints p = t :=
    hobj 2 (hl (objectsMap G ≫ fst _ _) _ (by
      rw [← Category.assoc, pb.lift_snd, lift_fst]
      rfl))
  have hp₀ : pairingUnit p = u :=
    hobj 0 (hl (objectsMap G ≫ snd _ _) _ (by
      rw [← Category.assoc, pb.lift_snd, lift_snd]
      rfl))
  have he : levelEdge (pairingArrow p) = e := hl (arrowsMap G) _ (pb.lift_fst _ _ _)
  clear_value p
  subst hp₂ hp₀
  refine ⟨p, rfl, fun h => ?_⟩
  have : pairingHom p = g := (hoCat.homOfEdge_congr _ he _ _ _ _).trans hg
  exact this ▸ h

/-- A universal pairing whose positive object is isomorphic to a point over the positive point
gives a universal pairing with this positive point, in a complete Segal diagram. -/
theorem exists_universal_pairing_over (hG : Canon.IsInjectivelyFibrant G)
    (hA : IsSymmetricMonoidalComplete (levelsOf G))
    (x : (mapSpace (corep (Index.mk 1 0)) G) _⦋0⦌) {p : (mapSpace dualBase G) _⦋0⦌}
    (hp : IsUniversalArrow (levelsOf G) (pairingHom p))
    (j : hoCat.mk (objMap ((levelsOf G).map (SegalGamma.segalMorphism 2 0)) (pairingPoints p)) ≅
      hoCat.mk (X := (levelsOf G).obj (1 : ℕ))
        ((Canon.mapSpace.evalCorep (Index.mk 1 0) G).hom.app (op ⦋0⦌) x)) :
    ∃ q : (mapSpace dualBase G) _⦋0⦌, IsUniversalArrow (levelsOf G) (pairingHom q) ∧
      (Canon.mapSpace.precomp positivePoint G).app (op ⦋0⦌) q = x := by
  let A := levelsOf G
  have k : ∀ (m : SegalGamma) n, SSet.KanComplex ((A.obj m).zeroSlice _⦋n⦌) :=
    kanComplex_zeroSlice_levelsOf hG
  have := k (1 : ℕ) 0
  have := k (1 : ℕ) 1
  have := k (1 : ℕ) 2
  have := kanComplex_tensor ((A.obj (1 : ℕ)).zeroSlice _⦋0⦌) ((A.obj (1 : ℕ)).zeroSlice _⦋0⦌)
  have := kanComplex_tensor ((A.obj (1 : ℕ)).zeroSlice _⦋0⦌)
    ((A.obj (1 : ℕ)).zeroSlice _⦋0⦌ ⊗ (A.obj (1 : ℕ)).zeroSlice _⦋0⦌)
  -- the path of positive objects and its lift
  obtain ⟨r, r₀, r₁, -⟩ :=
    exists_pathHom_eq (isCompleteSegalSpace_zeroSlice (hA.2 (1 : ℕ))) j.hom
  let E := evalIso G (objectsLevel 1)
  let pos := Canon.mapSpace.precomp positivePoint G
  have hpos : E.hom.app _ (pos.app _ p) = (A.obj (1 : ℕ)).objZero
      (objMap (A.map (SegalGamma.segalMorphism 2 0)) (pairingPoints p)) := by
    have h₁ := precomp_positivePoint_evalCorep G
    exact congrArg ((G.map (objectsLevel 1)).app _)
      (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ _) p)
  have back : ∀ (i : Fin 2) (z : (mapSpace (corep (Index.mk 1 0)) G) _⦋0⦌)
      (o : (A.obj (1 : ℕ)).Obj),
      intervalVertex i ≫ r = SSet.const ((A.obj (1 : ℕ)).objZero o) →
      E.hom.app _ z = (A.obj (1 : ℕ)).objZero o →
      intervalVertex i ≫ r ≫ E.inv = SSet.const z := fun i z o hi hz =>
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ E.inv) hi).trans
      ((SSet.const_comp _ _).trans (congrArg SSet.const ((congrArg (E.inv.app _) hz.symm).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app E.hom_inv_id _) z)))))
  have : Fibration pos := Canon.mapSpace.fibration_precomp positivePoint hG
  obtain ⟨H, hH, hH₀⟩ := exists_lift_homotopy pos 0 (SSet.const p : Δ[0] ⟶ _)
    (snd Δ[0] Δ[1] ≫ r ≫ E.inv) (by
      refine (SSet.const_comp _ _).trans ?_
      rw [lift_snd_assoc]
      exact (back 0 _ _ r₀ hpos).symm)
  let σ : Δ[1] ⟶ mapSpace dualBase G :=
    lift (SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ H
  have hσ : σ ≫ pos = r ≫ E.inv := by
    rw [Category.assoc, hH, lift_snd_assoc, Category.id_comp]
  have hσ₀ : intervalVertex 0 ≫ σ = SSet.const p := by
    refine Eq.trans ?_ hH₀
    rw [← Category.assoc]
    exact congrArg (· ≫ H) (CartesianMonoidalCategory.hom_ext _ _
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp; rfl))
  obtain ⟨Φ, ζ, hΦ⟩ := exists_iso_pairingHom_of_path (fun d => hG.kanComplex_obj d) hA.1 σ hσ₀
    (eq_const_yonedaEquiv (intervalVertex 1 ≫ σ))
  refine ⟨SSet.yonedaEquiv (intervalVertex 1 ≫ σ), hp.of_iso Φ.symm
    ((hoCat.map (A.map (SegalGamma.ofFun (m' := 1) ![]))).mapIso ζ) ?_, ?_⟩
  · rw [← cancel_epi ((hoCat.map (A.map (SegalGamma.ofFun (m' := 1) ![1, 1]))).map Φ.hom), hΦ,
      ← Functor.map_comp_assoc]
    simp
    rfl
  · rw [← SSet.yonedaEquiv_comp, Category.assoc, hσ, back 1 x _ r₁ rfl, SSet.yonedaEquiv_const]

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1}

/-- A value of the cobar construction is in the component of the constant family at its value at
the index. -/
theorem π₀_mk_unit_counit (Y : Diagram) (d : Index)
    (y : ((Canon.InjectiveReplacement.obj Y).obj d) _⦋0⦌) :
    SSet.π₀.mk (((Canon.InjectiveReplacement.unit Y).app d).app (op ⦋0⦌)
        ((Canon.InjectiveReplacement.counit Y d).app (op ⦋0⦌) y)) = SSet.π₀.mk y := by
  obtain ⟨c, hc⟩ := ((HigherCat.Bridge.isWeakEquivalence_iff _).1
    (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit Y d)).bijective_mapπ₀.2
      (SSet.π₀.mk y)
  obtain ⟨w, rfl⟩ := SSet.π₀.mk_surjective c
  have h := congrArg (SSet.mapπ₀ (Canon.InjectiveReplacement.counit Y d)) hc
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, SSet.mapπ₀_mk, ← ConcreteCategory.comp_apply,
    ← NatTrans.comp_app, Canon.InjectiveReplacement.unit_counit] at h
  rw [← SSet.mapπ₀_mk, ← h]
  exact hc

/-- An object with a dual is the positive object of a universal pairing, up to isomorphism. -/
theorem exists_universal_pairing (hG : Canon.IsInjectivelyFibrant G)
    (hA : IsSymmetricMonoidal (levelsOf G)) {x : ((levelsOf G).obj (1 : ℕ)).Obj}
    (hx : IsDualizable hA x) :
    ∃ p : (mapSpace dualBase G) _⦋0⦌, IsUniversalArrow (levelsOf G) (pairingHom p) ∧
      Nonempty (hoCat.mk (objMap ((levelsOf G).map (SegalGamma.segalMorphism 2 0))
        (pairingPoints p)) ≅ hoCat.mk x) := by
  let A := levelsOf G
  let _ := (hoSymmMonoidal hA).1
  let _ := (hoSymmMonoidal hA).2
  obtain ⟨h⟩ := hoSymmMonoidal_nonempty_comparisons hA
  obtain ⟨d⟩ := hx
  have := d.exact
  let P₀ := hoCat.map (A.map (SegalGamma.segalMorphism 2 0))
  let P₁ := hoCat.map (A.map (SegalGamma.segalMorphism 2 1))
  have := HigherCat.Bridge.isEquivalence_segalPair hA
  obtain ⟨T, ⟨i⟩⟩ := Functor.EssSurj.mem_essImage (F := P₀.prod' P₁)
    ((hoCat.mk x, d.rightDual) : _ × _)
  obtain ⟨t, rfl⟩ := hoCat.mk_bijective.2 T
  let j : P₀.obj (hoCat.mk t) ≅ hoCat.mk x := (CategoryTheory.Prod.fst _ _).mapIso i
  obtain ⟨q, -⟩ := exists_exactPairing_congr
    (BraidedCategory.exactPairing_swap (hoCat.mk x) d.rightDual) j
    ((CategoryTheory.Prod.snd _ _).mapIso i)
  let u : (A.obj (0 : ℕ)).Obj := objMap (A.map (SegalGamma.ofFun (m' := 0) ![0])) x
  have e : SegalGamma.ofFun (m' := 1) (m := 0) ![] = SegalGamma.unitHom (1 : ℕ) :=
    SegalGamma.hom_ext (by decide)
  let υ : (hoCat.map (A.map (SegalGamma.ofFun (m' := 1) ![]))).obj (hoCat.mk u) ≅
      𝟙_ (hoCat (A.obj (1 : ℕ))) :=
    eqToIso (congrArg (fun f => (hoCat.map (A.map f)).obj (hoCat.mk u)) e) ≪≫
      (h.unitIso.app (hoCat.mk u)).symm
  obtain ⟨p, rfl, hp⟩ := exists_pairing_of_arrow hG hA t u
    (h.tensorIso.inv.app (hoCat.mk t) ≫ q.evaluation' ≫ υ.inv)
  exact ⟨p, hp (isUniversalArrow_of_exactPairing h υ hA q (by simp)), ⟨j⟩⟩

/-- In a complete Segal diagram every dualizable point is the positive point of a universal
pairing. -/
theorem exists_universal_pairing_of_isDualizable (hG : Canon.IsInjectivelyFibrant G)
    (hA : IsSymmetricMonoidalComplete (levelsOf G))
    (x : (mapSpace (corep (Index.mk 1 0)) G) _⦋0⦌)
    (hx : IsDualizable hA.1 ((Canon.mapSpace.evalCorep (Index.mk 1 0) G).hom.app (op ⦋0⦌) x)) :
    ∃ q : (mapSpace dualBase G) _⦋0⦌, IsUniversalArrow (levelsOf G) (pairingHom q) ∧
      (Canon.mapSpace.precomp positivePoint G).app (op ⦋0⦌) q = x := by
  obtain ⟨p, hp, ⟨j⟩⟩ := exists_universal_pairing hG hA.1 hx
  exact exists_universal_pairing_over hG hA x hp j

/-- Every dualizable object is the positive object of a good pairing. -/
theorem exists_isGoodPairing_over (hC : IsSymmetricMonoidalComplete C)
    {x : (mapSpace (corep (Index.mk 1 0)) (model C)) _⦋0⦌}
    (hx : IsDualizable hC.1 (((Canon.mapSpace.evalCorep (Index.mk 1 0) (model C)).hom ≫
      Canon.InjectiveReplacement.counit (Functor.uncurry.obj C) (Index.mk 1 0)).app
        (op ⦋0⦌) x)) :
    ∃ Z : (coherentNat dualBase (Functor.uncurry.obj C)) _⦋0⦌, IsGoodPairing hC Z ∧
      (Canon.mapSpace.precomp positivePoint (model C)).app (op ⦋0⦌)
        ((Bridge.coherentNatIso dualBase (Functor.uncurry.obj C)).hom.app (op ⦋0⦌) Z) = x := by
  let G : Diagram := model C
  let A := levelsOf G
  have hG : Canon.IsInjectivelyFibrant G :=
    isInjectivelyFibrant_model (isTarget_of_isSymmetricMonoidalComplete hC)
  have hA : IsSymmetricMonoidalComplete A := isSymmetricMonoidalComplete_model hC
  let c : (A.obj (1 : ℕ)).Obj :=
    (Canon.mapSpace.evalCorep (Index.mk 1 0) G).hom.app (op ⦋0⦌) x
  have hc : IsDualizable hA.1 c := by
    refine (nonempty_hasRightDual_hoSymmMonoidal_iff hA.1
      (π₀_mk_unit_counit _ (Index.mk 1 0) c)).1 ?_
    let _ := (hoSymmMonoidal hA.1).1
    let _ := (hoSymmMonoidal hA.1).2
    obtain ⟨h⟩ := hoSymmMonoidal_nonempty_comparisons hA.1
    exact (isDualizable_iff_map_modelUnit hC h).1 hx
  obtain ⟨q, hq, hqx⟩ := exists_universal_pairing_of_isDualizable hG hA x hc
  have hsurj : ∀ {A B : SSet.{0}} (e : A ≅ B) (b : B _⦋0⦌), ∃ a, e.hom.app (op ⦋0⦌) a = b :=
    fun e b => ⟨e.inv.app _ b, ConcreteCategory.congr_hom (NatTrans.congr_app e.inv_hom_id _) b⟩
  obtain ⟨Z, hZ⟩ := hsurj (Bridge.coherentNatIso dualBase (Functor.uncurry.obj C)) q
  subst hZ
  refine ⟨Z, ⟨?_, hq⟩, hqx⟩
  rw [evalAt_positive]
  refine (congrArg (IsDualizable hC.1) ?_).mpr hx
  exact congrArg (((Canon.mapSpace.evalCorep (Index.mk 1 0) G).hom ≫
    Canon.InjectiveReplacement.counit (Functor.uncurry.obj C) (Index.mk 1 0)).app (op ⦋0⦌)) hqx

end CobordismLow.DimensionOne
