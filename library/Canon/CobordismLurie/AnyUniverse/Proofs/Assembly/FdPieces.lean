import Canon.Bridge.Proofs.HigherCat.CoherentMapping.Properties
import Canon.CobordismLurie.AnyUniverse.Proofs.Assembly.FullyDualizable
import Canon.CobordismLurie.AnyUniverse.Proofs.Lift
import Canon.CobordismLurie.AnyUniverse.Proofs.Reflect.Gamma
import Canon.CobordismLurie.AnyUniverse.Proofs.Small.Reduction

/-!
# Evaluation onto the fully dualizable objects of a large target

For a small source, evaluation at an object is a weak equivalence onto the fully dualizable
objects of a target in any universe, when it is one for small targets, small subdiagrams of the
target lie in lifts of small targets, and full dualizability of an object is seen on such a lift
above some small subdiagram.

## Main results

* `CobordismLurie.AnyUniverse.exists_equivalence_fullyDualizableCore_of_small`
-/

universe w

open CategoryTheory Simplicial Opposite HigherCat

noncomputable section

namespace CobordismLurie.AnyUniverse

variable {n : ℕ}

/-- A diagram lifted from the smallest universe is small. -/
theorem isSmallDiagram_liftGamma (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) :
    IsSmallDiagram (Functor.uncurry.obj (liftGamma.{w} A)) := fun d m =>
  inferInstanceAs (Small.{0} (ULift.{w} (((A.obj d.1).obj d.2).obj m)))

/-- Isomorphisms of targets and inclusions of subdiagrams are monomorphisms on spaces of
objects. -/
theorem mono_coreMap_curriedIncl {C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n}
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{w} n} (Y : SubDiagram (Functor.uncurry.obj C))
    (e : B ≅ Y.curried) : Mono (coreMap (e.hom ≫ Y.curriedIncl)) := by
  have hinj : ∀ m, Function.Injective ((coreMap (e.hom ≫ Y.curriedIncl)).app m) := fun m => by
    refine (Y.curriedIncl_injective _ _ m).comp ?_
    exact ((isIso_iff_bijective _).1
      (inferInstanceAs (IsIso (((e.hom.app (1 : ℕ)).app (op (zeroIndex n))).app m)))).1
  have : ∀ m, Mono ((coreMap (e.hom ≫ Y.curriedIncl)).app m) := fun m =>
    (CategoryTheory.mono_iff_injective _).2 (hinj m)
  exact NatTrans.mono_of_mono_app _

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n} (p : (A.obj (1 : ℕ)).Obj)
  {C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n}

/-- **Evaluation onto the fully dualizable objects of a large target**, from small targets. -/
theorem exists_equivalence_fullyDualizableCore_of_small (hC : IsSymmetricMonoidalComplete C)
    (hCH : ∀ (Z : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (hZ : IsSymmetricMonoidalComplete Z),
      ∃ φ : (symmMonoidalFun A Z).core ⟶ (fullyDualizableCore Z hZ : SSet.{0}),
        φ ≫ (fullyDualizableCore Z hZ).ι = symmMonoidalFun.evalObj Z p ∧ IsWeakEquivalence φ)
    (hpieces : ∀ T : SubDiagram (Functor.uncurry.obj C), T.IsSmall → ∃ Y, T ≤ Y ∧ Y.IsSmall ∧
      RetractsCountable Y ∧ IsSymmetricMonoidalComplete Y.curried)
    (hwit : ∀ x : (C.obj (1 : ℕ)).Obj, IsFullyDualizable C x →
      ∃ T : SubDiagram (Functor.uncurry.obj C), T.IsSmall ∧ ∀ Y, T ≤ Y → RetractsCountable Y →
        ∀ (Z : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (e : liftGamma.{w} Z ≅ Y.curried),
          IsSymmetricMonoidalComplete Z → ∀ z : (Z.obj (1 : ℕ)).Obj,
            (coreMap (e.hom ≫ Y.curriedIncl)).app (op ⦋0⦌) (ULift.up z) = x →
              IsFullyDualizable Z z) :
    ∃ φ : (symmMonoidalFun (liftGamma.{w} A) C).core ⟶ (fullyDualizableCore C hC : SSet.{w}),
      φ ≫ (fullyDualizableCore C hC).ι =
          symmMonoidalFun.evalObj C (A := liftGamma.{w} A) (ULift.up p) ∧
        IsWeakEquivalence φ := by
  have hKanC : SSet.KanComplex (symmMonoidalFun (liftGamma.{w} A) C).core :=
    HigherCat.Bridge.kanComplex_coherentNat _ fun d => (hC.2 d.1).2.1 d.2.unop
  have piece : ∀ T : SubDiagram (Functor.uncurry.obj C), T.IsSmall →
      ∃ (Y : SubDiagram (Functor.uncurry.obj C)) (Z : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)
        (_ : liftGamma.{w} Z ≅ Y.curried),
        T ≤ Y ∧ RetractsCountable Y ∧ IsSymmetricMonoidalComplete Z := fun T hT => by
    obtain ⟨Y, hTY, hY, hret, hYc⟩ := hpieces T hT
    obtain ⟨Z, ⟨e⟩, hZ, -⟩ := exists_target_iso_liftGamma Y.curried hY.small_curried hYc
    exact ⟨Y, Z, e, hTY, hret, hZ⟩
  -- the square at a piece
  let pz : ∀ (Y : SubDiagram (Functor.uncurry.obj C))
      (Z : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (_ : liftGamma.{w} Z ≅ Y.curried),
      SSet.uliftFunctor.{w, 0}.obj (symmMonoidalFun A Z).core ⟶
        (symmMonoidalFun (liftGamma.{w} A) C).core := fun Y Z e =>
    (symmMonoidalFunLiftIso A Z).hom.app (op (zeroIndex n)) ≫
      (funPostcomp (liftGamma.{w} A) (e.hom ≫ Y.curriedIncl)).app (op (zeroIndex n))
  have hpz : ∀ Y Z e, pz Y Z e ≫ symmMonoidalFun.evalObj C (A := liftGamma.{w} A) (ULift.up p) =
      SSet.uliftFunctor.{w, 0}.map (symmMonoidalFun.evalObj Z p) ≫
        coreMap (e.hom ≫ Y.curriedIncl) := fun Y Z e => by
    have h : (funPostcomp (liftGamma.{w} A) (e.hom ≫ Y.curriedIncl)).app (op (zeroIndex n)) ≫
        symmMonoidalFun.evalObj C (A := liftGamma.{w} A) (ULift.up p) =
      symmMonoidalFun.evalObj (liftGamma.{w} Z) (A := liftGamma.{w} A) (ULift.up p) ≫
        coreMap (e.hom ≫ Y.curriedIncl) :=
      (congrArg (_ ≫ ·) (symmMonoidalFun.evalObj_eq _ _)).trans
        ((coherentNat.postcomp_evalAt (Functor.uncurry.map (e.hom ≫ Y.curriedIncl)) _ _).trans
          (congrArg (· ≫ _) (symmMonoidalFun.evalObj_eq _ _).symm))
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans
      ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (symmMonoidalFunLiftIso_evalObj p))))
  -- maps into a piece lift to the lifted small theories
  have hσz : ∀ {K : SSet.{w}} (Y : SubDiagram (Functor.uncurry.obj C))
      (Z : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (e : liftGamma.{w} Z ≅ Y.curried)
      (s : K ⟶ (symmMonoidalFun (liftGamma.{w} A) C).core)
      (s' : K ⟶ (symmMonoidalFun (liftGamma.{w} A) Y.curried).core),
      s' ≫ (funPostcomp (liftGamma.{w} A) Y.curriedIncl).app (op (zeroIndex n)) = s →
        ∃ s'' : K ⟶ SSet.uliftFunctor.{w, 0}.obj (symmMonoidalFun A Z).core,
          s'' ≫ pz Y Z e = s := fun {K} Y Z e s s' hs' => by
    refine ⟨s' ≫ coherentNat.postcomp _ (Functor.uncurry.map e.inv) ≫
      (symmMonoidalFunLiftIso A Z).inv.app (op (zeroIndex n)), ?_⟩
    rw [← hs']
    simp only [pz, Category.assoc]
    refine congrArg (s' ≫ ·) ?_
    show coherentNat.postcomp _ (Functor.uncurry.map e.inv) ≫
        coherentNat.postcomp _ (Functor.uncurry.map (e.hom ≫ Y.curriedIncl)) =
      coherentNat.postcomp _ (Functor.uncurry.map Y.curriedIncl)
    rw [← coherentNat.postcomp_comp, ← Functor.map_comp, Iso.inv_hom_id_assoc]
  refine exists_equivalence_fullyDualizableCore_of_pieces hC _ (fun z => ?_)
    fun l σ τ hτfd hστ => ?_
  · obtain ⟨T, hT, hT'⟩ := exists_symmMonoidalFun_support (isSmallDiagram_liftGamma A)
      (op (zeroIndex n)) (CobordismGeneral.Localisation.small_stdSimplex_obj ⦋0⦌)
      (SSet.yonedaEquiv.symm z)
    obtain ⟨Y, Z, e, hTY, -, hZ⟩ := piece T hT
    obtain ⟨s', hs'⟩ := hT' Y hTY
    obtain ⟨s, hs⟩ := hσz Y Z e _ s' hs'
    obtain ⟨φ, hφ, -⟩ := hCH Z hZ
    have hz : (pz Y Z e).app (op ⦋0⦌) (SSet.yonedaEquiv s) = z := by
      refine (SSet.yonedaEquiv_comp _ _).symm.trans ((congrArg SSet.yonedaEquiv hs).trans ?_)
      exact Equiv.apply_symm_apply SSet.yonedaEquiv z
    rw [← hz]
    refine (congrArg (fun g => IsFullyDualizable C (g.app (op ⦋0⦌) (SSet.yonedaEquiv s)))
      (hpz Y Z e)).mpr ?_
    refine isFullyDualizable_map (e.hom ≫ Y.curriedIncl)
      (isFullyDualizable_liftGamma.{w} hZ ?_)
    rw [← hφ]
    exact isFullyDualizable_ι_app hZ (φ.app (op ⦋0⦌) (SSet.yonedaEquiv s).down)
  · have hΔ : ∀ m, Small.{0} ((Δ[l] : SSet.{w}).obj m) :=
      CobordismGeneral.Localisation.small_stdSimplex_obj ⦋l⦌
    obtain ⟨T₁, hT₁, h₁⟩ := exists_symmMonoidalFun_support (isSmallDiagram_liftGamma A)
      (op (zeroIndex n)) (fun m => have := hΔ m; inferInstance) σ
    obtain ⟨T₂, hT₂, h₂⟩ := exists_level_support hΔ (1 : ℕ) (op (zeroIndex n)) τ
    choose S hS hS' using fun v => hwit _ (hτfd v)
    have := hΔ (op ⦋0⦌)
    obtain ⟨Y, Z, e, hTY, hret, hZ⟩ := piece (T₁ ⊔ T₂ ⊔ ⨆ v, S v)
      ((hT₁.sup hT₂).sup (isSmall_iSup hS))
    obtain ⟨σ₁, hσ₁⟩ := h₁ Y ((le_sup_left.trans le_sup_left).trans hTY)
    obtain ⟨σ', hσ'⟩ := hσz Y Z e σ σ₁ hσ₁
    obtain ⟨τ₁, hτ₁⟩ := h₂ Y ((le_sup_right.trans le_sup_left).trans hTY)
    let τ₂ : Δ[l] ⟶ SSet.uliftFunctor.{w, 0}.obj (Z.obj (1 : ℕ)).core := τ₁ ≫ coreMap e.inv
    have hτ₂ : τ₂ ≫ coreMap (e.hom ≫ Y.curriedIncl) = τ := by
      refine ((Category.assoc τ₁ (coreMap e.inv) (coreMap (e.hom ≫ Y.curriedIncl))).trans
        (congrArg (τ₁ ≫ ·) ?_)).trans hτ₁
      show coreMap (e.inv ≫ e.hom ≫ Y.curriedIncl) = _
      rw [Iso.inv_hom_id_assoc]
    obtain ⟨τ', hτ'⟩ := exists_fac_fullyDualizableCore hZ τ₂ fun v =>
      hS' v Y (((le_iSup S v).trans le_sup_right).trans hTY) hret Z e hZ _
        (congrArg (fun g : Δ[l] ⟶ (C.obj (1 : ℕ)).core => g.app (op ⦋0⦌) v) hτ₂)
    obtain ⟨φ, hφ, hφw⟩ := hCH Z hZ
    have hKanZ := kanComplex_fullyDualizableCore hZ
    have hKanF : SSet.KanComplex (symmMonoidalFun A Z).core :=
      HigherCat.Bridge.kanComplex_coherentNat _ fun d => (hZ.2 d.1).2.1 d.2.unop
    let g : SSet.uliftFunctor.{w, 0}.obj (Z.obj (1 : ℕ)).core ⟶ (C.obj (1 : ℕ)).core :=
      coreMap (e.hom ≫ Y.curriedIncl)
    have : Mono g := mono_coreMap_curriedIncl Y e
    have : Mono (SSet.uliftFunctor.{w, 0}.map (fullyDualizableCore Z hZ).ι) := by
      have : ∀ m, Mono ((SSet.uliftFunctor.{w, 0}.map (fullyDualizableCore Z hZ).ι).app m) :=
        fun m => (CategoryTheory.mono_iff_injective _).2 fun _ _ h =>
          ULift.ext _ _ (Subtype.ext (congrArg ULift.down h))
      exact NatTrans.mono_of_mono_app _
    refine ⟨SSet.uliftFunctor.{w, 0}.obj (symmMonoidalFun A Z).core,
      SSet.uliftFunctor.{w, 0}.obj (fullyDualizableCore Z hZ : SSet.{0}),
      CobordismGeneral.Localisation.kanComplex_ulift _,
      CobordismGeneral.Localisation.kanComplex_ulift _,
      SSet.uliftFunctor.{w, 0}.map φ, pz Y Z e,
      SSet.uliftFunctor.{w, 0}.map (fullyDualizableCore Z hZ).ι ≫ g, mono_comp _ _, fun b => ?_,
      CobordismGeneral.Localisation.isWeakEquivalence_uliftFunctor_map hφw, ?_,
      σ', τ', hσ', ?_⟩
    · exact isFullyDualizable_map (e.hom ≫ Y.curriedIncl)
        (isFullyDualizable_liftGamma.{w} hZ (isFullyDualizable_ι_app hZ b.down))
    · refine (hpz Y Z e).trans ?_
      change SSet.uliftFunctor.{w, 0}.map (symmMonoidalFun.evalObj Z p) ≫ g = _
      rw [← hφ, Functor.map_comp, Category.assoc]
    · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hτ').trans hτ₂)

end CobordismLurie.AnyUniverse
