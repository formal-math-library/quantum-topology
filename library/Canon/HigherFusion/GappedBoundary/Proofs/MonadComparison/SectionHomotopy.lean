import Canon.Bridge.Proofs.HigherCat.CoherentMapping.Properties
import Canon.Bridge.Proofs.HigherCat.WeakEquivalence
import Canon.FusionFieldTheory.Proofs.Powers.ParallelPaths
import Canon.Lemmas.HigherCat.CoherentExhaust
import Canon.Lemmas.HigherCat.CoherentNat
import Canon.Lemmas.HigherCat.InftyNCat
import Canon.Lemmas.HigherCat.KanFibration
import Canon.Lemmas.HigherCat.LoopingPath
import Canon.Lemmas.HigherCat.ToComponents

/-!
# Homotopies from sections of classes of paths

Let two maps from a diagram of sets to a diagram of Kan complexes be given, and suppose that the
spaces of paths between their values are homotopy discrete. A natural choice, for each element, of
a class of paths from its first value to its second then makes the maps homotopic as coherent
maps: the paths in the chosen classes form a diagram levelwise equivalent to the sets.

## Main results

* `HigherFusion.π₀_mk_ofNatTrans_eq_of_classes`: a section gives equal classes of coherent maps.
-/

universe u

open CategoryTheory Simplicial Opposite Limits MonoidalCategory HomotopicalAlgebra
open HigherCat SSet.modelCategoryQuillen

noncomputable section

namespace HigherFusion

variable {D : Type} [SmallCategory D]

/-- Maps that are the two ends of one map into the paths have equal classes. -/
theorem π₀_mk_ofNatTrans_eq_of_paths {F Y : D ⥤ SSet.{u}} (kY : ∀ d, SSet.KanComplex (Y.obj d))
    {a b : F ⟶ Y} (h : ∀ d, F.obj d ⟶ pathSpace (Y.obj d))
    (hnat : ∀ {d d'} (φ : d ⟶ d'), F.map φ ≫ h d' = h d ≫ (ihom Δ[1]).map (Y.map φ))
    (h₀ : ∀ d, h d ≫ pathSpace.ev (Y.obj d) 0 = a.app d)
    (h₁ : ∀ d, h d ≫ pathSpace.ev (Y.obj d) 1 = b.app d) :
    SSet.π₀.mk (coherentNat.ofNatTrans a) = SSet.π₀.mk (coherentNat.ofNatTrans b) := by
  let P : D ⥤ SSet.{u} := Y ⋙ ihom Δ[1]
  let e (i : Fin 2) : P ⟶ Y :=
    { app := fun d => pathSpace.ev (Y.obj d) i
      naturality := fun _ _ φ => pathSpace.map_ev (Y.map φ) i }
  let c : Y ⟶ P :=
    { app := fun d => pathSpace.const (Y.obj d)
      naturality := fun _ _ φ => (pathSpace.const_map (Y.map φ)).symm }
  let h' : F ⟶ P := { app := h, naturality := fun _ _ φ => hnat φ }
  have hc : ∀ d, IsWeakEquivalence (c.app d) := fun d => isWeakEquivalence_pathSpace_const _
  have he : SSet.π₀.mk (coherentNat.ofNatTrans (e 0)) =
      SSet.π₀.mk (coherentNat.ofNatTrans (e 1)) := by
    refine (Bridge.isWeakEquivalence_precomp hc kY).bijective_mapπ₀.1 ?_
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, coherentNat.precomp_ofNatTrans,
      coherentNat.precomp_ofNatTrans]
    exact congrArg (fun t => SSet.π₀.mk (coherentNat.ofNatTrans t))
      (NatTrans.ext (funext fun d => (pathSpace.const_ev _ 0).trans
        (pathSpace.const_ev _ 1).symm))
  have := congrArg (SSet.mapπ₀ (coherentNat.precomp h' Y)) he
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, coherentNat.precomp_ofNatTrans,
    coherentNat.precomp_ofNatTrans] at this
  rwa [show h' ≫ e 0 = a from NatTrans.ext (funext h₀),
    show h' ≫ e 1 = b from NatTrans.ext (funext h₁)] at this

variable {S : D ⥤ Type u} {Y : D ⥤ SSet.{u}}

/-- The classes of paths between the values of two maps out of a diagram of sets. -/
abbrev pathClasses (m m' : S ⋙ discrete ⟶ Y) : D ⥤ Type u :=
  hoPullbackFunctor m m' ⋙ SSet.π₀Functor

/-- **A natural choice of classes of paths gives a homotopy.** If, at every index, the spaces of
paths between the values are homotopy discrete, and a map of sets over `S` chooses for every
element a class of paths from its first value to its second, the restrictions of the maps have
equal classes of coherent maps. -/
theorem π₀_mk_ofNatTrans_eq_of_classes (kY : ∀ d, SSet.KanComplex (Y.obj d))
    {S' : D ⥤ Type u} (α : S' ⟶ S) (m m' : S ⋙ discrete ⟶ Y)
    (hm : ∀ d, IsWeakEquivalence (toComponentsSSet.app ((hoPullbackFunctor m m').obj d)))
    (σ : S' ⟶ pathClasses m m')
    (hσ₀ : ∀ d w, SSet.mapπ₀ (hoPullback.fst (m.app d) (m'.app d)) (σ.app d w) =
      SSet.π₀.mk (α.app d w : ((S ⋙ discrete).obj d) _⦋0⦌))
    (hσ₁ : ∀ d w, SSet.mapπ₀ (hoPullback.snd (m.app d) (m'.app d)) (σ.app d w) =
      SSet.π₀.mk (α.app d w : ((S ⋙ discrete).obj d) _⦋0⦌)) :
    SSet.π₀.mk (coherentNat.ofNatTrans (Functor.whiskerRight α discrete ≫ m)) =
      SSet.π₀.mk (coherentNat.ofNatTrans (Functor.whiskerRight α discrete ≫ m')) := by
  let H := hoPullbackFunctor m m'
  let tc : H ⟶ (H ⋙ SSet.π₀Functor) ⋙ discrete :=
    { app := fun d => toComponentsSSet.app (H.obj d)
      naturality := fun _ _ φ => toComponentsSSet.naturality (H.map φ) }
  let T := pullback tc (Functor.whiskerRight σ discrete)
  let q : T ⟶ S' ⋙ discrete := pullback.snd _ _
  let t : T ⟶ H := pullback.fst _ _
  have sq : ∀ d, IsPullback (t.app d) (q.app d) (tc.app d)
      (discrete.map (σ.app d)) :=
    fun d => (IsPullback.of_hasPullback _ _).app d
  have hq : ∀ d, IsWeakEquivalence (q.app d) := fun d => by
    have kS : SSet.KanComplex ((S' ⋙ discrete).obj d) := discrete_kanComplex _
    have : SSet.KanComplex ((S ⋙ discrete).obj d) := discrete_kanComplex _
    have := kY d
    have : SSet.KanComplex (H.obj d) := kanComplex_hoPullback (m.app d) (m'.app d)
    have : Fibration (tc.app d) :=
      FusionFieldTheory.fibration_to_discrete _
    have : SSet.KanComplex (componentsSSet.obj (H.obj d)) := discrete_kanComplex _
    exact isWeakEquivalence_of_rlp_monomorphisms (MorphismProperty.of_isPullback (sq d)
      ((Bridge.isWeakEquivalence_iff _).2 (hm d)).rlp_of_fibration)
  -- the ends of the chosen paths are the element itself
  have ends : ∀ d (v : (T.obj d) _⦋0⦌),
      (hoPullback.fst (m.app d) (m'.app d)).app (op ⦋0⦌) ((t.app d).app _ v) =
          α.app d ((q.app d).app _ v) ∧
        (hoPullback.snd (m.app d) (m'.app d)).app (op ⦋0⦌) ((t.app d).app _ v) =
          α.app d ((q.app d).app _ v) := fun d v => by
    have e := ConcreteCategory.congr_hom (NatTrans.congr_app (sq d).w (op ⦋0⦌)) v
    have e' : SSet.π₀.mk ((t.app d).app _ v) = σ.app d ((q.app d).app _ v) :=
      (discreteHomEquiv_symm_app id _).symm.trans e
    have h₀ := hσ₀ d ((q.app d).app _ v)
    have h₁ := hσ₁ d ((q.app d).app _ v)
    rw [← e'] at h₀ h₁
    exact ⟨(π₀DiscreteEquiv _).symm.injective ((SSet.mapπ₀_mk _ _).symm.trans h₀),
      (π₀DiscreteEquiv _).symm.injective ((SSet.mapπ₀_mk _ _).symm.trans h₁)⟩
  let a : S' ⋙ discrete ⟶ S ⋙ discrete := Functor.whiskerRight α discrete
  have efst : ∀ d, t.app d ≫ hoPullback.fst (m.app d) (m'.app d) = q.app d ≫ a.app d :=
    fun d => discrete_hom_ext fun v => (ends d v).1
  have esnd : ∀ d, t.app d ≫ hoPullback.snd (m.app d) (m'.app d) = q.app d ≫ a.app d :=
    fun d => discrete_hom_ext fun v => (ends d v).2
  have key : SSet.π₀.mk (coherentNat.ofNatTrans (q ≫ a ≫ m)) =
      SSet.π₀.mk (coherentNat.ofNatTrans (q ≫ a ≫ m')) := by
    refine π₀_mk_ofNatTrans_eq_of_paths kY
      (fun d => t.app d ≫ hoPullback.path (m.app d) (m'.app d)) (fun {d d'} φ => ?_)
      (fun d => ?_) (fun d => ?_)
    · refine ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ hoPullback.path (m.app d') (m'.app d')) (t.naturality φ))).trans ?_
      refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
      exact congrArg (t.app d ≫ ·) (hoPullback.map_path _ _ _
        (m.naturality φ).symm (m'.naturality φ).symm)
    · exact (Category.assoc _ _ _).trans ((congrArg (t.app d ≫ ·)
        (hoPullback.condition₀ _ _).symm).trans ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ m.app d) (efst d)).trans (Category.assoc _ _ _))))
    · exact (Category.assoc _ _ _).trans ((congrArg (t.app d ≫ ·)
        (hoPullback.condition₁ _ _).symm).trans ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ m'.app d) (esnd d)).trans (Category.assoc _ _ _))))
  refine (Bridge.isWeakEquivalence_precomp hq kY).bijective_mapπ₀.1 ?_
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, coherentNat.precomp_ofNatTrans,
    coherentNat.precomp_ofNatTrans]
  exact key

end HigherFusion
