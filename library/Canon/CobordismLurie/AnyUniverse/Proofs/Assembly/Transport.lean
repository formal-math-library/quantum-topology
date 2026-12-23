import Canon.CobordismLurie.AnyUniverse.Proofs.Descent.SymmetricMonoidal
import Canon.CobordismLurie.AnyUniverse.Proofs.Reflect.Gamma
import Canon.CobordismLurie.AnyUniverse.Proofs.Small.Duals
import Canon.CobordismLurie.AnyUniverse.Proofs.Small.Reduction
import Canon.CobordismLurie.AnyUniverse.Proofs.Small.Witness

/-!
# Small pieces of a large target, and transport along isomorphisms of targets

Above each small subdiagram of a symmetric monoidal complete target lies one isomorphic to the
lift of a small target, with duals if the large one has them; and what is to be proved about
spaces of functors passes along isomorphisms of targets.

## Main results

* `CobordismLurie.AnyUniverse.exists_small_piece`
* `CobordismLurie.AnyUniverse.exists_fullyDualizable_piece`
* `CobordismLurie.AnyUniverse.isEssentiallyConstant_of_iso`,
  `CobordismLurie.AnyUniverse.isWeakEquivalence_evalObj_of_iso`,
  `CobordismLurie.AnyUniverse.isWeakEquivalence_curry_pair_of_iso`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat

noncomputable section

namespace CobordismLurie.AnyUniverse

variable {n : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}

/-- A complete symmetric monoidal object has Kan levels. -/
theorem hasKanLevels_of_complete (hC : IsSymmetricMonoidalComplete C) : HasKanLevels C :=
  fun m K => (hC.2 m).2.1 K.unop

/-- **Small pieces**: above a small subdiagram there is one which is, up to isomorphism, the lift
of a small target, with duals if the large target has. -/
theorem exists_small_piece (hC : IsSymmetricMonoidalComplete C)
    (T : SubDiagram (Functor.uncurry.obj C)) (hT : T.IsSmall) :
    ∃ (Y : SubDiagram (Functor.uncurry.obj C)) (Z : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)
      (_ : liftGamma.{u} Z ≅ Y.curried),
      T ≤ Y ∧ HasKanLevels Y.curried ∧ IsSymmetricMonoidalComplete Z ∧
        (HasDuals C → HasDuals Z) := by
  obtain ⟨Y, hTY, hY, hret⟩ := exists_small_retractsCountable_gamma T hT
  have hYc := hret.isSymmetricMonoidalComplete_curried hC
  obtain ⟨Z, ⟨e⟩, hZ, hZd⟩ := exists_target_iso_liftGamma Y.curried hY.small_curried hYc
  exact ⟨Y, Z, e, hTY, hasKanLevels_of_complete hYc, hZ, fun hd => hZd (hret.hasDuals hd)⟩

/-- **Full dualizability is seen on small pieces**: for a fully dualizable object, above some
small subdiagram it is fully dualizable in every small target whose lift is a retracting piece. -/
theorem exists_fullyDualizable_piece (hn : 0 < n) (hC : IsSymmetricMonoidalComplete C)
    {x : (C.obj (1 : ℕ)).Obj} (hx : IsFullyDualizable C x) :
    ∃ T : SubDiagram (Functor.uncurry.obj C), T.IsSmall ∧ ∀ Y, T ≤ Y → RetractsCountable Y →
      ∀ (Z : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (e : liftGamma.{u} Z ≅ Y.curried),
        IsSymmetricMonoidalComplete Z → ∀ z : (Z.obj (1 : ℕ)).Obj,
          gammaObjMap (e.hom ≫ Y.curriedIncl) (ULift.up z) = x → IsFullyDualizable Z z := by
  obtain ⟨T, hT, -, hw⟩ := exists_small_fullyDualizable_witness hn hC hx
  refine ⟨T, hT, fun Y hTY hret Z e hZ z hz => ?_⟩
  have hYc := hret.isSymmetricMonoidalComplete_curried hC
  obtain ⟨D, F, d, hDs, hD, hDd, he⟩ := hw Y hTY hYc (gammaObjMap e.hom (ULift.up z)) hz
  refine isFullyDualizable_of_small_witness hZ D hDs hD hDd (F ≫ e.inv) d ?_
  have h := IsEquivalentObj.map (e.inv.app (1 : ℕ)) he
  have h' : gammaObjMap e.inv (gammaObjMap e.hom (ULift.up z)) =
      (ULift.up z : ((liftGamma.{u} Z).obj (1 : ℕ)).Obj) := by
    change gammaObjMap (e.hom ≫ e.inv) (ULift.up z) = _
    rw [e.hom_inv_id]
    rfl
  exact h' ▸ h

variable {A A' B B' : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}

/-- Maps of targets that compose to the identity give maps of functors that do so. -/
theorem funPostcomp_app_comp_eq_id {i : B ⟶ B'} {j : B' ⟶ B} (h : i ≫ j = 𝟙 B)
    (k : (Fin n → SimplexCategory)ᵒᵖ) :
    (funPostcomp A i).app k ≫ (funPostcomp A j).app k = 𝟙 _ := by
  show coherentNat.postcomp _ (Functor.uncurry.map i) ≫
    coherentNat.postcomp _ (Functor.uncurry.map j) = _
  rw [← coherentNat.postcomp_comp, ← Functor.map_comp, h, CategoryTheory.Functor.map_id]
  rfl

/-- Composition with an isomorphism of targets is an isomorphism on functors. -/
theorem isIso_funPostcomp_app (i : B ⟶ B') [IsIso i] (k : (Fin n → SimplexCategory)ᵒᵖ) :
    IsIso ((funPostcomp A i).app k) :=
  ⟨(funPostcomp A (inv i)).app k, funPostcomp_app_comp_eq_id (IsIso.hom_inv_id i) k,
    funPostcomp_app_comp_eq_id (IsIso.inv_hom_id i) k⟩

/-- Essential constancy passes along an isomorphism of targets. -/
theorem isEssentiallyConstant_of_iso (i : B ⟶ B') [IsIso i]
    (h : IsEssentiallyConstant (symmMonoidalFun A B)) :
    IsEssentiallyConstant (symmMonoidalFun A B') := by
  have := isIso_funPostcomp_app (A := A) i
  have := NatIso.isIso_of_isIso_app (funPostcomp A i)
  exact IsEssentiallyConstant.of_iso (asIso (funPostcomp A i)) h

/-- That evaluation is a weak equivalence passes along an isomorphism of targets. -/
theorem isWeakEquivalence_evalObj_of_iso (i : B ⟶ B') [IsIso i] (p : (A.obj (1 : ℕ)).Obj)
    (h : IsWeakEquivalence (symmMonoidalFun.evalObj B p)) :
    IsWeakEquivalence (symmMonoidalFun.evalObj B' p) := by
  have := isIso_funPostcomp_app (A := A) i (op (zeroIndex n))
  refine IsWeakEquivalence.of_comp_left
    (isWeakEquivalence_of_isIso ((funPostcomp A i).app (op (zeroIndex n)))) ?_
  have : IsIso (i.app (1 : ℕ)) := NatIso.isIso_app_of_isIso i _
  have : IsIso ((i.app (1 : ℕ)).app (op (zeroIndex n))) := NatIso.isIso_app_of_isIso _ _
  exact (congrArg IsWeakEquivalence (funPostcomp_evalObj i p)).mpr
    (h.comp (@isWeakEquivalence_of_isIso _ _ _ ‹_›))

variable {G S : SSet.{u}} [GrpObj G] [ModObj G S]
  [∀ (m : SegalGamma) (k : (Fin n → SimplexCategory)ᵒᵖ), ModObj G ((A.obj m).obj k)]
  [∀ (m : SegalGamma) (k k' : (Fin n → SimplexCategory)ᵒᵖ) (g : k ⟶ k'),
    IsModHom G ((A.obj m).map g)]
  [∀ (m m' : SegalGamma) (f : m ⟶ m') (k : (Fin n → SimplexCategory)ᵒᵖ),
    IsModHom G ((A.map f).app k)]

/-- That restriction along a pairing is a weak equivalence onto equivariant maps passes along an
isomorphism of targets. -/
theorem isWeakEquivalence_curry_pair_of_iso (i : B ⟶ B') [IsIso i]
    (j : ∀ (m : SegalGamma) (K : (Fin n → SimplexCategory)ᵒᵖ),
      (A.obj m).obj K ⊗ S ⟶ (A'.obj m).obj K)
    (hmap : ∀ (m : SegalGamma) (K K' : (Fin n → SimplexCategory)ᵒᵖ) (g : K ⟶ K'),
      (A.obj m).map g ▷ S ≫ j m K' = j m K ≫ (A'.obj m).map g)
    (happ : ∀ (m m' : SegalGamma) (f : m ⟶ m') (K : (Fin n → SimplexCategory)ᵒᵖ),
      (A.map f).app K ▷ S ≫ j m' K = j m K ≫ (A'.map f).app K)
    (hp : ∀ (B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) (c : SimplexCategoryᵒᵖ)
      (w : (symmMonoidalFun A' B).core.obj c) (g : G.obj c) (s : S.obj c),
      (symmMonoidalFun.pair j hmap happ B).app c (w, smulApp G S g s) =
        smulApp G (symmMonoidalFun A B).core g
          ((symmMonoidalFun.pair j hmap happ B).app c (w, s)))
    (h : IsWeakEquivalence
      (equivariantHom.curry G (symmMonoidalFun.pair j hmap happ B) (hp B))) :
    IsWeakEquivalence (equivariantHom.curry G (symmMonoidalFun.pair j hmap happ B') (hp B')) := by
  have := isIso_funPostcomp_app (A := A') i (op (zeroIndex n))
  let f : (symmMonoidalFun A B).core ⟶ (symmMonoidalFun A B').core :=
    (funPostcomp A i).app (op (zeroIndex n))
  let g : (symmMonoidalFun A B').core ⟶ (symmMonoidalFun A B).core :=
    (funPostcomp A (inv i)).app (op (zeroIndex n))
  have hf : IsModHom G f := isModHom_funPostcomp i
  have hg : IsModHom G g := isModHom_funPostcomp (inv i)
  have hfg : f ≫ g = 𝟙 _ := funPostcomp_app_comp_eq_id (IsIso.hom_inv_id i) _
  have hgf : g ≫ f = 𝟙 _ := funPostcomp_app_comp_eq_id (IsIso.inv_hom_id i) _
  have : IsIso (CobordismLow.equivariantPostcomp (G := G) S f) := by
    refine ⟨CobordismLow.equivariantPostcomp (G := G) S g, ?_, ?_⟩
    · ext m a
      refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
      ext p
      exact congrArg (fun φ => φ.app c (a.1.app c b p)) hfg
    · ext m a
      refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
      ext p
      exact congrArg (fun φ => φ.app c (a.1.app c b p)) hgf
  refine IsWeakEquivalence.of_comp_left
    (isWeakEquivalence_of_isIso ((funPostcomp A' i).app (op (zeroIndex n)))) ?_
  exact (congrArg IsWeakEquivalence
    (comp_curry_eq_curry_comp_equivariantPostcomp (G := G) (S := S) _ f _ _ (hp B') (hp B)
      fun c w p => funPostcomp_pair j hmap happ i c w p)).mpr
    (h.comp (isWeakEquivalence_of_isIso _))

end CobordismLurie.AnyUniverse
