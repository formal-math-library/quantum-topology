import Canon.Bridge.Proofs.HigherCat.Theta.ExternalProduct
import Canon.CobordismLow.Powers.Proofs.Transfer
import Canon.CobordismLow.Structured.Proofs.Semiadditive.Power
import Canon.CobordismSingularities.Proofs.Looping.Restriction
import Canon.Lemmas.HigherCat.FirstDirection

/-!
# The Segal condition of the looped target

Restriction along `deloopIndex` sends the diagrams corepresented by `(⟨m⟩, K)` to powers: at
trivial multi-index the restriction is the `m`-th power of the one at `⟨1⟩`, which is a point over
`⟨0⟩`, and the maps out of the restriction at `K` are those at trivial multi-index into the row of
`K`, the levels with the entries `K` after the first.  So the looped target satisfies the Segal
condition of `Γ`.

## Main results

* `CobordismSingularities.Looping.isLocal_loopSegal_zero`
* `CobordismSingularities.Looping.isWeakEquivalence_segalMap_loopTarget`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat CobordismLow
open CartesianMonoidalCategory (toUnit)

noncomputable section

namespace CobordismSingularities.Looping

variable {d : ℕ}

/-- The restriction along `deloopIndex` of a corepresented diagram. -/
abbrev loopCorep (e : Local.Index d) : Local.Diagram (d + 1) :=
  deloopIndex d ⋙ Local.corep e

/-- The restriction along `deloopIndex` of a map of corepresented diagrams. -/
abbrev loopCorepMap {e e' : Local.Index d} (f : e ⟶ e') : loopCorep e' ⟶ loopCorep e :=
  Functor.whiskerLeft (deloopIndex d) (Local.corepMap f)

/-- A morphism of `Γ` through `⟨0⟩` is the one through the base point. -/
theorem eq_zeroMap_of_factor {U V : SegalGamma} (p : U ⟶ Semiadditive.origin)
    (q : Semiadditive.origin ⟶ V) : p ≫ q = Semiadditive.zeroMap U V := by
  rw [Subsingleton.elim p (Semiadditive.zeroMap U _), Semiadditive.zeroMap_comp]

/-- The step sends the map through the base point to the map through the base point. -/
theorem deloopIndex_map_zeroMap (U : Local.Index (d + 1)) :
    ((deloopIndex d).map
      ((Semiadditive.zeroMap U.1 U.1, 𝟙 U.2) : U ⟶ U)).1 =
        Semiadditive.zeroMap ((deloopIndex d).obj U).1 ((deloopIndex d).obj U).1 := by
  let a := SegalGamma.ofSimplex.obj (op (U.2.unop 0))
  let p : U.1 ⟶ Semiadditive.origin := Semiadditive.zeroMap _ _
  let q : Semiadditive.origin ⟶ U.1 := Semiadditive.zeroMap _ _
  have e : Semiadditive.zeroMap U.1 U.1 = p ≫ q := (eq_zeroMap_of_factor p q).symm
  let P : ((deloopIndex d).obj U).1 ⟶ Semiadditive.origin := (SegalGamma.smashRight.map p).app a
  let Q : Semiadditive.origin ⟶ ((deloopIndex d).obj U).1 :=
    (SegalGamma.smashRight.map q).app a ≫
      (SegalGamma.smashRight.obj U.1).map (SegalGamma.ofSimplex.map (𝟙 (op (U.2.unop 0))))
  refine Eq.trans ?_ (eq_zeroMap_of_factor P Q)
  change (SegalGamma.smashRight.map (Semiadditive.zeroMap U.1 U.1)).app a ≫ _ = _
  rw [e, Functor.map_comp, NatTrans.comp_app]
  exact Category.assoc _ _ _

/-! ### Trivial multi-index: a power -/

variable (d) in
/-- The restricted diagram of a single label. -/
abbrev loopAxis : Local.Diagram (d + 1) := loopCorep (Local.Index.mk 1 (zeroIndex d))

/-- The inclusion of a label. -/
def labelIncl {m : ℕ} (β : Fin m) : Local.Index.mk 1 (zeroIndex d) ⟶
    Local.Index.mk m (zeroIndex d) :=
  ((Semiadditive.valuesEquiv ((1 : ℕ) : SegalGamma) (m : SegalGamma)).symm fun _ ↦ β.succ, 𝟙 _)

/-- A Segal morphism after the inclusion of a label. -/
theorem labelIncl_segalIndex {m : ℕ} (i j : Fin m) :
    labelIncl (d := d) j ≫ Local.segalIndex m (zeroIndex d) i =
      if j = i then 𝟙 _ else (Semiadditive.zeroMap _ _, 𝟙 _) := by
  refine Prod.ext ((Semiadditive.valuesEquiv _ _).injective (funext fun x ↦ ?_)) ?_
  · show (if (j.succ : Fin (m + 1)).val = i.succ.val then (1 : Fin 2) else 0) = _
    by_cases h : j = i
    · rw [if_pos h, if_pos (congrArg (fun t : Fin m ↦ t.succ.val) h)]
      obtain rfl : x = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      rfl
    · rw [if_neg h, if_neg fun e ↦ h (Fin.succ_injective _ (Fin.ext e))]
      rfl
  · exact hom_zeroIndex_op_ext _ _
where
  hom_zeroIndex_op_ext {k : (Fin d → SimplexCategory)ᵒᵖ} (f g : op (zeroIndex d) ⟶ k) : f = g :=
    Quiver.Hom.unop_inj (hom_zeroIndex_ext _ _)

/-- The restricted diagram of one label is a point over `⟨0⟩`. -/
theorem isWeakEquivalence_toUnit_loopAxis (k : (Fin (d + 1) → SimplexCategory)ᵒᵖ) :
    Canon.IsWeakEquivalence (toUnit ((loopAxis d).obj (Semiadditive.origin, k))) := by
  let x : Local.Index.mk 1 (zeroIndex d) ⟶
      (deloopIndex d).obj ((Semiadditive.origin, k) : Local.Index (d + 1)) :=
    (Semiadditive.zeroMap _ _, (toZero _).op)
  have hx : ∀ y : Local.Index.mk 1 (zeroIndex d) ⟶
      (deloopIndex d).obj ((Semiadditive.origin, k) : Local.Index (d + 1)), y = x := fun y ↦ by
    refine Prod.ext ?_ (Quiver.Hom.unop_inj (hom_zeroIndex_ext _ _))
    have hr : Semiadditive.rank
        ((deloopIndex d).obj ((Semiadditive.origin, k) : Local.Index (d + 1))).1 = 0 :=
      Nat.mul_zero (k.unop 0).len
    refine (Semiadditive.valuesEquiv _ _).injective (funext fun z ↦ Fin.ext ?_)
    have h := ((Semiadditive.valuesEquiv _ _) y.1 z).isLt
    have h' := ((Semiadditive.valuesEquiv _ _) x.1 z).isLt
    omega
  have : IsIso (toUnit ((loopAxis d).obj (Semiadditive.origin, k))) :=
    ⟨SSet.const x, SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun y ↦ (hx y).symm,
      CartesianMonoidalCategory.toUnit_unique _ _⟩
  exact Canon.IsWeakEquivalence.of_isIso _

/-- The comparison of the restricted diagram of `m` labels with the power. -/
def toAxisPower (m : ℕ) :
    loopCorep (Local.Index.mk m (zeroIndex d)) ⟶
      Semiadditive.prodDiagram fun _ : Fin m ↦ loopAxis d where
  app U := Pi.lift fun j ↦ (loopCorepMap (labelIncl j)).app U
  naturality U V f := Pi.hom_ext _ _ fun j ↦ by
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (_ ≫ ·) (Pi.lift_π _ j)).trans ?_
    refine ((loopCorepMap (labelIncl j)).naturality f).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg (_ ≫ ·)
      ((Semiadditive.prodProj (fun _ : Fin m ↦ loopAxis d) j).naturality f)).symm
    refine Eq.trans ?_ (Category.assoc _ _ _)
    exact congrArg (· ≫ (loopAxis d).map f)
      (Pi.lift_π (fun j ↦ (loopCorepMap (labelIncl j)).app U) j).symm

/-- The comparison with the power is levelwise an isomorphism. -/
theorem isIso_toAxisPower_app (m : ℕ) (U : Local.Index (d + 1)) :
    IsIso ((toAxisPower m).app U) := by
  let V := (deloopIndex d).obj U
  let P : Fin m → SSet.{0} := fun _ ↦ (loopAxis d).obj U
  let val : ∀ {l}, (∏ᶜ P).obj l → Fin m → Fin (Semiadditive.rank V.1 + 1) :=
    fun {l} y j ↦
      Semiadditive.valuesEquiv ((1 : ℕ) : SegalGamma) V.1
        ((show Local.Index.mk 1 (zeroIndex d) ⟶ V from (Pi.π P j).app l y)).1 (0 : Fin 1)
  let g : (∏ᶜ P) ⟶ (loopCorep (Local.Index.mk m (zeroIndex d))).obj U :=
    { app := fun l ↦ ↾fun y ↦
        (((Semiadditive.valuesEquiv (m : SegalGamma) V.1).symm (val y), (toZero V.2.unop).op) :
          Local.Index.mk m (zeroIndex d) ⟶ V)
      naturality := fun l l' a ↦ ConcreteCategory.hom_ext _ _ fun y ↦ by
        refine Prod.ext ?_ rfl
        refine congrArg (Semiadditive.valuesEquiv (m : SegalGamma) V.1).symm (funext fun j ↦ ?_)
        exact congrArg (fun z : Local.Index.mk 1 (zeroIndex d) ⟶ V ↦
          Semiadditive.valuesEquiv ((1 : ℕ) : SegalGamma) V.1 z.1 (0 : Fin 1))
          (NatTrans.naturality_apply (Pi.π P j) a y) }
  have hproj : ∀ j, (toAxisPower m).app U ≫ Pi.π P j = (loopCorepMap (labelIncl j)).app U :=
    fun j ↦ Pi.lift_π _ j
  refine ⟨g, ?_, Pi.hom_ext _ _ fun j ↦ ?_⟩
  · refine SSet.hom_ext fun l ↦ ?_
    refine ConcreteCategory.hom_ext _ _ fun y ↦ ?_
    refine Prod.ext ?_ (Quiver.Hom.unop_inj (hom_zeroIndex_ext _ _))
    refine (Semiadditive.valuesEquiv (m : SegalGamma) V.1).injective ?_
    refine Eq.trans ((Semiadditive.valuesEquiv (m : SegalGamma) V.1).apply_symm_apply _) ?_
    funext β
    have h : (Pi.π P β).app l (((toAxisPower m).app U).app l y) =
        labelIncl β ≫ (show Local.Index.mk m (zeroIndex d) ⟶ V from y) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (hproj β) l) y
    exact congrArg (fun z : Local.Index.mk 1 (zeroIndex d) ⟶ V ↦
      Semiadditive.valuesEquiv ((1 : ℕ) : SegalGamma) V.1 z.1 (0 : Fin 1)) h
  · refine (Category.assoc _ _ _).trans ((congrArg (g ≫ ·) (hproj j)).trans ?_)
    refine SSet.hom_ext fun l ↦ ?_
    refine ConcreteCategory.hom_ext _ _ fun y ↦ ?_
    refine Prod.ext ?_ (Quiver.Hom.unop_inj (hom_zeroIndex_ext _ _))
    refine (Semiadditive.valuesEquiv ((1 : ℕ) : SegalGamma) V.1).injective (funext fun x ↦ ?_)
    obtain rfl : x = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    rfl

/-- The labels of the restricted diagrams at trivial multi-index are jointly local. -/
theorem isLocal_loopSegal_zero (m : ℕ) :
    Local.IsLocal (Local.sigmaDesc fun β : Fin m ↦
      loopCorepMap (Local.segalIndex m (zeroIndex d) β)) :=
  Semiadditive.isLocal_sigmaDesc_of_levelwise_power (loopAxis d)
    isWeakEquivalence_toUnit_loopAxis (toAxisPower m)
    (fun U ↦ have := isIso_toAxisPower_app m U; isWeakEquivalence_of_isIso _) _ fun i j U ↦ by
      rw [NatTrans.comp_app]
      refine (congrArg (_ ≫ ·) (Pi.lift_π _ j)).trans ?_
      refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun y ↦ ?_
      let y' : Local.Index.mk 1 (zeroIndex d) ⟶ (deloopIndex d).obj U := y
      have e : labelIncl j ≫ Local.segalIndex m (zeroIndex d) i ≫ y' =
          (if j = i then 𝟙 _ else (Semiadditive.zeroMap _ _, 𝟙 _)) ≫ y' := by
        rw [← Category.assoc, labelIncl_segalIndex]
      refine e.trans ?_
      by_cases h : j = i
      · rw [if_pos h, if_pos h]
        exact Category.id_comp y'
      · rw [if_neg h, if_neg h]
        refine Prod.ext ?_ (Quiver.Hom.unop_inj (hom_zeroIndex_ext _ _))
        change Semiadditive.zeroMap _ _ ≫ y'.1 = y'.1 ≫ ((deloopIndex d).map _).1
        rw [Semiadditive.zeroMap_comp, deloopIndex_map_zeroMap U, Semiadditive.comp_zeroMap]

/-! ### Every multi-index -/

/-- The index with the first entry of the first factor and the other entries of the second. -/
def rowsIndex (d : ℕ) : Local.Index 1 × (Fin d → SimplexCategory)ᵒᵖ ⥤ Local.Index (d + 1) where
  obj p := (p.1.1, op ((consFunctor d).obj (p.1.2.unop 0, p.2.unop)))
  map f := Prod.mkHom f.1.1 ((consFunctor d).map (Prod.mkHom (f.1.2.unop 0) f.2.unop)).op
  map_id _ := Prod.ext rfl (Quiver.Hom.unop_inj ((consFunctor d).map_id _))
  map_comp f g := Prod.ext rfl (Quiver.Hom.unop_inj ((consFunctor d).map_comp
    (Prod.mkHom (g.1.2.unop 0) g.2.unop) (Prod.mkHom (f.1.2.unop 0) f.2.unop)))

/-- Splitting off the first entry is an equivalence of index categories. -/
instance isEquivalence_rowsIndex (d : ℕ) : (rowsIndex d).IsEquivalence where
  faithful := ⟨fun {p q f g} h ↦ by
    have h₂ := congrArg (fun t ↦ t.2.unop) h
    refine Prod.ext (Prod.ext (congrArg (fun t ↦ t.1) h) (Quiver.Hom.unop_inj (funext fun i ↦ ?_)))
      (Quiver.Hom.unop_inj (funext fun j ↦ congrFun h₂ j.succ))
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact congrFun h₂ 0⟩
  full := ⟨fun {p q} g ↦ ⟨Prod.mkHom (Prod.mkHom g.1 (Quiver.Hom.op (fun i : Fin 1 ↦
    match i with | 0 => g.2.unop 0))) (Quiver.Hom.op (fun j ↦ g.2.unop j.succ)),
      Prod.ext rfl (Quiver.Hom.unop_inj (funext (Fin.cases rfl fun _ ↦ rfl)))⟩⟩
  essSurj := ⟨fun X ↦ ⟨((X.1, op fun _ ↦ X.2.unop 0), op fun j ↦ X.2.unop j.succ), ⟨eqToIso
    (Prod.ext rfl (congrArg op (funext (Fin.cases rfl fun _ ↦ rfl))))⟩⟩⟩

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (d + 1)}

variable (C) in
/-- The row of a `Γ`-object at `K`: its levels with the entries `K` after the first. -/
def rowGamma (K : Fin d → SimplexCategory) : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1 :=
  C ⋙ (Functor.whiskeringLeft _ _ _).obj (Pi.eval (fun _ : Fin 1 ↦ SimplexCategory) 0 ⋙
    CategoryTheory.Prod.sectL _ K ⋙ consFunctor d).op

/-- The rows of a target are targets. -/
theorem isTarget_rowGamma (hC : Local.IsTarget C) (K : Fin d → SimplexCategory) :
    Local.IsTarget (rowGamma C K) where
  kan p := hC.kan (p.1, op ((consFunctor d).obj (p.2.unop 0, K)))
  special m k := hC.special m (op ((consFunctor d).obj (k.unop 0, K)))
  segal m i k := by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact (hC.segal m).isSegalSpace_curry_comp_evaluation K

/-- The rows of the model of a target see local maps as equivalences. -/
theorem isWeakEquivalence_precomp_row (hC : Local.IsTarget C) {X Y : Local.Diagram 1} {α : X ⟶ Y}
    (h : Local.IsLocal α) (K : (Fin d → SimplexCategory)ᵒᵖ) :
    Canon.IsWeakEquivalence (Canon.mapSpace.precomp α
      (CategoryTheory.Prod.sectL _ K ⋙ rowsIndex d ⋙ Local.model C)) := by
  let G := CategoryTheory.Prod.sectL _ K ⋙ rowsIndex d ⋙ Local.model C
  have hG : Canon.IsInjectivelyFibrant G := Canon.mapSpace.isInjectivelyFibrant_row
    ((Local.isInjectivelyFibrant_model hC).comp_equivalence (rowsIndex d).asEquivalence) K
  have hR := isTarget_rowGamma hC K.unop
  let u : Functor.uncurry.obj (rowGamma C K.unop) ⟶ G := Functor.whiskerLeft
    (CategoryTheory.Prod.sectL _ K ⋙ rowsIndex d)
      (Canon.InjectiveReplacement.unit (Functor.uncurry.obj C))
  have hu : ∀ i, HigherCat.IsWeakEquivalence (u.app i) := fun i ↦
    (HigherCat.Bridge.isWeakEquivalence_iff _).1
      (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit _ _)
  have hp : ∀ F, Canon.IsWeakEquivalence (coherentNat.postcomp F u) := fun F ↦
    (HigherCat.Bridge.isWeakEquivalence_iff _).2
      (HigherCat.Bridge.isWeakEquivalence_postcomp F hu hR.kan hG.kanComplex_obj)
  refine (Canon.IsWeakEquivalence.comp_iff_left (Powers.isWeakEquivalence_toCoherentNat _ hG)).1 ?_
  rw [← Powers.toCoherentNat_comp_precomp,
    Canon.IsWeakEquivalence.comp_iff_right (Powers.isWeakEquivalence_toCoherentNat _ hG)]
  refine (Canon.IsWeakEquivalence.comp_iff_right (hp _)).1 ?_
  rw [coherentNat.precomp_postcomp]
  exact ((HigherCat.Bridge.isWeakEquivalence_iff _).2 (h _ hR)).comp (hp _)

/-- The restricted diagram of `(⟨r⟩, K)` is the product of that of `⟨r⟩`, in the first direction,
with the diagram corepresented by `K`, in the others. -/
def rowsLoopCorep (r : ℕ) (K : Fin d → SimplexCategory) :
    Canon.mapSpace.external (loopCorep (Local.Index.mk r (zeroIndex 0)))
        (Canon.mapSpace.uliftCorep.{0} (op K)) ⟶ rowsIndex d ⋙ loopCorep (Local.Index.mk r K) where
  app p :=
    { app := fun _ ↦ ↾fun x ↦
        (((show Local.Index.mk r (zeroIndex 0) ⟶ (deloopIndex 0).obj p.1 from x.1).1, x.2.down) :
          Local.Index.mk r K ⟶ (deloopIndex d).obj ((rowsIndex d).obj p))
      naturality := fun _ _ _ ↦ rfl }
  naturality p q f := by
    ext l x
    rfl

/-- The comparison of the restricted diagram with the product is an isomorphism. -/
instance isIso_rowsLoopCorep (r : ℕ) (K : Fin d → SimplexCategory) : IsIso (rowsLoopCorep r K) :=
  have := fun p l ↦ (isIso_iff_bijective (((rowsLoopCorep r K).app p).app l)).2
    ⟨fun _ _ e ↦ Prod.ext (Prod.ext (congrArg (fun z : Local.Index.mk r K ⟶ _ ↦ z.1) e)
        (Quiver.Hom.unop_inj (hom_zeroIndex_ext _ _)))
        (ULift.ext _ _ (congrArg (fun z : Local.Index.mk r K ⟶ _ ↦ z.2) e)),
      fun z ↦ ⟨(((show Local.Index.mk r K ⟶ _ from z).1, (toZero _).op),
        ULift.up (show Local.Index.mk r K ⟶ _ from z).2), rfl⟩⟩
  have := fun p ↦ NatIso.isIso_of_isIso_app ((rowsLoopCorep r K).app p)
  NatIso.isIso_of_isIso_app _

/-- The maps out of a restricted diagram, as maps into a row. -/
def rowEval (r : ℕ) (K : Fin d → SimplexCategory) (M : Local.Diagram (d + 1)) :
    Canon.mapSpace (loopCorep (Local.Index.mk r K)) M ≅
      Canon.mapSpace (loopCorep (Local.Index.mk r (zeroIndex 0)))
        (CategoryTheory.Prod.sectL _ (op K) ⋙ rowsIndex d ⋙ M) :=
  asIso (Powers.reindexMap (rowsIndex d) _ M) ≪≫
    Canon.mapSpace.isoOfIso (asIso (rowsLoopCorep r K)).symm _ ≪≫ Canon.mapSpace.rowIso (op K) _ _

/-- The identification with maps into a row is natural in the labels. -/
theorem rowEval_naturality {m : ℕ} (K : Fin d → SimplexCategory) (M : Local.Diagram (d + 1))
    (β : Fin m) :
    Canon.mapSpace.precomp (loopCorepMap (Local.segalIndex m K β)) M ≫ (rowEval 1 K M).hom =
      (rowEval m K M).hom ≫
        Canon.mapSpace.precomp (loopCorepMap (Local.segalIndex m (zeroIndex 0) β)) _ :=
  rfl

/-- A level of the right Kan extension as the maps out of the corepresented diagram. -/
def loopRanEval (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (d + 1)) (e : Local.Index d) :
    Canon.mapSpace (Local.corep e) (loopRan (Local.model C)) ≅
      (loopRan (Local.model C)).obj e :=
  Canon.mapSpace.evalCorep e (loopRan (Local.model C))

/-- The value of the looped target as the maps out of a restricted corepresented diagram. -/
def loopTargetEval (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (d + 1)) (e : Local.Index d) :
    (loopRan (Local.model C)).obj e ≅ Canon.mapSpace (loopCorep e) (Local.model C) :=
  (loopRanEval C e).symm ≪≫
    Canon.mapSpace.adjointIso (loopRanAdjunction d) (Local.corep e) (Local.model C)

/-- The identification is natural in the index. -/
theorem loopTargetEval_naturality {e e' : Local.Index d} (f : e ⟶ e') :
    (loopRan (Local.model C)).map f ≫ (loopTargetEval C e').hom =
      (loopTargetEval C e).hom ≫ Canon.mapSpace.precomp (loopCorepMap f) (Local.model C) := by
  have h₁ : Canon.mapSpace.precomp (Local.corepMap f) (loopRan (Local.model C)) ≫
      (loopRanEval C e').hom = (loopRanEval C e).hom ≫ (loopRan (Local.model C)).map f :=
    Canon.mapSpace.precomp_corepMap f (loopRan (Local.model C))
  have h₂ : (loopRan (Local.model C)).map f ≫ (loopRanEval C e').inv =
      (loopRanEval C e).inv ≫
        Canon.mapSpace.precomp (Local.corepMap f) (loopRan (Local.model C)) := by
    rw [Iso.comp_inv_eq, Category.assoc, h₁, Iso.inv_hom_id_assoc]
  have h₃ := precomp_loopRanIso (Local.corepMap f) (Local.model C)
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) h₂).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  exact (congrArg ((loopRanEval C e).inv ≫ ·) h₃).trans (Category.assoc _ _ _).symm

/-- The Segal maps of a curried diagram are those of the diagram. -/
theorem isWeakEquivalence_segalMap_curry (G : Local.Diagram d) (m : ℕ)
    (k : Fin d → SimplexCategory) :
    HigherCat.IsWeakEquivalence
      (Pi.lift fun β : Fin m ↦
        ((Functor.curry.obj G).map (SegalGamma.segalMorphism m β)).app (op k)) ↔
      Canon.IsWeakEquivalence (Pi.lift fun β : Fin m ↦ G.map (Local.segalIndex m k β)) :=
  (HigherCat.Bridge.isWeakEquivalence_iff _).symm

/-- The right Kan extension of the model of a target satisfies the Segal condition. -/
theorem isWeakEquivalence_segalMap_loopRan (hC : Local.IsTarget C) (m : ℕ)
    (k : Fin d → SimplexCategory) :
    Canon.IsWeakEquivalence
      (Pi.lift fun β : Fin m ↦ (loopRan (Local.model C)).map (Local.segalIndex m k β)) := by
  let M := Local.model C
  let R := CategoryTheory.Prod.sectL _ (op k) ⋙ rowsIndex d ⋙ M
  let κ := Pi.lift fun β : Fin m ↦
    Canon.mapSpace.precomp (Local.sigmaι (X := fun _ : Fin m ↦ loopAxis 0) β) R
  let δ r := loopTargetEval C (Local.Index.mk r k) ≪≫ rowEval r k M
  have hκ : Canon.IsWeakEquivalence κ :=
    have : IsIso κ := Local.isIso_mapSpace_sigma _ _
    Canon.IsWeakEquivalence.of_isIso κ
  have hδ : Canon.IsWeakEquivalence (Limits.Pi.map fun _ : Fin m ↦ (δ 1).hom) :=
    Canon.isWeakEquivalence_piMap _ fun _ ↦ Canon.IsWeakEquivalence.of_isIso _
  have h := isWeakEquivalence_precomp_row hC (isLocal_loopSegal_zero m) (op k)
  refine (Canon.IsWeakEquivalence.comp_iff_left hδ).1 ?_
  have key : (Pi.lift fun β : Fin m ↦ (loopRan M).map (Local.segalIndex m k β)) ≫
      Limits.Pi.map (fun _ : Fin m ↦ (δ 1).hom) =
      (δ m).hom ≫ Canon.mapSpace.precomp (Local.sigmaDesc fun β ↦
        loopCorepMap (Local.segalIndex m (zeroIndex 0) β)) R ≫ κ := by
    refine Pi.hom_ext _ _ fun β ↦ ?_
    rw [Category.assoc, Limits.Pi.map_π, Pi.lift_π_assoc, Category.assoc, Category.assoc, Pi.lift_π,
      ← Canon.mapSpace.precomp_comp]
    dsimp only [δ, Iso.trans_hom]
    rw [← Category.assoc, loopTargetEval_naturality, Category.assoc, rowEval_naturality]
    rfl
  exact key ▸ (Canon.IsWeakEquivalence.of_isIso (δ m).hom).comp (h.comp hκ)

/-- **The looped target satisfies the Segal condition of `Γ`.** -/
theorem isWeakEquivalence_segalMap_loopTarget (hC : Local.IsTarget C) (m : ℕ)
    (k : (Fin d → SimplexCategory)ᵒᵖ) :
    HigherCat.IsWeakEquivalence
      (Pi.lift fun β : Fin m ↦ ((loopTarget C).map (SegalGamma.segalMorphism m β)).app k) :=
  (isWeakEquivalence_segalMap_curry (loopRan (Local.model C)) m k.unop).2
    (isWeakEquivalence_segalMap_loopRan hC m k.unop)

end CobordismSingularities.Looping
