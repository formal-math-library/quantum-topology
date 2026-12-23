import Canon.Bridge.Proofs.HigherCat.DeloopDense.Level
import Canon.Tangle.Higher.Tower

/-!
# The tower of tangles and the tower of restrictions

At a multi-index `K` the map from field theories to the homotopy limit of the monoidal functors out
of tangles is the map to the tower of restrictions along the index functors of the deloopings,
followed by restriction along the maps from tangles to bordisms.

## Main definitions and results

* `HigherTangle.Bridge.bordSource`, `HigherTangle.Bridge.tangleComparison`.
* `HigherTangle.Bridge.toTowerLimit_app_eq`: the factorisation.
* `HigherTangle.Bridge.isWeakEquivalence_toTowerLimit_app`: both factors give the map.
-/

open CategoryTheory Simplicial MonoidalCategory Opposite

namespace HigherTangle.Bridge

open HigherBord HigherCat

/-- The square of a map of sources along a functor of shapes, with a second factor that is read
through the shapes. -/
theorem tensorHom_comp_eqToHom {E D D' J : Type} [SmallCategory E] [SmallCategory D]
    [SmallCategory D'] [SmallCategory J] {Φ' : D' ⥤ E} {ι : D ⥤ D'} {Φ : D ⥤ E}
    (e : ι ⋙ Φ' = Φ) {Q : E ⥤ J} {P' : D' ⥤ J} {P : D ⥤ J} (hP' : Φ' ⋙ Q = P')
    (hP : Φ ⋙ Q = P) (hι : ι ⋙ P' = P) (θ : J ⥤ SSet.{0}) {A : E ⥤ SSet.{0}}
    {T : D ⥤ SSet.{0}} {T' : D' ⥤ SSet.{0}} (s : T ⟶ ι ⋙ T') (τ' : T' ⟶ Φ' ⋙ A)
    (τ : T ⟶ Φ ⋙ A)
    (hτ : s ≫ Functor.whiskerLeft ι τ' ≫ eqToHom (congrArg (· ⋙ A) e) = τ) :
    ((τ ⊗ₘ Functor.whiskerRight (eqToHom hP.symm) θ : T ⊗ (P ⋙ θ) ⟶ Φ ⋙ (A ⊗ (Q ⋙ θ))) ≫
        eqToHom (congrArg (· ⋙ (A ⊗ (Q ⋙ θ))) e).symm) =
      (s ⊗ₘ Functor.whiskerRight (eqToHom hι.symm) θ : T ⊗ (P ⋙ θ) ⟶ ι ⋙ (T' ⊗ (P' ⋙ θ))) ≫
        Functor.whiskerLeft ι (τ' ⊗ₘ Functor.whiskerRight (eqToHom hP'.symm) θ :
          T' ⊗ (P' ⋙ θ) ⟶ Φ' ⋙ (A ⊗ (Q ⋙ θ))) := by
  subst hP' hP e
  rw [eqToHom_refl, Category.comp_id] at hτ
  subst hτ
  refine NatTrans.ext (funext fun d => SSet.hom_ext fun q =>
    ConcreteCategory.hom_ext _ _ fun x => ?_)
  simp
  exact rfl

/-- A step of restriction followed by a change of source is the change of source followed by a
step, when the changes of source commute. -/
theorem step_comp_precomp {D D' : Type} [SmallCategory D] [SmallCategory D'] (ι : D ⥤ D')
    {F B G : D ⥤ SSet.{0}} {F' B' G' : D' ⥤ SSet.{0}} (τ : F ⟶ B) (τ' : F' ⟶ B')
    (e : B ⟶ ι ⋙ B') (w : F ⟶ ι ⋙ F') (g : ι ⋙ G' ⟶ G)
    (h : τ ≫ e = w ≫ Functor.whiskerLeft ι τ') :
    (coherentNat.reindex ι B' G' ≫ coherentNat.precomp e _ ≫ coherentNat.postcomp _ g) ≫
        coherentNat.precomp τ G =
      coherentNat.precomp τ' G' ≫
        coherentNat.reindex ι F' G' ≫ coherentNat.precomp w _ ≫ coherentNat.postcomp _ g := by
  rw [Category.assoc, Category.assoc, coherentNat.precomp_postcomp τ g,
    ← Category.assoc (coherentNat.precomp e _), ← coherentNat.precomp_comp, h,
    coherentNat.precomp_comp, Category.assoc, ← Category.assoc (coherentNat.precomp τ' G'),
    coherentNat.precomp_reindex, Category.assoc]

variable {k : ℕ} (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} k) (K : (Fin k → SimplexCategory)ᵒᵖ)

/-- The source of field theories at a multi-index: bordisms times the walking cell. -/
noncomputable abbrev bordSource : SegalGamma × (Fin k → SimplexCategory)ᵒᵖ ⥤ SSet.{0} :=
  Functor.uncurry.obj (PBordFrGamma k k) ⊗
    (CategoryTheory.Prod.snd SegalGamma (Fin k → SimplexCategory)ᵒᵖ ⋙
      (NUpleSimplicialSpace.cell.{0} k).obj K.unop)

/-- The map from tangles to bordisms, times the walking cell. -/
noncomputable def tangleToBordCell (m : ℕ) :
    arrowFunctor (Tang.empty 0 m k) ⊗
        ((CategoryTheory.Prod.snd (Fin 2) (Fin (m + k) → SimplexCategory)ᵒᵖ ⋙
          (tailIndex m k).op) ⋙ (NUpleSimplicialSpace.cell.{0} k).obj K.unop) ⟶
      HigherCat.Bridge.pointedIndex m k ⋙ bordSource K :=
  Tang.toBordPointed m k ⊗ₘ Functor.whiskerRight
    (eqToHom (arrowFunctor_deloopIndexUnit_comp_snd m k).symm)
    ((NUpleSimplicialSpace.cell.{0} k).obj K.unop)

/-- Restriction along the maps from tangles to bordisms commutes with the transitions. -/
theorem restrictionStep_precomp_tangleToBordCell (m : ℕ) :
    HigherCat.Bridge.restrictionStep (HigherCat.Bridge.deloopShapes k)
        (fun m => HigherCat.Bridge.layerFunctor m k ⦋1⦌)
        HigherCat.Bridge.layerFunctor_comp_pointedIndex (bordSource K) (Functor.uncurry.obj C) m ≫
      coherentNat.precomp (tangleToBordCell K m) (underlyingEm.pointed m C) =
    coherentNat.precomp (tangleToBordCell K (m + 1)) (underlyingEm.pointed (m + 1) C) ≫
      (functorTransition m C).app K := by
  let ι := (𝟭 (Fin 2)).prod (insertIndex m k).op
  let B := bordSource K
  let w : arrowFunctor (Tang.empty 0 m k) ⊗
        ((CategoryTheory.Prod.snd (Fin 2) (Fin (m + k) → SimplexCategory)ᵒᵖ ⋙
          (tailIndex m k).op) ⋙ (NUpleSimplicialSpace.cell.{0} k).obj K.unop) ⟶
      ι ⋙ (arrowFunctor (Tang.empty 0 (m + 1) k) ⊗
        ((CategoryTheory.Prod.snd (Fin 2) (Fin (m + 1 + k) → SimplexCategory)ᵒᵖ ⋙
          (tailIndex (m + 1) k).op) ⋙ (NUpleSimplicialSpace.cell.{0} k).obj K.unop)) :=
    Tang.stabilisationPointed m k ⊗ₘ Functor.whiskerRight
      (eqToHom (prod_insertIndex_comp_snd m k).symm)
      ((NUpleSimplicialSpace.cell.{0} k).obj K.unop)
  let e := eqToHom (congrArg (· ⋙ B)
    (prod_insertIndex_comp_arrowFunctor_deloopIndexUnit m k)).symm
  let g := eqToHom (prod_insertIndex_comp_pointed m C)
  have hsrc : tangleToBordCell K m ≫ e =
      w ≫ Functor.whiskerLeft ι (tangleToBordCell K (m + 1)) :=
    tensorHom_comp_eqToHom (prod_insertIndex_comp_arrowFunctor_deloopIndexUnit m k)
      (arrowFunctor_deloopIndexUnit_comp_snd (m + 1) k) (arrowFunctor_deloopIndexUnit_comp_snd m k)
      (prod_insertIndex_comp_snd m k) _ (Tang.stabilisationPointed m k)
      (Tang.toBordPointed (m + 1) k) (Tang.toBordPointed m k)
      (Tang.stabilisationPointed_comp_toBordPointed m k)
  exact step_comp_precomp ι (tangleToBordCell K m) (tangleToBordCell K (m + 1)) e w g hsrc

/-- Restriction along the maps from tangles to bordisms, as a map of towers. -/
noncomputable def tangleComparison :
    HigherCat.Bridge.deloopTower C (bordSource K) ⟶
      Tang.functorTower k C ⋙ (evaluation _ _).obj K :=
  NatTrans.ofOpSequence
    (fun m => coherentNat.precomp (tangleToBordCell K m) (underlyingEm.pointed m C)) fun m => by
      have h1 : (HigherCat.Bridge.deloopTower C (bordSource K)).map
          (homOfLE (Nat.le_succ m)).op = _ := Functor.ofOpSequence_map_homOfLE_succ _ m
      have h2 : (Tang.functorTower k C).map (homOfLE (Nat.le_succ m)).op = functorTransition m C :=
        Functor.ofOpSequence_map_homOfLE_succ _ m
      rw [h1]
      refine (restrictionStep_precomp_tangleToBordCell C K m).trans ?_
      exact congrArg (fun t => coherentNat.precomp (tangleToBordCell K (m + 1)) _ ≫ t.app K)
        h2.symm

/-- At a multi-index the map to the tower of tangles factors through the tower of restrictions. -/
theorem toTowerLimit_app_eq :
    (Tang.toTowerLimit k C).app K =
      HigherCat.Bridge.toDeloopTower C (bordSource K) ≫
        coherentNat.postcomp _ (tangleComparison C K) := by
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine congrArg (constToCoherentNat _ ≫ ·) (Eq.trans ?_ (coherentNat.postcomp_comp _ _ _))
  refine congrArg (coherentNat.postcomp _) (NatTrans.ext (funext fun j => ?_))
  show coherentNat.reindex _ _ _ ≫ coherentNat.precomp (tangleToBordCell K j.unop) _ ≫
      coherentNat.postcomp _ (𝟙 (underlyingEm.pointed j.unop C)) = _
  exact (congrArg
    (fun t : coherentNat _ (underlyingEm.pointed j.unop C) ⟶
        coherentNat _ (underlyingEm.pointed j.unop C) =>
      coherentNat.reindex (HigherCat.Bridge.pointedIndex j.unop k) (bordSource K)
          (Functor.uncurry.obj C) ≫
        coherentNat.precomp (tangleToBordCell K j.unop) (underlyingEm.pointed j.unop C) ≫ t)
    (coherentNat.postcomp_id _ (underlyingEm.pointed j.unop C))).trans
      (congrArg (_ ≫ ·) (Category.comp_id _))

/-- The map to the tower of tangles is a weak equivalence at a multi-index when the map to the
tower of restrictions and restriction along tangles to bordisms are. -/
theorem isWeakEquivalence_toTowerLimit_app
    (hd : IsWeakEquivalence (HigherCat.Bridge.toDeloopTower C (bordSource K)))
    (hβ : IsWeakEquivalence
      (coherentNat.postcomp (𝟙_ (ℕᵒᵖ ⥤ SSet.{0})) (tangleComparison C K))) :
    IsWeakEquivalence ((Tang.toTowerLimit k C).app K) := by
  rw [toTowerLimit_app_eq]
  exact hd.comp hβ

end HigherTangle.Bridge
