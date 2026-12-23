import Canon.Bridge.Proofs.HigherCat.Spaces
import Canon.HigherCat.DwyerKan.Witnesses.FullyFaithfulComplete
import Canon.HigherFusion.Condensation.Proofs.Fibration.UnderlyingComplete
import Canon.HigherFusion.Condensation.Proofs.Locality.CollapsedProduct
import Canon.HigherFusion.Condensation.Proofs.Locality.SourceConstant
import Canon.HigherFusion.Condensation.Proofs.Locality.SplitTransport
import Canon.HigherFusion.Condensation.Proofs.Locality.SuspendedCell
import Canon.HigherFusion.Condensation.Proofs.Locality.Suspension
import Canon.Lemmas.HigherFusion.Condensation.FreeModels

/-!
# Testing maps on suspensions of higher categories

Let two families over the first index of uple Segal spaces with complete lines satisfy the Segal
condition along the first index and be constant at the vertex of the first index. A map between
them which is a weak equivalence on the objects and on the maps out of suspensions of complete
higher categories is one on the maps out of every family constant above its vanishing entries:
their underlying families agree levelwise, the level `(1, v)` consisting of the maps out of the
suspension of the representable of `v`.

## Main definitions and results

* `HigherFusion.Condensation.IsFirstSegalFamily`
* `HigherFusion.Condensation.isWeakEquivalence_postcomp_of_suspension_tests`
-/

open CategoryTheory Simplicial Opposite Limits
open HigherCat HigherCat.NUpleSimplicialSpace
open Canon (mapSpace)
open Canon.MultiSimplicialSpace (Hom)
open Canon.vertexProducts (IsConstantAbove)

universe u

namespace HigherFusion.Condensation

variable {n : ℕ}

/-- A family over the first index of uple Segal spaces with complete lines, Segal along the first
index and constant at its vertex. -/
structure IsFirstSegalFamily (X : SplitIndex n ⥤ SSet.{u}) : Prop where
  fibrant : Canon.IsInjectivelyFibrant X
  segal (a : SimplexCategoryᵒᵖ) :
    Canon.MultiSimplicialSpace.IsNUpleSegalSpace (Prod.sectR a _ ⋙ X)
  complete (a : SimplexCategoryᵒᵖ) (i : Fin n) (k : Fin n → SimplexCategory)
    (hk : ∀ l, i < l → k l = ⦋0⦌) : Canon.SimplicialSpace.IsCompleteSegalSpace
      (Canon.MultiSimplicialSpace.direction (Prod.sectR a _ ⋙ X) i k)
  lines (v : (Fin n → SimplexCategory)ᵒᵖ) :
    Canon.SimplicialSpace.IsSegalSpace (Prod.sectL SimplexCategoryᵒᵖ v ⋙ X)
  vertex (v : Fin n → SimplexCategory) :
    Canon.IsWeakEquivalence (X.map (Prod.mkHom (𝟙 (op ⦋0⦌)) (toZero v).op :
      ((op ⦋0⦌, op (zeroIndex n)) : SplitIndex n) ⟶ (op ⦋0⦌, op v)))

/-- Spaces of morphisms are complete when the levels at each first index are. -/
theorem isCompleteNFoldSegal_homSpace_of_curry {R : NUpleSimplicialSpace.{u} (n + 1)}
    (h : ∀ a, IsCompleteNFoldSegal (R.curry.obj a)) (kR : ∀ K, SSet.KanComplex (R.obj K))
    (x y : R.Obj) : IsCompleteNFoldSegal (R.homSpace x y) :=
  ⟨isNFoldSegal_hoPullbackFunctor _ _ (h _).1 (isNFoldSegal_tensor (h _).1 (h _).1)
      (isNFoldSegal_of_forall_isTerminal _ fun _ => ⟨SSet.stdSimplex.isTerminalObj₀⟩),
    fun k => kanComplex_homSpace_obj kR x y (op k),
    fun i => SatisfiesCSS.hoPullbackFunctor _ _ ((h _).2.2 i)
      (((h _).2.2 i).tensor ((h _).2.2 i)) (satisfiesCSS_const_point i)⟩

/-- A family over the first index as a space over all indices. -/
abbrev unsplit (X : SplitIndex n ⥤ SSet.{u}) : NUpleSimplicialSpace.{u} (n + 1) :=
  (splitEquivalence n).inverse ⋙ X

/-- Composition out of a corepresentable is evaluation. -/
theorem isWeakEquivalence_postcomp_uliftCorep_iff {J : Type} [SmallCategory J]
    {Y Y' : J ⥤ SSet.{u}} (j : J) (g : Y ⟶ Y') :
    Canon.IsWeakEquivalence (mapSpace.postcomp (mapSpace.uliftCorep j) g) ↔
      Canon.IsWeakEquivalence (g.app j) := by
  refine (Canon.IsWeakEquivalence.comp_iff_left (f := mapSpace.postcomp _ g)
    (Canon.IsWeakEquivalence.of_isIso (mapSpace.evalUliftCorep j Y').hom)).symm.trans ?_
  rw [mapSpace.postcomp_evalUliftCorep]
  exact Canon.IsWeakEquivalence.comp_iff_right
    (Canon.IsWeakEquivalence.of_isIso (mapSpace.evalUliftCorep j Y).hom)

/-- The two forms of the diagram represented by a multi-index. -/
def corepIso (k : Fin (n + 1) → SimplexCategory) :
    mapSpace.uliftCorep.{u} (op k) ≅ representable.{u} k :=
  NatIso.ofComponents fun m => (Functor.const SimplexCategoryᵒᵖ).mapIso (Equiv.toIso
    { toFun := fun f => ULift.up f.down.unop
      invFun := fun f => ULift.up f.down.op
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl })

variable {X X' : SplitIndex n ⥤ SSet.{u}}

/-- The values at the vertex form a fold Segal space. -/
theorem IsFirstSegalFamily.isNFold_vertex (hX : IsFirstSegalFamily X) :
    Canon.MultiSimplicialSpace.IsNFoldSegalSpace (Prod.sectR (op ⦋0⦌) _ ⋙ X) := by
  refine ⟨hX.segal _, fun i v _ => ?_⟩
  let Y : (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{u} := Prod.sectR (op ⦋0⦌) _ ⋙ X
  let z := Canon.MultiSimplicialSpace.zeroAbove i v
  have e : Y.map (toZero z).op ≫ Y.map (Canon.MultiSimplicialSpace.toZeroAbove i v).op =
      Y.map (toZero v).op := by
    rw [← Y.map_comp, ← op_comp]
    exact congrArg (fun t => Y.map t.op) (hom_zeroIndex_ext _ _)
  refine (Canon.IsWeakEquivalence.comp_iff_right (hX.vertex z)).1 ?_
  change Canon.IsWeakEquivalence (Y.map (toZero z).op ≫ Y.map _)
  rw [e]
  exact hX.vertex v

/-- The underlying family of fold Segal spaces: it is complete at each first index, Segal along
the first index, constant at the vertex and universal. -/
theorem IsFirstSegalFamily.exists_underlying (hX : IsFirstSegalFamily X) :
    ∃ (U : SplitIndex n ⥤ SSet.{u}) (η : U ⟶ X), Canon.IsInjectivelyFibrant U ∧
      (∀ i, IsConstantAbove U i) ∧
      (∀ a, Canon.MultiSimplicialSpace.IsCompleteNFoldSegalSpace (Prod.sectR a _ ⋙ U)) ∧
      (∀ v, Canon.SimplicialSpace.IsSegalSpace (Prod.sectL SimplexCategoryᵒᵖ v ⋙ U)) ∧
      (∀ v, Canon.IsWeakEquivalence (U.map (Prod.mkHom (𝟙 (op ⦋0⦌)) (toZero v).op :
        ((op ⦋0⦌, op (zeroIndex n)) : SplitIndex n) ⟶ (op ⦋0⦌, op v)))) ∧
      ∀ W, (∀ i, IsConstantAbove W i) → Canon.IsWeakEquivalence (mapSpace.postcomp W η) := by
  obtain ⟨U, η, hU, hund, hl, -, huniv⟩ :=
    Canon.vertexProducts.exists_underlying hX.fibrant hX.segal
  refine ⟨U, η, hU, fun i k => (hund k.obj.1).isNFold.essentiallyConstant i k.obj.2.unop k.2,
    fun a => isCompleteNFoldSegalSpace_of_isUnderlyingNFold (hund a) (hX.segal a) (hX.complete a),
    fun v => hl (𝟭 _) hX.lines v, fun v => ?_, huniv⟩
  let Y : (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{u} := Prod.sectR (op ⦋0⦌) _ ⋙ X
  have h₀ := hund (op ⦋0⦌)
  obtain ⟨g, hg⟩ := exists_levelwise_of_universal h₀.fibrant_target h₀.fibrant_source
    h₀.fibrant_target (η' := 𝟙 Y) (h₀.universal _ h₀.isNFold)
    (h₀.universal _ hX.isNFold_vertex)
    (mapSpace.postcomp_id _ Y ▸ Canon.IsWeakEquivalence.id _)
    (mapSpace.postcomp_id _ Y ▸ Canon.IsWeakEquivalence.id _)
  refine (Canon.IsWeakEquivalence.comp_iff_right (hg (op (zeroIndex n)))).1 ?_
  change Canon.IsWeakEquivalence (g.app _ ≫ (Prod.sectR (op ⦋0⦌) _ ⋙ U).map (toZero v).op)
  rw [← g.naturality]
  exact (hX.vertex v).comp (hg (op v))

section Underlying

variable {U U' : SplitIndex n ⥤ SSet.{u}}

/-- Into a family with complete values at each first index and constant at the vertex, the maps
out of the suspension of a higher category free on a representable are the simplices of the
level one over it. -/
theorem isWeakEquivalence_precomp_suspended_free (hU : Canon.IsInjectivelyFibrant U)
    (hUc : ∀ a, Canon.MultiSimplicialSpace.IsCompleteNFoldSegalSpace (Prod.sectR a _ ⋙ U))
    (hU0 : ∀ v, Canon.IsWeakEquivalence (U.map (Prod.mkHom (𝟙 (op ⦋0⦌)) (toZero v).op :
      ((op ⦋0⦌, op (zeroIndex n)) : SplitIndex n) ⟶ (op ⦋0⦌, op v))))
    {v : Fin n → SimplexCategory} {C : NUpleSimplicialSpace.{u} n}
    {i : representable.{u} v ⟶ C} (hi : IsFreeOn i) :
    IsWeakEquivalence
      (mapSpace.precomp (suspendedCell v ≫ suspension.map i) (unsplit U)) := by
  have hR : Canon.IsInjectivelyFibrant (unsplit U) :=
    hU.comp_equivalence (splitEquivalence n).symm
  have hcurry : ∀ a, IsCompleteNFoldSegal ((unsplit U).curry.obj a) := fun a =>
    Bridge.isCompleteNFoldSegal_of_canon (hUc a)
  have hz : ∀ K : Fin (n + 1) → SimplexCategory, K 0 = ⦋0⦌ →
      IsWeakEquivalence ((unsplit U).map (toZero K).op) := fun K hK => by
    suffices ∀ (a : SimplexCategory) (w : Fin n → SimplexCategory)
        (f : ((op ⦋0⦌, op (zeroIndex n)) : SplitIndex n) ⟶ (op a, op w)), a = ⦋0⦌ →
        Canon.IsWeakEquivalence (U.map f) from
      (Bridge.isWeakEquivalence_iff _).1 (this (K 0) (restIndex K)
        ((splitEquivalence n).inverse.map (toZero K).op) hK)
    rintro a w f rfl
    obtain rfl : f = Prod.mkHom (𝟙 (op ⦋0⦌)) (toZero w).op :=
      Prod.ext (Quiver.Hom.unop_inj toVertex_ext) (Quiver.Hom.unop_inj (hom_zeroIndex_ext _ _))
    exact hU0 w
  rw [mapSpace.precomp_comp]
  refine IsWeakEquivalence.comp
    (isWeakEquivalence_mapSpace_precomp_suspension_map i hR fun a b => ?_)
    (isWeakEquivalence_precomp_suspendedCell v hR ?_)
  · have hH := Canon.MultiSimplicialSpace.isInjectivelyFibrant_hom a b hR
    exact (isWeakEquivalence_coherentNat_precomp_iff _ hH).1 (hi.2 _
      ((isCompleteNFoldSegal_iff_of_levelwise (homTo (unsplit U) a b) hH.kanComplex_obj
        (kanComplex_homSpace_obj hR.kanComplex_obj a b) (isWeakEquivalence_homTo hR a b)).2
          (isCompleteNFoldSegal_homSpace_of_curry hcurry hR.kanComplex_obj a b)))
  · let k := arrowIndex v
    refine IsWeakEquivalence.of_comp_left
      (hz _ (pointIndex_apply k 0)) ?_
    rw [← (unsplit U).map_comp, ← op_comp]
    exact (congrArg (fun t => IsWeakEquivalence ((unsplit U).map t.op))
      (hom_zeroIndex_ext _ _)).mp (hz _ (faceIndex_zero k))

end Underlying

/-- **Suspension tests.** A map of families as above which is a weak equivalence on the objects
and on maps out of the suspensions of complete higher categories is one on maps out of every
family constant above its vanishing entries. -/
theorem isWeakEquivalence_postcomp_of_suspension_tests {X X' : SplitIndex n ⥤ SSet.{u}}
    (hX : IsFirstSegalFamily X) (hX' : IsFirstSegalFamily X') (r : X' ⟶ X)
    (hr0 : Canon.IsWeakEquivalence (r.app (op ⦋0⦌, op (zeroIndex n))))
    (hr : ∀ C : NUpleSimplicialSpace.{u} n, IsCompleteNFoldSegal C →
      Canon.IsWeakEquivalence (mapSpace.postcomp ((splitSuspension n).obj C) r))
    {W : SplitIndex n ⥤ SSet.{u}} (hW : ∀ i, IsConstantAbove W i) :
    Canon.IsWeakEquivalence (mapSpace.postcomp W r) := by
  obtain ⟨U, η, hU, -, hUc, hUl, hU0, huniv⟩ := hX.exists_underlying
  obtain ⟨U', η', hU', hU'a, hU'c, hU'l, hU'0, huniv'⟩ := hX'.exists_underlying
  obtain ⟨c, hc⟩ := (huniv U' hU'a).bijective_mapπ₀.2 (SSet.π₀.mk (mapSpace.ofHom (η' ≫ r)))
  obtain ⟨c, rfl⟩ := c.mk_surjective
  obtain ⟨g, rfl⟩ := mapSpace.ofHom_surjective c
  rw [SSet.mapπ₀_mk, mapSpace.postcomp_ofHom] at hc
  have hh : ∀ V : SplitIndex n ⥤ SSet.{u},
      Canon.IsHomotopic (mapSpace.postcomp V (g ≫ η)) (mapSpace.postcomp V (η' ≫ r)) :=
    fun V => mapSpace.isHomotopic_postcomp_of_π₀_eq hX.fibrant hc
  have key : ∀ V, (∀ i, IsConstantAbove V i) →
      (Canon.IsWeakEquivalence (mapSpace.postcomp V g) ↔
        Canon.IsWeakEquivalence (mapSpace.postcomp V r)) := fun V hV => by
    rw [← Canon.IsWeakEquivalence.comp_iff_left (huniv V hV), ← mapSpace.postcomp_comp,
      ← Canon.IsWeakEquivalence.comp_iff_right (huniv' V hV), ← mapSpace.postcomp_comp]
    exact ⟨fun h => h.congr_isHomotopic (hh V), fun h => h.congr_isHomotopic (hh V).symm⟩
  have g0 : ∀ v, Canon.IsWeakEquivalence (g.app (op ⦋0⦌, op v)) := fun v => by
    have hz : Canon.IsWeakEquivalence (g.app (op ⦋0⦌, op (zeroIndex n))) := by
      have hV : ∀ i, IsConstantAbove
          (mapSpace.uliftCorep.{u} ((op ⦋0⦌, op (zeroIndex n)) : SplitIndex n)) i :=
        fun _ => isConstantAbove_uliftCorep fun _ _ => rfl
      exact (isWeakEquivalence_postcomp_uliftCorep_iff _ g).1
        ((key _ hV).2 ((isWeakEquivalence_postcomp_uliftCorep_iff _ r).2 hr0))
    refine (Canon.IsWeakEquivalence.comp_iff_right (hU'0 v)).1 ?_
    rw [g.naturality]
    exact hz.comp (hU0 v)
  have g1 : ∀ v, Canon.IsWeakEquivalence (g.app (op ⦋1⦌, op v)) := fun v => by
    obtain ⟨C, i, hi⟩ := exists_isFreeOn (representable.{u} v)
    let e := splitEquivalence n
    have h₁ : Canon.IsWeakEquivalence
        (mapSpace.postcomp (suspension.obj C) (Functor.whiskerLeft e.inverse g)) :=
      (isWeakEquivalence_postcomp_inverse_iff e (suspension.obj C) g).2
        ((key _ (isConstantAbove_splitSuspension hi.1.1)).2 (hr C hi.1))
    let a := (corepIso.{u} (arrowIndex v)).hom
    have hp : ∀ {Z : SplitIndex n ⥤ SSet.{u}}, IsWeakEquivalence
        (mapSpace.precomp (suspendedCell v ≫ suspension.map i) (unsplit Z)) →
        Canon.IsWeakEquivalence
          (mapSpace.precomp (a ≫ suspendedCell v ≫ suspension.map i) (unsplit Z)) := fun {Z} h => by
      have := isIso_precomp a (unsplit Z)
      rw [mapSpace.precomp_comp]
      exact ((Bridge.isWeakEquivalence_iff _).2 h).comp (Canon.IsWeakEquivalence.of_isIso _)
    have h₂ : Canon.IsWeakEquivalence (mapSpace.postcomp
        (mapSpace.uliftCorep.{u} (op (arrowIndex v))) (Functor.whiskerLeft e.inverse g)) := by
      refine (Canon.IsWeakEquivalence.comp_iff_right
        (hp (isWeakEquivalence_precomp_suspended_free hU' hU'c hU'0 hi))).1 ?_
      rw [show mapSpace.precomp (a ≫ suspendedCell v ≫ suspension.map i) (unsplit U') ≫
          mapSpace.postcomp _ (Functor.whiskerLeft e.inverse g) =
          mapSpace.postcomp _ (Functor.whiskerLeft e.inverse g) ≫
          mapSpace.precomp (a ≫ suspendedCell v ≫ suspension.map i) (unsplit U) from
        SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ =>
          NatTrans.ext (funext fun _ => Category.assoc _ _ _)]
      exact h₁.comp (hp (isWeakEquivalence_precomp_suspended_free hU hUc hU0 hi))
    exact (isWeakEquivalence_postcomp_uliftCorep_iff (op (arrowIndex v))
      (Functor.whiskerLeft e.inverse g)).1 h₂
  have hg : Canon.IsLevelwiseWeakEquivalence g := fun ⟨⟨a⟩, ⟨v⟩⟩ => by
    let L := Prod.sectL SimplexCategoryᵒᵖ (op v)
    have := isWeakEquivalence_app_of_isSegalSpace (Bridge.isSegalSpace_of_canon (hU'l (op v)))
      (Bridge.isSegalSpace_of_canon (hUl (op v))) (Functor.whiskerLeft L g)
      ((Bridge.isWeakEquivalence_iff _).1 (g0 v)) ((Bridge.isWeakEquivalence_iff _).1 (g1 v))
      a.len
    exact (Bridge.isWeakEquivalence_iff _).2 this
  exact (key W hW).1 (mapSpace.isWeakEquivalence_postcomp_of_levelwise hg hU' hU W)

end HigherFusion.Condensation
