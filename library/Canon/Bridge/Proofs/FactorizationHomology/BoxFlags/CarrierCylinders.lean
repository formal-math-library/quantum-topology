import Canon.Bridge.Proofs.FactorizationHomology.BoxFlags.CarrierHoms
import Canon.Bridge.Proofs.FactorizationHomology.BoxFlags.Models
import Canon.Bridge.Proofs.FactorizationHomology.BoxFlags.Theta
import Canon.Bridge.Proofs.InfinityCat.CoherentNerveHom.Comparison
import Canon.Bridge.Proofs.InfinityCat.CoherentNerveHom.Spine

/-!
# Carriers of the cubes along the edges of the simplex

Over an edge between consecutive vertices of `Δ[k]` the carriers of the cubes of a chain are read
in little cubes by the cylinder of their morphisms at that step, and over a vertex by the vertex of
the pointed set there.

## Main results

* `FactorizationHomology.ChainLevels.spineEdge_carrierEval`
* `FactorizationHomology.ChainLevels.atVertex_carrierEval`
-/

open CategoryTheory SSet Simplicial Opposite MonoidalCategory MonoidalClosed InfinityCat
open CategoryTheory.SimplicialNerve.HornFilling (pt chain_mono le_of_mem)
open CartesianMonoidalCategory (fst snd lift)

noncomputable section

namespace FactorizationHomology.ChainLevels

variable {n k : ℕ}

variable (n) in
/-- The vertices of little cubes of a chain of pointed sets. -/
abbrev verts (x : ComposableArrows FinPtd.{0} k) (r : Fin (k + 1)) :
    (LittleCubesOperad n) _⦋0⦌ :=
  LittleCubesOperad.vertex n (x.obj r).card

variable (n) in
/-- Evaluation of the carriers of the cubes at the simplices of `Δ[k]`. -/
abbrev carrierEval (x : ComposableArrows FinPtd.{0} k) :
    (Δ[k] : SSet.{0}) ⊗ TopCat.toSSet.obj ((chainForest x).carrierSpace n) ⟶ LittleCubesOperad n :=
  (Δ[k] : SSet.{0}) ◁ (chainForest x).ofCarriers n ≫ cellEval n x

variable {x : ComposableArrows FinPtd.{0} k}

/-- The morphism of a carrier at a step. -/
def stepAt (r : Fin k) :
    C((chainForest x).carrierSpace n, CubeFam.Hom n (x.obj r.castSucc).card (x.obj r.succ).card) :=
  ⟨fun A => (steps A).1 r,
    (continuous_apply r).comp (continuous_subtype_val.comp steps.continuous)⟩

variable (n x) in
/-- The simplices of morphisms of carriers at a step, in the space of maps. -/
def stepToHom (r : Fin k) : TopCat.toSSet.obj ((chainForest x).carrierSpace n) ⟶
    coneSlice.homSpace (C := CubeFam n) (verts n x r.castSucc) (verts n x r.succ) where
  app l := ↾fun s => ULift.up ((TopCat.toSSet.map (TopCat.ofHom (stepAt r))).app l s)
  naturality _ _ _ := rfl

/-- Simplices of morphisms between equal objects with equal points are equal. -/
theorem heq_of_forall_heq {a b a' b' : CubeFam n} (ea : a = a') (eb : b = b')
    {L : SimplexCategoryᵒᵖ} {f : (SimplicialCategory.sHom a b).obj L}
    {f' : (SimplicialCategory.sHom a' b').obj L}
    (h : ∀ u, TopCat.toSSetObjEquiv (TopCat.of (a ⟶ b)) L f u ≍
      TopCat.toSSetObjEquiv (TopCat.of (a' ⟶ b')) L f' u) : f ≍ f' := by
  subst ea eb
  exact heq_of_eq ((TopCat.toSSetObjEquiv (TopCat.of (a ⟶ b)) L).injective
    (ContinuousMap.ext fun u => eq_of_heq (h u)))

/-- Crossings between equal levels and tuples with equal assignments at the levels crossed are
equal. -/
theorem crossHom_heq {A A' : ChainIndex x → BoxMap n} {z z' w w' : ChainIndex x → RnBox n}
    {a b a' b' : Fin (k + 1)} (ea : a = a') (eb : b = b') (ez : z = w) (ez' : z' = w')
    {hA : (chainForest x).Carries z A} {hA' : (chainForest x).Carries w A'} {hz : z ≤ z'}
    {hw : w ≤ w'} {h : a ≤ b} {h' : a' ≤ b'}
    (heq : ∀ s : ChainIndex x, a' ≤ s.1 → s.1 < b' → A s = A' s) :
    crossHom hA hz h ≍ crossHom hA' hw h' := by
  subst ea eb ez ez'
  exact heq_of_eq (crossHom_congr hA hA' hz h heq)

namespace Crossing

variable {l : ℕ} (S : Crossing n x l)

/-- Between vertices with one level and tuple the simplex takes the identity. -/
theorem value_heq_sId {a b : Fin (l + 1)} (hl : S.level a = S.level b)
    (hz : S.tuple a = S.tuple b) {L : SimplexCategoryᵒᵖ}
    (s : (CoherentNerve.Chains (⟨a⟩ : ULift.{0} (Fin (l + 1))) ⟨b⟩).obj L) :
    S.simplexApp ⟨a⟩ ⟨b⟩ L s ≍
      CoherentNerve.sId (C := CubeFam n) (x.obj (S.level a)).card L := by
  refine heq_of_forall_heq rfl (congrArg (fun r => (x.obj r).card) hl).symm fun u => ?_
  refine (heq_of_eq (S.toSSetObjEquiv_simplexApp _ _ s u)).trans
    (HEq.trans ?_ (heq_of_eq ((congrArg (fun f => TopCat.toSSetObjEquiv _ L f u)
      (CoherentNerve.constSimplex_id (C := CubeFam n) (x.obj (S.level a)).card L).symm).trans
        (CubeFam.toSSetObjEquiv_constSimplex _ L u))).symm)
  refine HEq.trans (crossHom_heq (A' := S.mixed (S.crossTimes s) u)
    (hA' := S.carries_mixed _ u a) (hw := le_rfl) (h' := le_rfl) rfl hl.symm rfl hz.symm
    fun _ _ _ => rfl) (heq_of_eq ?_)
  exact crossHom_self _ _ _

end Crossing

theorem mkOfSucc_zero (r : Fin k) : (SimplexCategory.mkOfSucc r).toOrderHom 0 = r.castSucc := rfl

theorem mkOfSucc_one (r : Fin k) : (SimplexCategory.mkOfSucc r).toOrderHom 1 = r.succ := rfl

namespace Crossing

variable {m : SimplexCategoryᵒᵖ} (S : Crossing n x m.unop.len)

theorem zero_or_one (i : Fin 2) : i = 0 ∨ i = 1 := by
  revert i
  decide

/-- A crossing of the cubes along a step is the cylinder of the morphisms at the step. -/
theorem toSimplex_eq_homCylinder (r : Fin k) (t : (Δ[1] : SSet.{0}).obj m)
    (s : (TopCat.toSSet.obj ((chainForest x).carrierSpace n)).obj m)
    (hlev : ∀ a, S.level a = (SimplexCategory.mkOfSucc r).toOrderHom
      ((stdSimplex.objEquiv t).toOrderHom a))
    (hz : ∀ a, S.tuple a = BoxForest.cubes)
    (hA : ∀ u, S.assign u =
      (TopCat.toSSetObjEquiv ((chainForest x).carrierSpace n) m s u).1) :
    S.toSimplex = (coneSlice.homCylinder (C := CubeFam n) (verts n x r.castSucc)
      (verts n x r.succ)).app m (t, (stepToHom n x r).app m s) := by
  have hobj : ∀ a, S.obj ⟨a⟩ = coneSlice.ends (C := CubeFam n) (x.obj r.castSucc).card
      (x.obj r.succ).card ((stdSimplex.objEquiv t).toOrderHom a) := fun a => by
    refine (congrArg (fun q => (x.obj q).card) (hlev a)).trans ?_
    rcases zero_or_one ((stdSimplex.objEquiv t).toOrderHom a) with h | h <;> rw [h] <;> rfl
  refine coneSlice.simplex_ext (C := CubeFam n) (fun a => (hobj a).trans
    (coneSlice.homCylinder_obj (C := CubeFam n) (x := verts n x r.castSucc)
      (y := verts n x r.succ) t ((stepToHom n x r).app m s) a).symm) fun a b L p => ?_
  show S.simplexApp ⟨a⟩ ⟨b⟩ L p ≍ _
  by_cases h : (stdSimplex.objEquiv t).toOrderHom a = (stdSimplex.objEquiv t).toOrderHom b
  · refine HEq.trans ?_ (coneSlice.value_homCylinder_of_eq t ((stepToHom n x r).app m s) h p).symm
    exact (S.value_heq_sId (by rw [hlev, hlev, h]) (by rw [hz, hz]) p).trans
      (coneSlice.sId_heq (hobj a))
  · have hab := ((stdSimplex.objEquiv t).toOrderHom.monotone (Crossing.le_of_chain p)).lt_of_ne h
    have ha : (stdSimplex.objEquiv t).toOrderHom a = 0 := (zero_or_one _).resolve_right fun e =>
      absurd (e ▸ hab : 1 < (stdSimplex.objEquiv t).toOrderHom b)
        (not_lt.2 (Fin.le_last (n := 1) _))
    have hb : (stdSimplex.objEquiv t).toOrderHom b = 1 := (zero_or_one _).resolve_left fun e =>
      absurd (e ▸ hab) (Fin.not_lt_zero _)
    have hle : ∀ c, S.level c ≤ r.castSucc ↔ (stdSimplex.objEquiv t).toOrderHom c = 0 := fun c => by
      rw [hlev]
      rcases zero_or_one ((stdSimplex.objEquiv t).toOrderHom c) with e | e <;> rw [e]
      · simp [mkOfSucc_zero]
      · exact ⟨fun hc => absurd hc (Fin.castSucc_lt_succ).not_ge,
          fun e => absurd e (by decide)⟩
    have hmem : ∀ i, (⟨S.lastBelow (p.obj i).I r.castSucc⟩ : ULift _) ∈ (p.obj i).I ∧
        S.level (S.lastBelow (p.obj i).I r.castSucc) ≤ r.castSucc := fun i =>
      S.lastBelow_mem (p.obj i).left ((hle a).2 ha)
    let g : L.unop ⟶ m.unop := SimplexCategory.Hom.mk
      ⟨fun i => S.lastBelow (p.obj i).I r.castSucc, fun i j hij =>
        S.le_lastBelow (chain_mono p hij (hmem i).1) (hmem i).2⟩
    refine HEq.trans ?_ (coneSlice.value_homCylinder_cross t ((stepToHom n x r).app m s) ha hb p g
      (fun i => ⟨(hmem i).1, (hle _).1 (hmem i).2⟩)
      fun i c hc hc' => S.le_lastBelow hc ((hle c).2 hc')).symm
    have ea : S.level a = r.castSucc := by rw [hlev, ha]; rfl
    have eb : S.level b = r.succ := by rw [hlev, hb]; rfl
    refine heq_of_forall_heq (congrArg (fun q => (x.obj q).card) ea)
      (congrArg (fun q => (x.obj q).card) eb) fun u => ?_
    refine (heq_of_eq (S.toSSetObjEquiv_simplexApp _ _ p u)).trans ?_
    refine crossHom_heq ea eb (hz a) (hz b) fun q hq hq' => ?_
    have e : q.1 = r.castSucc := le_antisymm (Fin.le_castSucc_iff.2 hq') hq
    show S.assign (stdSimplex.map (S.crossTimes p q.1) u) q = _
    rw [e, hA]
    rfl

/-- The values of a degenerate vertex are identities. -/
theorem value_const_vertex (v : (LittleCubesOperad n) _⦋0⦌) {a b : Fin (m.unop.len + 1)}
    {L : SimplexCategoryᵒᵖ} (p : SimplicialNerve.HornFilling.Chain.{0} a b L) :
    coneSlice.value (C := CubeFam n)
        ((SimplicialNerve (CubeFam n)).map (SimplexCategory.const m.unop ⦋0⦌ 0).op v) p ≍
      CoherentNerve.sId (C := CubeFam n) (coneSlice.point v) L :=
  heq_of_eq (coneSlice.value_self (C := CubeFam n) (m := op ⦋0⦌) v (a := (0 : Fin 1))
    (CoherentNerve.Chains.push (SimplexCategory.const m.unop ⦋0⦌ 0).toOrderHom.uliftMap p))

/-- A crossing of the cubes at one level is degenerate. -/
theorem toSimplex_eq_const (r : Fin (k + 1)) (hlev : ∀ a, S.level a = r)
    (hz : ∀ a, S.tuple a = BoxForest.cubes) :
    S.toSimplex =
      (SimplicialNerve (CubeFam n)).map (SimplexCategory.const m.unop ⦋0⦌ 0).op (verts n x r) := by
  refine coneSlice.simplex_ext (C := CubeFam n)
    (fun a => congrArg (fun q => (x.obj q).card) (hlev a)) fun a b L p => ?_
  show S.simplexApp ⟨a⟩ ⟨b⟩ L p ≍ _
  refine (S.value_heq_sId (by rw [hlev, hlev]) (by rw [hz, hz]) p).trans ?_
  exact (coneSlice.sId_heq (C := CubeFam n) (congrArg (fun q => (x.obj q).card) (hlev a))).trans
    (value_const_vertex (verts n x r) p).symm

end Crossing

/-- **Carriers on the edges of the simplex.** Over the edge of a step the carriers of the cubes
are read by the cylinder of their morphisms at the step. -/
theorem spineEdge_carrierEval (r : Fin k) :
    spineEdge r ▷ _ ≫ carrierEval n x =
      (Δ[1] : SSet.{0}) ◁ stepToHom n x r ≫
        coneSlice.homCylinder (C := CubeFam n) (verts n x r.castSucc) (verts n x r.succ) :=
  SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun z =>
    Crossing.toSimplex_eq_homCylinder
      (cellCrossing n x ((spineEdge r).app m z.1) (((chainForest x).ofCarriers n).app m z.2))
      r z.1 z.2 (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

/-- **Carriers at the vertices of the simplex.** At a vertex the carriers of the cubes are read as
the vertex of the pointed set there. -/
theorem atVertex_carrierEval (r : Fin (k + 1)) :
    atVertex r ≫ carrierEval n x = SSet.const (verts n x r) :=
  SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun s =>
    Crossing.toSimplex_eq_const
      (cellCrossing n x
        ((SSet.const (stdSimplex.obj₀Equiv.symm r) :
          TopCat.toSSet.obj ((chainForest x).carrierSpace n) ⟶ (Δ[k] : SSet.{0})).app m s)
        (((chainForest x).ofCarriers n).app m s))
      r (fun _ => rfl) (fun _ => rfl)

end FactorizationHomology.ChainLevels

end
