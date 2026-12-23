import Canon.Bridge.Proofs.FactorizationHomology.BoxFlags.ChainForest
import Canon.Bridge.Proofs.FactorizationHomology.BoxFlags.CubeCarriers

/-!
# Carriers of the cubes are morphisms of little cubes

An assignment of maps that carries the cubes on the forest of a chain of maps of pointed sets
amounts to a morphism of little cubes over every map of the chain, and a free map at every index
without a parent.  So the carriers of the cubes are homotopy equivalent to the families of
morphisms over the maps of the chain.

## Main definitions

* `FactorizationHomology.ChainLevels.steps`: the morphism at every step of a carrier.
* `FactorizationHomology.ChainLevels.stepsOver`: the families of morphisms over the chain.

## Main results

* `FactorizationHomology.ChainLevels.exists_homotopyEquiv_steps`
-/

open CategoryTheory Set Topology InfinityCat
open scoped unitInterval

noncomputable section

namespace FactorizationHomology

variable {n k : ℕ}

namespace BoxMap

theorem lerp_self (g : BoxMap n) (s : I) : lerp g g s = g := by
  ext i <;> simp only [lerp, scale_mk, shift_mk] <;> ring

theorem ofBox_cube : ofBox (cube n) = 1 :=
  ext rfl rfl

/-- A rectilinear embedding of the cube as a map. -/
def ofRectEmb (c : RectEmb n) : BoxMap n :=
  mk c.scale c.shift c.scale_pos

theorem onBox_ofRectEmb (c : RectEmb n) : (ofRectEmb c).onBox (cube n) = RnBox.ofRectEmb c :=
  onBox_cube (RnBox.ofRectEmb c)

theorem ofRectEmb_le_cube (c : RectEmb n) : RnBox.ofRectEmb c ≤ cube n := fun i => by
  obtain ⟨h₁, h₂⟩ := c.shift_bounds i
  simp only [lo_cube, hi_cube]
  exact ⟨h₁, h₂⟩

theorem continuous_ofRectEmb : Continuous (ofRectEmb (n := n)) :=
  continuous_of_coeff (continuous_fst.comp continuous_subtype_val)
    (continuous_snd.comp continuous_subtype_val)

/-- The map of a slot. -/
def ofSlot {b : ℕ} (s : CubeFam.Slot n b) : BoxMap n :=
  Sum.elim (fun _ => 1) (fun s => ofRectEmb s.2) s

theorem continuous_ofSlot {b : ℕ} : Continuous (ofSlot (n := n) (b := b)) :=
  continuous_sum_dom.2 ⟨continuous_const, continuous_sigma fun _ => continuous_ofRectEmb⟩

end BoxMap

namespace ChainLevels

variable (n) (x : ComposableArrows FinPtd.{0} k)

/-- The families of morphisms of little cubes along a chain. -/
abbrev stepHoms : Type :=
  ∀ r : Fin k, CubeFam.Hom n (x.obj r.castSucc).card (x.obj r.succ).card

/-- The families of morphisms of little cubes over the maps of a chain. -/
abbrev stepsOver : Type :=
  {h : stepHoms n x // ∀ r : Fin k,
    CubeFam.Hom.index (h r) = chainMap x (Fin.castSucc_le_succ r)}

variable {n x}

theorem exists_step {p q : ChainIndex x} (h : (chainForest x).parent p = some q) :
    ∃ (r : Fin k) (a : Fin (x.obj r.castSucc).card) (b : Fin (x.obj r.succ).card),
      p = ⟨r.castSucc, a⟩ ∧ q = ⟨r.succ, b⟩ ∧
        chainMap x (Fin.castSucc_le_succ r) a = some b := by
  obtain ⟨⟨i, hi⟩, a⟩ := p
  obtain ⟨⟨j, hj⟩, b⟩ := q
  obtain ⟨hq, hle, hab⟩ := chainParent_eq_some x h
  simp only at hq
  subst hq
  exact ⟨⟨i, by omega⟩, a, b, rfl, rfl, hab⟩

theorem parent_step {r : Fin k} {a : Fin (x.obj r.castSucc).card} {b : Fin (x.obj r.succ).card}
    (h : chainMap x (Fin.castSucc_le_succ r) a = some b) :
    (chainForest x).parent ⟨r.castSucc, a⟩ = some ⟨r.succ, b⟩ :=
  chainParent_of_map x (p := ⟨r.castSucc, a⟩) (q := ⟨r.succ, b⟩) rfl _ h

/-- The morphisms at the steps of a carrier of the cubes. -/
def steps : C((chainForest x).carrierSpace n, stepsOver n x) :=
  ⟨fun A => ⟨fun r => crossHom A.2 le_rfl (Fin.castSucc_le_succ r),
    fun _ => index_crossHom _ _ _⟩,
    (continuous_pi fun _ =>
      continuous_crossHom continuous_subtype_val (fun A => A.2) le_rfl _).subtype_mk _⟩

/-- The maps of a family of morphisms, the identity at the last level. -/
def ofSteps (h : stepHoms n x) (p : ChainIndex x) : BoxMap n :=
  if hp : p.1.val < k then BoxMap.ofSlot ((h ⟨p.1, hp⟩).1 p.2) else 1

theorem ofSteps_castSucc (h : stepHoms n x) (r : Fin k) (a : Fin (x.obj r.castSucc).card) :
    ofSteps h ⟨r.castSucc, a⟩ = BoxMap.ofSlot ((h r).1 a) :=
  dif_pos r.2

theorem continuous_ofSteps : Continuous (ofSteps (n := n) (x := x)) := by
  refine continuous_pi fun p => ?_
  unfold ofSteps
  split_ifs with hp
  · exact BoxMap.continuous_ofSlot.comp ((continuous_apply p.2).comp
      (continuous_subtype_val.comp (continuous_apply _)))
  · exact continuous_const

theorem exists_slot (h : stepsOver n x) {p q : ChainIndex x}
    (hpq : (chainForest x).parent p = some q) :
    ∃ (r : Fin k) (a : Fin (x.obj r.castSucc).card) (b : Fin (x.obj r.succ).card) (c : RectEmb n),
      p = ⟨r.castSucc, a⟩ ∧ q = ⟨r.succ, b⟩ ∧ (h.1 r).1 a = Sum.inr ⟨b, c⟩ ∧
        ofSteps h.1 p = BoxMap.ofRectEmb c := by
  obtain ⟨r, a, b, rfl, rfl, hab⟩ := exists_step hpq
  have hi : ((h.1 r).1 a).index = some b := (congrFun (h.2 r) a).trans hab
  rcases hs : (h.1 r).1 a with u | ⟨b', c⟩
  · rw [hs] at hi
    exact absurd hi (by simp [CubeFam.Slot.index])
  · rw [hs] at hi
    obtain rfl : b' = b := Option.some_injective _ hi
    exact ⟨r, a, b', c, rfl, rfl, hs, by rw [ofSteps_castSucc, hs]; rfl⟩

/-- The maps of morphisms over a chain carry the cubes. -/
theorem carries_ofSteps (h : stepsOver n x) :
    (chainForest x).Carries BoxForest.cubes (ofSteps h.1) := by
  refine ⟨fun p q hpq => ?_, fun p p' hs hne => ?_⟩
  · obtain ⟨r, a, b, c, -, -, -, hc⟩ := exists_slot h hpq
    show (ofSteps h.1 p).onBox (BoxMap.cube n) ≤ BoxMap.cube n
    rw [hc, BoxMap.onBox_ofRectEmb]
    exact BoxMap.ofRectEmb_le_cube c
  · obtain ⟨q, hq, hq'⟩ := hs
    obtain ⟨r, a, b, c, rfl, rfl, hsl, hc⟩ := exists_slot h hq
    obtain ⟨r', a', b', c', rfl, e, hsl', hc'⟩ := exists_slot h hq'
    obtain rfl : r = r' := Fin.succ_injective _ (Sigma.mk.inj e).1
    obtain rfl : b = b' := eq_of_heq (Sigma.mk.inj e).2
    show Disjoint ((ofSteps h.1 _).onBox (BoxMap.cube n)).set
      ((ofSteps h.1 _).onBox (BoxMap.cube n)).set
    rw [hc, hc', BoxMap.onBox_ofRectEmb, BoxMap.onBox_ofRectEmb, RnBox.set_ofRectEmb,
      RnBox.set_ofRectEmb]
    exact (h.1 r).2 a a' b c c' (fun e => hne (e ▸ rfl)) hsl hsl'

/-- The carrier of morphisms over a chain. -/
def stepsCarrier : C(stepsOver n x, (chainForest x).carrierSpace n) :=
  ⟨fun h => ⟨ofSteps h.1, carries_ofSteps h⟩,
    (continuous_ofSteps.comp continuous_subtype_val).subtype_mk _⟩

/-- The map of a slot of the morphism at a step. -/
theorem ofRectEmb_emb_cross (A : (chainForest x).carrierSpace n) {r : Fin k}
    {a : Fin (x.obj r.castSucc).card} {b : Fin (x.obj r.succ).card}
    (hab : chainMap x (Fin.castSucc_le_succ r) a = some b) :
    BoxMap.ofRectEmb (RnBox.emb ((cross A.2 le_rfl (Fin.castSucc_le_succ r)).2.1 a b hab)) =
      A.1 ⟨r.castSucc, a⟩ := by
  refine (boxMap_emb_cross ((cross A.2 le_rfl (Fin.castSucc_le_succ r)).2.1 a b hab)).trans ?_
  show (BoxMap.ofBox (BoxMap.cube n))⁻¹ * _ * BoxMap.ofBox (BoxMap.cube n) = _
  rw [BoxMap.ofBox_cube, inv_one, one_mul, mul_one, BoxForest.relMap_parent _ _ (parent_step hab)]

/-- The carrier of the morphisms at the steps agrees at every index with a parent. -/
theorem ofSteps_steps (A : (chainForest x).carrierSpace n) {p q : ChainIndex x}
    (hpq : (chainForest x).parent p = some q) : ofSteps (steps A).1 p = A.1 p := by
  obtain ⟨r, a, b, rfl, -, hab⟩ := exists_step hpq
  rw [ofSteps_castSucc]
  show BoxMap.ofSlot (BoxTuple.slot (cross A.2 le_rfl (Fin.castSucc_le_succ r)) a) = _
  exact (congrArg BoxMap.ofSlot (BoxTuple.slot_of_eq_some _ hab)).trans
    (ofRectEmb_emb_cross A hab)

theorem steps_stepsCarrier (h : stepsOver n x) : steps (stepsCarrier h) = h := by
  refine Subtype.ext (funext fun r => Subtype.ext (funext fun a => ?_))
  rcases hab : chainMap x (Fin.castSucc_le_succ r) a with _ | b
  · refine (BoxTuple.slot_of_eq_none _ hab).trans ?_
    have hi : ((h.1 r).1 a).index = none := (congrFun (h.2 r) a).trans hab
    rcases hs : (h.1 r).1 a with u | ⟨b', c⟩
    · rfl
    · rw [hs] at hi
      exact absurd hi (by simp [CubeFam.Slot.index])
  · refine (BoxTuple.slot_of_eq_some _ hab).trans ?_
    obtain ⟨r', a', b', c, e, e', hs, hc⟩ := exists_slot h (parent_step hab)
    obtain rfl : r = r' := Fin.castSucc_injective _ (Sigma.mk.inj e).1
    obtain rfl : a = a' := eq_of_heq (Sigma.mk.inj e).2
    obtain rfl : b = b' := eq_of_heq (Sigma.mk.inj e').2
    rw [hs]
    refine congrArg Sum.inr (congrArg (Sigma.mk b) (rectEmb_eq_of_boxMap ?_))
    exact (ofRectEmb_emb_cross (stepsCarrier h) hab).trans hc

/-- The motion of a carrier to the carrier of its morphisms. -/
def stepsDeform (p : I × (chainForest x).carrierSpace n) : (chainForest x).carrierSpace n :=
  ⟨fun i => BoxMap.lerp (ofSteps (steps p.2).1 i) (p.2.1 i) p.1, by
    have key : ∀ {a b : ChainIndex x}, (chainForest x).parent a = some b →
        BoxMap.lerp (ofSteps (steps p.2).1 a) (p.2.1 a) p.1 = p.2.1 a := fun h => by
      rw [ofSteps_steps p.2 h, BoxMap.lerp_self]
    refine ⟨fun a b hab => ?_, fun a a' hs hne => ?_⟩
    · show (BoxMap.lerp _ _ _).onBox _ ≤ _
      rw [key hab]
      exact p.2.2.le a b hab
    · obtain ⟨b, hb, hb'⟩ := hs
      show Disjoint ((BoxMap.lerp _ _ _).onBox _).set ((BoxMap.lerp _ _ _).onBox _).set
      rw [key hb, key hb']
      exact p.2.2.disjoint a a' ⟨b, hb, hb'⟩ hne⟩

theorem continuous_stepsDeform : Continuous (stepsDeform (n := n) (x := x)) :=
  (continuous_pi fun i => BoxMap.continuous_lerp.comp (continuous_fst.prodMk
    (((continuous_apply i).comp (continuous_ofSteps.comp (continuous_subtype_val.comp
      (steps.continuous.comp continuous_snd)))).prodMk
      ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd))))).subtype_mk _

variable (n x) in
/-- **Carriers of the cubes are morphisms over the chain**, up to homotopy. -/
theorem exists_homotopyEquiv_steps :
    ∃ e : ContinuousMap.HomotopyEquiv ((chainForest x).carrierSpace n) (stepsOver n x),
      e.toFun = steps :=
  ⟨{ toFun := steps
     invFun := stepsCarrier
     left_inv := ⟨{ toFun := stepsDeform
                    continuous_toFun := continuous_stepsDeform
                    map_zero_left := fun _ => Subtype.ext (funext fun _ => BoxMap.lerp_zero _ _)
                    map_one_left := fun _ => Subtype.ext (funext fun _ => BoxMap.lerp_one _ _) }⟩
     right_inv := by
       rw [show (steps (n := n) (x := x)).comp stepsCarrier = ContinuousMap.id _ from
         ContinuousMap.ext steps_stepsCarrier] }, rfl⟩

end ChainLevels

end FactorizationHomology

end
