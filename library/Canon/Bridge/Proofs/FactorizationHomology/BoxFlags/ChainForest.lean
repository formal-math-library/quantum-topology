import Canon.Bridge.Proofs.FactorizationHomology.BoxFlags.Cells
import Canon.Lemmas.FactorizationHomology.BoxOperad.BoxTuple
import Canon.InfinityCat.FinPointed

/-!
# The forest of a chain of maps of pointed sets

The indices of a chain of maps of pointed finite sets form a forest.  An assignment of maps that
carries a tuple of boxes on this forest gives, after composing the maps to the roots, families of
boxes at every level and morphisms of families of boxes from every level to every later one, hence
morphisms of little cubes.  These depend on the assignment only at the levels that they cross and
compose.

## Main definitions

* `FactorizationHomology.chainForest`: the forest of a chain.
* `FactorizationHomology.BoxForest.relMap`: the composite between an index and one above it.
* `FactorizationHomology.ChainLevels.crossHom`: the morphism of little cubes across some levels.

## Main results

* `FactorizationHomology.ChainLevels.crossHom_comp`,
  `FactorizationHomology.ChainLevels.crossHom_congr`,
  `FactorizationHomology.ChainLevels.crossHom_self`
* `FactorizationHomology.ChainLevels.continuous_crossHom`
-/

open CategoryTheory Set Topology InfinityCat

noncomputable section

namespace FactorizationHomology

namespace BoxForest

variable {n : ℕ} {ι : Type} (T : BoxForest ι)

/-- The composite of the maps from an index to one above it, read between their frames. -/
def relMap (A : ι → BoxMap n) (q p : ι) : BoxMap n :=
  (T.toRoot A q)⁻¹ * T.toRoot A p

theorem relMap_self (A : ι → BoxMap n) (p : ι) : T.relMap A p p = 1 :=
  inv_mul_cancel _

theorem relMap_parent (A : ι → BoxMap n) {p q : ι} (h : T.parent p = some q) :
    T.relMap A q p = A p := by
  rw [relMap, T.toRoot_eq_mul A h, ← mul_assoc, inv_mul_cancel, one_mul]

theorem relMap_mul (A : ι → BoxMap n) (r q p : ι) :
    T.relMap A r q * T.relMap A q p = T.relMap A r p := by
  simp [relMap, mul_assoc]

theorem toRoot_mul_relMap (A : ι → BoxMap n) (q p : ι) :
    T.toRoot A q * T.relMap A q p = T.toRoot A p := by
  simp [relMap]

end BoxForest

variable {n k : ℕ}

/-- The indices of a chain of maps of pointed sets. -/
abbrev ChainIndex (x : ComposableArrows FinPtd.{0} k) : Type :=
  Σ r : Fin (k + 1), Fin (x.obj r).card

variable (x : ComposableArrows FinPtd.{0} k)

/-- The map of pointed sets between two levels of a chain. -/
abbrev chainMap {r r' : Fin (k + 1)} (h : r ≤ r') :
    Fin (x.obj r).card → Option (Fin (x.obj r').card) :=
  x.map (homOfLE h)

theorem chainMap_self (r : Fin (k + 1)) (h : r ≤ r) : chainMap x h = some :=
  x.map_id r

theorem chainMap_comp {r r' r'' : Fin (k + 1)} (h : r ≤ r') (h' : r' ≤ r'')
    (a : Fin (x.obj r).card) :
    chainMap x (h.trans h') a = (chainMap x h a).bind (chainMap x h') :=
  congrFun (x.map_comp (homOfLE h) (homOfLE h')) a

/-- The image of an index at the next level. -/
def chainParent (p : ChainIndex x) : Option (ChainIndex x) :=
  if h : p.1.val < k then
    (chainMap x (show p.1 ≤ (⟨p.1.val + 1, Nat.add_lt_add_right h 1⟩ : Fin (k + 1)) from
      Nat.le_succ _) p.2).map (Sigma.mk _)
  else none

theorem chainParent_eq_some {p q : ChainIndex x} (h : chainParent x p = some q) :
    q.1.val = p.1.val + 1 ∧ ∃ hle : p.1 ≤ q.1, chainMap x hle p.2 = some q.2 := by
  unfold chainParent at h
  split_ifs at h with hk
  obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨rfl, _, hb⟩

theorem chainParent_of_map {p q : ChainIndex x} (hq : q.1.val = p.1.val + 1) (hle : p.1 ≤ q.1)
    (h : chainMap x hle p.2 = some q.2) : chainParent x p = some q := by
  obtain ⟨⟨j, hj⟩, b⟩ := q
  simp only at hq
  subst hq
  rw [chainParent, dif_pos (by omega : p.1.val < k), h]
  rfl

/-- The forest of a chain: the parent of an index is its image at the next level. -/
def chainForest : BoxForest (ChainIndex x) where
  parent := chainParent x
  depth p := k - p.1.val
  depth_lt {p q} h := by
    obtain ⟨hq, -⟩ := chainParent_eq_some x h
    have := q.1.2
    omega

variable {x}

/-- A mapped index either stays at its level or factors through its parent. -/
theorem exists_parent_of_map {p q : ChainIndex x} (hle : p.1 ≤ q.1)
    (h : chainMap x hle p.2 = some q.2) (hne : p.1 ≠ q.1) :
    ∃ (c : ChainIndex x) (hc : c.1 ≤ q.1), (chainForest x).parent p = some c ∧
      chainMap x hc c.2 = some q.2 := by
  have hlt : p.1.val < q.1.val := lt_of_le_of_ne hle fun e => hne (Fin.ext e)
  have hk : p.1.val + 1 < k + 1 := lt_of_le_of_lt hlt q.1.2
  have h₁ : p.1 ≤ (⟨p.1.val + 1, hk⟩ : Fin (k + 1)) := Nat.le_succ _
  have h₂ : (⟨p.1.val + 1, hk⟩ : Fin (k + 1)) ≤ q.1 := hlt
  rw [chainMap_comp x h₁ h₂] at h
  obtain ⟨c, hc, hc'⟩ := Option.bind_eq_some_iff.1 h
  exact ⟨⟨_, c⟩, h₂, chainParent_of_map x rfl h₁ hc, hc'⟩

theorem eq_of_map_self {p q : ChainIndex x} (hle : p.1 ≤ q.1)
    (h : chainMap x hle p.2 = some q.2) (he : p.1 = q.1) : p = q := by
  obtain ⟨r, a⟩ := p
  obtain ⟨r', b⟩ := q
  simp only at he
  subst he
  obtain rfl := Option.some_injective _ ((congrFun (chainMap_self x r hle) a).symm.trans h)
  rfl

/-- The composite between an index and an image depends on the maps only at the levels between
them. -/
theorem relMap_congr {A A' : ChainIndex x → BoxMap n} {p q : ChainIndex x} (hle : p.1 ≤ q.1)
    (h : chainMap x hle p.2 = some q.2)
    (hA : ∀ s : ChainIndex x, p.1 ≤ s.1 → s.1 < q.1 → A s = A' s) :
    (chainForest x).relMap A q p = (chainForest x).relMap A' q p := by
  induction hd : q.1.val - p.1.val using Nat.strong_induction_on generalizing p with
  | _ d ih =>
    by_cases he : p.1 = q.1
    · rw [eq_of_map_self hle h he, BoxForest.relMap_self, BoxForest.relMap_self]
    · obtain ⟨c, hc, hpc, hcq⟩ := exists_parent_of_map hle h he
      obtain ⟨hcv, hpc', -⟩ := chainParent_eq_some x hpc
      have : c.1.val ≤ q.1.val := hc
      rw [← (chainForest x).relMap_mul A q c p, ← (chainForest x).relMap_mul A' q c p,
        BoxForest.relMap_parent _ _ hpc, BoxForest.relMap_parent _ _ hpc,
        hA p le_rfl (lt_of_le_of_ne hle he),
        ih _ (by omega) hc hcq (fun s hs hs' => hA s (hpc'.trans hs) hs') rfl]

/-- Carried boxes go into the box of an image. -/
theorem relMap_onBox_le {A : ChainIndex x → BoxMap n} {z : ChainIndex x → RnBox n}
    (hA : (chainForest x).Carries z A) {p q : ChainIndex x} (hle : p.1 ≤ q.1)
    (h : chainMap x hle p.2 = some q.2) :
    ((chainForest x).relMap A q p).onBox (z p) ≤ z q := by
  induction hd : q.1.val - p.1.val using Nat.strong_induction_on generalizing p with
  | _ d ih =>
    by_cases he : p.1 = q.1
    · obtain rfl := eq_of_map_self hle h he
      simp [BoxForest.relMap_self]
    · obtain ⟨c, hc, hpc, hcq⟩ := exists_parent_of_map hle h he
      obtain ⟨hcv, -⟩ := chainParent_eq_some x hpc
      have : c.1.val ≤ q.1.val := hc
      rw [← (chainForest x).relMap_mul A q c p, BoxMap.onBox_mul,
        BoxForest.relMap_parent _ _ hpc]
      exact ((BoxMap.onBox_le_iff _).2 (hA.le p c hpc)).trans (ih _ (by omega) hc hcq rfl)

/-- Carried boxes of two indices of one level with one image go apart. -/
theorem relMap_disjoint {A : ChainIndex x → BoxMap n} {z : ChainIndex x → RnBox n}
    (hA : (chainForest x).Carries z A) {p p' q : ChainIndex x} (he : p.1 = p'.1) (hne : p ≠ p')
    (hle : p.1 ≤ q.1) (hle' : p'.1 ≤ q.1) (h : chainMap x hle p.2 = some q.2)
    (h' : chainMap x hle' p'.2 = some q.2) :
    Disjoint (((chainForest x).relMap A q p).onBox (z p)).set
      (((chainForest x).relMap A q p').onBox (z p')).set := by
  induction hd : q.1.val - p.1.val using Nat.strong_induction_on generalizing p p' with
  | _ d ih =>
    by_cases heq : p.1 = q.1
    · exact absurd ((eq_of_map_self hle h heq).trans
        (eq_of_map_self hle' h' (he.symm.trans heq)).symm) hne
    · obtain ⟨c, hc, hpc, hcq⟩ := exists_parent_of_map hle h heq
      obtain ⟨c', hc', hpc', hcq'⟩ := exists_parent_of_map hle' h' (he ▸ heq)
      obtain ⟨hcv, -⟩ := chainParent_eq_some x hpc
      obtain ⟨hcv', -⟩ := chainParent_eq_some x hpc'
      rw [← (chainForest x).relMap_mul A q c p, ← (chainForest x).relMap_mul A q c' p',
        BoxMap.onBox_mul, BoxMap.onBox_mul, BoxForest.relMap_parent _ _ hpc,
        BoxForest.relMap_parent _ _ hpc']
      by_cases hcc : c = c'
      · subst hcc
        rw [BoxMap.disjoint_onBox_iff]
        exact hA.disjoint p p' ⟨c, hpc, hpc'⟩ hne
      · have hlvl : c.1 = c'.1 := Fin.ext (by rw [hcv, hcv', he])
        have : c.1.val ≤ q.1.val := hc
        exact (ih _ (by omega) hlvl hcc hc hc' hcq hcq' rfl).mono
          (RnBox.set_mono ((BoxMap.onBox_le_iff _).2 (hA.le p c hpc)))
          (RnBox.set_mono ((BoxMap.onBox_le_iff _).2 (hA.le p' c' hpc')))

namespace ChainLevels

variable (x) in
/-- The boxes of one level of a tuple, in the frames of the roots. -/
def levelTuple (A : ChainIndex x → BoxMap n) (z : ChainIndex x → RnBox n) (r : Fin (k + 1)) :
    BoxTuple n :=
  ⟨(x.obj r).card, fun a => ((chainForest x).toRoot A ⟨r, a⟩).onBox (z ⟨r, a⟩)⟩

variable {A A' : ChainIndex x → BoxMap n} {z z' z'' : ChainIndex x → RnBox n}
  {r r' r'' : Fin (k + 1)}

theorem isHom_cross (hA : (chainForest x).Carries z A) (hz : z ≤ z') (h : r ≤ r') :
    BoxTuple.IsHom (levelTuple x A z r) (levelTuple x A z' r') (chainMap x h) := by
  refine ⟨fun a b hab => ?_, fun a a' b hab hab' hne => ?_⟩
  · show ((chainForest x).toRoot A ⟨r, a⟩).onBox _ ≤ ((chainForest x).toRoot A ⟨r', b⟩).onBox _
    rw [← (chainForest x).toRoot_mul_relMap A ⟨r', b⟩ ⟨r, a⟩, BoxMap.onBox_mul,
      BoxMap.onBox_le_iff]
    exact (relMap_onBox_le hA h hab).trans (hz _)
  · show Disjoint (((chainForest x).toRoot A ⟨r, a⟩).onBox _).set
      (((chainForest x).toRoot A ⟨r, a'⟩).onBox _).set
    rw [← (chainForest x).toRoot_mul_relMap A ⟨r', b⟩ ⟨r, a⟩,
      ← (chainForest x).toRoot_mul_relMap A ⟨r', b⟩ ⟨r, a'⟩, BoxMap.onBox_mul, BoxMap.onBox_mul,
      BoxMap.disjoint_onBox_iff]
    exact relMap_disjoint hA rfl (fun e => hne (eq_of_heq (Sigma.mk.inj e).2)) h h hab hab'

/-- The morphism of families of boxes from one level to a later one, between two tuples. -/
def cross (hA : (chainForest x).Carries z A) (hz : z ≤ z') (h : r ≤ r') :
    levelTuple x A z r ⟶ levelTuple x A z' r' :=
  ⟨chainMap x h, isHom_cross hA hz h⟩

theorem cross_self (hA : (chainForest x).Carries z A) (hz : z ≤ z) (h : r ≤ r) :
    cross hA hz h = 𝟙 (levelTuple x A z r) :=
  BoxTuple.hom_ext (chainMap_self x r h)

theorem cross_comp (hA : (chainForest x).Carries z A) (hA' : (chainForest x).Carries z' A)
    (hz : z ≤ z') (hz' : z' ≤ z'') (h : r ≤ r') (h' : r' ≤ r'') :
    cross hA hz h ≫ cross hA' hz' h' = cross hA (hz.trans hz') (h.trans h') :=
  BoxTuple.hom_ext (funext fun a => (chainMap_comp x h h' a).symm)

/-- The morphism of little cubes from one level to a later one, between two tuples: the boxes
read in their parametrisations. -/
def crossHom (hA : (chainForest x).Carries z A) (hz : z ≤ z') (h : r ≤ r') :
    CubeFam.Hom n (x.obj r).card (x.obj r').card :=
  (BoxTuple.toCubeFam n).map (cross hA hz h)

theorem index_crossHom (hA : (chainForest x).Carries z A) (hz : z ≤ z') (h : r ≤ r') :
    CubeFam.Hom.index (crossHom hA hz h) = chainMap x h :=
  BoxTuple.index_toCubeFam_map _

theorem crossHom_self (hA : (chainForest x).Carries z A) (hz : z ≤ z) (h : r ≤ r) :
    crossHom hA hz h = CubeFam.Hom.id n (x.obj r).card := by
  rw [crossHom, cross_self]
  exact (BoxTuple.toCubeFam n).map_id _

theorem crossHom_comp (hA : (chainForest x).Carries z A) (hA' : (chainForest x).Carries z' A)
    (hz : z ≤ z') (hz' : z' ≤ z'') (h : r ≤ r') (h' : r' ≤ r'') :
    (crossHom hA hz h).comp (crossHom hA' hz' h') = crossHom hA (hz.trans hz') (h.trans h') := by
  rw [crossHom, crossHom, crossHom, ← cross_comp hA hA' hz hz' h h', Functor.map_comp]
  rfl

/-- The embedding of a box carried across some levels, by its coefficients. -/
theorem boxMap_emb_cross {a : Fin (x.obj r).card} {b : Fin (x.obj r').card}
    (hle : (levelTuple x A z r).box a ≤ (levelTuple x A z' r').box b) :
    BoxMap.mk (RnBox.emb hle).scale (RnBox.emb hle).shift (RnBox.emb hle).scale_pos =
      (BoxMap.ofBox (z' ⟨r', b⟩))⁻¹ * (chainForest x).relMap A ⟨r', b⟩ ⟨r, a⟩ *
        BoxMap.ofBox (z ⟨r, a⟩) := by
  rw [← BoxMap.ofBox_emb hle]
  show (BoxMap.ofBox (((chainForest x).toRoot A ⟨r', b⟩).onBox _))⁻¹ *
    BoxMap.ofBox (((chainForest x).toRoot A ⟨r, a⟩).onBox _) = _
  rw [BoxMap.ofBox_onBox, BoxMap.ofBox_onBox, BoxForest.relMap]
  group

theorem rectEmb_eq_of_boxMap {c c' : RectEmb n}
    (h : BoxMap.mk c.scale c.shift c.scale_pos = BoxMap.mk c'.scale c'.shift c'.scale_pos) :
    c = c' :=
  RectEmb.ext (congrArg BoxMap.scale h) (congrArg BoxMap.shift h)

/-- The morphism of little cubes depends on the assignment only at the levels that it crosses. -/
theorem crossHom_congr (hA : (chainForest x).Carries z A) (hA' : (chainForest x).Carries z A')
    (hz : z ≤ z') (h : r ≤ r')
    (heq : ∀ s : ChainIndex x, r ≤ s.1 → s.1 < r' → A s = A' s) :
    crossHom hA hz h = crossHom hA' hz h := by
  refine Subtype.ext (funext fun a => ?_)
  rcases hab : chainMap x h a with _ | b
  · exact (BoxTuple.slot_of_eq_none (cross hA hz h) hab).trans
      (BoxTuple.slot_of_eq_none (cross hA' hz h) hab).symm
  · refine (BoxTuple.slot_of_eq_some (cross hA hz h) hab).trans
      (Eq.trans (congrArg Sum.inr (congrArg (Sigma.mk b) (rectEmb_eq_of_boxMap ?_)))
        (BoxTuple.slot_of_eq_some (cross hA' hz h) hab).symm)
    rw [boxMap_emb_cross, boxMap_emb_cross, relMap_congr (p := ⟨r, a⟩) (q := ⟨r', b⟩) h hab heq]

/-- The morphism of little cubes depends continuously on the assignment. -/
theorem continuous_crossHom {S : Type*} [TopologicalSpace S] {F : S → ChainIndex x → BoxMap n}
    (hF : Continuous F) (hA : ∀ s, (chainForest x).Carries z (F s)) (hz : z ≤ z') (h : r ≤ r') :
    Continuous fun s => crossHom (hA s) hz h := by
  refine continuous_induced_rng.2 (continuous_pi fun a => ?_)
  rcases hab : chainMap x h a with _ | b
  · exact (continuous_const
      (y := (Sum.inl PUnit.unit : CubeFam.Slot n (x.obj r').card))).congr fun s =>
      (BoxTuple.slot_of_eq_none (cross (hA s) hz h) hab).symm
  · refine ((continuous_inr (X := PUnit.{1})).comp
      ((continuous_sigmaMk (σ := fun _ : Fin (x.obj r').card => RectEmb n) (i := b)).comp
      (?_ : Continuous fun s =>
        RnBox.emb ((cross (hA s) hz h).2.1 a b hab)))).congr fun s =>
          (BoxTuple.slot_of_eq_some (cross (hA s) hz h) hab).symm
    refine continuous_induced_rng.2 ?_
    have hrel : Continuous fun s => (chainForest x).relMap (F s) ⟨r', b⟩ ⟨r, a⟩ :=
      BoxMap.continuous_mul.comp
        ((BoxMap.continuous_inv.comp (((chainForest x).continuous_toRoot _).comp hF)).prodMk
          (((chainForest x).continuous_toRoot _).comp hF))
    have hmap : Continuous fun s => (BoxMap.ofBox (z' ⟨r', b⟩))⁻¹ *
        (chainForest x).relMap (F s) ⟨r', b⟩ ⟨r, a⟩ * BoxMap.ofBox (z ⟨r, a⟩) :=
      BoxMap.continuous_mul.comp ((BoxMap.continuous_mul.comp
        (continuous_const.prodMk hrel)).prodMk continuous_const)
    exact ((BoxMap.continuous_scale.comp hmap).prodMk
      (BoxMap.continuous_shift.comp hmap)).congr fun s => by
        simp only [Function.comp_apply, ← boxMap_emb_cross ((cross (hA s) hz h).2.1 a b hab)]
        rfl

end ChainLevels

end FactorizationHomology

end
