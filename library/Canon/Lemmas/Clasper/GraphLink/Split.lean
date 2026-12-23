/-
A component of the link of a trivalent graph can be shrunk to a point without meeting another
component that has at most one slot at each node the first one visits.
-/
import Canon.Manifold3.FiniteType
import Canon.Manifold3.TrivalentGraphLink
import Canon.Lemmas.Clasper.GraphLink.Shrink
import Canon.Lemmas.Clasper.EdgeTree
import Canon.Lemmas.Clasper.StdTube
import Canon.Lemmas.FundamentalGroup.FreeLoop
import Canon.Lemmas.FundamentalGroup.FreeLoopBased
import Canon.Lemmas.FundamentalGroup.FreeLoopHomotopy
import Canon.Lemmas.Manifold3.DiscHomotopy

/-!
# The components of the link of a trivalent graph are pairwise unlinked

In a star chart the component along an edge consists of turns with strands at the slots of the
ends of the edge.  If at every node it visits another component has at most one slot, then each
of its turns can be lifted to its side of that slot and shrunk to the middle of its band
(`Clasper.shrinkSlot`).  These motions agree over the middles of the bands, where the pieces
meet, so together they contract the component in the complement of the other one.

## Main definitions

* `Clasper.GraphClasper.nodePlace`: the place of a slot of a node.

## Main results

* `Clasper.GraphClasper.linkingHomology_eq_one_of_separate`: the first homology class of such a
  component in the complement of the other one is trivial.
* `Clasper.GraphClasper.separate_or_separate`: of any two components, one is such a component
  with respect to the other.
-/

open scoped Manifold ContDiff

open Set

noncomputable section

namespace Clasper

/-- The symmetries of the band preserve the box around it. -/
theorem stdFlip_mem_box (b : Bool) {q : ℝ × ℂ} (hq : q ∈ stdOverlap) :
    stdFlip b q ∈ stdOverlap := by
  obtain ⟨h1, h2, h3, h4⟩ := hq
  cases b <;> refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [stdFlip, abs_neg] <;> (first | assumption | (norm_num; linarith))

namespace GraphClasper

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {nl nd nn ne : ℕ}

/-- The place of the slot `a.2` of the node `a.1`. -/
def nodePlace (a : Fin nn × Fin 3) : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 :=
  Sum.inr (Sum.inr a)

variable {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool}

/-- Of two different edges, one has at most one slot at each node that the other visits. -/
theorem separate_or_separate {e e' : Fin ne} (he : e ≠ e') :
    (∀ v k k' k'', (ends (nodePlace (v, k))).1 = e' → (ends (nodePlace (v, k'))).1 = e →
      (ends (nodePlace (v, k''))).1 = e → k' = k'') ∨
    (∀ v k k' k'', (ends (nodePlace (v, k))).1 = e → (ends (nodePlace (v, k'))).1 = e' →
      (ends (nodePlace (v, k''))).1 = e' → k' = k'') := by
  -- an edge has only two ends
  have two : ∀ (f : Fin ne) (a b c : Fin nn × Fin 3), (ends (nodePlace a)).1 = f →
      (ends (nodePlace b)).1 = f → (ends (nodePlace c)).1 = f → a = b ∨ a = c ∨ b = c := by
    intro f a b c ha hb hc
    have hinj : ∀ a b : Fin nn × Fin 3, (ends (nodePlace a)).1 = (ends (nodePlace b)).1 →
        (ends (nodePlace a)).2 = (ends (nodePlace b)).2 → a = b := fun a b h1 h2 => by
      simpa [nodePlace] using ends.injective (Prod.ext h1 h2)
    cases h1 : (ends (nodePlace a)).2 <;> cases h2 : (ends (nodePlace b)).2 <;>
      cases h3 : (ends (nodePlace c)).2 <;>
      first
        | exact Or.inl (hinj a b (ha.trans hb.symm) (h1.trans h2.symm))
        | exact Or.inr (Or.inl (hinj a c (ha.trans hc.symm) (h1.trans h3.symm)))
        | exact Or.inr (Or.inr (hinj b c (hb.trans hc.symm) (h2.trans h3.symm)))
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨v, k, k', k'', hk, hk', hk'', hne⟩, w, l, l', l'', hl, hl', hl'', hne'⟩ := hcon
  -- the slot of the first edge at `w` is one of its two slots at `v`
  rcases two e (v, k') (v, k'') (w, l) hk' hk'' hl with h | h | h
  · exact hne (Prod.mk.inj h).2
  all_goals
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have h1 : k ≠ k' := fun h => he (by rw [← hk', ← h, hk])
    have h2 : k ≠ k'' := fun h => he (by rw [← hk'', ← h, hk])
    have h3 : l' ≠ k' := fun h => he (by rw [← hk', ← h, hl'])
    have h4 : l' ≠ k'' := fun h => he (by rw [← hk'', ← h, hl'])
    have h5 : l'' ≠ k' := fun h => he (by rw [← hk', ← h, hl''])
    have h6 : l'' ≠ k'' := fun h => he (by rw [← hk'', ← h, hl''])
    omega

variable {m : ℕ} {L : Knot.Link (𝓡 3) M m} {leaf : Fin nl → Set M} {diskLeaf : Fin nd → Set M}
  {node : Fin nn → Set M} {edge : Fin ne → Set M} {twist : Fin ne → Bool}
  {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M} {σ : Fin m → Fin ne}
  {S : Fin nn × Fin 3 → Set (ℝ × ℂ)} {mirror : Fin nn → Bool}

/-- **A component that meets another one only at single slots is unlinked from it.**  If at each
node visited by the component `j` the component `i` has at most one slot, then the class of the
component `j` in the first homology of the complement of the component `i` is trivial. -/
theorem linkingHomology_eq_one_of_separate [T2Space M]
    (hA : IsAtlas o (∅ : Set M) leaf diskLeaf node edge ends twist χ)
    (hS : ∀ a, IsStrandPair (S a)) {i j : Fin m} (hij : i ≠ j)
    (hσ : σ i ≠ σ j)
    (hR : ∀ b, range (L b) = ⋃ a ∈ {a : Fin nn × Fin 3 | (ends (nodePlace a)).1 = σ b},
      χ (Sum.inr (Sum.inr a.1)) '' (slotRot a.2 ''
        (vertexTurn (mirror a.1) ∪ S a)))
    (hsep : ∀ v k k' k'', (ends (nodePlace (v, k))).1 = σ j →
      (ends (nodePlace (v, k'))).1 = σ i → (ends (nodePlace (v, k''))).1 = σ i → k' = k'') :
    Manifold3.linkingHomology L hij = 1 := by
  classical
  obtain ⟨hsm, -, -, -, -, -, hinj, -, -, -⟩ := hA
  let χn : Fin nn → ℝ × ℂ → M := fun v => χ (Sum.inr (Sum.inr v))
  let A : Fin nn × Fin 3 → Set (ℝ × ℂ) := fun a => vertexTurn (mirror a.1) ∪ S a
  -- the side of each piece of the component `j`
  let side : Fin nn × Fin 3 → ℝ := fun a =>
    if h : ∃ k', (ends (nodePlace (a.1, k'))).1 = σ i then
      heightSign (mirror a.1) * turnSide (h.choose - a.2) else 0
  have hside : ∀ a, |side a| ≤ 1 := by
    intro a
    simp only [side]
    split_ifs
    · rw [abs_heightSign_mul]
      unfold turnSide
      split_ifs <;> norm_num
    · norm_num
  have hside' : ∀ v k k', (ends (nodePlace (v, k))).1 = σ j →
      (ends (nodePlace (v, k'))).1 = σ i → side (v, k) = heightSign (mirror v) * turnSide (k' - k) := by
    intro v k k' hk hk'
    have h : ∃ c, (ends (nodePlace (v, c))).1 = σ i := ⟨k', hk'⟩
    simp only [side, dif_pos h]
    rw [hsep v k h.choose k' hk h.choose_spec hk']
  have hzero : ∀ a, ∀ p ∈ A a, slotRot a.2 p ∈ nodeDomain := fun a p hp => by
    simpa [shrinkSlot_zero] using
      vertexSlot_mem (hS a) (mirror a.1) (s := 0) (t := 0) (by simp) (by simp) hp a.2
  -- a common point of a box and of a piece lies over the band of the piece
  have hband : ∀ a, ∀ p ∈ A a, ∀ (k : Fin 3) (q : ℝ × ℂ), q ∈ stdOverlap →
      slotRot a.2 p = slotRot k q → k = a.2 ∧ q = p := by
    intro a p hp k q hq h
    have h' : p = slotRot (k - a.2) q := by
      have := congrArg (slotRot (-a.2)) h
      rwa [slotRot_slotRot, slotRot_slotRot, neg_add_cancel, slotRot_zero,
        neg_add_eq_sub] at this
    by_cases hk : k = a.2
    · rw [hk, sub_self, slotRot_zero] at h'
      exact ⟨hk, h'.symm⟩
    · exact absurd h' (vertexSlot_ne_band_zero (hS a) (mirror a.1) hp (sub_ne_zero.2 hk) hq.2.1
        hq.2.2.2)
  have hmem : ∀ a, ∀ p ∈ A a, ∀ t ∈ Icc (0 : ℝ) 1,
      slotRot a.2 (shrinkSlot (side a) t p) ∈ nodeDomain := fun a p hp t ht =>
    vertexSlot_mem (hS a) (mirror a.1) (hside a) ht hp a.2
  -- the motion avoids the component `i`
  have avoid : ∀ a, (ends (nodePlace a)).1 = σ j → ∀ p ∈ A a, ∀ t ∈ Icc (0 : ℝ) 1,
      χn a.1 (slotRot a.2 (shrinkSlot (side a) t p)) ∉ range (L i) := by
    rintro ⟨v, k⟩ hk p hp t ht hmem'
    rw [hR] at hmem'
    simp only [mem_iUnion, mem_image, mem_ofPred_eq, exists_prop] at hmem'
    obtain ⟨⟨w, k'⟩, hk', -, ⟨q, hq, rfl⟩, heq⟩ := hmem'
    rcases (hinj (Sum.inr (Sum.inr w)) (Sum.inr (Sum.inr v)) _ _ (hzero _ _ hq)
      (hmem _ _ hp _ ht)).1 heq with ⟨hc, he⟩ | ⟨y, z, -, hyz, hy, hz, q0, hq0, he1, he2⟩
    · simp only [Sum.inr.injEq] at hc
      subst hc
      have hne : k' ≠ k := fun h => hσ (by rw [← hk', ← hk, h])
      refine vertexSlot_ne (hS (w, k)) (hS (w, k')) (mirror w) (sub_ne_zero.2 hne) ht hp hq ?_
      rw [← hside' w k k' hk hk']
      have := congrArg (slotRot (-k)) he
      rwa [slotRot_slotRot, slotRot_slotRot, neg_add_cancel, slotRot_zero, neg_add_eq_sub,
        eq_comm] at this
    · obtain ⟨hy', -⟩ := hband (w, k') q hq _ _ hq0 he1
      rcases y with y | y | ⟨w', l⟩ <;> simp [endConstituent] at hy
      rcases z with z | z | ⟨v', l'⟩ <;> simp [endConstituent] at hz
      subst w' v'
      change l = k' at hy'
      subst l
      have hz' : (ends (nodePlace (v, l'))).1 = σ i := hyz.symm.trans hk'
      have hne : l' ≠ k := fun h => hσ (by rw [← hz', ← hk, h])
      have hbox := stdFlip_mem_box (twist (ends (Sum.inr (Sum.inr (w, k')))).1) hq0
      refine vertexSlot_ne_band (hS (v, k)) (mirror v) (hside (v, k)) ht hp (sub_ne_zero.2 hne) hbox.2.1
        hbox.2.2.2 ?_
      have := congrArg (slotRot (-k)) he2
      rwa [slotRot_slotRot, endSlot, Sum.elim_inr, Sum.elim_inr, slotRot_slotRot, neg_add_cancel,
        slotRot_zero, neg_add_eq_sub] at this
  -- where two pieces meet, the motions agree
  have agree : ∀ a a', (ends (nodePlace a)).1 = σ j → (ends (nodePlace a')).1 = σ j →
      ∀ p ∈ A a, ∀ p' ∈ A a', χn a.1 (slotRot a.2 p) = χn a'.1 (slotRot a'.2 p') →
      ∀ t ∈ Icc (0 : ℝ) 1, χn a.1 (slotRot a.2 (shrinkSlot (side a) t p)) =
        χn a'.1 (slotRot a'.2 (shrinkSlot (side a') t p')) := by
    rintro ⟨v, k⟩ ⟨w, k'⟩ hk hk' p hp p' hp' heq t ht
    rcases (hinj (Sum.inr (Sum.inr v)) (Sum.inr (Sum.inr w)) _ _ (hzero _ _ hp)
      (hzero _ _ hp')).1 heq with ⟨hc, he⟩ | ⟨y, z, hne, hyz, hy, hz, q0, hq0, he1, he2⟩
    · simp only [Sum.inr.injEq] at hc
      subst hc
      have he' := congrArg (slotRot (-k)) he
      rw [slotRot_slotRot, slotRot_slotRot, neg_add_cancel, slotRot_zero, neg_add_eq_sub] at he'
      by_cases hkk : k' = k
      · subst hkk
        rw [sub_self, slotRot_zero] at he'
        rw [he']
      · exact absurd he' (vertexSlot_ne_zero (hS (v, k)) (hS (v, k')) (mirror v) (sub_ne_zero.2 hkk)
          hp hp')
    · obtain ⟨hy', rfl⟩ := hband (v, k) p hp _ _ hq0 he1
      obtain ⟨hz', hflip⟩ := hband (w, k') p' hp' _ _ (stdFlip_mem_box _ hq0) he2
      rcases y with y | y | ⟨v', l⟩ <;> simp [endConstituent] at hy
      rcases z with z | z | ⟨w', l'⟩ <;> simp [endConstituent] at hz
      subst v' w'
      change l = k at hy'
      change l' = k' at hz'
      subst l l'
      have b1 : q0.2.re ≤ 13 / 5 := by
        simpa [shrinkSlot_zero] using
          (vertexSlot_bounds (hS (v, k)) (mirror v) (s := 0) (t := 0) (by simp) (by simp) hp).2.1
      have b2 : p'.2.re ≤ 13 / 5 := by
        simpa [shrinkSlot_zero] using
          (vertexSlot_bounds (hS (w, k')) (mirror w) (s := 0) (t := 0) (by simp) (by simp) hp').2.1
      have hre : ∀ b, (stdFlip b q0).2.re = 26 / 5 - q0.2.re := fun b => by
        cases b <;> simp [stdFlip]
      have hmid : q0.2.re = 13 / 5 := by
        rw [← hflip, hre] at b2
        linarith
      have hfl := stdFlip_shrinkSlot (twist (ends (Sum.inr (Sum.inr (v, k)))).1) (side (v, k))
        (side (w, k')) t hmid
      obtain ⟨s1, -, s4⟩ := vertexSlot_bounds (hS (v, k)) (mirror v) (hside (v, k)) ht hp
      have s2 : (shrinkSlot (side (v, k)) t q0).2.re = 13 / 5 := by
        simp only [shrinkSlot, hmid]
        ring
      refine (hinj (Sum.inr (Sum.inr v)) (Sum.inr (Sum.inr w)) _ _ (hmem _ _ hp _ ht)
        (hmem _ _ hp' _ ht)).2 (Or.inr ⟨_, _, hne, hyz, rfl, rfl, _,
          ⟨s1, by rw [s2]; norm_num, by rw [s2]; norm_num, s4⟩, rfl, ?_⟩)
      rw [hfl, hflip]
      rfl
  -- the pieces as one compact space over the component
  let J := {a : Fin nn × Fin 3 // (ends (nodePlace a)).1 = σ j}
  have : ∀ a : J, CompactSpace (A a.1) := fun a =>
    isCompact_iff_compactSpace.1 ((isCompact_vertexTurn _).union (hS a.1).isCompact)
  have hchart : ∀ a : J, Continuous fun x : unitInterval × A a.1 =>
      χn a.1.1 (slotRot a.1.2 (shrinkSlot (side a.1) x.1 x.2)) := fun a =>
    (hsm (Sum.inr (Sum.inr a.1.1))).continuousOn.comp_continuous
      ((contDiff_slotRot _).continuous.comp ((continuous_shrinkSlot _).comp
        (by fun_prop : Continuous fun x : unitInterval × A a.1 => ((x.1 : ℝ), (x.2 : ℝ × ℂ)))))
      fun x => hmem _ _ x.2.2 _ x.1.2
  let move : (unitInterval × Σ a : J, A a.1) → ↥(range (L i))ᶜ := fun x =>
    ⟨χn x.2.1.1.1 (slotRot x.2.1.1.2 (shrinkSlot (side x.2.1.1) x.1 x.2.2)),
      avoid _ x.2.1.2 _ x.2.2.2 _ x.1.2⟩
  have hmove : Continuous move := by
    refine Continuous.subtype_mk ?_ _
    refine (Homeomorph.prodComm _ _).comp_continuous_iff'.1 ?_
    refine (Homeomorph.sigmaProdDistrib.symm).comp_continuous_iff'.1 ?_
    exact continuous_sigma fun a => (hchart a).comp continuous_swap
  let glue : (Σ a : J, A a.1) → range (L j) := fun x =>
    ⟨χn x.1.1.1 (slotRot x.1.1.2 x.2), by
      rw [hR]
      exact mem_iUnion₂.2 ⟨x.1.1, x.1.2, mem_image_of_mem _ (mem_image_of_mem _ x.2.2)⟩⟩
  have hglue : Continuous glue :=
    Continuous.subtype_mk (continuous_sigma fun a =>
      (hsm (Sum.inr (Sum.inr a.1.1))).continuousOn.comp_continuous
        ((contDiff_slotRot _).continuous.comp continuous_subtype_val) fun x => hzero _ _ x.2) _
  have hsurj : Function.Surjective glue := by
    rintro ⟨z, hz⟩
    rw [hR] at hz
    obtain ⟨a, ha, -, ⟨p, hp, rfl⟩, hpz⟩ := mem_iUnion₂.1 hz
    exact ⟨⟨⟨a, ha⟩, ⟨p, hp⟩⟩, Subtype.ext hpz⟩
  let q : C(unitInterval × Σ a : J, A a.1, unitInterval × range (L j)) :=
    ⟨Prod.map id glue, continuous_id.prodMap hglue⟩
  have hq : Topology.IsQuotientMap q :=
    q.continuous.isClosedMap.isQuotientMap q.continuous (Function.surjective_id.prodMap hsurj)
  have hfac : Function.FactorsThrough (⟨move, hmove⟩ : C(_, _)) q := by
    rintro ⟨t, a, p⟩ ⟨t', a', p'⟩ h
    obtain ⟨rfl, h'⟩ := Prod.mk.inj h
    exact Subtype.ext (agree _ _ a.2 a'.2 _ p.2 _ p'.2 (congrArg Subtype.val h') _ t.2)
  let H := hq.lift ⟨move, hmove⟩ hfac
  have hH : ∀ x, H (q x) = move x := fun x =>
    DFunLike.congr_fun (hq.lift_comp ⟨move, hmove⟩ hfac) x
  -- the inclusion of the component `j` shrinks to a point
  have hji : ∀ z : range (L j), (z : M) ∉ range (L i) := fun z => by
    obtain ⟨s, hs⟩ := z.2
    exact hs ▸ Manifold3.apply_notMem_range_of_ne L hij s
  let incl : C(range (L j), ↥(range (L i))ᶜ) :=
    ⟨fun z => ⟨z, hji z⟩, Continuous.subtype_mk continuous_subtype_val hji⟩
  have hnull : incl.Nullhomotopic := by
    obtain ⟨a₀, p₀⟩ := (hsurj ⟨L j 0, mem_range_self 0⟩).choose
    refine ⟨move (1, ⟨a₀, p₀⟩), ⟨{ toContinuousMap := H, map_zero_left := ?_, map_one_left := ?_ }⟩⟩
    · intro z
      obtain ⟨⟨a, p⟩, rfl⟩ := hsurj z
      refine (hH (0, ⟨a, p⟩)).trans (Subtype.ext ?_)
      show χn _ (slotRot _ (shrinkSlot _ ((0 : unitInterval) : ℝ) _)) = _
      rw [Set.Icc.coe_zero, shrinkSlot_zero]
      rfl
    · intro z
      obtain ⟨⟨a, p⟩, rfl⟩ := hsurj z
      refine (hH (1, ⟨a, p⟩)).trans (Subtype.ext ?_)
      show χn _ (slotRot _ (shrinkSlot _ ((1 : unitInterval) : ℝ) _)) =
        χn _ (slotRot _ (shrinkSlot _ ((1 : unitInterval) : ℝ) _))
      have hm : ∀ a : J, slotRot a.1.2 (0, (⟨13 / 5, 0⟩ : ℂ)) ∈ nodeDomain := fun a =>
        Or.inr (mem_iUnion.2 ⟨a.1.2, mem_image_of_mem _
          ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩)
      rw [Set.Icc.coe_one, shrinkSlot_one, shrinkSlot_one]
      by_cases haa : a = a₀
      · subst haa
        rfl
      · refine (hinj (Sum.inr (Sum.inr a.1.1)) (Sum.inr (Sum.inr a₀.1.1)) _ _ (hm a) (hm a₀)).2
          (Or.inr ⟨nodePlace a.1, nodePlace a₀.1, ?_, a.2.trans a₀.2.symm, rfl, rfl, _,
            ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, rfl, ?_⟩)
        · exact fun h => haa (Subtype.ext (by simpa [nodePlace] using h))
        · refine congrArg (slotRot a₀.1.2) ?_
          generalize twist _ = b
          cases b <;> norm_num [stdFlip, Prod.ext_iff, Complex.ext_iff]
  -- so the loop is trivial
  obtain ⟨κ, hκ⟩ := FundamentalGroup.exists_circleMap (Manifold3.componentLoop L hij)
  have hrep := FundamentalGroup.representsLoop_fromPath _ κ hκ
  have hκj : ∀ z, (κ z : M) ∈ range (L j) := fun z => by
    obtain ⟨t, rfl⟩ := Manifold3.DiscHomotopy.exists_unitInterval_exp_eq z
    rw [hκ]
    exact mem_range_self _
  have hκ' : κ = incl.comp ⟨fun z => ⟨κ z, hκj z⟩, Continuous.subtype_mk (by fun_prop) _⟩ :=
    ContinuousMap.ext fun _ => Subtype.ext rfl
  show Abelianization.of _ = 1
  rw [hrep.eq_one_iff_nullhomotopic.2 (hκ' ▸ hnull.comp_left _), map_one]

end GraphClasper

end Clasper

end
