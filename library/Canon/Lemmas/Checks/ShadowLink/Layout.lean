/-
The graph of a fundamental shadow link, embedded in the 3-sphere.
-/
import Canon.Lemmas.Checks.ShadowLink.Diagram
import Canon.Lemmas.Topology.FundamentalShadowLink.Tubes

/-!
# Embedding the graph

The 3-sphere is the double of a truncated tetrahedron.  The blocks over a maximal subtree of the
graph are laid out in its lower half, with room left between them for tubes along the edges of the
tree.  The tubes along the other edges run through the upper half.

## Main definitions

* `Checks.ShadowLinkGraph.ofHalves`: the embedded graph.
-/

noncomputable section

open Metric Set Topology

open FundamentalShadowLink FundamentalShadowLink.TreeFilling

open scoped unitInterval

namespace Checks.ShadowLinkGraph

/-! ### The balls -/

variable {g : ℕ} {D : FundamentalShadowLink g}

section Layout

variable {F : D.TreeFilling}

/-- The first ends of the edges of the tree, at a vertex. -/
def treeEnds (F : D.TreeFilling) (v : Fin g) : Set (Fin 4) :=
  {i | (v, i) ∈ F.tree ∧ toLex (v, i) < toLex (D.partner (v, i))}

/-- The second end of an edge is no first end. -/
theorem partner_notMem_treeEnds (e : D.ShadowEdge) :
    (D.partner e.1).2 ∉ treeEnds F (D.partner e.1).1 := by
  rintro ⟨-, h⟩
  rw [show ((D.partner e.1).1, (D.partner e.1).2) = D.partner e.1 from rfl,
    D.partner_partner] at h
  exact h.asymm e.2

/-- The blocks with room along the edges of the tree, laid out in one block. -/
def layout (F : D.TreeFilling) : C(Fin g × Block, Block) where
  toFun x := F.map x.1 (squeeze (treeEnds F x.1) x.2)
  continuous_toFun := by
    refine continuous_prod_of_discrete_left.2 fun v => ?_
    exact (F.map v).continuous.comp (squeeze (treeEnds F v)).continuous

/-- They are disjoint. -/
theorem injective_layout : Function.Injective (layout F) := by
  rintro ⟨v, p⟩ ⟨w, q⟩ h
  rcases (F.map_eq_map_iff _ _ _ _).1 h with ⟨rfl, h1⟩ | ⟨i, hi, hp, hw, hq⟩
  · exact Prod.ext rfl (injective_squeeze _ h1)
  · exfalso
    simp only at hi hp hw hq
    obtain ⟨h1, -⟩ := (squeeze_eq_two_thirds_iff p).1 hp
    have h2 : (squeeze (treeEnds F w) q).1 (D.partner (v, i)).2 = 2 / 3 := by
      rw [hq, ← D.gluing_apply]
      exact (permBlock_apply _ _ i).trans hp
    refine ((squeeze_eq_two_thirds_iff q).1 h2).1 ?_
    have h3 : (w, (D.partner (v, i)).2) = D.partner (v, i) := Prod.ext hw rfl
    refine ⟨h3 ▸ F.partner_mem _ hi, ?_⟩
    rw [h3, D.partner_partner]
    have h4 : ¬toLex (v, i) < toLex (D.partner (v, i)) := fun h => h1 ⟨hi, h⟩
    exact lt_of_le_of_ne (not_lt.1 h4) fun h => D.partner_ne (v, i) (toLex.injective h)

/-- Points of slabs have the same place only if the slabs are the same, or meet at an edge of the
tree. -/
theorem eq_or_of_map_slab_eq {v v' : Fin g} {π π' : Equiv.Perm (Fin 4)} {t t' : I}
    {w w' : stdSimplex ℝ (Fin 3)}
    (h : F.map v (permBlock π (slab t w)) = F.map v' (permBlock π' (slab t' w'))) :
    ((v, π 0) = (v', π' 0) ∧ permBlock π (slab t w) = permBlock π' (slab t' w')) ∨
      ((v, π 0) ∈ F.tree ∧ D.partner (v, π 0) = (v', π' 0)) := by
  rcases (F.map_eq_map_iff _ _ _ _).1 h with ⟨rfl, h1⟩ | ⟨i, hi, hp, hw, hq⟩
  · refine Or.inl ⟨Prod.ext rfl (eq_of_permBlock_slab (t := t') (w := w') ?_), h1⟩
    rw [← h1, permBlock_slab_zero]
    linarith [t.2.1]
  · right
    obtain rfl : i = π 0 := eq_of_permBlock_slab (t := t) (w := w) (by rw [hp]; norm_num)
    refine ⟨hi, Prod.ext hw.symm (eq_of_permBlock_slab (t := t') (w := w') ?_)⟩
    rw [hq, ← D.gluing_apply, permBlock_apply, hp]
    norm_num

end Layout

/-! ### The tubes -/

variable {F : D.TreeFilling} (U : F.Tubes) (s : D.ShadowEdge → Equiv.Perm (Fin 4))

/-- The corners at the first end of an edge: given ones for the edges of the tree. -/
def first (e : D.ShadowEdge) : Equiv.Perm (Fin 4) :=
  open Classical in if h : e.1 ∈ F.tree then s e else U.start ⟨e.1, h, e.2⟩

/-- The corners at the second end of an edge. -/
def second (e : D.ShadowEdge) : Equiv.Perm (Fin 4) :=
  open Classical in if h : e.1 ∈ F.tree then D.gluing e.1 * s e else U.stop ⟨e.1, h, e.2⟩

variable {s} in
theorem first_zero (hs : ∀ e, s e 0 = e.1.2) (e : D.ShadowEdge) : first U s e 0 = e.1.2 := by
  unfold first
  split_ifs with h
  · exact hs e
  · exact U.start_zero _

variable {s} in
theorem second_zero (hs : ∀ e, s e 0 = e.1.2) (e : D.ShadowEdge) :
    second U s e 0 = (D.partner e.1).2 := by
  unfold second
  split_ifs with h
  · rw [Equiv.Perm.mul_apply, hs, D.gluing_apply]
  · exact U.stop_zero _

/-- The layers that fit together along the tree give the orientations. -/
theorem sign_first_eq_iff (e : D.ShadowEdge) :
    Equiv.Perm.sign (first U s e) = Equiv.Perm.sign (second U s e) ↔
      F.layer e.1.1 ≠ F.layer (D.partner e.1).1 := by
  by_cases h : e.1 ∈ F.tree
  · rw [first, second, dif_pos h, dif_pos h, F.layer_partner _ h, map_mul, right_eq_mul, flipLayer]
    split_ifs with h1 <;> simp [h1]
  · rw [first, second, dif_neg h, dif_neg h]
    exact U.sign_eq_iff _

variable (up down : C(Block, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
  (θ : stdSimplex ℝ (Fin 3) ≃ₜ closedBall (0 : ℂ) 1)

/-- The tubes along the edges: slabs of the blocks in the lower half for the edges of the tree,
tubes in the upper half for the others. -/
def tubeMap : C(D.ShadowEdge × closedBall (0 : ℂ) 1 × I,
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) where
  toFun x := open Classical in if h : x.1.1 ∈ F.tree
    then down (F.map x.1.1.1 (permBlock (s x.1) (slab x.2.2 (θ.symm x.2.1))))
    else up (U.tube (⟨x.1.1, h, x.1.2⟩, θ.symm x.2.1, x.2.2))
  continuous_toFun := by
    refine continuous_prod_of_discrete_left.2 fun e => ?_
    have hθ : Continuous fun x : closedBall (0 : ℂ) 1 × I => θ.symm x.1 :=
      θ.symm.continuous.comp continuous_fst
    by_cases h : e.1 ∈ F.tree
    · simp only [h, dif_pos]
      exact down.continuous.comp ((F.map e.1.1).continuous.comp ((continuous_permBlock _).comp
        (continuous_slab.comp (continuous_snd.prodMk hθ))))
    · simp only [h, dif_neg, not_false_eq_true]
      exact up.continuous.comp (U.tube.continuous.comp
        ((continuous_const (y := (⟨e.1, h, e.2⟩ : F.Edge))).prodMk (hθ.prodMk continuous_snd)))

theorem tubeMap_of_mem {e : D.ShadowEdge} (h : e.1 ∈ F.tree) (z : closedBall (0 : ℂ) 1) (t : I) :
    tubeMap U s up down θ (e, z, t) =
      down (F.map e.1.1 (permBlock (s e) (slab t (θ.symm z)))) :=
  dif_pos h

theorem tubeMap_of_notMem {e : D.ShadowEdge} (h : e.1 ∉ F.tree) (z : closedBall (0 : ℂ) 1) (t : I) :
    tubeMap U s up down θ (e, z, t) = up (U.tube (⟨e.1, h, e.2⟩, θ.symm z, t)) :=
  dif_neg h

variable {s} (hs : ∀ e, s e 0 = e.1.2)

include hs

/-- The balls and the tubes along the tree fill the lower half. -/
theorem range_down : range down =
    range (down.comp (layout F)) ∪ tubeMap U s up down θ '' {x | x.1.1 ∈ F.tree} := by
  refine subset_antisymm ?_ (union_subset (range_comp_subset_range (layout F) down) ?_)
  · rintro _ ⟨q, rfl⟩
    obtain ⟨v, p, rfl⟩ := F.exists_map_eq q
    by_cases h : ∀ i ∈ treeEnds F v, p.1 i ≤ 7 / 12
    · obtain ⟨p, rfl⟩ := exists_squeeze_eq h
      exact Or.inl ⟨(v, p), rfl⟩
    · push Not at h
      obtain ⟨i, hi, h⟩ := h
      obtain ⟨t, w, rfl⟩ := exists_permBlock_slab_eq (π := s ⟨(v, i), hi.2⟩) (p := p)
        (by rw [hs]; exact h.le)
      refine Or.inr ⟨(⟨(v, i), hi.2⟩, θ w, t), hi.1, ?_⟩
      rw [tubeMap_of_mem U s up down θ hi.1, θ.symm_apply_apply]
  · rintro _ ⟨⟨e, z, t⟩, h, rfl⟩
    rw [tubeMap_of_mem U s up down θ h]
    exact mem_range_self _

variable {up down} (hR : ∀ p q, up p = down q ↔ p = q ∧ ∃ k, p.1 k = 0 ∨ p.1 k = 2 / 3)

include hR

/-- A tube starts at the triangle of its first end. -/
theorem tubeMap_zero (e : D.ShadowEdge) (w : stdSimplex ℝ (Fin 3)) :
    tubeMap U s up down θ (e, θ w, 0) =
      down (layout F (e.1.1, permBlock (first U s e) (slab 1 w))) := by
  change _ = down (F.map e.1.1 (squeeze (treeEnds F e.1.1) _))
  by_cases h : e.1 ∈ F.tree
  · have h2 : first U s e 0 ∈ treeEnds F e.1.1 := by
      rw [first_zero U hs]
      exact ⟨h, e.2⟩
    rw [tubeMap_of_mem U s up down θ h, θ.symm_apply_apply, squeeze_permBlock_slab h2, first,
      dif_pos h]
  · have h2 : first U s e 0 ∉ treeEnds F e.1.1 := by
      rw [first_zero U hs]
      exact fun h3 => h h3.1
    rw [tubeMap_of_notMem U s up down θ h, θ.symm_apply_apply,
      squeeze_eq_self _ h2 ((permBlock_slab_zero _ _ _).trans (by norm_num)), hR, first, dif_neg h,
      ← U.tube_zero ⟨e.1, h, e.2⟩]
    exact ⟨rfl, (U.tube_mem_boundary_iff _ _ _).2 (Or.inl rfl)⟩

/-- It stops at the triangle of its second end. -/
theorem tubeMap_one (e : D.ShadowEdge) (w : stdSimplex ℝ (Fin 3)) :
    tubeMap U s up down θ (e, θ w, 1) =
      down (layout F ((D.partner e.1).1, permBlock (second U s e) (slab 1 w))) := by
  have h2 : second U s e 0 ∉ treeEnds F (D.partner e.1).1 := by
    rw [second_zero U hs]
    exact partner_notMem_treeEnds e
  change _ = down (F.map (D.partner e.1).1 (squeeze (treeEnds F (D.partner e.1).1) _))
  rw [squeeze_eq_self _ h2 ((permBlock_slab_zero _ _ _).trans (by norm_num))]
  by_cases h : e.1 ∈ F.tree
  · rw [tubeMap_of_mem U s up down θ h, θ.symm_apply_apply, second, dif_pos h]
    refine congrArg down ((F.map_eq_map_iff _ _ _ _).2 (Or.inr ⟨e.1.2, h, ?_, rfl, rfl⟩))
    have h3 := permBlock_slab_zero (s e) 1 w
    rw [hs] at h3
    exact h3.trans (by norm_num)
  · rw [tubeMap_of_notMem U s up down θ h, θ.symm_apply_apply, hR, second, dif_neg h,
      ← U.tube_one ⟨e.1, h, e.2⟩]
    exact ⟨rfl, (U.tube_mem_boundary_iff _ _ _).2 (Or.inr rfl)⟩

omit hs in
/-- The tubes in the upper half meet the lower half at the triangles off the tree. -/
theorem exists_of_up_eq_down {e : F.Edge} {w : stdSimplex ℝ (Fin 3)} {t : I} {q : Block}
    (h : up (U.tube (e, w, t)) = down q) : (t = 0 ∨ t = 1) ∧
      ∃ v π, (v, π 0) ∉ F.tree ∧ q = F.map v (permBlock π (slab 1 w)) := by
  obtain ⟨h1, h2⟩ := (hR _ _).1 h
  have h3 := (U.tube_mem_boundary_iff e w t).1 h2
  refine ⟨h3, ?_⟩
  rcases h3 with rfl | rfl
  · refine ⟨e.1.1, U.start e, ?_, h1.symm.trans (U.tube_zero e w)⟩
    rw [U.start_zero]
    exact e.2.1
  · refine ⟨(D.partner e.1).1, U.stop e, ?_, h1.symm.trans (U.tube_one e w)⟩
    rw [U.stop_zero]
    intro h4
    have h5 := F.partner_mem _ h4
    rw [show ((D.partner e.1).1, (D.partner e.1).2) = D.partner e.1 from rfl,
      D.partner_partner] at h5
    exact e.2.1 h5

/-- The tubes are disjoint. -/
theorem injective_tubeMap (hup : Function.Injective up) (hdown : Function.Injective down) :
    Function.Injective (tubeMap U s up down θ) := by
  have key : ∀ (e e' : D.ShadowEdge) (z z' : closedBall (0 : ℂ) 1) (t t' : I), e.1 ∈ F.tree →
      e'.1 ∉ F.tree → tubeMap U s up down θ (e, z, t) ≠ tubeMap U s up down θ (e', z', t') := by
    intro e e' z z' t t' h h' heq
    rw [tubeMap_of_mem U s up down θ h, tubeMap_of_notMem U s up down θ h'] at heq
    obtain ⟨-, v, π, hv, hq⟩ := exists_of_up_eq_down U hR heq.symm
    rcases eq_or_of_map_slab_eq hq with ⟨h1, -⟩ | ⟨h1, h2⟩
    · rw [← h1, hs] at hv
      exact hv h
    · rw [← h2] at hv
      exact hv (F.partner_mem _ h1)
  rintro ⟨e, z, t⟩ ⟨e', z', t'⟩ heq
  by_cases h : e.1 ∈ F.tree <;> by_cases h' : e'.1 ∈ F.tree
  · rw [tubeMap_of_mem U s up down θ h, tubeMap_of_mem U s up down θ h'] at heq
    rcases eq_or_of_map_slab_eq (hdown heq) with ⟨h1, h2⟩ | ⟨-, h2⟩
    · rw [hs, hs] at h1
      obtain rfl : e = e' := Subtype.ext h1
      obtain ⟨h3, h4⟩ := slab_injective (injective_permBlock _ h2)
      rw [h3, θ.symm.injective h4]
    · rw [hs, hs] at h2
      have h3 := e.2
      have h4 := e'.2
      rw [← show D.partner e.1 = e'.1 from h2, D.partner_partner] at h4
      exact (h3.asymm h4).elim
  · exact (key e e' z z' t t' h h' heq).elim
  · exact (key e' e z' z t' t h' h heq.symm).elim
  · rw [tubeMap_of_notMem U s up down θ h, tubeMap_of_notMem U s up down θ h'] at heq
    obtain ⟨h1, h2⟩ := Prod.mk.inj (U.injective_tube (hup heq))
    obtain ⟨h2, h3⟩ := Prod.mk.inj h2
    obtain rfl : e = e' := Subtype.ext (congrArg (fun x : F.Edge => x.1) h1)
    rw [θ.symm.injective h2, h3]

/-- The tubes meet the balls only at their ends. -/
theorem eq_of_tubeMap_eq (hdown : Function.Injective down) {e : D.ShadowEdge}
    {z : closedBall (0 : ℂ) 1} {t : I} {x : Fin g × Block}
    (h : tubeMap U s up down θ (e, z, t) = down (layout F x)) : t = 0 ∨ t = 1 := by
  by_cases he : e.1 ∈ F.tree
  · rw [tubeMap_of_mem U s up down θ he] at h
    have h1 := permBlock_slab_zero (s e) t (θ.symm z)
    rw [hs] at h1
    rcases (F.map_eq_map_iff _ _ _ _).1 (hdown h) with ⟨h2, h3⟩ | ⟨i, -, hi, -, -⟩
    · left
      have h4 : e.1.2 ∈ treeEnds F x.1 := h2 ▸ ⟨he, e.2⟩
      have h5 := squeeze_le x.2 h4
      rw [← h3, h1] at h5
      exact Subtype.ext (show (t : ℝ) = 0 by linarith [t.2.1])
    · right
      obtain rfl : i = s e 0 := eq_of_permBlock_slab (by rw [hi]; norm_num)
      rw [permBlock_slab_zero] at hi
      exact Subtype.ext (show (t : ℝ) = 1 by linarith)
  · rw [tubeMap_of_notMem U s up down θ he] at h
    exact (exists_of_up_eq_down U hR h).1

/-- **The graph**, embedded in the sphere. -/
def ofHalves (hθ : ∀ w, ‖(θ w : ℂ)‖ = 1 ↔ ∃ k, w.1 k = 0) (hup : Function.Injective up)
    (hdown : Function.Injective down) : ShadowLinkGraph D where
  tree := F.tree
  partner_mem := F.partner_mem
  ncard_tree := F.ncard_tree
  connected := F.connected
  ball := down.comp (layout F)
  injective_ball := hdown.comp injective_layout
  tube := tubeMap U s up down θ
  injective_tube := injective_tubeMap U θ hs hR hup hdown
  disc := θ
  norm_disc_eq_one_iff := hθ
  start := first U s
  start_zero := first_zero U hs
  stop := second U s
  stop_zero := second_zero U hs
  tube_zero := tubeMap_zero U θ hs hR
  tube_one := tubeMap_one U θ hs hR
  eq_of_tube_eq_ball _ _ _ _ h := eq_of_tubeMap_eq U θ hs hR hdown h
  mirror := F.layer
  sign_eq_iff := sign_first_eq_iff U s

/-- The balls with the tubes along the tree are the lower half. -/
theorem treePart_ofHalves (hθ : ∀ w, ‖(θ w : ℂ)‖ = 1 ↔ ∃ k, w.1 k = 0)
    (hup : Function.Injective up) (hdown : Function.Injective down) :
    (ofHalves U θ hs hR hθ hup hdown).treePart = range down :=
  (range_down U up down θ hs).symm

/-- Their boundary is the boundary of the lower half. -/
theorem down_mem_treeBoundary_iff (hθ : ∀ w, ‖(θ w : ℂ)‖ = 1 ↔ ∃ k, w.1 k = 0)
    (hup : Function.Injective up) (hdown : Function.Injective down) (p : Block) :
    down p ∈ (ofHalves U θ hs hR hθ hup hdown).treeBoundary ↔ ∃ k, p.1 k = 0 ∨ p.1 k = 2 / 3 := by
  constructor
  · rintro (⟨⟨v, p'⟩, h, h1⟩ | ⟨⟨e, z, t⟩, ⟨h, hz⟩, h1⟩)
    · obtain rfl : F.map v (squeeze (treeEnds F v) p') = p := hdown h1
      rw [F.map_mem_boundary_iff]
      refine h.imp (fun ⟨k, hk⟩ => ⟨k, (squeeze_eq_zero_iff _).2 hk⟩) fun ⟨i, hi, h2⟩ =>
        ⟨i, hi, (squeeze_eq_two_thirds_iff _).2 ⟨fun h3 => hi h3.1, h2⟩⟩
    · obtain rfl := hdown ((tubeMap_of_mem U s up down θ h z t).symm.trans h1)
      rw [F.map_mem_boundary_iff]
      obtain ⟨k, hk⟩ := (hθ (θ.symm z)).1 (by simpa using hz)
      exact Or.inl ⟨_, (permBlock_slab_succ _ t _ k).trans (by rw [hk, mul_zero])⟩
  · intro h
    obtain ⟨v, p, rfl⟩ := F.exists_map_eq p
    rw [F.map_mem_boundary_iff] at h
    by_cases h1 : ∀ i ∈ treeEnds F v, p.1 i ≤ 7 / 12
    · obtain ⟨p, rfl⟩ := exists_squeeze_eq h1
      exact Or.inl ⟨(v, p), h.imp (fun ⟨k, hk⟩ => ⟨k, (squeeze_eq_zero_iff _).1 hk⟩)
        fun ⟨i, hi, h2⟩ => ⟨i, hi, ((squeeze_eq_two_thirds_iff _).1 h2).2⟩, rfl⟩
    · push Not at h1
      obtain ⟨i, hi, h1⟩ := h1
      obtain ⟨π, hπ⟩ : ∃ π, s ⟨(v, i), hi.2⟩ = π := ⟨_, rfl⟩
      have hπ' : π 0 = i := hπ ▸ hs _
      obtain ⟨t, w, rfl⟩ := exists_permBlock_slab_eq (π := π) (p := p) (by rw [hπ']; exact h1.le)
      refine Or.inr ⟨(⟨(v, i), hi.2⟩, θ w, t), ⟨hi.1, ?_⟩, ?_⟩
      · refine (hθ w).2 ?_
        rcases h with ⟨k, hk⟩ | ⟨j, hj, h2⟩
        · obtain ⟨k, rfl⟩ := π.surjective k
          revert hk
          refine Fin.cases (fun hk => ?_) (fun k hk => ⟨k, ?_⟩) k
          · rw [permBlock_slab_zero] at hk
            linarith [t.2.1]
          · rw [permBlock_slab_succ] at hk
            exact (mul_eq_zero.1 hk).resolve_left (by linarith [t.2.2])
        · obtain rfl := eq_of_permBlock_slab (by rw [h2]; norm_num)
          exact (hj (hπ' ▸ hi.1)).elim
      · exact (tubeMap_of_mem U s up down θ hi.1 _ _).trans (by rw [θ.symm_apply_apply, hπ])

end Checks.ShadowLinkGraph
