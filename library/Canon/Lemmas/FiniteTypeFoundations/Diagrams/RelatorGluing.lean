import Canon.FiniteTypeFoundations.LMOFunctor.OpenDiagrams
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.ClosingKernel
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.PairingWick
import Canon.Lemmas.Jacobi.Forest.FuseForest
import Canon.Lemmas.Jacobi.Wheeling.StrutGlue

/-!
# Gluing the legs of a colour kills its link relators

When the legs of a colour are glued in pairs among themselves, a link relator at this colour
goes to zero: if the leg `ℓ` is attached to the edge at `v` and `v` is then glued to `u`, the
result differs only in the cyclic order at the new vertex from the one with `v` and `u`
exchanged, and it closes the same circles.

## Main results

* `contract_fusedGraph_swap`: the two gluings are opposite.
* `wick_ofOpenSpace_eq_zero_of_mem_allLinkRelators`: gluing kills the link relators.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi Jacobi.Diagram Jacobi.GaussianParts

variable {S : Type} (D : TangleDiagram S) (ℓ : D.L)

/-- The graph of `D` with the leg `ℓ` attached to the edge at the leg `v`. -/
def fusedGraph (v : {l : D.L // l ≠ ℓ}) : Diagram (Option D.V) {l : D.L // l ≠ ℓ} :=
  (D.fuse v.1 ℓ v.2).graph

/-- The half-edges of the graph with `ℓ` attached at `v`, read in the graph with `ℓ` attached at
`u`, when the legs `v` and `u` are glued. -/
def fuseTransfer (v u : {l : D.L // l ≠ ℓ}) :
    HalfEdge (Option D.V) {l : D.L // l ≠ ℓ} → HalfEdge (Option D.V) {l : D.L // l ≠ ℓ} :=
  Sum.elim (fun a => Sum.inl (Equiv.swap (none, 0) (none, 2) a))
    fun l => if l = v ∨ l = u then Sum.inl (none, 2) else Sum.inr l

variable {D ℓ}

/-- The old half-edges are paired as before. -/
theorem fusedGraph_pair_emb (v : {l : D.L // l ≠ ℓ}) (x : HalfEdge D.V D.L) :
    (fusedGraph D ℓ v).pair (fuseEquiv v.1 ℓ v.2 (Sum.inl x)) =
      fuseEquiv v.1 ℓ v.2 (Sum.inl (D.graph.pair x)) :=
  D.fuse_pair_emb v.2 x

/-- Slot `0` of the new vertex is joined to the leg `v`. -/
theorem fusedGraph_pair_none_zero (v : {l : D.L // l ≠ ℓ}) :
    (fusedGraph D ℓ v).pair (Sum.inl (none, 0)) = Sum.inr v :=
  D.fuse_pair_none_zero v.2

/-- The leg `v` is joined to slot `0` of the new vertex. -/
theorem fusedGraph_pair_leg (v : {l : D.L // l ≠ ℓ}) :
    (fusedGraph D ℓ v).pair (Sum.inr v) = Sum.inl (none, 0) :=
  D.fuse_pair_leg v.2

/-- The transfer does not depend on the order of the two legs. -/
theorem fuseTransfer_comm (v u : {l : D.L // l ≠ ℓ}) :
    fuseTransfer D ℓ v u = fuseTransfer D ℓ u v := by
  funext z
  rcases z with a | l
  · rfl
  · simp only [fuseTransfer, Sum.elim_inr, or_comm]

section

variable {m : {l : D.L // l ≠ ℓ} → {l : D.L // l ≠ ℓ}} {v u : {l : D.L // l ≠ ℓ}}

/-- The half-edge at which an old half-edge is found in the two graphs. -/
theorem reach_fuseTransfer_fuseEquiv (hm : ∀ l, m (m l) = l) (hvu : m v = u) (hne : u ≠ v)
    (h : HalfEdge D.V D.L) :
    (fusedGraph D ℓ u).Reach m
      (fuseTransfer D ℓ v u (fuseEquiv v.1 ℓ v.2 (Sum.inl h)))
      (fuseEquiv u.1 ℓ u.2 (Sum.inl h)) := by
  have hne' : u.1 ≠ v.1 := fun e => hne (Subtype.ext e)
  rcases h with ⟨x, i⟩ | l
  · simp [fuseTransfer, Reach.refl, Equiv.swap_apply_of_ne_of_ne]
  by_cases hl : l = ℓ
  · subst hl
    simp [fuseTransfer, Reach.refl, Equiv.swap_apply_of_ne_of_ne]
  by_cases hlv : l = v.1
  · subst hlv
    rw [fuseEquiv_inl_inr_left, fuseEquiv_inl_inr_of_ne _ _ _ hl hne'.symm]
    have h1 : (fusedGraph D ℓ u).Reach m (Sum.inl (none, 0)) (Sum.inr u) := by
      have := reach_pair (fusedGraph D ℓ u) m (Sum.inl (none, 0))
      rwa [fusedGraph_pair_none_zero] at this
    have h2 := reach_legMap (fusedGraph D ℓ u) m (Sum.inr u)
    rw [legMap_inr, ← hvu, hm, hvu] at h2
    simpa [fuseTransfer, Equiv.swap_apply_right] using h1.trans h2
  by_cases hlu : l = u.1
  · subst hlu
    rw [fuseEquiv_inl_inr_left, fuseEquiv_inl_inr_of_ne _ _ _ hl hne']
    simp [fuseTransfer, Reach.refl]
  · rw [fuseEquiv_inl_inr_of_ne _ _ _ hl hlv, fuseEquiv_inl_inr_of_ne _ _ _ hl hlu]
    simp [fuseTransfer, Reach.refl, Subtype.ext_iff, hlv, hlu]

/-- Half-edges joined after gluing in one of the graphs are joined in the other. -/
theorem reach_fuseTransfer (hm : ∀ l, m (m l) = l) (hvu : m v = u) (hne : u ≠ v)
    {x y : HalfEdge (Option D.V) {l : D.L // l ≠ ℓ}} (h : (fusedGraph D ℓ v).Reach m x y) :
    (fusedGraph D ℓ u).Reach m (fuseTransfer D ℓ v u x) (fuseTransfer D ℓ v u y) := by
  induction h with
  | refl => exact Reach.refl _ _ _
  | @tail b c _ hbc ih =>
    refine ih.trans ?_
    rcases hbc with rfl | rfl
    · rcases D.fuse_cases v.2 b with ⟨z, rfl⟩ | rfl | rfl
      · rw [fusedGraph_pair_emb]
        refine (reach_fuseTransfer_fuseEquiv hm hvu hne z).trans (Reach.trans ?_
          ((reach_fuseTransfer_fuseEquiv hm hvu hne (D.graph.pair z)).symm hm))
        have := reach_pair (fusedGraph D ℓ u) m (fuseEquiv u.1 ℓ u.2 (Sum.inl z))
        rwa [fusedGraph_pair_emb] at this
      · rw [fusedGraph_pair_none_zero]
        simp [fuseTransfer, Reach.refl]
      · rw [show (⟨v.1, v.2⟩ : {l : D.L // l ≠ ℓ}) = v from rfl, fusedGraph_pair_leg]
        simp [fuseTransfer, Reach.refl]
    · rcases b with a | l
      · exact Reach.refl _ _ _
      by_cases hl : l = v ∨ l = u
      · have hl' : m l = v ∨ m l = u := by
          rcases hl with rfl | rfl
          · exact Or.inr hvu
          · exact Or.inl (by rw [← hvu, hm])
        simp [fuseTransfer, legMap, hl, hl', Reach.refl]
      · have hl' : ¬(m l = v ∨ m l = u) := by
          rintro (h | h)
          · exact hl (Or.inr (by rw [← hvu, ← h, hm]))
          · exact hl (Or.inl (Function.LeftInverse.injective hm (h.trans hvu.symm)))
        simpa [fuseTransfer, legMap, hl, hl'] using reach_legMap (fusedGraph D ℓ u) m (Sum.inr l)

/-- A half-edge that the gluing leaves alone is sent to such a half-edge. -/
theorem legMap_fuseTransfer_of_fixed {z : HalfEdge (Option D.V) {l : D.L // l ≠ ℓ}}
    (hz : legMap m z = z) :
    legMap m (fuseTransfer D ℓ v u z) = fuseTransfer D ℓ v u z := by
  rcases z with a | l
  · rfl
  · simp only [fuseTransfer, Sum.elim_inr]
    split_ifs
    · rfl
    · exact hz

/-- A circle does not pass through the two legs, and is kept by the transfer. -/
theorem fuseTransfer_of_onCircle (hm : ∀ l, m (m l) = l) (hvu : m v = u)
    {z : HalfEdge (Option D.V) {l : D.L // l ≠ ℓ}} (hz : OnCircle (fusedGraph D ℓ v) m z) :
    fuseTransfer D ℓ v u z = z := by
  obtain ⟨l, rfl⟩ := hz.exists_leg
  have h1 : (fusedGraph D ℓ v).Reach m (Sum.inr v) (Sum.inl (none, 0)) := by
    have := reach_pair (fusedGraph D ℓ v) m (Sum.inr v)
    rwa [fusedGraph_pair_leg] at this
  simp only [fuseTransfer, Sum.elim_inr]
  rw [if_neg]
  rintro (rfl | rfl)
  · exact hz _ h1 rfl
  · have h2 := reach_legMap (fusedGraph D ℓ v) m (Sum.inr (m v))
    rw [legMap_inr, hm, hvu] at h2
    exact hz _ (h2.trans h1) rfl

/-- A circle in one of the graphs is a circle in the other. -/
theorem OnCircle.fusedGraph_swap (hm : ∀ l, m (m l) = l) (hvu : m v = u) (hne : u ≠ v)
    {z : HalfEdge (Option D.V) {l : D.L // l ≠ ℓ}} (hz : OnCircle (fusedGraph D ℓ v) m z) :
    OnCircle (fusedGraph D ℓ u) m z := by
  intro y hy hfix
  have h := reach_fuseTransfer hm (by rw [← hvu, hm]) hne.symm hy
  rw [fuseTransfer_comm u v, fuseTransfer_of_onCircle hm hvu hz] at h
  exact hz _ h (legMap_fuseTransfer_of_fixed hfix)

/-- The half-edges joined to a circle stay joined to it. -/
theorem joinClass_fusedGraph_subset (hm : ∀ l, m (m l) = l) (hvu : m v = u) (hne : u ≠ v)
    {z : HalfEdge (Option D.V) {l : D.L // l ≠ ℓ}} (hz : OnCircle (fusedGraph D ℓ v) m z) :
    joinClass (fusedGraph D ℓ v) m z ⊆ joinClass (fusedGraph D ℓ u) m z := by
  intro y hy
  have h := reach_fuseTransfer hm hvu hne hy
  rwa [fuseTransfer_of_onCircle hm hvu hz,
    fuseTransfer_of_onCircle hm hvu (hz.of_reach hy)] at h

/-- The two gluings close the same circles. -/
theorem loopClasses_fusedGraph_subset (hm : ∀ l, m (m l) = l) (hvu : m v = u) (hne : u ≠ v) :
    loopClasses (fusedGraph D ℓ v) m ⊆ loopClasses (fusedGraph D ℓ u) m := by
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨z, hz.fusedGraph_swap hm hvu hne, (joinClass_fusedGraph_subset hm hvu hne hz).antisymm
    (joinClass_fusedGraph_subset hm (by rw [← hvu, hm]) hne.symm
      (hz.fusedGraph_swap hm hvu hne))⟩

/-- The two glued graphs differ by the order at the new vertex. -/
theorem glue_fusedGraph_swap [DecidableEq D.V] [DecidableEq D.L] [Fintype D.L] [Finite D.V]
    (hm : ∀ l, m (m l) = l) (hvu : m v = u) (hne : u ≠ v) :
    (fusedGraph D ℓ u).glue m ((fusedGraph D ℓ u).glueValid_of_involutive hm) =
      ((fusedGraph D ℓ v).glue m ((fusedGraph D ℓ v).glueValid_of_involutive hm)).conj
        (Equiv.swap (Sum.inl (none, 0)) (Sum.inl (none, 2))) := by
  have key : ∀ a : HalfEdge (Option D.V) {l // m l = l},
      glueIncl m (Equiv.swap (Sum.inl (none, 0)) (Sum.inl (none, 2)) a) =
        fuseTransfer D ℓ v u (glueIncl m a) := by
    rintro (a | ⟨l, hl⟩)
    · rw [← Sum.inl_injective.map_swap]
      rfl
    · rw [Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl Sum.inr_ne_inl]
      simp only [glueIncl, fuseTransfer, Sum.map_inr, Sum.elim_inr]
      rw [if_neg]
      rintro (rfl | rfl)
      · exact hne (hvu.symm.trans hl)
      · exact hne (hl.symm.trans (by rw [← hvu, hm]))
  refine glue_eq_map_of_reach _ hm _ _ _ fun a => ?_
  rw [key, key]
  refine reach_fuseTransfer hm hvu hne ?_
  rw [glueIncl_glue_pair]
  exact reach_glueEnd _ _ _

end

/-- **Two gluings of a link relator cancel**: the leg `ℓ` attached at `v` and the leg `ℓ`
attached at `u`, when `v` is glued to `u`. -/
theorem contract_fusedGraph_swap {k : Type*} [CommRing k] [Fintype D.V] [Fintype D.L]
    [DecidableEq D.L] (δ : k) {m : {l : D.L // l ≠ ℓ} → {l : D.L // l ≠ ℓ}}
    (hm : ∀ l, m (m l) = l) {v u : {l : D.L // l ≠ ℓ}} (hvu : m v = u) (hne : u ≠ v) :
    Space.contract k δ m hm ((fusedGraph D ℓ u).cls k) =
      - Space.contract k δ m hm ((fusedGraph D ℓ v).cls k) := by
  classical
  rw [Space.contract_cls, Space.contract_cls, glueLoops_eq_ncard_loopClasses hm,
    glueLoops_eq_ncard_loopClasses hm, glue_fusedGraph_swap hm hvu hne,
    Diagram.cls_swap_slots _ _ (by decide : (0 : Fin 3) ≠ 2), smul_neg,
    (loopClasses_fusedGraph_subset hm hvu hne).antisymm
      (loopClasses_fusedGraph_subset hm (by rw [← hvu, hm]) hne.symm)]

/-- **Gluing kills the link relators**: if the weight pairs the colour `s` with itself only, a
link relator at `s` glued along the colours in `T` is zero. -/
theorem wick_ofOpenSpace_eq_zero_of_mem_allLinkRelators {C T : Type} (δ : ℚ) (w : Sym2 T → ℚ)
    {s : T} (hw : ∀ t, t ≠ s → w s(s, t) = 0)
    {x : TangleSpace ℚ (fun _ : C ⊕ T => SiteKind.asterisk)}
    (hx : x ∈ allLinkRelators (fun _ : C ⊕ T => SiteKind.asterisk) (Sum.inr s)) :
    DiagramSpace.wick δ w (ofOpenSpace (C ⊕ T) x) = 0 := by
  classical
  induction hx using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => simp only [map_add, ha, hb, add_zero]
  | smul r a _ ha => simp only [map_smul, ha, smul_zero]
  | mem x hx =>
    obtain ⟨D, ℓ, rfl⟩ := hx
    set col : {l : D.L // l ≠ ℓ} → C ⊕ T := fun l => D.site l.1 with hcol
    have hterm : ∀ v : {l : D.L // l ≠ ℓ},
        ofOpenSpace (C ⊕ T) (TangleSpace.of ℚ _ (D.fuse v.1 ℓ v.2)) =
          DiagramSpace.of ℚ (fusedGraph D ℓ v) col := fun v => by
      rw [ofOpenSpace_of]
      exact congrArg (DiagramSpace.of ℚ (fusedGraph D ℓ v)) (funext fun l => D.fuse_site v.2 l)
    simp only [TangleSpace.linkRelator, ← Finset.sum_filter, map_sum, hterm, DiagramSpace.wick_apply,
      DiagramSpace.glueExp_of, DiagramSpace.glueExpAt_apply, map_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [← Finset.smul_sum]
    by_cases hfree : ∃ l, m.1 l = l ∧ ∃ t, col l = Sum.inr t
    · obtain ⟨l, hl, t, ht⟩ := hfree
      rw [Finset.sum_eq_zero fun v _ => DiagramSpace.keepLeft_ofSpace_inr
        (fun y : {l // m.1 l = l} => col y.1) (l := ⟨l, hl⟩) ht _, smul_zero]
    by_cases hweight : pairWeight
        (fun z => DiagramSpace.rightWeight w (z.map col)) m.1 = 0
    · rw [hweight, zero_smul]
    push Not at hfree
    have hmem : ∀ v : {l : D.L // l ≠ ℓ},
        v.1 ∈ D.legs (Sum.inr s) ↔ col v = Sum.inr s := fun v =>
      ⟨fun h => TangleDiagram.site_eq_of_mem D h, fun h => h ▸ D.mem_legs_site v.1⟩
    have hpair : ∀ v, col v = Sum.inr s → m.1 v ≠ v ∧ col (m.1 v) = Sum.inr s := fun v hv => by
      have h1 : m.1 v ≠ v := fun e => hfree v e s hv
      refine ⟨h1, ?_⟩
      by_contra h2
      refine hweight (Finset.prod_eq_zero (mk_mem_movedPairs h1) ?_)
      rw [Sym2.map_mk, hv]
      rcases hc : col (m.1 v) with c | t
      · simp
      · rw [DiagramSpace.rightWeight_inr]
        exact hw t fun e => h2 (by rw [hc, e])
    refine smul_eq_zero_of_right _ (Finset.sum_involution (fun v _ => m.1 v)
      (fun v hv => ?_) (fun v hv _ => ?_) (fun v hv => ?_) fun v _ => m.2 v)
    all_goals rw [Finset.mem_filter, hmem] at hv
    · rw [contract_fusedGraph_swap δ m.2 rfl (hpair v hv.2).1, map_neg, map_neg, add_neg_cancel]
    · exact (hpair v hv.2).1
    · rw [Finset.mem_filter, hmem]
      exact ⟨Finset.mem_univ _, (hpair v hv.2).2⟩

end FiniteTypeFoundations

end
