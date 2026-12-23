import Canon.FiniteTypeFoundations.SymplecticJacobi.Product
import Canon.Lemmas.FiniteTypeFoundations.SymplecticJacobi.Terms
import Canon.Lemmas.Jacobi.Connected
import Canon.Lemmas.Jacobi.GaussianParts.Glued

/-!
# Degrees and connectedness in the product of symplectic Jacobi diagrams

Gluing keeps the trivalent vertices, and gluing at least one pair of legs between two connected
graphs gives a connected graph.

## Main results

* `SymplecticJacobi.Space.star_mem_degreePart`: the product adds internal degrees.
* `SymplecticJacobi.Space.bracket_mem_connectedPart`: the connected part is closed under the
  bracket.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi

section gluedComponents

variable {V W L M : Type} [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L]
variable {G : Diagram V L} {m : L → L}

open Classical in
/-- The vertex of the glued graph at which a vertex or leg of the graph before gluing ends up: a
glued leg goes to the trivalent vertex next to it. -/
def gluedVertex (hG : G.LegsOnVertices) (m : L → L) : V ⊕ L → V ⊕ {l // m l = l}
  | Sum.inl v => Sum.inl v
  | Sum.inr l => if h : m l = l then Sum.inr ⟨l, h⟩ else Sum.inl (hG l).choose.1

/-- The glued graph pairs the ends of a chain of edges. -/
theorem glue_pair_of_reach (hm : ∀ l, m (m l) = l) (h : G.GlueValid m)
    {x y : HalfEdge V {l // m l = l}} (hne : x ≠ y)
    (hr : G.Reach m (Diagram.glueIncl m x) (Diagram.glueIncl m y)) :
    (G.glue m h).pair x = y := by
  refine Diagram.glueIncl_injective m ?_
  rw [Diagram.glueIncl_glue_pair]
  exact G.glueEnd_eq_of_reach hm (Diagram.legMap_glueIncl m x) (Diagram.legMap_glueIncl m y)
    (fun e => hne (Diagram.glueIncl_injective m e.symm)) hr

/-- An edge of the graph joins one component of the glued graph. -/
theorem linked_gluedVertex_pair (hG : G.LegsOnVertices) (hm : ∀ l, m (m l) = l)
    (h : G.GlueValid m) (x : HalfEdge V L) :
    (G.glue m h).Linked (gluedVertex hG m (Diagram.vertexOf x))
      (gluedVertex hG m (Diagram.vertexOf (G.pair x))) := by
  have key : ∀ (p : V × Fin 3) (l : L), G.pair (Sum.inr l) = Sum.inl p →
      (G.glue m h).Linked (Sum.inl p.1) (gluedVertex hG m (Sum.inr l)) := by
    intro p l hp
    by_cases hl : m l = l
    · rw [gluedVertex, dif_pos hl]
      have hpair : (G.glue m h).pair (Sum.inl p) = Sum.inr ⟨l, hl⟩ :=
        glue_pair_of_reach hm h Sum.inl_ne_inr (by
          change G.Reach m (Sum.inl p) (Sum.inr l)
          rw [← show G.pair (Sum.inl p) = Sum.inr l by rw [← hp, G.pair_pair]]
          exact Diagram.reach_pair G m _)
      have := (G.glue m h).linked_pair (Sum.inl p)
      rwa [hpair] at this
    · rw [gluedVertex, dif_neg hl]
      exact Diagram.Linked.of_eq (congrArg Sum.inl (congrArg Prod.fst
        (Sum.inl_injective (hp.symm.trans (hG l).choose_spec))))
  rcases x with p | l
  · rcases hp : G.pair (Sum.inl p) with q | l
    · have hpair : (G.glue m h).pair (Sum.inl p) = Sum.inl q :=
        glue_pair_of_reach hm h
          (fun e => G.pair_ne (Sum.inl p) (hp.trans (congrArg Sum.inl (Sum.inl_injective e).symm)))
          (by
          change G.Reach m (Sum.inl p) (Sum.inl q)
          rw [← hp]
          exact Diagram.reach_pair G m _)
      have := (G.glue m h).linked_pair (Sum.inl p)
      rwa [hpair] at this
    · exact key p l (by rw [← hp, G.pair_pair])
  · obtain ⟨p, hp⟩ := hG l
    rw [hp]
    exact (key p l hp).symm

/-- A component of the graph stays in one component of the glued graph. -/
theorem linked_gluedVertex (hG : G.LegsOnVertices) (hm : ∀ l, m (m l) = l) (h : G.GlueValid m)
    {a b : V ⊕ L} (hab : G.Linked a b) :
    (G.glue m h).Linked (gluedVertex hG m a) (gluedVertex hG m b) := by
  induction hab with
  | refl => exact Diagram.Linked.refl _ _
  | tail _ hbc ih =>
    obtain ⟨x, rfl, rfl⟩ := hbc
    exact ih.trans (linked_gluedVertex_pair hG hm h x)

/-- Two glued legs lie in one component of the glued graph. -/
theorem linked_gluedVertex_glued (hG : G.LegsOnVertices) (hm : ∀ l, m (m l) = l)
    (h : G.GlueValid m) {l : L} (hl : m l ≠ l) :
    (G.glue m h).Linked (gluedVertex hG m (Sum.inr l)) (gluedVertex hG m (Sum.inr (m l))) := by
  have hl' : m (m l) ≠ m l := fun e => hl (e.symm.trans (hm l))
  rw [gluedVertex, dif_neg hl, gluedVertex, dif_neg hl']
  have hp := (hG l).choose_spec
  have hq := (hG (m l)).choose_spec
  set p := (hG l).choose
  set q := (hG (m l)).choose
  have hpq : p ≠ q := fun e => hl (Sum.inr_injective (G.pair.injective
    (hq.trans (by rw [hp, e]))))
  have hpair : (G.glue m h).pair (Sum.inl p) = Sum.inl q :=
    glue_pair_of_reach hm h (fun e => hpq (Sum.inl_injective e)) (by
      change G.Reach m (Sum.inl p) (Sum.inl q)
      have e1 : G.pair (Sum.inl p) = Sum.inr l := by rw [← hp, G.pair_pair]
      rw [← hq]
      refine (Diagram.reach_pair G m (Sum.inl p)).trans ?_
      rw [e1]
      exact (Diagram.reach_legMap G m _).trans (Diagram.reach_pair G m _))
  have := (G.glue m h).linked_pair (Sum.inl p)
  rwa [hpair] at this

/-- **Two connected graphs glued along a pair of legs between them form a connected graph.** -/
theorem connected_glue_sum [Fintype W] [DecidableEq W] [Fintype M] [DecidableEq M]
    {D : Diagram V L} {E : Diagram W M} (hD : D.LegsOnVertices) (hE : E.LegsOnVertices)
    (cD : D.Connected) (cE : E.Connected) {m : L ⊕ M → L ⊕ M} (hm : ∀ l, m (m l) = l)
    (h : (D.sum E).GlueValid m) {a : L} {b : M} (hab : m (Sum.inl a) = Sum.inr b) :
    ((D.sum E).glue m h).Connected := by
  have hG : (D.sum E).LegsOnVertices := hD.sum hE
  have hab' := linked_gluedVertex_glued hG hm h (l := Sum.inl a) (by rw [hab]; simp)
  rw [hab] at hab'
  have hl : ∀ z : V ⊕ L, ((D.sum E).glue m h).Linked
      (gluedVertex hG m (Sum.map Sum.inl Sum.inl z))
      (gluedVertex hG m (Sum.inr (Sum.inl a))) := fun z => by
    refine linked_gluedVertex hG hm h ?_
    obtain ⟨x, rfl⟩ := Diagram.exists_vertexOf_eq z
    rw [← Diagram.vertexOf_sumEquiv_inl (W := W) (M := M)]
    exact Diagram.Linked.map (fun x => Diagram.sumEquiv V W L M (Sum.inl x))
      (fun x => Diagram.sum_pair_inl D E x)
      (fun x y e => Diagram.Linked.of_eq (by
        rw [Diagram.vertexOf_sumEquiv_inl, Diagram.vertexOf_sumEquiv_inl, e]))
      (cD.2 _ (Sum.inr a)) x (Sum.inr a) rfl rfl
  have hr : ∀ z : W ⊕ M, ((D.sum E).glue m h).Linked
      (gluedVertex hG m (Sum.map Sum.inr Sum.inr z))
      (gluedVertex hG m (Sum.inr (Sum.inl a))) := fun z => by
    refine (linked_gluedVertex hG hm h ?_).trans hab'.symm
    obtain ⟨x, rfl⟩ := Diagram.exists_vertexOf_eq z
    rw [← Diagram.vertexOf_sumEquiv_inr (V := V) (L := L)]
    exact Diagram.Linked.map (fun x => Diagram.sumEquiv V W L M (Sum.inr x))
      (fun x => Diagram.sum_pair_inr D E x)
      (fun x y e => Diagram.Linked.of_eq (by
        rw [Diagram.vertexOf_sumEquiv_inr, Diagram.vertexOf_sumEquiv_inr, e]))
      (cE.2 _ (Sum.inr b)) x (Sum.inr b) rfl rfl
  have hall : ∀ z, ((D.sum E).glue m h).Linked z (gluedVertex hG m (Sum.inr (Sum.inl a))) := by
    rintro ((v | w) | ⟨l | l, hl'⟩)
    · exact hl (Sum.inl v)
    · exact hr (Sum.inl w)
    · have := hl (Sum.inr l)
      simpa [gluedVertex, hl'] using this
    · have := hr (Sum.inr l)
      simpa [gluedVertex, hl'] using this
  exact ⟨⟨gluedVertex hG m (Sum.inr (Sum.inl a))⟩, fun x y => (hall x).trans (hall y).symm⟩

end gluedComponents

namespace SymplecticJacobi

namespace Space

variable {H : Type} [AddCommGroup H] [Module ℚ H] (ω : H →ₗ[ℚ] H →ₗ[ℚ] ℚ)
variable {L M : Type} [Fintype L] [DecidableEq L] [Fintype M] [DecidableEq M]

/-- A graph with `k` trivalent vertices and coloured legs has internal degree `k`. -/
theorem ofSpace_cls_mem_degreePart {V : Type} [Fintype V] (c : L → H) (D : Diagram V L) {k : ℕ}
    (hk : Fintype.card V = k) : ofSpace c (D.cls ℚ) ∈ degreePart H k := by
  subst hk
  rw [ofSpace_eq_fin c (Fintype.equivFin L), Diagram.cls, Jacobi.Space.relabelLegs_of,
    ofSpace_of]
  exact Submodule.subset_span ⟨_, _, _, rfl⟩

/-- A connected graph with `k` trivalent vertices and coloured legs is in the connected part. -/
theorem ofSpace_cls_mem_connectedPart {V : Type} [Fintype V] (c : L → H) {D : Diagram V L}
    (hD : D.Connected) {k : ℕ} (hk : Fintype.card V = k) :
    ofSpace c (D.cls ℚ) ∈ connectedPart H k := by
  subst hk
  rw [ofSpace_eq_fin c (Fintype.equivFin L), Diagram.cls, Jacobi.Space.relabelLegs_of,
    ofSpace_of]
  exact Submodule.subset_span ⟨_, _, _, (hD.relabel _).relabelLegs _, rfl⟩

/-- The gluing of no pair is the graph itself. -/
theorem glueTerm_empty (c : L → H) (x : Jacobi.Space ℚ L) :
    glueTerm c (PairSet.empty L) x = ofSpace c x := by
  have h : ∀ (f : L → L) (hf : ∀ l, f (f l) = l), f = id →
      ofSpace (fun l : {l // f l = l} => c l.1) (Jacobi.Space.contract ℚ 0 f hf x) =
        ofSpace c x := by
    rintro f hf rfl
    rw [contract_id, ofSpace_relabelLegs]
    rfl
  exact h _ _ (funext PairSet.empty_partner)

/-- The product of two diagrams has the sum of their degrees, and differs from their disjoint
union by connected graphs when both are connected. -/
theorem star_ofFin_mem {a l b m : ℕ} (D : Diagram (Fin a) (Fin l)) (c : Fin l → H)
    (E : Diagram (Fin b) (Fin m)) (d : Fin m → H) (hD : D.LegsOnVertices)
    (hE : E.LegsOnVertices) :
    star ω (ofFin D c) (ofFin E d) ∈ degreePart H (a + b) ∧
      (D.Connected → E.Connected →
        star ω (ofFin D c) (ofFin E d) -
          ofSpace (Sum.elim c d) ((D.sum E).cls ℚ) ∈ connectedPart H (a + b)) := by
  classical
  have hG : (D.sum E).LegsOnVertices := hD.sum hE
  have hterm : ∀ P : PairSet (Fin l ⊕ Fin m), glueTerm (Sum.elim c d) P ((D.sum E).cls ℚ) =
      ofSpace (fun x : {x // P.partner x = x} => Sum.elim c d x.1)
        (((D.sum E).glue P.partner ((D.sum E).glueValid_of_involutive P.partner_partner)).cls ℚ) :=
    fun P => by
      rw [glueTerm, LinearMap.comp_apply,
        Jacobi.Space.contract_cls_of_legsOnVertices hG P.partner_partner]
  have hcard : Fintype.card (Fin a ⊕ Fin b) = a + b := by simp
  rw [star_ofFin_union ω D hD c E hE d, contraction, LinearMap.sum_apply]
  simp only [LinearMap.smul_apply]
  refine ⟨Submodule.sum_mem _ fun P _ => Submodule.smul_mem _ _ ?_, fun cD cE => ?_⟩
  · rw [hterm]
    exact ofSpace_cls_mem_degreePart _ _ hcard
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (PairSet.empty (Fin l ⊕ Fin m))),
      pairWeight_empty, one_smul, glueTerm_empty, add_sub_cancel_left]
    refine Submodule.sum_mem _ fun P hP => ?_
    by_cases hw : pairWeight ω (precedingHalf leftBeforeRight) (Sum.elim c d) P = 0
    · rw [hw, zero_smul]
      exact zero_mem _
    obtain ⟨p, hp⟩ : P.pairs.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h0 =>
      (Finset.mem_erase.mp hP).1 (PairSet.ext h0)
    have hne := Finset.prod_ne_zero_iff.mp hw p hp
    obtain ⟨⟨x | x, y | y⟩, hp⟩ : ∃ q, q ∈ P.pairs := ⟨p, hp⟩
    all_goals
      have hne := Finset.prod_ne_zero_iff.mp hw _ hp
      simp [precedingHalf_leftBeforeRight] at hne
    refine Submodule.smul_mem _ _ ?_
    rw [hterm]
    exact ofSpace_cls_mem_connectedPart _
      (connected_glue_sum hD hE cD cE P.partner_partner _ (P.partner_fst hp)) hcard

/-- **The product adds internal degrees.** -/
theorem star_mem_degreePart {a b : ℕ} {x y : Space H} (hx : x ∈ degreePart H a)
    (hy : y ∈ degreePart H b) : star ω x y ∈ degreePart H (a + b) := by
  refine Submodule.span_induction (p := fun x _ => star ω x y ∈ degreePart H (a + b)) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨l, D, c, rfl⟩
    refine Submodule.span_induction
      (p := fun y _ => star ω (ofFin D c) y ∈ degreePart H (a + b)) ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨m, E, d, rfl⟩
      by_cases hD : D.LegsOnVertices
      swap
      · simp [ofFin_eq_zero hD]
      by_cases hE : E.LegsOnVertices
      swap
      · simp [ofFin_eq_zero hE]
      exact (star_ofFin_mem ω D c E d hD hE).1
    · simp
    · intro p q _ _ hp hq; simpa using add_mem hp hq
    · intro r p _ hp; simpa using Submodule.smul_mem _ r hp
  · simp
  · intro p q _ _ hp hq; simpa using add_mem hp hq
  · intro r p _ hp; simpa using Submodule.smul_mem _ r hp

/-- The bracket adds internal degrees. -/
theorem bracket_mem_degreePart {a b : ℕ} {x y : Space H} (hx : x ∈ degreePart H a)
    (hy : y ∈ degreePart H b) : bracket ω x y ∈ degreePart H (a + b) := by
  rw [bracket_apply]
  exact sub_mem (star_mem_degreePart ω hx hy)
    (Nat.add_comm b a ▸ star_mem_degreePart ω hy hx)

/-- The disjoint union does not depend on the order of the two graphs. -/
theorem ofSpace_sum_comm {a l b m : ℕ} (D : Diagram (Fin a) (Fin l)) (c : Fin l → H)
    (E : Diagram (Fin b) (Fin m)) (d : Fin m → H) :
    ofSpace (Sum.elim d c) ((E.sum D).cls ℚ) = ofSpace (Sum.elim c d) ((D.sum E).cls ℚ) := by
  rw [← Jacobi.Space.union_cls_cls, ← Jacobi.Space.union_cls_cls, ← Jacobi.Space.union_comm,
    ofSpace_relabelLegs]
  congr 2
  funext u
  rcases u with u | u <;> rfl

/-- **The connected part is closed under the bracket.** -/
theorem bracket_mem_connectedPart {a b : ℕ} {x y : Space H} (hx : x ∈ connectedPart H a)
    (hy : y ∈ connectedPart H b) : bracket ω x y ∈ connectedPart H (a + b) := by
  refine Submodule.span_induction
    (p := fun x _ => bracket ω x y ∈ connectedPart H (a + b)) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨l, D, c, cD, rfl⟩
    refine Submodule.span_induction
      (p := fun y _ => bracket ω (ofFin D c) y ∈ connectedPart H (a + b)) ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨m, E, d, cE, rfl⟩
      by_cases hD : D.LegsOnVertices
      swap
      · simp [ofFin_eq_zero hD]
      by_cases hE : E.LegsOnVertices
      swap
      · simp [ofFin_eq_zero hE]
      have h1 := (star_ofFin_mem ω D c E d hD hE).2 cD cE
      have h2 := (star_ofFin_mem ω E d D c hE hD).2 cE cD
      rw [ofSpace_sum_comm D c E d, Nat.add_comm b a] at h2
      have h := sub_mem h1 h2
      rwa [sub_sub_sub_cancel_right, ← bracket_apply] at h
    · simp
    · intro p q _ _ hp hq; simpa using add_mem hp hq
    · intro r p _ hp; simpa using Submodule.smul_mem _ r hp
  · simp
  · intro p q _ _ hp hq; simpa using add_mem hp hq
  · intro r p _ hp; simpa using Submodule.smul_mem _ r hp

/-- The whole connected part is closed under the bracket. -/
theorem bracket_mem_connected {x y : Space H} (hx : x ∈ connected H) (hy : y ∈ connected H) :
    bracket ω x y ∈ connected H := by
  refine Submodule.iSup_induction _ (motive := fun x => bracket ω x y ∈ connected H) hx
    (fun a x hx => ?_) (by simp) fun p q hp hq => by simpa using add_mem hp hq
  refine Submodule.iSup_induction _ (motive := fun y => bracket ω x y ∈ connected H) hy
    (fun b y hy => ?_) (by simp) fun p q hp hq => by simpa using add_mem hp hq
  exact Submodule.mem_iSup_of_mem _ (bracket_mem_connectedPart ω hx hy)

end Space

end SymplecticJacobi

end FiniteTypeFoundations

end
