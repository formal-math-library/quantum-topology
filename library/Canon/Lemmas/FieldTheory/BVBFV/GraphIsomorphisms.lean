/-
Isomorphisms of Feynman graphs and the sum over isomorphism classes.
-/
import Canon.FieldTheory.BVBFV.FeynmanGraph

/-!
# Isomorphisms of Feynman graphs

The vertices of a Feynman graph are numbered, and each bulk vertex carries a monomial of the
interaction.  Its oriented graph forgets both.  The sum of a quantity over all Feynman graphs with
`k` bulk vertices, divided by `k!`, is a sum over the isomorphism classes of oriented graphs, each
divided by the number of its automorphisms: the quantity does not depend on the numbers, and the
oriented graph is decorated in all ways by monomials at its bulk vertices.

## Main definitions

* `Supplements.FeynmanDiagram.Iso`: the isomorphisms of the oriented graphs.
* `Supplements.FeynmanDiagram.relabel`: a graph with its bulk vertices renumbered.

## Main results

* `Supplements.sum_eq_sum_isomorphismClasses`: **the sum over isomorphism classes.**

This file contains lemmas and auxiliary definitions only.
-/

open Function
open scoped Manifold ContDiff

noncomputable section

namespace Supplements

open BVBFV BVBFV.FeynmanGraph

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] {ι : Type} {s : ι → ℤ} {V : BFLikeTheory n M s} {k m : ℕ}
  {J : Fin m → Bool × List ι}

/-- The half-edges after renumbering the bulk vertices. -/
def relabelHalfEdge (τ : Fin k → V.Monomial) (p : Equiv.Perm (Fin k)) :
    HalfEdge V (τ ∘ p) J ≃ HalfEdge V τ J :=
  Equiv.sumCongr (Equiv.sigmaCongrLeft (β := fun v => Fin (V.arity (τ v))) p) (Equiv.refl _)

theorem field_relabelHalfEdge (τ : Fin k → V.Monomial) (p : Equiv.Perm (Fin k))
    (h : HalfEdge V (τ ∘ p) J) : (relabelHalfEdge τ p h).field = h.field := by
  rcases h with h | h <;> rfl

theorem vertex_relabelHalfEdge (τ : Fin k → V.Monomial) (p : Equiv.Perm (Fin k))
    (h : HalfEdge V (τ ∘ p) J) : (relabelHalfEdge τ p h).vertex = h.vertex.map p id := by
  rcases h with h | h <;> rfl

namespace FeynmanDiagram

/-- An **isomorphism of the oriented graphs** of two Feynman graphs: bijections of the bulk
vertices, the boundary vertices and the half-edges that preserve the directions, the edges and the
leaves.  It need not respect the monomials at the bulk vertices. -/
@[ext]
structure Iso (Γ Γ' : FeynmanDiagram V k J) where
  /-- The bijection of the bulk vertices. -/
  vertex : Equiv.Perm (Fin k)
  /-- The bijection of the boundary vertices. -/
  boundary : Equiv.Perm (Fin m)
  /-- The bijection of the half-edges. -/
  halfEdge : HalfEdge V Γ.monomial J ≃ HalfEdge V Γ'.monomial J
  /-- A half-edge stays at its vertex. -/
  vertex_halfEdge (h : HalfEdge V Γ.monomial J) :
    (halfEdge h).vertex = h.vertex.map vertex boundary
  /-- Outgoing half-edges stay outgoing. -/
  isLeft_halfEdge (h : HalfEdge V Γ.monomial J) :
    (halfEdge h).field.isLeft = h.field.isLeft
  /-- Edges go to edges and leaves to leaves. -/
  partner_halfEdge (h : HalfEdge V Γ.monomial J) :
    Γ'.partner (halfEdge h) = (Γ.partner h).map halfEdge

namespace Iso

variable {Γ Γ' Γ'' : FeynmanDiagram V k J}

instance : Finite (Iso Γ Γ') :=
  Finite.of_injective (fun φ => (φ.vertex, φ.boundary, φ.halfEdge)) fun φ ψ h => by
    simp only [Prod.mk.injEq] at h
    exact Iso.ext h.1 h.2.1 h.2.2

/-- The identity. -/
@[simps]
def refl (Γ : FeynmanDiagram V k J) : Iso Γ Γ where
  vertex := 1
  boundary := 1
  halfEdge := Equiv.refl _
  vertex_halfEdge h := by rcases h with h | h <;> rfl
  isLeft_halfEdge _ := rfl
  partner_halfEdge h := by simp

/-- The composite. -/
@[simps]
def trans (φ : Iso Γ Γ') (ψ : Iso Γ' Γ'') : Iso Γ Γ'' where
  vertex := φ.vertex.trans ψ.vertex
  boundary := φ.boundary.trans ψ.boundary
  halfEdge := φ.halfEdge.trans ψ.halfEdge
  vertex_halfEdge h := by
    rw [Equiv.trans_apply, ψ.vertex_halfEdge, φ.vertex_halfEdge, Sum.map_map]
    rfl
  isLeft_halfEdge h := (ψ.isLeft_halfEdge _).trans (φ.isLeft_halfEdge h)
  partner_halfEdge h := by
    rw [Equiv.trans_apply, ψ.partner_halfEdge, φ.partner_halfEdge, Option.map_map]
    rfl

/-- The inverse. -/
@[simps]
def symm (φ : Iso Γ Γ') : Iso Γ' Γ where
  vertex := φ.vertex.symm
  boundary := φ.boundary.symm
  halfEdge := φ.halfEdge.symm
  vertex_halfEdge h := by
    obtain ⟨h, rfl⟩ := φ.halfEdge.surjective h
    rw [φ.vertex_halfEdge, Equiv.symm_apply_apply, Sum.map_map]
    simp
  isLeft_halfEdge h := by
    rw [← φ.isLeft_halfEdge, Equiv.apply_symm_apply]
  partner_halfEdge h := by
    obtain ⟨h, rfl⟩ := φ.halfEdge.surjective h
    rw [φ.partner_halfEdge, Equiv.symm_apply_apply, Option.map_map]
    simp

/-- Isomorphic graphs are both connected or both not. -/
theorem isConnected_iff (φ : Iso Γ Γ') : Γ.IsConnected ↔ Γ'.IsConnected := by
  have key {Γ Γ' : FeynmanDiagram V k J} (φ : Iso Γ Γ') {a b : Fin k ⊕ Fin m}
      (e : ∃ h h', Γ.partner h = some h' ∧ h.vertex = a ∧ h'.vertex = b) :
      ∃ h h', Γ'.partner h = some h' ∧ h.vertex = a.map φ.vertex φ.boundary ∧
        h'.vertex = b.map φ.vertex φ.boundary := by
    obtain ⟨h, h', e, rfl, rfl⟩ := e
    exact ⟨φ.halfEdge h, φ.halfEdge h', (φ.partner_halfEdge h).trans (congrArg _ e),
      φ.vertex_halfEdge h, φ.vertex_halfEdge h'⟩
  have key' (a b : Fin k ⊕ Fin m) : (∃ h h', Γ'.partner h = some h' ∧
      h.vertex = a.map φ.vertex φ.boundary ∧ h'.vertex = b.map φ.vertex φ.boundary) ↔
      ∃ h h', Γ.partner h = some h' ∧ h.vertex = a ∧ h'.vertex = b :=
    ⟨fun e => by simpa using key φ.symm e, key φ⟩
  refine SimpleGraph.Iso.connected_iff ⟨φ.vertex.sumCongr φ.boundary, fun {a b} => ?_⟩
  simp only [SimpleGraph.fromRel_adj, ne_eq, EmbeddingLike.apply_eq_iff_eq]
  exact and_congr_right fun _ => or_congr (key' a b) (key' b a)

/-- The isomorphisms from a graph to isomorphic ones. -/
def congrRight (Γ : FeynmanDiagram V k J) (φ : Iso Γ' Γ'') : Iso Γ Γ' ≃ Iso Γ Γ'' where
  toFun ψ := ψ.trans φ
  invFun ψ := ψ.trans φ.symm
  left_inv ψ := by ext <;> simp
  right_inv ψ := by ext <;> simp

end Iso

/-- A graph with its bulk vertices renumbered: `a` is the old vertex `p a`. -/
@[simps monomial]
def relabel (p : Equiv.Perm (Fin k)) (Γ : FeynmanDiagram V k J) : FeynmanDiagram V k J where
  monomial := Γ.monomial ∘ p
  word_ne_nil := Γ.word_ne_nil
  partner h :=
    (Γ.partner (relabelHalfEdge Γ.monomial p h)).map (relabelHalfEdge Γ.monomial p).symm
  partner_partner {h h'} e := by
    obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.1 e
    rw [Equiv.apply_symm_apply, Γ.partner_partner hg, Option.map_some, Equiv.symm_apply_apply]
  field_partner {h h'} e := by
    obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.1 e
    rw [← field_relabelHalfEdge, Equiv.apply_symm_apply, Γ.field_partner hg,
      field_relabelHalfEdge]

/-- The old and the new graph. -/
def relabelIso (p : Equiv.Perm (Fin k)) (Γ : FeynmanDiagram V k J) : Iso (Γ.relabel p) Γ where
  vertex := p
  boundary := 1
  halfEdge := relabelHalfEdge Γ.monomial p
  vertex_halfEdge h := vertex_relabelHalfEdge _ _ h
  isLeft_halfEdge h := congrArg Sum.isLeft (field_relabelHalfEdge _ _ h)
  partner_halfEdge h := by
    refine Eq.symm ((Option.map_map _ _ _).trans ?_)
    exact (congrArg (Option.map · _) (Equiv.self_comp_symm _)).trans (congrFun Option.map_id _)

theorem relabel_injective (p : Equiv.Perm (Fin k)) :
    Injective (relabel (V := V) (J := J) p) := by
  rintro ⟨τ, h0, q, h1, h2⟩ ⟨τ', h0', q', h1', h2'⟩ h
  obtain rfl : τ = τ' := p.surjective.injective_comp_right (congrArg monomial h)
  have hq := eq_of_heq (mk.inj h).2
  obtain rfl : q = q' := funext fun g => by
    have := congrFun hq ((relabelHalfEdge τ p).symm g)
    simpa using Option.map_injective (relabelHalfEdge τ p).symm.injective this
  rfl

end FeynmanDiagram

/-- Graphs without short loops are equal if they are equal as graphs. -/
theorem toFeynmanDiagram_injective :
    Injective (toFeynmanDiagram : FeynmanGraph V k J → FeynmanDiagram V k J) := by
  rintro ⟨Γ, _⟩ ⟨Γ', _⟩ h
  cases h
  rfl

/-- A graph without short loops with its bulk vertices renumbered: `a` is the old vertex `p a`. -/
def renumberGraph (p : Equiv.Perm (Fin k)) (Γ : FeynmanGraph V k J) : FeynmanGraph V k J where
  toFeynmanDiagram := Γ.toFeynmanDiagram.relabel p
  vertex_partner {h h'} e hv := by
    have φ := FeynmanDiagram.relabelIso p Γ.toFeynmanDiagram
    exact Γ.vertex_partner ((φ.partner_halfEdge h).trans (congrArg (Option.map _) e))
      ((φ.vertex_halfEdge h').trans ((congrArg _ hv).trans (φ.vertex_halfEdge h).symm))

theorem renumberGraph_injective (p : Equiv.Perm (Fin k)) :
    Injective (renumberGraph (V := V) (J := J) p) := fun _ _ h =>
  toFeynmanDiagram_injective (FeynmanDiagram.relabel_injective p (congrArg toFeynmanDiagram h))

open FeynmanDiagram

section Sum

variable {X R : Type*} [Fintype X] [AddCommGroup R] [Module ℂ R] {u : X → FeynmanDiagram V k J}

/-- The isomorphism classes of the oriented graphs of a family of Feynman graphs. -/
def isomorphismSetoid (u : X → FeynmanDiagram V k J) : Setoid X where
  r x y := Nonempty (Iso (u x) (u y))
  iseqv := ⟨fun _ => ⟨.refl _⟩, fun ⟨φ⟩ => ⟨φ.symm⟩, fun ⟨φ⟩ ⟨ψ⟩ => ⟨φ.trans ψ⟩⟩

open Classical in
/-- **The sum over isomorphism classes.** -/
theorem sum_eq_sum_isomorphismClasses (r : Equiv.Perm (Fin k) → X → X)
    (hr : ∀ p x, u (r p x) = (u x).relabel p) (hu : Injective u) {F : X → R}
    (hF : ∀ p x, F (r p x) = F x) :
    (k.factorial : ℂ)⁻¹ • ∑ x, F x =
      ∑ c : Quotient (isomorphismSetoid u), (Nat.card (Iso (u c.out) (u c.out)) : ℂ)⁻¹ •
        ∑ x, Nat.card {φ : Iso (u c.out) (u x) // φ.vertex = 1} • F x := by
  have hbij (p : Equiv.Perm (Fin k)) : Bijective (r p) :=
    Finite.injective_iff_bijective.1 fun x y h => hu (relabel_injective p
      ((hr p x).symm.trans ((congrArg u h).trans (hr p y))))
  have h1 (x y : X) (p : Equiv.Perm (Fin k)) :
      Nat.card {φ : Iso (u x) (u y) // φ.vertex = p} =
        Nat.card {φ : Iso (u x) (u (r p y)) // φ.vertex = 1} := by
    rw [hr]
    exact (Nat.card_congr ((Iso.congrRight (u x) (relabelIso p (u y))).subtypeEquiv fun φ =>
      (mul_eq_left (a := p)).symm)).symm
  have h2 (x y : X) : Nat.card (Iso (u x) (u y)) =
      ∑ p, Nat.card {φ : Iso (u x) (u y) // φ.vertex = p} :=
    (Nat.card_congr (Equiv.sigmaFiberEquiv Iso.vertex).symm).trans Nat.card_sigma
  have h3 (x : X) : ∑ y, Nat.card (Iso (u x) (u y)) • F y =
      k.factorial • ∑ y, Nat.card {φ : Iso (u x) (u y) // φ.vertex = 1} • F y := by
    simp only [h2, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun p _ => ?_).trans
      ((Finset.sum_const _).trans (by rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]))
    refine Eq.trans (Finset.sum_congr rfl fun y _ => ?_) ((Equiv.ofBijective _ (hbij p)).sum_comp
      fun y => Nat.card {φ : Iso (u x) (u y) // φ.vertex = 1} • F y)
    rw [h1, Equiv.ofBijective_apply, hF]
  have h4 (x : X) : ∑ y, Nat.card (Iso (u x) (u y)) • F y =
      Nat.card (Iso (u x) (u x)) • ∑ y with Nonempty (Iso (u x) (u y)), F y := by
    rw [Finset.smul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs with h
    · rw [Nat.card_congr (Iso.congrRight (u x) h.some)]
    · rw [Nat.card_eq_zero.2 (.inl (not_nonempty_iff.1 h)), zero_smul]
  rw [← Finset.sum_fiberwise (s := Finset.univ) (g := Quotient.mk (isomorphismSetoid u)),
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have h5 : (Nat.card (Iso (u c.out) (u c.out)) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.card_ne_zero.2 ⟨⟨.refl _⟩, inferInstance⟩)
  have h6 := (h4 c.out).symm.trans (h3 c.out)
  rw [← Nat.cast_smul_eq_nsmul ℂ, ← Nat.cast_smul_eq_nsmul ℂ k.factorial] at h6
  rw [eq_inv_smul_iff₀ h5, smul_comm, inv_smul_eq_iff₀ (Nat.cast_ne_zero.2 k.factorial_ne_zero),
    ← h6]
  exact congrArg _ (Finset.sum_congr (Finset.filter_congr fun y _ =>
    eq_comm.trans (Quotient.eq_mk_iff_out (s := isomorphismSetoid u))) fun _ _ => rfl)

end Sum

end Supplements
