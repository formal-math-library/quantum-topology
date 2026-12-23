import Canon.CategoryTheory.Linear.TwoVectorSpace.KapranovVoevodsky.InnerProduct
import Canon.Lemmas.ComplementaryLemmas.HomPairing

/-!
# 2-vector spaces with an inner product: tests and examples

The spaces of maps are an inner product on every 2-vector space.  In every inner product the simple
objects are dual to one another, and only zero is orthogonal to everything.  On pairs of vector
spaces there is an inner product in which nonzero objects are orthogonal to themselves; without such
objects an inner product is isomorphic to the one by spaces of maps.  Twice the spaces of maps are
no inner product.
-/

namespace ComplementaryLemmas.InnerProductSanity

universe u

open CategoryTheory Limits Opposite KV2Vect HomPairing

variable {k : Type u} [Field k]

/-- The inner product `⟨x, y⟩ = Hom(x, y)`. -/
def ofHom (X : KV2Vect k) : InnerProductTwoVectorSpace k where
  space := X
  inner := homPairing X
  nondegenerate := inferInstance

variable (k) in
/-- The inner product `⟨(x, x'), (y, y')⟩ = Hom(x, y') ⊕ Hom(x', y)` of pairs of vector spaces. -/
noncomputable def exchange : InnerProductTwoVectorSpace k where
  space := ⟨2⟩
  inner := swapPairing k
  nondegenerate := inferInstance

variable (I : InnerProductTwoVectorSpace k)

/-- **The simple objects are dual to one another**: `⟨Sᵢ, Sⱼ⟩` is a line if `j = σ i`, and zero if
not. -/
theorem exists_perm_finrank_simple : ∃ σ : Equiv.Perm (Fin I.space.rank), ∀ i j,
    Module.finrank k ((component ⟨1⟩ (0 : Fin 1)).obj
      ((I.inner.obj (op (simple _ i))).functor.obj (simple _ j))) = if σ i = j then 1 else 0 := by
  have := I.nondegenerate
  exact exists_perm_finrank I.space I.inner

/-- Only zero is orthogonal to everything. -/
theorem isZero_of_forall_isZero {x : I.space.Carrier}
    (h : ∀ y, IsZero ((I.inner.obj (op x)).functor.obj y)) : IsZero x := by
  have := I.nondegenerate
  exact (IsZero.iff_id_eq_zero x).2 (Quiver.Hom.op_inj (I.inner.map_injective
    (NatTrans.ext (funext fun y => (h y).eq_of_src _ _))))

/-- If only zero is orthogonal to itself, the inner product is the one by spaces of maps. -/
theorem nonempty_iso_hom
    (h : ∀ x : I.space.Carrier, IsZero ((I.inner.obj (op x)).functor.obj x) → IsZero x) :
    Nonempty (I.inner ≅ homPairing I.space) := by
  have := I.nondegenerate
  exact nonempty_iso_homPairing I.space I.inner fun i hi => not_isZero_simple _ i (h _ hi)

/-- A nonzero object can be orthogonal to itself. -/
theorem exists_orthogonal : ∃ (I : InnerProductTwoVectorSpace k) (x : I.space.Carrier),
    ¬ IsZero x ∧ IsZero ((I.inner.obj (op x)).functor.obj x) :=
  ⟨exchange k, simple ⟨2⟩ (0 : Fin 2), not_isZero_simple ⟨2⟩ (0 : Fin 2), isZero_swapPairing 0⟩

/-- The pairing `⟨x, y⟩ = Hom(x, y) ⊕ Hom(x, y)` of vector spaces is no inner product. -/
theorem not_heq_doublePairing (h : I.space = ⟨1⟩) : ¬ HEq I.inner (doublePairing k) := by
  intro e
  obtain ⟨σ, hσ⟩ := exists_perm_finrank_simple I
  obtain ⟨X, E, hE⟩ := I
  obtain rfl : X = ⟨1⟩ := h
  obtain rfl := eq_of_heq e
  exact absurd ((finrank_doublePairing (k := k)).symm.trans ((hσ (0 : Fin 1) (0 : Fin 1)).trans
    (if_pos (Subsingleton.elim (α := Fin 1) _ _)))) (by decide)

end ComplementaryLemmas.InnerProductSanity
