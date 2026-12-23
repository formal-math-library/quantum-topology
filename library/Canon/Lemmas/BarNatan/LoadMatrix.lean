import Canon.Lemmas.BarNatan.KhovanovMatrix

/-!
# The matrices of the field theories of circles

On the free module with the basis `1` and `x`, let `x` have the counit `1` and `1` the counit `0`.
In the topological field theory of such a Frobenius algebra a connected surface of genus `g` has,
between two states with `m` marked circles, the coefficient `2 ^ g * X (g + m)`, where `X n` is the
counit of `x ^ n`.  For `x ^ 2 = 0` these are Khovanov's matrices, for `x ^ 2 = 1` those of Lee's
variant of his theory (Bar-Natan, *Khovanov's homology for tangles and cobordisms*, Section 9.2).

## Main results

* `BarNatan.Cobordism.loadEntry_comp`: the matrix of a composite is the product of the matrices.
-/

namespace BarNatan.Cobordism

open Finset

variable {R : Type*} [CommRing R] (X : ℕ → R) {O O' O'' : Smoothing 0}

/-- The matrix entry of a cobordism between collections of circles.  A state of a collection is the
set of its circles that carry `x`, the others carrying `1`. -/
def loadEntry (C : Cobordism O O') (S : Finset O.Loop) (S' : Finset O'.Loop) : R :=
  (∏ r ∈ univ.image C.cls, 2 ^ r.sup C.genus * X (r.sup C.genus + markCount S S' r)) *
    (C.closed.map fun g => 2 ^ g * X g).prod

section Glue

variable (C : Cobordism O O') (C' : Cobordism O' O'')

/-- The product of two matrix entries, in terms of the marks on the pieces of the stack. -/
theorem loadEntry_mul (S : Finset O.Loop) (S' : Finset O'.Loop) (S'' : Finset O''.Loop) :
    loadEntry X C S S' * loadEntry X C' S' S'' =
      (C.closed.map fun g => 2 ^ g * X g).prod * (C'.closed.map fun g => 2 ^ g * X g).prod *
        (∏ x ∈ C.pieces C', (2 : R) ^ C.pieceGenus C' x) *
        ∏ x ∈ C.pieces C', X (markLoad (C.lowEnd O'') (C'.upEnd O)
          (fun x => C.pieceGenus C' x + pieceMarks O' S S'' x) univ S' x) := by
  have h1 : ∏ r ∈ univ.image C.cls, X (r.sup C.genus + markCount S S' r) = _ :=
    prod_congr rfl fun r hr => congrArg X (C.markLoad_inl C' S S' S'' hr).symm
  have h2 : ∏ r ∈ univ.image C'.cls, X (r.sup C'.genus + markCount S' S'' r) = _ :=
    prod_congr rfl fun r hr => congrArg X (C.markLoad_inr C' S S' S'' hr).symm
  rw [loadEntry, loadEntry, pieces, prod_disjSum, prod_disjSum, prod_mul_distrib, prod_mul_distrib,
    h1, h2]
  simp only [pieceGenus]
  ring

variable {X} (hX : ∀ m n, X (m + 1) * X n + X m * X (n + 1) = X (m + n))

include hX in
/-- The sum over the states of the middle smoothing of the products of two matrix entries is a
product over the glued components of the stack. -/
theorem sum_loadEntry_mul (S : Finset O.Loop) (S'' : Finset O''.Loop) :
    ∑ S' : Finset O'.Loop, loadEntry X C S S' * loadEntry X C' S' S'' =
      (C.closed.map fun g => 2 ^ g * X g).prod * (C'.closed.map fun g => 2 ^ g * X g).prod *
        ∏ K ∈ univ.image (C.glueCls C'),
          2 ^ C.glueGenus C' K * X (C.glueGenus C' K + stackMarks O' S S'' K) := by
  obtain ⟨γ, hγ, hW⟩ := exists_loadSum_eq hX (C.pieceLabel C') univ (C.pieces C') (C.lowEnd O'')
    (C'.upEnd O)
    (fun l _ => ⟨inl_mem_disjSum.2 (mem_image_of_mem _ (mem_univ _)),
      inr_mem_disjSum.2 (mem_image_of_mem _ (mem_univ _))⟩)
    (fun l _ => by
      rw [lowEnd, upEnd, pieceLabel_inl_cls, pieceLabel_inr_cls]
      rfl)
    (fun x hx y hy h => by
      obtain ⟨z, hz, hzx⟩ := C.exists_pieceLabel_eq C' hx
      obtain ⟨z', hz', hzy⟩ := C.exists_pieceLabel_eq C' hy
      rw [hz, hz', glueCls_eq_iff] at h
      exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hzx)
        (Relation.EqvGen.trans _ _ _ (C.eqvGen_pieceOf C' h) hzy))
  rw [sum_congr rfl fun S' _ => C.loadEntry_mul X C' S S' S'', ← mul_sum, ← powerset_univ,
    ← loadSum, hW, ← prod_fiberwise_of_maps_to (g := C.pieceLabel C')
      (t := (C.pieces C').image (C.pieceLabel C')) (fun x hx => mem_image_of_mem _ hx)
      (fun x => (2 : R) ^ C.pieceGenus C' x), mul_assoc, ← prod_mul_distrib]
  rw [image_pieceLabel] at hγ ⊢
  congr 1
  refine prod_congr rfl fun K hK => ?_
  obtain ⟨z, -, rfl⟩ := mem_image.1 hK
  rw [sum_add_distrib, sum_pieceMarks, C.glueGenus_eq_sum_add C' z (γ _) (hγ _ hK),
    prod_pow_eq_pow_sum, pow_add, mul_assoc, add_right_comm]

/-- A matrix entry of a composite, as a product over the glued components of the stack. -/
theorem loadEntry_comp_eq (S : Finset O.Loop) (S'' : Finset O''.Loop) :
    loadEntry X (C.comp C') S S'' =
      (C.closed.map fun g => 2 ^ g * X g).prod * (C'.closed.map fun g => 2 ^ g * X g).prod *
        ∏ K ∈ univ.image (C.glueCls C'),
          2 ^ C.glueGenus C' K * X (C.glueGenus C' K + stackMarks O' S S'' K) := by
  have hcl : ((C.comp C').closed.map fun g => 2 ^ g * X g).prod =
      (C.closed.map fun g => 2 ^ g * X g).prod * (C'.closed.map fun g => 2 ^ g * X g).prod *
        ∏ K ∈ (univ.image (C.glueCls C')).filter fun K => ∀ x, keepPort O' x ∉ K,
          2 ^ C.glueGenus C' K * X (C.glueGenus C' K + stackMarks O' S S'' K) := by
    change ((C.closed + C'.closed +
      ((univ.image (C.glueCls C')).filter fun K => ∀ x, keepPort O' x ∉ K).val.map
        (C.glueGenus C')).map fun g => 2 ^ g * X g).prod = _
    rw [Multiset.map_add, Multiset.map_add, Multiset.prod_add, Multiset.prod_add,
      Multiset.map_map]
    congr 1
    refine prod_congr rfl fun K hK => ?_
    rw [Function.comp_apply, stackMarks_eq_zero S S'' (mem_filter.1 hK).2, add_zero]
  have hop : ∏ r ∈ univ.image (C.comp C').cls,
      2 ^ r.sup (C.comp C').genus * X (r.sup (C.comp C').genus + markCount S S'' r) =
        ∏ K ∈ (univ.image (C.glueCls C')).filter fun K => ¬ ∀ x, keepPort O' x ∉ K,
          2 ^ C.glueGenus C' K * X (C.glueGenus C' K + stackMarks O' S S'' K) := by
    rw [image_cls_comp, prod_image fun K₁ h₁ K₂ h₂ h => C.keptPorts_injOn C' h₁ h₂ h]
    refine prod_congr rfl fun K hK => ?_
    simp only [mem_image, mem_univ, true_and, mem_filter, not_forall, not_not] at hK
    obtain ⟨⟨z, rfl⟩, x, hx⟩ := hK
    rw [C.sup_genus_keptPorts C' hx, markCount_keptPorts]
  rw [loadEntry, hcl, hop, ← prod_filter_mul_prod_filter_not (univ.image (C.glueCls C'))
    (fun K => ∀ x, keepPort O' x ∉ K)]
  ring

include hX in
/-- **The gluing law**: the matrix of a composite of two cobordisms is the product of their
matrices. -/
theorem loadEntry_comp (S : Finset O.Loop) (S'' : Finset O''.Loop) :
    loadEntry X (C.comp C') S S'' =
      ∑ S' : Finset O'.Loop, loadEntry X C S S' * loadEntry X C' S' S'' := by
  rw [loadEntry_comp_eq, sum_loadEntry_mul C C' hX]

end Glue

end BarNatan.Cobordism
