/-
Elements of an exterior algebra killed by a set of vectors, and the collapse of a family of
vectors with dual functionals.
-/
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic

/-!
# Annihilators in an exterior algebra

For a set `S` of vectors of a module `M`, `ExteriorAlgebra.annihilator S` is the submodule of the
elements `ω` of the exterior algebra with `ι v * ω = 0` for every `v` in `S`.  A vector `v` with a
functional `φ`, `φ v = 1`, splits multiplication by `ι v`: the contraction with `φ` is a homotopy
between the identity and zero.

Let `i : N → M` have a left inverse `π` and let finitely many vectors `v₁, …, vₘ` in the kernel of
`π` have dual functionals that vanish on the image of `i`.  Then `ξ ↦ map i ξ * ι v₁ * ⋯ * ι vₘ`
is injective, and if the `vⱼ` span the kernel of `π` its image is the annihilator of the `vⱼ`.

## Main definitions and results

* `ExteriorAlgebra.annihilator`: the annihilator of a set of vectors.
* `ExteriorAlgebra.mul_contractLeft_of_mul_eq_zero`: the homotopy.
* `ExteriorAlgebra.annihilator_insert_eq_map`: adding a vector with a functional that vanishes on
  the others multiplies the annihilator by this vector.
* `ExteriorAlgebra.wedgeList`, `ExteriorAlgebra.collapse`: the product of a list of vectors and
  the map `ξ ↦ map i ξ * ι v₁ * ⋯ * ι vₘ`, which commutes with multiplication by a vector on
  the left.
* `ExteriorAlgebra.Collapses`: the hypotheses on `i`, `π` and the list.
* `ExteriorAlgebra.Collapses.collapse_injective`, `ExteriorAlgebra.Collapses.range_collapse`.
-/

namespace ExteriorAlgebra

open CliffordAlgebra (contractLeft)

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- The elements of the exterior algebra whose products with all the vectors of `S`, on the left,
vanish. -/
def annihilator (S : Set M) : Submodule R (ExteriorAlgebra R M) where
  carrier := {ω | ∀ v ∈ S, ι R v * ω = 0}
  add_mem' := by
    intro a b ha hb v hv
    rw [mul_add, ha v hv, hb v hv, add_zero]
  zero_mem' := by
    intro v _
    rw [mul_zero]
  smul_mem' := by
    intro r a ha v hv
    rw [mul_smul_comm, ha v hv, smul_zero]

/-- A larger set of vectors has a smaller annihilator. -/
theorem annihilator_anti {S T : Set M} (h : S ⊆ T) :
    annihilator (R := R) T ≤ annihilator S :=
  fun _ hω v hv => hω v (h hv)

/-- An element killed by a set of vectors is killed by the submodule they span. -/
theorem ι_mul_eq_zero_of_mem_span {S : Set M} {ω : ExteriorAlgebra R M}
    (hω : ω ∈ annihilator S) {v : M} (hv : v ∈ Submodule.span R S) : ι R v * ω = 0 := by
  induction hv using Submodule.span_induction with
  | mem x hx => exact hω x hx
  | zero => rw [map_zero, zero_mul]
  | add x y _ _ hx hy => rw [map_add, add_mul, hx, hy, add_zero]
  | smul r x _ hx => rw [map_smul, smul_mul_assoc, hx, smul_zero]

/-- Sets of vectors with the same span up to inclusion both ways have one annihilator. -/
theorem annihilator_eq_of_subset_span {S T : Set M} (h : S ⊆ Submodule.span R T)
    (h' : T ⊆ Submodule.span R S) : annihilator (R := R) S = annihilator T :=
  le_antisymm (fun _ hω _ hv => ι_mul_eq_zero_of_mem_span hω (h' hv))
    (fun _ hω _ hv => ι_mul_eq_zero_of_mem_span hω (h hv))

/-- Two vectors in front of an element anticommute. -/
theorem ι_mul_ι_mul_swap (x y : M) (ω : ExteriorAlgebra R M) :
    ι R x * (ι R y * ω) = -(ι R y * (ι R x * ω)) := by
  rw [← mul_assoc, ← mul_assoc, eq_neg_iff_add_eq_zero, ← add_mul, ι_add_mul_swap, zero_mul]

/-- A vector times itself times an element vanishes. -/
theorem ι_mul_ι_mul_self (x : M) (ω : ExteriorAlgebra R M) : ι R x * (ι R x * ω) = 0 := by
  rw [← mul_assoc, ι_sq_zero, zero_mul]

/-- The contraction of a product with a vector: the Leibniz rule. -/
theorem contractLeft_ι_mul' (φ : Module.Dual R M) (v : M) (ω : ExteriorAlgebra R M) :
    contractLeft φ (ι R v * ω) = φ v • ω - ι R v * contractLeft φ ω :=
  CliffordAlgebra.contractLeft_ι_mul (d := φ) v ω

/-- **The homotopy of a vector.**  If `φ v = 1`, multiplication by `v` and contraction with `φ`
add up to the identity. -/
theorem ι_mul_contractLeft_add {φ : Module.Dual R M} {v : M} (h : φ v = 1)
    (ω : ExteriorAlgebra R M) :
    ι R v * contractLeft φ ω + contractLeft φ (ι R v * ω) = ω := by
  rw [contractLeft_ι_mul', h, one_smul, add_sub_cancel]

/-- An element killed by a vector with a functional of value `1` on it is a multiple of that
vector, by the contraction. -/
theorem mul_contractLeft_of_mul_eq_zero {φ : Module.Dual R M} {v : M} (h : φ v = 1)
    {ω : ExteriorAlgebra R M} (hω : ι R v * ω = 0) : ι R v * contractLeft φ ω = ω := by
  have := ι_mul_contractLeft_add h ω
  rwa [hω, map_zero, add_zero] at this

/-- The contraction with a functional that vanishes on the vectors of `S` keeps their
annihilator. -/
theorem contractLeft_mem_annihilator {φ : Module.Dual R M} {S : Set M} (hS : ∀ v ∈ S, φ v = 0)
    {ω : ExteriorAlgebra R M} (hω : ω ∈ annihilator S) :
    contractLeft φ ω ∈ annihilator S := by
  intro v hv
  have h1 := contractLeft_ι_mul' φ v ω
  rw [hω v hv, map_zero, hS v hv, zero_smul, zero_sub] at h1
  exact neg_eq_zero.1 h1.symm

/-- Multiplication by a vector keeps an annihilator. -/
theorem ι_mul_mem_annihilator {S : Set M} (z : M) {ω : ExteriorAlgebra R M}
    (hω : ω ∈ annihilator S) : ι R z * ω ∈ annihilator S := by
  intro v hv
  rw [ι_mul_ι_mul_swap, hω v hv, mul_zero, neg_zero]

/-- Multiplication by `z` sends an annihilator into the annihilator of one vector more. -/
theorem ι_mul_mem_annihilator_insert {S : Set M} (z : M) {ω : ExteriorAlgebra R M}
    (hω : ω ∈ annihilator S) : ι R z * ω ∈ annihilator (insert z S) := by
  intro v hv
  rcases Set.mem_insert_iff.1 hv with rfl | hv
  · exact ι_mul_ι_mul_self v ω
  · exact ι_mul_mem_annihilator z hω v hv

/-- If a functional has the value `1` on `z` and vanishes on `S`, the annihilator of `S` and `z`
together is the product of `z` with the annihilator of `S`. -/
theorem annihilator_insert_eq_map {φ : Module.Dual R M} {S : Set M} {z : M} (hz : φ z = 1)
    (hS : ∀ v ∈ S, φ v = 0) :
    annihilator (R := R) (insert z S) =
      (annihilator S).map (LinearMap.mulLeft R (ι R z)) := by
  apply le_antisymm
  · intro ω hω
    exact ⟨contractLeft φ ω,
      contractLeft_mem_annihilator hS (annihilator_anti (Set.subset_insert z S) hω),
      mul_contractLeft_of_mul_eq_zero hz (hω z (Set.mem_insert z S))⟩
  · rintro _ ⟨η, hη, rfl⟩
    exact ι_mul_mem_annihilator_insert z hη

/-- The product of a list of vectors in the exterior algebra. -/
def wedgeList : List M → ExteriorAlgebra R M
  | [] => 1
  | v :: l => ι R v * wedgeList l

/-- The product of the empty list. -/
@[simp]
theorem wedgeList_nil : wedgeList (R := R) ([] : List M) = 1 :=
  rfl

/-- The product of a list with one vector more. -/
@[simp]
theorem wedgeList_cons (v : M) (l : List M) :
    wedgeList (R := R) (v :: l) = ι R v * wedgeList l :=
  rfl

/-- A vector passes a product of vectors with the sign of their number. -/
theorem ι_mul_wedgeList (x : M) (l : List M) :
    ι R x * wedgeList l = (-1 : R) ^ l.length • (wedgeList l * ι R x) := by
  induction l with
  | nil => simp
  | cons v l ih =>
    rw [wedgeList_cons, ι_mul_ι_mul_swap, ih, List.length_cons, mul_smul_comm, pow_succ,
      ← mul_assoc, mul_comm _ (-1 : R), mul_smul, neg_one_smul]

/-- A product of vectors passes a vector with the sign of their number. -/
theorem wedgeList_mul_ι (x : M) (l : List M) :
    wedgeList l * ι R x = (-1 : R) ^ l.length • (ι R x * wedgeList l) := by
  rw [ι_mul_wedgeList, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]

/-- A vector of the list kills the product. -/
theorem ι_mul_wedgeList_of_mem {x : M} {l : List M} (h : x ∈ l) :
    ι R x * wedgeList l = 0 := by
  induction l with
  | nil => simp at h
  | cons v l ih =>
    rw [wedgeList_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact ι_mul_ι_mul_self x _
    · rw [ι_mul_ι_mul_swap, ih h, mul_zero, neg_zero]

/-- A vector in the span of the list kills the product. -/
theorem ι_mul_wedgeList_of_mem_span {x : M} {l : List M}
    (h : x ∈ Submodule.span R {v | v ∈ l}) : ι R x * wedgeList l = 0 :=
  ι_mul_eq_zero_of_mem_span (S := {v | v ∈ l}) (fun _ hv => ι_mul_wedgeList_of_mem hv) h

/-- A vector on the left of an element is the vector on the right of its grade involution. -/
theorem ι_mul_eq_involute_mul (x : M) (η : ExteriorAlgebra R M) :
    ι R x * η = CliffordAlgebra.involute η * ι R x := by
  induction η using CliffordAlgebra.left_induction with
  | algebraMap r => rw [AlgHom.commutes, Algebra.commutes]
  | add a b ha hb => rw [mul_add, ha, hb, map_add, add_mul]
  | ι_mul a v ha =>
    rw [map_mul, CliffordAlgebra.involute_ι, ι_mul_ι_mul_swap, ha, neg_mul, neg_mul, mul_assoc]

/-- The grade involution commutes with the map of exterior algebras of a linear map. -/
theorem involute_map (f : N →ₗ[R] M) (ξ : ExteriorAlgebra R N) :
    CliffordAlgebra.involute (map f ξ) = map f (CliffordAlgebra.involute ξ) := by
  induction ξ using CliffordAlgebra.left_induction with
  | algebraMap r => simp only [AlgHom.commutes]
  | add a b ha hb => simp only [map_add, ha, hb]
  | ι_mul a v ha =>
    simp only [map_mul, map_apply_ι, ha, CliffordAlgebra.involute_ι, map_neg]

/-- An element passes a product of vectors by as many grade involutions. -/
theorem mul_wedgeList (η : ExteriorAlgebra R M) (l : List M) :
    η * wedgeList l = wedgeList l * (⇑CliffordAlgebra.involute)^[l.length] η := by
  induction l generalizing η with
  | nil => simp
  | cons v l ih =>
    have h : η * ι R v = ι R v * CliffordAlgebra.involute η := by
      rw [ι_mul_eq_involute_mul, CliffordAlgebra.involute_involute]
    rw [wedgeList_cons, ← mul_assoc, h, mul_assoc, ih, List.length_cons,
      Function.iterate_succ_apply, mul_assoc]

/-- The map `ξ ↦ map i ξ * ι v₁ * ⋯ * ι vₘ` of a list of vectors and a linear map `i`. -/
def collapse (l : List M) (i : N →ₗ[R] M) :
    ExteriorAlgebra R N →ₗ[R] ExteriorAlgebra R M :=
  LinearMap.mulRight R (wedgeList l) ∘ₗ (map i).toLinearMap

/-- The values of the collapse. -/
theorem collapse_apply (l : List M) (i : N →ₗ[R] M) (ξ : ExteriorAlgebra R N) :
    collapse l i ξ = map i ξ * wedgeList l :=
  rfl

/-- The collapse with the product of the vectors on the left. -/
theorem collapse_eq_wedgeList_mul (l : List M) (i : N →ₗ[R] M) (ξ : ExteriorAlgebra R N) :
    collapse l i ξ =
      wedgeList l * map i ((⇑CliffordAlgebra.involute)^[l.length] ξ) := by
  have h : Function.Semiconj (map i) (⇑(CliffordAlgebra.involute (Q := (0 : QuadraticForm R N))))
      (⇑(CliffordAlgebra.involute (Q := (0 : QuadraticForm R M)))) :=
    fun x => (involute_map i x).symm
  rw [collapse_apply, mul_wedgeList, ← (h.iterate_right l.length).eq]

/-- **The hypotheses of a collapse**: `π` is a left inverse of `i`; each listed vector lies in
the kernel of `π` and comes with a functional that has the value `1` on it and vanishes on the
image of `i` and on the vectors after it; and every vector is the sum of one of the image of `i`
and one spanned by the list. -/
structure Collapses (i : N →ₗ[R] M) (π : M →ₗ[R] N) (l : List (M × Module.Dual R M)) : Prop where
  left_inverse : ∀ u, π (i u) = u
  π_vec : ∀ p ∈ l, π p.1 = 0
  dual_self : ∀ p ∈ l, p.2 p.1 = 1
  dual_range : ∀ p ∈ l, ∀ u, p.2 (i u) = 0
  dual_later : l.Pairwise fun p q => p.2 q.1 = 0
  spans : ∀ v, v - i (π v) ∈ Submodule.span R {v | v ∈ l.map Prod.fst}

section Recover

variable {i : N →ₗ[R] M}

/-- The contraction with a functional that vanishes on the image of `i` kills the image of
`map i`. -/
theorem contractLeft_map_eq_zero {φ : Module.Dual R M} (h : ∀ u, φ (i u) = 0)
    (ξ : ExteriorAlgebra R N) : contractLeft φ (map i ξ) = 0 := by
  induction ξ using CliffordAlgebra.left_induction with
  | algebraMap r => rw [AlgHom.commutes, CliffordAlgebra.contractLeft_algebraMap]
  | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
  | ι_mul a v ha =>
    rw [map_mul, map_apply_ι, contractLeft_ι_mul', ha, mul_zero, sub_zero, h, zero_smul]

/-- The contraction with a functional that vanishes on the list and on the image of `i` kills
the image of the collapse. -/
theorem contractLeft_collapse_eq_zero {φ : Module.Dual R M} (hi : ∀ u, φ (i u) = 0) :
    ∀ {l : List M}, (∀ v ∈ l, φ v = 0) → ∀ ξ : ExteriorAlgebra R N,
      contractLeft φ (wedgeList l * map i ξ) = 0
  | [], _, ξ => by rw [wedgeList_nil, one_mul, contractLeft_map_eq_zero hi]
  | v :: l, h, ξ => by
    rw [wedgeList_cons, mul_assoc, contractLeft_ι_mul', h v List.mem_cons_self, zero_smul,
      contractLeft_collapse_eq_zero hi (fun w hw => h w (List.mem_cons_of_mem v hw)) ξ, mul_zero,
      sub_zero]

/-- The contractions with the functionals of the list, from the first on, recover `map i ξ` from
the collapse of `ξ`. -/
theorem foldl_contractLeft_collapse :
    ∀ {l : List (M × Module.Dual R M)}, (∀ p ∈ l, p.2 p.1 = 1) →
      (∀ p ∈ l, ∀ u, p.2 (i u) = 0) → (l.Pairwise fun p q => p.2 q.1 = 0) →
      ∀ ξ : ExteriorAlgebra R N,
        l.foldl (fun ω p => contractLeft p.2 ω) (wedgeList (l.map Prod.fst) * map i ξ) = map i ξ
  | [], _, _, _, ξ => by simp
  | p :: l, h1, h2, h3, ξ => by
    rw [List.map_cons, wedgeList_cons, List.foldl_cons, mul_assoc, contractLeft_ι_mul',
      h1 p List.mem_cons_self, one_smul,
      contractLeft_collapse_eq_zero (h2 p List.mem_cons_self) (fun v hv => ?_) ξ, mul_zero,
      sub_zero]
    · exact foldl_contractLeft_collapse (fun q hq => h1 q (List.mem_cons_of_mem p hq))
        (fun q hq => h2 q (List.mem_cons_of_mem p hq)) (List.pairwise_cons.1 h3).2 ξ
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hv
      exact (List.pairwise_cons.1 h3).1 q hq

/-- An element killed by the vectors of the list is their product times some element. -/
theorem exists_eq_wedgeList_mul :
    ∀ {l : List (M × Module.Dual R M)}, (∀ p ∈ l, p.2 p.1 = 1) →
      (l.Pairwise fun p q => p.2 q.1 = 0) → ∀ {ω : ExteriorAlgebra R M},
        ω ∈ annihilator {v | v ∈ l.map Prod.fst} →
          ∃ η, ω = wedgeList (l.map Prod.fst) * η
  | [], _, _, ω, _ => ⟨ω, by simp⟩
  | p :: l, h1, h3, ω, hω => by
    have hp : ι R p.1 * ω = 0 := hω p.1 (by simp)
    have hS : ∀ v ∈ {v | v ∈ l.map Prod.fst}, p.2 v = 0 := by
      intro v hv
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hv
      exact (List.pairwise_cons.1 h3).1 q hq
    have hsub : {v | v ∈ l.map Prod.fst} ⊆ {v | v ∈ (p :: l).map Prod.fst} := fun v hv =>
      List.mem_cons_of_mem p.1 hv
    obtain ⟨η, hη⟩ := exists_eq_wedgeList_mul (fun q hq => h1 q (List.mem_cons_of_mem p hq))
      (List.pairwise_cons.1 h3).2
      (contractLeft_mem_annihilator hS (annihilator_anti hsub hω))
    refine ⟨η, ?_⟩
    rw [List.map_cons, wedgeList_cons, mul_assoc, ← hη,
      mul_contractLeft_of_mul_eq_zero (h1 p List.mem_cons_self) hp]

end Recover

namespace Collapses

variable {i : N →ₗ[R] M} {π : M →ₗ[R] N} {l : List (M × Module.Dual R M)}

/-- In front of the product of the listed vectors an element may be replaced by its image under
`map i ∘ map π`. -/
theorem wedgeList_mul_eq (h : Collapses i π l) (η : ExteriorAlgebra R M) :
    wedgeList (l.map Prod.fst) * η = wedgeList (l.map Prod.fst) * map i (map π η) := by
  induction η using CliffordAlgebra.left_induction with
  | algebraMap r => rw [AlgHom.commutes, AlgHom.commutes]
  | add a b ha hb => rw [mul_add, ha, hb, map_add, map_add, mul_add]
  | ι_mul a v ha =>
    set D : ExteriorAlgebra R M := wedgeList (l.map Prod.fst) with hD
    have hv : D * ι R v = D * ι R (i (π v)) := by
      have h0 : ι R (v - i (π v)) * D = 0 := ι_mul_wedgeList_of_mem_span (h.spans v)
      rw [map_sub, sub_mul, sub_eq_zero] at h0
      rw [hD, wedgeList_mul_ι, wedgeList_mul_ι, ← hD, h0]
    rw [map_mul, map_mul, map_apply_ι, map_apply_ι, ← mul_assoc, ← mul_assoc, hv, hD,
      wedgeList_mul_ι, ← hD, smul_mul_assoc, smul_mul_assoc, mul_assoc, mul_assoc, ha]

/-- The collapse is injective. -/
theorem collapse_injective (h : Collapses i π l) :
    Function.Injective (collapse (l.map Prod.fst) i) := by
  intro ξ ξ' hξ
  rw [collapse_eq_wedgeList_mul, collapse_eq_wedgeList_mul] at hξ
  have key := congrArg (fun ω => l.foldl (fun ω p => contractLeft p.2 ω) ω) hξ
  rw [foldl_contractLeft_collapse h.dual_self h.dual_range h.dual_later,
    foldl_contractLeft_collapse h.dual_self h.dual_range h.dual_later] at key
  exact CliffordAlgebra.involute_involutive.injective.iterate _
    ((leftInverse_map_iff.2 h.left_inverse).injective key)

/-- **The image of the collapse** is the annihilator of the listed vectors. -/
theorem range_collapse (h : Collapses i π l) :
    LinearMap.range (collapse (l.map Prod.fst) i) = annihilator {v | v ∈ l.map Prod.fst} := by
  apply le_antisymm
  · rintro _ ⟨ξ, rfl⟩ v hv
    rw [collapse_eq_wedgeList_mul, ← mul_assoc, ι_mul_wedgeList_of_mem hv, zero_mul]
  · intro ω hω
    obtain ⟨η, rfl⟩ := exists_eq_wedgeList_mul h.dual_self h.dual_later hω
    obtain ⟨ξ, hξ⟩ :=
      CliffordAlgebra.involute_involutive.surjective.iterate (l.map Prod.fst).length (map π η)
    exact ⟨ξ, by rw [collapse_eq_wedgeList_mul, hξ, ← h.wedgeList_mul_eq]⟩

/-- **A vector passes the collapse** to its projection. -/
theorem ι_mul_collapse (h : Collapses i π l) (v : M) (ξ : ExteriorAlgebra R N) :
    ι R v * collapse (l.map Prod.fst) i ξ =
      collapse (l.map Prod.fst) i (ι R (π v) * ξ) := by
  have h0 : ι R (v - i (π v)) * collapse (l.map Prod.fst) i ξ = 0 := by
    rw [collapse_eq_wedgeList_mul, ← mul_assoc, ι_mul_wedgeList_of_mem_span (h.spans v), zero_mul]
  rw [map_sub, sub_mul, sub_eq_zero] at h0
  rw [h0, collapse_apply, collapse_apply, map_mul, map_apply_ι, mul_assoc]

/-- A vector kills a collapsed element exactly when its projection kills the element. -/
theorem ι_mul_collapse_eq_zero_iff (h : Collapses i π l) (v : M) (ξ : ExteriorAlgebra R N) :
    ι R v * collapse (l.map Prod.fst) i ξ = 0 ↔ ι R (π v) * ξ = 0 := by
  rw [h.ι_mul_collapse, ← map_zero (collapse (l.map Prod.fst) i), h.collapse_injective.eq_iff]

/-- **Annihilators through a collapse.**  An element killed by the listed vectors and by a set
`S` is the collapse of a unique element killed by the projection of `S`. -/
theorem map_collapse_annihilator (h : Collapses i π l) (S : Set M) :
    (annihilator (π '' S)).map (collapse (l.map Prod.fst) i) =
      annihilator ({v | v ∈ l.map Prod.fst} ∪ S) := by
  apply le_antisymm
  · rintro _ ⟨ξ, hξ, rfl⟩ v (hv | hv)
    · exact h.range_collapse.le ⟨ξ, rfl⟩ v hv
    · exact (h.ι_mul_collapse_eq_zero_iff v ξ).2 (hξ _ ⟨v, hv, rfl⟩)
  · intro ω hω
    obtain ⟨ξ, rfl⟩ := h.range_collapse.ge (annihilator_anti Set.subset_union_left hω)
    refine ⟨ξ, ?_, rfl⟩
    rintro _ ⟨v, hv, rfl⟩
    exact (h.ι_mul_collapse_eq_zero_iff v ξ).1 (hω v (Or.inr hv))

end Collapses

end ExteriorAlgebra
