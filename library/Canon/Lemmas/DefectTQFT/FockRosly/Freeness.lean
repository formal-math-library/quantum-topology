/-
The graph algebra modulo the variable is the algebra of functions of graph connections.
-/
import Canon.Lemmas.DefectTQFT.FockRosly.FunctionFamilies
import Canon.Lemmas.DefectTQFT.FockRosly.HolonomyOperators
import Canon.Lemmas.DefectTQFT.FockRosly.LegChain
import Mathlib.Algebra.Algebra.Operations

/-!
# Freeness of the graph algebra

The graph algebra is spanned by the products, in a fixed order of the edges, of one entry for
each edge. Acting on the vacuum of a system of legs and evaluating where the half-edge at the
target carries the group element of the edge and that at the source the unit turns such a product
into the product of the functions of its entries. If these functions are independent modulo the
variable, the algebra has no torsion and its reduction is their span.

## Main results

* `DefectTQFT.FockRosly.span_orderedEntries_eq_top`: the ordered products span.
* `DefectTQFT.FockRosly.exists_reduction`: the reduction, its kernel and its range.
-/

open PowerSeries CategoryTheory MonoidalCategory TensorProduct QuantumGroup
  QuantumGroup.HadicWeightRep Combinatorics Combinatorics.CiliatedGraph

noncomputable section

namespace DefectTQFT.FockRosly

universe u

variable {𝔥 : Type u} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]
  [BraidedCategory (HadicWeightRep Λ B α)]
  {V H : Type*} [Finite V] [Finite H] (Γ : CiliatedGraph V H) (S : Set H)

/-- The crossing of two factors is surjective. -/
theorem crossingOp_surjective (X Y : HadicWeightRep Λ B α) :
    Function.Surjective (crossingOp X Y) :=
  fun z => ⟨crossInv X Y z, crossingOp_crossInv X Y z⟩

/-- The crossing of two legs is surjective. -/
theorem legCrossing_surjective (W W' : HadicWeightRep Λ B α) (a b : Bool) :
    Function.Surjective (legCrossing W W' a b) := by
  cases a <;> cases b <;>
    simp only [legCrossing, LinearMap.coe_comp, LinearEquiv.coe_coe] <;>
    refine (LinearEquiv.surjective _).comp (Function.Surjective.comp ?_ (LinearEquiv.surjective _))
  · exact map_surjective Function.surjective_id (crossingOp_surjective _ _)
  all_goals exact map_surjective (crossingOp_surjective _ _) Function.surjective_id

/-- Reordering is surjective. -/
theorem reorder_surjective (e f : H) (W W' : HadicWeightRep Λ B α) :
    Function.Surjective (Γ.reorder e f W W') := by
  simp only [reorder, ← List.map_reverse]
  induction (Γ.crossingList e f).reverse with
  | nil => exact Function.surjective_id
  | cons p t ih =>
    rw [List.map_cons, List.prod_cons, Module.End.coe_mul]
    exact (legCrossing_surjective _ _ _ _).comp ih

/-- Related elements of the free algebra have one image in the graph algebra. -/
theorem mk_eq_of_rel {x y : TensorAlgebra ℂ⟦X⟧ (EntryModule (Λ := Λ) (B := B) (α := α) S)}
    (h : GraphRel Γ S x y) :
    RelationAlgebra.mk (Λ := Λ) (B := B) (α := α) Γ S x = RelationAlgebra.mk Γ S y :=
  RingQuot.mkAlgHom_rel ℂ⟦X⟧ h

/-- Every element of the graph algebra comes from the free algebra. -/
theorem mk_surjective :
    Function.Surjective (RelationAlgebra.mk (Λ := Λ) (B := B) (α := α) Γ S) :=
  RingQuot.mkAlgHom_surjective ℂ⟦X⟧ _

omit [Finite H] [BraidedCategory (HadicWeightRep Λ B α)] in
/-- A generator of the free algebra is an entry. -/
theorem ι_of_eq_freeEntry [DecidableEq (S × HadicWeightRep Λ B α)]
    (p : S × HadicWeightRep Λ B α) (z : EntrySpace p.2) :
    TensorAlgebra.ι ℂ⟦X⟧ (DirectSum.of (fun p => EntrySpace p.2) p z :
      EntryModule (Λ := Λ) (B := B) (α := α) S) = freeEntry S p.1 p.2 z := by
  obtain ⟨e, W⟩ := p
  simp only [freeEntry, LinearMap.comp_apply, DirectSum.lof_eq_of]
  congr
  exact Subsingleton.elim _ _

/-- The entries of an edge in the graph algebra, as a map from the coend. -/
def coendEntry (e : S) :
    EntryCoend Λ B α →ₗ[ℂ⟦X⟧] RelationAlgebra (Λ := Λ) (B := B) (α := α) Γ S :=
  EntryCoend.desc fun W => (RelationAlgebra.mk (Λ := Λ) (B := B) (α := α) Γ S).toLinearMap ∘ₗ
    freeEntry S e W

/-- Its value on an entry. -/
theorem coendEntry_incl (e : S) {W : HadicWeightRep Λ B α} (z : EntryPair W) :
    coendEntry Γ S e (EntryCoend.incl W z) =
      RelationAlgebra.mk (Λ := Λ) (B := B) (α := α) Γ S (freeEntry S e W z) :=
  EntryCoend.desc_incl (fun W W' g φ v =>
    mk_eq_of_rel Γ S (Or.inl ⟨e, W, W', g, φ, v, rfl, rfl⟩)) z

/-- The products of two entries of given edges lie in the products of the two ranges. -/
theorem mk_freeProduct_mem (e f : S) {W W' : HadicWeightRep Λ B α}
    (u : EntrySpace W ⊗[ℂ⟦X⟧] EntrySpace W') :
    RelationAlgebra.mk (Λ := Λ) (B := B) (α := α) Γ S (freeProduct S e f W W' u) ∈
      LinearMap.range (coendEntry (Λ := Λ) (B := B) (α := α) Γ S e) *
        LinearMap.range (coendEntry Γ S f) := by
  induction u using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]; exact zero_mem _
  | add a b ha hb => rw [map_add, map_add]; exact add_mem ha hb
  | tmul z z' =>
    change RelationAlgebra.mk Γ S (freeEntry S e W z * freeEntry S f W' z') ∈ _
    rw [map_mul]
    exact Submodule.mul_mem_mul ⟨_, coendEntry_incl Γ S e (W := W) z⟩
      ⟨_, coendEntry_incl Γ S f (W := W') z'⟩

/-- An entry of a product with any form lies in the range of the entries of its edge. -/
theorem mk_fusion_mem (e : S) {W W' : HadicWeightRep Λ B α}
    (u : EntrySpace W ⊗[ℂ⟦X⟧] EntrySpace W') :
    RelationAlgebra.mk (Λ := Λ) (B := B) (α := α) Γ S
        (freeProduct S e e W W' (Γ.reorder e.1 e.1 W W' u)) ∈
      LinearMap.range (coendEntry (Λ := Λ) (B := B) (α := α) Γ S e) := by
  induction u using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero]; exact zero_mem _
  | add a b ha hb => rw [map_add, map_add, map_add]; exact add_mem ha hb
  | tmul z z' =>
    induction z using TensorProduct.induction_on with
    | zero => rw [zero_tmul, map_zero, map_zero, map_zero]; exact zero_mem _
    | add a b ha hb => rw [add_tmul, map_add, map_add, map_add]; exact add_mem ha hb
    | tmul φ v =>
      induction z' using TensorProduct.induction_on with
      | zero => rw [tmul_zero, map_zero, map_zero, map_zero]; exact zero_mem _
      | add a b ha hb => rw [tmul_add, map_add, map_add, map_add]; exact add_mem ha hb
      | tmul ψ w =>
        refine ⟨EntryCoend.incl (W ⊗ W') (TensorProduct.dualDistrib ℂ⟦X⟧ W.M W'.M
          (φ ⊗ₜ[ℂ⟦X⟧] ψ) ⊗ₜ[ℂ⟦X⟧] (v ⊗ₜ[ℂ⟦X⟧] w)), ?_⟩
        rw [coendEntry_incl]
        exact (mk_eq_of_rel Γ S
          (Or.inr (Or.inr (Or.inl ⟨e, W, W', φ, v, ψ, w, rfl, rfl⟩)))).symm

/-- The entries of one edge are closed under products. -/
theorem range_coendEntry_mul_self (e : S) :
    LinearMap.range (coendEntry (Λ := Λ) (B := B) (α := α) Γ S e) *
      LinearMap.range (coendEntry Γ S e) ≤ LinearMap.range (coendEntry Γ S e) := by
  refine Submodule.mul_le.2 ?_
  rintro _ ⟨c, rfl⟩ _ ⟨c', rfl⟩
  classical
  induction c using DirectSum.induction_on with
  | zero => rw [map_zero, zero_mul]; exact zero_mem _
  | add a b ha hb => rw [map_add, add_mul]; exact add_mem ha hb
  | of μ z =>
    induction c' using DirectSum.induction_on with
    | zero => rw [map_zero, mul_zero]; exact zero_mem _
    | add a b ha hb => rw [map_add, mul_add]; exact add_mem ha hb
    | of ν z' =>
      obtain ⟨u, hu⟩ := reorder_surjective Γ e.1 e.1 (highestRep μ) (highestRep ν) (z ⊗ₜ[ℂ⟦X⟧] z')
      have h := mk_fusion_mem Γ S e u
      rw [hu] at h
      rw [← DirectSum.lof_eq_of ℂ⟦X⟧, ← DirectSum.lof_eq_of ℂ⟦X⟧]
      change coendEntry Γ S e (EntryCoend.lof μ z) * coendEntry Γ S e (EntryCoend.lof ν z') ∈ _
      rw [← EntryCoend.incl_highestRep, ← EntryCoend.incl_highestRep, coendEntry_incl,
        coendEntry_incl, ← map_mul]
      exact h

/-- The entries of two edges exchange. -/
theorem range_coendEntry_mul_comm {e f : S} (hne : e ≠ f) :
    LinearMap.range (coendEntry (Λ := Λ) (B := B) (α := α) Γ S e) *
      LinearMap.range (coendEntry Γ S f) ≤
        LinearMap.range (coendEntry Γ S f) * LinearMap.range (coendEntry Γ S e) := by
  refine Submodule.mul_le.2 ?_
  rintro _ ⟨c, rfl⟩ _ ⟨c', rfl⟩
  classical
  induction c using DirectSum.induction_on with
  | zero => rw [map_zero, zero_mul]; exact zero_mem _
  | add a b ha hb => rw [map_add, add_mul]; exact add_mem ha hb
  | of μ z =>
    induction c' using DirectSum.induction_on with
    | zero => rw [map_zero, mul_zero]; exact zero_mem _
    | add a b ha hb => rw [map_add, mul_add]; exact add_mem ha hb
    | of ν z' =>
      obtain ⟨u, hu⟩ := reorder_surjective Γ e.1 f.1 (highestRep μ) (highestRep ν) (z ⊗ₜ[ℂ⟦X⟧] z')
      rw [← DirectSum.lof_eq_of ℂ⟦X⟧, ← DirectSum.lof_eq_of ℂ⟦X⟧]
      change coendEntry Γ S e (EntryCoend.lof μ z) * coendEntry Γ S f (EntryCoend.lof ν z') ∈ _
      rw [← EntryCoend.incl_highestRep, ← EntryCoend.incl_highestRep, coendEntry_incl,
        coendEntry_incl, ← map_mul]
      change RelationAlgebra.mk Γ S (freeProduct S e f _ _ (z ⊗ₜ[ℂ⟦X⟧] z')) ∈ _
      rw [← hu]
      clear hu z z'
      induction u using TensorProduct.induction_on with
      | zero => rw [map_zero, map_zero, map_zero]; exact zero_mem _
      | add a b ha hb => rw [map_add, map_add, map_add]; exact add_mem ha hb
      | tmul z z' =>
        refine Set.mem_of_eq_of_mem ?_ (mk_freeProduct_mem Γ S f e
          (Γ.reorder f.1 e.1 (highestRep ν) (highestRep μ) (z' ⊗ₜ[ℂ⟦X⟧] z)))
        exact mk_eq_of_rel Γ S
          (Or.inr (Or.inr (Or.inr ⟨e, f, hne, _, _, z, z', rfl, rfl⟩)))

/-- The unit is an entry of any edge. -/
theorem one_mem_range_coendEntry (e : S) :
    (1 : RelationAlgebra (Λ := Λ) (B := B) (α := α) Γ S) ∈ LinearMap.range (coendEntry Γ S e) := by
  refine ⟨EntryCoend.incl (trivial Λ B α)
    ((LinearMap.id : ℂ⟦X⟧ →ₗ[ℂ⟦X⟧] ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (1 : ℂ⟦X⟧)), ?_⟩
  rw [coendEntry_incl]
  refine (mk_eq_of_rel Γ S
    (Or.inr (Or.inl ⟨e, LinearMap.id, (1 : ℂ⟦X⟧), rfl, rfl⟩))).trans ?_
  exact ((RelationAlgebra.mk (Λ := Λ) (B := B) (α := α) Γ S).commutes _).trans (map_one _)

/-- The ordered products of one entry for each edge of a list. -/
def orderedEntries : List S → Submodule ℂ⟦X⟧ (RelationAlgebra (Λ := Λ) (B := B) (α := α) Γ S)
  | [] => 1
  | e :: l => LinearMap.range (coendEntry Γ S e) * orderedEntries l

/-- An entry of an edge of the list may be moved into the products. -/
theorem range_mul_orderedEntries {f : S} : ∀ {l : List S}, f ∈ l →
    LinearMap.range (coendEntry (Λ := Λ) (B := B) (α := α) Γ S f) * orderedEntries Γ S l ≤
      orderedEntries Γ S l
  | e :: l, hmem => by
    rw [orderedEntries, ← mul_assoc]
    rcases eq_or_ne f e with rfl | hne
    · exact mul_le_mul_left (range_coendEntry_mul_self Γ S f) _
    · refine (mul_le_mul_left (range_coendEntry_mul_comm Γ S hne) _).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_right
        (range_mul_orderedEntries ((List.mem_cons.1 hmem).resolve_left hne)) _

/-- The ordered products contain the unit. -/
theorem one_mem_orderedEntries : ∀ l : List S,
    (1 : RelationAlgebra (Λ := Λ) (B := B) (α := α) Γ S) ∈ orderedEntries Γ S l
  | [] => Submodule.one_le.1 le_rfl
  | e :: l => by
    have h := Submodule.mul_mem_mul (one_mem_range_coendEntry (Λ := Λ) (B := B) (α := α) Γ S e)
      (one_mem_orderedEntries l)
    rwa [one_mul] at h

/-- **The ordered products of one entry for each edge span the graph algebra.** -/
theorem span_orderedEntries_eq_top {l : List S} (hl : ∀ e, e ∈ l) :
    orderedEntries (Λ := Λ) (B := B) (α := α) Γ S l = ⊤ := by
  classical
  refine eq_top_iff.2 fun a ha => ?_
  clear ha
  obtain ⟨t, rfl⟩ := mk_surjective Γ S a
  suffices h : ∀ b ∈ orderedEntries (Λ := Λ) (B := B) (α := α) Γ S l,
      RelationAlgebra.mk Γ S t * b ∈ orderedEntries Γ S l by
    have := h 1 (one_mem_orderedEntries Γ S l)
    rwa [mul_one] at this
  induction t using TensorAlgebra.induction with
  | algebraMap r =>
    intro b hb
    rw [AlgHom.commutes, ← Algebra.smul_def]
    exact Submodule.smul_mem _ r hb
  | ι m =>
    induction m using DirectSum.induction_on with
    | zero => intro b _; rw [map_zero, map_zero, zero_mul]; exact zero_mem _
    | add x y hx hy =>
      intro b hb
      rw [map_add, map_add, add_mul]
      exact add_mem (hx b hb) (hy b hb)
    | of p z =>
      intro b hb
      obtain ⟨e, W⟩ := p
      rw [ι_of_eq_freeEntry]
      exact range_mul_orderedEntries Γ S (hl e)
        (Submodule.mul_mem_mul ⟨_, coendEntry_incl Γ S e (W := W) z⟩ hb)
  | mul x y hx hy =>
    intro b hb
    rw [map_mul, mul_assoc]
    exact hx _ (hy b hb)
  | add x y hx hy =>
    intro b hb
    rw [map_add, add_mul]
    exact add_mem (hx b hb) (hy b hb)

/-- The products in the order of a list of basis entries, indexed by the maps to the index
type, span the ordered products. -/
theorem orderedEntries_le_span {P : Type*} (b : Module.Basis P ℂ⟦X⟧ (EntryCoend Λ B α))
    [Nonempty P] : ∀ {l : List S}, l.Nodup →
      orderedEntries Γ S l ≤ Submodule.span ℂ⟦X⟧
        (Set.range fun J : S → P => (l.map fun e => coendEntry Γ S e (b (J e))).prod)
  | [], _ => Submodule.one_le.2 (Submodule.subset_span ⟨fun _ => Classical.arbitrary P, rfl⟩)
  | e :: l, hnd => by
    classical
    obtain ⟨he, hl⟩ := List.nodup_cons.1 hnd
    rw [orderedEntries]
    have hr : LinearMap.range (coendEntry Γ S e) =
        Submodule.span ℂ⟦X⟧ (Set.range (coendEntry Γ S e ∘ b)) := by
      rw [LinearMap.range_eq_map, ← b.span_eq, Submodule.map_span, ← Set.range_comp]
    refine (mul_le_mul' (le_of_eq hr) (orderedEntries_le_span b hl)).trans
      ((Submodule.span_mul_span _ _ _).trans_le (Submodule.span_le.2 ?_))
    · rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨J, rfl⟩, rfl⟩
      refine Submodule.subset_span ⟨Function.update J e i, ?_⟩
      simp only [List.map_cons, List.prod_cons, Function.update_self, Function.comp_apply]
      congr 2
      refine List.map_congr_left fun x hx => ?_
      rw [Function.update_of_ne (a := x) (a' := e) (by rintro rfl; exact he hx)]

variable {G : Type*} [Monoid G]
  {ev : EntryCoend Λ B α →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] (G → ℂ)}

omit [BraidedCategory (HadicWeightRep Λ B α)] in
/-- The half-edge connection of a connection: the element of an edge at its target and the unit
elsewhere. -/
theorem exists_halfEdge (hS : Γ.IsOrientation S) :
    ∃ γ : (S → G) → H → G, ∀ (g : S → G) (e : S),
      γ g (Γ.edgeEnd e false) = 1 ∧ γ g (Γ.edgeEnd e true) = g e := by
  classical
  refine ⟨fun g h => if hh : Γ.flip h ∈ S then g ⟨Γ.flip h, hh⟩ else 1, fun g e => ⟨?_, ?_⟩⟩
  · exact dif_neg ((hS e.1).1 e.2)
  · change (if hh : Γ.flip (Γ.flip e.1) ∈ S then g ⟨Γ.flip (Γ.flip e.1), hh⟩ else 1) = g e
    rw [dif_pos (by rw [Γ.flip_flip]; exact e.2)]
    exact congrArg g (Subtype.ext (Γ.flip_flip _))

variable {N : Type*} [AddCommGroup N] [Module ℂ⟦X⟧ N]
  {op : H → ∀ W : HadicWeightRep Λ B α, EntryPair W →ₗ[ℂ⟦X⟧] Module.End ℂ⟦X⟧ N}
  {θ : N →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] ((H → G) → ℂ)}

omit [BraidedCategory (HadicWeightRep Λ B α)] in
/-- The evaluation carries a holonomy to the value of the entry at the product of the elements at
the two ends. -/
theorem eval_holonomyOp
    (hθ : ∀ h (W : HadicWeightRep Λ B α) (z : EntryPair W) (m : N) (g : H → G),
      θ (op h W z m) g = ev (EntryCoend.incl W z) (g h) * θ m g)
    (hcomp : ∀ (W : HadicWeightRep Λ B α) (J : Type) [Fintype J] (b : Module.Basis J ℂ⟦X⟧ W.M)
      (φ : Module.Dual ℂ⟦X⟧ W.M) (v : W.M) (x y : G),
      ev (EntryCoend.incl W (φ ⊗ₜ[ℂ⟦X⟧] v)) (x * y) = ∑ k,
        ev (EntryCoend.incl W (φ ⊗ₜ[ℂ⟦X⟧] b k)) x *
          ev (EntryCoend.incl W (b.coord k ⊗ₜ[ℂ⟦X⟧] v)) y)
    (e : H) {W : HadicWeightRep Λ B α} (z : EntryPair W) (m : N) (g : H → G) :
    θ (holonomyOp Γ op e W z m) g =
      ev (EntryCoend.incl W z) (g (Γ.edgeEnd e true) * g (Γ.edgeEnd e false)) * θ m g := by
  classical
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, Pi.add_apply, add_mul, ha, hb]
  | tmul φ v =>
    rw [holonomyOp_tmul Γ op e W (Module.finBasis ℂ⟦X⟧ W.M),
      hcomp W _ (Module.finBasis ℂ⟦X⟧ W.M), Finset.sum_mul, LinearMap.sum_apply, map_sum,
      Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> rw [Module.End.mul_apply, hθ, hθ] <;> ring

/-- **The reduction of the graph algebra, from operators with an evaluation.** -/
theorem exists_reduction (hS : Γ.IsOrientation S)
    (hfree : Module.Free ℂ⟦X⟧ N)
    (hθ : ∀ h (W : HadicWeightRep Λ B α) (z : EntryPair W) (m : N) (g : H → G),
      θ (op h W z m) g = ev (EntryCoend.incl W z) (g h) * θ m g)
    {u : N} (hu : θ u = 1)
    (hcomp : ∀ (W : HadicWeightRep Λ B α) (J : Type) [Fintype J] (b : Module.Basis J ℂ⟦X⟧ W.M)
      (φ : Module.Dual ℂ⟦X⟧ W.M) (v : W.M) (x y : G),
      ev (EntryCoend.incl W (φ ⊗ₜ[ℂ⟦X⟧] v)) (x * y) = ∑ k,
        ev (EntryCoend.incl W (φ ⊗ₜ[ℂ⟦X⟧] b k)) x *
          ev (EntryCoend.incl W (b.coord k ⊗ₜ[ℂ⟦X⟧] v)) y)
    (Φ : RelationAlgebra (Λ := Λ) (B := B) (α := α) Γ S →ₐ[ℂ⟦X⟧] Module.End ℂ⟦X⟧ N)
    (hΦ : ∀ (e : S) (W : HadicWeightRep Λ B α) (z : EntryPair W),
      Φ (RelationAlgebra.mk (Λ := Λ) (B := B) (α := α) Γ S (freeEntry S e W z)) =
        holonomyOp Γ op e.1 W z)
    [Fintype S] {P : Type*} [Nonempty P] (b : Module.Basis P ℂ⟦X⟧ (EntryCoend Λ B α))
    (hli : LinearIndependent ℂ fun J : S → P => prodFun fun s => ev (b (J s))) :
    ∃ ρ : RelationAlgebra (Λ := Λ) (B := B) (α := α) Γ S →+* ((S → G) → ℂ),
      (∀ f : ℂ⟦X⟧, ρ (algebraMap ℂ⟦X⟧ _ f) = algebraMap ℂ _ (constantCoeff f)) ∧
      (∀ (e : S) (W : HadicWeightRep Λ B α) (z : EntryPair W) (g : S → G),
        ρ (RelationAlgebra.mk (Λ := Λ) (B := B) (α := α) Γ S (freeEntry S e W z)) g =
          ev (EntryCoend.incl W z) (g e)) ∧
      (∀ a, ρ a = 0 ↔ ∃ c, (X : ℂ⟦X⟧) • c = a) ∧
      (∀ a : RelationAlgebra (Λ := Λ) (B := B) (α := α) Γ S, (X : ℂ⟦X⟧) • a = 0 → a = 0) ∧
      Set.range ρ = Submodule.span ℂ
        (Set.range fun J : S → P => prodFun fun s => ev (b (J s))) := by
  classical
  obtain ⟨γ, hγ⟩ := exists_halfEdge (G := G) Γ S hS
  -- an element multiplies the evaluations by the evaluation of its value on the vacuum
  have key : ∀ a (m : N) (g : S → G),
      θ (Φ a m) (γ g) = θ (Φ a u) (γ g) * θ m (γ g) := by
    intro a
    obtain ⟨t, rfl⟩ := mk_surjective Γ S a
    induction t using TensorAlgebra.induction with
    | algebraMap r =>
      intro m g
      simp only [AlgHom.commutes, Module.algebraMap_end_apply, map_smulₛₗ, Pi.smul_apply,
        smul_eq_mul, hu, Pi.one_apply, mul_one]
    | ι x =>
      induction x using DirectSum.induction_on with
      | zero => intro m g; simp
      | add x y hx hy =>
        intro m g
        simp only [map_add, LinearMap.add_apply, Pi.add_apply, add_mul]
        rw [hx, hy]
      | of p z =>
        intro m g
        obtain ⟨e, W⟩ := p
        rw [ι_of_eq_freeEntry, hΦ e W z]
        have h1 := eval_holonomyOp Γ hθ hcomp e.1 (W := W) z m (γ g)
        have h2 := eval_holonomyOp Γ hθ hcomp e.1 (W := W) z u (γ g)
        rw [hu, Pi.one_apply, mul_one] at h2
        exact h1.trans (congrArg (· * θ m (γ g)) h2.symm)
    | mul x y hx hy =>
      intro m g
      simp only [map_mul, Module.End.mul_apply]
      rw [hx, hy, hx (Φ _ u), mul_assoc]
    | add x y hx hy =>
      intro m g
      simp only [map_add, LinearMap.add_apply, Pi.add_apply, add_mul]
      rw [hx, hy]
  let ρ : RelationAlgebra (Λ := Λ) (B := B) (α := α) Γ S →+* ((S → G) → ℂ) :=
    { toFun := fun a g => θ (Φ a u) (γ g)
      map_one' := funext fun g => by simp [hu]
      map_mul' := fun a c => funext fun g => by
        rw [map_mul, Module.End.mul_apply, key]
        rfl
      map_zero' := funext fun g => by simp
      map_add' := fun a c => funext fun g => by simp }
  have hρ : ∀ f : ℂ⟦X⟧, ρ (algebraMap ℂ⟦X⟧ _ f) = algebraMap ℂ _ (constantCoeff f) := fun f =>
    funext fun g => by
      change θ (Φ (algebraMap ℂ⟦X⟧ _ f) u) (γ g) = _
      rw [AlgHom.commutes, Module.algebraMap_end_apply, map_smulₛₗ, Pi.smul_apply, hu,
        Pi.one_apply, smul_eq_mul, mul_one]
      rfl
  have hρsmul : ∀ (f : ℂ⟦X⟧) a, ρ (f • a) = constantCoeff f • ρ a := fun f a => by
    rw [Algebra.smul_def, map_mul, hρ, ← Algebra.smul_def]
  have hentry : ∀ (e : S) (W : HadicWeightRep Λ B α) (z : EntryPair W) (g : S → G),
      ρ (RelationAlgebra.mk (Λ := Λ) (B := B) (α := α) Γ S (freeEntry S e W z)) g =
        ev (EntryCoend.incl W z) (g e) := fun e W z g => by
    change θ (Φ _ u) (γ g) = _
    rw [hΦ, eval_holonomyOp Γ hθ hcomp, hu, Pi.one_apply, mul_one, (hγ g e).1, (hγ g e).2,
      mul_one]
  have hcoend : ∀ (e : S) (c : EntryCoend Λ B α) (g : S → G),
      ρ (coendEntry Γ S e c) g = ev c (g e) := by
    intro e c g
    induction c using DirectSum.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]
    | of μ z =>
      rw [← DirectSum.lof_eq_of ℂ⟦X⟧]
      change ρ (coendEntry Γ S e (EntryCoend.lof μ z)) g = ev (EntryCoend.lof μ z) (g e)
      rw [← EntryCoend.incl_highestRep, coendEntry_incl, hentry]
  let l := (Finset.univ : Finset S).toList
  let mon : (S → P) → RelationAlgebra (Λ := Λ) (B := B) (α := α) Γ S := fun J =>
    (l.map fun e => coendEntry Γ S e (b (J e))).prod
  have hmon : ∀ J, ρ (mon J) = prodFun fun s => ev (b (J s)) := fun J => funext fun g => by
    rw [map_list_prod, List.map_map, Pi.list_prod_apply, List.map_map, prodFun,
      ← Finset.prod_map_toList]
    exact congrArg List.prod (List.map_congr_left fun e _ => hcoend e _ g)
  have hspan : ∀ a, ∃ c : (S → P) →₀ ℂ⟦X⟧, Finsupp.linearCombination ℂ⟦X⟧ mon c = a := fun a => by
    have h := orderedEntries_le_span Γ S b (Finset.nodup_toList (Finset.univ : Finset S))
      ((span_orderedEntries_eq_top Γ S fun e => Finset.mem_toList.2 (Finset.mem_univ e)).ge
        (Submodule.mem_top (x := a)))
    exact (Finsupp.mem_span_range_iff_exists_finsupp).1 h |>.imp fun c hc =>
      (Finsupp.linearCombination_apply _ c).trans hc
  have hval : ∀ c : (S → P) →₀ ℂ⟦X⟧, ρ (Finsupp.linearCombination ℂ⟦X⟧ mon c) =
      Finsupp.linearCombination ℂ (fun J => prodFun fun s => ev (b (J s)))
        (c.mapRange constantCoeff (map_zero _)) := fun c => by
    induction c using Finsupp.induction_linear with
    | zero => rw [map_zero, map_zero, Finsupp.mapRange_zero, map_zero]
    | add c d hc hd => rw [map_add, map_add, hc, hd, Finsupp.mapRange_add (map_add _), map_add]
    | single J r =>
      rw [Finsupp.mapRange_single, Finsupp.linearCombination_single,
        Finsupp.linearCombination_single, hρsmul, hmon]
  -- a relation among the values is a multiple of the variable
  have hdiv : ∀ c : (S → P) →₀ ℂ⟦X⟧, ρ (Finsupp.linearCombination ℂ⟦X⟧ mon c) = 0 →
      ∃ c' : (S → P) →₀ ℂ⟦X⟧, c = (X : ℂ⟦X⟧) • c' := by
    intro c hc
    rw [hval] at hc
    have h0 := linearIndependent_iff.1 hli _ hc
    have hdvd : ∀ J, (X : ℂ⟦X⟧) ∣ c J := fun J => X_dvd_iff.2 (by simpa using congr($h0 J))
    choose d hd using hdvd
    refine ⟨Finsupp.onFinset c.support (fun J => if c J = 0 then 0 else d J) fun J hJ => ?_,
      Finsupp.ext fun J => ?_⟩
    · exact Finsupp.mem_support_iff.2 fun e => hJ (if_pos e)
    · rw [Finsupp.smul_apply, Finsupp.onFinset_apply, smul_eq_mul]
      split_ifs with e
      · rw [e, mul_zero]
      · exact hd J
  -- the action on the vacuum is injective
  have hinj : ∀ a, Φ a u = 0 → a = 0 := by
    intro a ha
    obtain ⟨c, rfl⟩ := hspan a
    suffices h : ∀ (k : ℕ) (c : (S → P) →₀ ℂ⟦X⟧),
        Φ (Finsupp.linearCombination ℂ⟦X⟧ mon c) u = 0 → ∀ J, (X : ℂ⟦X⟧) ^ k ∣ c J by
      have hc : c = 0 := Finsupp.ext fun J => PowerSeries.ext fun k => by
        rw [Finsupp.zero_apply, map_zero]
        exact X_pow_dvd_iff.1 (h (k + 1) c ha J) k k.lt_succ_self
      rw [hc, map_zero]
    intro k
    induction k with
    | zero => intro c _ J; simp
    | succ k ih =>
      intro c hc J
      obtain ⟨c', rfl⟩ := hdiv c (funext fun g => by
        change θ (Φ _ u) (γ g) = 0
        rw [hc, map_zero, Pi.zero_apply])
      rw [map_smul, map_smul, LinearMap.smul_apply] at hc
      rw [Finsupp.smul_apply, smul_eq_mul, pow_succ']
      exact mul_dvd_mul_left _ (ih c' (smul_eq_zero.1 hc |>.resolve_left X_ne_zero) J)
  refine ⟨ρ, hρ, hentry, fun a => ⟨fun ha => ?_, ?_⟩, fun a ha => hinj a ?_, ?_⟩
  · obtain ⟨c, rfl⟩ := hspan a
    obtain ⟨c', rfl⟩ := hdiv c ha
    exact ⟨_, (map_smul _ _ _).symm⟩
  · rintro ⟨c, rfl⟩
    rw [hρsmul, constantCoeff_X, zero_smul]
  · have h : Φ ((X : ℂ⟦X⟧) • a) u = 0 := by rw [ha]; simp
    rw [map_smul, LinearMap.smul_apply] at h
    exact (smul_eq_zero.1 h).resolve_left X_ne_zero
  · refine Set.Subset.antisymm ?_ fun x hx => ?_
    · rintro _ ⟨a, rfl⟩
      obtain ⟨c, rfl⟩ := hspan a
      rw [hval]
      exact Finsupp.mem_span_range_iff_exists_finsupp.2
        ⟨_, (Finsupp.linearCombination_apply _ _).symm⟩
    · obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hx
      refine ⟨Finsupp.linearCombination ℂ⟦X⟧ mon (c.mapRange C (map_zero _)), ?_⟩
      have hc : (c.mapRange C (map_zero _)).mapRange constantCoeff (map_zero _) = c :=
        Finsupp.ext fun J => by simp
      rw [hval, hc, Finsupp.linearCombination_apply]

end DefectTQFT.FockRosly
