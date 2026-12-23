/-
The rank of an edge map of a cube of complexes, from the homology of the edge.
-/
import Canon.Lemmas.FloerAnalysis.BDC.CubePage

/-!
# The rank of an edge map

The complex of two positions `v`, `w` of consecutive heights is the mapping cone of the component
of the differential from `v` to `w`.  So `dim H(v, w) + 2 · rank (edge map)` is the sum of the
dimensions of `H(v)` and `H(w)` (`CubePage.finrank_pair_add`), and the edge map is onto, one to
one or bijective as soon as `H(v, w)` is as small as such a map allows.

## Main results

* `CubeComplex.nonempty_homology_union_equiv_cone`: a convex set divided into a lower and an
  upper part has the homology of a cone.
* `CubePage.finrank_pair_add`: the rank of an edge map.
* `CubePage.edgeMap_surjective_of_finrank`, `CubePage.edgeMap_injective_of_finrank`,
  `CubePage.edgeMap_bijective_of_finrank`: the three extreme cases.
-/

namespace FloerAnalysis

open HeegaardFloer Finsupp Module

namespace CubeComplex

variable {X P : Type*} {pos : X → P}

/-- The value of an included element inside the set. -/
theorem extend_apply_of_mem {C : Set P} (u : {x // pos x ∈ C} →₀ ZMod 2) {x : X}
    (hx : pos x ∈ C) : extend pos C u x = u ⟨x, hx⟩ :=
  Finsupp.mapDomain_apply (f := Subtype.val) Subtype.val_injective u ⟨x, hx⟩

/-- The elements at the positions of two disjoint sets are the pairs of their parts. -/
noncomputable def unionEquivProd {A B : Set P} (hdis : Disjoint A B) :
    ({x // pos x ∈ A ∪ B} →₀ ZMod 2) ≃ₗ[ZMod 2]
      ({x // pos x ∈ B} →₀ ZMod 2) × ({x // pos x ∈ A} →₀ ZMod 2) :=
  LinearEquiv.ofLinearMap
    ((restrict pos B).prod (restrict pos A) ∘ₗ extend pos (A ∪ B))
    (restrict pos (A ∪ B) ∘ₗ ((extend pos B).coprod (extend pos A)))
    (LinearMap.ext fun p => by
      have hE : extend pos (A ∪ B) (restrict pos (A ∪ B) (extend pos B p.1 + extend pos A p.2)) =
          extend pos B p.1 + extend pos A p.2 := extend_restrict fun x hx => by
        rw [Finsupp.add_apply, extend_apply_of_notMem _ fun h => hx (Or.inr h),
          extend_apply_of_notMem _ fun h => hx (Or.inl h), add_zero]
      refine Prod.ext (Finsupp.ext fun z => ?_) (Finsupp.ext fun z => ?_)
      · change extend pos (A ∪ B) (restrict pos (A ∪ B)
          (extend pos B p.1 + extend pos A p.2)) z.1 = p.1 z
        rw [hE, Finsupp.add_apply, extend_apply_of_mem _ z.2,
          extend_apply_of_notMem _ (Set.disjoint_right.1 hdis z.2), add_zero]
      · change extend pos (A ∪ B) (restrict pos (A ∪ B)
          (extend pos B p.1 + extend pos A p.2)) z.1 = p.2 z
        rw [hE, Finsupp.add_apply, extend_apply_of_mem _ z.2,
          extend_apply_of_notMem _ (Set.disjoint_left.1 hdis z.2), zero_add])
    (LinearMap.ext fun u => Finsupp.ext fun z => by
      change (extend pos B (restrict pos B (extend pos (A ∪ B) u)) +
        extend pos A (restrict pos A (extend pos (A ∪ B) u)) : X →₀ ZMod 2) z.1 = u z
      rw [Finsupp.add_apply]
      rcases z.2 with hz | hz
      · rw [extend_apply_of_notMem _ (Set.disjoint_left.1 hdis hz), zero_add,
          extend_apply_of_mem _ hz]
        exact extend_apply_of_mem u z.2
      · rw [extend_apply_of_notMem _ (Set.disjoint_right.1 hdis hz), add_zero,
          extend_apply_of_mem _ hz]
        exact extend_apply_of_mem u z.2)

variable [PartialOrder P] {d : (X →₀ ZMod 2) →ₗ[ZMod 2] (X →₀ ZMod 2)}
  (hmono : ∀ x y, d (Finsupp.single x 1) y ≠ 0 → pos x ≤ pos y)
include hmono

/-- **A divided convex set is a cone.**  The complex on `A ∪ B`, no position of `B` lying below
one of `A`, is the cone of the component from `A` to `B`. -/
theorem nonempty_homology_union_equiv_cone {A B : Set P} (hdis : Disjoint A B)
    (hup : ∀ a ∈ A, ∀ b ∈ B, ¬ b ≤ a) :
    Nonempty (differentialHomology (part pos d (A ∪ B)) ≃ₗ[ZMod 2]
      differentialHomology (cone (part pos d B) (part pos d A) (component pos d A B))) := by
  refine ⟨homologyEquivOfEquiv (unionEquivProd (pos := pos) hdis) (LinearMap.ext fun u => ?_)⟩
  have hd : ∀ z : {x // pos x ∈ A ∪ B},
      part pos d (A ∪ B) u z =
        d (extend pos A (restrict pos A (extend pos (A ∪ B) u))) z.1 +
          d (extend pos B (restrict pos B (extend pos (A ∪ B) u))) z.1 := fun z => by
    exact apply_split hmono hdis fun x _ hA hB =>
      extend_apply_of_notMem u fun h => h.elim hA hB
  have hAB : ∀ b (z : {x // pos x ∈ A}), d (extend pos B b) z.1 = 0 := fun b z =>
    apply_eq_zero hmono fun x hx => extend_apply_of_notMem b fun hxB => hup _ z.2 _ hxB hx
  refine Prod.ext (Finsupp.ext fun z => ?_) (Finsupp.ext fun z => ?_)
  · change extend pos (A ∪ B) (part pos d (A ∪ B) u) z.1 =
      d (extend pos B (restrict pos B (extend pos (A ∪ B) u))) z.1 +
        d (extend pos A (restrict pos A (extend pos (A ∪ B) u))) z.1
    rw [extend_apply_of_mem (C := A ∪ B) _ (Or.inr z.2), hd, add_comm]
  · change extend pos (A ∪ B) (part pos d (A ∪ B) u) z.1 =
      d (extend pos A (restrict pos A (extend pos (A ∪ B) u))) z.1
    rw [extend_apply_of_mem (C := A ∪ B) _ (Or.inl z.2), hd, hAB _ z, add_zero]

end CubeComplex

namespace CubePage

open CubeComplex

variable {X P : Type*} [Finite X] [PartialOrder P] [Fintype P] {pos : X → P}
  {d : (X →₀ ZMod 2) →ₗ[ZMod 2] (X →₀ ZMod 2)}
  (hmono : ∀ x y, d (Finsupp.single x 1) y ≠ 0 → pos x ≤ pos y)
  {h : P → ℤ} (hh : StrictMono h) (hd : d ∘ₗ d = 0) {v w : P} (hvw : h w = h v + 1)
include hvw

omit [Finite X] [Fintype P] in
include hh in
/-- Of two positions of consecutive heights the upper one is not below the lower one. -/
theorem not_le_of_height : ∀ a ∈ ({v} : Set P), ∀ b ∈ ({w} : Set P), ¬ b ≤ a := by
  rintro a rfl b rfl hle
  have := hh.monotone hle
  omega

omit [Fintype P] in
/-- **The rank of an edge map**: `dim H(v, w) + 2 · rank` is `dim H(v) + dim H(w)`. -/
theorem finrank_pair_add :
    finrank (ZMod 2) (differentialHomology (part pos d ({v} ∪ {w}))) +
        2 * finrank (ZMod 2) (LinearMap.range (edgeMap hmono hh hvw hd)) =
      finrank (ZMod 2) (differentialHomology (part pos d {v})) +
        finrank (ZMod 2) (differentialHomology (part pos d {w})) := by
  obtain ⟨e⟩ := nonempty_homology_union_equiv_cone hmono (disjoint_pair hvw)
    (not_le_of_height hh hvw)
  rw [e.finrank_eq, add_comm (finrank (ZMod 2) (differentialHomology (part pos d {v})))]
  exact finrank_homology_cone_add (component pos d {v} {w}) _

omit [Fintype P] in
/-- The edge map is onto when the edge has the homology of a kernel. -/
theorem edgeMap_surjective_of_finrank
    (he : finrank (ZMod 2) (differentialHomology (part pos d ({v} ∪ {w}))) +
        finrank (ZMod 2) (differentialHomology (part pos d {w})) =
      finrank (ZMod 2) (differentialHomology (part pos d {v}))) :
    Function.Surjective (edgeMap hmono hh hvw hd) := by
  have := finite_differentialHomology (part pos d {w})
  have := finrank_pair_add hmono hh hd hvw
  exact LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq (by omega))

omit [Fintype P] in
/-- The edge map is one to one when the edge has the homology of a cokernel. -/
theorem edgeMap_injective_of_finrank
    (he : finrank (ZMod 2) (differentialHomology (part pos d ({v} ∪ {w}))) +
        finrank (ZMod 2) (differentialHomology (part pos d {v})) =
      finrank (ZMod 2) (differentialHomology (part pos d {w}))) :
    Function.Injective (edgeMap hmono hh hvw hd) := by
  have := finite_differentialHomology (part pos d {v})
  have := finrank_pair_add hmono hh hd hvw
  have := (edgeMap hmono hh hvw hd).finrank_range_add_finrank_ker
  exact LinearMap.ker_eq_bot.1 (Submodule.finrank_eq_zero.1 (by omega))

omit [Fintype P] in
/-- The edge map is bijective when the edge is acyclic and its two ends have homology of one
dimension. -/
theorem edgeMap_bijective_of_finrank
    (he : finrank (ZMod 2) (differentialHomology (part pos d ({v} ∪ {w}))) = 0)
    (hdim : finrank (ZMod 2) (differentialHomology (part pos d {v})) =
      finrank (ZMod 2) (differentialHomology (part pos d {w}))) :
    Function.Bijective (edgeMap hmono hh hvw hd) :=
  ⟨edgeMap_injective_of_finrank hmono hh hd hvw (by omega),
    edgeMap_surjective_of_finrank hmono hh hd hvw (by omega)⟩

end CubePage

end FloerAnalysis
