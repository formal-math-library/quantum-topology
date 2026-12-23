/-
The cohomology of the part of the realisation of a cube diagram over an antichain of vertices.
-/
import Canon.Lemmas.Burnside.CubeConstantPair
import Canon.Lemmas.Burnside.CubePlusOrder
import Canon.Lemmas.Burnside.CubeRestrictCohomology

/-!
# The part of a realisation over an antichain

Let `G` be a homotopy coherent diagram of pointed spaces on the cube category `2^n` that has
cofibre sequences, and let `W` be an antichain of vertices: no morphism joins two different
vertices of `W`.  Then `W` is convex, every vertex `v` of `W` is both closed in `W` under the
morphisms and the complement of such a subset, so the part of the realisation over `v` maps to
the part over `W` and the part over `W` maps to the part over `v`.  The homomorphisms induced by
the first maps identify the cohomology of the part over `W` with the product of the cohomology
of the parts over the vertices of `W`; the inverse is the sum of the homomorphisms induced by
the second maps.

## Main definitions

* `Burnside.CubePlus.restrictCohomologyVertexEquiv R M hG hW q`: the isomorphism of the
  cohomology of the part over an antichain `W` with the product of the cohomology of the parts
  over the vertices of `W`.

## Main results

* `Burnside.Cube.isConvex_of_antichain`: an antichain is convex.
* `Burnside.CubePlus.restrictCohomologyVertexEquiv_apply`,
  `Burnside.CubePlus.restrictCohomologyVertexEquiv_symm_apply`: the isomorphism and its inverse
  in terms of the maps between the parts.
-/

universe w v u

open CategoryTheory HomotopyCoherentDiagram Topology AlgebraicTopology

namespace Burnside

namespace Cube

variable {n : ℕ} {W : Set (Cube n)}

/-- An antichain of vertices of the cube is convex. -/
theorem isConvex_of_antichain (hW : ∀ x ∈ W, ∀ y ∈ W, Nonempty (x ⟶ y) → x = y) :
    IsConvex W := by
  rintro x y z ⟨f⟩ ⟨g⟩ hx hz
  obtain rfl := hW x hx z hz ⟨f ≫ g⟩
  obtain rfl := eq_of_hom f g
  exact hx

/-- A vertex of an antichain is restrictable to the antichain: the part of a realisation over
the vertex maps to the part over the antichain. -/
theorem isRestrictable_singleton_of_antichain
    (hW : ∀ x ∈ W, ∀ y ∈ W, Nonempty (x ⟶ y) → x = y) {v : Cube n} (hv : v ∈ W) :
    IsRestrictable ({v} : Set (Cube n)) W := by
  rintro x y hxy hx hy
  obtain rfl := Set.mem_singleton_iff.1 hx
  exact ⟨hv, Set.mem_singleton_iff.2 (hW x hv y hy hxy).symm⟩

/-- An antichain is restrictable to each of its vertices: the part of a realisation over the
antichain maps to the part over the vertex. -/
theorem isRestrictable_of_antichain_singleton
    (hW : ∀ x ∈ W, ∀ y ∈ W, Nonempty (x ⟶ y) → x = y) {v : Cube n} (hv : v ∈ W) :
    IsRestrictable W ({v} : Set (Cube n)) := by
  rintro x y hxy hx hy
  obtain rfl := Set.mem_singleton_iff.1 hy
  exact ⟨Set.mem_singleton_iff.2 (hW x hx y hv hxy), hv⟩

/-- A vertex of an antichain is restrictable to every vertex of the antichain. -/
theorem isRestrictable_singleton_singleton_of_antichain
    (hW : ∀ x ∈ W, ∀ y ∈ W, Nonempty (x ⟶ y) → x = y) {v w : Cube n} (hv : v ∈ W)
    (hw : w ∈ W) : IsRestrictable ({w} : Set (Cube n)) {v} := by
  rintro x y hxy hx hy
  obtain rfl := Set.mem_singleton_iff.1 hx
  obtain rfl := Set.mem_singleton_iff.1 hy
  obtain rfl := hW x hw y hv hxy
  exact ⟨rfl, rfl⟩

end Cube

namespace CubePlus

variable (R : Type u) [CommRing R] (M : Type v) [AddCommGroup M] [Module R M]
  {n : ℕ} {X : Cube n → Type w} [∀ v, TopologicalSpace (X v)] {base : ∀ v, X v}
  {G : HomotopyCoherentDiagram X base} {W : Set (Cube n)}

variable (G) in
/-- The homomorphism from the cohomology of the part of the realisation over an antichain to the
product of the cohomology of the parts over its vertices, induced by the maps from the parts
over the vertices to the part over the antichain. -/
noncomputable def restrictCohomologyVertexMap
    (hW : ∀ x ∈ W, ∀ y ∈ W, Nonempty (x ⟶ y) → x = y) (q : ℕ) :
    restrictCohomology R M G W (Cube.isConvex_of_antichain hW) q →ₗ[R]
      (∀ v : W, restrictCohomology R M G {v.1} (Cube.isConvex_singleton v.1) q) :=
  LinearMap.pi fun v => restrictCohomologyMap R M G (Cube.isConvex_singleton v.1)
    (Cube.isConvex_of_antichain hW) (Cube.isRestrictable_singleton_of_antichain hW v.2) q

/-- The map from the part over a vertex `w` of an antichain to the part over the antichain,
followed by the map to the part over a vertex `v`, induces the homomorphism of the map from the
part over `w` to the part over `v`. -/
theorem restrictCohomologyMap_antichain_restrictCohomologyMap
    (hW : ∀ x ∈ W, ∀ y ∈ W, Nonempty (x ⟶ y) → x = y) {v w : Cube n} (hv : v ∈ W)
    (hw : w ∈ W) (q : ℕ) (a : restrictCohomology R M G {v} (Cube.isConvex_singleton v) q) :
    restrictCohomologyMap R M G (Cube.isConvex_singleton w) (Cube.isConvex_of_antichain hW)
        (Cube.isRestrictable_singleton_of_antichain hW hw) q
        (restrictCohomologyMap R M G (Cube.isConvex_of_antichain hW) (Cube.isConvex_singleton v)
          (Cube.isRestrictable_of_antichain_singleton hW hv) q a) =
      restrictCohomologyMap R M G (Cube.isConvex_singleton w) (Cube.isConvex_singleton v)
        (Cube.isRestrictable_singleton_singleton_of_antichain hW hv hw) q a :=
  restrictCohomologyMap_restrictCohomologyMap R M G _ _ _ _ _ _
    (fun c hc => by rw [Set.mem_singleton_iff.1 hc.1]; exact hw) q a

/-- A class of the part over an antichain that vanishes on the parts over all the vertices of
the antichain is zero, for a diagram that has cofibre sequences. -/
theorem eq_zero_of_forall_restrictCohomologyMap_eq_zero (hG : HasCofibreSequences G) (q : ℕ)
    (W : Set (Cube n)) (hW : ∀ x ∈ W, ∀ y ∈ W, Nonempty (x ⟶ y) → x = y)
    (x : restrictCohomology R M G W (Cube.isConvex_of_antichain hW) q)
    (hx : ∀ v (hv : v ∈ W), restrictCohomologyMap R M G (Cube.isConvex_singleton v)
      (Cube.isConvex_of_antichain hW) (Cube.isRestrictable_singleton_of_antichain hW hv) q x =
        0) : x = 0 := by
  have hfin : W.Finite := Set.toFinite W
  induction W, hfin using Set.Finite.induction_on with
  | empty => exact (subsingleton_restrictCohomology_empty R M G _ q).elim x 0
  | @insert a s ha _ ih =>
    have hs : ∀ x ∈ s, ∀ y ∈ s, Nonempty (x ⟶ y) → x = y := fun x hx y hy =>
      hW x (Set.mem_insert_of_mem a hx) y (Set.mem_insert_of_mem a hy)
    have h : IsCofibreTriple s (insert a s) {a} :=
      ⟨Cube.isConvex_of_antichain hW, ⟨Set.subset_insert a s, fun x y hxy hx hy =>
        (hW x (Set.mem_insert_of_mem a hx) y hy hxy) ▸ hx⟩,
        Set.ext fun c => ⟨fun hc => ⟨Or.inl hc, fun hcs => ha (hc ▸ hcs)⟩,
          fun hc => hc.1.resolve_right hc.2⟩⟩
    -- the class vanishes on the part over the other vertices
    have h1 : restrictCohomologyMap R M G h.isConvex_left h.isConvex h.isRestrictable_left q x =
        0 := by
      refine ih hs _ fun v hv => ?_
      rw [restrictCohomologyMap_restrictCohomologyMap R M G (Cube.isConvex_singleton v)
        h.isConvex_left h.isConvex (Cube.isRestrictable_singleton_of_antichain hs hv)
        h.isRestrictable_left
        (Cube.isRestrictable_singleton_of_antichain hW (Set.mem_insert_of_mem a hv))
        (fun c hc => by rw [Set.mem_singleton_iff.1 hc.1]; exact hv) q x]
      exact hx v (Set.mem_insert_of_mem a hv)
    -- so it comes from the part over the new vertex, where it vanishes as well
    obtain ⟨y, rfl⟩ := (exact_restrictCohomologyMap_restrictCohomologyMap R M hG h q x).1 h1
    have h2 := hx a (Set.mem_insert a s)
    rw [restrictCohomologyMap_restrictCohomologyMap R M G (Cube.isConvex_singleton a)
      h.isConvex h.isConvex_right
      (Cube.isRestrictable_singleton_of_antichain hW (Set.mem_insert a s)) h.isRestrictable_right
      (isRestrictable_refl {a}) (fun c hc => by rw [Set.mem_singleton_iff.1 hc.1]
                                                exact Set.mem_insert a s) q y,
      restrictCohomologyMap_self] at h2
    rw [h2, _root_.map_zero]

variable (G) in
/-- The homomorphism to the product of the cohomology of the parts over the vertices of an
antichain sends the sum of the classes pulled back from the parts over the vertices to the
family of these classes. -/
theorem restrictCohomologyVertexMap_sum (hW : ∀ x ∈ W, ∀ y ∈ W, Nonempty (x ⟶ y) → x = y)
    [Fintype W] (q : ℕ)
    (a : ∀ v : W, restrictCohomology R M G {v.1} (Cube.isConvex_singleton v.1) q) :
    restrictCohomologyVertexMap R M G hW q
        (∑ v : W, restrictCohomologyMap R M G (Cube.isConvex_of_antichain hW)
          (Cube.isConvex_singleton v.1) (Cube.isRestrictable_of_antichain_singleton hW v.2) q
          (a v)) = a := by
  funext w
  change restrictCohomologyMap R M G (Cube.isConvex_singleton w.1)
    (Cube.isConvex_of_antichain hW) (Cube.isRestrictable_singleton_of_antichain hW w.2) q
    (∑ v : W, restrictCohomologyMap R M G (Cube.isConvex_of_antichain hW)
      (Cube.isConvex_singleton v.1) (Cube.isRestrictable_of_antichain_singleton hW v.2) q
      (a v)) = a w
  rw [map_sum, Finset.sum_eq_single w]
  · rw [restrictCohomologyMap_antichain_restrictCohomologyMap R M hW w.2 w.2 q (a w),
      restrictCohomologyMap_self]
  · intro v _ hvw
    rw [restrictCohomologyMap_antichain_restrictCohomologyMap R M hW v.2 w.2 q (a v)]
    exact restrictCohomologyMap_of_disjoint R M G _ _ _
      (Set.disjoint_singleton.2 fun h => hvw (Subtype.ext h.symm)) q (a v)
  · intro h
    exact absurd (Finset.mem_univ w) h

/-- **The cohomology of the part over an antichain** is the product of the cohomology of the
parts over its vertices: the isomorphism induced by the maps from the parts over the vertices of
an antichain `W` to the part over `W`, for a diagram that has cofibre sequences. -/
noncomputable def restrictCohomologyVertexEquiv (hG : HasCofibreSequences G)
    (hW : ∀ x ∈ W, ∀ y ∈ W, Nonempty (x ⟶ y) → x = y) (q : ℕ) :
    restrictCohomology R M G W (Cube.isConvex_of_antichain hW) q ≃ₗ[R]
      (∀ v : W, restrictCohomology R M G {v.1} (Cube.isConvex_singleton v.1) q) :=
  LinearEquiv.ofBijective (restrictCohomologyVertexMap R M G hW q)
    ⟨(injective_iff_map_eq_zero _).2 fun x hx =>
      eq_zero_of_forall_restrictCohomologyMap_eq_zero R M hG q W hW x fun v hv => by
        have h := congrFun hx ⟨v, hv⟩
        exact h,
      fun a => by
        have := Fintype.ofFinite W
        exact ⟨_, restrictCohomologyVertexMap_sum R M G hW q a⟩⟩

/-- The isomorphism sends a class of the part over an antichain to its pull-backs to the parts
over the vertices. -/
theorem restrictCohomologyVertexEquiv_apply (hG : HasCofibreSequences G)
    (hW : ∀ x ∈ W, ∀ y ∈ W, Nonempty (x ⟶ y) → x = y) (q : ℕ)
    (x : restrictCohomology R M G W (Cube.isConvex_of_antichain hW) q) (v : W) :
    restrictCohomologyVertexEquiv R M hG hW q x v =
      restrictCohomologyMap R M G (Cube.isConvex_singleton v.1) (Cube.isConvex_of_antichain hW)
        (Cube.isRestrictable_singleton_of_antichain hW v.2) q x :=
  rfl

/-- The inverse of the isomorphism sends a family of classes of the parts over the vertices of
an antichain to the sum of their pull-backs to the part over the antichain. -/
theorem restrictCohomologyVertexEquiv_symm_apply (hG : HasCofibreSequences G)
    (hW : ∀ x ∈ W, ∀ y ∈ W, Nonempty (x ⟶ y) → x = y) [Fintype W] (q : ℕ)
    (a : ∀ v : W, restrictCohomology R M G {v.1} (Cube.isConvex_singleton v.1) q) :
    (restrictCohomologyVertexEquiv R M hG hW q).symm a =
      ∑ v : W, restrictCohomologyMap R M G (Cube.isConvex_of_antichain hW)
        (Cube.isConvex_singleton v.1) (Cube.isRestrictable_of_antichain_singleton hW v.2) q
        (a v) :=
  (LinearEquiv.symm_apply_eq _).2 (restrictCohomologyVertexMap_sum R M G hW q a).symm

end CubePlus

end Burnside
