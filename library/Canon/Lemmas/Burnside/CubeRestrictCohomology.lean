/-
The cohomology of the parts of the realisation of a diagram on the cube.
-/
import Canon.Lemmas.Burnside.CubeRestrict
import Canon.Lemmas.RelativeCohomology.PointedCofibreSequence

/-!
# The cohomology of the parts of the realisation of a diagram on the cube

Let `G` be a homotopy coherent diagram of pointed spaces on the cube category `2^n`.  The part
of the realisation of `G` over a convex set `S` of vertices is a pointed space; this file studies
its cohomology relative to the base point.  The maps between the parts induce homomorphisms in
the other direction.  If `G` has cofibre sequences, a cofibre triple `(T, S, U)` of sets of
vertices gives a long exact sequence

`H^q(U) → H^q(S) → H^q(T) → H^(q+1)(U) → H^(q+1)(S)`

of the cohomology of the parts, natural in the triple and in the diagram.

## Main definitions

* `Burnside.CubePlus.restrictCohomology R M G S hS q`: the cohomology of the part over `S`.
* `Burnside.CubePlus.restrictCohomologyMap R M G hS hU h q`: the homomorphism induced by the map
  from the part over `S` to the part over `U`.
* `Burnside.CubePlus.restrictConnecting R M hG h q`: the connecting homomorphism of a cofibre
  triple.
* `Burnside.CubePlus.restrictCohomologyOfStrictMap R M φ hS q`: the homomorphism induced by a
  family of maps of the spaces of two diagrams that is strict on `S`.
-/

universe w v u

open CategoryTheory HomotopyCoherentDiagram Topology AlgebraicTopology

namespace Burnside

namespace CubePlus

variable (R : Type u) [CommRing R] (M : Type v) [AddCommGroup M] [Module R M]
  {n : ℕ} {X : Cube n → Type w} [∀ v, TopologicalSpace (X v)] {base : ∀ v, X v}
  (G : HomotopyCoherentDiagram X base)

/-- The cohomology of degree `q` of the part of the realisation of `G` over a convex set `S` of
vertices, relative to the base point. -/
abbrev restrictCohomology (S : Set (Cube n)) (hS : IsConvex S) (q : ℕ) : Type (max w v) :=
  relativeCohomology R (restrictHocolim G S hS).right M {(restrictHocolim G S hS).pt} q

/-- The homomorphism from the cohomology of the part over `U` to the cohomology of the part
over `S` induced by the map from the part over `S` to the part over `U`. -/
noncomputable def restrictCohomologyMap {S U : Set (Cube n)} (hS : IsConvex S) (hU : IsConvex U)
    (h : IsRestrictable S U) (q : ℕ) :
    restrictCohomology R M G U hU q →ₗ[R] restrictCohomology R M G S hS q :=
  relativeCohomology.pointedMap R M q (restrictHocolimMap G hS hU h)
    (restrictHocolimMap_pt G hS hU h)

/-- The homomorphisms induced by the maps between the parts compose, if the middle set contains
the common part of the outer ones. -/
theorem restrictCohomologyMap_restrictCohomologyMap {S V U : Set (Cube n)} (hS : IsConvex S)
    (hV : IsConvex V) (hU : IsConvex U) (hSV : IsRestrictable S V) (hVU : IsRestrictable V U)
    (hSU : IsRestrictable S U) (hsub : S ∩ U ⊆ V) (q : ℕ)
    (x : restrictCohomology R M G U hU q) :
    restrictCohomologyMap R M G hS hV hSV q (restrictCohomologyMap R M G hV hU hVU q x) =
      restrictCohomologyMap R M G hS hU hSU q x :=
  relativeCohomology.pointedMap_pointedMap_of_eq R M q _ _ _ _ _ _
    (restrictHocolimMap_restrictHocolimMap G hS hV hU hSV hVU hSU hsub) x

/-- The homomorphism induced by the map from a part to itself is the identity. -/
theorem restrictCohomologyMap_self {S : Set (Cube n)} (hS : IsConvex S) (h : IsRestrictable S S)
    (q : ℕ) (x : restrictCohomology R M G S hS q) :
    restrictCohomologyMap R M G hS hS h q x = x :=
  relativeCohomology.pointedMap_of_forall_eq R M q _ _ (restrictHocolimMap_self G hS h) x

/-- The homomorphism induced by the map between the parts over two sets without a common vertex
is zero. -/
theorem restrictCohomologyMap_of_disjoint {S U : Set (Cube n)} (hS : IsConvex S)
    (hU : IsConvex U) (h : IsRestrictable S U) (hd : Disjoint S U) (q : ℕ)
    (x : restrictCohomology R M G U hU q) : restrictCohomologyMap R M G hS hU h q x = 0 :=
  relativeCohomology.pointedMap_of_forall_eq_pt R M q _ _
    (restrictHocolimMap_of_disjoint G hS hU h hd) x

/-- The cohomology of the part of the realisation over the empty set of vertices vanishes. -/
theorem subsingleton_restrictCohomology_empty (hS : IsConvex (∅ : Set (Cube n))) (q : ℕ) :
    Subsingleton (restrictCohomology R M G ∅ hS q) :=
  haveI := subsingleton_restrictHocolim_empty G hS
  relativeCohomology.subsingleton_of_subsingleton R M _ q

section Connecting

variable {G} (hG : HasCofibreSequences G) {T S U : Set (Cube n)} (h : IsCofibreTriple T S U)

include hG in
/-- The three properties of the maps of a cofibre triple of sets of vertices, for a diagram
that has cofibre sequences. -/
theorem HasCofibreSequences.of_isCofibreTriple :
    IsEmbedding (restrictHocolimMap G h.isConvex_left h.isConvex h.isRestrictable_left) ∧
      Cofibred (Set.range
        (restrictHocolimMap G h.isConvex_left h.isConvex h.isRestrictable_left)) ∧
      IsCollapse (Set.range
        (restrictHocolimMap G h.isConvex_left h.isConvex h.isRestrictable_left))
        (restrictHocolimMap G h.isConvex h.isConvex_right h.isRestrictable_right) :=
  hG T S U h.isConvex_left h.isConvex h.isConvex_right h.isRestrictable_left
    h.isRestrictable_right h.subset_left h.eq_diff

/-- **The connecting homomorphism of a cofibre triple** `(T, S, U)` of sets of vertices, for a
diagram that has cofibre sequences: the connecting homomorphism
`H^q(T) → H^(q+1)(U)` of the cofibre sequence of the parts of the realisation over `T`, `S`
and `U`. -/
noncomputable def restrictConnecting (q : ℕ) :
    restrictCohomology R M G T h.isConvex_left q →ₗ[R]
      restrictCohomology R M G U h.isConvex_right (q + 1) :=
  relativeCohomology.pointedConnecting R M
    (restrictHocolimMap G h.isConvex_left h.isConvex h.isRestrictable_left)
    (restrictHocolimMap G h.isConvex h.isConvex_right h.isRestrictable_right)
    (hG.of_isCofibreTriple h).1 (hG.of_isCofibreTriple h).2.1 (hG.of_isCofibreTriple h).2.2
    (a₀ := (restrictHocolim G T h.isConvex_left).pt)
    (q₀ := (restrictHocolim G U h.isConvex_right).pt) rfl q

include hG in
/-- **Exactness at the cohomology of the middle part** of a cofibre triple. -/
theorem exact_restrictCohomologyMap_restrictCohomologyMap (q : ℕ) :
    Function.Exact
      (restrictCohomologyMap R M G h.isConvex h.isConvex_right h.isRestrictable_right q)
      (restrictCohomologyMap R M G h.isConvex_left h.isConvex h.isRestrictable_left q) :=
  relativeCohomology.exact_pointedMap_pointedMap R M
    (restrictHocolimMap G h.isConvex_left h.isConvex h.isRestrictable_left)
    (restrictHocolimMap G h.isConvex h.isConvex_right h.isRestrictable_right)
    (hG.of_isCofibreTriple h).1 (hG.of_isCofibreTriple h).2.1 (hG.of_isCofibreTriple h).2.2
    _ _ q

/-- **Exactness at the cohomology of the first part** of a cofibre triple. -/
theorem exact_restrictCohomologyMap_restrictConnecting (q : ℕ) :
    Function.Exact
      (restrictCohomologyMap R M G h.isConvex_left h.isConvex h.isRestrictable_left q)
      (restrictConnecting R M hG h q) :=
  relativeCohomology.exact_pointedMap_pointedConnecting R M
    (restrictHocolimMap G h.isConvex_left h.isConvex h.isRestrictable_left)
    (restrictHocolimMap G h.isConvex h.isConvex_right h.isRestrictable_right)
    (hG.of_isCofibreTriple h).1 (hG.of_isCofibreTriple h).2.1 (hG.of_isCofibreTriple h).2.2
    _ _ q

/-- **Exactness at the cohomology of the last part** of a cofibre triple. -/
theorem exact_restrictConnecting_restrictCohomologyMap (q : ℕ) :
    Function.Exact (restrictConnecting R M hG h q)
      (restrictCohomologyMap R M G h.isConvex h.isConvex_right h.isRestrictable_right (q + 1)) :=
  relativeCohomology.exact_pointedConnecting_pointedMap R M
    (restrictHocolimMap G h.isConvex_left h.isConvex h.isRestrictable_left)
    (restrictHocolimMap G h.isConvex h.isConvex_right h.isRestrictable_right)
    (hG.of_isCofibreTriple h).1 (hG.of_isCofibreTriple h).2.1 (hG.of_isCofibreTriple h).2.2
    (restrictHocolimMap_pt G h.isConvex_left h.isConvex h.isRestrictable_left) _ _ q

include hG in
/-- In degree `0` the homomorphism from the cohomology of the last part of a cofibre triple to
the cohomology of the middle part is injective. -/
theorem injective_restrictCohomologyMap_zero :
    Function.Injective
      (restrictCohomologyMap R M G h.isConvex h.isConvex_right h.isRestrictable_right 0) :=
  relativeCohomology.injective_pointedMap_collapse_zero R M
    (restrictHocolimMap G h.isConvex_left h.isConvex h.isRestrictable_left)
    (restrictHocolimMap G h.isConvex h.isConvex_right h.isRestrictable_right)
    (hG.of_isCofibreTriple h).2.1 (hG.of_isCofibreTriple h).2.2
    (restrictHocolimMap_pt G h.isConvex_left h.isConvex h.isRestrictable_left) _

/-- If the cohomology of the middle part of a cofibre triple vanishes in two consecutive
degrees, the connecting homomorphism between these degrees is bijective. -/
theorem bijective_restrictConnecting_of_subsingleton (q : ℕ)
    (h0 : Subsingleton (restrictCohomology R M G S h.isConvex q))
    (h1 : Subsingleton (restrictCohomology R M G S h.isConvex (q + 1))) :
    Function.Bijective (restrictConnecting R M hG h q) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro e he
    obtain ⟨y, rfl⟩ := (exact_restrictCohomologyMap_restrictConnecting R M hG h q e).1 he
    rw [Subsingleton.elim y 0, _root_.map_zero]
  · intro z
    exact (exact_restrictConnecting_restrictCohomologyMap R M hG h q z).1 (Subsingleton.elim _ _)

/-- **Naturality of the connecting homomorphism in the cofibre triple.**  Let `(T, S, U)` and
`(T', S', U')` be cofibre triples such that the parts over `T`, `S` and `U` map to the parts
over `T'`, `S'` and `U'`, every vertex of `T` in `S'` lies in `T'`, and a vertex of `S` in `U'`
lies in `U` exactly when it lies in `S'`.  Then the connecting homomorphisms commute with the
homomorphisms induced by these maps. -/
theorem restrictConnecting_restrictCohomologyMap {T' S' U' : Set (Cube n)}
    (h' : IsCofibreTriple T' S' U') (hT : IsRestrictable T T') (hS : IsRestrictable S S')
    (hU : IsRestrictable U U') (h1 : ∀ c, c ∈ T → c ∈ S' → c ∈ T')
    (h2 : ∀ c, c ∈ S → c ∈ U' → (c ∈ U ↔ c ∈ S')) (q : ℕ)
    (e : restrictCohomology R M G T' h'.isConvex_left q) :
    restrictConnecting R M hG h q
        (restrictCohomologyMap R M G h.isConvex_left h'.isConvex_left hT q e) =
      restrictCohomologyMap R M G h.isConvex_right h'.isConvex_right hU (q + 1)
        (restrictConnecting R M hG h' q e) :=
  relativeCohomology.pointedConnecting_pointedMap R M
    (restrictHocolimMap G h.isConvex_left h.isConvex h.isRestrictable_left)
    (restrictHocolimMap G h.isConvex h.isConvex_right h.isRestrictable_right)
    (hG.of_isCofibreTriple h).1 (hG.of_isCofibreTriple h).2.1 (hG.of_isCofibreTriple h).2.2
    (restrictHocolimMap G h'.isConvex_left h'.isConvex h'.isRestrictable_left)
    (restrictHocolimMap G h'.isConvex h'.isConvex_right h'.isRestrictable_right)
    (hG.of_isCofibreTriple h').1 (hG.of_isCofibreTriple h').2.1 (hG.of_isCofibreTriple h').2.2
    (restrictHocolimMap G h.isConvex_left h'.isConvex_left hT)
    (restrictHocolimMap G h.isConvex h'.isConvex hS)
    (restrictHocolimMap G h.isConvex_right h'.isConvex_right hU)
    (restrictHocolimMap_comm G h.isConvex_left h.isConvex h'.isConvex_left h'.isConvex
      h.isRestrictable_left hS hT h'.isRestrictable_left
      fun c hcT hcS' => ⟨fun _ => h1 c hcT hcS', fun _ => h.subset_left hcT⟩)
    (restrictHocolimMap_comm G h.isConvex h.isConvex_right h'.isConvex h'.isConvex_right
      h.isRestrictable_right hU hS h'.isRestrictable_right h2)
    _ _ _ _ q e

end Connecting

section StrictMapOn

variable {G} {X' : Cube n → Type w} [∀ v, TopologicalSpace (X' v)] {base' : ∀ v, X' v}
  {G' : HomotopyCoherentDiagram X' base'}

/-- The homomorphism from the cohomology of the part over `S` of the realisation of `G'` to
that of `G` induced by a family of maps from the spaces of `G` to those of `G'` that is strict
on `S`. -/
noncomputable def restrictCohomologyOfStrictMap {S : Set (Cube n)} (φ : StrictMapOn S G G')
    (hS : IsConvex S) (q : ℕ) :
    restrictCohomology R M G' S hS q →ₗ[R] restrictCohomology R M G S hS q :=
  relativeCohomology.pointedMap R M q (restrictHocolimOfStrictMap φ hS)
    (restrictHocolimOfStrictMap_pt φ hS)

/-- The homomorphism induced by a family that is the composite, at the vertices of the set, of
two strict maps on the set is the composite of the induced homomorphisms. -/
theorem restrictCohomologyOfStrictMap_comp {X'' : Cube n → Type w}
    [∀ v, TopologicalSpace (X'' v)] {base'' : ∀ v, X'' v}
    {G'' : HomotopyCoherentDiagram X'' base''} {S : Set (Cube n)} (ψ : StrictMapOn S G' G'')
    (φ : StrictMapOn S G G') (χ : StrictMapOn S G G'') (hS : IsConvex S)
    (h : ∀ v ∈ S, ∀ a, χ.toFun v a = ψ.toFun v (φ.toFun v a)) (q : ℕ)
    (x : restrictCohomology R M G'' S hS q) :
    restrictCohomologyOfStrictMap R M χ hS q x =
      restrictCohomologyOfStrictMap R M φ hS q (restrictCohomologyOfStrictMap R M ψ hS q x) :=
  (relativeCohomology.pointedMap_pointedMap_of_eq R M q _ _ _ _ _ _
    (fun z => (restrictHocolimOfStrictMap_comp ψ φ χ hS h z).symm) x).symm

/-- The homomorphism induced by a family of maps from the spaces of a diagram to themselves
that is the identity at the vertices of the set is the identity. -/
theorem restrictCohomologyOfStrictMap_of_eq_self {S : Set (Cube n)} (φ : StrictMapOn S G G)
    (hS : IsConvex S) (h : ∀ v ∈ S, ∀ a, φ.toFun v a = a) (q : ℕ)
    (x : restrictCohomology R M G S hS q) : restrictCohomologyOfStrictMap R M φ hS q x = x :=
  relativeCohomology.pointedMap_of_forall_eq R M q _ _
    (restrictHocolimOfStrictMap_of_eq_self φ hS h) x

/-- A family of maps of the spaces of two diagrams that is strict on `S` and consists of
homeomorphisms at the vertices of `S` induces a bijection of the cohomology of the parts over
`S`. -/
theorem bijective_restrictCohomologyOfStrictMap {S : Set (Cube n)} (φ : StrictMapOn S G G')
    (hS : IsConvex S) (e : ∀ c, c ∈ S → X c ≃ₜ X' c) (he : ∀ c hc a, φ.toFun c a = e c hc a)
    (q : ℕ) : Function.Bijective (restrictCohomologyOfStrictMap R M φ hS q) := by
  refine Function.bijective_iff_has_inverse.2
    ⟨restrictCohomologyOfStrictMap R M (φ.symmOfHomeomorph e he) hS q, fun x => ?_, fun x => ?_⟩
  · rw [← restrictCohomologyOfStrictMap_comp R M φ (φ.symmOfHomeomorph e he)
      ((StrictMap.id G').on S) hS (fun v hv a => ?_) q x]
    · exact restrictCohomologyOfStrictMap_of_eq_self R M _ hS (fun _ _ _ => rfl) q x
    · rw [φ.symmOfHomeomorph_toFun e he hv, he v hv, Homeomorph.apply_symm_apply]
      rfl
  · rw [← restrictCohomologyOfStrictMap_comp R M (φ.symmOfHomeomorph e he) φ
      ((StrictMap.id G).on S) hS (fun v hv a => ?_) q x]
    · exact restrictCohomologyOfStrictMap_of_eq_self R M _ hS (fun _ _ _ => rfl) q x
    · rw [φ.symmOfHomeomorph_toFun e he hv, he v hv, Homeomorph.symm_apply_apply]
      rfl

/-- **Naturality of the connecting homomorphism in the diagram.**  The connecting homomorphisms
of a cofibre triple `(T, S, U)` for two diagrams with cofibre sequences commute with the
homomorphisms induced by a family of maps of their spaces that is strict on `S`. -/
theorem restrictConnecting_restrictCohomologyOfStrictMap (hG : HasCofibreSequences G)
    (hG' : HasCofibreSequences G') {T S U : Set (Cube n)} (h : IsCofibreTriple T S U)
    (φ : StrictMapOn S G G') (q : ℕ) (e : restrictCohomology R M G' T h.isConvex_left q) :
    restrictConnecting R M hG h q
        (restrictCohomologyOfStrictMap R M (φ.mono h.subset_left) h.isConvex_left q e) =
      restrictCohomologyOfStrictMap R M (φ.mono h.subset_right) h.isConvex_right (q + 1)
        (restrictConnecting R M hG' h q e) :=
  relativeCohomology.pointedConnecting_pointedMap R M
    (restrictHocolimMap G h.isConvex_left h.isConvex h.isRestrictable_left)
    (restrictHocolimMap G h.isConvex h.isConvex_right h.isRestrictable_right)
    (hG.of_isCofibreTriple h).1 (hG.of_isCofibreTriple h).2.1 (hG.of_isCofibreTriple h).2.2
    (restrictHocolimMap G' h.isConvex_left h.isConvex h.isRestrictable_left)
    (restrictHocolimMap G' h.isConvex h.isConvex_right h.isRestrictable_right)
    (hG'.of_isCofibreTriple h).1 (hG'.of_isCofibreTriple h).2.1 (hG'.of_isCofibreTriple h).2.2
    (restrictHocolimOfStrictMap (φ.mono h.subset_left) h.isConvex_left)
    (restrictHocolimOfStrictMap φ h.isConvex)
    (restrictHocolimOfStrictMap (φ.mono h.subset_right) h.isConvex_right)
    (fun z => restrictHocolimOfStrictMap_restrictHocolimMap φ h.subset_left subset_rfl
      h.isConvex_left h.isConvex h.isRestrictable_left z)
    (fun z => restrictHocolimOfStrictMap_restrictHocolimMap φ subset_rfl h.subset_right
      h.isConvex h.isConvex_right h.isRestrictable_right z)
    _ _ _ _ q e

end StrictMapOn

end CubePlus

end Burnside
