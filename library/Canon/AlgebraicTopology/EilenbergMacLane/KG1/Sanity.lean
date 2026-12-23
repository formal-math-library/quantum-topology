/-
Tests for Eilenberg–MacLane spaces of type `K(G, 1)` in the covering-space form.
-/
import Canon.AlgebraicTopology.EilenbergMacLane.KG1
import Canon.Topology.EilenbergMacLane.Sanity
import Canon.Lemmas.HomotopyGroup.Contractible
import Canon.Lemmas.FundamentalGroup.Sphere
import Mathlib.Topology.Instances.Shrink

/-!
# Tests for `IsEilenbergMacLaneOne`

`IsEilenbergMacLaneOne G X` asks for a path-connected space `X` with fundamental group `G` and
a contractible covering space.  The tests below check this against what is known of such
spaces.

* The covering space of the definition is a universal covering space, it is onto, and over a
  locally path-connected base every other universal covering space is contractible as well
  (`exists_isUniversalCovering`, `contractibleSpace_of_isUniversalCovering`); a contractible
  covering space in any universe will do (`of_isCoveringMap`).
* The higher homotopy groups vanish, so the space is a `K(G, 1)` in the homotopy-group form
  `IsEilenbergMacLaneOneB` (`isEilenbergMacLaneOneB`, `subsingleton_homotopyGroup`).
* The group is determined up to isomorphism and the notion is invariant under homeomorphisms and
  products (`congr_mulEquiv`, `nonempty_mulEquiv_of_both`, `of_homeomorph`, `prod`).
* Examples: contractible spaces for the trivial group, the circle for the infinite cyclic group
  (a free group on one generator: the circle is a graph with one vertex and one edge), the torus
  for `ℤ × ℤ`.
* Non-examples: a two-point discrete space, the circle for the trivial group, the line for the
  infinite cyclic group, the `2`-sphere for any group.
-/

namespace IsEilenbergMacLaneOne

open scoped Topology

universe u v

variable {G H : Type*} [Group G] [Group H] {X : Type u} {Y : Type v} [TopologicalSpace X]
  [TopologicalSpace Y]

/-! ### The covering space of the definition -/

/-- The contractible covering space of a `K(G, 1)` is a universal covering space, over any base
point, and it is onto. -/
theorem exists_isUniversalCovering (h : IsEilenbergMacLaneOne G X) (x₀ : X) :
    ∃ (E : Type u) (_ : TopologicalSpace E) (p : E → X) (e₀ : E),
      IsUniversalCovering p e₀ x₀ ∧ ContractibleSpace E ∧ Function.Surjective p := by
  obtain ⟨E, _, p, hp, hE⟩ := h.exists_contractible_cover
  have := h.pathConnectedSpace
  have hs : Function.Surjective p := hp.surjective_of_pathConnectedSpace
  obtain ⟨e₀, he₀⟩ := hs x₀
  exact ⟨E, inferInstance, p, e₀, ⟨hp, inferInstance, he₀⟩, hE, hs⟩

/-- Over a locally path-connected `K(G, 1)` every universal covering space is contractible, not
only the one that the definition provides. -/
theorem contractibleSpace_of_isUniversalCovering [LocallyPathConnectedSpace X]
    (h : IsEilenbergMacLaneOne G X) {E : Type*} [TopologicalSpace E] {p : E → X} {e₀ : E}
    {x₀ : X} (hp : IsUniversalCovering p e₀ x₀) : ContractibleSpace E := by
  obtain ⟨E', _, p', e₀', ⟨hp', _, he₀'⟩, hE', -⟩ := h.exists_isUniversalCovering x₀
  obtain ⟨hcov, hsc, he₀⟩ := hp
  have := hcov.locallyPathConnectedSpace
  have := hp'.locallyPathConnectedSpace
  obtain ⟨φ, -, -⟩ := hcov.exists_homeomorph_of_simplyConnected hp' e₀ e₀' (he₀.trans he₀'.symm)
  exact φ.contractibleSpace

/-- The universe of the covering space does not matter: a path-connected space with fundamental
group `G` and a contractible covering space in any universe is a `K(G, 1)`.  Indeed the points of
a simply connected covering space correspond to homotopy classes of paths of the base, so it is
as small as the base. -/
theorem of_isCoveringMap [PathConnectedSpace X] {E : Type*} [TopologicalSpace E]
    [ContractibleSpace E] {p : E → X} (hp : IsCoveringMap p)
    (hG : ∀ x : X, Nonempty (FundamentalGroup X x ≃* G)) : IsEilenbergMacLaneOne G X := by
  obtain ⟨e₀⟩ := (inferInstance : Nonempty E)
  have hsmall : Small.{u} E := by
    refine small_of_injective (β := Σ x : X, Path.Homotopic.Quotient (p e₀) x)
      (f := fun e => ⟨p e, (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath e₀ e)).map
        ⟨p, hp.continuous⟩⟩) ?_
    have hinv : Function.LeftInverse
        (fun z : Σ x : X, Path.Homotopic.Quotient (p e₀) x => (hp.monodromy z.2 ⟨e₀, rfl⟩).1)
        (fun e => ⟨p e, (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath e₀ e)).map
          ⟨p, hp.continuous⟩⟩) :=
      fun e => congrArg Subtype.val
        (hp.monodromy_map (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath e₀ e)))
    exact hinv.injective
  exact ⟨inferInstance, hG, Shrink.{u} E, inferInstance, p ∘ (Shrink.homeomorph E).symm,
    hp.comp_homeomorph _, (Shrink.homeomorph E).symm.contractibleSpace⟩

/-! ### The homotopy-group form -/

/-- A `K(G, 1)` in the covering-space form is one in the homotopy-group form: its homotopy
groups of dimension at least two are those of the contractible covering space. -/
theorem isEilenbergMacLaneOneB (h : IsEilenbergMacLaneOne G X) : IsEilenbergMacLaneOneB G X := by
  obtain ⟨E, _, p, hp, hE⟩ := h.exists_contractible_cover
  have := h.pathConnectedSpace
  obtain ⟨e₀⟩ := (inferInstance : Nonempty E)
  obtain ⟨e⟩ := h.nonempty_mulEquiv (p e₀)
  refine IsEilenbergMacLaneOneB.of_basePoint (p e₀) e fun n hn => ?_
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  exact hp.subsingleton_homotopyGroup_base e₀ (HomotopyGroup.subsingleton_of_contractibleSpace e₀)

/-- A `K(G, 1)` is aspherical: its homotopy groups `π_n` vanish for `n ≥ 2`. -/
theorem subsingleton_homotopyGroup (h : IsEilenbergMacLaneOne G X) (x : X) {n : ℕ}
    (hn : 2 ≤ n) : Subsingleton (π_ n X x) :=
  (h.isEilenbergMacLaneOneB.2 x).2 n hn

/-- A `K(G, 1)` whose group is trivial is simply connected. -/
theorem simplyConnectedSpace_of_subsingleton [Subsingleton G] (h : IsEilenbergMacLaneOne G X) :
    SimplyConnectedSpace X :=
  h.isEilenbergMacLaneOneB.simplyConnectedSpace_of_subsingleton

/-! ### The group is determined up to isomorphism -/

/-- A `K(G, 1)` is a `K(H, 1)` for every group `H` isomorphic to `G`. -/
theorem congr_mulEquiv (h : IsEilenbergMacLaneOne G X) (e : G ≃* H) :
    IsEilenbergMacLaneOne H X :=
  ⟨h.pathConnectedSpace, fun x => (h.nonempty_mulEquiv x).map fun f => f.trans e,
    h.exists_contractible_cover⟩

/-- If a space is both a `K(G, 1)` and a `K(H, 1)` then `G` and `H` are isomorphic. -/
theorem nonempty_mulEquiv_of_both (h : IsEilenbergMacLaneOne G X)
    (h' : IsEilenbergMacLaneOne H X) : Nonempty (G ≃* H) :=
  h.isEilenbergMacLaneOneB.nonempty_mulEquiv h'.isEilenbergMacLaneOneB

/-! ### Homeomorphisms and products -/

/-- A space homeomorphic to a `K(G, 1)` is a `K(G, 1)`. -/
theorem of_homeomorph {Y : Type u} [TopologicalSpace Y] (h : IsEilenbergMacLaneOne G X)
    (e : X ≃ₜ Y) : IsEilenbergMacLaneOne G Y := by
  obtain ⟨E, _, p, hp, hE⟩ := h.exists_contractible_cover
  have hB := h.isEilenbergMacLaneOneB.of_homeomorph e
  exact ⟨hB.pathConnectedSpace, hB.nonempty_mulEquiv_fundamentalGroup,
    E, inferInstance, e ∘ p, hp.homeomorph_comp e, hE⟩

/-- A product of evenly covered points is evenly covered. -/
theorem isEvenlyCovered_prodMap {E E' I J : Type*} [TopologicalSpace E] [TopologicalSpace E']
    [TopologicalSpace I] [TopologicalSpace J] {p : E → X} {q : E' → Y} {x : X} {y : Y}
    (hp : IsEvenlyCovered p x I) (hq : IsEvenlyCovered q y J) :
    IsEvenlyCovered (Prod.map p q) (x, y) (I × J) := by
  obtain ⟨_, U, hxU, hU, hpU, A, hA⟩ := hp
  obtain ⟨_, V, hyV, hV, hqV, B, hB⟩ := hq
  refine ⟨inferInstance, U ×ˢ V, ⟨hxU, hyV⟩, hU.prod hV, hpU.prod hqV, ?_, ?_⟩
  · exact (Homeomorph.Set.prod (p ⁻¹' U) (q ⁻¹' V)).trans <| (A.prodCongr B).trans <|
      (Homeomorph.prodProdProdComm U I V J).trans <|
        (Homeomorph.Set.prod U V).symm.prodCongr (Homeomorph.refl (I × J))
  · intro z
    exact Prod.ext (hA ⟨z.1.1, z.2.1⟩) (hB ⟨z.1.2, z.2.2⟩)

/-- A product of covering maps is a covering map. -/
theorem isCoveringMap_prodMap {E E' : Type*} [TopologicalSpace E] [TopologicalSpace E']
    {p : E → X} {q : E' → Y} (hp : IsCoveringMap p) (hq : IsCoveringMap q) :
    IsCoveringMap (Prod.map p q) := fun z =>
  (isEvenlyCovered_prodMap (hp z.1) (hq z.2)).to_isEvenlyCovered_preimage

/-- The product of a `K(G, 1)` and a `K(H, 1)` is a `K(G × H, 1)`. -/
theorem prod (h : IsEilenbergMacLaneOne G X) (h' : IsEilenbergMacLaneOne H Y) :
    IsEilenbergMacLaneOne (G × H) (X × Y) := by
  obtain ⟨E, _, p, hp, hE⟩ := h.exists_contractible_cover
  obtain ⟨E', _, q, hq, hE'⟩ := h'.exists_contractible_cover
  have hB := h.isEilenbergMacLaneOneB.prod h'.isEilenbergMacLaneOneB
  exact ⟨hB.pathConnectedSpace, hB.nonempty_mulEquiv_fundamentalGroup,
    E × E', inferInstance, Prod.map p q, isCoveringMap_prodMap hp hq, inferInstance⟩

/-! ### Examples -/

/-- A contractible space is a `K(G, 1)` for the trivial group `G`: it covers itself. -/
theorem of_contractibleSpace [ContractibleSpace X] [Subsingleton G] :
    IsEilenbergMacLaneOne G X := by
  refine ⟨inferInstance, fun x => ?_, X, inferInstance, id, (Homeomorph.refl X).isCoveringMap,
    inferInstance⟩
  have : Subsingleton (FundamentalGroup X x) := by
    have : SimplyConnectedSpace X := inferInstance
    infer_instance
  let _ : Unique (FundamentalGroup X x) := uniqueOfSubsingleton 1
  let _ : Unique G := uniqueOfSubsingleton 1
  exact ⟨MulEquiv.ofUnique⟩

/-- Euclidean space `ℝⁿ` is a `K(G, 1)` for the trivial group `G`. -/
theorem euclideanSpace (n : ℕ) : IsEilenbergMacLaneOne Unit (EuclideanSpace ℝ (Fin n)) :=
  of_contractibleSpace

/-- The unit circle is a `K(ℤ, 1)`: its fundamental group is infinite cyclic and the real line
covers it by the exponential map. -/
theorem circle : IsEilenbergMacLaneOne (Multiplicative ℤ) Circle :=
  ⟨inferInstance, fun z => ⟨Circle.fundamentalGroupEquiv z⟩, ℝ, inferInstance, Circle.exp,
    Circle.isCoveringMap_exp, inferInstance⟩

/-- The free group on one generator is infinite cyclic. -/
theorem nonempty_freeGroup_unit_mulEquiv : Nonempty (FreeGroup Unit ≃* Multiplicative ℤ) :=
  ⟨{ FreeGroup.freeGroupUnitEquivInt.trans Multiplicative.ofAdd with
    map_mul' := fun a b => by
      change Multiplicative.ofAdd (FreeGroup.freeGroupUnitEquivInt (a * b)) =
        Multiplicative.ofAdd (FreeGroup.freeGroupUnitEquivInt a) *
          Multiplicative.ofAdd (FreeGroup.freeGroupUnitEquivInt b)
      rw [← ofAdd_add]
      congr 1
      simp [FreeGroup.freeGroupUnitEquivInt] }⟩

/-- The circle, a connected graph with one vertex and one edge, is a `K(G, 1)` for `G` the free
group on one generator. -/
theorem circle_freeGroup : IsEilenbergMacLaneOne (FreeGroup Unit) Circle := by
  obtain ⟨e⟩ := nonempty_freeGroup_unit_mulEquiv
  exact circle.congr_mulEquiv e.symm

/-- The torus, a closed surface other than the sphere and the projective plane, is a
`K(ℤ × ℤ, 1)`; the plane covers it. -/
theorem torus : IsEilenbergMacLaneOne (Multiplicative ℤ × Multiplicative ℤ) (Circle × Circle) :=
  circle.prod circle

/-! ### Non-examples -/

/-- The discrete space with two points is not a `K(G, 1)` for the trivial group `G`, although
its fundamental groups are trivial and a point covers one of its points: it is not
path-connected. -/
theorem not_unit_bool : ¬ IsEilenbergMacLaneOne Unit Bool := fun h =>
  IsEilenbergMacLaneOneB.not_unit_bool h.isEilenbergMacLaneOneB

/-- The circle is not a `K(G, 1)` for the trivial group `G`: its fundamental group is not
trivial. -/
theorem not_unit_circle : ¬ IsEilenbergMacLaneOne Unit Circle := fun h =>
  Circle.not_simplyConnectedSpace h.simplyConnectedSpace_of_subsingleton

/-- The real line is not a `K(ℤ, 1)`: its fundamental group is trivial. -/
theorem not_int_real : ¬ IsEilenbergMacLaneOne (Multiplicative ℤ) ℝ := fun h => by
  obtain ⟨e⟩ := h.nonempty_mulEquiv_of_both (of_contractibleSpace (G := Unit))
  have h1 : e (Multiplicative.ofAdd 1) = e (Multiplicative.ofAdd 0) := Subsingleton.elim _ _
  exact one_ne_zero (Multiplicative.ofAdd.injective (e.injective h1))

/-- The `2`-sphere is not a `K(G, 1)` for any group `G`, although it is simply connected and
so its own universal covering space: it is not contractible, its second homotopy group being
nontrivial. -/
theorem not_sphere_two (G : Type*) [Group G] :
    ¬ IsEilenbergMacLaneOne G (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := fun h =>
  IsEilenbergMacLaneOneB.not_sphere_two G h.isEilenbergMacLaneOneB

end IsEilenbergMacLaneOne
