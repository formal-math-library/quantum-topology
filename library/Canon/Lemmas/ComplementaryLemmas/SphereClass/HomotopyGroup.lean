import Canon.Lemmas.ComplementaryLemmas.SphereClass.HomotopyRing
import Canon.Lemmas.HomotopyGroup.BasedMapCube
import Canon.Lemmas.HomotopyGroup.BasepointChange

/-!
# Generalized loops and sphere classes

Let `K` be a connective cover of a multiplicative cohomology theory `E`. A generalized loop of `K`
at zero is a map from a sphere, so it has a class of degree zero on the sphere, and this class is
the product of a sphere class and a class of the point.
-/

universe u

open CategoryTheory Opposite TopPair EInfinityRingSpace GenLoop DeltaGeneratedQuillen Topology
open scoped unitInterval Topology Topology.Homotopy

namespace ComplementaryLemmas.SphereClass

variable {P : Operad.EInfinityPair.{u}} {E : MultiplicativeCohomologyTheory.{u}}

section Collapse

variable {S : Type} [TopologicalSpace S] {s : S} {n : ℕ}
  {c : Ω^ (Fin (n + 1)) S s}

/-- A generalized loop is trivial if its map from the sphere is homotopic to a constant map. -/
theorem homotopyClass_eq_one {X : Type u} [TopologicalSpace X] {x : X} {p : Ω^ (Fin (n + 1)) X x}
    {f : C(times pt.{u} S, X)} (hf : ∀ u, f (⟨⟩, c u) = p u) (h : f.Homotopic (.const _ x)) :
    homotopyClass p = 1 := by
  obtain ⟨H⟩ := h
  have hs : f (⟨⟩, s) = x := by
    have h₀ : (fun _ => 0 : Fin (n + 1) → I) ∈ Cube.boundary (Fin (n + 1)) := Cube.zero_mem_boundary
    rw [← c.2 _ h₀]
    exact (hf _).trans (p.2 _ h₀)
  let γ : Path x x := (H.evalAt (⟨⟩, s)).cast hs.symm rfl
  have h₁ : AlongPath γ p (const : Ω^ (Fin (n + 1)) X x) :=
    ⟨H.toContinuousMap.comp (ContinuousMap.fst.prodMk
      ((ContinuousMap.const _ PUnit.unit).prodMk (c.1.comp .snd))),
      fun u => (H.apply_zero _).trans (hf u), fun u => H.apply_one _,
      fun t u hu => congrArg (fun v => H (t, (⟨⟩, v))) (c.2 u hu)⟩
  refine (transport_eq_of_alongPath h₁).symm.trans ?_
  exact map_one (transportMulEquiv γ n)

variable [T2Space S] (hc : IsCollapse c)

include hc

/-- A map on `Z × Iⁿ⁺¹` that is constant on the boundary of each cube is a map on the product of `Z`
and the sphere. -/
theorem exists_eq_comp {Z X : Type*} [TopologicalSpace Z] [TopologicalSpace X]
    (F : C(Z × (Fin (n + 1) → I), X)) (f : Z → X)
    (hF : ∀ z, ∀ u ∈ Cube.boundary (Fin (n + 1)), F (z, u) = f z) :
    ∃ G : C(Z × S, X), ∀ z u, G (z, c u) = F (z, u) := by
  let Q : C(Z × (Fin (n + 1) → I), Z × S) := (ContinuousMap.id Z).prodMap c.1
  have hQ : IsQuotientMap Q :=
    (isProperMap_id.prodMap c.1.continuous.isProperMap).isClosedMap.isQuotientMap Q.continuous
      (Function.surjective_id.prodMap hc.surjective)
  have hfac : Function.FactorsThrough F Q := by
    rintro ⟨z, u⟩ ⟨z', u'⟩ h
    obtain rfl : z = z' := congrArg Prod.fst h
    rcases hc.mem_boundary_or_eq u u' (congrArg Prod.snd h) with ⟨hu, hu'⟩ | rfl
    exacts [(hF z u hu).trans (hF z u' hu').symm, rfl]
  exact ⟨hQ.lift F hfac, fun z u => congrArg (fun f : C(_, X) => f (z, u)) (hQ.lift_comp F hfac)⟩

/-- A generalized loop is a map from the sphere. -/
theorem exists_sphereMap {X : Type u} [TopologicalSpace X] {x : X} (p : Ω^ (Fin (n + 1)) X x) :
    ∃ f : C(times pt.{u} S, X), ∀ u, f (⟨⟩, c u) = p u := by
  obtain ⟨f, hf⟩ := exists_eq_comp hc (Z := PUnit.{u + 1}) (p.1.comp .snd) (fun _ => x)
    fun _ u hu => p.2 u hu
  exact ⟨f, fun u => hf ⟨⟩ u⟩

/-- Homotopic generalized loops give homotopic maps from the sphere. -/
theorem homotopic_sphereMap {X : Type u} [TopologicalSpace X] {x : X} {p q : Ω^ (Fin (n + 1)) X x}
    (h : homotopyClass p = homotopyClass q) {f g : C(times pt.{u} S, X)}
    (hf : ∀ u, f (⟨⟩, c u) = p u) (hg : ∀ u, g (⟨⟩, c u) = q u) : f.Homotopic g := by
  obtain ⟨H⟩ := homotopyClass_eq_iff.1 h
  obtain ⟨G, hG⟩ := exists_eq_comp hc H.toContinuousMap (fun _ => x)
    fun t u hu => (H.eq_fst t hu).trans (p.2 u hu)
  refine ⟨⟨G.comp (ContinuousMap.fst.prodMk (.comp .snd .snd)), fun v => ?_, fun v => ?_⟩⟩
  · obtain ⟨u, hu⟩ := hc.surjective v.2
    obtain rfl : v = (⟨⟩, c u) := Prod.ext rfl hu.symm
    exact (hG 0 u).trans ((H.apply_zero u).trans (hf u).symm)
  · obtain ⟨u, hu⟩ := hc.surjective v.2
    obtain rfl : v = (⟨⟩, c u) := Prod.ext rfl hu.symm
    exact (hG 1 u).trans ((H.apply_one u).trans (hg u).symm)

/-- A map from the sphere that sends the base point to the component of `x` is homotopic to the map
of a generalized loop at `x`. -/
theorem exists_homotopic_sphereMap {X : Type u} [TopologicalSpace X] {x : X}
    (f : C(times pt.{u} S, X)) (h : Joined (f (⟨⟩, s)) x) :
    ∃ (p : Ω^ (Fin (n + 1)) X x) (g : C(times pt.{u} S, X)), (∀ u, g (⟨⟩, c u) = p u) ∧
      f.Homotopic g := by
  obtain ⟨γ⟩ := h
  let q : Ω^ (Fin (n + 1)) X (f (⟨⟩, s)) :=
    ⟨f.comp ((ContinuousMap.const _ PUnit.unit).prodMk c.1), fun u hu =>
      congrArg (fun v => f (⟨⟩, v)) (c.2 u hu)⟩
  obtain ⟨H, h₀, h₁, hb⟩ := alongPath_transportLoop γ.symm q
  obtain ⟨G, hG⟩ := exists_eq_comp hc H γ.symm hb
  refine ⟨transportLoop γ.symm q, G.comp ((ContinuousMap.const _ 0).prodMk .snd),
    fun u => (hG 0 u).trans (h₀ u), .symm ⟨⟨G.comp (ContinuousMap.fst.prodMk (.comp .snd .snd)),
      fun v => rfl, fun v => ?_⟩⟩⟩
  obtain ⟨u, hu⟩ := hc.surjective v.2
  obtain rfl : v = (⟨⟩, c u) := Prod.ext rfl hu.symm
  exact (hG 1 u).trans (h₁ u)

end Collapse

/-- The collapse of a cube to a sphere. -/
theorem isCollapse_collapse (n : ℕ) : IsCollapse (SphereCollapse.collapse (n + 1)) :=
  ⟨SphereCollapse.collapse_surjective n.succ_pos, fun _ _ h => SphereCollapse.eq_of_collapse_eq h⟩

/-- The north pole of a sphere has a sphere class. -/
theorem exists_isSphereClass_northPole (hE : IsBoundaryLinear E) (n : ℕ) :
    ∃ ι : (incl.op ⋙ E.A (n + 1 : ℕ)).obj (op (times pt (Sph (n + 1)))),
      IsSphereClass E (SphereCollapse.northPole (n + 1)) ι := by
  obtain ⟨s, ι, hι⟩ := exists_isSphereClass hE (n + 1)
  have h : IsPathConnected (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1) :=
    isPathConnected_sphere (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      exact_mod_cast Nat.one_lt_succ_succ n) 0 zero_le_one
  have := isPathConnected_iff_pathConnectedSpace.1 h
  exact ⟨ι, hι.of_joined (PathConnectedSpace.joined _ _)⟩

/-- The point has the homotopy type of a CW complex. -/
theorem hasCWHomotopyType_pt : (pt : TopCat.{u}).HasCWHomotopyType :=
  ⟨PUnit, inferInstance, inferInstance, ⟨Topology.CWComplex.ofDiscreteTopology⟩, ⟨.refl _⟩⟩

end ComplementaryLemmas.SphereClass
