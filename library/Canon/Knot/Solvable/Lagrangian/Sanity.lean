/-
Tests for bordisms over the first homology and for Lagrangians with duals.
-/
import Canon.Knot.Solvable.Lagrangian
import Canon.Knot.Solvable.Lagrangian.Witnesses.LevelZero
import Canon.Lemmas.Checks.TorusPlumbing.Lagrangian
import Canon.Lemmas.Knot.Solvable.HalfSolutionLink
import Canon.Lemmas.Knot.Solvable.PlumbingLagrangian
import Canon.Lemmas.Knot.Solvable.Unknot
import Canon.Lemmas.MixedLemmas.HalfSolvable.AlgebraicallySlice
import Canon.Lemmas.MixedLemmas.HalfSolvable.ZeroSolution
import Canon.Lemmas.TopManifold.CircleThreeSphere
import Canon.FurtherNotions.IntersectionNumber.Witnesses.SphereProduct
import Canon.TopManifold.Spin.Sanity

/-!
# Tests for bordisms over the first homology and for Lagrangians with duals

`H₁`-bordisms:

* The product `S¹ × D³`, the plumbing of a torus and a sphere, and the closed manifold `S² × S²` are
  `H₁`-bordisms for their boundaries.
* The complex projective plane is not spin, two copies of `S² × S²` are not connected, and the first
  homology of `S¹ × S³`, of `S² × D²` and of a cylinder is not that of the boundary.  The inclusion
  of the boundary is injective, its image is no smaller part, and it is not the identity of
  `S¹ × S³`.

Lagrangians with duals:

* Self-intersection numbers exist and are unique.  The intersection form vanishes on the module that
  the generators of a Lagrangian generate.
* At the level zero a Lagrangian with duals is a hyperbolic basis of the second homology, and the
  intersection form is hyperbolic at all levels.
* If the boundary is connected, it is enough to find isotropic classes with duals, half as many as
  the rank of the second homology.
* The duals can be chosen isotropic, and then all the classes are a basis of the second homology.
* Any coverings and orientations will do, and there are Lagrangians with duals of all lower levels.
  Without second homology nothing is asked.
* `S² × S²` has Lagrangians with duals of all levels.  The plumbing of a torus and a sphere has
  `(a)`-Lagrangians with `(0)`-duals for all `a`, but none with `(1)`-duals.  The plumbing of two
  tori has a `(0)`-Lagrangian with `(0)`-duals, but no `(1)`-Lagrangian, and so has a bordism whose
  boundary is the zero surgery on a knot.
* The `(0.5)`-solutions are the `H₁`-bordisms with infinite cyclic first homology and with a
  `(1)`-Lagrangian with `(0)`-duals.
-/

namespace TopManifold.LagrangianSanity

open AlgebraicTopology CategoryTheory Metric SingularHomology Topology

section Bordisms

/-- The product `S² × S²`. -/
abbrev SphereSquare : Type :=
  sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The first homology of the empty space vanishes. -/
theorem subsingleton_homologyOne_empty : Subsingleton (integralH1 Empty) :=
  subsingleton_singularHomology_of_totallyDisconnectedSpace _ one_ne_zero Empty

/-- The closed manifold `S² × S²` is an `H₁`-bordism with empty boundary. -/
theorem isH1Bordism_sphereSquare (i : C(Empty, SphereSquare)) : IsH1Bordism i := by
  have := SphereProduct.subsingleton_homologyOne
  have := subsingleton_homologyOne_empty
  refine ⟨SphereProduct.isSpinFourManifold, SphereProduct.connectedSpace,
    .of_subsingleton _, ?_, fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩
  rw [SphereProduct.boundary_eq, Set.range_eq_empty]

/-- `S¹ × D³` is an `H₁`-bordism with boundary `S¹ × S²`. -/
theorem isH1Bordism_thickCircle : IsH1Bordism ((ContinuousMap.id Circle).prodMap
    (ContinuousMap.inclusion (s := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (t := closedBall 0 1)
      sphere_subset_closedBall)) :=
  isH1Bordism_circle_prod_closedBall

/-- The plumbing of a torus and a sphere is an `H₁`-bordism. -/
theorem isH1Bordism_plumbing : IsH1Bordism Plumbing.boundaryMap :=
  Plumbing.isH1Bordism

/-- **Spin.**  The complex projective plane is none, as it is not spin. -/
theorem not_isH1Bordism_projectivePlane (i : C(Empty, Kirby.ProjectivePlane)) : ¬ IsH1Bordism i :=
  fun h => SpinSanity.not_isSpinFourManifold_projectivePlane h.1

/-- **Connected.**  Two copies of `S² × S²` are none. -/
theorem not_isH1Bordism_two_sphereSquares (i : C(Empty, SphereSquare ⊕ SphereSquare)) :
    ¬ IsH1Bordism i := by
  rintro ⟨-, h, -⟩
  let v : SphereSquare := (SphereProduct.pole, SphereProduct.pole)
  rcases isClopen_iff.1 (isClopen_range_inl (X := SphereSquare) (Y := SphereSquare)) with h0 | h1
  · exact (Set.eq_empty_iff_forall_notMem.1 h0) _ ⟨v, rfl⟩
  · obtain ⟨_, hx⟩ := h1 ▸ Set.mem_univ (Sum.inr v : SphereSquare ⊕ SphereSquare)
    exact Sum.inl_ne_inr hx

/-- **Boundary.**  The identity of the closed manifold `S¹ × S³` is not the inclusion of its
boundary. -/
theorem not_isH1Bordism_id : ¬ IsH1Bordism (ContinuousMap.id CircleThreeSphere) := by
  rintro ⟨-, -, -, hr, -⟩
  rw [CircleThreeSphere.boundary_eq] at hr
  have : Nonempty CircleThreeSphere := ⟨(1, ⟨EuclideanSpace.single 0 1, by simp⟩)⟩
  exact (Set.range_nonempty (ContinuousMap.id CircleThreeSphere)).ne_empty hr

/-- The boundary is all of it: the empty part of the boundary of `S² × D²` has the right first
homology. -/
theorem not_isH1Bordism_empty (i : C(Empty, SphereDisc)) : ¬ IsH1Bordism i := by
  rintro ⟨-, -, -, hr, -⟩
  have h : ((SphereProduct.pole, ⟨1, by simp⟩) : SphereDisc) ∈ boundary 4 SphereDisc := by
    rw [SphereDisc.boundary_eq]
    exact norm_one
  obtain ⟨x, -⟩ := hr ▸ h
  exact x.elim

/-- The boundary is a copy of the given space, not a quotient of it. -/
theorem injective {M W : Type} [TopologicalSpace M] [TopologicalSpace W] {i : C(M, W)}
    (h : IsH1Bordism i) : Function.Injective i :=
  h.2.2.1.injective

/-- **First homology.**  That of the closed manifold `S¹ × S³` is too large. -/
theorem not_isH1Bordism_circleThreeSphere (i : C(Empty, CircleThreeSphere)) : ¬ IsH1Bordism i := by
  rintro ⟨-, -, -, -, h⟩
  have := subsingleton_homologyOne_empty
  exact not_nontrivial_iff_subsingleton.2 h.2.subsingleton CircleThreeSphere.nontrivial_integralH1

/-- The first homology of `S² × D²` is too small: the circle of its boundary `S² × S¹` bounds a
disc. -/
theorem not_isH1Bordism_sphereDisc
    (i : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle, SphereDisc)) : ¬ IsH1Bordism i := by
  rintro ⟨-, -, -, -, h⟩
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace (nonempty_closedBall.2 zero_le_one)
  have : SimplyConnectedSpace SphereDisc := SimplyConnectedSpace.prod
  have : Subsingleton (integralH1 SphereDisc) :=
    Hurewicz.subsingleton_homology_one_of_simplyConnectedSpace ULift.moduleEquiv
  have : Subsingleton (integralH1 (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle)) :=
    h.1.subsingleton
  have : Nontrivial (integralH1 Circle) :=
    (Hurewicz.circleHomologyOneEquiv (coeffEquiv.{0} ℤ)).toEquiv.nontrivial
  exact not_subsingleton (integralH1 Circle) (integralH1.surjective_map_of_comp_homotopic_id
    (f := (ContinuousMap.snd : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle, Circle)))
    (g := (ContinuousMap.const _ SphereProduct.pole).prodMk (ContinuousMap.id Circle))
    (.refl _)).subsingleton

/-- A cylinder is none for its two ends if its first homology is not zero, be it finite: the classes
of the two ends become equal. -/
theorem not_isH1Bordism_cylinder {Y : Type} [TopologicalSpace Y] [Nontrivial (integralH1 Y)]
    {i : C(Y ⊕ Y, Y × unitInterval)} (h₀ : ∀ y, i (.inl y) = (y, 0))
    (h₁ : ∀ y, i (.inr y) = (y, 1)) : ¬ IsH1Bordism i := by
  rintro ⟨-, -, -, -, h⟩
  obtain ⟨c, hc⟩ := exists_ne (0 : integralH1 Y)
  obtain ⟨y⟩ : Nonempty Y := by
    by_contra hY
    have := not_nonempty_iff.1 hY
    have := subsingleton_singularHomology_of_totallyDisconnectedSpace
      (ModuleCat.of ℤ (ULift.{0} ℤ)) one_ne_zero Y
    exact hc (Subsingleton.elim (α := integralH1 Y) c 0)
  let u : C(Y, Y ⊕ Y) := ⟨.inl, continuous_inl⟩
  let v : C(Y, Y ⊕ Y) := ⟨.inr, continuous_inr⟩
  have huv : (i.comp u).Homotopic (i.comp v) := ⟨⟨⟨fun p => (p.2, p.1), by fun_prop⟩,
    fun y => (h₀ y).symm, fun y => (h₁ y).symm⟩⟩
  have h1 : integralH1.map u c = integralH1.map v c := h.1 (by
    change integralH1.map i _ = integralH1.map i _
    rw [← integralH1.map_comp_apply, integralH1.map_eq_of_homotopic huv, integralH1.map_comp_apply])
  let f : C(Y ⊕ Y, Y) := ⟨Sum.elim id fun _ => y, continuous_id.sumElim continuous_const⟩
  have h2 := congrArg (integralH1.map f) h1
  rw [← integralH1.map_comp_apply, ← integralH1.map_comp_apply, show f.comp u = .id Y from rfl,
    show f.comp v = .const Y y from rfl, integralH1.map_id, integralH1.map_const] at h2
  exact hc h2

end Bordisms

section Forms

/-- The involution of a group ring inverts the elements of the group. -/
theorem coeff_antipode {G : Type*} [Group G] (f : MonoidAlgebra ℤ G) (a : G) :
    (HopfAlgebra.antipode ℤ f).coeff a = f.coeff a⁻¹ := by
  classical
  induction f using MonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [map_add, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_add, Finsupp.add_apply,
      Finsupp.add_apply, hf, hg]
  | single b n =>
    rw [MonoidAlgebra.antipode_single, CommSemiring.antipode_eq_id, LinearMap.id_apply,
      MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single, Finsupp.single_apply,
      Finsupp.single_apply]
    exact if_congr inv_eq_iff_eq_inv rfl rfl

variable {E W : Type} [TopologicalSpace E] [TopologicalSpace W]

/-- **Self-intersection numbers.**  In a regular covering of a compact spin 4-manifold every class
`x` of degree two has a self-intersection number: there is an element `f` with
`λ(x, x) = f + conj f`, and it is unique up to the elements `c - conj c`. -/
theorem exists_selfIntersectionNumber (hW : IsSpinFourManifold W) {o : Orientation (2 + 2) E}
    {p : C(E, W)} {e : E} {N : Subgroup (FundamentalGroup.Concat W (p e))} [N.Normal]
    {x : integralH2 E} {g} (h : FurtherNotions.Wall.IsIntersectionNumber o p N x x g) :
    ∃ f, g = f + HopfAlgebra.antipode ℤ f ∧ ∀ f', g = f' + HopfAlgebra.antipode ℤ f' →
      ∃ c, f' = f + (c - HopfAlgebra.antipode ℤ c) := by
  obtain ⟨f, hf⟩ := Supplements.exists_selfNumber hW h
  refine ⟨f, ?_, fun f' hf' => ?_⟩
  · ext a
    rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_antipode, hf]
  · obtain ⟨c, hc⟩ := Supplements.exists_coeff_sub (f := f' - f) fun a => by
      have h := hf a
      rw [hf', MonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_antipode] at h
      simp only [MonoidAlgebra.coeff_sub, Finsupp.sub_apply]
      linarith
    refine ⟨c, ?_⟩
    ext a
    have h := hc a
    rw [MonoidAlgebra.coeff_sub, Finsupp.sub_apply] at h
    rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, MonoidAlgebra.coeff_sub, Finsupp.sub_apply,
      coeff_antipode]
    linarith

/-- **The Lagrangian as a submodule.**  If the intersection form vanishes on the classes `l`, it
vanishes on the module over the group ring that they generate: on the sums of their translates. -/
theorem isIntersectionNumber_zero_of_mem_closure [CompactSpace W] (hW : IsTopologicalManifold 4 W)
    {o : Orientation (2 + 2) E} {p : C(E, W)} {e : E}
    {N : Subgroup (FundamentalGroup.Concat W (p e))} [N.Normal] {ι : Type*} [Nonempty ι]
    {l : ι → integralH2 E}
    (h : ∀ i j, FurtherNotions.Wall.IsIntersectionNumber o p N (l i) (l j) 0) {x y : integralH2 E}
    (hx : x ∈ AddSubgroup.closure {z | ∃ (τ : deckTransformations p) (i : ι),
      integralH2Map (τ.1 : C(E, E)) (l i) = z})
    (hy : y ∈ AddSubgroup.closure {z | ∃ (τ : deckTransformations p) (i : ι),
      integralH2Map (τ.1 : C(E, E)) (l i) = z}) :
    FurtherNotions.Wall.IsIntersectionNumber o p N x y 0 := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨hp, hs, _, ho, hN, -⟩ := h i₀ i₀
  obtain ⟨Λ, hΛ, hsymm, hdeck⟩ := Supplements.exists_wallForm (N := N)
    (MixedLemmas.HalfSolvable.isTopologicalManifold_of_isCoveringMap hW hp.isCoveringMap) hW hp hs ho
    hN
  have hdeck' (τ : deckTransformations p) {x y} (h : Λ x y = 0) :
      Λ (integralH2Map (τ.1 : C(E, E)) x) y = 0 :=
    (hdeck τ (PathConnectedSpace.somePath _ _) x y).trans (by rw [h, mul_zero])
  have hsymm' {x y} (h : Λ x y = 0) : Λ y x = 0 := by
    ext a
    rw [hsymm, h]
    rfl
  refine (hΛ x y 0).2 (Eq.symm ?_)
  induction hx using AddSubgroup.closure_induction with
  | zero => rw [map_zero]; rfl
  | add a b _ _ ha hb => rw [map_add, AddMonoidHom.add_apply, ha, hb, add_zero]
  | neg a _ ha => rw [map_neg, AddMonoidHom.neg_apply, ha, neg_zero]
  | mem a ha =>
    obtain ⟨σ, i, rfl⟩ := ha
    induction hy using AddSubgroup.closure_induction with
    | zero => rw [map_zero]
    | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
    | neg a _ ha => rw [map_neg, ha, neg_zero]
    | mem b hb =>
      obtain ⟨τ, j, rfl⟩ := hb
      exact hdeck' σ (hsymm' (hdeck' τ ((hΛ _ _ _).1 (h j i)).symm))

end Forms

section Lagrangians

variable {M W : Type} [TopologicalSpace M] [TopologicalSpace W] {i : C(M, W)} {a b : ℕ}

/-- **Level zero.**  An `H₁`-bordism has a `(0)`-Lagrangian with `(0)`-duals exactly if its second
homology has a basis on which the intersection form is the hyperbolic one. -/
theorem hasLagrangianWithDuals_zero_iff (h : IsH1Bordism i) (o : Orientation (2 + 2) W) :
    HasLagrangianWithDuals 0 0 h ↔ ∃ (k : ℕ) (B : Module.Basis (Fin k ⊕ Fin k) ℤ (integralH2 W)),
      (∀ i j, MixedLemmas.IsIntersectionNumber o (B (.inl i)) (B (.inl j)) 0) ∧
      (∀ i j, MixedLemmas.IsIntersectionNumber o (B (.inr i)) (B (.inr j)) 0) ∧
      ∀ i j, MixedLemmas.IsIntersectionNumber o (B (.inl i)) (B (.inr j))
        (if i = j then 1 else 0) :=
  TopManifold.hasLagrangianWithDuals_zero_iff h o

/-- **Hyperbolic forms.**  The intersection form of an `H₁`-bordism with a Lagrangian with duals, of
whatever levels, is hyperbolic. -/
theorem exists_hyperbolicBasis {h : IsH1Bordism i} (hL : HasLagrangianWithDuals a b h)
    (o : Orientation (2 + 2) W) :
    ∃ (k : ℕ) (B : Module.Basis (Fin k ⊕ Fin k) ℤ (integralH2 W)),
      (∀ i j, MixedLemmas.IsIntersectionNumber o (B (.inl i)) (B (.inl j)) 0) ∧
      (∀ i j, MixedLemmas.IsIntersectionNumber o (B (.inr i)) (B (.inr j)) 0) ∧
      ∀ i j, MixedLemmas.IsIntersectionNumber o (B (.inl i)) (B (.inr j))
        (if i = j then 1 else 0) :=
  Supplements.exists_hyperbolicBasis hL o

/-- The second homology of an `H₁`-bordism with a Lagrangian with duals has no torsion. -/
theorem isTorsionFree_integralH2 {h : IsH1Bordism i} (hL : HasLagrangianWithDuals a b h) :
    Module.IsTorsionFree ℤ (integralH2 W) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, ⟨k, B, -⟩, -⟩ := hL
  have := Module.Free.of_basis B
  infer_instance

/-- **What is enough.**  Let the boundary be connected.  It is enough that there are classes `l` on
which the form and the self-intersection number vanish, with duals `d`, and half as many as the rank
of the second homology: then the intersection form is hyperbolic, and the images of the classes `l`
generate a Lagrangian of it. -/
theorem hasLagrangianWithDuals_iff_rank [ConnectedSpace M] (hab : b ≤ a) (h : IsH1Bordism i) :
    HasLagrangianWithDuals a b h ↔
      ∃ (E' E : Type) (_ : TopologicalSpace E') (_ : TopologicalSpace E) (r : C(E', E))
        (q : C(E, W)) (e : E') (o' : Orientation (2 + 2) E') (o : Orientation (2 + 2) E) (k : ℕ)
        (l : Fin k → integralH2 E') (d : Fin k → integralH2 E),
        (∀ i j, FurtherNotions.Wall.IsIntersectionNumber o' (q.comp r) (e₀ := e) (derivedSeries _ a)
          (l i) (l j) 0) ∧
        (∀ i, ∃ f c, FurtherNotions.Wall.IsIntersectionNumber o' (q.comp r) (e₀ := e)
          (derivedSeries _ a) (l i) (l i) (f + HopfAlgebra.antipode ℤ f) ∧
            f = c - HopfAlgebra.antipode ℤ c) ∧
        (∀ i j, FurtherNotions.Wall.IsIntersectionNumber o q (e₀ := r e) (derivedSeries _ b)
          (integralH2Map r (l i)) (d j) (if i = j then 1 else 0)) ∧
        Module.rank ℤ (integralH2 W) = 2 * k := by
  constructor
  · rintro ⟨E', E, _, _, r, q, e, o', o, -, -, -, -, k, l, d, -, hll, hl, -, -, -, -, hld⟩
    exact ⟨E', E, _, _, r, q, e, o', o, k, l, d, hll, hl, hld⟩
  · rintro ⟨E', E, _, _, r, q, e, o', o, k, l, d, hll, -, hld, hk⟩
    exact (Supplements.hasLagrangianWithDuals_iff hab h).2
      ⟨E', E, _, _, r, q, e, o', o, k, l, d, hll, hld, hk⟩

/-- **Dual Lagrangians**, the wording of p.7.  The duals can be chosen such that the form vanishes on
them too, and such that the images of all the classes are a basis of the second homology. -/
theorem hasLagrangianWithDuals_iff_basis (hab : b ≤ a) (h : IsH1Bordism i) :
    HasLagrangianWithDuals a b h ↔
      ∃ (E' E : Type) (_ : TopologicalSpace E') (_ : TopologicalSpace E) (r : C(E', E))
        (q : C(E, W)) (e : E') (o' : Orientation (2 + 2) E') (o : Orientation (2 + 2) E) (k : ℕ)
        (l : Fin k → integralH2 E') (d : Fin k → integralH2 E)
        (B : Module.Basis (Fin k ⊕ Fin k) ℤ (integralH2 W)),
        (∀ i j, FurtherNotions.Wall.IsIntersectionNumber o' (q.comp r) (e₀ := e) (derivedSeries _ a)
          (l i) (l j) 0) ∧
        (∀ i j, FurtherNotions.Wall.IsIntersectionNumber o q (e₀ := r e) (derivedSeries _ b)
          (d i) (d j) 0) ∧
        (∀ i j, FurtherNotions.Wall.IsIntersectionNumber o q (e₀ := r e) (derivedSeries _ b)
          (integralH2Map r (l i)) (d j) (if i = j then 1 else 0)) ∧
        (∀ i, B (.inl i) = integralH2Map (q.comp r) (l i)) ∧
        ∀ i, B (.inr i) = integralH2Map q (d i) := by
  constructor
  · intro hL
    have := isTorsionFree_integralH2 hL
    obtain ⟨E', E, _, _, r, q, e, o', o, -, -, -, k, l, d, B, hll, hdd, hld, hl, hd, -⟩ :=
      (Supplements.hasDualClasses_of_hasLagrangianWithDuals hL).exists_dualLagrangians hab h
    exact ⟨E', E, _, _, r, q, e, o', o, k, l, d, B, hll, hdd, hld, hl, hd⟩
  · rintro ⟨E', E, _, _, r, q, e, o', o, k, l, d, B, hll, -, hld, -⟩
    have := Module.Free.of_basis B
    refine Supplements.HasDualClasses.hasLagrangianWithDuals ⟨E', E, _, _, r, q, e, o', o, k, l, d,
      hll, hld, ?_⟩ hab h
    rw [rank_eq_card_basis B]
    simp [two_mul]

/-- **The coverings exist**: a connected covering of an `H₁`-bordism with the `n`-th derived subgroup
of the fundamental group, over every base point and for every orientation. -/
theorem exists_isDerivedCovering (h : IsH1Bordism i) (n : ℕ) (w : W) (oW : Orientation (2 + 2) W) :
    ∃ (E : Type) (_ : TopologicalSpace E) (p : C(E, W)) (e : E) (o : Orientation (2 + 2) E),
      p e = w ∧ Supplements.IsDerivedCovering n p e o oW := by
  have := h.1.2.1
  have := h.2.1
  obtain ⟨_, E, _, _, r, q, e, _, o, he, _, hE, _, _, hq, _, hN, _, ho⟩ :=
    exists_tower h.1.1 oW (le_refl n) w
  exact ⟨E, _, q, r e, o, he, hq, hE, hN, ho⟩

/-- **Any coverings and orientations will do.**  If an `H₁`-bordism has an `(a)`-Lagrangian with
`(b)`-duals, there are such classes in every tower `W⁽ᵃ⁾ → W⁽ᵇ⁾ → W`. -/
theorem exists_classes {h : IsH1Bordism i} (hL : HasLagrangianWithDuals a b h) {E' E : Type}
    [TopologicalSpace E'] [TopologicalSpace E] {r : C(E', E)} {q : C(E, W)} {e : E'}
    {o' : Orientation (2 + 2) E'} {o : Orientation (2 + 2) E} {oW : Orientation (2 + 2) W}
    (ha : Supplements.IsDerivedCovering a (q.comp r) e o' oW)
    (hb : Supplements.IsDerivedCovering b q (r e) o oW) :
    ∃ (k : ℕ) (l : Fin k → integralH2 E') (d : Fin k → integralH2 E),
      (∀ i j, FurtherNotions.Wall.IsIntersectionNumber o' (q.comp r) (e₀ := e) (derivedSeries _ a)
        (l i) (l j) 0) ∧
      (∀ i j, FurtherNotions.Wall.IsIntersectionNumber o q (e₀ := r e) (derivedSeries _ b)
        (integralH2Map r (l i)) (d j) (if i = j then 1 else 0)) ∧
      Module.rank ℤ (integralH2 W) = 2 * k := by
  have := h.1.2.1
  have := h.2.1
  have := h.1.1.pathConnectedSpace
  have := ha.2.1
  have := hb.2.1
  exact (Supplements.hasDualClasses_iff h.1.1 ha.1
    (ha.1.isCoveringMap.surjective_of_pathConnectedSpace) hb.1 ha.2.2.1 hb.2.2.1 ⟨oW, ha.2.2.2⟩
    ⟨oW, hb.2.2.2⟩).1 (Supplements.hasDualClasses_of_hasLagrangianWithDuals hL)

/-- **Lower levels.**  An `(a)`-Lagrangian with `(b)`-duals gives one of every lower level. -/
theorem hasLagrangianWithDuals_of_le {h : IsH1Bordism i} {a' b' : ℕ} (hab : b' ≤ a') (ha : a' ≤ a)
    (hb : b' ≤ b) (hL : HasLagrangianWithDuals a b h) : HasLagrangianWithDuals a' b' h := by
  have := h.1.2.1
  have := h.2.1
  have := isTorsionFree_integralH2 hL
  exact Supplements.HasDualClasses.hasLagrangianWithDuals (.of_piece h.1.1 h.1.1 h.1.2.2.1
    (f := .id W) h.1.1.isOpen_manifoldInterior.isOpenEmbedding_subtypeVal rfl hab ha hb
    (Supplements.hasDualClasses_of_hasLagrangianWithDuals hL)) hab h

/-- **Simply connected bordisms** have the same Lagrangians with duals at all levels, as their
coverings are trivial. -/
theorem hasLagrangianWithDuals_iff_of_simplyConnectedSpace [SimplyConnectedSpace W]
    (h : IsH1Bordism i) (a b : ℕ) :
    HasLagrangianWithDuals a b h ↔ HasLagrangianWithDuals 0 0 h := by
  have key : ∀ {E : Type} [TopologicalSpace E] {q : C(E, W)} {e : E}
      {P : ∀ N : Subgroup (FundamentalGroup.Concat W (q e)), N.Normal → Prop} (m n : ℕ),
      P (derivedSeries _ m) inferInstance → P (derivedSeries _ n) inferInstance := by
    intro E _ q e P m n
    have : Subsingleton (FundamentalGroup.Concat W (q e)) :=
      inferInstanceAs (Subsingleton (FundamentalGroup W (q e))ᵐᵒᵖ)
    have h : ∀ (N N' : Subgroup (FundamentalGroup.Concat W (q e))) [hN : N.Normal]
        [hN' : N'.Normal], N = N' → P N hN → P N' hN' := by
      rintro N N' hN hN' rfl h
      exact h
    exact h _ _ (Subsingleton.elim _ _)
  have h0 : ∀ {a b a' b' : ℕ}, HasLagrangianWithDuals a b h → HasLagrangianWithDuals a' b' h := by
    rintro a b a' b' ⟨E', E, _, _, r, q, e, o', o, oW, h', h, hB, k, l, d, L, hll, hl, hL, h1, h2,
      h3, hld, hk⟩
    exact ⟨E', E, _, _, r, q, e, o', o, oW,
      ⟨h'.1, h'.2.1, key (P := fun N _ => _ = N) a a' h'.2.2.1, h'.2.2.2⟩,
      ⟨h.1, h.2.1, key (P := fun N _ => _ = N) b b' h.2.2.1, h.2.2.2⟩, hB, k, l, d, L,
      key (P := fun N _ => ∀ i j, FurtherNotions.Wall.IsIntersectionNumber o' (q.comp r) N
        (l i) (l j) 0) a a' hll,
      key (P := fun N _ => ∀ i, ∃ f c, FurtherNotions.Wall.IsIntersectionNumber o' (q.comp r) N
        (l i) (l i) (f + HopfAlgebra.antipode ℤ f) ∧ f = c - HopfAlgebra.antipode ℤ c) a a' hl,
      hL, h1, h2, h3,
      key (P := fun N _ => ∀ i j, FurtherNotions.Wall.IsIntersectionNumber o q N
        (integralH2Map r (l i)) (d j) (if i = j then 1 else 0)) b b' hld, hk⟩
  exact ⟨h0, h0⟩

/-- **Without second homology** nothing is asked: such an `H₁`-bordism has Lagrangians with duals of
all levels. -/
theorem hasLagrangianWithDuals_of_subsingleton [Subsingleton (integralH2 W)] (hab : b ≤ a)
    (h : IsH1Bordism i) : HasLagrangianWithDuals a b h := by
  obtain ⟨w⟩ := h.2.1.toNonempty
  obtain ⟨o⟩ := h.1.2.2.1
  exact Supplements.HasDualClasses.hasLagrangianWithDuals ⟨W, W, _, _, .id W, .id W, w, o, o, 0,
    Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, by simp⟩ hab h

/-- The two factors of `S² × S²` are a hyperbolic basis of its second homology. -/
theorem exists_hyperbolicBasis_sphereSquare : ∃ (o : Orientation (2 + 2) SphereSquare)
    (B : Module.Basis (Fin 1 ⊕ Fin 1) ℤ (integralH2 SphereSquare)),
      (∀ i j, MixedLemmas.IsIntersectionNumber o (B (.inl i)) (B (.inl j)) 0) ∧
      (∀ i j, MixedLemmas.IsIntersectionNumber o (B (.inr i)) (B (.inr j)) 0) ∧
      ∀ i j, MixedLemmas.IsIntersectionNumber o (B (.inl i)) (B (.inr j))
        (if i = j then 1 else 0) := by
  obtain ⟨o, x, y, hx, hy, hxy, h⟩ := FurtherNotions.Wall.SphereProduct.exists_hyperbolicPair
  obtain ⟨Q, hs, hQ⟩ := MixedLemmas.exists_bilinForm_isIntersectionNumber (k := 2)
    SphereProduct.isTopologicalManifold two_pos o
  have hx' : Q x x = 0 := ((hQ _ _ _).1 hx).symm
  have hy' : Q y y = 0 := ((hQ _ _ _).1 hy).symm
  have hxy' : Q x y = 1 := ((hQ _ _ _).1 hxy).symm
  have hyx' : Q y x = 1 := by rw [hs, hxy']; simp
  let v : Fin 1 ⊕ Fin 1 → integralH2 SphereSquare := Sum.elim (fun _ => x) fun _ => y
  have hv : LinearIndependent ℤ v := by
    refine Fintype.linearIndependent_iff.2 fun g hg => ?_
    simp only [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, v, Sum.elim_inl,
      Sum.elim_inr] at hg
    have h1 := congrArg (Q · y) hg
    have h2 := congrArg (Q · x) hg
    simp [hx', hy', hxy', hyx'] at h1 h2
    rintro (s | s) <;> rw [Subsingleton.elim s default] <;> assumption
  refine ⟨o, .mk hv fun z _ => ?_, ?_⟩
  · obtain ⟨m, n, rfl⟩ := h z
    exact add_mem (zsmul_mem (Submodule.subset_span (Set.mem_range_self (f := v) (.inl 0))) m)
      (zsmul_mem (Submodule.subset_span (Set.mem_range_self (f := v) (.inr 0))) n)
  · simpa [v, Subsingleton.elim _ (0 : Fin 1)] using ⟨hx, hy, hxy⟩

/-- `S² × S²` has a Lagrangian with duals of every level, given by its two factors. -/
theorem hasLagrangianWithDuals_sphereSquare (i : C(Empty, sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
    sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    ∃ h : IsH1Bordism i, ∀ a b, HasLagrangianWithDuals a b h := by
  have := SphereProduct.simplyConnectedSpace
  obtain ⟨o, B, hB⟩ := exists_hyperbolicBasis_sphereSquare
  exact ⟨isH1Bordism_sphereSquare i, fun a b =>
    (hasLagrangianWithDuals_iff_of_simplyConnectedSpace _ a b).2
      ((hasLagrangianWithDuals_zero_iff _ o).2 ⟨1, B, hB⟩)⟩

/-- **The depth of the duals.**  The plumbing of a torus and a sphere has an `(a)`-Lagrangian with
`(0)`-duals for every `a`, generated by the sphere, but none with `(1)`-duals: the torus does not
lift to the covering of the commutator subgroup. -/
theorem hasLagrangianWithDuals_plumbing : ∃ h : IsH1Bordism Plumbing.boundaryMap,
    (∀ a, HasLagrangianWithDuals a 0 h) ∧ ∀ a b, 1 ≤ b → ¬ HasLagrangianWithDuals a b h :=
  ⟨Plumbing.isH1Bordism, Plumbing.hasLagrangianWithDuals,
    fun _ _ => Plumbing.not_hasLagrangianWithDuals⟩

/-- **The depth of the Lagrangian.**  The plumbing of two tori has a `(0)`-Lagrangian with
`(0)`-duals, but no deeper Lagrangian: neither torus lifts to the covering of the commutator
subgroup. -/
theorem hasLagrangianWithDuals_torusPlumbing : ∃ h : IsH1Bordism Checks.TorusPlumbing.boundaryMap,
    HasLagrangianWithDuals 0 0 h ∧ ∀ a b, 1 ≤ a → ¬ HasLagrangianWithDuals a b h :=
  ⟨Checks.TorusPlumbing.isH1Bordism, Checks.TorusPlumbing.hasLagrangianWithDuals,
    fun _ _ => Checks.TorusPlumbing.not_hasLagrangianWithDuals⟩

/-- **Infinite cyclic first homology.**  The zero surgery on a knot may bound an `H₁`-bordism with a
`(0)`-Lagrangian with `(0)`-duals, but without a `(1)`-Lagrangian with `(0)`-duals. -/
theorem exists_not_hasLagrangianWithDuals_one : ∃ (M W : Type) (_ : TopologicalSpace M)
    (_ : TopologicalSpace W) (i : C(M, W)) (h : IsH1Bordism i),
      Nonempty (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of W) ≃+ ℤ) ∧
      HasLagrangianWithDuals 0 0 h ∧ ¬ HasLagrangianWithDuals 1 0 h := by
  obtain ⟨K, T, W, _, i, hK, hT, ⟨h, hL⟩, -⟩ :=
    MixedLemmas.HalfSolvable.exists_isSolution_zero_not_isAlgebraicallySlice
  obtain ⟨a⟩ := T.isDehnSurgery_zeroSurgerySpace.nonempty_homologyOne_addEquiv_int hT
  have hW : Nonempty (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of W) ≃+ ℤ) :=
    ⟨(AddEquiv.ofBijective (integralH1.map i).toAddMonoidHom h.2.2.2.2).symm.trans a⟩
  exact ⟨_, W, _, _, i, h, hW, hL, fun h1 => hK
    (MixedLemmas.HalfSolvable.isAlgebraicallySlice ⟨T, _, inferInstance, W, _, i, hT,
      T.isDehnSurgery_zeroSurgerySpace, MixedLemmas.isHalfSolution_iff.2
        ⟨h, Supplements.hasDualClasses_of_hasLagrangianWithDuals h1, hW⟩⟩)⟩

/-- **Half-solutions.**  For a zero surgery, a `(0.5)`-solution, whose Lagrangian lives in the
infinite cyclic covering, is an `H₁`-bordism with a `(1)`-Lagrangian with `(0)`-duals. -/
theorem isHalfSolution_iff [ConnectedSpace M] : MixedLemmas.IsHalfSolution i ↔
    (∃ h : IsH1Bordism i, HasLagrangianWithDuals 1 0 h) ∧
      Nonempty (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of W) ≃+ ℤ) := by
  rw [MixedLemmas.isHalfSolution_iff, ← and_assoc]
  exact and_congr_left fun _ => ⟨fun ⟨h, hL⟩ =>
    ⟨h, (Supplements.hasLagrangianWithDuals_iff zero_le_one h).2 hL⟩, fun ⟨h, hL⟩ =>
    ⟨h, (Supplements.hasLagrangianWithDuals_iff zero_le_one h).1 hL⟩⟩

end Lagrangians

end TopManifold.LagrangianSanity
