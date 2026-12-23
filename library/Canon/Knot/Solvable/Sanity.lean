/-
Tests for solvable knots.
-/
import Canon.Knot.AlgebraicallySlice.Sanity
import Canon.Knot.SliceKnot.Sanity
import Canon.Knot.Solvable
import Canon.Knot.Solvable.Lagrangian.Sanity
import Canon.Lemmas.Checks.SliceKnots
import Canon.Lemmas.Knot.HalfSolvable.AlgebraicallySlice
import Canon.Lemmas.Knot.RibbonDisc.SpunDisc
import Canon.Lemmas.Knot.Solvable.Basic
import Canon.Lemmas.Knot.Solvable.Concordance
import Canon.Lemmas.Knot.Solvable.MirrorReverse
import Canon.Lemmas.Knot.Solvable.SurfaceLagrangian
import Canon.Lemmas.Knot.Solvable.Transfer
import Canon.Lemmas.Knot.Solvable.Unknot
import Canon.Lemmas.Manifold3.SurgeryHomology
import Canon.Lemmas.MixedLemmas.HalfSolvable.ZeroSolution
import Canon.Lemmas.TopManifold.IntersectionDual
import Canon.TopManifold.FramedSurface.Sanity

/-!
# Tests for solvable knots

Solutions:

* The thickened circle `S¹ × D³` is a solution of every level for its boundary `S¹ × S²`, and the
  closed manifold `S² × S²`, whose two factor spheres carry a hyperbolic pair, one for the empty
  space.  The plumbing of the trivial disc bundles over the torus and the sphere is a solution of
  the levels `0` and `0.5` for its boundary, the sphere being the Lagrangian, and of no higher level,
  as the torus does not lift to the covering of the commutator subgroup.  Some `(0)`-solution is no
  `(0.5)`-solution.
* A point, `S¹ × S³`, `S² × D²`, the identity of `S¹ × S³` and two disjoint copies of `S² × S²` give
  none.
* An `H₁`-bordism with a basis of framed surfaces that meet in pairs is a solution, of the level that
  the depth of the surfaces allows.
* The Lagrangian and the duals generate the second homology freely, and its form is hyperbolic.
* The `(0.5)`-solutions of zero surgeries are those given by the infinite cyclic covering.

Knots:

* The unknot is solvable at every level, as are the knots concordant to it, some knotted ones among
  them; solvable knots are solvable at lower levels and their inverses at the same.  The left
  trefoil, not being algebraically slice, is solvable at no level from `0.5` on.
* Some `(0)`-solvable knot is not algebraically slice, so it is not `(0.5)`-solvable.  All its
  `(0)`-solutions have second homology.

Surfaces that meet in pairs have algebraic duals: intersection numbers `±δ`, vanishing on each half
and on each surface itself.
-/

noncomputable section

namespace Knot.SolvableSanity

open scoped Manifold
open CategoryTheory AlgebraicTopology TopManifold Metric SingularHomology

/-- A `(1.5)`-solution asks depth two of the Lagrangian and one of the duals; a `(1)`-solution
asks one of both. -/
theorem surfaceDepth_values :
    surfaceDepth 3 (.inl () : Unit ⊕ Unit) = 2 ∧ surfaceDepth 3 (.inr () : Unit ⊕ Unit) = 1 ∧
      surfaceDepth 2 (.inl () : Unit ⊕ Unit) = 1 ∧ surfaceDepth 2 (.inr () : Unit ⊕ Unit) = 1 ∧
      surfaceDepth 0 (.inl () : Unit ⊕ Unit) = 0 ∧ surfaceDepth 1 (.inl () : Unit ⊕ Unit) = 1 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Deeper levels ask at least the depths of the lower ones. -/
theorem surfaceDepth_mono {ι : Type} (m : ℕ) (s : ι ⊕ ι) :
    surfaceDepth m s ≤ surfaceDepth (m + 1) s := by
  cases s <;> simp [surfaceDepth] <;> omega

/-- Lagrangian and duals may change places. -/
theorem meetInPairs_swap {W : Type} [TopologicalSpace W] {ι : Type} {S : ι ⊕ ι → Set W}
    (h : MeetInPairs S) : MeetInPairs (S ∘ Sum.swap) :=
  ⟨fun i => FramedSurfaceSanity.meetOnceTransversely_symm (h.1 i), fun _ _ hst hsw =>
    h.2 _ _ (Sum.swap_leftInverse.injective.ne hst) (Sum.swap_leftInverse.injective.ne hsw)⟩

/-- The pairs may be renumbered, and some left out. -/
theorem meetInPairs_comp {W : Type} [TopologicalSpace W] {ι κ : Type} {S : ι ⊕ ι → Set W}
    (h : MeetInPairs S) {f : κ → ι} (hf : Function.Injective f) :
    MeetInPairs (S ∘ Sum.map f f) := by
  have hinj : Function.Injective (Sum.map f f) := hf.sumMap hf
  refine ⟨fun i => h.1 (f i), fun s t hst hsw => h.2 _ _ (hinj.ne hst) ?_⟩
  rw [show (Sum.map f f s).swap = Sum.map f f s.swap by cases s <;> rfl]
  exact hinj.ne hsw

/-- **Algebraic duals.**  Let closed framed surfaces meeting in pairs carry classes.  For each
of them some homomorphism on the second homology is `±1` on the class of its partner and zero on
every other class of the family, that of the surface itself included: the intersection numbers
form a hyperbolic form up to sign. -/
theorem exists_dual_of_meetInPairs {W : Type} [TopologicalSpace W] [T2Space W] {ι : Type}
    {S : ι ⊕ ι → Set W} {n : ι ⊕ ι → ℕ}
    {a : ι ⊕ ι → (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of W))}
    (hm : MeetInPairs S) (hd : ∀ s, IsFramedDerivedSurface (n s) (S s))
    (ha : ∀ s, IsSurfaceClass (S s) (a s)) (s : ι ⊕ ι) :
    ∃ ψ : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of W)) →+ ℤ,
      (ψ (a s.swap) = 1 ∨ ψ (a s.swap) = -1) ∧ ∀ t, t ≠ s.swap → ψ (a t) = 0 := by
  obtain ⟨ν, hν, h0⟩ := (hd s).2.1
  obtain ⟨ψ, hoff, hself, hone⟩ := exists_intersectionFunctional (ha s).isCompact hν h0
  have hconn : IsConnected (S s.swap) := by
    obtain ⟨g, hg⟩ := (hd s.swap).1
    have := hg.pathConnectedSpace
    exact isConnected_iff_connectedSpace.2 inferInstance
  refine ⟨ψ, hone _ _ (ha _) hconn ?_, fun t ht => ?_⟩
  · rcases s with i | i
    exacts [FramedSurfaceSanity.meetOnceTransversely_symm (hm.1 i), hm.1 i]
  · by_cases hts : t = s
    · subst hts
      exact hself _ (ha t)
    · exact hoff _ _ (ha t) (hm.2 t s hts fun h => ht (by rw [← h, Sum.swap_swap]))

/-- So the classes of surfaces meeting in pairs are linearly independent: a combination of them
that vanishes has all coefficients zero. -/
theorem eq_zero_of_sum_meetInPairs {W : Type} [TopologicalSpace W] [T2Space W] {k : ℕ}
    {S : Fin k ⊕ Fin k → Set W} {n : Fin k ⊕ Fin k → ℕ}
    {a : Fin k ⊕ Fin k → (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of W))}
    (hm : MeetInPairs S) (hd : ∀ s, IsFramedDerivedSurface (n s) (S s))
    (ha : ∀ s, IsSurfaceClass (S s) (a s)) (c : Fin k ⊕ Fin k → ℤ)
    (h : ∑ s, c s • a s = 0) (s : Fin k ⊕ Fin k) : c s = 0 := by
  obtain ⟨ψ, h1, h0⟩ := exists_dual_of_meetInPairs hm hd ha s.swap
  rw [Sum.swap_swap] at h1 h0
  have e := congrArg ψ h
  rw [map_sum, map_zero, Finset.sum_eq_single s (fun t _ ht => by rw [map_zsmul, h0 t ht, smul_zero])
    (fun ht => absurd (Finset.mem_univ s) ht), map_zsmul] at e
  rcases h1 with h1 | h1 <;> simpa [h1] using e

/-- Two complementary planes of `ℝ⁴` meet in pairs. -/
theorem meetInPairs_planes :
    MeetInPairs (Sum.elim (fun _ : Unit => {y : EuclideanSpace ℝ (Fin 4) | y 2 = 0 ∧ y 3 = 0})
      (fun _ => {y | y 0 = 0 ∧ y 1 = 0})) :=
  ⟨fun _ => FramedSurfaceSanity.meetOnceTransversely_planes, fun s t h h' => by
    rcases s with ⟨⟩ | ⟨⟩ <;> rcases t with ⟨⟩ | ⟨⟩ <;> simp at h h'⟩

/-- The same pair of planes taken twice does not meet in pairs. -/
theorem not_meetInPairs_repeat :
    ¬ MeetInPairs (Sum.elim (fun _ : Bool => {y : EuclideanSpace ℝ (Fin 4) | y 2 = 0 ∧ y 3 = 0})
      (fun _ => {y | y 0 = 0 ∧ y 1 = 0})) := fun h =>
  Set.not_disjoint_iff.2 ⟨0, by simp, by simp⟩ (h.2 (.inl false) (.inl true) (by simp) (by simp))

/-- A plane with itself does not meet in pairs. -/
theorem not_meetInPairs_self :
    ¬ MeetInPairs (fun _ : Unit ⊕ Unit => {y : EuclideanSpace ℝ (Fin 4) | y 2 = 0 ∧ y 3 = 0}) :=
  fun h => FramedSurfaceSanity.not_meetOnceTransversely_self (h.1 ())

/-- **Surfaces.**  Let the second homology of an `H₁`-bordism have a basis of framed surfaces that
meet in pairs and whose loops lie as deep in the derived series as the level asks.  Then it is a
solution of this level. -/
theorem isSolution_of_meetInPairs {M W : Type} [TopologicalSpace M] [TopologicalSpace W]
    {i : C(M, W)} {m k : ℕ} {S : Fin k ⊕ Fin k → Set W} (hi : IsH1Bordism i)
    (B : Module.Basis (Fin k ⊕ Fin k) ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of W)))
    (hS : ∀ s, IsFramedDerivedSurface (surfaceDepth m s) (S s))
    (hB : ∀ s, IsSurfaceClass (S s) (B s)) (hm : MeetInPairs S) : IsSolution m i :=
  .of_surfaces hi B hS hB hm

/-- **The second homology** of a solution is freely generated by a Lagrangian and its duals, and the
intersection form on it is hyperbolic. -/
theorem exists_hyperbolicBasis {M W : Type} [TopologicalSpace M] [TopologicalSpace W] {i : C(M, W)}
    {m : ℕ} (h : IsSolution m i) (o : TopManifold.Orientation (2 + 2) W) :
    ∃ (k : ℕ) (B : Module.Basis (Fin k ⊕ Fin k) ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of W))),
      (∀ i j, MixedLemmas.IsIntersectionNumber o (B (.inl i)) (B (.inl j)) 0) ∧
      (∀ i j, MixedLemmas.IsIntersectionNumber o (B (.inr i)) (B (.inr j)) 0) ∧
      ∀ i j, MixedLemmas.IsIntersectionNumber o (B (.inl i)) (B (.inr j)) (if i = j then 1 else 0) :=
  LagrangianSanity.exists_hyperbolicBasis h.2 o

/-- **Level one half.**  For a zero surgery the `(0.5)`-solutions are the `H₁`-bordisms with a
Lagrangian in the infinite cyclic covering. -/
theorem isHalfSolution_iff {M W : Type} [TopologicalSpace M] [ConnectedSpace M] [TopologicalSpace W]
    {i : C(M, W)} :
    MixedLemmas.IsHalfSolution i ↔ IsSolution 1 i ∧ Nonempty (integralH1 W ≃+ ℤ) :=
  LagrangianSanity.isHalfSolution_iff

/-- A knot is `(0.5)`-solvable exactly if its zero surgery has a solution whose Lagrangian lives in
the infinite cyclic covering. -/
theorem isHalfSolvable_iff {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} :
    MixedLemmas.IsHalfSolvable K ↔ IsSolvable 1 K := by
  constructor
  · rintro ⟨T, M, _, W, _, i, hT, hM, h⟩
    have := hM.pathConnectedSpace_of_sphere
    exact ⟨T, M, _, W, _, i, hT, hM, (isHalfSolution_iff.1 h).1⟩
  · rintro ⟨T, M, _, W, _, i, hT, hM, h⟩
    have := hM.pathConnectedSpace_of_sphere
    obtain ⟨e⟩ := hM.nonempty_homologyOne_addEquiv_int hT
    exact ⟨T, M, _, W, _, i, hT, hM, isHalfSolution_iff.2 ⟨h,
      ⟨(LinearEquiv.ofBijective (integralH1.map i) h.isH1Bordism.2.2.2.2).toAddEquiv.symm.trans
        e⟩⟩⟩

/-- A `(0)`-solution may be no `(0.5)`-solution: there the Lagrangian has to lift to the covering of
the commutator subgroup. -/
theorem exists_isSolution_zero_not_one :
    ∃ (M W : Type) (_ : TopologicalSpace M) (_ : TopologicalSpace W) (i : C(M, W)),
      IsSolution 0 i ∧ ¬ IsSolution 1 i := by
  obtain ⟨M, W, _, _, i, hi, -, h0, h1⟩ := LagrangianSanity.exists_not_hasLagrangianWithDuals_one
  exact ⟨M, W, _, _, i, ⟨hi, h0⟩, fun h => h1 h.2⟩

/-- The product `S¹ × D³`. -/
abbrev thickCircle : Type := Circle × closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The product `S¹ × S²`. -/
abbrev circleSphere : Type := Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The inclusion of the boundary. -/
def boundaryInclusion : C(circleSphere, thickCircle) where
  toFun q := (q.1, ⟨q.2, sphere_subset_closedBall q.2.2⟩)

/-- `S¹ × D³` is a solution of every level for `S¹ × S²`. -/
theorem isSolution_thickCircle (m : ℕ) : IsSolution m boundaryInclusion :=
  TopManifold.isSolution_circle_prod_closedBall m

/-- The unknot is solvable at every level. -/
theorem isSolvable_unknot (m : ℕ) : IsSolvable m Knot.unknot.toSphere :=
  Knot.isSolvable_unknot_toSphere m

/-- A knot solvable at some level is solvable at every lower one: `(n.5)` gives `(n)`, and `(n)`
gives `(n - 0.5)`. -/
theorem isSolvable_of_le {m n : ℕ} (hmn : m ≤ n)
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (h : IsSolvable n K) :
    IsSolvable m K := by
  induction hmn with
  | refl => exact h
  | step _ ih => exact ih h.of_succ

/-- A knot concordant to the unknot, that is a slice knot, is solvable at every level, integral
or half-integral. -/
theorem isSolvable_of_concordant_unknot
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : Concordant unknot.toSphere K) (n : ℕ) :
    IsSolvable (2 * n) K ∧ IsSolvable (2 * n + 1) K :=
  ⟨(isSolvable_unknot _).of_concordant h, (isSolvable_unknot _).of_concordant h⟩

/-- Each level is closed under concordant replacement and under inversion in the concordance
group, the reversed mirror image. -/
theorem isSolvable_inverse {m : ℕ} {k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {J : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : IsSolvable m k.toSphere) (hJ : Concordant k.mirror.reverse.toSphere J) :
    IsSolvable m J :=
  h.mirror_reverse.of_concordant hJ

/-- The left trefoil is not solvable at level `0.5`, nor at any higher level: it is not
algebraically slice. -/
theorem not_isSolvable_leftTrefoil {m : ℕ} (hm : 1 ≤ m) :
    ¬ IsSolvable m leftTrefoil.toSphere := fun h =>
  not_isAlgebraicallySlice_leftTrefoil
    (IsSolvable.isAlgebraicallySlice (n := 0) (isSolvable_of_le hm h))

/-- A solution is compact: the line times the closed 3-disc, say, is none. -/
theorem compactSpace_of_isSolution {m : ℕ} {M W : Type} [TopologicalSpace M] [TopologicalSpace W]
    {i : C(M, W)} (h : IsSolution m i) : CompactSpace W :=
  h.isH1Bordism.1.2.1

/-- A manifold that is not compact is no solution, whatever its boundary and homology. -/
theorem not_isSolution_of_not_compactSpace {m : ℕ} {M W : Type} [TopologicalSpace M]
    [TopologicalSpace W] (i : C(M, W)) (hW : ¬ CompactSpace W) : ¬ IsSolution m i :=
  fun h => hW (compactSpace_of_isSolution h)

/-- The line times the closed 3-disc is no solution. -/
theorem not_isSolution_line_prod_closedBall (m : ℕ) {M : Type} [TopologicalSpace M]
    (i : C(M, ℝ × closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)) : ¬ IsSolution m i := by
  refine not_isSolution_of_not_compactSpace i fun hc => ?_
  have hs : Function.Surjective
      (Prod.fst : ℝ × closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ) :=
    fun x => ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩
  exact not_compactSpace_iff.2 inferInstance (hs.compactSpace continuous_fst)

/-- A point is not the boundary of `S¹ × D³`, so no map of it exhibits a solution. -/
theorem not_isSolution_punit (m : ℕ) (i : C(PUnit.{1}, thickCircle)) : ¬ IsSolution m i := by
  intro h
  obtain ⟨-, -, -, hr, -⟩ := h.isH1Bordism
  rw [boundary_circle_prod_closedBall] at hr
  have h : ∀ u : Circle, ((u, ⟨EuclideanSpace.single 0 1, by simp⟩) : thickCircle) ∈
      Set.range i := fun u => by rw [hr]; simp
  obtain ⟨a, ha⟩ := h 1
  obtain ⟨b, hb⟩ := h (Circle.exp Real.pi)
  rw [Subsingleton.elim a b, hb] at ha
  exact absurd (congrArg Prod.fst ha) (by
    simp only [Circle.ext_iff, Circle.coe_exp, Complex.exp_pi_mul_I, Circle.coe_one]
    norm_num)

/-- A point is no 4-manifold with boundary, so it is no solution for the empty space, although its
boundary is empty and its first homology is that of the empty space. -/
theorem not_isSolution_point (m : ℕ) :
    ¬ IsSolution m (⟨Empty.elim, continuous_of_discreteTopology⟩ : C(Empty, PUnit.{1})) := by
  intro h
  obtain ⟨⟨⟨-, -, h⟩, -⟩, -⟩ := h.isH1Bordism
  have key : ∀ {H : Type} [TopologicalSpace H] (Φ : OpenPartialHomeomorph PUnit.{1} H),
      PUnit.unit ∈ Φ.source → IsOpen {Φ PUnit.unit} := fun {H} _ Φ hs => by
    have hT : Φ.target = {Φ PUnit.unit} := Set.Subset.antisymm
      (fun z hz => by
        rw [Set.mem_singleton_iff, ← Φ.right_inv hz, Subsingleton.elim (Φ.symm z) PUnit.unit])
      (Set.singleton_subset_iff.2 (Φ.map_source hs))
    exact hT ▸ Φ.open_target
  rcases h PUnit.unit with ⟨Φ, hs⟩ | ⟨_, Φ, hs, -⟩
  · exact not_isOpen_singleton (Φ PUnit.unit) (key Φ hs)
  · let γ : ℝ → EuclideanHalfSpace 4 := fun t =>
      ⟨(Φ PUnit.unit).1 + t • EuclideanSpace.single 1 1, by simpa using (Φ PUnit.unit).2⟩
    have hγ : Continuous γ := by fun_prop
    refine not_isOpen_singleton (0 : ℝ) ?_
    convert (key Φ hs).preimage hγ using 1
    ext t
    refine ⟨fun ht => Subtype.ext (by simp [γ, Set.mem_singleton_iff.1 ht]), fun ht => ?_⟩
    simpa [γ] using congrArg (fun z : EuclideanHalfSpace 4 => z.1 1) (Set.mem_singleton_iff.1 ht)

/-- Every zero surgery on a solvable knot bounds a solution, whose first homology is infinite
cyclic, as that of the surgery is.  A surgery along another framing would not do: its first
homology is finite. -/
theorem exists_isSolution_homology_int {m : ℕ}
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (h : IsSolvable m K)
    {T : Tube K} (hT : T.IsZeroFramed) {M : Type} [TopologicalSpace M]
    (hM : Manifold3.IsDehnSurgery T (fun _ => 0) (fun _ => 1) M) :
    ∃ (W : Type) (_ : TopologicalSpace W) (i : C(M, W)), IsSolution m i ∧
      Nonempty (integralH1 W ≃+ ℤ) := by
  obtain ⟨W, _, i, hi⟩ := h.exists_isSolution hT hM
  obtain ⟨e⟩ := hM.nonempty_homologyOne_addEquiv_int hT
  exact ⟨W, inferInstance, i, hi,
    ⟨(LinearEquiv.ofBijective (integralH1.map i) hi.isH1Bordism.2.2.2.2).toAddEquiv.symm.trans e⟩⟩

/-- The product `S² × S²`. -/
abbrev sphereProduct : Type :=
  sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The two factor spheres of `S² × S²` through `(v, v)`. -/
def factorSpheres (v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    Fin 1 ⊕ Fin 1 → Set sphereProduct :=
  Sum.elim (fun _ => Set.univ ×ˢ {v}) (fun _ => {v} ×ˢ Set.univ)

/-- The point where the factor spheres are taken. -/
def basePoint : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨basisZero 3, by simp [basisZero]⟩

/-- The base point is in its chart. -/
theorem basePoint_mem_source : basePoint ∈ (sphereChart 2).source := fun h => by
  have h0 := congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 0) h
  simp [basePoint, basisZero] at h0
  linarith

/-- The base point is the zero of its chart. -/
theorem sphereChart_eq_zero_iff {y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hy : y ∈ (sphereChart 2).source) : sphereChart 2 y = 0 ↔ y = basePoint := by
  have hne : (y : EuclideanSpace ℝ (Fin 3)) ≠ -basisZero 3 := hy
  refine ⟨fun h => ?_, ?_⟩
  · have h0 : ∀ j : Fin 2, (y : EuclideanSpace ℝ (Fin 3)) j.succ = 0 := fun j =>
      (sphereChart_apply_eq_zero_iff hne j).1 (by rw [h]; rfl)
    have hsq : ‖(y : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by
      rw [norm_eq_of_mem_sphere]; norm_num
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three,
      show (y : EuclideanSpace ℝ (Fin 3)) 1 = 0 from h0 0,
      show (y : EuclideanSpace ℝ (Fin 3)) 2 = 0 from h0 1] at hsq
    rcases (by simpa using hsq : (y : EuclideanSpace ℝ (Fin 3)) 0 = 1 ∨
        (y : EuclideanSpace ℝ (Fin 3)) 0 = -1) with h1 | h1
    · refine Subtype.ext (PiLp.ext fun i => ?_)
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [basePoint, basisZero, h1]
      · simp [basePoint, basisZero, h0 j]
    · refine absurd (PiLp.ext fun i => ?_) hne
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [basisZero, h1]
      · simp [basisZero, h0 j]
  · rintro rfl
    refine PiLp.ext fun j => ?_
    exact (sphereChart_apply_eq_zero_iff hne j).2 (by simp [basePoint, basisZero])

/-- The factor spheres meet transversely in one point. -/
theorem meetOnceTransversely_factorSpheres :
    MeetOnceTransversely (factorSpheres basePoint (.inl 0)) (factorSpheres basePoint (.inr 0)) := by
  let P : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 4) :=
    { toFun := fun q => !₂[q.1 0, q.1 1, q.2 0, q.2 1]
      invFun := fun y => (!₂[y 0, y 1], !₂[y 2, y 3])
      left_inv := fun q => Prod.ext (PiLp.ext fun i => by fin_cases i <;> rfl)
        (PiLp.ext fun i => by fin_cases i <;> rfl)
      right_inv := fun y => PiLp.ext fun i => by fin_cases i <;> rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let Φ : OpenPartialHomeomorph sphereProduct (EuclideanSpace ℝ (Fin 4)) :=
    ((sphereChart 2).prod (sphereChart 2)).transHomeomorph P
  have hb := basePoint_mem_source
  have hzero : ∀ y ∈ (sphereChart 2).source,
      y = basePoint ↔ sphereChart 2 y 0 = 0 ∧ sphereChart 2 y 1 = 0 := fun y hy => by
    rw [← sphereChart_eq_zero_iff hy]
    exact ⟨fun h => by simp [h], fun h => PiLp.ext fun i => by fin_cases i <;> simp [h.1, h.2]⟩
  refine ⟨(basePoint, basePoint), ?_, Φ, ⟨hb, hb⟩, ?_, ?_⟩
  · ext ⟨x, y⟩
    simp [factorSpheres, and_comm]
  · ext z
    constructor
    · rintro ⟨⟨x, y⟩, ⟨hs, -, hy⟩, rfl⟩
      exact ⟨Φ.map_source hs, ((hzero y hs.2).1 hy).1, ((hzero y hs.2).1 hy).2⟩
    · rintro ⟨ht, h2, h3⟩
      refine ⟨Φ.symm z, ⟨Φ.map_target ht, trivial, ?_⟩, Φ.right_inv ht⟩
      have hs := Φ.map_target ht
      rw [← Φ.right_inv ht] at h2 h3
      exact (hzero _ hs.2).2 ⟨h2, h3⟩
  · ext z
    constructor
    · rintro ⟨⟨x, y⟩, ⟨hs, hx, -⟩, rfl⟩
      exact ⟨Φ.map_source hs, ((hzero x hs.1).1 hx).1, ((hzero x hs.1).1 hx).2⟩
    · rintro ⟨ht, h0, h1⟩
      refine ⟨Φ.symm z, ⟨Φ.map_target ht, ?_, trivial⟩, Φ.right_inv ht⟩
      have hs := Φ.map_target ht
      rw [← Φ.right_inv ht] at h0 h1
      exact (hzero _ hs.1).2 ⟨h0, h1⟩

/-- The factor spheres in two disjoint copies of `S² × S²`. -/
def doubleSpheres : Bool ⊕ Bool → Set (sphereProduct ⊕ sphereProduct) :=
  Sum.elim
    (fun b => cond b Sum.inl Sum.inr '' factorSpheres basePoint (.inl 0))
    (fun b => cond b Sum.inl Sum.inr '' factorSpheres basePoint (.inr 0))

/-- Two pairs: the factor spheres of two copies meet in pairs, in two different charts. -/
theorem meetInPairs_doubleSpheres : MeetInPairs doubleSpheres := by
  refine ⟨fun b => ?_, fun s t hst hsw => ?_⟩
  · have h : ∀ f : C(sphereProduct, sphereProduct ⊕ sphereProduct), Topology.IsOpenEmbedding f →
        MeetOnceTransversely (f '' factorSpheres basePoint (.inl 0))
          (f '' factorSpheres basePoint (.inr 0)) := fun f hf =>
      meetOnceTransversely_factorSpheres.image f isOpen_univ (Set.subset_univ _)
        (Set.subset_univ _) (hf.comp isOpen_univ.isOpenEmbedding_subtypeVal)
    cases b
    exacts [h ⟨Sum.inr, continuous_inr⟩ Topology.IsOpenEmbedding.inr,
      h ⟨Sum.inl, continuous_inl⟩ Topology.IsOpenEmbedding.inl]
  · rcases s with (_ | _) | (_ | _) <;> rcases t with (_ | _) | (_ | _) <;>
      simp [doubleSpheres, Set.disjoint_left] at hst hsw ⊢

/-- With the duals of the two copies exchanged they do not: the first surface misses its new
partner. -/
theorem not_meetInPairs_doubleSpheres_exchanged :
    ¬ MeetInPairs (doubleSpheres ∘ Sum.map id not) := fun h => by
  obtain ⟨p, hp, -⟩ := h.1 true
  have hmem : p ∈ ({p} : Set _) := rfl
  rw [← hp] at hmem
  simp [doubleSpheres] at hmem
  grind

/-- Each factor sphere is a framed surface with loops as deep as wanted, `S² × S²` being simply
connected. -/
theorem isFramedDerivedSurface_factorSpheres (n : ℕ) (s : Fin 1 ⊕ Fin 1) :
    IsFramedDerivedSurface n (factorSpheres basePoint s) := by
  have : SimplyConnectedSpace sphereProduct := TopManifold.SphereProduct.simplyConnectedSpace
  rw [IsFramedDerivedSurface, IsFramedSurface, ← and_assoc]
  refine ⟨?_, fun x => ?_⟩
  swap
  · rintro _ ⟨p, rfl⟩
    rw [Subsingleton.elim (FundamentalGroup.map _ x p) 1]
    exact one_mem _
  let j : C(EuclideanSpace ℝ (Fin 2), sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ⟨(sphereChart 2).symm, by
      rw [← continuousOn_univ, ← sphereChart_target (n := 2)]
      exact (sphereChart 2).symm.continuousOn⟩
  have hj : Topology.IsOpenEmbedding j :=
    (sphereChart 2).symm.isOpenEmbedding sphereChart_target
  have hb := basePoint_mem_source
  have hj0 : j 0 = basePoint := by
    change (sphereChart 2).symm 0 = basePoint
    rw [← (sphereChart_eq_zero_iff hb).2 rfl, (sphereChart 2).left_inv hb]
  rcases s with s | s
  · let e : factorSpheres basePoint (Sum.inl s) ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      (Homeomorph.Set.prod _ _).trans (((Homeomorph.Set.univ _).prodCongr
        (Homeomorph.homeomorphOfUnique _ PUnit.{1})).trans (Homeomorph.prodPUnit _))
    refine ⟨⟨0, (Surface.BasicSanity.isOfType_congr e 0 0 0).2 Surface.BasicSanity.isOfType_sphere⟩,
      fun q => (e q.1, j q.2), ?_, fun q => Prod.ext rfl (hj0.trans q.2.2.symm)⟩
    exact e.isOpenEmbedding.prodMap hj
  · let e : factorSpheres basePoint (Sum.inr s) ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      (Homeomorph.Set.prod _ _).trans (((Homeomorph.homeomorphOfUnique _ PUnit.{1}).prodCongr
        (Homeomorph.Set.univ _)).trans (Homeomorph.punitProd _))
    refine ⟨⟨0, (Surface.BasicSanity.isOfType_congr e 0 0 0).2 Surface.BasicSanity.isOfType_sphere⟩,
      fun q => (j q.2, e q.1), ?_, fun q => Prod.ext (hj0.trans q.2.1.symm) rfl⟩
    exact (Homeomorph.prodComm _ _).isOpenEmbedding.comp (e.isOpenEmbedding.prodMap hj)

/-- `S² × S²` is a solution of every level for the empty space, with one hyperbolic pair of
surfaces. -/
theorem isSolution_sphereProduct (m : ℕ) :
    IsSolution m (⟨Empty.elim, continuous_of_discreteTopology⟩ : C(Empty, sphereProduct)) := by
  obtain ⟨b, hl, hr⟩ := SingularHomology.SphereProduct.exists_basis basePoint
  refine isSolution_of_meetInPairs (S := factorSpheres basePoint)
    (LagrangianSanity.isH1Bordism_sphereSquare _) b
    (fun s => isFramedDerivedSurface_factorSpheres _ s) ?_ ⟨?_, ?_⟩
  · rintro (s | s) <;> rw [Subsingleton.elim s 0]
    exacts [hl, hr]
  · intro i
    rw [Subsingleton.elim i 0]
    exact meetOnceTransversely_factorSpheres
  · rintro (s | s) (t | t) h h' <;> simp [Subsingleton.elim s t] at h h'

/-- The second homology of `S² × S²` is not zero, so a solution with surfaces is possible. -/
theorem exists_isSolution_nontrivial_homologyTwo (m : ℕ) :
    ∃ (W : Type) (_ : TopologicalSpace W) (i : C(Empty, W)), IsSolution m i ∧
      Nontrivial (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of W)) :=
  ⟨sphereProduct, inferInstance, _, isSolution_sphereProduct m,
    SingularHomology.SphereProduct.nontrivial_homology_two⟩

/-- `S¹ × S³` is spin, closed and without second homology, but no solution for the empty space:
its first homology is not that of the empty space. -/
theorem not_isSolution_circleThreeSphere (m : ℕ) :
    ¬ IsSolution m
      (⟨Empty.elim, continuous_of_discreteTopology⟩ : C(Empty, CircleThreeSphere)) :=
  fun h => LagrangianSanity.not_isH1Bordism_circleThreeSphere _ h.isH1Bordism

/-- A solution is bounded by `M`: the identity of the closed manifold `S¹ × S³` exhibits it as no
solution for itself, although it is an isomorphism on first homology and there is no second
homology. -/
theorem not_isSolution_id_circleThreeSphere (m : ℕ) :
    ¬ IsSolution m (ContinuousMap.id CircleThreeSphere) :=
  fun h => LagrangianSanity.not_isH1Bordism_id h.isH1Bordism

/-- No space has an open collar as a solution: the product `M × [0, 1)` has the boundary `M × {0}`
and the homology of `M`, but it is not compact. -/
theorem not_isSolution_collar (m : ℕ) {M : Type} [TopologicalSpace M] [Nonempty M] :
    ¬ IsSolution m (⟨fun x => (x, ⟨0, le_rfl, one_pos⟩), by fun_prop⟩ :
      C(M, M × Set.Ico (0 : ℝ) 1)) := fun h => by
  have := compactSpace_of_isSolution h
  have hc : CompactSpace (Set.Ico (0 : ℝ) 1) :=
    (Prod.snd_surjective (α := M) (β := Set.Ico (0 : ℝ) 1)).compactSpace continuous_snd
  have hs := (isCompact_iff_compactSpace.2 hc).isClosed.closure_eq
  rw [closure_Ico zero_ne_one] at hs
  exact absurd (hs.le (Set.right_mem_Icc.2 zero_le_one)).2 (lt_irrefl _)

/-- A solution is connected: two copies of `S² × S²` together are none for the empty space. -/
theorem not_isSolution_two_sphereProducts (m : ℕ)
    (i : C(Empty, sphereProduct ⊕ sphereProduct)) : ¬ IsSolution m i :=
  fun h => LagrangianSanity.not_isH1Bordism_two_sphereSquares i h.isH1Bordism

/-- `S² × D²`, a spin manifold with boundary `S² × S¹`, is no solution for it: the circle dies
in the first homology. -/
theorem not_isSolution_sphereDisc (m : ℕ)
    (i : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle, SphereDisc)) :
    ¬ IsSolution m i :=
  fun h => LagrangianSanity.not_isH1Bordism_sphereDisc i h.isH1Bordism

/-- The plumbing of `T² × D²` and `D² × S²` is a `(0)`- and a `(0.5)`-solution for its boundary. -/
theorem isSolution_plumbing {m : ℕ} (hm : m ≤ 1) : IsSolution m Plumbing.boundaryMap :=
  ⟨Plumbing.isH1Bordism, by
    rw [show m / 2 = 0 by omega]
    exact Plumbing.hasLagrangianWithDuals _⟩

/-- It is a `(0.5)`-solution: there the depth of the Lagrangian alone is one. -/
theorem isSolution_plumbing_half : IsSolution 1 Plumbing.boundaryMap :=
  isSolution_plumbing le_rfl

/-- It is no `(1)`-solution, nor one of any higher level: its second homology has no `(1)`-duals, as
the torus does not lift to the covering of the commutator subgroup. -/
theorem not_isSolution_plumbing {m : ℕ} (hm : 2 ≤ m) : ¬ IsSolution m Plumbing.boundaryMap :=
  fun h => Plumbing.not_hasLagrangianWithDuals (by omega) h.2

end Knot.SolvableSanity

namespace Supplements.SolvableSanity

open scoped Manifold
open Knot Metric SingularHomology TopManifold

/-- **The levels `0.5` and `1` differ** for solutions: the duals of a `(1)`-solution have to lift to
the covering of the commutator subgroup, too. -/
theorem exists_isSolution_one_not_two :
    ∃ (M W : Type) (_ : TopologicalSpace M) (_ : TopologicalSpace W) (i : C(M, W)),
      IsSolution 1 i ∧ ¬ IsSolution 2 i :=
  ⟨_, _, _, _, _, Knot.SolvableSanity.isSolution_plumbing_half,
    Knot.SolvableSanity.not_isSolution_plumbing le_rfl⟩

/-- **A knotted example.**  Some knot is solvable at every level and is not the unknot: it bounds a
slice disc. -/
theorem exists_isSolvable_not_isotopic_unknot :
    ∃ K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      (∀ m, IsSolvable m K) ∧ ¬ K.IsotopicB unknot.toSphere := by
  obtain ⟨K, S, hK, hS, -⟩ := exists_small_foldedTrefoil
  exact ⟨K.toSphere, Checks.AlgebraicallySlice.isSolvable_of_isSlice
    (isSlice_iff_exists_isSliceSurface.2 ⟨S, hS⟩), hK⟩

/-- **Level zero.**  Some `(0)`-solvable knot is not algebraically slice, which `(0.5)`-solvable
knots are. -/
theorem exists_isSolvable_zero_not_isAlgebraicallySlice :
    ∃ K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      IsSolvable 0 K ∧ ¬ IsAlgebraicallySlice K := by
  obtain ⟨K, T, W, _, i, hK, hT, hi, -⟩ :=
    MixedLemmas.HalfSolvable.exists_isSolution_zero_not_isAlgebraicallySlice
  exact ⟨K, ⟨T, _, inferInstance, W, _, i, hT, T.isDehnSurgery_zeroSurgerySpace, hi⟩, hK⟩

/-- **The first two levels differ.**  Some `(0)`-solvable knot is not `(0.5)`-solvable. -/
theorem exists_isSolvable_zero_not_one :
    ∃ K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      IsSolvable 0 K ∧ ¬ IsSolvable 1 K :=
  exists_isSolvable_zero_not_isAlgebraicallySlice.imp fun _ h =>
    ⟨h.1, fun h1 => h.2 (IsSolvable.isAlgebraicallySlice (n := 0) h1)⟩

/-- **Second homology is needed.**  Some `(0)`-solvable knot has no `(0)`-solution without second
homology: that would be a solution of every level. -/
theorem exists_isSolvable_zero_forall_nontrivial :
    ∃ K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1, IsSolvable 0 K ∧
      ∀ (T : Tube K) (M : Type) [TopologicalSpace M] (W : Type) [TopologicalSpace W] (i : C(M, W)),
        T.IsZeroFramed → Manifold3.IsDehnSurgery T (fun _ => 0) (fun _ => 1) M →
          IsSolution 0 i → Nontrivial (integralH2 W) := by
  obtain ⟨K, h0, h1⟩ := exists_isSolvable_zero_not_one
  refine ⟨K, h0, fun T M _ W _ i hT hM hi => not_subsingleton_iff_nontrivial.1 fun _ => ?_⟩
  exact h1 ⟨T, M, _, W, _, i, hT, hM, hi.isH1Bordism.isSolution 1⟩

end Supplements.SolvableSanity

end
