import Canon.Bordism.Higher.ColouredPoint
import Canon.Bordism.Higher.ColouredBoundary.Sanity
import Canon.HigherCat.DwyerKan.Sanity
import Canon.HigherCat.DwyerKan.Witnesses.SegalEquivalentObj
import Canon.HigherCat.GammaComplete.Sanity
import Canon.HigherCat.MonoidalFun.Sanity
import Canon.Lemmas.Bordism.Higher.ConstFunctor
import Canon.Lemmas.Bordism.Higher.ConstFunctorSpace
import Canon.Lemmas.Bordism.Higher.TiltedLine
import Canon.Lemmas.Checks.HigherBord.BoundaryArrow
import Canon.Lemmas.HigherCat.ArrowVertex
import Canon.Lemmas.HigherCat.ConstDiscreteHom
import Canon.Lemmas.HigherCat.DiscreteHom
import Canon.Lemmas.HigherCat.GammaMonoid
import Canon.Lemmas.HigherCat.GroupNerveArrows
import Canon.Lemmas.HigherCat.UnitCell

/-!
# Tests for the interval with one coloured end

* The interval with one coloured end has the intervals `[0, 1/4] ≤ [3/4, 1]` in the direction
  `0` and `[0, 1]` in the others, and its manifold is the part `1/2 ≤ t_0` of the cube, pushed to
  the height `v = t_0 - 1/2` in `ℝ^∞`.
* It is an arrow from the empty manifold to the point: its face over the first interval is
  empty, and its face over the second is a whole cube with empty coloured boundary, on which the
  `i`-th coordinate vector goes to the `i`-th vector of the frame.
* Its coloured boundary is the slice `t_0 = 1/2`, which is not empty; there the first vector of
  the frame points into the bordism and the others are tangent to the coloured boundary.  It is
  not in the image of the inclusion of the bordisms with empty coloured boundary.
* The point of the base and the frame are recovered from it.
* In dimension one, for the standard frame, it is the upper half of the framed line
  `v = t - 1/2`.
* Every theory has a boundary condition at every frame.  It runs, up to paths, from a unit object to
  the value at the point of the theory restricted to the bordisms with empty coloured boundary, and
  with values in a Segal space it is unique up to equivalence with both ends held fixed.
* The tautological theory, the identity functor, takes the interval with one coloured end to
  itself, so that its boundary condition is that interval, as an arrow from the empty manifold to
  the point.  A natural transformation takes the boundary condition to the image of that arrow.
* The boundary condition of a theory given by a natural transformation starts at a unit object, and
  for every target, in particular for a symmetric monoidal complete one, the trivial theory has the
  identity of the unit as its boundary condition.
* The constant theory at an object has the identity arrow of that object as its boundary condition,
  and the identity arrow of no other object, also when the two are joined by a path.  In the nerve
  of the group with two elements it does not have the loop of the generator as its boundary
  condition, although this loop lies over the same point: the boundary condition is more than its
  two end points, and more than the point of the space of arrows without its paths.
-/

namespace HigherBord.ColouredPointSanity

open CategoryTheory Opposite Bundle Simplicial HigherCat

variable {n : ℕ} {X : Type} [TopologicalSpace X] {E : X → Type}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin (n + 1))) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin (n + 1))) E]
  [VectorBundle ℝ (EuclideanSpace ℝ (Fin (n + 1))) E]
variable (x : X) (b : OrthonormalBasis (Fin (n + 1)) ℝ (E x))

/-- In the direction `0` the interval with one coloured end has the two intervals `[0, 1/4]` and
`[3/4, 1]`. -/
theorem intervals_zero :
    (PBordStrBdryGamma.colouredPoint x b).1.1 0 = cupIntervals := rfl

/-- In every other direction it has the one interval `[0, 1]`. -/
theorem intervals_succ (i : Fin n) :
    (PBordStrBdryGamma.colouredPoint x b).1.1 i.succ = IntSimplex.unitFamily 0 0 := rfl

/-- The triples of the interval with one coloured end: a point of the cube with `1/2 ≤ t_0`, at
the height `v = t_0 - 1/2`, a vector `u` of `ℝ^(n+1)`, lifted with `v`-component `u_0`, and the
combination of the frame with the coefficients `u`. -/
theorem mem_iff
    (z : GraphInf (EuclideanSpace ℝ (Fin (n + 1))) E (n + 1) 0) :
    z ∈ (PBordStrBdryGamma.colouredPoint x b).1.2 0 ↔
      ∃ (y : Total 1 (n + 1) 0) (u : Fin (n + 1) → ℝ),
        (∀ i, 0 < y.2.1 i ∧ y.2.1 i < 1) ∧ y.1 0 = y.2.1 0 - 1 / 2 ∧ 1 / 2 ≤ y.2.1 0 ∧
        z = ((y.toInf, (extendZero 1 (fun _ => u 0), u)), ⟨x, ∑ i, u i • b i⟩) := by
  have hbox : ∀ y : Total 1 (n + 1) 0,
      y.2 ∈ boxFamily (PBordStrBdryGamma.colouredPoint x b).1.1 ↔
        ∀ i, 0 < y.2.1 i ∧ y.2.1 i < 1 := by
    intro y
    refine forall_congr' fun i => ?_
    cases i using Fin.cases with
    | zero => exact Iff.rfl
    | succ j => exact Iff.rfl
  constructor
  · rintro ⟨⟨q, rfl⟩, hhalf⟩
    have hu : q.1.2.1 0 = q.1.2.2 0 := (mem_verticalSpace_graphBox _ _ _ q.2.1 _).1 q.2.2
    have hv : q.1.1.1 0 = q.1.1.2.1 0 - 1 / 2 := q.2.1.2
    have hpos : 0 ≤ extendZero 1 q.1.1.1 0 := hhalf
    rw [extendZero_one_zero] at hpos
    refine ⟨q.1.1, q.1.2.2, (hbox _).1 q.2.1.1, hv, by linarith, ?_⟩
    refine Prod.ext (Prod.ext rfl (Prod.ext ?_ rfl)) ?_
    · show extendZero 1 q.1.2.1 = extendZero 1 (fun _ => q.1.2.2 0)
      congr 1
      funext i
      rw [Fin.fin_one_eq_zero i]
      exact hu
    · exact congrArg (TotalSpace.mk x) (b.sum_repr_symm (WithLp.toLp 2 q.1.2.2)).symm
  · rintro ⟨y, u, hy, hv, hhalf, rfl⟩
    refine ⟨⟨⟨(y, (fun _ => u 0, u)), ⟨(hbox y).2 hy, hv⟩,
      (mem_verticalSpace_graphBox _ _ _ ⟨(hbox y).2 hy, hv⟩ _).2 rfl⟩, ?_⟩, ?_⟩
    · exact Prod.ext rfl (congrArg (TotalSpace.mk x) (b.sum_repr_symm (WithLp.toLp 2 u)).symm)
    · show 0 ≤ extendZero 1 y.1 0
      rw [extendZero_one_zero]
      linarith

/-- The manifold of the interval with one coloured end is the upper half of the cube, at the
heights `v = t_0 - 1/2`. -/
theorem support_eq :
    GraphInf.support (EuclideanSpace ℝ (Fin (n + 1))) E
        ((PBordStrBdryGamma.colouredPoint x b).1.2 0) =
      (Total.toInf : Total 1 (n + 1) 0 → _) '' {y | (∀ i, 0 < y.2.1 i ∧ y.2.1 i < 1) ∧
        y.1 0 = y.2.1 0 - 1 / 2 ∧ 1 / 2 ≤ y.2.1 0} := by
  ext p
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨y, u, h1, h2, h3, rfl⟩ := (mem_iff x b z).1 hz
    exact ⟨y, ⟨h1, h2, h3⟩, rfl⟩
  · rintro ⟨y, ⟨h1, h2, h3⟩, rfl⟩
    exact ⟨_, (mem_iff x b _).2 ⟨y, 0, h1, h2, h3, rfl⟩, rfl⟩

/-! ### The source and the target -/

/-- The source of the interval with one coloured end is the empty manifold: its face over the
first interval has an empty graph. -/
theorem source_eq_empty :
    ((((NUpleSimplicialSpace.curry
        ((PBordStrBdryGamma (EuclideanSpace ℝ (Fin (n + 1))) E (n + 1) (n + 1)).obj
          (1 : ℕ))).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op (zeroIndex n))).app (op ⦋0⦌)
      (PBordStrBdryGamma.colouredPoint x b)).1.2 0 = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun z hz => ?_
  obtain ⟨hz1, hz2⟩ := hz
  obtain ⟨y, u, -, -, h3, rfl⟩ := (mem_iff x b z).1 hz1
  have h : y.2.1 0 < 1 / 4 := (hz2 0).2
  linarith

/-- The target of the interval with one coloured end is the point: its face over the second
interval is the whole cube over that interval, moved off the hyperplane, so with empty coloured
boundary. -/
theorem target_support :
    GraphInf.support (EuclideanSpace ℝ (Fin (n + 1))) E
        (((((NUpleSimplicialSpace.curry
          ((PBordStrBdryGamma (EuclideanSpace ℝ (Fin (n + 1))) E (n + 1) (n + 1)).obj
            (1 : ℕ))).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app
              (op (zeroIndex n))).app (op ⦋0⦌)
          (PBordStrBdryGamma.colouredPoint x b)).1.2 0) =
      (Total.toInf : Total 1 (n + 1) 0 → _) '' {y | (∀ i, 0 < y.2.1 i ∧ y.2.1 i < 1) ∧
        3 / 4 < y.2.1 0 ∧ y.1 0 = y.2.1 0 - 1 / 2} := by
  ext p
  constructor
  · rintro ⟨z, ⟨hz1, hz2⟩, rfl⟩
    obtain ⟨y, u, h1, h2, -, rfl⟩ := (mem_iff x b z).1 hz1
    exact ⟨y, ⟨h1, (hz2 0).1, h2⟩, rfl⟩
  · rintro ⟨y, ⟨h1, h2, h3⟩, rfl⟩
    refine ⟨_, ⟨(mem_iff x b _).2 ⟨y, 0, h1, h3, by linarith, rfl⟩, ?_⟩, rfl⟩
    intro i
    cases i using Fin.cases with
    | zero => exact ⟨h2, (h1 0).2⟩
    | succ j => exact h1 j.succ

/-- The target has empty coloured boundary. -/
theorem target_colouredBoundary :
    StableBdryTuple.colouredBoundary
      ((((NUpleSimplicialSpace.curry
          ((PBordStrBdryGamma (EuclideanSpace ℝ (Fin (n + 1))) E (n + 1) (n + 1)).obj
            (1 : ℕ))).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app
              (op (zeroIndex n))).app (op ⦋0⦌)
        (PBordStrBdryGamma.colouredPoint x b)) 0 = ∅ := by
  refine Set.eq_empty_of_forall_notMem ?_
  rintro z ⟨⟨hz1, hz2⟩, h0⟩
  obtain ⟨y, u, -, h2, -, rfl⟩ := (mem_iff x b z).1 hz1
  have h : 3 / 4 < y.2.1 0 := (hz2 0).1
  have h0' : y.1 0 = 0 := (extendZero_one_zero y.1).symm.trans h0
  linarith

/-- The structure of the target is that of the frame: at every point of the target the tangent
vector over the `i`-th coordinate vector goes to the `i`-th vector of the basis. -/
theorem target_frame (i : Fin (n + 1)) (y : Total 1 (n + 1) 0)
    (h1 : ∀ i, 0 < y.2.1 i ∧ y.2.1 i < 1) (h2 : 3 / 4 < y.2.1 0)
    (h3 : y.1 0 = y.2.1 0 - 1 / 2) :
    ∃ z ∈ ((((NUpleSimplicialSpace.curry
          ((PBordStrBdryGamma (EuclideanSpace ℝ (Fin (n + 1))) E (n + 1) (n + 1)).obj
            (1 : ℕ))).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app
              (op (zeroIndex n))).app (op ⦋0⦌)
        (PBordStrBdryGamma.colouredPoint x b)).1.2 0,
      z.1.1 = y.toInf ∧ z.1.2.2 = Pi.single i 1 ∧ z.2 = ⟨x, b i⟩ := by
  refine ⟨_, ⟨(mem_iff x b _).2 ⟨y, Pi.single i 1, h1, h3, by linarith, rfl⟩, ?_⟩, rfl, rfl,
    congrArg (TotalSpace.mk x) ?_⟩
  · intro j
    cases j using Fin.cases with
    | zero => exact ⟨h2, (h1 0).2⟩
    | succ j => exact h1 j.succ
  · simp [Pi.single_apply]

/-! ### The coloured boundary -/

/-- The coloured boundary is the slice `t_0 = 1/2` of the cube, in the hyperplane. -/
theorem colouredBoundary_support :
    GraphInf.support (EuclideanSpace ℝ (Fin (n + 1))) E
        (StableBdryTuple.colouredBoundary (PBordStrBdryGamma.colouredPoint x b) 0) =
      (Total.toInf : Total 1 (n + 1) 0 → _) '' {y | (∀ i, 0 < y.2.1 i ∧ y.2.1 i < 1) ∧
        y.2.1 0 = 1 / 2 ∧ y.1 0 = 0} := by
  ext p
  constructor
  · rintro ⟨z, ⟨hz, h0⟩, rfl⟩
    obtain ⟨y, u, h1, h2, -, rfl⟩ := (mem_iff x b z).1 hz
    have h0' : y.1 0 = 0 := (extendZero_one_zero y.1).symm.trans h0
    exact ⟨y, ⟨h1, by linarith, h0'⟩, rfl⟩
  · rintro ⟨y, ⟨h1, h2, h3⟩, rfl⟩
    exact ⟨_, ⟨(mem_iff x b _).2 ⟨y, 0, h1, by linarith, h2.ge, rfl⟩,
      (extendZero_one_zero y.1).trans h3⟩, rfl⟩

/-- At the coloured boundary the first vector of the frame points into the bordism: the
tangent vector that goes to it has first coordinate `1` in `ℝ^∞`. -/
theorem exists_inward :
    ∃ z ∈ StableBdryTuple.colouredBoundary (PBordStrBdryGamma.colouredPoint x b) 0,
      z.1.2.1 0 = 1 ∧ z.2 = ⟨x, b 0⟩ := by
  let y : Total 1 (n + 1) 0 := (fun _ => 0, fun _ => 1 / 2, ExtSimplex.vertex 0)
  have hy : ∀ i, 0 < y.2.1 i ∧ y.2.1 i < 1 := fun i => ⟨by norm_num [y], by norm_num [y]⟩
  refine ⟨_, ⟨(mem_iff x b _).2 ⟨y, Pi.single 0 1, hy, by norm_num [y], le_rfl, rfl⟩,
    extendZero_one_zero y.1⟩, ?_, congrArg (TotalSpace.mk x) ?_⟩
  · show extendZero 1 (fun _ => (Pi.single (0 : Fin (n + 1)) (1 : ℝ) : Fin (n + 1) → ℝ) 0) 0 = 1
    rw [extendZero_one_zero, Pi.single_eq_same]
  · simp [Pi.single_apply]

/-- The other vectors of the frame are tangent to the coloured boundary: a tangent vector that
goes to one of them has first coordinate `0` in `ℝ^∞`. -/
theorem tangent_of_frame_succ (i : Fin n)
    {z : GraphInf (EuclideanSpace ℝ (Fin (n + 1))) E (n + 1) 0}
    (hz : z ∈ (PBordStrBdryGamma.colouredPoint x b).1.2 0) (hv : z.2 = ⟨x, b i.succ⟩) :
    z.1.2.1 0 = 0 := by
  obtain ⟨y, u, -, -, -, rfl⟩ := (mem_iff x b z).1 hz
  have h : (∑ j, u j • b j) = b i.succ := TotalSpace.mk_inj.1 hv
  rw [b.sum_repr_symm (WithLp.toLp 2 u)] at h
  have h1 := congrArg (fun e => b.repr e 0) h
  simp [(Fin.succ_ne_zero i).symm] at h1
  exact (extendZero_one_zero (fun _ => u 0)).trans h1

/-- **Non-example.**  The interval with one coloured end is not a bordism with empty coloured
boundary: it is not in the image of the inclusion. -/
theorem inclusion_ne
    (q : (((PBordStrGamma (EuclideanSpace ℝ (Fin (n + 1))) E (n + 1) (n + 1)).obj (1 : ℕ)).obj
      (op ((consFunctor n).obj (⦋1⦌, zeroIndex n)))) _⦋0⦌) :
    (((PBordStrBdryGamma.inclusion (EuclideanSpace ℝ (Fin (n + 1))) E (n + 1) (n + 1)).app
      (1 : ℕ)).app (op ((consFunctor n).obj (⦋1⦌, zeroIndex n)))).app (op ⦋0⦌) q ≠
      PBordStrBdryGamma.colouredPoint x b := by
  intro h
  obtain ⟨z, hz, -⟩ := exists_inward x b
  rw [← h, ColouredBoundarySanity.colouredBoundary_inclusion] at hz
  exact hz

/-! ### The structure -/

/-- The frame is recovered from the interval with one coloured end. -/
theorem injective :
    Function.Injective fun b : OrthonormalBasis (Fin (n + 1)) ℝ (E x) =>
      PBordStrBdryGamma.colouredPoint x b := by
  intro b c h
  refine DFunLike.ext b c fun i => ?_
  let y : Total 1 (n + 1) 0 := (fun _ => 1 / 4, fun _ => 3 / 4, ExtSimplex.vertex 0)
  have hy : ∀ i, 0 < y.2.1 i ∧ y.2.1 i < 1 := fun i => ⟨by norm_num [y], by norm_num [y]⟩
  have hmem := (mem_iff x b _).2
    ⟨y, Pi.single i 1, hy, by norm_num [y], by norm_num [y], rfl⟩
  rw [show (PBordStrBdryGamma.colouredPoint x b) = PBordStrBdryGamma.colouredPoint x c from h]
    at hmem
  obtain ⟨y', u, -, -, -, he⟩ := (mem_iff x c _).1 hmem
  have hu : Pi.single i (1 : ℝ) = u := congrArg (fun z => z.1.2.2) he
  have h2 : (TotalSpace.mk x (∑ j, (Pi.single i 1 : Fin (n + 1) → ℝ) j • b j) :
      TotalSpace (EuclideanSpace ℝ (Fin (n + 1))) E) = TotalSpace.mk x (∑ j, u j • c j) :=
    congrArg (fun z : GraphInf (EuclideanSpace ℝ (Fin (n + 1))) E (n + 1) 0 => z.2) he
  have hv := TotalSpace.mk_inj.1 h2
  rw [← hu] at hv
  simpa [Pi.single_apply] using hv

/-- The point of the base is recovered from the interval with one coloured end. -/
theorem proj_injective {x' : X} {b' : OrthonormalBasis (Fin (n + 1)) ℝ (E x')}
    (h : PBordStrBdryGamma.colouredPoint x b = PBordStrBdryGamma.colouredPoint x' b') :
    x = x' := by
  obtain ⟨z, hz, -, hv⟩ := exists_inward x b
  rw [h] at hz
  obtain ⟨y, u, -, -, -, rfl⟩ := (mem_iff x' b' z).1 hz.1
  exact (congrArg TotalSpace.proj hv).symm

/-- In dimension one, for the standard frame, the interval with one coloured end is the upper
half of the framed line `v = t - 1/2`. -/
theorem eq_half_tilted :
    (PBordStrBdryGamma.colouredPoint (E := Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1)))
        PUnit.unit (EuclideanSpace.basisFun (Fin 1) ℝ)).1.2 0 =
      (PBordStrGamma.tilted (1 / 2)).1.2 0 ∩ {z | 0 ≤ z.1.1.1 0} := by
  ext z
  rw [mem_iff]
  constructor
  · rintro ⟨y, u, h1, h2, h3, rfl⟩
    refine ⟨(StrSimplex.mem_graphInf_tilted _ _).2
      ⟨y, (fun _ => u 0, u), ⟨h2, h1 0⟩, rfl, Prod.ext rfl (congrArg (TotalSpace.mk _) ?_)⟩, ?_⟩
    · ext i
      rw [Fin.fin_one_eq_zero i]
      simp [tiltedFraming]
    · show 0 ≤ extendZero 1 y.1 0
      rw [extendZero_one_zero]
      linarith
  · rintro ⟨hz, hhalf⟩
    obtain ⟨y, u, ⟨h2, h1⟩, hu, rfl⟩ := (StrSimplex.mem_graphInf_tilted _ _).1 hz
    have hpos : 0 ≤ extendZero 1 y.1 0 := hhalf
    rw [extendZero_one_zero] at hpos
    refine ⟨y, u.2, fun i => ?_, h2, by linarith, ?_⟩
    · rw [Fin.fin_one_eq_zero i]
      exact h1
    · refine Prod.ext (Prod.ext rfl (Prod.ext ?_ rfl)) (congrArg (TotalSpace.mk _) ?_)
      · show extendZero 1 u.1 = extendZero 1 (fun _ => u.2 0)
        congr 1
        funext i
        rw [Fin.fin_one_eq_zero i]
        exact hu
      · ext i
        rw [Fin.fin_one_eq_zero i]
        simp [tiltedFraming]

/-- The tautological theory on the bordisms with coloured boundary, the identity functor, takes
the interval with one coloured end to itself. -/
theorem evalAt_id :
    (symmMonoidalFun.evalAt
        (PBordStrBdryGamma (EuclideanSpace ℝ (Fin (n + 1))) E (n + 1) (n + 1))
        (op ((consFunctor n).obj (⦋1⦌, zeroIndex n)))
        (PBordStrBdryGamma.colouredPoint x b)).app (op ⦋0⦌)
      (symmMonoidalFun.ofNatTrans
        (𝟙 (PBordStrBdryGamma (EuclideanSpace ℝ (Fin (n + 1))) E (n + 1) (n + 1)))) =
      PBordStrBdryGamma.colouredPoint x b :=
  MonoidalFunSanity.evalAt_ofNatTrans_id _ _ _

/-! ### Boundary arrows -/

/-- The face of an arrow over its source, for `v = 0`, or over its target, for `v = 1`. -/
abbrev endFace (N : NUpleSimplicialSpace.{0} (n + 1)) (v : Fin 2)
    (p : ((NUpleSimplicialSpace.curry N).obj (op ⦋1⦌)).Obj) :
    (((NUpleSimplicialSpace.curry N).obj (op ⦋0⦌)).obj (op (zeroIndex n))) _⦋0⦌ :=
  (((NUpleSimplicialSpace.curry N).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op).app
    (op (zeroIndex n))).app (op ⦋0⦌) p

section Determined

variable {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1)}
  (Zb : (symmMonoidalFun
    (PBordStrBdryGamma (EuclideanSpace ℝ (Fin (n + 1))) E (n + 1) (n + 1)) B).Obj)

variable {x b Zb} in
/-- **The unit is no condition.**  An arrow that is equivalent to the value at the interval with one
coloured end, with both ends held fixed, starts at a unit object, since the source of that interval
is the empty manifold.  So it is a boundary condition. -/
theorem hasBoundaryArrow_iff {u c : (B.obj (1 : ℕ)).Obj} {f : ((B.obj (1 : ℕ)).homSpace u c).Obj} :
    HasBoundaryArrow Zb x b f ↔ ∃ e : ((B.obj (1 : ℕ)).homSpace u c).Obj,
      symmMonoidalFun.IsArrowValue Zb (PBordStrBdryGamma.colouredPoint x b) e ∧
        IsEquivalentObj ((B.obj (1 : ℕ)).homSpace u c) e f :=
  ⟨And.right, fun h => ⟨Checks.BoundaryArrow.exists_π₀_mk_eq_source h.choose_spec.1, h⟩⟩

/-- Every theory has a boundary condition at every frame. -/
theorem exists_hasBoundaryArrow :
    ∃ (u c : (B.obj (1 : ℕ)).Obj) (f : ((B.obj (1 : ℕ)).homSpace u c).Obj),
      HasBoundaryArrow Zb x b f := by
  obtain ⟨u, c, e, he⟩ :=
    symmMonoidalFun.exists_isArrowValue Zb (PBordStrBdryGamma.colouredPoint x b)
  exact ⟨u, c, e, hasBoundaryArrow_iff.2 ⟨e, he, IsEquivalentObj.refl _ _⟩⟩

variable {x b Zb} {u c u' c' : (B.obj (1 : ℕ)).Obj} {f g : ((B.obj (1 : ℕ)).homSpace u c).Obj}
  {f' : ((B.obj (1 : ℕ)).homSpace u' c').Obj}

/-- **The ends of the boundary condition.**  The source of the boundary condition is the value at
the source of the interval with one coloured end, the empty manifold, and its target is the value
at the target, the point. -/
theorem objPoint_ends (h : HasBoundaryArrow Zb x b f) (v : Fin 2) :
    ((B.obj (1 : ℕ)).objPoint (![u, c] v)).app (op (zeroIndex n)) =
      SSet.const ((symmMonoidalFun.evalAt B (op ((consFunctor n).obj (⦋0⦌, zeroIndex n)))
        (endFace _ v (PBordStrBdryGamma.colouredPoint x b))).app (op ⦋0⦌) Zb) := by
  obtain ⟨-, e, he, -⟩ := h
  exact he.objPoint_ends v

/-- **From the unit to the value at the point.**  The boundary condition of every theory starts, up
to a path, at a unit object, the image of an object of `B⟨0⟩` under `⟨0⟩ ⟶ ⟨1⟩`.  It ends, up to
a path, at the value at the point of the theory restricted to the bordisms with empty coloured
boundary. -/
theorem π₀_mk_ends (h : HasBoundaryArrow Zb x b f) :
    (∃ w : (B.obj (0 : ℕ)).Obj, SSet.π₀.mk
        (NUpleSimplicialSpace.objMap (B.map (SegalGamma.unitHom (1 : ℕ))) w) = SSet.π₀.mk u) ∧
      SSet.π₀.mk ((PBordStrGamma.evalPoint x b B).app (op ⦋0⦌) (NUpleSimplicialSpace.objMap
        (symmMonoidalFun.precomp (PBordStrBdryGamma.inclusion _ _ _ _) B) Zb)) = SSet.π₀.mk c :=
  ⟨h.1, Checks.BoundaryArrow.π₀_mk_evalPoint h.2.choose_spec.1⟩

/-- **Both ends are held fixed.**  Two boundary conditions of a theory at one frame have the same
source and the same target. -/
theorem ends_eq (h : HasBoundaryArrow Zb x b f) (h' : HasBoundaryArrow Zb x b f') :
    u = u' ∧ c = c' := by
  obtain ⟨-, e, he, -⟩ := h
  obtain ⟨-, e', he', -⟩ := h'
  exact he.ends_eq he'

/-- **One boundary condition.**  When the values at `⟨1⟩` form an `(n+1)`-fold Segal space, the
boundary conditions of a theory at one frame are the arrows equivalent to any one of them, with
both ends held fixed. -/
theorem hasBoundaryArrow_iff_isEquivalentObj (hB : IsNFoldSegal (B.obj (1 : ℕ)))
    (h : HasBoundaryArrow Zb x b f) :
    HasBoundaryArrow Zb x b g ↔ IsEquivalentObj ((B.obj (1 : ℕ)).homSpace u c) f g := by
  obtain ⟨hu, e, he, hf⟩ := h
  constructor
  · rintro ⟨-, e', he', hg⟩
    obtain rfl := he.unique he'
    exact hf.symm.trans_of_isNFoldSegal (hB.homSpace u c) hg
  · exact fun hg => ⟨hu, e, he, hf.trans_of_isNFoldSegal (hB.homSpace u c) hg⟩

/-- The boundary condition of the image of a theory under a natural transformation of the targets is
the image of its boundary condition. -/
theorem hasBoundaryArrow_postcompObj {B' : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1)}
    (F : B ⟶ B') (h : HasBoundaryArrow Zb x b f) :
    HasBoundaryArrow (symmMonoidalFun.postcompObj F Zb) x b
      (NUpleSimplicialSpace.objMap (NUpleSimplicialSpace.homSpaceMap (F.app (1 : ℕ)) u c) f) := by
  obtain ⟨-, e, he, hf⟩ := h
  exact hasBoundaryArrow_iff.2 ⟨_, he.map F, hf.map _⟩

end Determined

/-- **The tautological boundary condition.**  The identity functor of the bordisms with coloured
boundary has as its boundary condition the interval with one coloured end, as an arrow from the
empty manifold to the point: the source of that arrow has an empty graph. -/
theorem hasBoundaryArrow_id :
    ∃ (u c : NUpleSimplicialSpace.Obj
        ((PBordStrBdryGamma (EuclideanSpace ℝ (Fin (n + 1))) E (n + 1) (n + 1)).obj (1 : ℕ)))
      (f : (NUpleSimplicialSpace.homSpace
        ((PBordStrBdryGamma (EuclideanSpace ℝ (Fin (n + 1))) E (n + 1) (n + 1)).obj (1 : ℕ))
          u c).Obj),
      NUpleSimplicialSpace.arrowVertex f = PBordStrBdryGamma.colouredPoint x b ∧
      u.1.2 0 = ∅ ∧
      HasBoundaryArrow (symmMonoidalFun.ofNatTrans
        (𝟙 (PBordStrBdryGamma (EuclideanSpace ℝ (Fin (n + 1))) E (n + 1) (n + 1)))) x b f := by
  obtain ⟨u, c, f, hf⟩ := symmMonoidalFun.exists_isArrowValue (symmMonoidalFun.ofNatTrans
    (𝟙 (PBordStrBdryGamma (EuclideanSpace ℝ (Fin (n + 1))) E (n + 1) (n + 1))))
    (PBordStrBdryGamma.colouredPoint x b)
  refine ⟨u, c, f, hf.1.trans (evalAt_id x b), ?_,
    hasBoundaryArrow_iff.2 ⟨f, hf, IsEquivalentObj.refl _ _⟩⟩
  let N : NUpleSimplicialSpace.{0} (n + 1) :=
    (PBordStrBdryGamma (EuclideanSpace ℝ (Fin (n + 1))) E (n + 1) (n + 1)).obj (1 : ℕ)
  have hv := symmMonoidalFun.evalAt_ofNatTrans
    (𝟙 (PBordStrBdryGamma (EuclideanSpace ℝ (Fin (n + 1))) E (n + 1) (n + 1)))
    (op ((consFunctor n).obj (⦋0⦌, zeroIndex n)))
    (endFace N 0 (PBordStrBdryGamma.colouredPoint x b))
  have hu : u = (N.map (toConsZero n).op).app (op ⦋0⦌)
      (endFace N 0 (PBordStrBdryGamma.colouredPoint x b)) :=
    (N.map_toConsZero_objPoint u).symm.trans (congrArg ((N.map (toConsZero n).op).app (op ⦋0⦌))
      ((congrArg SSet.yonedaEquiv (hf.objPoint_ends 0)).trans
        ((SSet.yonedaEquiv_const _).trans hv)))
  rw [hu]
  exact Set.eq_empty_of_forall_notMem fun z hz =>
    (Set.eq_empty_iff_forall_notMem.1 (source_eq_empty x b)) z hz.1

/-- The morphism `⟨1⟩ ⟶ ⟨0⟩` of Segal's category. -/
def forgetOne : @Quiver.Hom SegalGamma _ (1 : ℕ) (0 : ℕ) :=
  InducedCategory.homMk
    { toFun := fun _ : Fin 2 => (0 : Fin 1)
      map_point := rfl }

/-- The collapse of Segal's category fixes the source of the interval with one coloured end,
the empty manifold over its intervals. -/
theorem collapse_source :
    (((PBordStrBdryGamma (EuclideanSpace ℝ (Fin (n + 1))) E (n + 1) (n + 1)).map
        SegalGamma.collapse).app _).app (op ⦋0⦌)
        (endFace _ 0 (PBordStrBdryGamma.colouredPoint x b)) =
      endFace _ 0 (PBordStrBdryGamma.colouredPoint x b) := by
  refine Subtype.ext (Prod.ext rfl (funext fun j => ?_))
  refine Eq.trans (Set.eq_empty_of_forall_notMem fun z hz => ?_) ?_
  · obtain ⟨β, hβ⟩ := Set.mem_iUnion.1 hz
    obtain ⟨hf, -⟩ := Set.mem_iUnion.1 hβ
    exact Fin.succ_ne_zero j hf.symm
  · rw [Subsingleton.elim (α := Fin 1) j 0]
    exact (source_eq_empty x b).symm

/-- **The boundary condition starts at the unit.**  The boundary condition of a theory given by a
natural transformation, with any target, has as its source the image of an object of `B⟨0⟩` under
`⟨0⟩ ⟶ ⟨1⟩`: a unit object, as for a symmetric monoidal target `B⟨0⟩` is weakly contractible. -/
theorem exists_unit_eq_source {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1)}
    (F : PBordStrBdryGamma (EuclideanSpace ℝ (Fin (n + 1))) E (n + 1) (n + 1) ⟶ B)
    {u c : (B.obj (1 : ℕ)).Obj} {f : ((B.obj (1 : ℕ)).homSpace u c).Obj}
    (h : HasBoundaryArrow (symmMonoidalFun.ofNatTrans F) x b f) :
    ∃ w : (B.obj (0 : ℕ)).Obj,
      NUpleSimplicialSpace.objMap (B.map (SegalGamma.unitHom (1 : ℕ))) w = u := by
  let s := endFace _ 0 (PBordStrBdryGamma.colouredPoint x b)
  let k : (Fin (n + 1) → SimplexCategory)ᵒᵖ := op ((consFunctor n).obj (⦋0⦌, zeroIndex n))
  let w := ((B.map forgetOne).app k).app (op ⦋0⦌) (((F.app (1 : ℕ)).app k).app (op ⦋0⦌) s)
  have hc : SegalGamma.collapse = forgetOne ≫ SegalGamma.unitHom (1 : ℕ) := by
    apply InducedCategory.hom_ext
    apply Pointed.Hom.ext
    rfl
  have h₁ : ((B.map SegalGamma.collapse).app k).app (op ⦋0⦌)
      (((F.app (1 : ℕ)).app k).app (op ⦋0⦌) s) = ((F.app (1 : ℕ)).app k).app (op ⦋0⦌) s :=
    (congrArg (fun φ => (φ.app k).app (op ⦋0⦌) s) (F.naturality SegalGamma.collapse)).symm.trans
      (congrArg (((F.app (1 : ℕ)).app k).app (op ⦋0⦌)) (collapse_source x b))
  rw [hc, B.map_comp] at h₁
  have hu : ((B.obj (1 : ℕ)).map (toConsZero n).op).app (op ⦋0⦌)
      (((F.app (1 : ℕ)).app k).app (op ⦋0⦌) s) = u :=
    (congrArg (((B.obj (1 : ℕ)).map (toConsZero n).op).app (op ⦋0⦌))
      ((congrArg SSet.yonedaEquiv (objPoint_ends h 0)).trans ((SSet.yonedaEquiv_const _).trans
        (symmMonoidalFun.evalAt_ofNatTrans F k s)))).symm.trans
      ((B.obj (1 : ℕ)).map_toConsZero_objPoint u)
  refine ⟨((B.obj (0 : ℕ)).map (toConsZero n).op).app (op ⦋0⦌) w, ?_⟩
  refine Eq.trans ?_ ((congrArg (((B.obj (1 : ℕ)).map (toConsZero n).op).app (op ⦋0⦌)) h₁).trans hu)
  exact congrArg (fun φ => φ.app (op ⦋0⦌) w)
    ((B.map (SegalGamma.unitHom (1 : ℕ))).naturality (toConsZero n).op)

/-- **The trivial boundary condition, for every target.**  The theory constant at the unit
cells of an object `u` of `B⟨0⟩` has as its boundary condition the identity arrow of the unit
object, from the unit to the value at the point. -/
theorem hasBoundaryArrow_unitObj (B : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1))
    (u : (B.obj (0 : ℕ)).Obj) :
    HasBoundaryArrow (symmMonoidalFun.unitObj
        (PBordStrBdryGamma (EuclideanSpace ℝ (Fin (n + 1))) E (n + 1) (n + 1)) B u) x b
      ((B.obj (1 : ℕ)).idHom (gammaBase B u (1 : ℕ))) := by
  refine hasBoundaryArrow_iff.2
    ⟨_, symmMonoidalFun.isArrowValue_ofNatTrans_idHom _ ?_, IsEquivalentObj.refl _ _⟩
  refine (unitTransFrom_app_app _ B u (1 : ℕ) _ _).trans ?_
  rw [NUpleSimplicialSpace.arrowVertex_idHom, unitCell_eq_map_toZero, unitCell_zeroIndex]
  have hp : (((B.obj (1 : ℕ)).objPoint (gammaBase B u (1 : ℕ))).app (op (zeroIndex n))).app
      (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 Δ[0])) =
      ((B.obj (1 : ℕ)).map (toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))).op).app (op ⦋0⦌)
        (gammaBase B u (1 : ℕ)) := by
    rw [← SSet.yonedaEquiv_comp, Category.id_comp]
    exact SSet.yonedaEquiv_const _
  rw [hp]
  refine Eq.trans ?_ (congrArg (fun φ => φ.app (op ⦋0⦌) (gammaBase B u (1 : ℕ)))
    ((B.obj (1 : ℕ)).map_comp (toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))).op
      ((consFunctor n).map ((SimplexCategory.σ (0 : Fin 1), 𝟙 (zeroIndex n)) :
        ((⦋1⦌, zeroIndex n) : SimplexCategory × (Fin n → SimplexCategory)) ⟶
          (⦋0⦌, zeroIndex n))).op))
  exact congrArg (fun g => ((B.obj (1 : ℕ)).map g).app (op ⦋0⦌) (gammaBase B u (1 : ℕ)))
    (Quiver.Hom.unop_inj (hom_zeroIndex_ext _ _))

/-- **Example in the setting of the source.**  A commutative monoid is a symmetric monoidal
complete Segal space with only identity arrows, and the trivial theory with values in it has
the identity of the unit as its boundary condition. -/
theorem hasBoundaryArrow_monoidGamma (M : Type) [AddCommMonoid M] :
    IsSymmetricMonoidalComplete (monoidGamma (n + 1) M) ∧
      HasBoundaryArrow (symmMonoidalFun.unitObj
          (PBordStrBdryGamma (EuclideanSpace ℝ (Fin (n + 1))) E (n + 1) (n + 1))
          (monoidGamma (n + 1) M) fun i : Fin 0 => i.elim0) x b
        (((monoidGamma (n + 1) M).obj (1 : ℕ)).idHom
          (gammaBase (monoidGamma (n + 1) M) (fun i : Fin 0 => i.elim0) (1 : ℕ))) :=
  ⟨GammaCompleteSanity.isSymmetricMonoidalComplete_monoidGamma (n + 1) M,
    hasBoundaryArrow_unitObj x b _ _⟩

/-! ### Constant theories -/

/-- The vertex under the identity arrow of an object of a constant space is that object. -/
theorem arrowVertex_idHom_const (K : SSet.{0}) (w : (NUpleSimplicialSpace.const (n + 1) K).Obj) :
    NUpleSimplicialSpace.arrowVertex ((NUpleSimplicialSpace.const (n + 1) K).idHom w) = w := by
  rw [NUpleSimplicialSpace.arrowVertex_idHom, ← SSet.yonedaEquiv_comp, Category.id_comp]
  exact SSet.yonedaEquiv_const _

/-- The value of the constant theory at `v` at the interval with one coloured end is the identity
arrow of `v`. -/
theorem isArrowValue_constObj {K : SSet.{0}} (v : K _⦋0⦌) :
    symmMonoidalFun.IsArrowValue (B := constSSetGamma (n + 1) K) (symmMonoidalFun.constObj
        (PBordStrBdryGamma (EuclideanSpace ℝ (Fin (n + 1))) E (n + 1) (n + 1)) v)
      (PBordStrBdryGamma.colouredPoint x b) ((NUpleSimplicialSpace.const (n + 1) K).idHom v) :=
  symmMonoidalFun.isArrowValue_ofNatTrans_idHom (B := constSSetGamma (n + 1) K) _
    ((symmMonoidalFun.evalAt_ofNatTrans _ _ _).symm.trans
      ((symmMonoidalFun.evalAt_constObj _ v _ _).trans (arrowVertex_idHom_const K v).symm))

/-- The constant theory at `v` has the identity arrow of `v`, and of no other vertex, as its
boundary condition, also when another vertex is joined to `v` by an edge. -/
theorem hasBoundaryArrow_constObj_idHom_iff {K : SSet.{0}} (v w : K _⦋0⦌) :
    HasBoundaryArrow (B := constSSetGamma (n + 1) K) (symmMonoidalFun.constObj
        (PBordStrBdryGamma (EuclideanSpace ℝ (Fin (n + 1))) E (n + 1) (n + 1)) v) x b
      ((NUpleSimplicialSpace.const (n + 1) K).idHom w) ↔ v = w := by
  constructor
  · rintro ⟨-, e, he, -⟩
    exact ((isArrowValue_constObj x b v).ends_eq he).1
  · rintro rfl
    exact hasBoundaryArrow_iff.2 ⟨_, isArrowValue_constObj x b v, IsEquivalentObj.refl _ _⟩

/-- A loop at `v` is a boundary condition of the constant theory at `v` exactly when it is
equivalent to the identity arrow, with both ends held fixed. -/
theorem hasBoundaryArrow_constObj_iff {K : SSet.{0}} (v : K _⦋0⦌)
    (f : ((NUpleSimplicialSpace.const (n + 1) K).homSpace v v).Obj) :
    HasBoundaryArrow (B := constSSetGamma (n + 1) K) (symmMonoidalFun.constObj
        (PBordStrBdryGamma (EuclideanSpace ℝ (Fin (n + 1))) E (n + 1) (n + 1)) v) x b f ↔
      IsEquivalentObj ((NUpleSimplicialSpace.const (n + 1) K).homSpace v v)
        ((NUpleSimplicialSpace.const (n + 1) K).idHom v) f := by
  constructor
  · rintro ⟨-, e, he, hf⟩
    obtain rfl := he.unique (isArrowValue_constObj x b v)
    exact hf
  · exact fun h => hasBoundaryArrow_iff.2 ⟨_, isArrowValue_constObj x b v, h⟩

/-- **The ends are held fixed.**  In the nerve of the group with two elements there is a loop over
the same vertex as the value of the constant theory that is not its boundary condition. -/
theorem exists_arrowVertex_eq_not_hasBoundaryArrow
    (v : (nerve (SingleObj (Multiplicative (ZMod 2)))) _⦋0⦌) :
    ∃ f : ((NUpleSimplicialSpace.const (n + 1)
        (nerve (SingleObj (Multiplicative (ZMod 2))))).homSpace v v).Obj,
      NUpleSimplicialSpace.arrowVertex f = NUpleSimplicialSpace.arrowVertex
        ((NUpleSimplicialSpace.const (n + 1)
          (nerve (SingleObj (Multiplicative (ZMod 2))))).idHom v) ∧
      ¬ HasBoundaryArrow (B := constSSetGamma (n + 1) (nerve (SingleObj (Multiplicative (ZMod 2)))))
        (symmMonoidalFun.constObj
          (PBordStrBdryGamma (EuclideanSpace ℝ (Fin (n + 1))) E (n + 1) (n + 1)) v) x b f := by
  let K := nerve (SingleObj (Multiplicative (ZMod 2)))
  let c : Δ[0] ⟶ MonoidalCategory.tensorObj K K :=
    CartesianMonoidalCategory.lift (SSet.const v) (SSet.const v)
  obtain ⟨g, hg⟩ := exists_ne
    (GroupNerve.arrowClass c (SSet.π₀.mk ((NUpleSimplicialSpace.const (n + 1) K).idHom v)))
  obtain ⟨q, hq⟩ := GroupNerve.arrowClass_surjective c g
  obtain ⟨f, hf⟩ : ∃ f : ((NUpleSimplicialSpace.const (n + 1) K).homSpace v v).Obj,
      SSet.π₀.mk f = q := SSet.π₀.mk_surjective q
  refine ⟨f, @Subsingleton.elim _ GroupNerve.subsingleton_obj_zero _ _, fun h => hg ?_⟩
  have h' := ((hasBoundaryArrow_constObj_iff x b v f).1 h).map (homSpaceConstIso n K v v).hom
  exact hq.symm.trans (congrArg (GroupNerve.arrowClass c)
    (hf.symm.trans (IsEquivalentObj.π₀_mk_eq_of_const n _ h').symm))

section Loops

variable {Y : Type} [TopologicalSpace Y] {E₁ : Y → Type} [∀ y, NormedAddCommGroup (E₁ y)]
  [∀ y, InnerProductSpace ℝ (E₁ y)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin (0 + 1))) E₁)]
  [FiberBundle (EuclideanSpace ℝ (Fin (0 + 1))) E₁]
  [VectorBundle ℝ (EuclideanSpace ℝ (Fin (0 + 1))) E₁]

/-- The value of the constant theory at a vertex `v` of a simplicial set `N`, with values in the
space with discrete levels of `N`, at the interval with one coloured end is the identity arrow of
`v`. -/
theorem isArrowValue_constObjTrans (N : SSet.{0}) (v : N _⦋0⦌) (y : Y)
    (b : OrthonormalBasis (Fin (0 + 1)) ℝ (E₁ y)) :
    symmMonoidalFun.IsArrowValue (B := (Functor.const SegalGamma).obj (discreteSpace.obj N))
      (symmMonoidalFun.ofNatTrans (constObjTrans
          (PBordStrBdryGamma (EuclideanSpace ℝ (Fin (0 + 1))) E₁ (0 + 1) (0 + 1))
          (discreteSpace.obj N) v)) (PBordStrBdryGamma.colouredPoint y b)
      ((discreteSpace.obj N).idHom v) := by
  refine symmMonoidalFun.isArrowValue_ofNatTrans_idHom
    (B := (Functor.const SegalGamma).obj (discreteSpace.obj N)) _ ?_
  exact (congrArg (fun g : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ => N.map g.op v)
    (Subsingleton.elim _ _)).trans
      (congrArg SSet.Edge.edge (discreteSpace.homObjEquiv_idHom N v)).symm

/-- The constant theory at a vertex `v` of a simplicial set `N`, with values in the space with
discrete levels of `N`, has a loop at `v` as its boundary condition exactly when that loop is
the degenerate edge. -/
theorem hasBoundaryArrow_const_iff (N : SSet.{0}) (v : N _⦋0⦌) (y : Y)
    (b : OrthonormalBasis (Fin (0 + 1)) ℝ (E₁ y))
    (f : ((discreteSpace.obj N).homSpace v v).Obj) :
    HasBoundaryArrow (B := (Functor.const SegalGamma).obj (discreteSpace.obj N))
        (symmMonoidalFun.ofNatTrans (constObjTrans
          (PBordStrBdryGamma (EuclideanSpace ℝ (Fin (0 + 1))) E₁ (0 + 1) (0 + 1))
          (discreteSpace.obj N) v)) y b f ↔
      discreteSpace.homEdge N v v f = N.σ 0 v := by
  have hid := congrArg SSet.Edge.edge (discreteSpace.homObjEquiv_idHom N v)
  have hv := isArrowValue_constObjTrans N v y b
  constructor
  · rintro ⟨-, e, he, hf⟩
    obtain rfl := he.unique hv
    exact (congrArg SSet.Edge.edge ((discreteSpace.π₀_mk_eq_iff N v v _ f).1 hf)).symm.trans hid
  · exact fun h => hasBoundaryArrow_iff.2 ⟨_, hv,
      (discreteSpace.π₀_mk_eq_iff N v v _ f).2 (SSet.Edge.ext (hid.trans h.symm))⟩

/-- **The trivial boundary condition.**  The identity arrow of an object is the boundary
condition of the constant theory at that object. -/
theorem hasBoundaryArrow_const_idHom (N : SSet.{0}) (v : N _⦋0⦌) (y : Y)
    (b : OrthonormalBasis (Fin (0 + 1)) ℝ (E₁ y)) :
    HasBoundaryArrow (B := (Functor.const SegalGamma).obj (discreteSpace.obj N))
      (symmMonoidalFun.ofNatTrans (constObjTrans
          (PBordStrBdryGamma (EuclideanSpace ℝ (Fin (0 + 1))) E₁ (0 + 1) (0 + 1))
          (discreteSpace.obj N) v)) y b ((discreteSpace.obj N).idHom v) :=
  (hasBoundaryArrow_const_iff N v y b _).2
    (congrArg SSet.Edge.edge (discreteSpace.homObjEquiv_idHom N v))

/-- **Non-example.**  With values in the nerve of the group with two elements, the generator, a
loop with the same end points as the identity arrow, is not the boundary condition of the
constant theory. -/
theorem exists_not_hasBoundaryArrow :
    ∃ f : ((discreteSpace.obj (nerve (SingleObj (Multiplicative (ZMod 2))))).homSpace
        (nerveEquiv.symm (SingleObj.star _)) (nerveEquiv.symm (SingleObj.star _))).Obj,
      ¬ HasBoundaryArrow
        (B := (Functor.const SegalGamma).obj
          (discreteSpace.obj (nerve (SingleObj (Multiplicative (ZMod 2))))))
        (symmMonoidalFun.ofNatTrans (constObjTrans
          (PBordStrBdryGamma (EuclideanSpace ℝ (Fin (0 + 1)))
            (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (0 + 1)))) (0 + 1) (0 + 1))
          (discreteSpace.obj (nerve (SingleObj (Multiplicative (ZMod 2)))))
          (nerveEquiv.symm (SingleObj.star _))))
        PUnit.unit (EuclideanSpace.basisFun (Fin (0 + 1)) ℝ) f := by
  let o : SingleObj (Multiplicative (ZMod 2)) := SingleObj.star _
  let f := (discreteSpace.nerveHomEquiv o o).symm (Multiplicative.ofAdd (1 : ZMod 2))
  refine ⟨f, fun h => ?_⟩
  have h1 := (hasBoundaryArrow_const_iff
    (nerve (SingleObj (Multiplicative (ZMod 2)))) (nerveEquiv.symm o) _ _ f).1 h
  have h2 : discreteSpace.homObjEquiv (nerve (SingleObj (Multiplicative (ZMod 2)))) _ _ f =
      discreteSpace.homObjEquiv (nerve (SingleObj (Multiplicative (ZMod 2)))) _ _
        ((discreteSpace.obj (nerve (SingleObj (Multiplicative (ZMod 2))))).idHom
          (nerveEquiv.symm o)) :=
    SSet.Edge.ext (h1.trans
      (congrArg SSet.Edge.edge (discreteSpace.homObjEquiv_idHom
        (nerve (SingleObj (Multiplicative (ZMod 2))))
        (nerveEquiv.symm o))).symm)
  have h3 : (Multiplicative.ofAdd (1 : ZMod 2)) = (1 : Multiplicative (ZMod 2)) :=
    ((discreteSpace.nerveHomEquiv o o).apply_symm_apply _).symm.trans
      ((congrArg nerve.homEquiv h2).trans (discreteSpace.nerveHomEquiv_idHom o))
  exact absurd h3 (by decide)

end Loops

end HigherBord.ColouredPointSanity
