import Canon.Bordism.Higher.StructuredFieldTheory
import Canon.Bordism.Higher.FramedPoint.Sanity
import Canon.Bordism.Higher.HomBord.Sanity
import Canon.Bordism.Higher.Structured.Sanity
import Canon.HigherCat.SymmMonoidalFunctor.Sanity
import Canon.Lemmas.Bordism.Higher.ConstFunctor
import Canon.Lemmas.Bordism.Higher.FrameRestriction
import Canon.Lemmas.Bordism.Higher.NonemptyTheory
import Canon.Lemmas.Bordism.Higher.PointCountTheory

/-!
# Tests for field theories on bordisms with a tangential structure

* Examples. Every strict map of `Γ`-objects out of the structured bordisms is a field theory,
  whose value at a structured bordism, a cell of any multi-index, is its image; the identity is
  the tautological field theory, with values in the structured bordisms themselves.
* Bordisms of positive dimension. At the level `(1, …, 1)` the cube between the intervals
  `[0, 1]` and `[1, 2]` of every direction, with the constant structure of a frame, is sent by
  the tautological field theory to itself, so frames are told apart there too, in dimension one
  as two orientations of an interval from the oriented point to itself; the theory forgetting
  the structure sends all of them to one cell, which is no degenerate cell.
* The structure matters. The tautological field theory takes different values at the points
  with the structures of two frames over different points of `X`, or of two different frames
  over one point: in dimension one, at the positively and the negatively oriented point.
  Forgetting the structure is a field theory with values in the bordisms without structure,
  which takes one value at all these points.
* A field theory restricts along every frame of `E` to a framed field theory, whose value at a
  framed bordism is the value of the field theory at that bordism with the structure of the
  frame; over a point with the standard frame nothing changes.
* Every commutative monoid, a symmetric monoidal `(∞, n)`-category with only identity
  morphisms, receives the trivial field theory.  A field theory with values in a commutative
  monoid is additive under disjoint union, at the cells of every multi-index, and its value at
  the empty bordism is `0`.
* In dimension zero an element `c` with `c + c = c` of a commutative monoid gives the field
  theory with the value `c` at the structured manifolds that are not empty and `0` at the empty
  one: with values in `ℕ∞` a field theory with the value `⊤` at a point, not the zero theory.
* The field theory that counts points: in dimension zero every element `c` of a commutative
  monoid is the value at every structured point of a field theory, which sends `k` points to
  `k • c`; in the natural numbers, a theory with the value `1` at a point.
* Non-examples. The assignment of `1` to every structured bordism is not a field theory with
  values in the natural numbers, and there is no field theory with values in a target without
  objects.
* The field theories on bordisms with an `(X, E)`-structure are the objects of the higher
  category of symmetric monoidal functors from these bordisms to the target, and for the
  trivial bundle `ℝ^n` over a point they are the framed field theories.
-/

namespace HigherBord

namespace StructuredFieldTheorySanity

open CategoryTheory Simplicial Opposite Bundle HigherCat

open StructuredFieldTheory

variable {n : ℕ} {X : Type} [TopologicalSpace X] {E : X → Type}

section Examples

variable [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]

/-! ### Examples -/

/-- Every strict map `F` of `Γ`-objects from the structured bordisms to `C` is a field theory,
whose value at a structured bordism `p`, a cell of any multi-index, is the image of `p`. -/
theorem value_ofNatTrans {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
    (F : PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n ⟶ C) (K : (Fin n → SimplexCategory)ᵒᵖ)
    (p : (((PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n).obj (1 : ℕ)).obj K) _⦋0⦌) :
    value (symmMonoidalFun.ofNatTrans F : StructuredFieldTheory n E C) K p =
      ((F.app (1 : ℕ)).app K).app (op ⦋0⦌) p :=
  MonoidalFunSanity.evalAt_ofNatTrans F K p

/-- The tautological field theory, with values in the structured bordisms themselves: the
identity functor has the value `p` at every structured bordism `p`. -/
theorem value_id (K : (Fin n → SimplexCategory)ᵒᵖ)
    (p : (((PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n).obj (1 : ℕ)).obj K) _⦋0⦌) :
    value (symmMonoidalFun.ofNatTrans (𝟙 _) :
      StructuredFieldTheory n E (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n)) K p = p :=
  MonoidalFunSanity.evalAt_ofNatTrans_id _ K p

end Examples

section Frames

variable [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]

/-! ### The structure matters -/

/-- The point of `X` matters: the tautological field theory takes different values at the
points with the structures of frames over two different points of `X`. -/
theorem value_id_point_ne_of_ne {x y : X} (hxy : x ≠ y) (b : OrthonormalBasis (Fin n) ℝ (E x))
    (c : OrthonormalBasis (Fin n) ℝ (E y)) :
    value (symmMonoidalFun.ofNatTrans (𝟙 _) :
        StructuredFieldTheory n E (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n))
        (op (zeroIndex n)) (PBordStrGamma.point x b) ≠
      value (symmMonoidalFun.ofNatTrans (𝟙 _) :
        StructuredFieldTheory n E (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n))
        (op (zeroIndex n)) (PBordStrGamma.point y c) :=
  fun h => hxy (FramedPointSanity.strPoint_proj_injective
    ((value_id _ _).symm.trans (h.trans (value_id _ _))))

/-- The frame matters: the tautological field theory takes different values at the points with
the structures of two different frames of one fibre. -/
theorem value_id_point_injective (x : X) :
    Function.Injective fun b : OrthonormalBasis (Fin n) ℝ (E x) =>
      value (symmMonoidalFun.ofNatTrans (𝟙 _) :
        StructuredFieldTheory n E (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n))
        (op (zeroIndex n)) (PBordStrGamma.point x b) :=
  fun _ _ h => FramedPointSanity.strPoint_injective x
    ((value_id _ _).symm.trans (h.trans (value_id _ _)))

/-- The structure matters for some field theory.  Over the space of two points with the bundle
of rank zero, a structure on a manifold of dimension zero labels its points by `false` and
`true`, and some field theory takes different values at the point labelled `false` and at the
point labelled `true`. -/
theorem exists_value_point_false_ne_value_point_true :
    ∃ (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 0)
      (Z : StructuredFieldTheory 0 (Bundle.Trivial Bool (EuclideanSpace ℝ (Fin 0))) C),
      value Z (op (zeroIndex 0))
          (PBordStrGamma.point false (EuclideanSpace.basisFun (Fin 0) ℝ)) ≠
        value Z (op (zeroIndex 0))
          (PBordStrGamma.point true (EuclideanSpace.basisFun (Fin 0) ℝ)) :=
  ⟨_, _, value_id_point_ne_of_ne Bool.false_ne_true _ _⟩

/-- Orientations in dimension one.  The group `SO(1)` is trivial, so that the line `ℝ` over a
point is the universal oriented bundle of rank one and a structure for it is an orientation.
The point with the structure of the frame `e` and the point with the structure of the frame
`-e`, the positively and the negatively oriented point, are told apart by the tautological
field theory. -/
theorem value_id_point_ne_value_id_point_neg :
    value (symmMonoidalFun.ofNatTrans (𝟙 _) :
        StructuredFieldTheory 1 (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1)))
          (PBordStrGamma (EuclideanSpace ℝ (Fin 1))
            (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) 1 1))
        (op (zeroIndex 1)) (PBordStrGamma.point PUnit.unit (EuclideanSpace.basisFun (Fin 1) ℝ)) ≠
      value (symmMonoidalFun.ofNatTrans (𝟙 _) :
        StructuredFieldTheory 1 (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1)))
          (PBordStrGamma (EuclideanSpace ℝ (Fin 1))
            (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) 1 1))
        (op (zeroIndex 1)) (PBordStrGamma.point PUnit.unit
          ((EuclideanSpace.basisFun (Fin 1) ℝ).map (LinearIsometryEquiv.neg ℝ))) := by
  intro h
  have h1 := congrArg (fun b : OrthonormalBasis (Fin 1) ℝ (EuclideanSpace ℝ (Fin 1)) => b 0 0)
    (value_id_point_injective (E := Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1)))
      PUnit.unit h)
  simp at h1
  linarith

/-- Forgetting the structure is a field theory with values in the bordisms without structure:
its value at a structured bordism has the same intervals, and its manifold is the manifold
under the graph of the structure. -/
theorem value_forget (K : (Fin n → SimplexCategory)ᵒᵖ)
    (p : (((PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n).obj (1 : ℕ)).obj K) _⦋0⦌) :
    PBordGamma.intervals (value (symmMonoidalFun.ofNatTrans (PBordStrGamma.forget _ E n n) :
        StructuredFieldTheory n E (PBordGamma n n)) K p) = p.1.1 ∧
      PBordGamma.total (value (symmMonoidalFun.ofNatTrans (PBordStrGamma.forget _ E n n) :
        StructuredFieldTheory n E (PBordGamma n n)) K p) 0 =
          GraphInf.support (EuclideanSpace ℝ (Fin n)) E (p.1.2 0) := by
  rw [value_ofNatTrans]
  exact StructuredSanity.forget_app p 0

/-- The forgetful field theory does not see the structure: it takes the same value, the open
unit cube, at the points with the structures of any two frames. -/
theorem value_forget_point (x y : X) (b : OrthonormalBasis (Fin n) ℝ (E x))
    (c : OrthonormalBasis (Fin n) ℝ (E y)) :
    value (symmMonoidalFun.ofNatTrans (PBordStrGamma.forget _ E n n) :
        StructuredFieldTheory n E (PBordGamma n n)) (op (zeroIndex n))
        (PBordStrGamma.point x b) =
      value (symmMonoidalFun.ofNatTrans (PBordStrGamma.forget _ E n n) :
        StructuredFieldTheory n E (PBordGamma n n)) (op (zeroIndex n))
        (PBordStrGamma.point y c) := by
  rw [value_ofNatTrans, value_ofNatTrans]
  refine Subtype.ext (Prod.ext rfl (funext fun β => ?_))
  rw [Subsingleton.elim β 0]
  exact (FramedPointSanity.strPoint_support x b).trans
    (FramedPointSanity.strPoint_support y c).symm

/-! ### Bordisms of positive dimension -/

/-- The intervals `[0, 1]` and `[1, 2]`. -/
noncomputable def twoIntervals : IntSimplex 1 0 where
  a j _ := (j : ℕ)
  b j _ := (j : ℕ) + 1
  smooth_a _ := ExtSimplex.isSmooth_const _
  smooth_b _ := ExtSimplex.isSmooth_const _
  lt _ _ := lt_add_one _
  a_mono _ _ h _ := Nat.cast_le.2 h
  b_mono _ _ h _ := by simpa using h

/-- The cell of the level `(1, …, 1)` given by the box spanned by `[0, 1]` and `[1, 2]` in every
direction, with the constant structure of the frame `b` over `x`: the identity `n`-morphism of
the structured point, a bordism of dimension `n`. -/
noncomputable def cubeCell (x : X) (b : OrthonormalBasis (Fin n) ℝ (E x)) :
    (((PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n).obj (1 : ℕ)).obj
      (op fun _ : Fin n => ⦋1⦌)) _⦋0⦌ :=
  StructuredSanity.single (StrSimplex.box (F := EuclideanSpace ℝ (Fin n))
    (fun _ : Fin n => twoIntervals) x
    ((WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.trans b.repr.symm.toLinearEquiv))

/-- The centre of the box lies in it. -/
theorem centre_mem_boxFamily :
    ((fun _ : Fin n => (1 : ℝ)), ExtSimplex.vertex (0 : Fin 1)) ∈
      boxFamily fun _ : Fin n => twoIntervals := fun i => by
  refine ⟨?_, ?_⟩ <;> norm_num [twoIntervals]

/-- Frames are told apart on bordisms of dimension `n`: the values of the tautological field
theory at the cubes with the structures of two frames of one fibre differ when the frames do. -/
theorem value_id_cubeCell_injective (x : X) :
    Function.Injective fun b : OrthonormalBasis (Fin n) ℝ (E x) =>
      value (symmMonoidalFun.ofNatTrans (𝟙 _) :
        StructuredFieldTheory n E (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n))
        (op fun _ : Fin n => ⦋1⦌) (cubeCell x b) := by
  intro b c h
  have h' : cubeCell x b = cubeCell x c := (value_id _ _).symm.trans (h.trans (value_id _ _))
  have hσ := StructuredSanity.single_injective _ _ h'
  refine DFunLike.ext _ _ (fun i => ?_)
  have hz : ((((0, fun _ => (1 : ℝ), ExtSimplex.vertex 0), (0, Pi.single i 1)), ⟨x, b i⟩) :
      GraphInf (EuclideanSpace ℝ (Fin n)) E n 0) ∈
      (StrSimplex.box (F := EuclideanSpace ℝ (Fin n)) (fun _ : Fin n => twoIntervals) x
        ((WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.trans b.repr.symm.toLinearEquiv)).graphInf :=
    (FramedPointSanity.mem_graphInf_box _ x _ _).2
      ⟨rfl, centre_mem_boxFamily, rfl, by simp⟩
  rw [hσ, FramedPointSanity.mem_graphInf_box] at hz
  have := TotalSpace.mk_inj.1 hz.2.2.2
  simpa using this

/-- Different points of `X` are told apart on bordisms of dimension `n`. -/
theorem value_id_cubeCell_ne_of_ne {x y : X} (hxy : x ≠ y)
    (b : OrthonormalBasis (Fin n) ℝ (E x)) (c : OrthonormalBasis (Fin n) ℝ (E y)) :
    value (symmMonoidalFun.ofNatTrans (𝟙 _) :
        StructuredFieldTheory n E (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n))
        (op fun _ : Fin n => ⦋1⦌) (cubeCell x b) ≠
      value (symmMonoidalFun.ofNatTrans (𝟙 _) :
        StructuredFieldTheory n E (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n))
        (op fun _ : Fin n => ⦋1⦌) (cubeCell y c) := by
  intro h
  have hσ := StructuredSanity.single_injective _ _
    ((value_id _ _).symm.trans (h.trans (value_id _ _)))
  have hz : ((((0, fun _ => (1 : ℝ), ExtSimplex.vertex 0), (0, 0)), ⟨x, 0⟩) :
      GraphInf (EuclideanSpace ℝ (Fin n)) E n 0) ∈
      (StrSimplex.box (F := EuclideanSpace ℝ (Fin n)) (fun _ : Fin n => twoIntervals) x
        ((WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.trans b.repr.symm.toLinearEquiv)).graphInf :=
    (FramedPointSanity.mem_graphInf_box _ x _ _).2
      ⟨rfl, centre_mem_boxFamily, rfl, by simp⟩
  rw [hσ, FramedPointSanity.mem_graphInf_box] at hz
  exact hxy (congrArg TotalSpace.proj hz.2.2.2)

/-- The field theory that forgets the structure takes one value at all these cubes, and in
every direction the two intervals of that value differ, so that it is no degenerate cell: the
target has morphisms that are no identities. -/
theorem value_forget_cubeCell (x y : X) (b : OrthonormalBasis (Fin n) ℝ (E x))
    (c : OrthonormalBasis (Fin n) ℝ (E y)) :
    value (symmMonoidalFun.ofNatTrans (PBordStrGamma.forget _ E n n) :
        StructuredFieldTheory n E (PBordGamma n n)) (op fun _ : Fin n => ⦋1⦌) (cubeCell x b) =
      value (symmMonoidalFun.ofNatTrans (PBordStrGamma.forget _ E n n) :
        StructuredFieldTheory n E (PBordGamma n n)) (op fun _ : Fin n => ⦋1⦌) (cubeCell y c) ∧
    ∀ i, (PBordGamma.intervals (value (symmMonoidalFun.ofNatTrans (PBordStrGamma.forget _ E n n) :
        StructuredFieldTheory n E (PBordGamma n n)) (op fun _ : Fin n => ⦋1⦌)
          (cubeCell x b)) i).a (0 : Fin 2) (ExtSimplex.vertex 0) ≠
      (PBordGamma.intervals (value (symmMonoidalFun.ofNatTrans (PBordStrGamma.forget _ E n n) :
        StructuredFieldTheory n E (PBordGamma n n)) (op fun _ : Fin n => ⦋1⦌)
          (cubeCell x b)) i).a (1 : Fin 2) (ExtSimplex.vertex 0) := by
  refine ⟨?_, fun i => ?_⟩
  · rw [value_ofNatTrans, value_ofNatTrans]
    refine Subtype.ext (Prod.ext rfl (funext fun β => ?_))
    exact (StrSimplex.image_graphInf (StrSimplex.box (F := EuclideanSpace ℝ (Fin n))
        (fun _ : Fin n => twoIntervals) x
        ((WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.trans b.repr.symm.toLinearEquiv))).trans
      (StrSimplex.image_graphInf (StrSimplex.box (F := EuclideanSpace ℝ (Fin n))
        (fun _ : Fin n => twoIntervals) y
        ((WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.trans c.repr.symm.toLinearEquiv))).symm
  · rw [(value_forget _ _).1]
    show ((0 : Fin 2) : ℕ) ≠ ((1 : Fin 2) : ℝ)
    norm_num


/-! ### Restriction to framed field theories -/

/-- A field theory `Z` on bordisms with an `(X, E)`-structure restricts along every frame `b`
of `E` to a framed field theory, whose value at a framed bordism `p`, a cell of any
multi-index, is the value of `Z` at `p` with the `(X, E)`-structure of the frame `b`. -/
theorem value_restrictFrames {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
    (Z : StructuredFieldTheory n E C) (b : OrthonormalFrameB n E)
    (K : (Fin n → SimplexCategory)ᵒᵖ) (p : (((PBordFrGamma n n).obj (1 : ℕ)).obj K) _⦋0⦌) :
    value ((PBordStrGamma.restrictFrames Z).app (op ⦋0⦌) (ContinuousMap.const _ b) :
        StructuredFieldTheory n (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) C) K p =
      value Z K (StableStrTuple.frame (ContinuousMap.const _ b) p) :=
  PBordStrGamma.evalAt_restrictFrames Z (ContinuousMap.const _ b) K p

/-- The value at the point of the restriction of a field theory `Z` along a frame `b` is the
value of `Z` at the point with the structure of `b`. -/
theorem value_restrictFrames_point {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
    (Z : StructuredFieldTheory n E C) (b : OrthonormalFrameB n E) :
    value ((PBordStrGamma.restrictFrames Z).app (op ⦋0⦌) (ContinuousMap.const _ b) :
        StructuredFieldTheory n (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) C)
        (op (zeroIndex n)) (PBordFrGamma.point n) =
      value Z (op (zeroIndex n)) (PBordStrGamma.point b.proj b.basis) := by
  rw [value_restrictFrames, StableStrTuple.frame_point]

end Frames

/-- Over a point, the restriction of a framed field theory along the standard frame of `ℝ^n` is
the field theory itself. -/
theorem restrictFrames_standardFrame {n : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
    (Z : StructuredFieldTheory n (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) C) :
    (PBordStrGamma.restrictFrames (E := Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) Z).app
        (op ⦋0⦌) (ContinuousMap.const _ (standardFrame n)) = Z :=
  PBordStrGamma.restrictFrames_app_standardFrame Z

section Monoid

variable [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  {M : Type} [AddCommMonoid M]

/-! ### Values in a commutative monoid -/

/-- The commutative monoids used as targets below are symmetric monoidal complete `n`-fold Segal
spaces, so that the field theories with values in them are of the kind the source speaks of. -/
theorem isSymmetricMonoidalComplete_target (n : ℕ) (M : Type) [AddCommMonoid M] :
    IsSymmetricMonoidalComplete ((gammaConst n).obj (AddCommMonCat.of M)) :=
  SymmMonoidalFunctorSanity.isSymmetricMonoidalComplete_gammaConst n M

/-- Every commutative monoid receives the trivial field theory, whose value at every structured
bordism is `0`. -/
theorem exists_value_zero (n : ℕ) (E : X → Type) [∀ x, AddCommGroup (E x)]
    [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
    [∀ x, TopologicalSpace (E x)] [FiberBundle (EuclideanSpace ℝ (Fin n)) E]
    [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E] (M : Type) [AddCommMonoid M] :
    ∃ Z : StructuredFieldTheory n E ((gammaConst n).obj (AddCommMonCat.of M)),
      ∀ K p, gammaConst.toElement (value Z K p) = 0 :=
  ⟨symmMonoidalFun.ofNatTrans (PBordStrGamma.forget _ E n n ≫ HomBordSanity.zeroTrans n M),
    fun K p => congrArg gammaConst.toElement
      (value_ofNatTrans (PBordStrGamma.forget _ E n n ≫ HomBordSanity.zeroTrans n M) K p)⟩

/-- A field theory with values in a commutative monoid is additive under disjoint union, at the
cells of every multi-index: for a pair `p` of disjoint structured bordisms, its value at their
union, the image of `p` under the fold map of Segal's category, is the sum of its values at the
two entries of `p`, the images of `p` under the two Segal morphisms. -/
theorem value_union (Z : StructuredFieldTheory n E ((gammaConst n).obj (AddCommMonCat.of M)))
    (K : (Fin n → SimplexCategory)ᵒᵖ)
    (p : (((PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n).obj (2 : ℕ)).obj K) _⦋0⦌) :
    gammaConst.toElement (value Z K
        ((((PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n).map SegalGamma.fold).app K).app
          (op ⦋0⦌) p)) =
      gammaConst.toElement (value Z K
        ((((PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n).map
          (SegalGamma.segalMorphism 2 0)).app K).app (op ⦋0⦌) p)) +
      gammaConst.toElement (value Z K
        ((((PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n).map
          (SegalGamma.segalMorphism 2 1)).app K).app (op ⦋0⦌) p)) := by
  have key : ∀ γ : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ), _ :=
    fun γ => MonoidalFunSanity.evalAt_map_apply γ K (hasConstantPaths_discrete _) p Z
  have e : ∀ β : Fin 2, gammaConst.toElement (value Z K
      ((((PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n).map
        (SegalGamma.segalMorphism 2 β)).app K).app (op ⦋0⦌) p)) = _ :=
    fun β => (congrArg gammaConst.toElement (key (SegalGamma.segalMorphism 2 β))).trans
      (congrFun (gammaConst_map_segalMorphism 2 β _ _ _) 0)
  exact ((congrArg gammaConst.toElement (key SegalGamma.fold)).trans
    (congrFun (gammaConst_map_fold _ _ _) 0)).trans (congrArg₂ (· + ·) (e 0).symm (e 1).symm)

/-- The value at the empty bordism of a field theory with values in a commutative monoid is
`0`. -/
theorem value_empty (Z : StructuredFieldTheory n E ((gammaConst n).obj (AddCommMonCat.of M))) :
    gammaConst.toElement (value Z (op (zeroIndex n))
      (PBordStrGamma.emptyObj (EuclideanSpace ℝ (Fin n)) E n n)) = 0 := by
  have key := MonoidalFunSanity.evalAt_map_apply SegalGamma.fromZero (op (zeroIndex n))
    (hasConstantPaths_discrete _)
    (StableStrTuple.empty (EuclideanSpace ℝ (Fin n)) E n 0 fun _ => IntSimplex.unitFamily 0 0) Z
  exact (congrArg (fun q => gammaConst.toElement (value Z (op (zeroIndex n)) q))
      (StableStrTuple.empty_gamma n (fun _ => IntSimplex.unitFamily 0 0)
        SegalGamma.fromZero.hom.toFun).symm).trans
    ((congrArg gammaConst.toElement key).trans (congrFun (gammaConst_map_fromZero _ _ _) 0))

end Monoid

section Nonzero

/-! ### Field theories that are not the zero theory -/

/-- In dimension zero an idempotent element `c` of a commutative monoid `M` gives a field theory
on the manifolds of dimension zero with an `(X, E)`-structure with values in `M`: its value at a
structured manifold is `c` when the manifold is not empty and `0` when it is empty. -/
theorem exists_value_nonempty (E : X → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 0)) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (EuclideanSpace ℝ (Fin 0)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 0)) E]
    {M : Type} [AddCommMonoid M] (c : M) (hc : c + c = c) :
    ∃ Z : StructuredFieldTheory 0 E ((gammaConst 0).obj (AddCommMonCat.of M)),
      ∀ p : NUpleSimplicialSpace.Obj
          ((PBordStrGamma (EuclideanSpace ℝ (Fin 0)) E 0 0).obj (1 : ℕ)),
        gammaConst.toElement (value Z (op (zeroIndex 0)) p) =
          open Classical in if (p.1.2 0).Nonempty then c else 0 :=
  ⟨symmMonoidalFun.ofNatTrans (PBordStrGamma.nonemptyTrans _ E 0 c hc), fun p =>
    congrArg gammaConst.toElement
      (value_ofNatTrans (PBordStrGamma.nonemptyTrans _ E 0 c hc) _ p)⟩

/-- Example in the setting of the source, and not the zero theory.  The target is the
commutative monoid `ℕ∞`, a symmetric monoidal complete Segal space with no direction.  For
every bundle `E` of rank zero, every point `x` of `X` and the frame `b` of the fibre over `x`,
there is a field theory whose value at the point with the structure of `b` is `⊤`, while its
value at the empty bordism is `0`. -/
theorem exists_value_point_eq_top (E : X → Type) [∀ x, NormedAddCommGroup (E x)]
    [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 0)) E)]
    [FiberBundle (EuclideanSpace ℝ (Fin 0)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 0)) E]
    (x : X) (b : OrthonormalBasis (Fin 0) ℝ (E x)) :
    IsSymmetricMonoidalComplete ((gammaConst 0).obj (AddCommMonCat.of ℕ∞)) ∧
      ∃ Z : StructuredFieldTheory 0 E ((gammaConst 0).obj (AddCommMonCat.of ℕ∞)),
        gammaConst.toElement (value Z (op (zeroIndex 0)) (PBordStrGamma.point x b)) = ⊤ ∧
          gammaConst.toElement (value Z (op (zeroIndex 0))
            (PBordStrGamma.emptyObj (EuclideanSpace ℝ (Fin 0)) E 0 0)) = 0 := by
  obtain ⟨Z, hZ⟩ := exists_value_nonempty E (⊤ : ℕ∞) (top_add _)
  refine ⟨isSymmetricMonoidalComplete_target 0 ℕ∞, Z, (hZ _).trans (if_pos ?_), value_empty Z⟩
  exact ⟨(((0, 0, ExtSimplex.vertex 0), (0, 0)), ⟨x, 0⟩),
    (PBordStrGamma.mem_point_graph x b _).2 ⟨rfl, fun i => i.elim0, rfl, by simp⟩⟩

/-- A field theory need not take the same value at all bordisms: on the framed manifolds of
dimension zero, with values in the extended natural numbers, some field theory has different
values at some bordism and at the empty bordism. -/
theorem exists_value_ne_value_empty :
    ∃ (Z : StructuredFieldTheory 0 (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 0)))
        ((gammaConst 0).obj (AddCommMonCat.of ℕ∞)))
      (p : NUpleSimplicialSpace.Obj ((PBordStrGamma (EuclideanSpace ℝ (Fin 0))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 0))) 0 0).obj (1 : ℕ))),
      gammaConst.toElement (value Z (op (zeroIndex 0)) p) ≠
        gammaConst.toElement (value Z (op (zeroIndex 0))
          (PBordStrGamma.emptyObj (EuclideanSpace ℝ (Fin 0))
            (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 0))) 0 0)) := by
  obtain ⟨-, Z, h1, h0⟩ := exists_value_point_eq_top
    (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 0))) PUnit.unit
    (EuclideanSpace.basisFun (Fin 0) ℝ)
  exact ⟨Z, _, by rw [h1, h0]; exact ENat.top_ne_zero⟩

/-! ### The field theory that counts points -/

/-- In dimension zero every element `c` of a commutative monoid `M` gives the field theory that
counts points: its value at a structured manifold of dimension zero, which is a finite set, is
the multiple of `c` by the number of its points. -/
theorem exists_value_eq_card_nsmul (E : X → Type) [∀ x, AddCommGroup (E x)]
    [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 0)) E)]
    [∀ x, TopologicalSpace (E x)] [FiberBundle (EuclideanSpace ℝ (Fin 0)) E]
    [VectorBundle ℝ (EuclideanSpace ℝ (Fin 0)) E] {M : Type} [AddCommMonoid M] (c : M) :
    ∃ Z : StructuredFieldTheory 0 E ((gammaConst 0).obj (AddCommMonCat.of M)),
      ∀ p : NUpleSimplicialSpace.Obj
          ((PBordStrGamma (EuclideanSpace ℝ (Fin 0)) E 0 0).obj (1 : ℕ)),
        (GraphInf.vertexPoints (p.1.2 0)).Finite ∧
          gammaConst.toElement (value Z (op (zeroIndex 0)) p) =
            (GraphInf.vertexPoints (p.1.2 0)).ncard • c :=
  ⟨symmMonoidalFun.ofNatTrans (PBordStrGamma.countTrans (EuclideanSpace ℝ (Fin 0)) E c),
    fun p => ⟨StableStrTuple.finite_vertexPoints p 0, congrArg gammaConst.toElement
      (value_ofNatTrans (PBordStrGamma.countTrans (EuclideanSpace ℝ (Fin 0)) E c) _ p)⟩⟩

/-- The standard example.  For every bundle `E` of rank zero there is a field theory with values
in the natural numbers, a symmetric monoidal complete target, whose value at every structured
point is `1`; by additivity its value at two points is `2`, so it is not a theory of an
idempotent. -/
theorem exists_value_point_eq_one (E : X → Type) [∀ x, NormedAddCommGroup (E x)]
    [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 0)) E)]
    [FiberBundle (EuclideanSpace ℝ (Fin 0)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 0)) E] :
    IsSymmetricMonoidalComplete ((gammaConst 0).obj (AddCommMonCat.of ℕ)) ∧
      ∃ Z : StructuredFieldTheory 0 E ((gammaConst 0).obj (AddCommMonCat.of ℕ)),
        (∀ (x : X) (b : OrthonormalBasis (Fin 0) ℝ (E x)),
          gammaConst.toElement (value Z (op (zeroIndex 0)) (PBordStrGamma.point x b)) = 1) ∧
        gammaConst.toElement (value Z (op (zeroIndex 0))
            (PBordStrGamma.emptyObj (EuclideanSpace ℝ (Fin 0)) E 0 0)) = 0 := by
  obtain ⟨Z, hZ⟩ := exists_value_eq_card_nsmul E (1 : ℕ)
  refine ⟨isSymmetricMonoidalComplete_target 0 ℕ, Z, fun x b => ?_, value_empty Z⟩
  have h : GraphInf.vertexPoints ((PBordStrGamma.point x b).1.2 0) =
      {((0 : ℕ → ℝ), fun i => i.elim0, ExtSimplex.vertex 0)} := by
    ext y
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hy⟩
      obtain ⟨h1, -⟩ := (PBordStrGamma.mem_point_graph x b z).1 hz
      exact Prod.ext h1 (Prod.ext (Subsingleton.elim _ _) hy)
    · rintro rfl
      exact ⟨⟨((((0 : ℕ → ℝ), fun i => i.elim0, ExtSimplex.vertex 0), (0, 0)), ⟨x, 0⟩),
        (PBordStrGamma.mem_point_graph x b _).2 ⟨rfl, fun i => i.elim0, rfl, by simp⟩, rfl⟩, rfl⟩
  rw [(hZ _).2, h, Set.ncard_singleton, one_smul]

end Nonzero

/-! ### Non-examples -/

/-- The assignment of `1` to every structured bordism is not a field theory with values in the
natural numbers: the empty bordism, the unit of disjoint union, has to go to `0`. -/
theorem not_exists_value_one (n : ℕ) (E : X → Type) [∀ x, AddCommGroup (E x)]
    [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
    [∀ x, TopologicalSpace (E x)] [FiberBundle (EuclideanSpace ℝ (Fin n)) E]
    [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E] :
    ¬ ∃ Z : StructuredFieldTheory n E ((gammaConst n).obj (AddCommMonCat.of ℕ)),
      ∀ K p, gammaConst.toElement (value Z K p) = 1 :=
  fun ⟨Z, h⟩ => absurd ((h _ _).symm.trans (value_empty Z)) one_ne_zero

/-- There is no field theory with values in the `Γ`-object without objects: the empty bordism
would have a value. -/
theorem isEmpty_of_empty_target (n : ℕ) (E : X → Type) [∀ x, AddCommGroup (E x)]
    [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
    [∀ x, TopologicalSpace (E x)] [FiberBundle (EuclideanSpace ℝ (Fin n)) E]
    [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E] :
    IsEmpty (StructuredFieldTheory n E ((Functor.const SegalGamma).obj
      (NUpleSimplicialSpace.const n (discrete.obj PEmpty)))) :=
  ⟨fun Z => PEmpty.elim (value Z (op (zeroIndex n))
    (PBordStrGamma.emptyObj (EuclideanSpace ℝ (Fin n)) E n n))⟩

/-! ### The notion -/

/-- The field theories on bordisms with an `(X, E)`-structure are the objects of the higher
category of symmetric monoidal functors from these bordisms to the target. -/
theorem eq_obj_symmMonoidalFun (n : ℕ) (E : X → Type) [∀ x, AddCommGroup (E x)]
    [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
    [∀ x, TopologicalSpace (E x)] [FiberBundle (EuclideanSpace ℝ (Fin n)) E]
    [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E] (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) :
    StructuredFieldTheory n E C =
      (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) C).Obj :=
  rfl

/-- When `X` is a point and `E` the trivial bundle with fibre `ℝ^n`, the structures are the
`n`-framings, and the field theories are the symmetric monoidal functors from the framed
bordisms. -/
theorem trivial_eq_symmMonoidalFunctor_framed (n : ℕ)
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) :
    StructuredFieldTheory n (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) C =
      SymmMonoidalFunctor (PBordFrGamma n n) C :=
  rfl

/-- The structure on bordisms of dimension one: the interval from the oriented point to itself
with its two orientations. The tautological field theory tells the two `1`-morphisms apart. -/
theorem value_id_interval_ne_value_id_interval_neg :
    value (symmMonoidalFun.ofNatTrans (𝟙 _) :
        StructuredFieldTheory 1 (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1)))
          (PBordStrGamma (EuclideanSpace ℝ (Fin 1))
            (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) 1 1))
        (op fun _ => ⦋1⦌) (cubeCell PUnit.unit (EuclideanSpace.basisFun (Fin 1) ℝ)) ≠
      value (symmMonoidalFun.ofNatTrans (𝟙 _) :
        StructuredFieldTheory 1 (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1)))
          (PBordStrGamma (EuclideanSpace ℝ (Fin 1))
            (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) 1 1))
        (op fun _ => ⦋1⦌) (cubeCell PUnit.unit
          ((EuclideanSpace.basisFun (Fin 1) ℝ).map (LinearIsometryEquiv.neg ℝ))) := by
  intro h
  have h1 := congrArg (fun b : OrthonormalBasis (Fin 1) ℝ (EuclideanSpace ℝ (Fin 1)) => b 0 0)
    (value_id_cubeCell_injective (E := Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1)))
      PUnit.unit h)
  simp at h1
  linarith

end StructuredFieldTheorySanity

end HigherBord
