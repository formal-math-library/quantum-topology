import Canon.Bordism.Higher.ColouredBoundary
import Canon.HigherCat.DwyerKan
import Canon.HigherCat.LoopGamma
import Canon.HigherCat.MonoidalFun
import Canon.Lemmas.Bordism.Higher.GraphBox
import Canon.Lemmas.Bordism.Higher.HalfCircle
import Canon.Lemmas.Bordism.Higher.StrBox
import Canon.Lemmas.Bordism.Higher.StrHomeomorph
import Canon.Lemmas.HigherCat.ValueArrow

/-!
# The point with its coloured boundary, as a 1-morphism

By the cobordism hypothesis for manifolds with singularities, a field theory on the bordisms
with coloured boundary is determined by its value at the point and by one 1-morphism from the
unit to that value, the boundary condition.  The 1-morphism is the value at the interval with
one end coloured: a bordism from the empty manifold to the point.

In the model of the bordisms with coloured boundary (`Canon.Bordism.Higher.ColouredBoundary`)
the point is thickened by its normal directions.  The interval with a coloured end is the part in
the half-space of a graph over the open cube: over the two intervals `[0, 1/4] ≤ [3/4, 1]` of the
direction `0`, and the unit interval of every other direction, the coordinate `v` in `ℝ` is
`t_0 - 1/2`.  It is negative over the first interval, so the source is empty, and positive over
the second, so the target is the whole cube, and it vanishes at the height `1/2`, which is the
coloured boundary.

## Main definitions

* `HigherBord.StrSimplex.graphBox I L c x g`: the graph of `t ↦ L t - c` over the box spanned by
  intervals `I`, sent to the point `x`, with the constant trivialisation `g`.
* `HigherBord.PBordStrBdryGamma.colouredPoint x b`: the interval with one coloured end, with the
  structure of an orthonormal frame `b` of the fibre of `E` over `x`, an arrow of the bordisms
  with coloured boundary.
* `HigherBord.HasBoundaryArrow Zb x b f`: the functor `Zb` on the bordisms with coloured boundary
  has the arrow `f` as its boundary condition at the frame `b`: as an arrow between its values at
  the empty manifold and at the point, its value at the interval with one coloured end is
  equivalent to `f`.
-/

open CategoryTheory Opposite Bundle Simplicial

namespace HigherBord

section GraphBox

variable {n : ℕ} {k : Fin (n + 1) → ℕ}

/-- The graph of the affine function `t ↦ L t - c` over the box spanned by intervals `I` in
`ℝ^(n+1)`, embedded in `ℝ × ℝ^(n+1)`, as an `(n+1)`-dimensional bordism with the intervals
`I`. -/
noncomputable def PBordSimplex.graphBox (I : ∀ i, IntSimplex (k i) 0)
    (L : (Fin (n + 1) → ℝ) →L[ℝ] ℝ) (c : ℝ) : PBordSimplex 1 (n + 1) (n + 1) k 0 where
  I := I
  M := {x : Total 1 (n + 1) 0 | x.2 ∈ boxFamily I ∧ x.1 0 = L x.2.1 - c}
  subset_box _ hx := hx.1
  isBounded := isBounded_fst_graphBox L I c
  isClosed _ hx hbox := mem_graphBox_of_mem_closure L I c hx hbox
  proper _ hK hKc :=
    isCompact_inter_preimage_of_isBounded (isBounded_fst_graphBox L I c)
      (fun _ hx hbox => mem_graphBox_of_mem_closure L I c hx hbox) hK hKc
  submersion x hx := isSubmersiveOnAt_graphBox_simplexProj L I c x hx.1 hx.2
  cut_submersive i _ x hx _ _ := isSubmersiveOnAt_graphBox_cutProj L I c i x hx.1 hx.2

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]

/-- The trivialisation of the tangent spaces of the graph by a linear isomorphism `g` from
`ℝ^(n+1)` to a fibre: a tangent vector goes to the image under `g` of its component in
`ℝ^(n+1)`. -/
noncomputable def PBordSimplex.graphBoxTriv (I : ∀ i, IntSimplex (k i) 0)
    (L : (Fin (n + 1) → ℝ) →L[ℝ] ℝ) (c : ℝ) {x : X} (g : (Fin (n + 1) → ℝ) ≃ₗ[ℝ] E x)
    (y : (PBordSimplex.graphBox I L c).M) :
    verticalSpace (PBordSimplex.graphBox I L c).M y.1 ≃ₗ[ℝ] E x where
  toFun u := g u.1.2
  map_add' u w := g.map_add u.1.2 w.1.2
  map_smul' a u := g.map_smul a u.1.2
  invFun e := ⟨(fun _ => L (g.symm e), g.symm e),
    (mem_verticalSpace_graphBox L I c y.2 _).2 rfl⟩
  left_inv u := by
    have hu := (mem_verticalSpace_graphBox L I c y.2 u.1).1 u.2
    refine Subtype.ext (Prod.ext (funext fun i => ?_) (g.symm_apply_apply u.1.2))
    show L (g.symm (g u.1.2)) = u.1.1 i
    rw [g.symm_apply_apply, Fin.fin_one_eq_zero i]
    exact hu.symm
  right_inv e := g.apply_symm_apply e

variable [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]

/-- The graph of `t ↦ L t - c` over the box spanned by intervals `I`, as a bordism with an
`(X, E)`-structure: all of it is sent to the point `x` of `X`, and a tangent vector to the image
under `g` of its component in `ℝ^(n+1)`. -/
noncomputable def StrSimplex.graphBox (I : ∀ i, IntSimplex (k i) 0)
    (L : (Fin (n + 1) → ℝ) →L[ℝ] ℝ) (c : ℝ) (x : X) (g : (Fin (n + 1) → ℝ) ≃ₗ[ℝ] E x) :
    StrSimplex F E 1 (n + 1) (n + 1) k 0 :=
  StrSimplex.ofContinuous (PBordSimplex.graphBox I L c) (fun _ => x) continuous_const
    (fun y => PBordSimplex.graphBoxTriv I L c g y)
    ((FiberBundle.continuous_totalSpaceMk F E x).comp
      (g.toLinearMap.continuous_of_finiteDimensional.comp
        (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))))

/-- The graph of an affine function over a box crosses the hyperplane of `ℝ^∞` transversally,
also inside the cuts, as soon as the function grows or falls in the direction `0` and none of
its zeros lies over an interval of that direction. -/
theorem StrSimplex.isTransverse_graphBox (I : ∀ i, IntSimplex (k i) 0)
    (L : (Fin (n + 1) → ℝ) →L[ℝ] ℝ) (c : ℝ) (x : X) (g : (Fin (n + 1) → ℝ) ≃ₗ[ℝ] E x)
    (hL : L (Pi.single 0 1) ≠ 0)
    (hc : ∀ t j, L t = c →
      t 0 < (I 0).a j (ExtSimplex.vertex 0) ∨ (I 0).b j (ExtSimplex.vertex 0) < t 0) :
    GraphInf.IsTransverse I (StrSimplex.graphBox (F := F) I L c x g).graphInf := by
  have key : ∀ q : verticalBundle (PBordSimplex.graphBox I L c).M,
      ∃ z' ∈ (StrSimplex.graphBox (F := F) I L c x g).graphInf,
        z'.1.1 = q.1.1.toInf ∧ z'.1.2.1 0 ≠ 0 ∧ z'.1.2.2 = Pi.single 0 1 := by
    intro q
    refine ⟨_, ⟨⟨(q.1.1, (fun _ => L (Pi.single 0 1), Pi.single 0 1)), q.2.1,
      (mem_verticalSpace_graphBox L I c q.2.1 _).2 rfl⟩, rfl⟩, rfl, ?_, rfl⟩
    show extendZero 1 (fun _ => L (Pi.single 0 1)) 0 ≠ 0
    rw [extendZero_one_zero]
    exact hL
  refine ⟨fun z hz _ => ?_, fun i j z hz h0 h1 h2 => ?_⟩
  · obtain ⟨q, rfl⟩ := hz
    obtain ⟨z', hz', hpt, hne, -⟩ := key q
    exact ⟨z', hz', hpt, hne⟩
  · obtain ⟨q, rfl⟩ := hz
    by_cases hi : i = 0
    · subst hi
      have hv : q.1.1.1 0 = 0 := (extendZero_one_zero q.1.1.1).symm.trans h0
      have heq : q.1.1.1 0 = L q.1.1.2.1 - c := q.2.1.2
      have h1' : (I 0).a j q.1.1.2.2 ≤ q.1.1.2.1 0 := h1
      have h2' : q.1.1.2.1 0 ≤ (I 0).b j q.1.1.2.2 := h2
      rw [Subsingleton.elim q.1.1.2.2 (ExtSimplex.vertex 0)] at h1' h2'
      rcases hc q.1.1.2.1 j (by linarith) with h | h <;> exfalso <;> linarith
    · obtain ⟨z', hz', hpt, hne, h2'⟩ := key q
      refine ⟨z', hz', hpt, hne, fun i' hi' => ?_⟩
      rw [h2']
      refine Pi.single_eq_of_ne ?_ 1
      rintro rfl
      exact hi (Fin.le_zero_iff.1 hi')

end GraphBox

variable {n : ℕ} {X : Type} [TopologicalSpace X] {E : X → Type}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin (n + 1))) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin (n + 1))) E]
  [VectorBundle ℝ (EuclideanSpace ℝ (Fin (n + 1))) E]

/-- The interval with one coloured end, with the `(X, E)`-structure of a point `x` of `X` and an
orthonormal basis `b` of the fibre of `E` over `x`: a 1-morphism of the bordisms with coloured
boundary from the empty manifold to the point with that structure.

Its intervals are `[0, 1/4] ≤ [3/4, 1]` in the direction `0` and `[0, 1]` in each of the other
`n` directions, so it is a vertex of the level `(1, 0, …, 0)`.  It is the part with `v ≥ 0` of the
points `(v, t)` of `ℝ × ℝ^(n+1)` with `t` in the open cube and `v = t_0 - 1/2`, the first
coordinate of `ℝ^∞` being `v`.  So it has no point over the first interval, and over the second
it is the whole cube, the point thickened by its normal directions.  Its coloured boundary is
the height `t_0 = 1/2`, a point thickened by `n` directions, between the two intervals.  The
constant map to `x` and the isomorphism from each tangent space onto the fibre over `x` that
sends the vector over the `i`-th coordinate vector to the `i`-th vector of the basis are its
structure.  So the first vector of the frame points into the bordism at the coloured boundary.

A field theory with a boundary condition sends it to the 1-morphism from the unit to the value at
the point that encodes the boundary condition.

See more: lurie-classification-tft-cobordism-hypothesis p.104
See more: lurie-classification-tft-cobordism-hypothesis p.103
Convention: Lurie's 1-morphism 1 → C is the value on this half-open interval: embedded as v = t₀ − 1/2 ≥ 0 in the model of Calaque and Scheimbauer, thickened by the other n directions; x, b give the structure, with the first frame vector the inward normal at the coloured end. -/
noncomputable def PBordStrBdryGamma.colouredPoint (x : X)
    (b : OrthonormalBasis (Fin (n + 1)) ℝ (E x)) :
    HigherCat.NUpleSimplicialSpace.Obj
      ((HigherCat.NUpleSimplicialSpace.curry
        ((PBordStrBdryGamma (EuclideanSpace ℝ (Fin (n + 1))) E (n + 1) (n + 1)).obj
          (1 : ℕ))).obj (op ⦋1⦌)) :=
  let I : ∀ i : Fin (n + 1),
      IntSimplex (((HigherCat.consFunctor n).obj (⦋1⦌, HigherCat.zeroIndex n)) i).len 0 :=
    Fin.cases
      (IntSimplex.constPair 0 0 (1 / 4) (3 / 4) 1 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num))
      (fun _ => IntSimplex.unitFamily 0 0)
  let σ : StrSimplex (EuclideanSpace ℝ (Fin (n + 1))) E 1 (n + 1) (n + 1) _ 0 :=
    StrSimplex.graphBox I (ContinuousLinearMap.proj 0) (1 / 2) x
      ((WithLp.linearEquiv 2 ℝ (Fin (n + 1) → ℝ)).symm.trans b.repr.symm.toLinearEquiv)
  ⟨(I, fun _ => σ.graphInf ∩ GraphInf.halfSpace (EuclideanSpace ℝ (Fin (n + 1))) E (n + 1) 0),
    ⟨(I, fun _ => σ.graphInf), ⟨1, fun _ => ⟨σ, rfl, rfl⟩⟩, Subsingleton.pairwise⟩, rfl,
    fun _ => StrSimplex.isTransverse_graphBox I _ (1 / 2) x _ (by simp) (by
      intro t j ht
      rw [ContinuousLinearMap.proj_apply] at ht
      rw [ht]
      fin_cases j
      · right
        show (1 / 4 : ℝ) < 1 / 2
        norm_num
      · left
        show (1 / 2 : ℝ) < 3 / 4
        norm_num),
    fun _ => rfl⟩

/-- The symmetric monoidal functor `Zb` on the bordisms with coloured boundary, with values in
the functor `B` from Segal's category, has the arrow `f` of `B⟨1⟩`, from a unit object `u` to an
object `c`, as its boundary condition at the orthonormal basis `b` of the fibre of `E` over `x`.

The object `u` is a unit object: it lies in the path component of the image of an object of `B⟨0⟩`
under `⟨0⟩ ⟶ ⟨1⟩`.  The objects `u` and `c` are the values of `Zb` at the source and at the target
of the interval with one coloured end and the structure of `b`, the empty manifold and the point.
The arrow `e` from `u` to `c` is the value of `Zb` at that interval
(`HigherCat.symmMonoidalFun.IsArrowValue`), and it is equivalent to `f` in the `n`-uple space of
the arrows from `u` to `c`, so with both ends held fixed.

Along the frame `b` a framed bordism is one with an `(X, E)`-structure, so that `Zb` gives a framed
theory with a framed boundary.  Such a theory amounts to the object `c` and the arrow `f` from the
unit to it, without any equivariance.

See more: lurie-classification-tft-cobordism-hypothesis p.104
See more: lurie-classification-tft-cobordism-hypothesis p.103
Convention: the page's framed variation, so 1 → C without equivariance, for the framed theory that Zb gives at one frame b; equivariance in b is no part of it. u is the unit up to a path; the ends are the values at ∅ and the point on the nose. B: any Γ-object; the source's is symmetric monoidal complete. -/
def HasBoundaryArrow {B : HigherCat.SegalGamma ⥤ HigherCat.NUpleSimplicialSpace.{0} (n + 1)}
    (Zb : (HigherCat.symmMonoidalFun
      (PBordStrBdryGamma (EuclideanSpace ℝ (Fin (n + 1))) E (n + 1) (n + 1)) B).Obj)
    (x : X) (b : OrthonormalBasis (Fin (n + 1)) ℝ (E x)) {u c : (B.obj (1 : ℕ)).Obj}
    (f : ((B.obj (1 : ℕ)).homSpace u c).Obj) : Prop :=
  (∃ w : (B.obj (0 : ℕ)).Obj, SSet.π₀.mk (HigherCat.gammaBase B w (1 : ℕ)) = SSet.π₀.mk u) ∧
    ∃ e : ((B.obj (1 : ℕ)).homSpace u c).Obj,
      HigherCat.symmMonoidalFun.IsArrowValue Zb (PBordStrBdryGamma.colouredPoint x b) e ∧
        HigherCat.IsEquivalentObj ((B.obj (1 : ℕ)).homSpace u c) e f

end HigherBord
