import Canon.Bordism.Higher.ColouredPoint
import Canon.Bordism.Higher.FramedBoundary
import Canon.CobordismProgram.UnitSourceArrows
import Canon.Lemmas.HigherCat.GammaOfFun
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The framed half-interval

The framed bordisms with free boundary in dimension `n + 1` are the framed bordisms whose
boundary may have a coloured part along which the first `n` vectors of the frame are tangent and
the last one points inward.  The standard half-interval is the 1-morphism from the empty object
to a point with one free end, thickened by the other `n` directions; the framing convention makes
its frame the coordinate vectors `∂_1, …, ∂_n, ∂_0`, the direction `0` of the interval last.
Evaluation at it is the map that the framed cobordism hypothesis with boundary conditions is
about.

## Main definitions

* `CobordismProgram.freeBoundaryBord n`: the framed bordisms with free boundary of dimension
  `n + 1`, extended down to points.
* `CobordismProgram.halfInterval n`: the standard framed half-interval.
* `CobordismProgram.evalHalfInterval n C`: evaluation of functors at it, a map into the space of
  1-morphisms with source identified with the unit.
-/

open CategoryTheory Simplicial Opposite Bundle

namespace CobordismProgram

open HigherCat HigherBord

/-- The `Γ`-object `HigherBord.PBordFrBdryGamma n (n + 1)` of framed bordisms with free
boundary of dimension `n + 1`, extended down to points, with as many directions as the
dimension.  Its cells are framed bordisms in `ℝ^∞ × ℝ^(n+1)` cut down to the half-space `0 ≤ x_0`
of `ℝ^∞`; the part on the hyperplane is the free boundary, transverse to the cuts, and along it
the framing is a framing of this part followed by the inward direction.

See more: lurie-classification-tft-cobordism-hypothesis p.104
See more: lurie-classification-tft-cobordism-hypothesis p.103
Convention: the framed variation of Example 4.3.22 in the model of Calaque–Scheimbauer, not completed; the free boundary is the part on the hyperplane x₀ = 0, whose first n frame vectors are tangent and whose last frame vector points inward. -/
noncomputable def freeBoundaryBord (n : ℕ) :
    SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1) :=
  PBordFrBdryGamma n (n + 1)

/-- The bordism with coloured boundary of a cell of single framed bordisms with free boundary:
the cell itself, without the condition on the frame along the free boundary. -/
def freeBoundaryBord.toColoured {n : ℕ} {K : (Fin (n + 1) → SimplexCategory)ᵒᵖ}
    {L : SimplexCategoryᵒᵖ} (p : (((freeBoundaryBord n).obj (1 : ℕ)).obj K).obj L) :
    (((PBordStrBdryGamma (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) (n + 1)).obj (1 : ℕ)).obj
        K).obj L :=
  p.1

/-- The frame of the half-interval, indexed by the coordinates of the interval: the direction `0`
carries the last vector of the standard basis and the direction `i + 1` the `i`-th one. -/
noncomputable def halfIntervalFrame (n : ℕ) :
    OrthonormalBasis (Fin (n + 1)) ℝ (EuclideanSpace ℝ (Fin (n + 1))) :=
  (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).reindex (finRotate (n + 1))

/-- The last coordinate of a combination of the frame is the coefficient of the direction
`0`. -/
theorem sum_halfIntervalFrame_last (n : ℕ) (u : Fin (n + 1) → ℝ) :
    (∑ i, u i • halfIntervalFrame n i) (Fin.last n) = u 0 := by
  have h : ∀ i, (halfIntervalFrame n i) (Fin.last n) = if i = 0 then 1 else 0 := by
    intro i
    rw [halfIntervalFrame, OrthonormalBasis.reindex_apply, EuclideanSpace.basisFun_apply,
      PiLp.single_apply]
    refine if_congr ?_ rfl rfl
    rw [Equiv.eq_symm_apply, finRotate_last, eq_comm]
  simp [h]

/-- The standard framed half-interval: the interval with one free end as a 1-morphism from the
empty object to one framed point.  It is the interval with a coloured end
(`HigherBord.PBordStrBdryGamma.colouredPoint`), the part `1/2 ≤ t_0` of the open cube at the
height `x_0 = t_0 - 1/2` over the intervals `[0, 1/4] ≤ [3/4, 1]` of the direction `0`, with the
frame `∂_1, …, ∂_n, ∂_0`: at the free end `t_0 = 1/2` the first `n` vectors are tangent to the
boundary and the last one points inward.

See more: lurie-classification-tft-cobordism-hypothesis p.97
See more: lurie-classification-tft-cobordism-hypothesis p.104
Convention: the cone on a framed point with its vertex free, the 1-morphism ∅ → point on which a theory takes datum (2) of Example 4.3.22, framed variation; the interval runs from the empty object at small t₀ to the point, with frame (∂₁, …, ∂ₙ, ∂₀), the free boundary's coordinates followed by the inward direction; so the end point carries this frame, not always the identity one. -/
noncomputable def halfInterval (n : ℕ) :
    (((freeBoundaryBord n).obj (1 : ℕ)).obj (op (arrowIndex n))) _⦋0⦌ :=
  ⟨PBordStrBdryGamma.colouredPoint (X := PUnit)
      (E := Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) PUnit.unit (halfIntervalFrame n),
    fun _ => by
      rintro z ⟨⟨⟨⟨y, v⟩, hy, hv⟩, rfl⟩, -⟩ -
      have hl := (mem_verticalSpace_graphBox _ _ _ hy _).1 hv
      have e : extendZero 1 v.1 0 = v.1 0 := extendZero_one_zero v.1
      show SignType.sign _ = SignType.sign (extendZero 1 v.1 0)
      rw [e, hl]
      refine congrArg SignType.sign ?_
      show (halfIntervalFrame n).repr.symm (WithLp.toLp 2 v.2) (Fin.last n) = v.2 0
      rw [← OrthonormalBasis.sum_repr_symm]
      exact sum_halfIntervalFrame_last n v.2⟩

/-- The source of the half-interval as an object of the value at `⟨0⟩`: the empty tuple over the
intervals of the source. -/
noncomputable def halfIntervalEmptyEnd (n : ℕ) : ((freeBoundaryBord n).obj (0 : ℕ)).Obj :=
  NUpleSimplicialSpace.objMap
    ((freeBoundaryBord n).map (SegalGamma.ofFun (m' := 0) ![0]))
    ((sourceMap ((freeBoundaryBord n).obj (1 : ℕ))).app _ (halfInterval n))

/-- The source of the half-interval is the empty object: the image of its empty end in the value
at `⟨1⟩`. -/
theorem sourceMap_halfInterval (n : ℕ) :
    (sourceMap ((freeBoundaryBord n).obj (1 : ℕ))).app _ (halfInterval n) =
      (unitMap (freeBoundaryBord n)).app _ (halfIntervalEmptyEnd n) := by
  refine Subtype.ext (Subtype.ext (Prod.ext rfl (funext fun j => ?_)))
  refine Eq.trans (b := ∅) (Set.eq_empty_of_forall_notMem ?_)
    (Set.eq_empty_of_forall_notMem ?_).symm
  · rintro z ⟨⟨hg, hz⟩, hbox⟩
    obtain ⟨⟨⟨y, v⟩, hy, _hv⟩, rfl⟩ := hg
    have h : y.2.1 0 < 1 / 4 := (hbox 0).2
    have h0 : 0 ≤ extendZero 1 y.1 0 := hz
    rw [extendZero_one_zero] at h0
    have heq : y.1 0 = y.2.1 0 - 1 / 2 := hy.2
    linarith
  · intro z hz
    obtain ⟨β, -⟩ := Set.mem_iUnion.1 hz
    exact Fin.elim0 β

/-- Evaluation of the field theories with free boundary at the standard framed half-interval: the
map from the space of symmetric monoidal functors from the framed bordisms with free boundary to
`C`, into the space of 1-morphisms of `C` with source identified with the unit.  A functor goes
to its value at the half-interval, with the identification that it carries of the source of this
value, through its value at the empty object, with the unit.

See more: lurie-classification-tft-cobordism-hypothesis p.104
Convention: evaluation on the spaces of objects (levels (0, …, 0)), the ∞-groupoids when the functors form one; its composite with the projection to 1-morphisms is `symmMonoidalFun.evalAt` at the half-interval, and its paths are the functor's coherence at the source and at the unit; C is any small Γ-object, as for evaluation at the point. -/
noncomputable def evalHalfInterval (n : ℕ) (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1)) :
    (symmMonoidalFun (freeBoundaryBord n) C).core ⟶ unitSourceArrows C :=
  unitSourceEval C (halfInterval n) (halfIntervalEmptyEnd n) (sourceMap_halfInterval n)

end CobordismProgram
