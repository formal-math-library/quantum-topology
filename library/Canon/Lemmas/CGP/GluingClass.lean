/-
The class of a gluing of decorated cobordisms on paths through the seam.
-/
import Canon.CGP.CobordismGluing
import Canon.Lemmas.AlgebraicTopology.RelativePath

/-!
# The class of a gluing on paths through the seam

The class of a gluing of decorated cobordisms is the restriction of a class relative to the base
points of the three surfaces.  So its value on a path which runs in the first piece from a base
point of the incoming surface to a base point of the middle surface, and then in the second piece
from this base point to a base point of the outgoing surface, is the sum of the values of the
classes of the two pieces on the two parts of the path.

## Main results

* `AlgebraicTopology.relativeCohomology.evalPath_trans`,
  `AlgebraicTopology.relativeCohomology.evalPath_congr`: the value of a relative class on a
  product of paths between base points, and on paths which are equal as maps.
* `CGP.DecoratedCobordism.IsGluing.exists_evalPath_add`: the values add along a path through the
  seam.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB Set

namespace AlgebraicTopology

namespace relativeCohomology

universe u v w

variable (R : Type w) [CommRing R] {X : Type u} [TopologicalSpace X] (A : Type v)
  [AddCommGroup A] [Module R A] (T : Set X)

/-- The value of a relative class on a product of paths between points of `T` is the sum of the
values. -/
theorem evalPath_trans {x y z : X} (hx : x ∈ T) (hy : y ∈ T) (hz : z ∈ T) (γ : Path x y)
    (γ' : Path y z) (c : relativeCohomology R X A T 1) :
    evalPath R A T hx hz (γ.trans γ') c = evalPath R A T hx hy γ c + evalPath R A T hy hz γ' c := by
  induction c using Submodule.Quotient.induction_on with
  | H φ => exact SingularCochain.map_ofPath_trans (relativeCocycles_mem_oneCocycles T φ) γ γ'

/-- Two paths between points of `T` which are equal as maps, possibly with ends that are only
propositionally equal, have the same value. -/
theorem evalPath_congr {x y x' y' : X} (hx : x ∈ T) (hy : y ∈ T) (hx' : x' ∈ T) (hy' : y' ∈ T)
    (γ : Path x y) (γ' : Path x' y') (h : ∀ s, γ s = γ' s) (c : relativeCohomology R X A T 1) :
    evalPath R A T hx hy γ c = evalPath R A T hx' hy' γ' c := by
  obtain rfl : x = x' := by rw [← γ.source, h 0, γ'.source]
  obtain rfl : y = y' := by rw [← γ.target, h 1, γ'.target]
  rw [Path.ext (funext h)]

end relativeCohomology

end AlgebraicTopology

namespace CGP

namespace DecoratedCobordism

variable {r : ℕ} [NeZero r] {S S' S'' : DecoratedSurface r}

/-- **The values of the classes add along a path through the seam.**  For a gluing `X` of `M₁`
and `M₂` there are gluing maps `j₁` and `j₂` of the bordisms such that, for a path `δ₁` in the
complement of the graph of `M₁` from a base point of the incoming end to the base point over a
point `y` of the middle surface, and a path `δ₂` in the complement of the graph of `M₂` from
the base point over `y` to a base point of the outgoing end, the image of `δ₁` followed by the
image of `δ₂` is a path in the complement of the graph of `X`, between base points of its two
ends, on which the value of the class of `X` is the sum of the values of the classes of `M₁`
on `δ₁` and of `M₂` on `δ₂`. -/
theorem IsGluing.exists_evalPath_add {M₁ : DecoratedCobordism S S'}
    {M₂ : DecoratedCobordism S' S''} {X : DecoratedCobordism S S''} (h : M₁.IsGluing M₂ X) :
    ∃ (j₁ : M₁.toBordismB.carrier → X.toBordismB.carrier)
      (j₂ : M₂.toBordismB.carrier → X.toBordismB.carrier),
      BordismB.IsGluing M₁.toBordismB M₂.toBordismB X.toBordismB j₁ j₂ ∧
      ∀ {a b : ↥(M₁.graph.support)ᶜ} {b' d : ↥(M₂.graph.support)ᶜ}
        (ha : a ∈ M₁.graph.basePoints) (hb : b ∈ M₁.graph.basePoints)
        (hb' : b' ∈ M₂.graph.basePoints) (hd : d ∈ M₂.graph.basePoints) (δ₁ : Path a b)
        (δ₂ : Path b' d) (y : S'.surface.carrier),
        (a : M₁.toBordismB.carrier) ∈ M₁.toBordismB.inEnd '' range S.base →
        (b : M₁.toBordismB.carrier) = M₁.toBordismB.outEnd y →
        (b' : M₂.toBordismB.carrier) = M₂.toBordismB.inEnd y →
        (d : M₂.toBordismB.carrier) ∈ M₂.toBordismB.outEnd '' range S''.base →
        ∃ (a' d' : ↥(X.graph.support)ᶜ) (ha' : a' ∈ X.graph.basePoints)
          (hd' : d' ∈ X.graph.basePoints) (δ : Path a' d'),
          (∀ t : unitInterval, (δ t : X.toBordismB.carrier) =
            if h : (t : ℝ) ≤ 1 / 2 then
              j₁ (δ₁ ⟨2 * t, (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1, h⟩⟩)
            else j₂ (δ₂ ⟨2 * t - 1,
              unitInterval.two_mul_sub_one_mem_iff.2 ⟨(not_le.1 h).le, t.2.2⟩⟩)) ∧
          relativeCohomology.evalPath ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ ha' hd' δ
              X.cohomologyClass =
            relativeCohomology.evalPath ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ ha hb δ₁
                M₁.cohomologyClass +
              relativeCohomology.evalPath ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ hb' hd δ₂
                M₂.cohomologyClass := by
  obtain ⟨j₁, j₂, hj, -, -, -, ⟨c, ⟨ι₁, hι₁, hv₁, hm₁⟩, ⟨ι₂, hι₂, hv₂, hm₂⟩, ⟨ι, hι, hv, hm⟩⟩,
    -⟩ := h
  refine ⟨j₁, j₂, hj, ?_⟩
  intro a b b' d ha hb hb' hd δ₁ δ₂ y hay hby hb'y hdy
  obtain ⟨ε, hε, hin⟩ := hj.exists_inCollar
  obtain ⟨ε', hε', hout⟩ := hj.exists_outCollar
  have hzero : ((Manifold.halfLineMk 0 : EuclideanHalfSpace 1).1 : EuclideanSpace ℝ (Fin 1)) 0
      = 0 := by
    simp [Manifold.halfLineMk]
  -- the seam: the two base points over `y` have the same image
  have hseam : ι₁ b = ι₂ b' := by
    refine Subtype.ext ?_
    rw [hv₁, hv₂, hby, hb'y]
    exact (hj.eq_iff _ _).2 ⟨y, rfl, rfl⟩
  -- the ends of the path are base points of the gluing
  have ha' : ι₁ a ∈ X.graph.basePoints := by
    obtain ⟨x, hx, hxa⟩ := hay
    refine Or.inl ⟨x, hx, ?_⟩
    rw [hv₁, ← hxa]
    exact (hin (Manifold.halfLineMk 0, x) (by rw [hzero]; exact hε)).symm
  have hd' : ι₂ d ∈ X.graph.basePoints := by
    obtain ⟨x, hx, hxd⟩ := hdy
    refine Or.inr ⟨x, hx, ?_⟩
    rw [hv₂, ← hxd]
    exact (hout (Manifold.halfLineMk 0, x) (by rw [hzero]; exact hε')).symm
  refine ⟨ι₁ a, ι₂ d, ha', hd',
    (δ₁.map ι₁.continuous).trans ((δ₂.map ι₂.continuous).cast hseam rfl), ?_, ?_⟩
  · intro t
    rw [Path.trans_apply]
    split_ifs with ht
    · exact hv₁ _
    · exact hv₂ _
  · rw [← hm, ← hm₁, ← hm₂, relativeCohomology.evalPath_map, relativeCohomology.evalPath_map,
      relativeCohomology.evalPath_map]
    rw [relativeCohomology.evalPath_congr ℤ _ _ (hι ha') (hι hd') (hι₁ ha) (hι₂ hd) _
        ((δ₁.map ι₁.continuous).trans ((δ₂.map ι₂.continuous).cast hseam rfl))
        (fun s => Subtype.ext (hv _)) c,
      relativeCohomology.evalPath_trans ℤ _ _ (hι₁ ha) (hι₁ hb) (hι₂ hd)]
    congr 1

end DecoratedCobordism

end CGP
