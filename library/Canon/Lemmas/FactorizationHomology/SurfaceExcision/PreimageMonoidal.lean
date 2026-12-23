/-
Symmetric monoidal functors on surfaces, evaluated on the preimages of intervals.
-/
import Canon.FactorizationHomology.SurfacePreimage
import Canon.Lemmas.FactorizationHomology.MfldOperad
import Canon.Lemmas.FactorizationHomology.SurfaceExcision.DisjointUnionOpens

/-!
# The preimage functor of a function on a surface is symmetric monoidal

The preimage functor of a continuous function on a surface sends disjoint unions of intervals to
disjoint unions of surfaces, so a symmetric monoidal functor on surfaces gives one on the
intervals.

## Main results

* `FactorizationHomology.Mfld2Op.isSymMonFunctor_preimage`
* `FactorizationHomology.Mfld2Op.isSymMonFunctor_preimage_comp`
-/

universe u

open CategoryTheory Simplicial Opposite Set InfinityCat

noncomputable section

namespace FactorizationHomology

namespace Mfld2Op

variable {s : Bool}

/-- The preimage functor of a continuous function on a surface sends coCartesian edges to
coCartesian edges. -/
theorem isSymMonFunctor_preimage (M : Surface.{u} s) (J : Set ℝ) (p : C(M, ℝ))
    (hp : ∀ x, p x ∈ J) :
    IsSymMonFunctor (IntervalOp.{u} J).2 (Mfld2Op.{u} s).2 (preimage M J p hp).1.1 :=
  (preimage M J p hp).1.2.1

/-- A symmetric monoidal functor on surfaces, evaluated on the preimages of disc-like open
subsets, is a symmetric monoidal functor. -/
theorem isSymMonFunctor_preimage_comp {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}}
    {G : (Mfld2Op.{u} s).1 ⟶ V} (hG : IsSymMonFunctor (Mfld2Op.{u} s).2 q G)
    (M : Surface.{u} s) (J : Set ℝ) (p : C(M, ℝ)) (hp : ∀ x, p x ∈ J) :
    IsSymMonFunctor (IntervalOp.{u} J).2 q ((preimage M J p hp).1.1 ≫ G) :=
  have h := isSymMonFunctor_preimage M J p hp
  ⟨by rw [Category.assoc, hG.1, h.1], fun e he => hG.2 _ (h.2 e he)⟩

end Mfld2Op

end FactorizationHomology
