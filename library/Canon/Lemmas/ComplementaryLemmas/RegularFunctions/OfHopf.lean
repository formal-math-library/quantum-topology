/-
The regular functions of an affine group scheme with enough points.
-/
import Canon.RepresentationTheory.Lie.RegularFunctions

/-!
# Affine group schemes with enough points

The functions `H` of an affine group scheme over a field `k` give functions on its group of
`k`-points.  When a function that vanishes at all of these points is zero, the regular functions on
the group of points are `H`, as a Hopf algebra.

## Main definitions

* `ComplementaryLemmas.RegularFunctions.ofHopf`: the group of points with its regular functions.
* `ComplementaryLemmas.RegularFunctions.ofHopfEquiv`: its coordinate ring.
-/

noncomputable section

open TensorProduct HopfAlgebra WithConv

namespace ComplementaryLemmas.RegularFunctions

variable (k H : Type*) [Field k] [CommRing H] [HopfAlgebra k H]

/-- The values of the functions of an affine group scheme at its points. -/
def valuesAtPoints : H →ₐ[k] (WithConv (H →ₐ[k] k) → k) :=
  AlgHom.pi ofConv

/-- The group of points of an affine group scheme with its regular functions. -/
def ofHopf : RegularFunctions k (WithConv (H →ₐ[k] k)) where
  toSubalgebra := (valuesAtPoints k H).range
  exists_mul := by
    rintro _ ⟨f, rfl⟩
    obtain ⟨n, a, b, h⟩ := exists_eq_sum_tmul (Coalgebra.comul (R := k) f)
    refine ⟨n, fun i ↦ ⟨_, a i, rfl⟩, fun i ↦ ⟨_, b i, rfl⟩, fun x y ↦ ?_⟩
    change (x * y).ofConv f = ∑ i, x.ofConv (a i) * y.ofConv (b i)
    rw [AlgHom.convMul_apply, h, map_sum]
    simp
  inv_mem := by
    rintro _ ⟨f, rfl⟩
    exact ⟨antipode k f, rfl⟩
  separates x y h := ofConv_injective (AlgHom.ext fun a ↦ h _ ⟨a, rfl⟩)

/-- The functions of an affine group scheme as regular functions on its points. -/
def toOfHopf : H →ₐ[k] (ofHopf k H).Ring :=
  (valuesAtPoints k H).rangeRestrict

variable {k H}

/-- The values of a function at the points. -/
@[simp]
theorem eval_toOfHopf (x : WithConv (H →ₐ[k] k)) (f : H) :
    (ofHopf k H).eval x (toOfHopf k H f) = x.ofConv f :=
  rfl

/-- The comultiplication is the same. -/
theorem comul_toOfHopf (f : H) : Coalgebra.comul (R := k) (toOfHopf k H f) =
    Algebra.TensorProduct.map (toOfHopf k H) (toOfHopf k H) (Coalgebra.comul f) := by
  refine eval₂_ext fun x y ↦ ?_
  rw [eval₂_comul, eval_toOfHopf, AlgHom.convMul_apply]
  induction Coalgebra.comul (R := k) f using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a b => simp

variable (hH : ∀ f : H, (∀ x : H →ₐ[k] k, x f = 0) → f = 0)

include hH in
/-- If the points separate the functions, every function is determined by its values. -/
theorem toOfHopf_bijective : Function.Bijective (toOfHopf k H) :=
  ⟨(injective_iff_map_eq_zero _).2 fun f hf ↦ hH f fun x ↦
    (eval_toOfHopf (toConv x) f).symm.trans (by rw [hf, map_zero]),
    (valuesAtPoints k H).rangeRestrict_surjective⟩

/-- **The coordinate ring of the group of points** of an affine group scheme with enough points is
the Hopf algebra of the group scheme. -/
def ofHopfEquiv : H ≃ₐc[k] (ofHopf k H).Ring :=
  .ofAlgEquiv (.ofBijective (toOfHopf k H) (toOfHopf_bijective hH))
    (AlgHom.ext fun _ ↦ rfl) (AlgHom.ext fun f ↦ (comul_toOfHopf f).symm)

/-- The values of a function under the isomorphism. -/
@[simp]
theorem eval_ofHopfEquiv (x : WithConv (H →ₐ[k] k)) (f : H) :
    (ofHopf k H).eval x (ofHopfEquiv hH f) = x.ofConv f :=
  rfl

end ComplementaryLemmas.RegularFunctions
