/-
Khovanov homology by polynomials in the circles of the smoothings.
-/
import Canon.Khovanov.BasepointAction
import Canon.Lemmas.Checks.Khovanov.BarNatan
import Canon.Lemmas.Homology.DifferentialModule

/-!
# The Khovanov complex in the variables of the circles

Batson and Seed write the Khovanov complex of a diagram in commuting variables.  A smoothing `s`
with circles `C₁, …, Cₚ` has the algebra `R[x₁, …, xₚ] / (x₁², …, xₚ²)`, and the chains are the sum
of these algebras over all smoothings.  The map of an edge of the cube puts the variable of the new
circle for that of the old one.  If a circle splits into `P` and `Q`, it also multiplies by
`x_P + x_Q`, which sends `1` to `x_P + x_Q` and the variable of the old circle to `x_P x_Q`.  The
differential is the signed sum of these maps, and Khovanov homology is its homology.

The library has functions on smoothings with circles labelled `1` or `x`.  Such a smoothing stands
for the product of the variables of the circles labelled `x`
(`Checks.CirclePolynomials.chainEquiv_single`).  This file shows that the differentials agree
(`Checks.CirclePolynomials.chainEquiv_differential`), and so does the homology of all bidegrees
together (`Checks.CirclePolynomials.totalHomologyEquiv`).
-/

open Diagram KhovanovB TensorProduct DirectSum PiTensorProduct Checks.TensorCube
open scoped DualNumber

noncomputable section

namespace Checks.CirclePolynomials

universe u

variable (R : Type u) [CommRing R]

section Algebra

variable {κ ι : Type*}

/-- The variable of an index in the algebra `R[x_k] / (x_k²)`. -/
def gen (k : κ) : BasepointAlgebra R κ :=
  Ideal.Quotient.mk _ (MvPolynomial.X k)

/-- The variables have square zero. -/
theorem gen_mul_self (k : κ) : gen R k * gen R k = 0 := by
  rw [gen, ← map_mul, ← pow_two]
  exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨k, rfl⟩)

variable {R}

/-- The map of algebras with given values of square zero on the variables. -/
def evalAt {A : Type*} [CommRing A] [Algebra R A] (v : κ → A) (hv : ∀ k, v k * v k = 0) :
    BasepointAlgebra R κ →ₐ[R] A :=
  Ideal.Quotient.liftₐ _ (MvPolynomial.aeval v) fun a ha =>
    (Ideal.span_le (I := RingHom.ker (MvPolynomial.aeval v : MvPolynomial κ R →ₐ[R] A))).2
      (Set.range_subset_iff.2 fun k => by simp [pow_two, hv]) ha

/-- The value at a variable. -/
theorem evalAt_gen {A : Type*} [CommRing A] [Algebra R A] (v : κ → A) (hv : ∀ k, v k * v k = 0)
    (k : κ) : evalAt (R := R) v hv (gen R k) = v k :=
  MvPolynomial.aeval_X v k

/-- Two maps of algebras that agree on the variables are equal. -/
theorem algHom_ext_gen {A : Type*} [CommRing A] [Algebra R A] {f g : BasepointAlgebra R κ →ₐ[R] A}
    (h : ∀ k, f (gen R k) = g (gen R k)) : f = g :=
  Ideal.Quotient.algHom_ext R (MvPolynomial.algHom_ext h)

variable (R)

/-- One variable for another: the map of algebras with `x_k ↦ x_{g k}`. -/
def replace (g : κ → ι) : BasepointAlgebra R κ →ₐ[R] BasepointAlgebra R ι :=
  evalAt (fun k => gen R (g k)) fun k => gen_mul_self R (g k)

variable [Fintype κ] [DecidableEq κ]

/-- The map of algebras from the tensor power of `R[ε]` that sends `ε` in the factor `k` to the
variable `x_k`. -/
def powerHom : (⨂[R] _ : κ, R[ε]) →ₐ[R] BasepointAlgebra R κ :=
  liftAlgHom ((MultilinearMap.mkPiAlgebra R κ (BasepointAlgebra R κ)).compLinearMap fun k =>
      (DualNumber.lift ⟨(Algebra.ofId R _, gen R k), gen_mul_self R k, fun r =>
        mul_comm _ _⟩ : R[ε] →ₐ[R] BasepointAlgebra R κ).toLinearMap)
    (by simp) fun x y => by simp [Finset.prod_mul_distrib]

/-- The value on `ε` in one factor. -/
theorem powerHom_single (k : κ) : powerHom R (single k ε) = gen R k := by
  refine (lift.tprod _).trans ?_
  simp only [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply]
  rw [Finset.prod_eq_single k (fun i _ hi => by simp [hi]) (by simp)]
  simp

/-- The tensor power of `R[ε]` over a set of indices is the algebra with one variable of square
zero for each index. -/
def powerEquiv : (⨂[R] _ : κ, R[ε]) ≃ₐ[R] BasepointAlgebra R κ :=
  AlgEquiv.ofAlgHom (powerHom R)
    (evalAt (fun k => single (R := R) k ε) fun k => by
      rw [← map_mul, DualNumber.eps_mul_eps, map_zero])
    (algHom_ext_gen fun k => by
      rw [AlgHom.comp_apply, evalAt_gen, powerHom_single, AlgHom.id_apply])
    (algHom_ext fun k => DualNumber.algHom_ext (by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, powerHom_single, evalAt_gen]
      rfl))

variable {R}

/-- A tensor is the product of its factors. -/
theorem powerEquiv_tprod (v : κ → R[ε]) :
    powerEquiv R (PiTensorProduct.tprod R v) = ∏ k, powerEquiv R (single k (v k)) := by
  rw [← map_prod]
  refine congrArg (powerEquiv R) (Eq.trans ?_ (prod_single_eq_tprod Finset.univ id v).symm)
  simp [Finset.filter_eq']

/-- Moving a factor replaces its variable. -/
theorem powerEquiv_single_map [Fintype ι] [DecidableEq ι] (g : κ → ι) (k : κ) (z : R[ε]) :
    powerEquiv R (single (g k) z) = replace R g (powerEquiv R (single k z)) := by
  refine DFunLike.congr_fun (f := (powerEquiv R).toAlgHom.comp (single (g k)))
    (g := ((replace R g).comp (powerEquiv R).toAlgHom).comp (single k))
    (DualNumber.algHom_ext ?_) z
  refine (powerHom_single R (g k)).trans ?_
  exact ((congrArg (replace R g) (powerHom_single R k)).trans (evalAt_gen _ _ k)).symm

/-- The coproduct, as the multiplication by the sum of the two new variables. -/
theorem powerEquiv_pair_comul {p q k : κ} (hk : k = p ∨ k = q) (z : R[ε]) :
    powerEquiv R (pair p q (Khovanov.comul R z)) =
      (gen R p + gen R q) * powerEquiv R (single k z) := by
  have hε : ∀ i : κ, powerEquiv R (single i ε) = gen R i := powerHom_single R
  refine LinearMap.congr_fun
    (f := (powerEquiv R).toLinearMap ∘ₗ (pair p q).toLinearMap ∘ₗ Khovanov.comul R)
    (g := LinearMap.mulLeft R (gen R p + gen R q) ∘ₗ (powerEquiv R).toLinearMap ∘ₗ
      (single k).toLinearMap) ((markBasis R).ext fun u => ?_) z
  change powerEquiv R (pair p q (Khovanov.comul R (markBasis R u))) =
    (gen R p + gen R q) * powerEquiv R (single k (markBasis R u))
  rw [markBasis_apply]
  cases u
  · simp [-singleAlgHom_apply, Khovanov.comul, hε, add_comm]
  · rcases hk with rfl | rfl
    · simp [-singleAlgHom_apply, Khovanov.comul, hε, add_mul, gen_mul_self, mul_comm (gen R q)]
    · simp [-singleAlgHom_apply, Khovanov.comul, hε, add_mul, gen_mul_self]

end Algebra

section Complex

variable (D : PD)

/-- The chains of Batson and Seed: the sum over the smoothings of the algebras with one variable of
square zero for each circle. -/
def Chains : Type u := ⨁ s : D.State, BasepointAlgebra R (D.Circle s)
deriving AddCommGroup, Module R

/-- The summand of a smoothing. -/
def ofState (s : D.State) : BasepointAlgebra R (D.Circle s) →ₗ[R] Chains R D :=
  DirectSum.lof R D.State (fun s => BasepointAlgebra R (D.Circle s)) s

/-- The map of the edge of the cube that leaves the smoothing `s` and changes the crossing `c`: the
variable of a circle is replaced by that of the circle that contains it after the change, and if a
circle splits into two, the result is multiplied by the sum of their variables. -/
def edgeMap (s : D.State) (c : D.Crossing) : BasepointAlgebra R (D.Circle s) →ₗ[R]
    BasepointAlgebra R (D.Circle (Function.update s c true)) :=
  (if D.dartCircle s (c, 0) = D.dartCircle s (c, 2) then
    LinearMap.mulLeft R (gen R (D.dartCircle _ (c, 0)) + gen R (D.dartCircle _ (c, 2)))
  else LinearMap.id) ∘ₗ (replace R (follow _)).toLinearMap

/-- The differential of Batson and Seed: the signed sum of the maps of the edges. -/
def differential : Chains R D →ₗ[R] Chains R D :=
  DirectSum.toModule R _ _ fun s => ∑ c with s c = false, (edgeSign s c : R) •
    (ofState R D (Function.update s c true) ∘ₗ edgeMap R D s c)

variable {D}

/-- **The maps of the edges agree.** -/
theorem powerEquiv_edgeMap {s : D.State} {c : D.Crossing} (hs : s c = false)
    (t : ⨂[R] _ : D.Circle s, R[ε]) :
    powerEquiv R (TensorCube.edgeMap (Khovanov.comul R) D s c t) =
      edgeMap R D s c (powerEquiv R t) := by
  refine LinearMap.congr_fun
    (f := (powerEquiv R).toLinearMap ∘ₗ TensorCube.edgeMap (Khovanov.comul R) D s c)
    (g := edgeMap R D s c ∘ₗ (powerEquiv R).toLinearMap)
    (PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)) t
  change powerEquiv R (TensorCube.edgeMap (Khovanov.comul R) D s c (PiTensorProduct.tprod R v)) =
    edgeMap R D s c (powerEquiv R (PiTensorProduct.tprod R v))
  rw [edgeMap_tprod, powerEquiv_tprod, map_prod, edgeMap, LinearMap.comp_apply,
    AlgHom.toLinearMap_apply, map_prod]
  simp only [← powerEquiv_single_map]
  split_ifs with he
  · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (D.dartCircle s (c, 0))), factor,
      if_pos ⟨rfl, he.symm⟩, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      powerEquiv_pair_comul (k := follow _ (D.dartCircle s (c, 0))), mul_assoc,
      LinearMap.mulLeft_apply,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ (D.dartCircle s (c, 0)))]
    · refine congrArg _ (congrArg _ (Finset.prod_congr rfl fun C hC => ?_))
      rw [factor, if_neg fun h => Finset.ne_of_mem_erase hC h.1.symm]
      rfl
    · obtain ⟨y, hy, hy'⟩ := exists_follow_eq (Function.update s c true) (D.dartCircle s (c, 0))
      rw [hy']
      exact (((mergeOrSplit hs).split he).coarse_eq_iff y).1 hy
  · refine Finset.prod_congr rfl fun C _ => ?_
    rw [factor, if_neg fun h => he (h.1.trans h.2.symm)]
    rfl

variable (D)

/-- The sum of the tensor powers of `R[ε]` over the circles of all smoothings, in the variables of
the circles. -/
def sumEquiv : (⨁ s : D.State, ⨂[R] _ : D.Circle s, R[ε]) ≃ₗ[R] Chains R D :=
  DFinsupp.mapRange.linearEquiv fun _ => (powerEquiv R).toLinearEquiv

/-- The summand of a smoothing. -/
theorem sumEquiv_lof (s : D.State) (t : ⨂[R] _ : D.Circle s, R[ε]) :
    sumEquiv R D (DirectSum.lof R _ _ s t) = ofState R D s (powerEquiv R t) :=
  DFinsupp.mapRange_single (hf := fun _ => map_zero _)

/-- The chains of a diagram, as combinations of smoothings with labelled circles and as polynomials
in the circles. -/
def chainEquiv : (EnhancedState D → R) ≃ₗ[R] Chains R D :=
  (markEquiv R D).trans (sumEquiv R D)

/-- A smoothing with labelled circles stands for the product of the variables of the circles
labelled `x`. -/
theorem chainEquiv_single (x : EnhancedState D) :
    chainEquiv R D (Pi.single x 1) =
      ofState R D x.state (∏ C with x.label C = true, gen R C) := by
  have h : markEquiv R D (Pi.single x 1) = totalBasis D (markBasis R) x := by
    simp [markEquiv]
  refine (congrArg (sumEquiv R D) (h.trans (totalBasis_apply _ x))).trans ?_
  rw [sumEquiv_lof, marking, powerEquiv_tprod, Finset.prod_filter]
  refine congrArg _ (Finset.prod_congr rfl fun C _ => ?_)
  rw [markBasis_apply]
  split_ifs
  · exact powerHom_single R C
  · simp [-singleAlgHom_apply]

/-- **The differentials agree.** -/
theorem chainEquiv_differential (f : EnhancedState D → R) :
    chainEquiv R D (KhovanovB.differential R D f) = differential R D (chainEquiv R D f) := by
  refine (congrArg (sumEquiv R D) (markEquiv_differential R D f)).trans ?_
  refine LinearMap.congr_fun (f := (sumEquiv R D).toLinearMap ∘ₗ total (Khovanov.comul R) D)
    (g := differential R D ∘ₗ (sumEquiv R D).toLinearMap) (DirectSum.linearMap_ext R fun s =>
      LinearMap.ext fun t => ?_) (markEquiv R D f)
  change sumEquiv R D (total (Khovanov.comul R) D (DirectSum.lof R _ _ s t)) =
    differential R D (sumEquiv R D (DirectSum.lof R _ _ s t))
  rw [sumEquiv_lof, total, DirectSum.toModule_lof]
  refine Eq.trans ?_ (DirectSum.toModule_lof ..).symm
  rw [LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, LinearMap.comp_apply, sumEquiv_lof,
    powerEquiv_edgeMap R (Finset.mem_filter.1 hc).2, LinearMap.comp_apply]

/-- **Khovanov homology**, all bidegrees together, is the homology of the complex of Batson and
Seed. -/
def totalHomologyEquiv : TotalHomology R D ≃ₗ[R] LinearMap.ker (differential R D) ⧸
    (LinearMap.range (differential R D)).submoduleOf (LinearMap.ker (differential R D)) :=
  DifferentialModule.homologyCongr (chainEquiv R D) _ _ (chainEquiv_differential R D)

end Complex

end Checks.CirclePolynomials
