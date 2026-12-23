import Canon.AlgebraicGeometry.IndScheme.LoopSpace
import Mathlib.Data.Complex.Basic
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

noncomputable section

open AlgebraicGeometry Algebra.TensorProduct HopfAlgebra
open scoped TensorProduct

namespace LoopSpaceWidening.ContractedProduct

section General

variable (k : Type) [CommRing k] (H : Type) [CommRing H] [HopfAlgebra k H]
  (A : Type) [CommRing A] [Algebra k A]

/-- The trivial right action `X × G → X`, `x·g = x`, of `G = Spec H` on `X = Spec A`: the coaction
`a ↦ a ⊗ 1`.

See more: ben-zvi-sakellaridis-venkatesh-relative, §8.3.6, unnumbered.
Catalogue: rt-not-auxiliary-ind-schemes-gr-x-f-o-gr-x-f. -/
def trivialAction : RightCoaction k H A where
  coact := includeLeft
  coassoc := AlgHom.ext fun a => by simp [Algebra.TensorProduct.one_def]
  counit := AlgHom.ext fun a => by simp

variable {k H A}

/-- Under the trivial action every `g ∈ G(K)` fixes every `x ∈ X(K)`.

See more: ben-zvi-sakellaridis-venkatesh-relative, §8.3.6, unnumbered.
Catalogue: rt-not-auxiliary-ind-schemes-gr-x-f-o-gr-x-f. -/
theorem act_trivialAction {K : Type} [CommRing K] [Algebra k K] (x : A →ₐ[k] K)
    (g : Points k H K) : (trivialAction k H A).act x g = x :=
  AlgHom.ext fun a => by simp [RightCoaction.act, trivialAction]

/-- Under the trivial action the arc coordinate `x ∈ X(R[[t]])` is an invariant of
`Gr^X_{F,O}`: the classes of `(x, g)` and `(x', g')` agree only if `x = x'`.

See more: ben-zvi-sakellaridis-venkatesh-relative, §8.3.6, unnumbered.
Catalogue: rt-not-auxiliary-ind-schemes-gr-x-f-o-gr-x-f. -/
theorem arc_eq_of_mk_eq {R : Type} [CommRing R] [Algebra k R]
    {p q : (A →ₐ[k] PowerSeries R) × LoopGroup k H R}
    (e : (Quot.mk _ p : (trivialAction k H A).ContractedArcProduct R) = Quot.mk _ q) :
    p.1 = q.1 := by
  let f : (trivialAction k H A).ContractedArcProduct R → (A →ₐ[k] PowerSeries R) :=
    Quot.lift (fun p => p.1) fun p q ⟨h, hq⟩ => by rw [hq, act_trivialAction]
  exact congrArg f e

/-- Under the trivial action the loop coordinate `x ∈ X(R((t)))` is an invariant of `Gr^X_F`.

See more: ben-zvi-sakellaridis-venkatesh-relative, §8.3.6, unnumbered.
Catalogue: rt-not-auxiliary-ind-schemes-gr-x-f-o-gr-x-f. -/
theorem loop_eq_of_mk_eq {R : Type} [CommRing R] [Algebra k R]
    {p q : (A →ₐ[k] LaurentSeries R) × LoopGroup k H R}
    (e : (Quot.mk _ p : (trivialAction k H A).ContractedLoopProduct R) = Quot.mk _ q) :
    p.1 = q.1 := by
  let f : (trivialAction k H A).ContractedLoopProduct R → (A →ₐ[k] LaurentSeries R) :=
    Quot.lift (fun p => p.1) fun p q ⟨h, hq⟩ => by rw [hq, act_trivialAction]
  exact congrArg f e

end General

/-- The instance: `G_m = Spec ℂ[T, T⁻¹]` acting trivially on `A¹ = Spec ℂ[T]`.

See more: ben-zvi-sakellaridis-venkatesh-relative, §8.3.6, unnumbered.
Catalogue: rt-not-auxiliary-ind-schemes-gr-x-f-o-gr-x-f. -/
abbrev gmOnLine : RightCoaction ℂ (LaurentPolynomial ℂ) (Polynomial ℂ) :=
  trivialAction ℂ (LaurentPolynomial ℂ) (Polynomial ℂ)

/-- Fact (1), `ContractedArcProduct` at the instance: in `Gr^X_{F,O}(ℂ)` for `G_m` acting
trivially on `A¹`, the constant arcs at `0` and at `1` (with `g = 1`) give distinct classes.
See more: ben-zvi-sakellaridis-venkatesh-relative, §8.3.6, unnumbered.
Catalogue: rt-not-auxiliary-ind-schemes-gr-x-f-o-gr-x-f. -/
theorem contractedArcProduct_const_ne :
    (Quot.mk _ (Polynomial.aeval (PowerSeries.C (0 : ℂ)), 1) :
        gmOnLine.ContractedArcProduct ℂ) ≠
      Quot.mk _ (Polynomial.aeval (PowerSeries.C (1 : ℂ)), 1) := by
  intro e
  have h := congrArg (fun x : Polynomial ℂ →ₐ[ℂ] PowerSeries ℂ => PowerSeries.constantCoeff
    (x Polynomial.X)) (arc_eq_of_mk_eq e)
  simp at h

/-- Fact (1), `ContractedLoopProduct` at the instance: in `Gr^X_F(ℂ)` for `G_m` acting trivially
on `A¹`, the constant loops at `0` and at `1` (with `g = 1`) give distinct classes.
See more: ben-zvi-sakellaridis-venkatesh-relative, §8.3.6, unnumbered.
Catalogue: rt-not-auxiliary-ind-schemes-gr-x-f-o-gr-x-f. -/
theorem contractedLoopProduct_const_ne :
    (Quot.mk _ (Polynomial.aeval (HahnSeries.C (0 : ℂ)), 1) :
        gmOnLine.ContractedLoopProduct ℂ) ≠
      Quot.mk _ (Polynomial.aeval (HahnSeries.C (1 : ℂ)), 1) := by
  intro e
  have h := congrArg (fun x : Polynomial ℂ →ₐ[ℂ] LaurentSeries ℂ => (x Polynomial.X).coeff 0)
    (loop_eq_of_mk_eq e)
  simp at h

/-- Fact (2), the dropped assumption fails at the instance: `A¹` with the trivial `G_m`-action is
not spherical, since the coordinate `T` is a `G_m`-invariant function (`ρ(T) = T ⊗ 1`) that is
not constant. On a spherical `X` a `G`-invariant function is constant on the open `B`-orbit,
so constant (this step is not proved here; what is proved is the non-constant invariant).
See more: ben-zvi-sakellaridis-venkatesh-relative, §8.3.6, unnumbered.
Catalogue: rt-not-auxiliary-ind-schemes-gr-x-f-o-gr-x-f. -/
theorem exists_invariant_not_const :
    ∃ f : Polynomial ℂ, gmOnLine.coact f = f ⊗ₜ 1 ∧
      f ∉ Set.range (algebraMap ℂ (Polynomial ℂ)) := by
  refine ⟨Polynomial.X, rfl, ?_⟩
  rintro ⟨c, hc⟩
  have h := congrArg (Polynomial.coeff · 1) hc
  simp at h

end LoopSpaceWidening.ContractedProduct
