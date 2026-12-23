import Canon.Lemmas.AlgebraicTopology.RelChainClass
import Canon.Lemmas.ComplementaryLemmas.LocalOrientation.Charts
import Canon.Lemmas.Links2.SingularHomology.SimplexClass
import Canon.Lemmas.SingularHomology.CoefficientChange
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity

/-!
# The generator of local homology in a holomorphic chart

An affine simplex around a point of a complex vector space, read through a holomorphic chart of a
space `X` at `x`, has a class in `H_n(X, X ∖ x; R)`.  For frames of a given orientation it is the
same in all holomorphically compatible charts, because a complex linear isomorphism has a positive
real determinant.  So a complex structure determines a generator, and not only one up to sign.
-/

universe u

open CategoryTheory Module AlgebraicTopology Published2.PairHomotopy
open scoped Topology

noncomputable section

namespace ComplementaryLemmas

variable (R : Type u) [CommRing R] {X : TopCat.{u}} {n : ℕ}

/-- The class of a singular simplex with integer coefficients goes to its class with the
coefficients `R`, if the boundary of the simplex is mapped into the subspace. -/
theorem changeCoeff_ofSimplex_of_boundary {A : Set X} {s : C(stdSimplex ℝ (Fin (n + 1)), X)}
    (hs : ∀ t : stdSimplex ℝ (Fin (n + 1)), (∃ i, t i = 0) → s t ∈ A) :
    relativeHomology.changeCoeff (Int.castRingHom R) Set.univ A (Set.subset_univ A) n
        (relativeHomology.ofSimplex ℤ Set.univ A (Set.subset_univ A) n s) =
      relativeHomology.ofSimplex R Set.univ A (Set.subset_univ A) n s := by
  rw [relativeHomology.ofSimplex_of_mem ℤ _ _ _ n s fun _ => Set.mem_univ _,
    relativeHomology.ofSimplex_of_mem R _ _ _ n s fun _ => Set.mem_univ _,
    relativeHomology.changeCoeff_cycleClass _ _ _
      (isCycle_toRelativeChainComplex_ofSimplex_of_boundary ℤ _ n s _ hs),
    singularChainComplexB.changeCoeff_ofSimplex]

/-- Homologous singular simplices have the same class with all coefficients. -/
theorem simplexClass_eq_of_homologousRel {A : Set X} {s s' : C(stdSimplex ℝ (Fin (n + 1)), X)}
    (hs : ∀ t : stdSimplex ℝ (Fin (n + 1)), (∃ i, t i = 0) → s t ∈ A)
    (hs' : ∀ t : stdSimplex ℝ (Fin (n + 1)), (∃ i, t i = 0) → s' t ∈ A)
    (h : HomologousRel A (Finsupp.single (SingularSimplex.ofMap s) (1 : ℤ))
      (Finsupp.single (SingularSimplex.ofMap s') 1)) :
    simplexClass R A s = simplexClass R A s' := by
  have key (s : C(stdSimplex ℝ (Fin (n + 1)), X)) :
      relativeHomology.ofSimplex ℤ Set.univ A (Set.subset_univ A) n s =
        relChainClass A n (Finsupp.single (SingularSimplex.ofMap s) 1) := by
    refine (dif_pos fun x => Set.mem_univ (s x)).trans (congrArg (cycleClass ℤ _ n) ?_)
    rw [toRelativeChain_single, one_smul]
    rfl
  have hb : singularChainBoundary X n (Finsupp.single (SingularSimplex.ofMap s) 1) ∈
      singularChainsIn X A (n - 1) := by
    cases n with
    | zero => exact Submodule.zero_mem _
    | succ m =>
      rw [singularChainBoundary_single_succ]
      refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
      refine single_mem_singularChainsIn_of_forall_mem _ (fun t => ?_) 1
      rw [SingularSimplex.δ_ofMap, SingularSimplex.toMap_ofMap]
      exact hs _ ⟨i, stdSimplex_map_apply_eq_zero _ t i fun j => Fin.succAbove_ne i j⟩
  refine congrArg (TopCat.relativeSingularHomologyPairIso R X A n).inv.hom ?_
  rw [← changeCoeff_ofSimplex_of_boundary R hs, ← changeCoeff_ofSimplex_of_boundary R hs', key, key,
    relChainClass_eq_of_homologousRel hb h]

variable {E E' : Type*} [NormedAddCommGroup E] [NormedAddCommGroup E']

/-- **The class of an oriented frame in two charts.** Let `s` and `s'` be singular simplices of `X`
that the charts `e` and `e'` at `x` carry to affine simplices around `x`.  If the derivative `L` of
the change of coordinates carries the orientation of the frame of the first to that of the second,
then `s` and `s'` have the same class in `H_n(X, X ∖ x; R)`. -/
theorem simplexClass_eq_of_charts [NormedSpace ℝ E] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    (e : OpenPartialHomeomorph X E) (e' : OpenPartialHomeomorph X E') {x : X} (L : E ≃L[ℝ] E')
    (hL : HasFDerivAt (fun q => e' (e.symm q)) (L : E →L[ℝ] E') (e x))
    {s s' : C(stdSimplex ℝ (Fin (n + 1)), X)} {a : Fin (n + 1) → E} {a' : Fin (n + 1) → E'}
    (hs : ∀ t, s t ∈ e.source ∧ e (s t) = SingularSimplex.affine a t)
    (hs' : ∀ t, s' t ∈ e'.source ∧ e' (s' t) = SingularSimplex.affine a' t)
    {t₀ t₀' : stdSimplex ℝ (Fin (n + 1))} (ht₀ : ∀ k, 0 < t₀ k) (ht₀' : ∀ k, 0 < t₀' k)
    (h₀ : s t₀ = x) (h₀' : s' t₀' = x) {b : Basis (Fin n) ℝ E} {b' : Basis (Fin n) ℝ E'}
    (hb : ∀ i, b i = a i.succ - a 0) (hb' : ∀ i, b' i = a' i.succ - a' 0)
    (hor : (b.map L.toLinearEquiv).orientation = b'.orientation) :
    simplexClass R {x}ᶜ s = simplexClass R {x}ᶜ s' := by
  have hx : x ∈ e.source := h₀ ▸ (hs t₀).1
  have hx' : x ∈ e'.source := h₀' ▸ (hs' t₀').1
  have ha (t : stdSimplex ℝ (Fin (n + 1))) : SingularSimplex.affine a t ∈ e.target :=
    (hs t).2 ▸ e.map_source (hs t).1
  have ha' (t : stdSimplex ℝ (Fin (n + 1))) : SingularSimplex.affine a' t ∈ e'.target :=
    (hs' t).2 ▸ e'.map_source (hs' t).1
  have key := homologousRel_affineSimplexOn_charts e e' hx hx' L hL ha ha' ht₀ ht₀'
    ((hs t₀).2.symm.trans (congrArg e h₀)) ((hs' t₀').2.symm.trans (congrArg e' h₀')) hb hb' hor
  have e₁ : affineSimplexOn e.continuousOn_symm a ha = SingularSimplex.ofMap s :=
    congrArg SingularSimplex.ofMap (ContinuousMap.ext fun t =>
      (congrArg e.symm (hs t).2.symm).trans (e.left_inv (hs t).1))
  have e₂ : affineSimplexOn e'.continuousOn_symm a' ha' = SingularSimplex.ofMap s' :=
    congrArg SingularSimplex.ofMap (ContinuousMap.ext fun t =>
      (congrArg e'.symm (hs' t).2.symm).trans (e'.left_inv (hs' t).1))
  rw [e₁, e₂] at key
  refine simplexClass_eq_of_homologousRel R (fun t ht h => ?_) (fun t ht h => ?_) key
  · exact affine_ne_of_exists_eq_zero hb ht₀ ht
      ((hs t).2.symm.trans ((congrArg e (h.trans h₀.symm)).trans (hs t₀).2))
  · exact affine_ne_of_exists_eq_zero hb' ht₀' ht
      ((hs' t).2.symm.trans ((congrArg e' (h.trans h₀'.symm)).trans (hs' t₀').2))

/-- A complex linear isomorphism keeps the orientation of every real frame: its real determinant is
the square of the absolute value of the complex one. -/
theorem orientation_map_of_complex [NormedSpace ℂ E] [FiniteDimensional ℂ E] (L : E ≃L[ℂ] E)
    (b : Basis (Fin n) ℝ E) :
    (b.map (L.toLinearEquiv.restrictScalars ℝ)).orientation = b.orientation := by
  refine ((b.orientation_eq_iff_det_pos _).2 ?_).symm
  rw [Basis.coe_map, ← LinearEquiv.coe_coe, Basis.det_comp, Basis.det_self, mul_one]
  change 0 < LinearMap.det (L.toLinearEquiv.toLinearMap.restrictScalars ℝ)
  rw [LinearMap.det_restrictScalars, Algebra.norm_complex_apply, Complex.normSq_pos]
  exact (LinearEquiv.isUnit_det' L.toLinearEquiv).ne_zero

/-- The derivatives of the two changes of coordinates between two charts at `x` are inverse to each
other. -/
theorem comp_eq_id_of_charts {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E]
    [NormedSpace 𝕜 E'] (e : OpenPartialHomeomorph X E) (e' : OpenPartialHomeomorph X E') {x : X}
    (hx : x ∈ e.source) (hx' : x ∈ e'.source) {D : E →L[𝕜] E'} {D' : E' →L[𝕜] E}
    (hD : HasFDerivAt (fun q => e' (e.symm q)) D (e x))
    (hD' : HasFDerivAt (fun q => e (e'.symm q)) D' (e' x)) :
    D' ∘L D = ContinuousLinearMap.id 𝕜 E := by
  have h : (fun q => e (e'.symm (e' (e.symm q)))) =ᶠ[𝓝 (e x)] id := by
    have h1 : ∀ᶠ q in 𝓝 (e x), e.symm q ∈ e'.source :=
      (e.continuousAt_symm (e.map_source hx)).preimage_mem_nhds
        (e'.open_source.mem_nhds (by rwa [e.left_inv hx]))
    filter_upwards [h1, e.open_target.mem_nhds (e.map_source hx)] with q hq hq'
    rw [e'.left_inv hq, e.right_inv hq', id]
  have hc : HasFDerivAt (fun q => e (e'.symm (e' (e.symm q)))) (D' ∘L D) (e x) :=
    HasFDerivAt.comp (e x) (g := fun q => e (e'.symm q)) (by rwa [e.left_inv hx]) hD
  exact (hc.congr_of_eventuallyEq h.symm).unique (hasFDerivAt_id _)

/-- **The class of a frame in a holomorphic chart does not depend on the chart.** Let `s` and `s'`
be singular simplices of `X` that two holomorphically compatible charts at `x` carry to affine
simplices around `x` whose frames have the same orientation.  Then they have the same class in
`H_n(X, X ∖ x; R)`. -/
theorem simplexClass_eq_of_complexCharts [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (e e' : OpenPartialHomeomorph X E) {x : X}
    (he : DifferentiableAt ℂ (fun q => e' (e.symm q)) (e x))
    (he' : DifferentiableAt ℂ (fun q => e (e'.symm q)) (e' x))
    {s s' : C(stdSimplex ℝ (Fin (n + 1)), X)} {a a' : Fin (n + 1) → E}
    (hs : ∀ t, s t ∈ e.source ∧ e (s t) = SingularSimplex.affine a t)
    (hs' : ∀ t, s' t ∈ e'.source ∧ e' (s' t) = SingularSimplex.affine a' t)
    {t₀ t₀' : stdSimplex ℝ (Fin (n + 1))} (ht₀ : ∀ k, 0 < t₀ k) (ht₀' : ∀ k, 0 < t₀' k)
    (h₀ : s t₀ = x) (h₀' : s' t₀' = x) {b b' : Basis (Fin n) ℝ E}
    (hb : ∀ i, b i = a i.succ - a 0) (hb' : ∀ i, b' i = a' i.succ - a' 0)
    (hor : b.orientation = b'.orientation) : simplexClass R {x}ᶜ s = simplexClass R {x}ᶜ s' := by
  have hx : x ∈ e.source := h₀ ▸ (hs t₀).1
  have hx' : x ∈ e'.source := h₀' ▸ (hs' t₀').1
  have h := comp_eq_id_of_charts e e' hx hx' he.hasFDerivAt he'.hasFDerivAt
  have h' := comp_eq_id_of_charts e' e hx' hx he'.hasFDerivAt he.hasFDerivAt
  let L : E ≃L[ℂ] E := ContinuousLinearEquiv.equivOfInverse _ _ (DFunLike.congr_fun h)
    (DFunLike.congr_fun h')
  have : FiniteDimensional ℝ E := b.finiteDimensional_of_finite
  exact simplexClass_eq_of_charts R e e' (L.restrictScalars ℝ) (he.hasFDerivAt.restrictScalars ℝ)
    hs hs' ht₀ ht₀' h₀ h₀' hb hb' ((orientation_map_of_complex L b).trans hor)

end ComplementaryLemmas
