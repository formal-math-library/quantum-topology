import Canon.Lemmas.AlgebraicTopology.ChainSupport
import Canon.Lemmas.ChernSimons.CircleLevel.WindingCocycle

/-!
# The winding cocycle of a circle bundle that is glued from two sections

Let a principal circle bundle have a continuous section `s` over a set `A` and a continuous
section `t = g • s` over a set `A'`, where `g` is a function to the circle on `A ∩ A'`. On a cycle
`c + d` with `c` in `A` and `d` in `A'` the winding cocycle is the number of turns of `g` along the
boundary of `c`.
-/

open Set CategoryTheory Simplicial Opposite AlgebraicTopology CircleLevel Manifold
open scoped Real

noncomputable section

namespace ComplementaryLemmas.Clutching

variable {B : Type} [TopologicalSpace B] {k m : ℕ}

/-- A simplex in affine coordinates has its values in every set that contains the simplex. -/
theorem coordMap_mem {A : Set B} {σ : (TopCat.toSSet.obj (TopCat.of B)) _⦋k⦌}
    (hσ : ∀ t, SingularSimplex.toMap σ t ∈ A) (x : Fin k → ℝ) : coordMap σ x ∈ A :=
  hσ _

/-- The real function `θ` is an argument of the circle-valued function `g` along the edge `e`. -/
def IsArgument (g : B → Circle) (e : (TopCat.toSSet.obj (TopCat.of B)) _⦋1⦌)
    (θ : (Fin 1 → ℝ) → ℝ) : Prop :=
  ContinuousOn θ (affineSimplex 1) ∧ ∀ x ∈ affineSimplex 1, Circle.exp (θ x) = g (coordMap e x)

/-- Two arguments along an edge have the same increment. -/
theorem IsArgument.increment_eq {g : B → Circle} {e : (TopCat.toSSet.obj (TopCat.of B)) _⦋1⦌}
    {θ θ' : (Fin 1 → ℝ) → ℝ} (h : IsArgument g e θ) (h' : IsArgument g e θ') :
    increment θ = increment θ' := by
  have h := log_sub_eq (AffineSimplex.convex 1).isPreconnected h.1 h'.1
    (fun x hx => (h.2 x hx).trans (h'.2 x hx).symm) (vertexPoint_mem 0) (vertexPoint_mem 1)
  rw [increment, increment]
  linarith

open Classical in
/-- The turn of a circle-valued function along an edge: the increment of an argument, zero if there
is none. -/
def turn (g : B → Circle) (e : (TopCat.toSSet.obj (TopCat.of B)) _⦋1⦌) : ℝ :=
  if h : ∃ θ, IsArgument g e θ then increment h.choose else 0

/-- The turn is the increment of every argument. -/
theorem turn_eq {g : B → Circle} {e : (TopCat.toSSet.obj (TopCat.of B)) _⦋1⦌}
    {θ : (Fin 1 → ℝ) → ℝ} (h : IsArgument g e θ) : turn g e = increment θ := by
  have h' : ∃ θ, IsArgument g e θ := ⟨θ, h⟩
  rw [turn, dif_pos h']
  exact h'.choose_spec.increment_eq h

variable {EG : Type} [TopologicalSpace EG] [MulAction Circle EG] [ContinuousSMul Circle EG]
  {q : EG → B} (hq : IsPrincipalBundle Circle q) {A A' : Set B} {s t : B → EG}

omit [MulAction Circle EG] [ContinuousSMul Circle EG] in
/-- A continuous section lifts the simplices of its domain. -/
theorem isLift_section (hs : ContinuousOn s A) (hqs : ∀ x ∈ A, q (s x) = x)
    {σ : (TopCat.toSSet.obj (TopCat.of B)) _⦋k⦌} (hσ : ∀ t, SingularSimplex.toMap σ t ∈ A) :
    IsLift σ q (s ∘ coordMap σ) :=
  ⟨hs.comp_continuous (continuous_coordMap σ) (coordMap_mem hσ),
    fun x _ => hqs _ (coordMap_mem hσ x)⟩

/-- The real function `θ` turns the section `s` along the edge `e` into the chosen lift of `e`. -/
def IsSectionPhase (s : B → EG) (e : (TopCat.toSSet.obj (TopCat.of B)) _⦋1⦌)
    (θ : (Fin 1 → ℝ) → ℝ) : Prop :=
  ContinuousOn θ (affineSimplex 1) ∧
    ∀ x ∈ affineSimplex 1, Circle.exp (θ x) • s (coordMap e x) = edgeLift hq e x

/-- The composite of a simplex with the identity of its vertices. -/
theorem restrictSimplex_id (σ : (TopCat.toSSet.obj (TopCat.of B)) _⦋k⦌) :
    restrictSimplex id σ = σ := by
  apply ((TopCat.of B).toSSetObjEquiv (op ⦋k⦌)).injective
  rw [restrictSimplex, Equiv.apply_symm_apply]
  exact ContinuousMap.ext fun x =>
    congrArg ((TopCat.of B).toSSetObjEquiv (op ⦋k⦌) σ) (stdSimplex.map_id_apply x)

/-- A continuous section has a phase along every edge of its domain. -/
theorem exists_isSectionPhase (hs : ContinuousOn s A) (hqs : ∀ x ∈ A, q (s x) = x)
    {e : (TopCat.toSSet.obj (TopCat.of B)) _⦋1⦌} (he : ∀ t, SingularSimplex.toMap e t ∈ A) :
    ∃ θ, IsSectionPhase hq s e θ := by
  obtain ⟨θ, hθ, h⟩ := exists_isPhase hq (isLift_section hs hqs he) id
  refine ⟨θ, hθ, fun x hx => ?_⟩
  have h1 := h x hx
  rwa [Function.comp_apply, ← coordMap_restrictSimplex id e hx, restrictSimplex_id] at h1

/-- The winding number of a triangle in the domain of a section. -/
theorem windingNumber_eq_sum (hs : ContinuousOn s A) (hqs : ∀ x ∈ A, q (s x) = x)
    {σ : (TopCat.toSSet.obj (TopCat.of B)) _⦋2⦌} (hσ : ∀ t, SingularSimplex.toMap σ t ∈ A)
    {θ : Fin 3 → (Fin 1 → ℝ) → ℝ}
    (hθ : ∀ i, IsSectionPhase hq s ((TopCat.toSSet.obj (TopCat.of B)).δ i σ) (θ i)) :
    2 * π * windingNumber hq σ = ∑ i : Fin 3, (-1 : ℝ) ^ (i : ℕ) * increment (θ i) := by
  refine (windingNumber_spec hq (isLift_section hs hqs hσ) fun i => ⟨(hθ i).1, fun x hx => ?_⟩).symm
  have h1 := (hθ i).2 x hx
  rwa [δ_eq_restrictSimplex, coordMap_restrictSimplex _ _ hx] at h1

open Classical in
/-- The increment of a phase of a section along an edge, zero if there is none. -/
def sectionTurn (s : B → EG) (e : (TopCat.toSSet.obj (TopCat.of B)) _⦋1⦌) : ℝ :=
  if h : ∃ θ, IsSectionPhase hq s e θ then increment h.choose else 0

/-- The winding numbers of a chain in the domain of a section. -/
theorem linearCombination_windingNumber (hs : ContinuousOn s A) (hqs : ∀ x ∈ A, q (s x) = x)
    {c : singularChain B 2} (hc : c ∈ singularChainsIn B A 2) :
    2 * π * Finsupp.linearCombination ℤ (fun σ => (windingNumber hq σ : ℝ)) c =
      Finsupp.linearCombination ℤ (sectionTurn hq s) (singularChainBoundary B 2 c) := by
  rw [← Finsupp.sum_single c, Finsupp.sum, map_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  have hA := (mem_singularChainsIn_iff c).1 hc σ hσ
  have hface (i : Fin 3) : ∃ θ,
      IsSectionPhase hq s ((TopCat.toSSet.obj (TopCat.of B)).δ i σ) θ :=
    exists_isSectionPhase hq hs hqs fun t => hA (stdSimplex.map i.succAbove t)
  have h := windingNumber_eq_sum hq hs hqs hA fun i => (hface i).choose_spec
  have hturn (i : Fin 3) : increment (hface i).choose =
      sectionTurn hq s ((TopCat.toSSet.obj (TopCat.of B)).δ i σ) := by
    rw [sectionTurn, dif_pos (hface i)]
  simp only [hturn] at h
  rw [singularChainBoundary_single_succ, Finsupp.linearCombination_single, map_sum, mul_smul_comm,
    h]
  simp [Finset.smul_sum, mul_left_comm, mul_assoc]

/-- The winding numbers of a boundary balance. -/
theorem linearCombination_windingNumber_boundary (w : singularChain B 3) :
    Finsupp.linearCombination ℤ (fun σ => (windingNumber hq σ : ℝ)) (singularChainBoundary B 3 w) =
      0 := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => rw [map_add, map_add, hu, hv, add_zero]
  | single σ n =>
    have h := congrArg (fun m : ℤ => (n : ℝ) * m) (sum_windingNumber_eq_zero hq σ)
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Finset.mul_sum, Int.cast_zero, mul_zero] at h
    rw [singularChainBoundary_single_succ, map_sum, ← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, Finsupp.linearCombination_single, δ_eq_restrictSimplex]
    simp [mul_left_comm]

/-- Along an edge the phases of two sections differ by the argument of their quotient. -/
theorem sectionTurn_sub (hs : ContinuousOn s A) (hqs : ∀ x ∈ A, q (s x) = x)
    (ht : ContinuousOn t A') (hqt : ∀ x ∈ A', q (t x) = x) {g : B → Circle}
    (hg : ∀ x ∈ A ∩ A', g x • s x = t x) {e : (TopCat.toSSet.obj (TopCat.of B)) _⦋1⦌}
    (he : ∀ t, SingularSimplex.toMap e t ∈ A ∩ A') :
    sectionTurn hq s e - sectionTurn hq t e = turn g e := by
  have h1 := exists_isSectionPhase hq hs hqs fun t => (he t).1
  have h2 := exists_isSectionPhase hq ht hqt fun t => (he t).2
  rw [sectionTurn, dif_pos h1, sectionTurn, dif_pos h2,
    turn_eq (θ := h1.choose - h2.choose) ⟨h1.choose_spec.1.sub h2.choose_spec.1, fun x hx => ?_⟩]
  · simp only [increment, Pi.sub_apply]
    ring
  · refine smul_right_cancel_of_isPrincipalBundle hq (p := s (coordMap e x)) ?_
    rw [hg _ (coordMap_mem he x), Pi.sub_apply, sub_eq_neg_add, Circle.exp_add, mul_smul,
      h1.choose_spec.2 x hx, ← h2.choose_spec.2 x hx, Circle.exp_neg, inv_smul_smul]

/-- **The winding cocycle of a glued circle bundle.** On a cycle that is cut into a chain `c` in the
domain of `s` and a chain `d` in the domain of `t = g • s` the winding numbers are the turns of `g`
along the boundary of `c`. -/
theorem linearCombination_windingNumber_add (hs : ContinuousOn s A) (hqs : ∀ x ∈ A, q (s x) = x)
    (ht : ContinuousOn t A') (hqt : ∀ x ∈ A', q (t x) = x) {g : B → Circle}
    (hg : ∀ x ∈ A ∩ A', g x • s x = t x) {c d : singularChain B 2}
    (hc : c ∈ singularChainsIn B A 2) (hd : d ∈ singularChainsIn B A' 2)
    (hcd : singularChainBoundary B 2 (c + d) = 0) :
    2 * π * Finsupp.linearCombination ℤ (fun σ => (windingNumber hq σ : ℝ)) (c + d) =
      Finsupp.linearCombination ℤ (turn g) (singularChainBoundary B 2 c) := by
  rw [map_add, mul_add, linearCombination_windingNumber hq hs hqs hc,
    linearCombination_windingNumber hq ht hqt hd]
  rw [map_add, add_comm, ← eq_neg_iff_add_eq_zero] at hcd
  have he := mem_singularChainsIn_inter (singularChainBoundary_mem_singularChainsIn hc)
    (neg_mem_iff.1 (hcd ▸ singularChainBoundary_mem_singularChainsIn hd))
  rw [hcd, map_neg, ← sub_eq_add_neg, Finsupp.linearCombination_apply,
    Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum,
    Finsupp.sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e hse => ?_
  rw [← smul_sub, sectionTurn_sub hq hs hqs ht hqt hg ((mem_singularChainsIn_iff _).1 he e hse)]

end ComplementaryLemmas.Clutching
