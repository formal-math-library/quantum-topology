/-
The framing factor as a function of the gauge fixing.
-/
import Canon.FieldTheory.BVBFV.InteractingTheory.Proofs.FramingFactor
import Canon.Lemmas.QuantisationTheory.BVBFV.BoundaryGerm
import Canon.Lemmas.StatementNotions.BVBFV.QuotientConstants
import Canon.Lemmas.FieldTheoryResults.BVBFV.ResidualStates

/-!
# The framing factor as a function

On a closed manifold a conjugation of boundary operators is the multiplication by a series.  So the
constants between the states of two gauge fixings can be multiplied and inverted, and they are
quotients of a function of the singularity of the propagator.  On a manifold with boundary they go
into the conjugation.

## Main results

* `StatementNotions.BVBFV.exists_framingFunction`: **the framing factor.**
-/

open BVBFV FurtherNotions.BVBFVTests QuantisationTheory.BVBFV FieldTheoryResults.BVBFV
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions.BVBFV

section Constants

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {ι : Type} {G : GaugeData n M N}
  {η : (p : M × M) → TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) p [⋀^Fin n]→L[ℝ] ℝ}

/-- On a closed manifold the functionals of boundary fields are constants. -/
theorem eq_smul_one [IsEmpty N] {F : List ((G.boundaryData η).variables ι).Point → StateRing}
    (hF : F ∈ formalFunctionals ((G.boundaryData η).variables ι) StateRing) : F = F [] • one := by
  funext l
  match l with
  | [] => exact (mul_one _).symm
  | ⟨Sum.inl (_, _, r), _⟩ :: _ => exact (r : Empty).elim
  | ⟨Sum.inr (b, J, q), α⟩ :: l =>
    have h : ∀ α : sideForms n N (bif b then G.aPart else G.aPartᶜ) q,
        F (⟨Sum.inr (b, J, q), α⟩ :: l) = 0 := fun α => by
      obtain rfl : α = 0 := Subtype.ext (funext fun y => isEmptyElim y)
      exact ResidualStates.map_zero_vector hF [] l (Sum.inr (b, J, q))
    exact (h α).trans (mul_zero _).symm

/-- The constant one is symmetric in the letters. -/
theorem one_mem_symmetricFunctionals :
    (one : List ((G.boundaryData η).variables ι).Point → StateRing) ∈
      symmetricFunctionals ι (G.boundaryData η) :=
  ⟨one_mem, fun _ _ _ _ _ _ _ _ _ => by simp [one]⟩

/-- **On a closed manifold a conjugation is the multiplication by a series.** -/
theorem conjugation_eq_smul [IsEmpty N] [T2Space N] [CompactSpace N] {V : Interaction n M ι}
    {oN : Manifold.Orientation (𝓡 n) N}
    {u : (List ((G.boundaryData η).variables ι).Point → StateRing) →
      List ((G.boundaryData η).variables ι).Point → StateRing}
    (hu : IsBoundaryConjugation G η V oN u)
    {F : List ((G.boundaryData η).variables ι).Point → StateRing}
    (hF : F ∈ symmetricFunctionals ι (G.boundaryData η)) : u F = u one [] • F := by
  have h1 := one_mem_symmetricFunctionals (ι := ι) (G := G) (η := η)
  refine (congrArg u (eq_smul_one hF.1)).trans (((hu one h1.1 h1.2).2.2.2.1 (F [])).trans ?_)
  refine (congrArg (F [] • ·) (eq_smul_one (hu one h1.1 h1.2).1)).trans ?_
  rw [smul_comm]
  exact congrArg (u one [] • ·) (eq_smul_one hF.1).symm

/-- The multiplication by a series extends to the residual variables. -/
theorem extendToResidual_eq_smul [IsEmpty N] [T2Space N] [CompactSpace N] {V : Interaction n M ι}
    {oN : Manifold.Orientation (𝓡 n) N}
    {u : (List ((G.boundaryData η).variables ι).Point → StateRing) →
      List ((G.boundaryData η).variables ι).Point → StateRing}
    (hu : IsBoundaryConjugation G η V oN u) {F : List (G.variables ι).Point → StateRing}
    (hF : IsSymmetricFunctional F) : extendToResidual G G.eta u F = u one [] • F := by
  funext l
  have h := congrFun (conjugation_eq_smul hu (isSymmetricFunctional_comp_withResidualTail hF l))
    (l.filterMap (boundaryPart? G G.eta))
  have h' := congrFun (extendToResidual_id (η := G.eta) hF.1) l
  unfold extendToResidual at h' ⊢
  rw [Pi.smul_apply, ← h']
  exact (congrArg (_ * ·) h).trans (mul_left_comm _ _ _)

end Constants

variable {m : ℕ} {P : PolarisedManifold (m + 1)} {g g' k : GaugeFixing P} {ι : Type} [Fintype ι]
  {V : Interaction (m + 1) P.M ι} {z w : StateRing}

/-- On a closed manifold an equivalence is an equality up to a constant and an exact term. -/
theorem AreEquivalentThrough.id_of_isEmpty [IsEmpty P.N] {c : ResidualBases g}
    {u : (List ((c.gaugeData.boundaryData g'.propagator).variables ι).Point → StateRing) →
      List ((c.gaugeData.boundaryData g'.propagator).variables ι).Point → StateRing}
    {Ψ Ψ' : List (c.gaugeData.variables ι).Point → StateRing} (hΨ : IsSymmetricFunctional Ψ)
    (h : AreEquivalentThrough c g' V u Ψ Ψ') :
    AreEquivalentThrough c g' V id (u one [] • Ψ) Ψ' := by
  obtain ⟨hu, ξ, hξ, hd, he⟩ := h
  refine ⟨fun F hF hFw => ⟨hF, hFw, fun _ _ _ => rfl, fun _ => rfl, fun _ h => h, fun _ => rfl, ?_⟩,
    ξ, hξ, hd, ?_⟩
  · exact funext fun l => add_left_cancel (congrFun (BoundaryGerm.masterOperator_congr
      (G := c.gaugeData.boundaryData g.propagator) (η := g.propagator) (η' := g'.propagator) rfl
      (fun y => isEmptyElim y) P.boundaryOrientation F) l)
  · exact (congrArg (Ψ' - ·) ((extendToResidual_id (hΨ.smul _).1).trans
      ((extendToResidual_eq_smul hu hΨ).symm.trans (extendToResidual_with_eta u Ψ).symm))).trans he

section Closed

variable [IsEmpty P.N]

/-- The constants of equivalences can be multiplied, on closed manifolds. -/
theorem AreEquivalentUpToFactor.trans (h : AreEquivalentUpToFactor V g g' z)
    (h' : AreEquivalentUpToFactor V g' k w) : AreEquivalentUpToFactor V g k (z * w) := fun c => by
  obtain ⟨u, rfl, hu⟩ := h c
  obtain ⟨v, rfl, hv⟩ := h' (transportedBases c g')
  refine ⟨v ∘ u, ?_, AreEquivalentThrough.trans (c := c) (gf' := k) (u₁ := u) (u₂ := v)
    m.succ_ne_zero (isSymmetricFunctional_sumOverGraphs c g)
      (isSymmetricFunctional_sumOverGraphs c g') hu hv⟩
  have h1 := one_mem_symmetricFunctionals (ι := ι) (G := c.gaugeData) (η := g'.propagator)
  have h2 := conjugation_eq_smul (G := c.gaugeData) (η := g'.propagator) hu.1 h1
  have h3 := (hv.1 one h1.1 h1.2).2.2.2.1 (u one [])
  exact (congrFun ((congrArg v h2).trans h3) []).trans rfl

variable [DecidableEq ι]

/-- The constants of equivalences can be inverted, on closed manifolds. -/
theorem AreEquivalentUpToFactor.symm (hcme : V.SatisfiesCME) (hV : V.IsUnimodular)
    (hg : HasSmoothShifts V g) (h : AreEquivalentUpToFactor V g g' z) (hz : z * w = 1) :
    AreEquivalentUpToFactor V g' g w := fun c => by
  obtain ⟨u, rfl, hu⟩ := h (transportedBases c g)
  obtain ⟨v, hvu, hv⟩ := exists_inverse_equivalence hcme hV hg c hu
  have h1 := one_mem_symmetricFunctionals (ι := ι) (G := c.gaugeData) (η := g'.propagator)
  have h2 := conjugation_eq_smul (G := (transportedBases c g).gaugeData) (η := g'.propagator) hu.1
    h1
  have h3 := (hv.1 one h1.1 h1.2).2.2.2.1 (u one [])
  have h4 : u one [] * v one [] = 1 :=
    (congrFun ((congrArg v h2).trans h3) []).symm.trans (congrFun (hvu one h1) [])
  exact ⟨v, left_inv_eq_right_inv (mul_comm (u one []) (v one []) ▸ h4) hz, hv⟩

/-- On a closed manifold a function of the singularity of the propagator gives all constants
between the states of two gauge fixings. -/
theorem exists_framingFunction_of_isEmpty (hcme : V.SatisfiesCME) (hV : V.IsUnimodular) :
    ∃ F : GaugeFixing P → StateRing, (∀ g, PowerSeries.constantCoeff (F g) = 1) ∧
      (∀ g g', HaveEqualSingularities g g' → F g = F g') ∧
      ∀ g g', HasSmoothShifts V g → HasSmoothShifts V g' → HaveEquivalentStates V g g' →
        ∃ z, F g' * z = F g ∧ AreEquivalentUpToFactor V g g' z := by
  let s : Setoid (GaugeFixing P) := ⟨HaveEqualSingularities, .refl, .symm, .trans⟩
  let T : Quotient s → Quotient s → Set StateRingˣ := fun x y =>
    {t | PowerSeries.constantCoeff t.1 = 1 ∧ (∃ k, HasSmoothShifts V k ∧ Quotient.mk s k = x) ∧
      (∃ k, HasSmoothShifts V k ∧ Quotient.mk s k = y) ∧
      ∀ k k', HasSmoothShifts V k → HasSmoothShifts V k' → Quotient.mk s k = x →
        Quotient.mk s k' = y → AreEquivalentUpToFactor V k k' t.1}
  have hone : ∀ t : StateRingˣ, PowerSeries.constantCoeff t.1 = 1 →
      PowerSeries.constantCoeff (t⁻¹).1 = 1 := fun t ht => by
    have h := congrArg PowerSeries.constantCoeff t.mul_inv
    rwa [map_mul, ht, one_mul, map_one] at h
  have hinv : ∀ x y, ∀ t ∈ T x y, t⁻¹ ∈ T y x := fun x y t ht =>
    ⟨hone t ht.1, ht.2.2.1, ht.2.1, fun k k' hk hk' hkx hky =>
      (ht.2.2.2 k' k hk' hk hky hkx).symm hcme hV hk' t.mul_inv⟩
  have hmul : ∀ x y z, ∀ t ∈ T x y, ∀ r ∈ T y z, t * r ∈ T x z := fun x y z t ht r hr => by
    obtain ⟨j, hj, hjy⟩ := ht.2.2.1
    refine ⟨?_, ht.2.1, hr.2.2.1, fun k k' hk hk' hkx hky =>
      (ht.2.2.2 k j hk hj hkx hjy).trans (hr.2.2.2 j k' hj hk' hjy hky)⟩
    rw [Units.val_mul, map_mul, ht.1, hr.1, mul_one]
  obtain ⟨F, h₁, h₂⟩ := exists_div_mem T hinv hmul
  refine ⟨fun g => (F (Quotient.mk s g))⁻¹.1, fun g => hone _ ?_, fun g g' h => ?_,
    fun g g' hg hg' h => ?_⟩
  · exact (h₁ (Quotient.mk s g)).elim (fun h => (congrArg (fun t : StateRingˣ =>
      PowerSeries.constantCoeff t.1) h).trans (map_one _)) fun ⟨_, hy⟩ => hy.1
  · exact congrArg (fun x => (F x)⁻¹.1) (Quotient.sound h)
  · obtain ⟨z, hgz⟩ := h
    obtain ⟨c⟩ := nonempty_residualBases g
    obtain ⟨u, rfl, hu⟩ := hgz c
    have hz := constantCoeff_conjugation_one hu.1
    have hu' : IsUnit (u one []) := PowerSeries.isUnit_iff_constantCoeff.2 (hz ▸ isUnit_one)
    have ht : hu'.unit ∈ T (Quotient.mk s g) (Quotient.mk s g') :=
      ⟨hz, ⟨g, hg, rfl⟩, ⟨g', hg', rfl⟩, fun k k' hk hk' hkx hky =>
        (hgz.of_left hcme hV hk (Quotient.exact hkx)).of_right hcme hV hg'
          (Quotient.exact hky).symm⟩
    have h := h₂ _ _ ⟨_, ht⟩
    refine ⟨_, ?_, h.2.2.2 g g' hg hg' rfl rfl⟩
    rw [← Units.val_mul, inv_mul_eq_div, div_div_cancel_left]

end Closed

/-- **The framing factor**: multiplied by a function of the singularity of the propagator, states
are equivalent through conjugations that are the identity on closed manifolds. -/
theorem exists_framingFunction [DecidableEq ι] (hcme : V.SatisfiesCME) (hV : V.IsUnimodular) :
    ∃ F : GaugeFixing P → StateRing, (∀ g, PowerSeries.constantCoeff (F g) = 1) ∧
      (∀ g g', HaveEqualSingularities g g' → F g = F g') ∧ (Nonempty P.N → F = 1) ∧
      ∀ g g', HasSmoothShifts V g → HasSmoothShifts V g' → HaveEquivalentStates V g g' →
        ∃ u : FunctionalMap P ι, (IsEmpty P.N → u = id) ∧ ∀ c : ResidualBases g,
          AreEquivalentThrough c g' V u (F g • sumOverGraphs V c g)
            (F g' • sumOverGraphs V c g') := by
  rcases isEmpty_or_nonempty P.N with _ | hN
  · obtain ⟨F, h₁, h₂, h⟩ := exists_framingFunction_of_isEmpty (P := P) hcme hV
    refine ⟨F, h₁, h₂, fun h => (not_isEmpty_iff.2 h ‹_›).elim, fun g g' hg hg' hgg =>
      ⟨id, fun _ => rfl, fun c => ?_⟩⟩
    obtain ⟨z, hz, h⟩ := h g g' hg hg' hgg
    obtain ⟨u, rfl, hu⟩ := h c
    have hs := isSymmetricFunctional_sumOverGraphs (V := V) c g
    have h' := (hu.id_of_isEmpty hs).smul (hs.smul _) (F g')
    rwa [smul_smul, hz] at h'
  · refine ⟨1, fun _ => map_one _, fun _ _ _ => rfl, fun _ => rfl, fun g g' _ _ ⟨z, h⟩ => ?_⟩
    obtain ⟨c⟩ := nonempty_residualBases g
    obtain ⟨u, -, hu⟩ := h c
    refine ⟨u, fun h => (not_isEmpty_iff.2 hN h).elim, fun c' => ?_⟩
    rw [Pi.one_apply, Pi.one_apply, one_smul, one_smul]
    exact AreEquivalentThrough.of_bases m.succ_ne_zero c' hu

end StatementNotions.BVBFV
