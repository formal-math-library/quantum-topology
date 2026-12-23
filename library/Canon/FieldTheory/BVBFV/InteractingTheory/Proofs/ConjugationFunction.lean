/-
The conjugation between the states of two gauge fixings as a function of their singularities.
-/
import Canon.FieldTheory.BVBFV.InteractingTheory.Proofs.FramingFactor

/-!
# The conjugation as a function of the singularities

The states of two gauge fixings are equivalent through a conjugation of boundary operators, and a
change of the propagators by smooth forms keeps it.  So it can be chosen once for all gauge fixings
with given singularities, and as the identity if these agree.

## Main results

* `StatementNotions.BVBFV.AreEquivalentThrough.congr`: functionals symmetric in the letters count.
* `StatementNotions.BVBFV.exists_conjugationFunction`: **one conjugation for each two singularities.**
-/

open BVBFV FurtherNotions.BVBFVTests QuantisationTheory.BVBFV FieldTheoryResults.BVBFV
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions.BVBFV

/-- An equivalence of states sees a conjugation only on the functionals symmetric in the letters of
composite fields. -/
theorem AreEquivalentThrough.congr {n : ℕ} {P : PolarisedManifold n} {gf gf' : GaugeFixing P}
    {ι : Type} [Fintype ι] {c : ResidualBases gf} {V : Interaction n P.M ι}
    {Ψ Ψ' : List (c.gaugeData.variables ι).Point → StateRing}
    {u v : (List ((c.gaugeData.boundaryData gf'.propagator).variables ι).Point → StateRing) →
      List ((c.gaugeData.boundaryData gf'.propagator).variables ι).Point → StateRing}
    (hΨ : IsSymmetricFunctional Ψ)
    (hΩ : ∀ F ∈ symmetricFunctionals ι (c.gaugeData.boundaryData gf'.propagator),
      boundaryOperator V (c.gaugeData.boundaryData gf.propagator) P.boundaryOrientation F ∈
        symmetricFunctionals ι (c.gaugeData.boundaryData gf'.propagator))
    (huv : ∀ F ∈ symmetricFunctionals ι (c.gaugeData.boundaryData gf'.propagator), v F = u F)
    (h : AreEquivalentThrough c gf' V u Ψ Ψ') : AreEquivalentThrough c gf' V v Ψ Ψ' := by
  obtain ⟨hu, ξ, hξ, hd, he⟩ := h
  rw [extendToResidual_with_eta (η' := c.gaugeData.eta)] at he
  refine ⟨fun F hF hFw => ?_, ξ, hξ, hd, Eq.trans (congrArg (Ψ' - ·)
    ((extendToResidual_with_eta v Ψ).trans (funext fun l => congrArg (_ * ·)
      (congrFun (huv _ (isSymmetricFunctional_comp_withResidualTail hΨ l)) _)))) he⟩
  have hs : F ∈ symmetricFunctionals ι (c.gaugeData.boundaryData gf'.propagator) := ⟨hF, hFw⟩
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := hu F hF hFw
  rw [huv F hs]
  exact ⟨h₁, h₂, fun F' hF' hFw' => (huv _ (add_mem hs ⟨hF', hFw'⟩)).trans
      ((h₃ F' hF' hFw').trans (congrArg (u F + ·) (huv F' ⟨hF', hFw'⟩).symm)),
    fun a => (huv _ (Submodule.smul_mem _ a hs)).trans (h₄ a), h₅, h₆, (huv _ (hΩ F hs)).trans h₇⟩

variable {m : ℕ} {P : PolarisedManifold (m + 1)} {ι : Type} [Fintype ι] [DecidableEq ι]
  {V : Interaction (m + 1) P.M ι}

/-- **One conjugation for each two singularities**: if the states of all gauge fixings in `K`, times
a function of the singularity, are equivalent through conjugations in `Q`, then these can be chosen
as a function of the singularities of the two gauge fixings, with the identity where they agree. -/
theorem exists_conjugationFunction (hcme : V.SatisfiesCME) (hV : V.IsUnimodular)
    {K : Set (GaugeFixing P)} (hK : ∀ g ∈ K, HasSmoothShifts V g) {F : GaugeFixing P → StateRing}
    (hF : ∀ g g', HaveEqualSingularities g g' → F g = F g')
    {Q : Set (FunctionalMap P ι)} (hQ : id ∈ Q)
    (h : ∀ g ∈ K, ∀ g' ∈ K, ∃ u ∈ Q, ∀ c : ResidualBases g, AreEquivalentThrough c g' V u
      (F g • sumOverGraphs V c g) (F g' • sumOverGraphs V c g')) :
    ∃ u : GaugeFixing P → GaugeFixing P → FunctionalMap P ι,
      (∀ g g', u g g' ∈ Q) ∧ (∀ g k, HaveEqualSingularities g k → u g k = id) ∧
      (∀ g g' k k', HaveEqualSingularities g k → HaveEqualSingularities g' k' →
        u g g' = u k k') ∧
      ∀ g ∈ K, ∀ g' ∈ K, ∀ c : ResidualBases g, AreEquivalentThrough c g' V (u g g')
        (F g • sumOverGraphs V c g) (F g' • sumOverGraphs V c g') := by
  have hid : ∀ {g k : GaugeFixing P}, g ∈ K → HaveEqualSingularities g k → ∀ c : ResidualBases g,
      AreEquivalentThrough c k V id (F g • sumOverGraphs V c g) (F k • sumOverGraphs V c k) :=
    fun {g k} hg hs c => by
      rw [← hF g k hs]
      obtain ⟨γ, hγ, he⟩ := hs
      exact (areEquivalentThrough_id_of_smooth hcme hV hγ he (hK g hg c)).smul
        (isSymmetricFunctional_sumOverGraphs c g) (F g)
  let s : Setoid (GaugeFixing P) := ⟨HaveEqualSingularities, .refl, .symm, .trans⟩
  let T : Quotient s → Quotient s → Set (FunctionalMap P ι) := fun x y =>
    {u | u ∈ Q ∧ (x = y → u = id) ∧ ∃ k ∈ K, ∃ k' ∈ K, Quotient.mk s k = x ∧
      Quotient.mk s k' = y ∧ ∀ c : ResidualBases k, AreEquivalentThrough c k' V u
        (F k • sumOverGraphs V c k) (F k' • sumOverGraphs V c k')}
  have hex : ∀ x y, ∃ u, ((T x y).Nonempty → u ∈ T x y) ∧ u ∈ Q ∧ (x = y → u = id) := fun x y =>
    (T x y).eq_empty_or_nonempty.elim
      (fun h => ⟨id, fun h' => (h'.ne_empty h).elim, hQ, fun _ => rfl⟩)
      fun ⟨u, hu⟩ => ⟨u, fun _ => hu, hu.1, hu.2.1⟩
  choose e he heQ heid using hex
  refine ⟨fun g g' => e (Quotient.mk s g) (Quotient.mk s g'), fun g g' => heQ _ _,
    fun g k hs => heid _ _ (Quotient.sound hs), fun g g' k k' hs hs' =>
      congrArg₂ e (Quotient.sound hs) (Quotient.sound hs'), fun g hg g' hg' c => ?_⟩
  obtain ⟨-, -, k, hk, k', hk', hgk, hgk', hu⟩ := he (Quotient.mk s g) (Quotient.mk s g') (by
    by_cases hs : Quotient.mk s g = Quotient.mk s g'
    · exact ⟨id, hQ, fun _ => rfl, g, hg, g', hg', rfl, rfl, hid hg (Quotient.exact hs)⟩
    · obtain ⟨u, hu, h⟩ := h g hg g' hg'
      exact ⟨u, hu, fun h => (hs h).elim, g, hg, g', hg', rfl, rfl, h⟩)
  have hs : ∀ k, IsSymmetricFunctional (G := c.gaugeData) (F k • sumOverGraphs V c k) := fun k =>
    (isSymmetricFunctional_sumOverGraphs c k).smul (F k)
  exact AreEquivalentThrough.trans (c := c) (gf₁ := k') (gf' := g') (u₂ := id) m.succ_ne_zero
    (hs g) (hs k') (AreEquivalentThrough.trans (c := c) (gf₁ := k) (gf' := k') (u₁ := id)
      m.succ_ne_zero (hs g) (hs k) (hid hg (Quotient.exact hgk.symm) c) (hu (transportedBases c k)))
    (hid hk' (Quotient.exact hgk') (transportedBases c k'))

end StatementNotions.BVBFV
