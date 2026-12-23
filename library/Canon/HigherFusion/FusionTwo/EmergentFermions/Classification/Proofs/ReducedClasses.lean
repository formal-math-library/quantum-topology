import Canon.HigherFusion.FusionTwo.EmergentFermions.Classification.Proofs
import Canon.Lemmas.HigherFusion.FusionTwo.BraidedEquivalenceSymm
import Canon.Lemmas.FurtherProofs.EmergentFermions.Orders.BraidedTrans
import Canon.Lemmas.FurtherProofs.EmergentFermions.PointParticles.BraidedEquivalence
import Canon.Lemmas.StatementNotions.Supercohomology.FiniteClasses
import Canon.Lemmas.StatementNotions.Supercohomology.ReducedPairs

/-!
# Topological orders with emergent fermions and reduced classes with an anomaly

A reduced class of the space `BG` of a finite supergroup `(G, ε)` is a pair `(α, β)` of an anomaly
`α` and a trivialisation `β` of its pullback to `BG`.  The classes of supercohomology modulo the
point are those with `α = 0`, and they classify the topological orders with a gapped boundary.  So
does the restriction to them of every classification of topological orders by all reduced classes.

## Main results

* `AdditionalLemmas.exists_anomalyFree`, `AdditionalLemmas.hasGappedBoundary_iff_of_equiv`: the orders with a
  gapped boundary are those of the classes without an anomaly.
* `StatementNotions.Delooping.hasGappedBoundary_iff`: the same for the reduced classes with
  coefficients in the spectrum `sW`.
-/

open CategoryTheory Bicategory Opposite HigherFusion StatementNotions
open FurtherProofs.EmergentFermions

universe u

namespace AdditionalLemmas

variable {S : FiniteSupergroup.{0}} {R : Type u} {pull : FiniteSupergroup.Iso S S → R → R}
  {anomalyFree : Set R} {Ψ : R → TopologicalOrder}

/-- **Orders with a gapped boundary are those of classes without an anomaly.**  Let `R` be the
reduced classes of a finite supergroup `S` with fermions, of which those without an anomaly are the
classes of supercohomology modulo the point.  Suppose that all reduced classes `ω` have topological
orders `Ψ ω`, that two of these orders are equivalent exactly when an automorphism of `S` carries
one class to the other, and that the orders of the classes without an anomaly have gapped boundaries
and the point particles of `S`.  Then every order with a gapped boundary and these point particles
is the order of a class without an anomaly. -/
theorem exists_anomalyFree (hS : S.IsFermionic) (e : SupercohomologyModPoint S ≃ anomalyFree)
    (he : ∀ i a, (e (.pullback ⟨i.1.toMonoidHom, i.2⟩ a)).1 = pull i (e a).1)
    (h₁ : ∀ ω ∈ anomalyFree,
      HasGappedBoundary (Ψ ω).braiding ∧ HasPointParticles ℂ (Ψ ω).monoidal S)
    (h₂ : ∀ ω ω', AreBraidedEquivalent ℂ (Ψ ω).braiding (Ψ ω').braiding ↔ ∃ i, pull i ω' = ω)
    {A : TopologicalOrder} (hA : HasGappedBoundary A.braiding)
    (hA' : HasPointParticles ℂ A.monoidal S) :
    ∃ ω ∈ anomalyFree, AreBraidedEquivalent ℂ A.braiding (Ψ ω).braiding := by
  have hl (A : TopologicalOrder) : LocallyLinear ℂ A.carrier :=
    A.isFusionTwoCategory.isLinear.toLocallyLinear
  have symm {A B : TopologicalOrder} (h : AreBraidedEquivalent ℂ A.braiding B.braiding) :
      AreBraidedEquivalent ℂ B.braiding A.braiding :=
    have := hl B
    areBraidedEquivalent_symm ℂ h
  have trans {A B C : TopologicalOrder} (h : AreBraidedEquivalent ℂ A.braiding B.braiding)
      (h' : AreBraidedEquivalent ℂ B.braiding C.braiding) :
      AreBraidedEquivalent ℂ A.braiding C.braiding := areBraidedEquivalent_trans h h'
  obtain ⟨-, hu, hf, Φ, k₁, k₂, k₃⟩ := topologicalOrder_emergentFermions_classification_proved
  -- the orders with a gapped boundary are those of classes modulo the point
  have key {A : TopologicalOrder} (h : HasGappedBoundary A.braiding)
      (h' : HasPointParticles ℂ A.monoidal S) :
      ∃ a, AreBraidedEquivalent ℂ A.braiding (Φ S hS a).braiding := by
    obtain ⟨T, hT, x, hx⟩ := k₂ _ h ((hf _ S h').2 hS)
    have := hl (Φ T hT x)
    obtain ⟨i⟩ := hu _ S T h' (hasPointParticles_of_areBraidedEquivalent hx (k₁ T hT x).2)
    exact ⟨_, trans hx (symm ((k₃ S hS (.pullback ⟨i.1.toMonoidHom, i.2⟩ x) T hT x).2 ⟨i, rfl⟩))⟩
  choose f hf' using fun a => key (h₁ _ (e a).2).1 (h₁ _ (e a).2).2
  have hs (a b) : AreBraidedEquivalent ℂ (Ψ (e a).1).braiding (Ψ (e b).1).braiding ↔
      AreBraidedEquivalent ℂ (Φ S hS a).braiding (Φ S hS b).braiding :=
    (h₂ _ _).trans ((exists_congr fun i => by
      rw [← he, Subtype.coe_inj, e.apply_eq_iff_eq]).trans (k₃ S hS a S hS b).symm)
  -- there are finitely many
  let s : Setoid (SupercohomologyModPoint S) :=
    { r := fun a b => AreBraidedEquivalent ℂ (Φ S hS a).braiding (Φ S hS b).braiding
      iseqv :=
        { refl := fun a => areBraidedEquivalent_refl ℂ _ _
          symm := symm
          trans := trans } }
  have hg (a b) (h : s a b) : s (f a) (f b) :=
    trans (symm (hf' a)) (trans ((hs a b).2 h) (hf' b))
  let g : Quotient s → Quotient s := Quotient.map f hg
  have : Finite (SupercohomologyModPoint S) :=
    have := finite_supercohomologyFour hS
    Finite.of_surjective _ (QuotientAddGroup.mk_surjective (s :=
      (supercohomologyFour.map (classifyingMap S.toPoint).op).hom.range))
  have hi : Function.Injective g := by
    rintro ⟨a⟩ ⟨b⟩ h
    exact Quotient.sound ((hs a b).1 (trans (hf' a) (trans (Quotient.exact h) (symm (hf' b)))))
  obtain ⟨a, ha⟩ := key hA hA'
  obtain ⟨⟨b⟩, hb⟩ := Finite.surjective_of_injective hi ⟦a⟧
  exact ⟨_, (e b).2, trans ha (trans (symm (Quotient.exact hb)) (symm (hf' b)))⟩

/-- In a classification of topological orders by all reduced classes, in which the orders of the
classes without an anomaly have gapped boundaries, the others have none. -/
theorem hasGappedBoundary_iff_of_equiv (hS : S.IsFermionic)
    (hpull : ∀ i, ∀ ω ∈ anomalyFree, pull i ω ∈ anomalyFree)
    (e : SupercohomologyModPoint S ≃ anomalyFree)
    (he : ∀ i a, (e (.pullback ⟨i.1.toMonoidHom, i.2⟩ a)).1 = pull i (e a).1)
    (h₁ : ∀ ω, HasPointParticles ℂ (Ψ ω).monoidal S)
    (h₂ : ∀ ω ω', AreBraidedEquivalent ℂ (Ψ ω).braiding (Ψ ω').braiding ↔ ∃ i, pull i ω' = ω)
    (h₃ : ∀ ω ∈ anomalyFree, HasGappedBoundary (Ψ ω).braiding) (ω : R) :
    HasGappedBoundary (Ψ ω).braiding ↔ ω ∈ anomalyFree := by
  refine ⟨fun h => ?_, h₃ ω⟩
  obtain ⟨ω', h', h''⟩ := exists_anomalyFree hS e he (fun ω hω => ⟨h₃ ω hω, h₁ ω⟩) h₂ h (h₁ ω)
  obtain ⟨i, rfl⟩ := (h₂ ω ω').1 h''
  exact hpull i ω' h'

end AdditionalLemmas

namespace StatementNotions.Delooping

open FurtherProofs

variable {h : Superspace.{0}ᵒᵖ ⥤ AddCommGrpCat.{1}} (W : Delooping h) {S : FiniteSupergroup.{0}}

/-- The anomaly `α` of a reduced class `(α, β)` is trivial. -/
def IsAnomalyFree (ω : W.ReducedClass S) : Prop :=
  ∃ y : W.Pair S, ⟦y⟧ = ω ∧ Nonempty (y.anomaly ≅ constMap W.zero _)

/-- **The classification of the orders with a gapped boundary does not depend on the reduced classes
with an anomaly.**  The reduced classes are the pairs `(α, β)` of Definition V.1, p. 24 of
johnson-freyd-classification-topological-orders, with all anomalies `α`.  Their coefficients are
the spectrum `sW`: the elements of `h` are the classes of maps to the Witt space, and `W` is a
superspace of degree five for it.

Let `Ψ` classify topological orders with the point particles of a supergroup `S` by all its reduced
classes, and let the orders of the classes without an anomaly have gapped boundaries.  Then the
others have none, and every order with a gapped boundary and these point particles is the order of a
class without an anomaly. -/
theorem hasGappedBoundary_iff {K : Superspace.{1}} [SSet.KanComplex K.X]
    (i : h ⋙ forget AddCommGrpCat ≅ Superspace.lift.op ⋙ mapClasses K)
    (hK : (witt ℂ).AreEquivalent K) (hS : S.IsFermionic) {Ψ : W.ReducedClass S → TopologicalOrder}
    (h₁ : ∀ ω, HasPointParticles ℂ (Ψ ω).monoidal S)
    (h₂ : ∀ ω ω', AreBraidedEquivalent ℂ (Ψ ω).braiding (Ψ ω').braiding ↔
      ∃ e : FiniteSupergroup.Iso S S, ReducedClass.pullback W ⟨e.1.toMonoidHom, e.2⟩ ω' = ω)
    (h₃ : ∀ ω, W.IsAnomalyFree ω → HasGappedBoundary (Ψ ω).braiding) :
    (∀ ω, HasGappedBoundary (Ψ ω).braiding ↔ W.IsAnomalyFree ω) ∧
      ∀ A : TopologicalOrder, HasGappedBoundary A.braiding → HasPointParticles ℂ A.monoidal S →
        ∃ ω, W.IsAnomalyFree ω ∧ AreBraidedEquivalent ℂ A.braiding (Ψ ω).braiding := by
  obtain ⟨-, b, -, -, hb⟩ := W.exists_equiv_anomalyFreeClass i hK
  have he (e : FiniteSupergroup.Iso S S) (a) := hb ⟨e.1.toMonoidHom, e.2⟩ a
  refine ⟨AdditionalLemmas.hasGappedBoundary_iff_of_equiv (anomalyFree := {ω | W.IsAnomalyFree ω})
    (pull := fun e => ReducedClass.pullback W ⟨e.1.toMonoidHom, e.2⟩) hS ?_ (b S) he h₁ h₂ h₃,
    fun A hA hA' => AdditionalLemmas.exists_anomalyFree (anomalyFree := {ω | W.IsAnomalyFree ω})
      (pull := fun e => ReducedClass.pullback W ⟨e.1.toMonoidHom, e.2⟩) hS (b S) he
      (fun ω hω => ⟨h₃ ω hω, h₁ ω⟩) h₂ hA hA'⟩
  rintro e _ ⟨y, rfl, hy⟩
  exact ⟨_, rfl, hy⟩

end StatementNotions.Delooping
