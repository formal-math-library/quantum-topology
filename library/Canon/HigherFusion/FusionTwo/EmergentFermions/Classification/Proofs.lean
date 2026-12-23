import Canon.HigherFusion.FusionTwo.EmergentFermions.Classification.Statements
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.CentralAbsorption
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.IsingMonodromy
import Canon.Lemmas.FurtherProofs.EmergentFermions.Orders.PointParticles
import Canon.Lemmas.FurtherProofs.EmergentFermions.Orders.Proofs.Functoriality
import Canon.Lemmas.FurtherProofs.EmergentFermions.Orders.Proofs.Normalisation
import Canon.Lemmas.FurtherProofs.EmergentFermions.PointParticles.Presentation
import Canon.Lemmas.FurtherProofs.EmergentFermions.Supergroup.Fermionic
import Canon.Lemmas.FurtherProofs.EmergentFermions.Supergroup.Unique

/-!
# Topological orders with emergent fermions are twisted fermionic gauge theories

* `ComplementaryLemmas.exists_orderOfClass`: the orders of supercohomology classes, with their boundaries.
* `HigherFusion.topologicalOrder_emergentFermions_classification_proved`: the theorem.
-/

open CategoryTheory Bicategory MonoidalCategory StatementNotions StatementNotions.Supercocycle
open HigherFusion FurtherNotions FurtherProofs.EmergentFermions

namespace ComplementaryLemmas

/-- **The topological orders of supercohomology classes.** There is a map from triples `(G, ε, ω)`
with `ε ≠ 1` to topological orders that classifies the orders with emergent fermions and a gapped
boundary. If a homomorphism of supergroups pulls one class back to another, their orders have
boundaries with a linear monoidal functor between them. The order of an ordinary cocycle of `G/ε`
has a boundary that contains the 2-vector spaces that `G/ε` grades and the cocycle twists. -/
theorem exists_orderOfClass :
    ∃ Φ : (S : FiniteSupergroup.{0}) → S.IsFermionic → SupercohomologyModPoint S → TopologicalOrder,
      (∀ S hS ω, HasGappedBoundary (Φ S hS ω).braiding ∧
        HasPointParticles ℂ (Φ S hS ω).monoidal S) ∧
      (∀ A : TopologicalOrder, HasGappedBoundary A.braiding → HasEmergentFermions ℂ A.monoidal →
        ∃ S hS ω, AreBraidedEquivalent ℂ A.braiding (Φ S hS ω).braiding) ∧
      (∀ S hS ω T hT ω',
        AreBraidedEquivalent ℂ (Φ S hS ω).braiding (Φ T hT ω').braiding ↔
          ∃ e : FiniteSupergroup.Iso S T,
            SupercohomologyModPoint.pullback ⟨e.1.toMonoidHom, e.2⟩ ω' = ω) ∧
      (∀ S hS T hT (p : S.carrier →* T.carrier) (hp : p S.parity = T.parity) ω,
        ∃ C D : FermionicFusionTwoCategory,
          IsLinearDrinfeldCentre (Φ S hS (.pullback ⟨p, hp⟩ ω)).braiding ℂ C.monoidal ∧
          IsLinearDrinfeldCentre (Φ T hT ω).braiding ℂ D.monoidal ∧
          ∃ F : MonoidalHomomorphism C.monoidal D.monoidal, F.toPseudofunctor.IsLinear ℂ) ∧
      ∀ (S : FiniteSupergroup.{0}) hS (α : (Fin 4 → S.carrier ⧸ Subgroup.zpowers S.parity) → ℂˣ)
        (hα : IsNormalizedCocycle α), ∃ C : FermionicFusionTwoCategory,
          IsLinearDrinfeldCentre (Φ S hS (ordinaryClass S α hα)).braiding ℂ C.monoidal ∧
          ∃ F : MonoidalHomomorphism (GradedTwoVect.monoidal α hα) C.monoidal,
            F.toPseudofunctor.IsLinear ℂ ∧
            ∀ x y, (∃ f : F.obj x ⟶ F.obj y, ¬ Limits.IsZero f) →
              ∃ f : x ⟶ y, ¬ Limits.IsZero f := by
  obtain ⟨M, _, _, _, _, _, F, ⟨P⟩, _, σ, hσ', hσ, hm, hall⟩ := exists_lineCrossing_monodromy
  have : MonoidalPreadditive M := TensorCat.IsMultitensor.monoidalPreadditiveB (k := ℂ)
  have : MonoidalLinear ℂ M := TensorCat.IsMultitensor.monoidalLinear (k := ℂ)
  have hF : F.IsIsing := ⟨σ, hσ', hσ, hall⟩
  have hP : P.IsCentral hσ := P.isCentral_of_monodromy hσ hall hm
  have h (S : FiniteSupergroup.{0}) (hS : S.IsFermionic) (ω : SupercohomologyModPoint S) :
      ∃ (A : TopologicalOrder) (γ : _) (x : GroupCocycle S γ) (d : FermionDatum),
        QuotientAddGroup.mk x.cls = ω ∧ Matches x.val d.cochain d.scalar ∧ IsGauging P d A := by
    obtain ⟨ω, rfl⟩ := QuotientAddGroup.mk_surjective ω
    obtain ⟨γ, ⟨x₀⟩⟩ := nonempty_groupCocycle hS
    obtain ⟨x, rfl⟩ := x₀.exists_cls_eq hS ω
    obtain ⟨d, hd⟩ := x.isInvariant.exists_matches hS
    obtain ⟨A, hA⟩ := exists_isGauging P d hF
    exact ⟨A, γ, x, d, rfl, hd, hA⟩
  choose Φ γ x d hω hd hΦ using h
  refine ⟨Φ, fun S hS ω => ⟨(hΦ S hS ω).hasGappedBoundary, ?_⟩, fun A hb hA => ?_,
    fun S hS ω T hT ω' => ⟨fun h => ?_, ?_⟩, fun S hS T hT p hp ω => ?_, fun S hS α hα =>
      exists_boundary_gradedTwoVect hF hσ hσ' hP hS hα (hω S hS (ordinaryClass S α hα)) (hd S hS _)
        (hΦ S hS _)⟩
  · obtain ⟨D, _, _, _, MD, hD, ⟨p⟩, hA⟩ := hΦ S hS ω
    exact hasPointParticles_of_presentation hF _ (hd S hS ω) hD p _ hA
  · obtain ⟨S, hS, γ', y, d', hy, hA⟩ := exists_isGauging_of_hasEmergentFermions P hF hb hA
    exact ⟨S, hS, QuotientAddGroup.mk y.cls, areBraidedEquivalent_of_mk_cls_eq hF hσ hσ' hP hS
      (hω S hS _).symm hy (hd S hS _) hA (hΦ S hS _)⟩
  · obtain ⟨e, he⟩ := exists_pullback_eq_of_areBraidedEquivalent hF hσ hσ' hP hS hT (hd S hS ω)
      (hd T hT ω') (hΦ S hS ω) (hΦ T hT ω') h
    exact ⟨e, by rw [← hω T hT ω', he, hω]⟩
  · rintro ⟨e, he⟩
    obtain ⟨y, hy, hy'⟩ := exists_cls_comap ⟨e.1.toMonoidHom, e.2⟩ (x T hT ω')
    refine areBraidedEquivalent_of_mk_cls_eq hF hσ hσ' hP hS ((hω S hS ω).trans (he.symm.trans
      ((congrArg _ (hω T hT ω').symm).trans (congrArg QuotientAddGroup.mk hy'.symm))))
      (hd S hS ω) (hy ▸ (hd T hT ω').pullback e) (hΦ S hS ω) (hΦ T hT ω')
  · refine exists_boundary_homomorphism hF hσ hσ' hP hS ⟨p, hp⟩ ?_ (hd S hS _) (hd T hT ω)
      (hΦ S hS _) (hΦ T hT ω)
    rw [hω, hω]

end ComplementaryLemmas

namespace HigherFusion

/-- Point particles form a symmetric fusion category, and an order with emergent fermions and a
gapped boundary has a boundary whose only point particles are the fermion and the unit.

Route: the source deduces the theorem from its Theorem 8, the classification of fermionic orders, by
Galois descent. We use neither and stay with bosonic orders. Theorem 7 is Deligne's theorem
(`isSupergroupRep_of_symmetric`): the point particles are the representations of a finite
supergroup (`exists_hasPointParticles`), which they determine (`nonempty_iso_of_hasPointParticles`).
The condensation to a trivial order by Theorem 3 becomes the condensation to a boundary with a
fermion (`exists_fermionic_boundary`), whose simple objects form a group (`exists_group_of_lines`).
Where the source takes the spectrum of invertible fermionic orders and reduces it to supercohomology
by Corollary V.4, the associator and the pentagonator of this boundary give a cocycle in coordinates
(`exists_isGauging_of_hasEmergentFermions`), and every cocycle comes from a boundary
(`exists_isGauging`). The classes of the point do not change the order
(`isLinearDrinfeldCentre_of_addTwist`), and the order determines the class up to these
(`exists_iso_of_isLinearDrinfeldCentre`). The map itself is `ComplementaryLemmas.exists_orderOfClass`. -/
theorem topologicalOrder_emergentFermions_classification_proved :
    (∀ A : TopologicalOrder, ∃ S : FiniteSupergroup.{0}, HasPointParticles ℂ A.monoidal S) ∧
    (∀ (A : TopologicalOrder) (S T : FiniteSupergroup.{0}), HasPointParticles ℂ A.monoidal S →
      HasPointParticles ℂ A.monoidal T → Nonempty (FiniteSupergroup.Iso S T)) ∧
    (∀ (A : TopologicalOrder) (S : FiniteSupergroup.{0}), HasPointParticles ℂ A.monoidal S →
      (HasEmergentFermions ℂ A.monoidal ↔ S.IsFermionic)) ∧
    ∃ Φ : (S : FiniteSupergroup.{0}) → S.IsFermionic → SupercohomologyModPoint S → TopologicalOrder,
      (∀ S hS ω, HasGappedBoundary (Φ S hS ω).braiding ∧
        HasPointParticles ℂ (Φ S hS ω).monoidal S) ∧
      (∀ A : TopologicalOrder, HasGappedBoundary A.braiding → HasEmergentFermions ℂ A.monoidal →
        ∃ S hS ω, AreBraidedEquivalent ℂ A.braiding (Φ S hS ω).braiding) ∧
      ∀ S hS ω T hT ω',
        AreBraidedEquivalent ℂ (Φ S hS ω).braiding (Φ T hT ω').braiding ↔
          ∃ e : FiniteSupergroup.Iso S T,
            SupercohomologyModPoint.pullback ⟨e.1.toMonoidHom, e.2⟩ ω' = ω := by
  obtain ⟨Φ, h, h', h'', -⟩ := ComplementaryLemmas.exists_orderOfClass
  exact ⟨exists_hasPointParticles, fun A S T => nonempty_iso_of_hasPointParticles,
    fun A S => hasEmergentFermions_iff_isFermionic, Φ, h, h', h''⟩

end HigherFusion
