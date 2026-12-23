import Canon.DGGPR.StateSpace.Proofs.Lyubashenko.Generation
import Canon.DGGPR.StateSpace.Proofs.Lyubashenko.Transport
import Canon.Lemmas.StatementNotions.LyubashenkoRepresentation.Unique

/-!
# Two of Lyubashenko's representations

Lyubashenko's representation depends on the choice of the cycles of the handles only up to an inner
automorphism of the mapping class group.  So a representation that is equivalent to one of them is
equivalent to all.

## Main results

* `StatementNotions.IsLyubashenkoRepresentation.exists_conj`: the inner automorphism.
* `StatementNotions.IsLyubashenkoRepresentation.exists_equiv`: equivalence to one and to all.
-/

open CategoryTheory MonoidalCategory TensorCat Surface
open scoped Manifold ContDiff

universe w v u

namespace StatementNotions.IsLyubashenkoRepresentation

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]
  {k : Type w} [Field k] [Preadditive C] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C} {F : C}
  {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {hF : IsDualCoend (𝟭 C) F i} {Λ : 𝟙_ C ⟶ F}
  {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {o : Manifold.Orientation (𝓡 2) S} {n : ℕ}
  {ρ ρ' : Mod o (∅ : Set S) →* LinearEquiv.ProjGenLinGroup k (𝟙_ C ⟶ BraidRep.tensorPow F (n + 1))}

/-- Two of Lyubashenko's representations differ by an inner automorphism. -/
theorem exists_conj (h : IsLyubashenkoRepresentation θ hF Λ o ρ)
    (h' : IsLyubashenkoRepresentation θ hF Λ o ρ') :
    ∃ m, ∀ f, ρ f = ρ' (m * f * m⁻¹) := by
  obtain ⟨A, B, D, E, U, a, b, d, e, hop, hc, h⟩ := h
  obtain ⟨A', B', D', E', U', a', b', d', e', hop', hc', h'⟩ := h'
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hop.unique hop'
  obtain ⟨m, hm⟩ := hc.exists_twists_conj hc' o
  have key {c c' : Set S} {z : BraidRep.tensorPow F (n + 1) ≅ BraidRep.tensorPow F (n + 1)}
      (h1 : (∃ s, IsDehnTwist o ∅ c s) ∧ ∀ s, IsDehnTwist o ∅ c s →
        ρ s⁻¹ = QuotientGroup.mk (Linear.homCongr k (Iso.refl (𝟙_ C)) z))
      (h2 : (∃ s, IsDehnTwist o ∅ c' s) ∧ ∀ s, IsDehnTwist o ∅ c' s →
        ρ' s⁻¹ = QuotientGroup.mk (Linear.homCongr k (Iso.refl (𝟙_ C)) z))
      (hcc : ∀ t t', IsDehnTwist o ∅ c t → IsDehnTwist o ∅ c' t' → t' = m * t * m⁻¹) :
      ∃ t, IsDehnTwist o ∅ c t ∧ ρ t = ρ'.comp (MulAut.conj m).toMonoidHom t := by
    obtain ⟨⟨t, ht⟩, h1⟩ := h1
    obtain ⟨⟨t', ht'⟩, h2⟩ := h2
    refine ⟨t, ht, inv_injective ?_⟩
    rw [← map_inv, h1 t ht, ← h2 t' ht', hcc t t' ht ht', map_inv]
    rfl
  have := hc.monoidHom_ext (ρ := ρ) (ρ' := ρ'.comp (MulAut.conj m).toMonoidHom)
    (fun k => key (h k).1 (h' k).1 fun t t' => (hm k t t').1)
    (fun k => key (h k).2.1 (h' k).2.1 fun t t' => (hm k t t').2.1)
    fun k => key (h k).2.2.1 (h' k).2.2.1 fun t t' => (hm k t t').2.2.1
  exact ⟨m, fun f => DFunLike.congr_fun this f⟩

/-- A projective representation whose inverse transposes are equivalent to one of Lyubashenko's
representations is so related to all of them. -/
theorem exists_equiv {V : Type*} [AddCommGroup V] [Module k V]
    {ρV : Mod o (∅ : Set S) →* LinearEquiv.ProjGenLinGroup k V}
    (h : IsLyubashenkoRepresentation θ hF Λ o ρ) (h' : IsLyubashenkoRepresentation θ hF Λ o ρ')
    {φ : Module.Dual k V ≃ₗ[k] (𝟙_ C ⟶ BraidRep.tensorPow F (n + 1))}
    (hφ : ∀ f (q : V ≃ₗ[k] V) (A : (𝟙_ C ⟶ BraidRep.tensorPow F (n + 1)) ≃ₗ[k] _),
      ρV f = QuotientGroup.mk q → ρ' f = QuotientGroup.mk A →
        ∃ c : k, c ≠ 0 ∧ ∀ x : Module.Dual k V, φ (x ∘ₗ q.symm.toLinearMap) = c • A (φ x)) :
    ∃ φ : Module.Dual k V ≃ₗ[k] (𝟙_ C ⟶ BraidRep.tensorPow F (n + 1)),
      ∀ f (q : V ≃ₗ[k] V) (A : (𝟙_ C ⟶ BraidRep.tensorPow F (n + 1)) ≃ₗ[k] _),
        ρV f = QuotientGroup.mk q → ρ f = QuotientGroup.mk A →
          ∃ c : k, c ≠ 0 ∧ ∀ x : Module.Dual k V, φ (x ∘ₗ q.symm.toLinearMap) = c • A (φ x) := by
  obtain ⟨m, hm⟩ := h.exists_conj h'
  obtain ⟨M, hM⟩ := QuotientGroup.mk_surjective (ρ' m)
  refine ⟨φ.trans M, fun f q A hq hA => ?_⟩
  obtain ⟨c, hc, hx⟩ := hφ f q (M⁻¹ * A * M) hq <| by
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hM, ← hA, hm f, map_mul,
      map_mul, map_inv]
    group
  refine ⟨c, hc, fun x => ?_⟩
  rw [LinearEquiv.trans_apply, hx, map_smul]
  exact congrArg (c • ·) (M.apply_symm_apply _)

end StatementNotions.IsLyubashenkoRepresentation
