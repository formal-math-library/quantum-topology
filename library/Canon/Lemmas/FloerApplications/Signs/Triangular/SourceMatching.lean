/-
A chain map whose source has the matched pairs is bijective in homology.
-/
import Canon.Lemmas.FloerApplications.Signs.Counts.UnitTriangular
import Canon.Lemmas.FloerApplications.Signs.Triangular.LevelMatching

/-!
# Matchings with the pairs in the source

When two crossings die the complex with the pairs is the source of the chain map.  If every other
generator has a unit to its partner, every pair a unit of the differential, and the other entries
between them no cycle, the map is bijective in homology.

## Main results

* `FarFloer.Signs.bijective_homology_of_sourceMatching`: bijective in homology.
-/

open Finsupp

noncomputable section

namespace FarFloer.Signs

variable {R : Type*} [CommRing R] {X Y E : Type*} [Finite X] [Finite E]
  {dY : (Y →₀ R) →ₗ[R] (Y →₀ R)} {dX : (X →₀ R) →ₗ[R] (X →₀ R)} {f : (Y →₀ R) →ₗ[R] (X →₀ R)}

/-- A chain map whose source consists of the partners of the generators of the target and of
matched pairs, all by units and without cycles, is bijective in homology. -/
theorem bijective_homology_of_sourceMatching (hdY : dY ∘ₗ dY = 0) (hf : f ∘ₗ dY = dX ∘ₗ f)
    (e : X ⊕ (E ⊕ E) ≃ Y) (unit : ∀ x, IsUnit (f (single (e (.inl x)) 1) x))
    (unit' : ∀ i, IsUnit (dY (single (e (.inr (.inl i))) 1) (e (.inr (.inr i)))))
    (acyclic : ∀ a : X ⊕ E, ¬ Relation.TransGen (fun a b => a ≠ b ∧ Sum.elim
      (f (single (e (Sum.map id Sum.inl a)) 1))
      (fun i => dY (single (e (Sum.map id Sum.inl a)) 1) (e (.inr (.inr i)))) b ≠ 0) a a) :
    (∀ a, dY a = 0 → f a ∈ LinearMap.range dX → a ∈ LinearMap.range dY) ∧
      ∀ b, dX b = 0 → ∃ a, dY a = 0 ∧ b - f a ∈ LinearMap.range dX := by
  have hs : Function.Injective fun a : X ⊕ E => e (Sum.map id Sum.inl a) :=
    e.injective.comp (Function.injective_id.sumMap Sum.inl_injective)
  have ht : Function.Injective fun i => e (.inr (.inr i)) :=
    e.injective.comp (Sum.inr_injective.comp Sum.inr_injective)
  set j : (X ⊕ E →₀ R) →ₗ[R] (Y →₀ R) := lmapDomain R R fun a => e (Sum.map id Sum.inl a)
  set π : (Y →₀ R) →ₗ[R] (E →₀ R) := lcomapDomain (fun i => e (.inr (.inr i))) ht
  set Ψ := sumFinsuppLEquivProdFinsupp R (M := R) (α := X) (β := E)
  have hker : ∀ v, π v = 0 → v ∈ LinearMap.range j := fun v hv => by
    refine ⟨comapDomain (fun a : X ⊕ E => e (Sum.map id Sum.inl a)) v hs.injOn,
      mapDomain_comapDomain _ hs v fun y hy => ?_⟩
    obtain ⟨x | i | i, rfl⟩ := e.surjective y
    · exact ⟨.inl x, rfl⟩
    · exact ⟨.inr i, rfl⟩
    · exact absurd (by simpa [π] using DFunLike.congr_fun hv i) (Finsupp.mem_support_iff.1 hy)
  have hbij : Function.Bijective (Ψ.symm.toLinearMap ∘ₗ (f ∘ₗ j).prod (π ∘ₗ dY ∘ₗ j)) := by
    have hentry : ∀ a b, (Ψ.symm.toLinearMap ∘ₗ (f ∘ₗ j).prod (π ∘ₗ dY ∘ₗ j)) (single a 1) b =
        Sum.elim (f (single (e (Sum.map id Sum.inl a)) 1))
          (fun i => dY (single (e (Sum.map id Sum.inl a)) 1) (e (.inr (.inr i)))) b := fun a b => by
      rcases b with x | i <;> simp [Ψ, j, π]
    refine bijective_of_isUnit_acyclic (Equiv.refl _) _ (fun a => ?_) fun a ha =>
      acyclic a (Relation.TransGen.mono (fun b c h => ⟨h.1, by rw [← hentry]; exact h.2⟩) _ _ ha)
    rw [hentry]
    rcases a with x | i
    exacts [unit x, unit' i]
  exact bijective_homology_of_bijective_source_part j π (fun v => LinearMap.congr_fun hdY v)
    (fun v => LinearMap.congr_fun hf v) hker
    ((Function.Bijective.of_comp_iff' Ψ.symm.bijective _).1 hbij)

end FarFloer.Signs
