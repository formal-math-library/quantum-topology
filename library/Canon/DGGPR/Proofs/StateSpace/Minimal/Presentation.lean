/-
Presentations of the quotients by the minimal kernel through lifts.
-/
import Canon.DGGPR.Proofs.StateSpace.Minimal.Kernel
import Mathlib.Logic.Relation

/-!
# Presentations by lifts

Let every morphism to `X` from an object of the class lift through one of the morphisms
`g i : R i ⟶ X`, and let any two lifts of one morphism from the unit be linked through pairs.
Then the families of maps on the `R i` that agree on the pairs are the maps on the quotient at
`X`.

## Main definitions

* `DGGPR.StateSpace.Linked`: lifts linked through pairs.

## Main results

* `DGGPR.StateSpace.existsUnique_map_of_lifts`.
* `DGGPR.StateSpace.iSup_range_eq_top_of_lifts`.
-/

noncomputable section

open CategoryTheory MonoidalCategory Canon Canon.SpinTQFT

namespace DGGPR.StateSpace

universe w v u

variable {𝒞 : Type u} [Category.{v} 𝒞] [MonoidalCategory 𝒞] {k : Type w} [Field k]
  {τ : (𝟙_ 𝒞 ⟶ 𝟙_ 𝒞) → k} {P : 𝒞 → Prop} {X : 𝒞}

/-- Two fillings of members of a family are linked when a chain of pairs joins them: a filling of
the source of a pair gives its two composites. -/
def Linked {ι π : Type*} {R : ι → 𝒞} {D : π → 𝒞} {s t : π → ι} (c : ∀ p, D p ⟶ R (s p))
    (c' : ∀ p, D p ⟶ R (t p)) : (Σ i, 𝟙_ 𝒞 ⟶ R i) → (Σ i, 𝟙_ 𝒞 ⟶ R i) → Prop :=
  Relation.EqvGen fun a b => ∃ p z, a = ⟨s p, z ≫ c p⟩ ∧ b = ⟨t p, z ≫ c' p⟩

variable {ι π : Type*} {R : ι → 𝒞} {D : π → 𝒞} {g : ∀ i, R i ⟶ X} {s t : π → ι}
  {c : ∀ p, D p ⟶ R (s p)} {c' : ∀ p, D p ⟶ R (t p)}

/-- When all fillings lift, the members generate. -/
theorem iSup_range_eq_top_of_lifts (h : ∀ x : 𝟙_ 𝒞 ⟶ X, ∃ i z, z ≫ g i = x) :
    ⨆ i, LinearMap.range (FillingKernel.map (K := minimalKernel τ P) (g i)) = ⊤ := by
  refine eq_top_iff.2 (FillingKernel.span_classOf.ge.trans (Submodule.span_le.2 ?_))
  rintro _ ⟨x, rfl⟩
  obtain ⟨i, z, rfl⟩ := h x
  exact Submodule.mem_iSup_of_mem i ⟨_, FillingKernel.map_classOf (g i) z⟩

/-- **A presentation by lifts.** -/
theorem existsUnique_map_of_lifts (h1 : P (𝟙_ 𝒞))
    (hlift : ∀ Q, P Q → ∀ f : Q ⟶ X, ∃ i F, F ≫ g i = f)
    (hlink : ∀ i j (a : 𝟙_ 𝒞 ⟶ R i) (b : 𝟙_ 𝒞 ⟶ R j),
      a ≫ g i = b ≫ g j → Linked c c' ⟨i, a⟩ ⟨j, b⟩)
    {W : Type*} [AddCommGroup W] [Module k W]
    (lam : ∀ i, (minimalKernel τ P).Space (R i) →ₗ[k] W)
    (hlam : ∀ p, lam (s p) ∘ₗ FillingKernel.map (c p) = lam (t p) ∘ₗ FillingKernel.map (c' p)) :
    ∃! Λ : (minimalKernel τ P).Space X →ₗ[k] W, ∀ i, Λ ∘ₗ FillingKernel.map (g i) = lam i := by
  have hval : ∀ a b : Σ i, 𝟙_ 𝒞 ⟶ R i, Linked c c' a b →
      lam a.1 ((minimalKernel τ P).classOf a.2) = lam b.1 ((minimalKernel τ P).classOf b.2) := by
    intro a b h
    induction h with
    | rel a b h =>
      obtain ⟨p, z, rfl, rfl⟩ := h
      simpa using LinearMap.congr_fun (hlam p) ((minimalKernel τ P).classOf z)
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b d _ _ ih ih' => exact ih.trans ih'
  choose i z hz using fun x : 𝟙_ 𝒞 ⟶ X => hlift _ h1 x
  have key : ∀ j (y : 𝟙_ 𝒞 ⟶ R j), lam (i (y ≫ g j)) ((minimalKernel τ P).classOf (z (y ≫ g j))) =
      lam j ((minimalKernel τ P).classOf y) := fun j y =>
    hval ⟨_, _⟩ ⟨j, y⟩ (hlink _ _ _ _ (hz _))
  obtain ⟨Λ, hΛ⟩ := exists_map_eq (τ := τ) (P := P)
    (fun x => lam (i x) ((minimalKernel τ P).classOf (z x))) (fun Q hQ f v hv => by
      obtain ⟨j, F, rfl⟩ := hlift Q hQ f
      rw [Finsupp.lmapDomain_apply, Finsupp.linearCombination_mapDomain]
      have h : Finsupp.linearCombination k (fun x =>
          lam (i (x ≫ F ≫ g j)) ((minimalKernel τ P).classOf (z (x ≫ F ≫ g j)))) =
          lam j ∘ₗ FillingKernel.map F ∘ₗ ((minimalKernel τ P).carrier Q).mkQ :=
        Finsupp.lhom_ext' fun x => LinearMap.ext_ring (by
          simp only [LinearMap.comp_apply, Finsupp.lsingle_apply,
            Finsupp.linearCombination_single, one_smul]
          rw [← Category.assoc, key j (x ≫ F)]
          exact congrArg (lam j) (FillingKernel.map_classOf F x).symm)
      refine (LinearMap.congr_fun h v).trans ?_
      have h0 : ((minimalKernel τ P).carrier Q).mkQ v = 0 :=
        (Submodule.Quotient.mk_eq_zero _).2 ((carrier_eq_of_mem (τ := τ) (P := P) hQ).ge hv)
      simp only [LinearMap.comp_apply, h0, map_zero])
  refine ⟨Λ, fun j => FillingKernel.hom_ext fun y => ?_, fun Λ' hΛ' => ?_⟩
  · simpa [hΛ] using key j y
  · refine FillingKernel.hom_ext fun x => ?_
    have h := LinearMap.congr_fun (hΛ' (i x)) ((minimalKernel τ P).classOf (z x))
    rw [LinearMap.comp_apply, FillingKernel.map_classOf, hz] at h
    exact h.trans (hΛ x).symm

end DGGPR.StateSpace

end
