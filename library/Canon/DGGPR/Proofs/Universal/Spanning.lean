/-
Families of morphisms that span the spaces of a universal construction beside every object.
-/
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Universal.Functor
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Families spanning beside every object

In the universal construction of a multiplicative function on the endomorphisms of the unit, a
family of morphisms to an object spans beside every object when, for every second object, the
images of the maps it induces span the space of the tensor product.  Such families compose.  When
a finite family of morphisms from the unit spans beside every object, the space of the object is
finite-dimensional and products of vectors span the spaces of its tensor products.  A measure of
complexity that finite spanning families decrease therefore gives both properties for every
object.

## Main definitions

* `DGGPR.Universal.SpansBeside`.

## Main results

* `DGGPR.Universal.SpansBeside.of_sum`: the second factors of a decomposition of the identity span.
* `DGGPR.Universal.finite_of_spansBeside`, `DGGPR.Universal.surjective_join_of_spansBeside`.
* `DGGPR.Universal.exists_spansBeside_unit`: reduction along a decreasing measure.
-/

noncomputable section

open CategoryTheory MonoidalCategory Canon.SpinTQFT Canon.SpinTQFT.Space
open scoped TensorProduct

namespace DGGPR.Universal

universe w v u

variable {𝒞 : Type u} [Category.{v} 𝒞] [MonoidalCategory 𝒞] {k : Type w} [Field k]

/-- A family of morphisms to `S` spans beside every object: for every `B` the images of the maps
that it induces span the space of `S ⊗ B`. -/
def SpansBeside (τ : (𝟙_ 𝒞 ⟶ 𝟙_ 𝒞) → k) {S : 𝒞} {ι : Type*} {R : ι → 𝒞}
    (G : ∀ a, R a ⟶ S) : Prop :=
  ∀ B : 𝒞, ⨆ a, LinearMap.range (Space.map (τ := τ) (G a ▷ B)) = ⊤

variable {τ : (𝟙_ 𝒞 ⟶ 𝟙_ 𝒞) → k} {S : 𝒞} {ι : Type*} {R : ι → 𝒞} {G : ∀ a, R a ⟶ S}

/-- An isomorphism spans. -/
theorem spansBeside_iso {R' : 𝒞} (e : R' ≅ S) : SpansBeside τ fun _ : Unit => e.hom := fun B =>
  eq_top_iff.2 fun v _ => Submodule.mem_iSup_of_mem () ⟨Space.map (e.inv ▷ B) v, by
    rw [map_map, ← comp_whiskerRight, e.inv_hom_id, id_whiskerRight, Space.map_id,
      LinearMap.id_apply]⟩

/-- If on every space of a tensor product with `S` the identity is a combination of composites
through the members of a family, the family spans. -/
theorem SpansBeside.of_sum [Fintype ι] (f : ∀ a, S ⟶ R a) (c : ι → k)
    (h : ∀ (B : 𝒞) (v : Space τ (S ⊗ B)), v = ∑ a, c a • Space.map ((f a ≫ G a) ▷ B) v) :
    SpansBeside τ G := fun B => eq_top_iff.2 fun v _ => by
  rw [h B v]
  refine Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem a ?_)
  exact ⟨Space.map (f a ▷ B) v, by rw [map_map, ← comp_whiskerRight]⟩

/-- Spanning families compose. -/
theorem SpansBeside.comp (hG : SpansBeside τ G) {κ : ι → Type*} {Q : ∀ a, κ a → 𝒞}
    {H : ∀ a b, Q a b ⟶ R a} (hH : ∀ a, SpansBeside τ (H a)) :
    SpansBeside τ (R := fun p : Σ a, κ a => Q p.1 p.2) fun p => H p.1 p.2 ≫ G p.1 := fun B => by
  refine eq_top_iff.2 ((hG B).ge.trans (iSup_le fun a => ?_))
  rw [LinearMap.range_eq_map, ← hH a B, Submodule.map_iSup]
  refine iSup_le fun b => le_iSup_of_le ⟨a, b⟩ ?_
  rw [← LinearMap.range_comp, ← Space.map_comp, ← comp_whiskerRight]

/-- A reindexing of a spanning family spans. -/
theorem SpansBeside.reindex (hG : SpansBeside τ G) {κ : Type*} (e : κ ≃ ι) :
    SpansBeside τ fun b => G (e b) := fun B =>
  (e.iSup_comp (g := fun a => LinearMap.range (Space.map (τ := τ) (G a ▷ B)))).trans (hG B)

/-- When a finite family from the unit spans beside every object, products of vectors span. -/
theorem surjective_join_of_spansBeside {g : ι → (𝟙_ 𝒞 ⟶ S)} (hg : SpansBeside τ g) (B : 𝒞) :
    Function.Surjective (TensorProduct.lift (join (τ := τ) (X := S) (Y := B))) := by
  refine LinearMap.range_eq_top.1 (eq_top_iff.2 ((hg B).ge.trans (iSup_le fun a => ?_)))
  rintro _ ⟨v, rfl⟩
  refine ⟨vector τ (g a) ⊗ₜ[k] Space.map (λ_ B).hom v, ?_⟩
  have h : join (vector τ (g a)) ∘ₗ Space.map (λ_ B).hom = Space.map (τ := τ) (g a ▷ B) :=
    hom_ext fun x => by
      simp [side_eq_left, Category.assoc]
  exact LinearMap.congr_fun h v

/-- When a finite family from the unit spans beside every object, the space of the object is
finite-dimensional. -/
theorem finite_of_spansBeside (hmul : ∀ f g : 𝟙_ 𝒞 ⟶ 𝟙_ 𝒞, τ (f ≫ g) = τ f * τ g)
    (hone : τ (𝟙 _) = 1) [Finite ι] {g : ι → (𝟙_ 𝒞 ⟶ S)} (hg : SpansBeside τ g) :
    Module.Finite k (Space τ S) := by
  have : Module.Finite k (Space τ (𝟙_ 𝒞 ⊗ 𝟙_ 𝒞)) := Module.Finite.equiv
    ((mapEquiv (τ := τ) (λ_ (𝟙_ 𝒞))).trans (unitEquiv hmul hone)).symm
  have h : Module.Finite k (Space τ (S ⊗ 𝟙_ 𝒞)) := by
    refine ⟨?_⟩
    rw [← hg (𝟙_ 𝒞)]
    refine Submodule.fg_iSup _ fun a => ?_
    rw [LinearMap.range_eq_map]
    exact Module.Finite.fg_top.map _
  exact Module.Finite.equiv (mapEquiv (τ := τ) (ρ_ S))

/-- **Reduction along a measure.** If every object has a finite spanning family from units and
objects of smaller measure, every object has a finite spanning family from the unit. -/
theorem exists_spansBeside_unit (μ : 𝒞 → ℕ)
    (h : ∀ S : 𝒞, ∃ (n : ℕ) (R : Fin n → 𝒞) (G : ∀ a, R a ⟶ S),
      SpansBeside τ G ∧ ∀ a, Nonempty (𝟙_ 𝒞 ≅ R a) ∨ μ (R a) < μ S) (S : 𝒞) :
    ∃ (n : ℕ) (g : Fin n → (𝟙_ 𝒞 ⟶ S)), SpansBeside τ g := by
  induction hd : μ S using Nat.strong_induction_on generalizing S with | _ d ih => ?_
  obtain ⟨n, R, G, hG, hR⟩ := h S
  have key : ∀ a, ∃ (m : ℕ) (g : Fin m → (𝟙_ 𝒞 ⟶ R a)), SpansBeside τ g := fun a => by
    rcases hR a with ⟨⟨e⟩⟩ | hlt
    · exact ⟨1, fun _ => e.hom, (spansBeside_iso e).reindex (Equiv.ofUnique _ _)⟩
    · exact ih _ (hd ▸ hlt) (R a) rfl
  choose m g hg using key
  have : Finite (Σ a, Fin (m a)) := inferInstance
  obtain ⟨N, ⟨e⟩⟩ := Finite.exists_equiv_fin (Σ a, Fin (m a))
  exact ⟨N, _, (hG.comp hg).reindex e.symm⟩

end DGGPR.Universal

end
