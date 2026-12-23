/-
Objects of a finite semisimple 2-category are direct sums of simple ones.
-/
import Canon.Lemmas.CategoryTheory.Bicategory.HomModule.Condensed

/-!
# Decomposition of objects into simple objects

In a finite semisimple 2-category over an algebraically closed field the identity 1-morphism of an
object is a direct sum of simple 1-morphisms. Each is an idempotent separable monad; the counit of
its splitting is invertible and two different ones compose to zero, so the objects that split them
are simple and the object is their direct sum.

* `CategoryTheory.Bicategory.IsFiniteSemisimpleTwoCategory.exists_isDirectSum_simple`: the
  statement.
-/

universe w w' v u

namespace CategoryTheory.Bicategory

open Limits

variable {B : Type u} [Bicategory.{w', v} B]

/-- Two 2-morphisms into a retract agree when they agree after composing with the 1-morphism that
embeds it. -/
theorem eq_of_whiskerRight_eq_of_section {a b c : B} {l : a ⟶ b} {r : b ⟶ a} (η : 𝟙 b ⟶ r ≫ l)
    (ε : r ≫ l ⟶ 𝟙 b) (hηε : η ≫ ε = 𝟙 (𝟙 b)) {f f' : c ⟶ b} {θ θ' : f ⟶ f'}
    (h : θ ▷ r = θ' ▷ r) : θ = θ' := by
  have key (t : f ⟶ f') : t = (ρ_ f).inv ≫ f ◁ η ≫ (α_ f r l).inv ≫ (t ▷ r) ▷ l ≫
      (α_ f' r l).hom ≫ f' ◁ ε ≫ (ρ_ f').hom := by
    calc t = (ρ_ f).inv ≫ f ◁ (η ≫ ε) ≫ t ▷ 𝟙 b ≫ (ρ_ f').hom := by simp [hηε]
      _ = (ρ_ f).inv ≫ f ◁ η ≫ t ▷ (r ≫ l) ≫ f' ◁ ε ≫ (ρ_ f').hom := by
        rw [whiskerLeft_comp, Category.assoc, whisker_exchange_assoc]
      _ = _ := by simp only [whiskerRight_comp, Category.assoc]
  rw [key θ, key θ', h]

/-- The counit of a splitting with a section of an idempotent monad is invertible. -/
theorem isIso_counit_of_mono_mul {b c : B} {p : b ⟶ b} [MonObj p] [Mono (monadMul p)] {l : b ⟶ c}
    {r : c ⟶ b} (S : MonadSplitting p l r) [IsSplitEpi S.adj.counit] : IsIso S.adj.counit := by
  have hs : section_ S.adj.counit ≫ S.adj.counit = 𝟙 _ := IsSplitEpi.id _
  have hmono : Mono (l ◁ (S.adj.counit ▷ r)) := by
    rw [show l ◁ (S.adj.counit ▷ r) = l ◁ (α_ r l r).hom ≫ (α_ l r (l ≫ r)).inv ≫
      (S.ψ.hom ▷ (l ≫ r) ≫ p ◁ S.ψ.hom ≫ monadMul p) ≫ S.ψ.inv ≫ l ◁ (λ_ r).inv by
        rw [← S.mul_ψ]; simp]
    infer_instance
  refine ⟨section_ S.adj.counit, ?_, hs⟩
  apply eq_of_whiskerRight_eq_of_section _ _ hs
  apply eq_of_whiskerLeft_eq_of_section _ _ hs
  rw [← cancel_mono (l ◁ (S.adj.counit ▷ r))]
  simp [← whiskerLeft_comp, ← comp_whiskerRight, hs]

variable [∀ a b : B, Preadditive (a ⟶ b)]

/-- Retracts of an identity 1-morphism with vanishing matrix entry compose to zero. -/
theorem isZero_comp_of_retractId {b : B} {p p' : b ⟶ b} {i : p ⟶ 𝟙 b} {q : 𝟙 b ⟶ p}
    {i' : p' ⟶ 𝟙 b} {q' : 𝟙 b ⟶ p'} (hiq : i ≫ q = 𝟙 p) (hiq' : i' ≫ q' = 𝟙 p')
    (h : i ≫ q' = 0) : IsZero (p ≫ p') := by
  have hmid : p ◁ q' ≫ i ▷ p' = (ρ_ p).hom ≫ (i ≫ q') ≫ (λ_ p').inv := by
    rw [whisker_exchange, whiskerRight_id, id_whiskerLeft]
    simp
  refine (IsZero.iff_id_eq_zero _).2 ?_
  calc 𝟙 (p ≫ p') = p ◁ (i' ≫ q') ≫ (i ≫ q) ▷ p' := by rw [hiq, hiq']; simp
    _ = p ◁ i' ≫ (p ◁ q' ≫ i ▷ p') ≫ q ▷ p' := by simp
    _ = 0 := by rw [hmid, h]; simp

variable {k : Type w} [Field k] [∀ a b : B, Linear k (a ⟶ b)] [LocallyLinear k B]

namespace IsFiniteSemisimpleTwoCategory

/-- Every object of a finite semisimple 2-category over an algebraically closed field is a direct
sum of finitely many simple objects. -/
theorem exists_isDirectSum_simple [IsAlgClosed k] (hB : IsFiniteSemisimpleTwoCategory B k)
    (b : B) : ∃ (n : ℕ) (Y : Fin n → B), (∀ i, Simple (𝟙 (Y i))) ∧ IsDirectSum Y b := by
  have := (hB.isFiniteSemisimple b b).1
  obtain ⟨n, P, d, hP, ⟨hd⟩, ⟨e⟩⟩ := IsPresemisimple.isSemisimpleObject (𝟙 b)
  have hiq (j : Fin n) : (d.ι j ≫ e.hom) ≫ (e.inv ≫ d.π j) = 𝟙 (P j) := by simp
  have hsplit (j : Fin n) :=
    let _ := retractIdMonObj (hiq j)
    hB.separableMonadsSplit b (P j) (isSeparableMonad_retractId (hiq j))
  choose c l r S hS using hsplit
  have hsimple (j : Fin n) : Simple (𝟙 (c j)) := by
    let _ := retractIdMonObj (hiq j)
    have := hP j
    have := hS j
    have hp : ∀ f : P j ⟶ P j, ∃ t : k, f = t • 𝟙 (P j) :=
      SemisimpleAbelian.exists_smul_id_of_division k
        (fun f => (eq_or_ne f 0).imp_right (hB.isFiniteSemisimple b b).isIso_of_ne_zero)
        ((hB.isFiniteSemisimple b b).2.1 (P j) (P j))
    exact simple_id_of_splitting (section_ (S j).adj.counit) (S j).adj.counit (IsSplitEpi.id _)
      (S j).ψ (hB.isFiniteSemisimple (c j) (c j)) (Simple.not_isZero (P j)) hp
  refine ⟨n, c, hsimple, r, l, fun j => ?_, fun i j hij => ?_, ?_⟩
  · let _ := retractIdMonObj (hiq j)
    have := hS j
    have : Mono (monadMul (P j)) := mono_of_mono_fac (retractId_mul_hom_inv (hiq j))
    have := isIso_counit_of_mono_mul (S j)
    exact ⟨asIso (S j).adj.counit⟩
  · have hz : IsZero (l i ≫ (r i ≫ l j) ≫ r j) := by
      let ei : l i ≫ r i ≅ P i := (letI := retractIdMonObj (hiq i); (S i).ψ)
      let ej : l j ≫ r j ≅ P j := (letI := retractIdMonObj (hiq j); (S j).ψ)
      exact (isZero_comp_of_retractId (hiq i) (hiq j) (by simp [bicone_ι_π_ne _ hij])).of_iso
        (whiskerLeftIso (l i) (α_ (r i) (l j) (r j)) ≪≫
          (α_ (l i) (r i) (l j ≫ r j)).symm ≪≫ whiskerRightIso ei _ ≪≫ whiskerLeftIso _ ej)
    refine (IsZero.iff_id_eq_zero _).2 ?_
    have si : section_ (letI := retractIdMonObj (hiq i); (S i).adj.counit) (hf := hS i) ≫ _ = _ :=
      IsSplitEpi.id _ (hf := hS i)
    have sj : section_ (letI := retractIdMonObj (hiq j); (S j).adj.counit) (hf := hS j) ≫ _ = _ :=
      IsSplitEpi.id _ (hf := hS j)
    exact eq_of_whiskerRight_eq_of_section _ _ sj (eq_of_whiskerLeft_eq_of_section _ _ si (hz.eq_of_src _ _))
  · let ψ (j : Fin n) : l j ≫ r j ≅ P j := (letI := retractIdMonObj (hiq j); (S j).ψ)
    refine ⟨{ pt := d.pt
              π := fun j => d.π j ≫ (ψ j).inv
              ι := fun j => (ψ j).hom ≫ d.ι j
              ι_π := fun i j => ?_ }, ⟨isBilimitOfTotal _ ?_⟩, ⟨e⟩⟩
    · rcases eq_or_ne i j with rfl | hij
      · simp
      · simp [bicone_ι_π_ne_assoc _ hij, hij]
    · simpa using IsBilimit.total hd

end IsFiniteSemisimpleTwoCategory

end CategoryTheory.Bicategory
