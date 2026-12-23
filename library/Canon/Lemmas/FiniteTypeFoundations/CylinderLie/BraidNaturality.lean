/-
Naturality of the classes of deep pure braids.
-/
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.BraidClasses

/-!
# Naturality of the classes of deep pure braids

A homomorphism of pure braid groups acts on the classes of the terms of the lower central series
in the Drinfeld–Kohno Lie algebras through the homomorphism that it induces in degree one. So
cabling, deleting and renumbering strands of deep braids are computed in these algebras.

## Main results

* `DeepBraid.infinitesimalClass_map`: naturality, from the generators.
* `DeepBraid.infinitesimalClass_conj`: conjugation does not change a class.
-/

open scoped commutatorElement

noncomputable section

namespace FiniteTypeFoundations.DeepBraid

open ChordDiagram ChordDiagram.DrinfeldKohnoLieAlgebra Braid

variable {F : Type*} [Field F] [CharZero F] {n m : ℕ}

/-- A homomorphism of pure braid groups that follows a homomorphism of Drinfeld–Kohno Lie algebras
on the generators follows it on every class. -/
theorem infinitesimalClass_map (f : ↥(PureBraidGroup n) →* ↥(PureBraidGroup m))
    (φ : DrinfeldKohnoLieAlgebra F n →ₗ⁅F⁆ DrinfeldKohnoLieAlgebra F m)
    (h : ∀ s t : Fin n, s < t →
      infinitesimalClass F 0 (f (pureA s t)) = φ (infinitesimalClass F 0 (pureA s t))) :
    ∀ a, ∀ g ∈ pureLCS n a,
      infinitesimalClass F a (f g) = φ (infinitesimalClass F a g) := by
  have hmap : ∀ a, ∀ g ∈ pureLCS n a, f g ∈ pureLCS m a := fun a g hg =>
    Subgroup.map_mem_lowerCentralSeries f le_top hg
  have hzero : ∀ a, infinitesimalClass F a (f 1) = φ (infinitesimalClass F a 1) := fun a => by
    rw [map_one, infinitesimalClass_eq_zero (one_mem _), infinitesimalClass_eq_zero (one_mem _),
      map_zero]
  have hinv : ∀ a, ∀ g ∈ pureLCS n a,
      infinitesimalClass F a (f g) = φ (infinitesimalClass F a g) →
      infinitesimalClass F a (f g⁻¹) = φ (infinitesimalClass F a g⁻¹) := fun a g hg hgg => by
    rw [map_inv,
      apply_inv_eq_neg (infinitesimalClass F a) (fun _ hx _ hy => infinitesimalClass_mul hx hy)
        (hmap a g hg),
      apply_inv_eq_neg (infinitesimalClass F a) (fun _ hx _ hy => infinitesimalClass_mul hx hy) hg,
      map_neg, hgg]
  have hdeg : ∀ g, infinitesimalClass F 0 (f g) = φ (infinitesimalClass F 0 g) := fun g => by
    have hg : g ∈ Subgroup.closure {x | ∃ s t : Fin n, s < t ∧ x = pureA s t} := by
      rw [closure_pureA]
      exact Subgroup.mem_top g
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨s, t, hst, rfl⟩ := hx
      exact h s t hst
    | one => exact hzero 0
    | mul x y _ _ hx hy =>
      rw [map_mul, infinitesimalClass_mul (Subgroup.mem_top _) (Subgroup.mem_top _),
        infinitesimalClass_mul (Subgroup.mem_top _) (Subgroup.mem_top _), map_add, hx, hy]
    | inv x _ hx => exact hinv 0 x (Subgroup.mem_top x) hx
  intro a
  induction a with
  | zero => exact fun g _ => hdeg g
  | succ a ih =>
    intro g hg
    let P : Subgroup ↥(PureBraidGroup n) :=
      { carrier := {g | g ∈ pureLCS n (a + 1) ∧
          infinitesimalClass F (a + 1) (f g) = φ (infinitesimalClass F (a + 1) g)}
        one_mem' := ⟨one_mem _, hzero _⟩
        mul_mem' := fun {x y} hx hy => ⟨mul_mem hx.1 hy.1, by
          rw [map_mul, infinitesimalClass_mul (hmap _ x hx.1) (hmap _ y hy.1),
            infinitesimalClass_mul hx.1 hy.1, map_add, hx.2, hy.2]⟩
        inv_mem' := fun {x} hx => ⟨inv_mem hx.1, hinv _ x hx.1 hx.2⟩ }
    suffices hP : pureLCS n (a + 1) ≤ P from (hP hg).2
    rw [pureLCS, Subgroup.lowerCentralSeries_succ, Subgroup.commutator_le]
    intro x hx y _
    have hxy : ⁅x, y⁆ ∈ pureLCS n (a + 1) :=
      Subgroup.commutator_mem_commutator hx (Subgroup.mem_top y)
    refine ⟨hxy, ?_⟩
    have h0 : infinitesimalClass F 0 (f y) = φ (infinitesimalClass F 0 y) := hdeg y
    rw [map_commutatorElement, infinitesimalClass_commutator (b := 0) (hmap a x hx)
        (Subgroup.mem_top _) (by rw [← map_commutatorElement]; exact hmap _ _ hxy),
      infinitesimalClass_commutator (b := 0) hx (Subgroup.mem_top y) hxy, LieHom.map_lie,
      ih x hx, h0]

/-- Conjugation does not change the class. -/
theorem infinitesimalClass_conj {a : ℕ} {g : ↥(PureBraidGroup n)} (hg : g ∈ pureLCS n a)
    (p : ↥(PureBraidGroup n)) :
    infinitesimalClass F a (p * g * p⁻¹) = infinitesimalClass F a g := by
  have hc : ⁅p, g⁆ ∈ pureLCS n (a + 1) := by
    rw [← commutatorElement_inv]
    exact inv_mem (Subgroup.commutator_mem_commutator hg (Subgroup.mem_top p))
  rw [show p * g * p⁻¹ = ⁅p, g⁆ * g by group,
    infinitesimalClass_mul (Subgroup.lowerCentralSeries_antitone _ (Nat.le_succ a) hc) hg,
    infinitesimalClass_eq_zero hc, zero_add]

end FiniteTypeFoundations.DeepBraid
