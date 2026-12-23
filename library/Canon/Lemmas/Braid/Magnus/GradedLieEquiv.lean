/-
The associated graded Lie algebra of the pure braid group and the Drinfeld–Kohno Lie algebra.
-/
import Canon.Lemmas.Braid.Magnus.InfinitesimalClass

/-!
# Lie algebras of classes of pure braids

Let a Lie algebra carry classes of the elements of the terms of the lower central series of the
pure braid group, as the associated graded Lie algebra does: additive, zero on the next term,
taking commutators to brackets and spanning; and let a linear map send each class to the class in
the Drinfeld–Kohno Lie algebra. Then the Drinfeld–Kohno Lie algebra is isomorphic to this Lie
algebra, each generator going to the class of the braid `A i j` and each degree onto the classes
of that degree (`Braid.exists_lieEquiv_of_classes`).
-/

open scoped commutatorElement

namespace Braid

open ChordDiagram ChordDiagram.DrinfeldKohnoLieAlgebra

variable {F : Type*} [Field F] [CharZero F] {n : ℕ} {L : Type*} [LieRing L] [LieAlgebra F L]
  (c : ℕ → ↥(PureBraidGroup n) → L) (Φ : L →ₗ[F] DrinfeldKohnoLieAlgebra F n)

/-- The terms of the lower central series of the pure braid group. -/
abbrev pureLCS (n : ℕ) : ℕ → Subgroup ↥(PureBraidGroup n) :=
  (⊤ : Subgroup ↥(PureBraidGroup n)).lowerCentralSeries

/-- A Lie algebra of classes of pure braids with a linear map onto the classes in the
Drinfeld–Kohno Lie algebra is isomorphic to that Lie algebra. -/
theorem exists_lieEquiv_of_classes
    (hmul : ∀ a, ∀ g ∈ pureLCS n a, ∀ h ∈ pureLCS n a, c a (g * h) = c a g + c a h)
    (hnext : ∀ a, ∀ g ∈ pureLCS n (a + 1), c a g = 0)
    (hbracket : ∀ a b, ∀ g ∈ pureLCS n a, ∀ h ∈ pureLCS n b,
      c (a + b + 1) ⁅g, h⁆ = ⁅c a g, c b h⁆)
    (hspan : Submodule.span F (⋃ a, c a '' (pureLCS n a : Set ↥(PureBraidGroup n))) = ⊤)
    (hΦ : ∀ a, ∀ g ∈ pureLCS n a, Φ (c a g) = infinitesimalClass F a g) :
    ∃ e : DrinfeldKohnoLieAlgebra F n ≃ₗ⁅F⁆ L,
      (∀ (i j : Fin n) (h : i ≠ j), e (gen F i j h) = c 0 (pureA i j)) ∧
      ∀ a, Submodule.map (e : DrinfeldKohnoLieAlgebra F n →ₗ⁅F⁆ L).toLinearMap
          (gradedPart F n (a + 1)) =
        Submodule.span F (c a '' (pureLCS n a : Set ↥(PureBraidGroup n))) := by
  have htop : ∀ g : ↥(PureBraidGroup n), g ∈ pureLCS n 0 := fun g => Subgroup.mem_top g
  have hb1 : ∀ g h, c 1 ⁅g, h⁆ = ⁅c 0 g, c 0 h⁆ := fun g h =>
    hbracket 0 0 g (htop g) h (htop h)
  obtain ⟨φ, hφ⟩ := exists_lieHom F (fun i j => c 0 (pureA i j))
    (fun i j _ => congrArg (c 0) (Subtype.ext (PureBraidGroup.A_symm i j)))
    (fun i j l m hij hlm hil him hjl hjm => by
      rw [← hb1]
      exact hnext 1 _
        (commutator_A_mem_lowerCentralSeries_of_disjoint hij hlm hil him hjl hjm))
    (fun i j l hij hil hjl => by
      rw [← hmul 0 _ (htop _) _ (htop _), ← hb1]
      exact hnext 1 _ (commutator_A_mul_mem_lowerCentralSeries hij hil hjl))
  have hΦlie : ∀ x y, Φ ⁅x, y⁆ = ⁅Φ x, Φ y⁆ := by
    have key : ∀ a, ∀ g ∈ pureLCS n a, ∀ y, Φ ⁅c a g, y⁆ = ⁅Φ (c a g), Φ y⁆ := by
      intro a g hg y
      have hy : y ∈ Submodule.span F (⋃ a, c a '' (pureLCS n a : Set ↥(PureBraidGroup n))) := by
        rw [hspan]; exact Submodule.mem_top
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨b, h, hh, rfl⟩ := Set.mem_iUnion.mp hy
        have hgh : ⁅g, h⁆ ∈ pureLCS n (a + b + 1) :=
          Subgroup.top_commutator_lowerCentralSeries_le _ a b
            (Subgroup.commutator_mem_commutator hg hh)
        rw [← hbracket a b g hg h hh, hΦ _ _ hgh, hΦ _ _ hg, hΦ _ _ hh,
          infinitesimalClass_commutator hg hh hgh]
      | zero => rw [lie_zero, map_zero, lie_zero]
      | add u v _ _ hu hv => rw [lie_add, map_add, hu, hv, map_add, lie_add]
      | smul r u _ hu => rw [lie_smul, map_smul, hu, map_smul, lie_smul]
    intro x y
    have hx : x ∈ Submodule.span F (⋃ a, c a '' (pureLCS n a : Set ↥(PureBraidGroup n))) := by
      rw [hspan]; exact Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, g, hg, rfl⟩ := Set.mem_iUnion.mp hx
      exact key a g hg y
    | zero => rw [zero_lie, map_zero, zero_lie]
    | add u v _ _ hu hv => rw [add_lie, map_add, hu, hv, map_add, add_lie]
    | smul r u _ hu => rw [smul_lie, map_smul, hu, map_smul, smul_lie]
  let ψ : L →ₗ⁅F⁆ DrinfeldKohnoLieAlgebra F n := { Φ with map_lie' := fun {x y} => hΦlie x y }
  have hψφ : ψ.comp φ = LieHom.id := lieHom_ext F fun i j h => by
    rw [LieHom.comp_apply, hφ, LieHom.id_apply]
    exact (hΦ 0 _ (htop _)).trans (infinitesimalClass_pureA h)
  have hleft : ∀ x, Φ (φ x) = x := fun x => LieHom.congr_fun hψφ x
  have hmem : ∀ a, ∀ g ∈ pureLCS n a, c a g ∈ φ.range := fun a g hg => by
    have hle : LieSubalgebra.lieSpan F L (c 0 '' {x | ∃ s t : Fin n, s < t ∧ x = pureA s t}) ≤
        φ.range := LieSubalgebra.lieSpan_le.mpr (by
      rintro _ ⟨_, ⟨s, t, hst, rfl⟩, rfl⟩
      exact ⟨gen F s t hst.ne, hφ s t hst.ne⟩)
    exact hle (Subgroup.mem_lieSpan_of_mem_lowerCentralSeries (R := F) c (closure_pureA n) hmul
      hnext (fun a g hg h => hbracket a 0 g hg h (htop h)) a g hg)
  have hright : ∀ a, ∀ g ∈ pureLCS n a, φ (infinitesimalClass F a g) = c a g := fun a g hg => by
    obtain ⟨x, hx⟩ := hmem a g hg
    have h := hΦ a g hg
    rw [← hx] at h ⊢
    exact congrArg φ (h.symm.trans (hleft x))
  have hsurj : Function.Surjective φ := by
    intro y
    have hy : y ∈ Submodule.span F (⋃ a, c a '' (pureLCS n a : Set ↥(PureBraidGroup n))) := by
      rw [hspan]; exact Submodule.mem_top
    have hle : Submodule.span F (⋃ a, c a '' (pureLCS n a : Set ↥(PureBraidGroup n))) ≤
        φ.range.toSubmodule :=
      Submodule.span_le.mpr (Set.iUnion_subset fun a => Set.image_subset_iff.mpr (hmem a))
    exact hle hy
  refine ⟨LieEquiv.ofBijective φ ⟨Function.LeftInverse.injective hleft, hsurj⟩,
    fun i j h => hφ i j h, fun a => ?_⟩
  rw [← span_infinitesimalClass_eq F n a, Submodule.map_span, Set.image_image]
  exact congrArg (Submodule.span F) (Set.image_congr fun g hg => hright a g hg)

end Braid
