/-
Planar tangle codes are the codes of plane diagrams of tangles.
-/
import Canon.Lemmas.Checks.PlanarTangleCode.Loops
import Canon.Lemmas.ColoredJones.Tail.BandVertexSum

/-!
# Planar tangle codes

The codes that satisfy Euler's formula are exactly those that are read off plane diagrams of tangles
in the strip.

## Main results

* `Checks.PlanarTangleCode.nonempty_orientation`: every code has an orientation.
* `Checks.PlanarTangleCode.isPlanar_iff`: planar codes are the codes of plane diagrams of tangles.
-/

open TangleB Sum

namespace Checks.PlanarTangleCode

variable {a b : ℕ}

/-- The number of end points of a code is even. -/
theorem even_card_ends (P : RawPD a b) : Even (a + b) := by
  have h := Finset.sum_involution (s := Finset.univ) (f := fun _ : P.Dart => (1 : ZMod 2))
    (fun d _ => P.edge d) (fun _ _ => rfl) (fun d _ _ => P.edge_ne d) (fun _ _ => Finset.mem_univ _)
    fun d _ => P.edge_edge d
  rw [Finset.sum_const, Finset.card_univ, nsmul_one, ZMod.natCast_eq_zero_iff_even,
    Fintype.card_sum, Fintype.card_prod, ZMod.card, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_fin, Fintype.card_fin] at h
  exact (Nat.even_add.1 h).1 (Even.mul_left (by decide) _)

/-- **Every code has an orientation.** -/
theorem nonempty_orientation (P : RawPD a b) : Nonempty P.Orientation := by
  let τ : Equiv.Perm P.Dart :=
    Equiv.sumCongr (Equiv.prodCongr (Equiv.refl _) (Equiv.addRight (2 : ZMod 4)))
      ((RawPD.boundaryEquiv a b).trans (Fin.revPerm.trans (RawPD.boundaryEquiv a b).symm))
  have h₀ : ∀ i : ZMod 4, i + 2 + 2 = i ∧ i + 2 ≠ i := by decide
  have key := StateCircles.exists_reversed (α := P.edgePerm) (τ := τ) P.edge_edge P.edge_ne ?_ ?_
  · obtain ⟨m, h₁, h₂⟩ := key
    exact ⟨⟨m, h₁, fun x => h₂ (inl x), fun _ => true⟩⟩
  · rintro (⟨c, i⟩ | p)
    · exact congrArg (fun i => inl (c, i)) (h₀ i).1
    · simp [τ]
  · rintro (⟨c, i⟩ | p) h
    · exact (h₀ i).2 (congrArg Prod.snd (inl_injective h))
    · have h' : Fin.rev (RawPD.boundaryEquiv a b p) = RawPD.boundaryEquiv a b p :=
        (Equiv.symm_apply_eq _).1 (inr_injective h)
      have h'' := congrArg Fin.val h'
      rw [Fin.val_rev] at h''
      obtain ⟨m, hm⟩ := even_card_ends P
      omega

/-- **The planar codes are the codes of plane diagrams of tangles.** -/
theorem isPlanar_iff (P : RawPD a b) :
    PD.IsPlanar P.edge ↔ ∃ (o : P.Orientation) (k l : ℕ) (T : TangleB k l), P.Presents o T := by
  rw [← P.isPlanar_iff]
  constructor
  · intro h
    obtain ⟨o⟩ := nonempty_orientation P
    exact ⟨o, exists_presents h o⟩
  · rintro ⟨o, k, l, T, h⟩
    exact isPlanar_of_presents h

end Checks.PlanarTangleCode
