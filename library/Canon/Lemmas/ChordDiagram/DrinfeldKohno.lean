/-
Generators and maps of the Drinfeld–Kohno Lie algebra.
-/
import Canon.ChordDiagram.DrinfeldKohno
import Canon.Lemmas.ChordDiagram.InfinitesimalBraidLie

/-!
# The Drinfeld–Kohno Lie algebra: generators, relations and maps

The generators of the Drinfeld–Kohno Lie algebra satisfy the infinitesimal pure braid relations
and generate it, and every family with these relations in a Lie algebra is the image of the
generators under a homomorphism (`ChordDiagram.DrinfeldKohnoLieAlgebra.exists_lieHom`).
-/

namespace ChordDiagram.DrinfeldKohnoLieAlgebra

variable (R : Type*) [CommRing R] {n : ℕ}

/-- The generators as a family on all pairs of strands, `0` on the diagonal. -/
noncomputable def genFamily (i j : Fin n) : DrinfeldKohnoLieAlgebra R n :=
  if h : i = j then 0 else gen R i j h

/-- The family of generators at two distinct strands. -/
theorem genFamily_of_ne {i j : Fin n} (h : i ≠ j) : genFamily R i j = gen R i j h :=
  dif_neg h

/-- The family of generators is symmetric. -/
theorem genFamily_comm (i j : Fin n) : genFamily R i j = genFamily R j i := by
  rcases eq_or_ne i j with rfl | h
  · rfl
  · rw [genFamily_of_ne R h, genFamily_of_ne R h.symm]
    exact congrArg (genChord R) (Subtype.ext Sym2.eq_swap)

/-- Generators on four distinct strands commute. -/
theorem lie_genFamily_of_disjoint (i j l m : Fin n) (hij : i ≠ j) (hlm : l ≠ m) (hil : i ≠ l)
    (him : i ≠ m) (hjl : j ≠ l) (hjm : j ≠ m) : ⁅genFamily R i j, genFamily R l m⁆ = 0 := by
  rw [genFamily_of_ne R hij, genFamily_of_ne R hlm, gen, gen, genChord, genChord,
    ← LieHom.map_lie]
  exact (LieSubmodule.Quotient.mk_eq_zero (N := relationIdeal R n)).mpr
    (LieSubmodule.subset_lieSpan (Or.inl ⟨i, j, l, m, hij, hlm, hil, him, hjl, hjm, rfl⟩))

/-- The generator `t_ij` commutes with `t_il + t_jl`. -/
theorem lie_genFamily_add (i j l : Fin n) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    ⁅genFamily R i j, genFamily R i l + genFamily R j l⁆ = 0 := by
  rw [genFamily_of_ne R hij, genFamily_of_ne R hil, genFamily_of_ne R hjl, gen, gen, gen,
    genChord, genChord, genChord, ← map_add, ← LieHom.map_lie]
  exact (LieSubmodule.Quotient.mk_eq_zero (N := relationIdeal R n)).mpr
    (LieSubmodule.subset_lieSpan (Or.inr ⟨i, j, l, hij, hil, hjl, rfl⟩))

/-- The generators generate the Drinfeld–Kohno Lie algebra. -/
theorem lieSpan_genFamily :
    LieSubalgebra.lieSpan R (DrinfeldKohnoLieAlgebra R n)
      {x | ∃ i j, i ≠ j ∧ x = genFamily R i j} = ⊤ := by
  refine eq_top_iff.mpr fun x _ => ?_
  induction x using Submodule.Quotient.induction_on with | _ a => ?_
  have h : a ∈ (⊤ : LieSubalgebra R (FreeLieAlgebra R (Chord n))) := LieSubalgebra.mem_top a
  rw [← FreeLieAlgebra.eq_top_of_forall_of_mem
    (S := (LieSubalgebra.lieSpan R (DrinfeldKohnoLieAlgebra R n)
      {x | ∃ i j, i ≠ j ∧ x = genFamily R i j}).comap (mk R)) fun c => ?_] at h
  · exact h
  · obtain ⟨z, hz⟩ := c
    induction z using Sym2.ind with
    | _ i j =>
      have hij : i ≠ j := fun e => hz (Sym2.mk_isDiag_iff.mpr e)
      exact LieSubalgebra.subset_lieSpan ⟨i, j, hij, (genFamily_of_ne R hij).symm⟩

variable {L : Type*} [LieRing L] [LieAlgebra R L]

/-- A symmetric family with the infinitesimal pure braid relations is the image of the generators
under a homomorphism of Lie algebras. -/
theorem exists_lieHom (x : Fin n → Fin n → L) (hsymm : ∀ i j, i ≠ j → x i j = x j i)
    (hcomm : ∀ i j l m, i ≠ j → l ≠ m → i ≠ l → i ≠ m → j ≠ l → j ≠ m → ⁅x i j, x l m⁆ = 0)
    (h4T : ∀ i j l, i ≠ j → i ≠ l → j ≠ l → ⁅x i j, x i l + x j l⁆ = 0) :
    ∃ φ : DrinfeldKohnoLieAlgebra R n →ₗ⁅R⁆ L,
      ∀ (i j : Fin n) (h : i ≠ j), φ (gen R i j h) = x i j := by
  let f : Chord n → L := fun c => Sym2.lift ⟨fun i j => if i = j then 0 else x i j, fun i j => by
    rcases eq_or_ne i j with rfl | h
    · rfl
    · simp [h, h.symm, hsymm i j h]⟩ c.1
  have hf : ∀ i j (h : i ≠ j), f (Chord.mk i j h) = x i j := fun i j h => by
    simp [f, Chord.mk, h]
  have hker : relationIdeal R n ≤ (FreeLieAlgebra.lift R f).ker := by
    refine LieSubmodule.lieSpan_le.mpr ?_
    rintro a (⟨i, j, l, m, hij, hlm, h1, h2, h3, h4, rfl⟩ | ⟨i, j, l, hij, hil, hjl, rfl⟩)
    · rw [SetLike.mem_coe, LieHom.mem_ker, LieHom.map_lie]
      simpa [hf] using hcomm i j l m hij hlm h1 h2 h3 h4
    · rw [SetLike.mem_coe, LieHom.mem_ker, LieHom.map_lie]
      simpa [hf] using h4T i j l hij hil hjl
  refine ⟨{ toLinearMap := (relationIdeal R n).toSubmodule.liftQ
              (FreeLieAlgebra.lift R f).toLinearMap hker,
            map_lie' := fun {a b} => ?_ },
    fun i j h => (FreeLieAlgebra.lift_of_apply f _).trans (hf i j h)⟩
  induction a using Submodule.Quotient.induction_on with | _ u => ?_
  induction b using Submodule.Quotient.induction_on with | _ v => ?_
  exact (FreeLieAlgebra.lift R f).map_lie u v

/-- Two homomorphisms that agree on the generators are equal. -/
theorem lieHom_ext {φ ψ : DrinfeldKohnoLieAlgebra R n →ₗ⁅R⁆ L}
    (h : ∀ (i j : Fin n) (hij : i ≠ j), φ (gen R i j hij) = ψ (gen R i j hij)) : φ = ψ := by
  refine LieHom.ext fun a => ?_
  have ha : a ∈ LieSubalgebra.lieSpan R (DrinfeldKohnoLieAlgebra R n)
      {x | ∃ i j, i ≠ j ∧ x = genFamily R i j} := by
    rw [lieSpan_genFamily]; exact LieSubalgebra.mem_top a
  induction ha using LieSubalgebra.lieSpan_induction with
  | mem a ha =>
    obtain ⟨i, j, hij, rfl⟩ := ha
    rw [genFamily_of_ne R hij, h i j hij]
  | zero => rw [map_zero, map_zero]
  | add a b _ _ ha hb => rw [map_add, map_add, ha, hb]
  | smul c a _ ha => rw [map_smul, map_smul, ha]
  | lie a b _ _ ha hb => rw [LieHom.map_lie, LieHom.map_lie, ha, hb]

end ChordDiagram.DrinfeldKohnoLieAlgebra
