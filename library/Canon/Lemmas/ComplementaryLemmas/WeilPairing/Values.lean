import Canon.Lemmas.ComplementaryLemmas.WeilPairing.Nondegenerate
import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity

/-!
# The values of the Weil pairing

## Main results

* `ComplementaryLemmas.WeilPairing.exists_dualValue_eq`: a point of exact order `m` of an abelian variety
  has a pairing equal to any given root of unity of order `m`.
-/

universe u

open CategoryTheory MonObj AlgebraicGeometry

noncomputable section

namespace ComplementaryLemmas.WeilPairing

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {A B : Over (Spec (CommRingCat.of k))} [GrpObj A] [IsAbelianVariety A] [GrpObj B]
  [IsAbelianVariety B] [IsCommMonObj A] [IsCommMonObj B] {P : RigidifiedLineBundle η[A] B}
  (hP : IsDualAbelianVariety A B P) (hT : P.IsTensorLaw)

/-- **The pairing of a point of exact order `m` takes all values.** -/
theorem exists_dualValue_eq {x : geometricPointOver k ⟶ A} {m : ℕ} (hm : m ≠ 0) (hx : x ^ m = 1)
    (hx' : ∀ j : ℕ, x ^ j = 1 → m ∣ j) {ξ : (AlgebraicClosure k)ˣ} (hξ : ξ ^ m = 1) :
    ∃ (y : geometricPointOver k ⟶ B) (hy : y ^ m = 1), dualValue hP hT hx hy = ξ := by
  have : NeZero m := ⟨hm⟩
  let T := (powMonoidHom m : (geometricPointOver k ⟶ B) →* _).ker
  let χ : T →* rootsOfUnity m (AlgebraicClosure k) := MonoidHom.mk'
    (fun y => ⟨dualValue hP hT hx y.2,
      (mem_rootsOfUnity _ _).2 (dualValue_pow_eq_one hP hT hx y.2)⟩)
    fun y y' => Subtype.ext (dualValue_mul_right hP hT hx y.2 y'.2 (y * y').2)
  have hχ : χ.range = ⊤ := by
    refine Subgroup.eq_top_of_card_eq _ (Nat.dvd_antisymm (Subgroup.card_subgroup_dvd_card _) ?_)
    have : NeZero (m : AlgebraicClosure k) := ⟨Nat.cast_ne_zero.2 hm⟩
    obtain ⟨ω, hω⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure k) m
    rw [hω.card_rootsOfUnity]
    refine hx' _ ?_
    by_contra hne
    obtain ⟨y, hy, hv⟩ := exists_dualValue_ne_one hP hT hm (by
      rw [← pow_mul, mul_comm, pow_mul, hx, one_pow]) hne
    refine hv ?_
    rw [dualValue_pow_left hP hT hx]
    have h := pow_card_eq_one' (x := (⟨χ ⟨y, hy⟩, ⟨y, hy⟩, rfl⟩ : χ.range))
    exact congrArg (fun z => ((z : χ.range).1 : (AlgebraicClosure k)ˣ)) h
  obtain ⟨y, hy⟩ : (⟨ξ, (mem_rootsOfUnity _ _).2 hξ⟩ : rootsOfUnity m (AlgebraicClosure k)) ∈
    χ.range := hχ ▸ Subgroup.mem_top _
  exact ⟨y, y.2, congrArg Subtype.val hy⟩

end ComplementaryLemmas.WeilPairing
