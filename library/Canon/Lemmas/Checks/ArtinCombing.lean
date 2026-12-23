/-
Artin combing: a pure braid, the braid without its last string, and their quotient.
-/
import Canon.Braid.KimRolfsenOrder
import Canon.Lemmas.Braid.Combing.Factors
import Canon.Lemmas.Braid.Combing.Increasing
import Canon.Lemmas.Braid.DeleteStrand
import Canon.Lemmas.Braid.ShortCircuitLevel

/-!
# Artin combing by forgetting the last string

Rolfsen (*Tutorial on the braid groups*, Section 1) combs a pure braid `β` with the homomorphism `f`
that forgets the last string. It is a left inverse of the inclusion of the pure braids on one string
less, its kernel is a free group, and `β` is determined by `f β` and the element `f(β)⁻¹ β` of this
kernel. Doing the same with `f β`, and so on, one arrives at elements `b j` of free groups, and
`Braid.PureBraidGroup.combedProduct n b` is the braid with which one began.

* `Checks.ArtinCombing.unop_deleteHom_last`: the homomorphism `Braid.PureBraidGroup.forgetLast n`
  deletes the last string.
* `Checks.ArtinCombing.ker_forgetLast`: its kernel is the free group of the last string.
* `Checks.ArtinCombing.bijective_forgetLast_prod`: a pure braid is determined by the two parts.
* `Checks.ArtinCombing.combedProduct_eq_iff`: the two parts of a braid with known coordinates.
-/

open Braid Braid.PureBraidGroup

namespace Checks.ArtinCombing

variable {n : ℕ}

/-- Deleting the last string of a pure braid, crossing by crossing, leaves its image under
`forgetLast n`. -/
theorem unop_deleteHom_last (β : ↥(PureBraidGroup (n + 1))) :
    (deleteHom n (β : BraidGroup (n + 1))).unop (Fin.last n, 1) =
      (Fin.last n, (forgetLast n β : BraidGroup n)) :=
  unop_deleteHom_of_pure β

/-- Forgetting the last string of a braid on the first strings that is followed by a braid of the
free group of the last string. -/
theorem forgetLast_mul_strandHom (r : ↥(PureBraidGroup n)) (u : FreeGroup (Fin n)) :
    forgetLast n (inclSucc n r * strandHom (n + 1) (Fin.last n) u) = r :=
  congrArg SemidirectProduct.right (combing_inclSucc_mul_strandHom r u)

/-- **The kernel is free.** The pure braids that become trivial without their last string are the
image of the free group on the other strings under the injective homomorphism that sends the
generator of the string `i` to the braid `A i n`. -/
theorem ker_forgetLast : Function.Injective (strandHom (n + 1) (Fin.last n)) ∧
    (forgetLast n).ker = (strandHom (n + 1) (Fin.last n)).range := by
  refine ⟨strandHom_injective _, Subgroup.ext fun β => ?_⟩
  obtain ⟨r, u, rfl⟩ := exists_inclSucc_mul_strandHom β
  rw [MonoidHom.mem_ker, forgetLast_mul_strandHom]
  refine ⟨fun h => ⟨u, by rw [h, map_one, one_mul]⟩, fun ⟨v, hv⟩ => ?_⟩
  rw [← forgetLast_mul_strandHom r u, ← hv]
  simpa using forgetLast_mul_strandHom 1 v

/-- The quotient of a pure braid by the braid without the last string lies in the kernel. -/
theorem inv_mul_mem_ker (β : ↥(PureBraidGroup (n + 1))) :
    (inclSucc n (forgetLast n β))⁻¹ * β ∈ (forgetLast n).ker := by
  rw [MonoidHom.mem_ker, map_mul, map_inv, forgetLast_inclSucc, inv_mul_cancel]

/-- **The combing is bijective**: with `f` for `forgetLast n`, a pure braid `β` goes to the pair of
`f β` and `f(β)⁻¹ β`. -/
theorem bijective_forgetLast_prod : Function.Bijective fun β : ↥(PureBraidGroup (n + 1)) =>
    (forgetLast n β, (⟨(inclSucc n (forgetLast n β))⁻¹ * β, inv_mul_mem_ker β⟩ :
      (forgetLast n).ker)) := by
  refine ⟨fun β γ h => ?_, fun ⟨r, k, hk⟩ => ⟨inclSucc n r * k, ?_⟩⟩
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    have h3 := congrArg Subtype.val h2
    dsimp only at h1 h3
    rwa [h1, mul_right_inj] at h3
  · have h : forgetLast n (inclSucc n r * k) = r := by
      rw [map_mul, forgetLast_inclSucc, MonoidHom.mem_ker.1 hk, mul_one]
    refine Prod.ext h (Subtype.ext ?_)
    dsimp only
    rw [h, inv_mul_cancel_left]

/-- **The coordinates are those of the combing.** A pure braid `β` on `n + 1` strings is the braid
with the coordinates `b` if and only if the braid `f β` without the last string is the braid with
the first `n` of the coordinates and `f(β)⁻¹ β` is the element `b n` of the free group of the last
string. -/
theorem combedProduct_eq_iff (b : (j : Fin (n + 1)) → FreeGroup (Fin j))
    (β : ↥(PureBraidGroup (n + 1))) :
    combedProduct (n + 1) b = β ↔
      combedProduct n (fun j => b j.castSucc) = forgetLast n β ∧
        strandHom (n + 1) (Fin.last n) (b (Fin.last n)) = (inclSucc n (forgetLast n β))⁻¹ * β := by
  have h : combedProduct (n + 1) b = inclSucc n (combedProduct n fun j => b j.castSucc) *
      strandHom (n + 1) (Fin.last n) (b (Fin.last n)) := incProd_succ b
  refine ⟨?_, fun ⟨h1, h2⟩ => by rw [h, h1, h2, mul_inv_cancel_left]⟩
  rintro rfl
  have h1 := forgetLast_mul_strandHom (combedProduct n fun j => b j.castSucc) (b (Fin.last n))
  rw [← h] at h1
  exact ⟨h1.symm, by rw [h1, h, inv_mul_cancel_left]⟩

end Checks.ArtinCombing
