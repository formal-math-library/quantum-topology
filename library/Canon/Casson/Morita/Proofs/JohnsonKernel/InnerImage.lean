/-
The inner automorphisms of the handles behind the first one, in a quotient.
-/
import Canon.Casson.Morita.Proofs.JohnsonKernel.InnerPart
import Canon.Casson.Morita.Proofs.JohnsonKernel.TwistGeneration
import Canon.Lemmas.FiniteTypeFoundations.JohnsonKernel.InnerGroup
import Canon.Lemmas.FiniteTypeFoundations.JohnsonKernel.SymplecticOrbits
import Canon.Lemmas.FiniteTypeFoundations.MoritaCore.ThirdBracket

/-!
# The inner automorphisms behind the first handle

Where the twists of blocks die, the image of an automorphism of the handles behind the first one
that is a conjugation modulo their word depends on the class of the conjugating word alone, since
commutators are realised by twists.  So it commutes with what keeps that class, and the classes
map homomorphically into the quotient.

## Main results

* `FiniteTypeFoundations.JohnsonKernel.map_tail_realiser_congr`
* `FiniteTypeFoundations.JohnsonKernel.commute_tail_realiser`
* `FiniteTypeFoundations.JohnsonKernel.exists_innerHom`
-/

namespace FiniteTypeFoundations.JohnsonKernel

open Surface.Johnson (wordStabilizer)
open MoritaCore (Vec cl blockTwist handleTwist handleTwist_eq_blockTwist)

variable {n : ℕ} {G : Type*} [Group G] (π : wordStabilizer (n + 3) →* G)
  (hπ : ∀ p h hph, π (blockTwist p h hph) = 1)

include hπ in
/-- The twists of the first of the handles behind die. -/
theorem map_tail_handleTwist {h m : ℕ} (e : h + m = n + 2) :
    π (tail (n + 2) (e ▸ handleTwist h m)) = 1 := by
  have key : ∀ (g : ℕ) (em : h + m = g),
      (em ▸ handleTwist h m) = blockTwist (g := g) 0 h (by omega) := fun g em => by
    subst em
    exact handleTwist_eq_blockTwist h m
  rw [key, tail_exchange_blockTwist.2, hπ]

include hπ in
/-- **The image depends on the class alone.** -/
theorem map_tail_realiser_congr {θ φ : wordStabilizer (n + 2)}
    {w v : FreeGroup (Fin (n + 2) ⊕ Fin (n + 2))} (hw : Realises θ w) (hv : Realises φ v)
    (hcl : cl w = cl v) : π (tail (n + 2) θ) = π (tail (n + 2) φ) := by
  have h := mem_of_realises_of_cl_eq_zero (π.comp (tail (n + 2))).ker
    (fun _ _ e => map_tail_handleTwist π hπ e) (hw.mul hv.inv) (by simp [hcl])
  simpa [MonoidHom.mem_ker, mul_inv_eq_one] using h

include hπ in
/-- **A realiser commutes with what keeps the class of its word.** -/
theorem commute_tail_realiser {θ φ : wordStabilizer (n + 2)}
    {w : FreeGroup (Fin (n + 2) ⊕ Fin (n + 2))} (hw : Realises θ w)
    (h : homologyHom (n + 2) φ (cl w) = cl w) :
    Commute (π (tail (n + 2) φ)) (π (tail (n + 2) θ)) := by
  have := map_tail_realiser_congr π hπ (hw.conj φ) hw (by rwa [MoritaCore.cl_apply])
  rw [map_mul, map_mul, map_mul, map_mul, map_inv, map_inv, mul_inv_eq_iff_eq_mul] at this
  exact this

include hπ in
/-- **The homomorphism of the classes.** -/
theorem exists_innerHom : ∃ ι : Multiplicative (Vec (n + 2)) →* G,
    ∀ θ w, Realises θ w → π (tail (n + 2) θ) = ι (Multiplicative.ofAdd (cl w)) := by
  have hreal : ∀ v : Vec (n + 2), ∃ θ w, Realises θ w ∧ cl w = v := fun v => by
    obtain ⟨w, hw⟩ := MoritaCore.exists_cl_eq v
    obtain ⟨θ, -, hθ⟩ : w ∈ realisedWords (⊤ : Subgroup (wordStabilizer (n + 2))) :=
      realisedWords_top (n + 1) ▸ trivial
    exact ⟨θ, w, hθ, hw⟩
  choose θ w hθ hw using hreal
  refine ⟨MonoidHom.mk' (fun v => π (tail (n + 2) (θ v.toAdd))) fun u v => ?_,
    fun φ x hx => map_tail_realiser_congr π hπ hx (hθ _) (by simp [hw])⟩
  rw [← map_mul, ← map_mul]
  exact map_tail_realiser_congr π hπ (hθ _) ((hθ _).mul (hθ _)) (by simp [hw])

end FiniteTypeFoundations.JohnsonKernel
