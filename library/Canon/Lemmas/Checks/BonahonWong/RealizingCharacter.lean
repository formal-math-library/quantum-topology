/-
Characters in `SL₂(ℂ)` over one point of the `PSL₂(ℂ)`-character variety.
-/
import Canon.CharacterVariety.PSL2Variety
import Canon.Lemmas.CharacterVariety.TraceCoordinates

/-!
# Characters over one point of the `PSL₂(ℂ)`-character variety

The functions of the `PSL₂(ℂ)`-character variety are those functions of representations in
`SL₂(ℂ)` that do not change under conjugation and under sign twists.  For a finitely generated group
they separate the characters up to sign twists.

## Main results

* `Checks.BonahonWong.exists_character_twist_eq`: representations in `SL₂(ℂ)` over the same point
  of the `PSL₂(ℂ)`-character variety have the same character up to a sign twist.
-/

open Matrix CharacterVariety CharacterVariety.signTwistAction

namespace Checks.BonahonWong

/-- The character of a sign twist. -/
theorem character_twist {π : Type*} [Group π] (u : π →* ℤˣ) (ρ : π →* SpecialLinearGroup (Fin 2) ℂ)
    (g : π) : character (twist u ρ) g = (((u g : ℤˣ) : ℤ) : ℂ) * character ρ g :=
  Matrix.trace_smul _ _

/-- A polynomial in the traces of a sign twist is a conjugation-invariant regular function. -/
theorem aeval_character_twist_mem {π : Type*} [Group π] (u : π →* ℤˣ) (p : MvPolynomial π ℂ) :
    (fun η : π →* SpecialLinearGroup (Fin 2) ℂ =>
      MvPolynomial.aeval (character (twist u η)) p) ∈ invariantRing π := by
  have h (g : π) : (fun η : π →* SpecialLinearGroup (Fin 2) ℂ => character (twist u η) g) ∈
      invariantRing π := by
    have e : (fun η : π →* SpecialLinearGroup (Fin 2) ℂ => character (twist u η) g) =
        (((u g : ℤˣ) : ℤ) : ℂ) • fun η : π →* SpecialLinearGroup (Fin 2) ℂ => character η g :=
      funext fun η => character_twist u η g
    rw [e]
    exact Subalgebra.smul_mem _ (character_apply_mem_invariantRing g) _
  let φ : MvPolynomial π ℂ →ₐ[ℂ] invariantRing π := MvPolynomial.aeval fun g => ⟨_, h g⟩
  have e : (fun η : π →* SpecialLinearGroup (Fin 2) ℂ =>
      MvPolynomial.aeval (character (twist u η)) p) = (φ p).1 := funext fun η => by
    have e' : MvPolynomial.aeval (character (twist u η)) =
        ((Pi.evalAlgHom ℂ (fun _ : π →* SpecialLinearGroup (Fin 2) ℂ => ℂ) η).comp
          (invariantRing π).val).comp φ := MvPolynomial.algHom_ext fun g => by simp [φ]
    rw [e']
    rfl
  rw [e]
  exact (φ p).2

/-- Let `π` be finitely generated.  Two representations in `SL₂(ℂ)` that no function of the
`PSL₂(ℂ)`-character variety separates have the same character up to a sign twist: otherwise a
polynomial in the traces vanishes at one of them and at no sign twist of the other, and the product
of its sign twists separates them. -/
theorem exists_character_twist_eq {π : Type*} [Group π] [Group.FG π]
    {ρ σ : π →* SpecialLinearGroup (Fin 2) ℂ} (h : ∀ f ∈ psl2InvariantRing π, f σ = f ρ) :
    ∃ u : π →* ℤˣ, character (twist u σ) = character ρ := by
  classical
  have : Finite (π →* ℤˣ) := by
    obtain ⟨S, hS, hfin⟩ := Group.fg_iff.1 ‹Group.FG π›
    have := hfin.to_subtype
    exact Finite.of_injective (fun (u : π →* ℤˣ) (s : S) => u s) fun u v huv =>
      MonoidHom.eq_of_eqOn_dense hS fun s hs => congrFun huv ⟨s, hs⟩
  have := Fintype.ofFinite (π →* ℤˣ)
  by_contra! hne
  have hI : ¬ ((RingHom.ker (MvPolynomial.aeval (R := ℂ) (character ρ)) : Set (MvPolynomial π ℂ)) ⊆
      ⋃ u ∈ ((Finset.univ : Finset (π →* ℤˣ)) : Set (π →* ℤˣ)),
        (RingHom.ker (MvPolynomial.aeval (R := ℂ) (character (twist u σ))) :
          Set (MvPolynomial π ℂ))) := by
    rw [Ideal.subset_union_prime 1 1 fun u _ _ _ => RingHom.ker_isPrime _]
    rintro ⟨u, -, hu⟩
    obtain ⟨g, hg⟩ := Function.ne_iff.1 (hne u)
    have h1 := hu (x := MvPolynomial.X g - MvPolynomial.C (character ρ g))
      (by simp [RingHom.mem_ker])
    rw [RingHom.mem_ker] at h1
    exact hg (by simpa [sub_eq_zero] using h1)
  obtain ⟨p, hp, hp'⟩ := Set.not_subset.1 hI
  let f : (π →* SpecialLinearGroup (Fin 2) ℂ) → ℂ := fun η =>
    ∏ u : π →* ℤˣ, MvPolynomial.aeval (character (twist u η)) p
  have hf : f ∈ psl2InvariantRing π := by
    refine ⟨?_, fun v η => Fintype.prod_equiv (Equiv.mulRight v) _ _ fun u => ?_⟩
    · have e : f = ∏ u : π →* ℤˣ, fun η : π →* SpecialLinearGroup (Fin 2) ℂ =>
          MvPolynomial.aeval (character (twist u η)) p := funext fun η => by simp [f]
      rw [e]
      exact prod_mem fun u _ => aeval_character_twist_mem u p
    · have e : character (twist u (twist v η)) = character (twist (u * v) η) := funext fun g => by
        simp [character_twist, mul_assoc]
      rw [e, Equiv.coe_mulRight]
  have h1 : character (twist 1 ρ) = character ρ := funext fun g => by simp [character_twist]
  have h2 : f ρ = 0 := Finset.prod_eq_zero (Finset.mem_univ 1) (by rw [h1]; exact hp)
  obtain ⟨u, -, hu⟩ := Finset.prod_eq_zero_iff.1 ((h f hf).trans h2)
  exact hp' (Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_univ u)) hu)

end Checks.BonahonWong
