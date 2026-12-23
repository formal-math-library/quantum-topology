import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Extensions of a torsion-free group by homomorphisms into a divisible group split

For a divisible abelian group `D` and an abelian group `A`, every extension of a torsion-free
abelian group by `Hom (A, D)` splits, and so does every extension by a quotient of `Hom (A, D)`
by a divisible subgroup. The quotient of `Hom (A, ℂˣ)` by the exponentials of the homomorphisms
`A → ℂ` is the group `Ext¹ (A, ℤ(1))`, so this is the statement that `Ext¹ (A, ℤ(1))` is a
cotorsion group.

## Main results

* `AddMonoidHom.exists_retraction_of_divisible`: an injective homomorphism from `Hom (A, D)`
  whose cokernel is torsion-free has a retraction. The evaluation `A ⊗ Hom (A, D) → D` extends
  along the tensor product of the injection, which is injective because the cokernel is flat,
  the group `D` being injective.
* `AddMonoidHom.exists_section_of_divisible`: a surjective homomorphism `q : G → T` to a
  torsion-free group whose kernel is the image of a homomorphism `Hom (A, D) → G` with divisible
  kernel has a section.
-/

open TensorProduct

namespace AddMonoidHom

variable {A D G T : Type*} [AddCommGroup A] [AddCommGroup D] [AddCommGroup G] [AddCommGroup T]

/-- An extension of a torsion-free abelian group `T` by the group `Hom (A, D)` of homomorphisms
into a divisible group `D` splits: an injective homomorphism `ι : Hom (A, D) → X` whose image is
the kernel of a surjective homomorphism `p : X → T` has a retraction. -/
theorem exists_retraction_of_divisible [DivisibleBy D ℤ] {X : Type*} [AddCommGroup X]
    (ι : (A →+ D) →+ X) (p : X →+ T) (hι : Function.Injective ι) (hp : Function.Surjective p)
    (hex : ∀ x, p x = 0 ↔ ∃ c, ι c = x)
    (hT : ∀ (t : T) (n : ℕ), n ≠ 0 → n • t = 0 → t = 0) :
    ∃ ρ : X →+ (A →+ D), ∀ c, ρ (ι c) = c := by
  have hflat : Module.Flat ℤ T := by
    refine Module.Flat.flat_iff_torsion_eq_bot_of_isBezout.2 ((Submodule.eq_bot_iff _).2 ?_)
    intro t ht
    obtain ⟨⟨a, ha⟩, hat⟩ := (Submodule.mem_torsion_iff t).1 ht
    have ha0 : a ≠ 0 := nonZeroDivisors.ne_zero ha
    have h1 : a.natAbs • t = 0 := by
      rcases Int.natAbs_eq a with h | h
      · have h2 : (a.natAbs : ℤ) • t = 0 := h ▸ hat
        exact (natCast_zsmul t a.natAbs).symm.trans h2
      · have h2 : (-(a.natAbs : ℤ)) • t = 0 := h ▸ hat
        rw [neg_smul, neg_eq_zero] at h2
        exact (natCast_zsmul t a.natAbs).symm.trans h2
    exact hT t a.natAbs (Int.natAbs_ne_zero.2 ha0) h1
  have hexact : Function.Exact ι.toIntLinearMap p.toIntLinearMap := fun x =>
    (hex x).trans ⟨fun ⟨c, hc⟩ => ⟨c, hc⟩, fun ⟨c, hc⟩ => ⟨c, hc⟩⟩
  have hinj : Function.Injective (ι.toIntLinearMap.lTensor A) :=
    LinearMap.lTensor_injective_of_exact_of_flat p.toIntLinearMap hp ι.toIntLinearMap hι hexact A
  obtain ⟨β, hβ⟩ := (Module.Baer.of_divisible D).extension_property_addMonoidHom
    (ι.toIntLinearMap.lTensor A).toAddMonoidHom hinj
    (TensorProduct.liftAddHom (R := ℤ) (AddMonoidHom.eval : A →+ (A →+ D) →+ D)
      fun r a c => (map_zsmul c r a).trans (AddMonoidHom.smul_apply r c a).symm)
  refine ⟨AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (fun a => β (a ⊗ₜ[ℤ] x))
    fun a a' => (congrArg β (TensorProduct.add_tmul a a' x)).trans (map_add β _ _))
    fun x x' => AddMonoidHom.ext fun a =>
      (congrArg β (TensorProduct.tmul_add a x x')).trans (map_add β _ _), fun c => ?_⟩
  refine AddMonoidHom.ext fun a => ?_
  exact DFunLike.congr_fun hβ (a ⊗ₜ[ℤ] c)

/-- Let `D` be a divisible abelian group, and let `Φ : Hom (A, D) → G` and `q : G → T` be
homomorphisms of abelian groups with `q` onto, the kernel of `q` the image of `Φ`, the kernel of
`Φ` divisible and `T` torsion-free. Then `q` has a section, a homomorphism `s : T → G` with
`q ∘ s = id`: the divisible kernel of `Φ` is a direct summand of `Hom (A, D)`, and an extension of
a torsion-free group by `Hom (A, D)` splits. -/
theorem exists_section_of_divisible [DivisibleBy D ℤ]
    (Φ : (A →+ D) →+ G) (q : G →+ T) (hq : Function.Surjective q)
    (hex : ∀ g, q g = 0 ↔ ∃ c, Φ c = g)
    (hker : ∀ c, Φ c = 0 → ∀ n : ℕ, n ≠ 0 → ∃ c', Φ c' = 0 ∧ n • c' = c)
    (hT : ∀ (t : T) (n : ℕ), n ≠ 0 → n • t = 0 → t = 0) :
    ∃ s : T →+ G, ∀ t, q (s t) = t := by
  have : DivisibleBy Φ.ker ℕ := divisibleByOfSMulRightSurj Φ.ker ℕ fun {n} hn e => by
    obtain ⟨c', hc', hn'⟩ := hker e.1 e.2 n hn
    exact ⟨⟨c', hc'⟩, Subtype.ext hn'⟩
  have : DivisibleBy Φ.ker ℤ := AddGroup.divisibleByIntOfDivisibleByNat Φ.ker
  obtain ⟨r, hr⟩ := (Module.Baer.of_divisible Φ.ker).extension_property_addMonoidHom
    Φ.ker.subtype Subtype.val_injective (AddMonoidHom.id Φ.ker)
  have hr' : ∀ e : Φ.ker, r e.1 = e := fun e => DFunLike.congr_fun hr e
  have hι : Function.Injective (Φ.prod r) := (injective_iff_map_eq_zero _).2 fun c hc => by
    have h1 : Φ c = 0 := congrArg Prod.fst hc
    have h2 : r c = 0 := congrArg Prod.snd hc
    exact congrArg Subtype.val ((hr' ⟨c, h1⟩).symm.trans h2)
  have hp : Function.Surjective (q.comp (AddMonoidHom.fst G Φ.ker)) := fun t =>
    let ⟨g, hg⟩ := hq t
    ⟨(g, 0), hg⟩
  have hex' : ∀ x : G × Φ.ker, q.comp (AddMonoidHom.fst G Φ.ker) x = 0 ↔
      ∃ c, Φ.prod r c = x := fun x => by
    constructor
    · intro hx
      obtain ⟨c, hc⟩ := (hex x.1).1 hx
      refine ⟨c + ((x.2 - r c : Φ.ker) : A →+ D), Prod.ext ?_ ?_⟩
      · exact (map_add Φ _ _).trans ((congrArg₂ (· + ·) hc (x.2 - r c).2).trans (add_zero _))
      · exact (map_add r _ _).trans ((congrArg (r c + ·) (hr' (x.2 - r c))).trans
          (add_sub_cancel _ _))
    · rintro ⟨c, rfl⟩
      exact (hex _).2 ⟨c, rfl⟩
  obtain ⟨ρ, hρ⟩ := exists_retraction_of_divisible (Φ.prod r)
    (q.comp (AddMonoidHom.fst G Φ.ker)) hι hp hex' hT
  have hσ : (q.comp (AddMonoidHom.fst G Φ.ker)).ker ≤
      ((AddMonoidHom.fst G Φ.ker).comp (AddMonoidHom.id _ - (Φ.prod r).comp ρ)).ker :=
    fun x hx => by
      obtain ⟨c, rfl⟩ := (hex' x).1 hx
      show Φ c - Φ (ρ (Φ.prod r c)) = 0
      rw [hρ, sub_self]
  refine ⟨(q.comp (AddMonoidHom.fst G Φ.ker)).liftOfRightInverse (Function.surjInv hp)
    (Function.rightInverse_surjInv hp) ⟨_, hσ⟩, fun t => ?_⟩
  obtain ⟨x, rfl⟩ := hp t
  rw [AddMonoidHom.liftOfRightInverse_comp_apply]
  show q (x.1 - Φ (ρ x)) = q x.1
  rw [map_sub, (hex _).2 ⟨ρ x, rfl⟩, sub_zero]

end AddMonoidHom
