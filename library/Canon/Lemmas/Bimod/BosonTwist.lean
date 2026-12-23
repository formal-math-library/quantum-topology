/-
The boson algebra of the Drinfeld centre and the twist of its bimodules.
-/
import Canon.TensorCat.DrinfeldCenter
import Canon.TensorCat.Invertible
import Canon.Lemmas.Bimod.Ambient
import Canon.Lemmas.Bimod.GeneratorAction
import Canon.Lemmas.Bimod.Twist
import Canon.Lemmas.BraidRep.ShiftCentral
import Canon.Lemmas.DrinfeldCenter.PointedBoson
import Canon.Lemmas.TensorCat.CyclicAlgebraConnected
import Canon.Lemmas.TensorCat.CyclicAlgebraSeparable

/-!
# The boson algebra and the twist of its bimodules

Let `g` be an invertible object of prime order `l` of the Drinfeld centre of a fusion category
`C` whose braiding with itself is the identity, and let `z` be the object of `C` under `g`,
not isomorphic to the unit object. The isomorphism `g^{⊗l} ≅ 𝟙` gives a central trivialisation
`φ` of `z^{⊗l}` (`BraidRep.whiskerRight_comp_leftUnitor_hom_of_monoidal`), hence the cyclic
algebra `A = 𝟙 ⊕ z ⊕ ⋯ ⊕ z^{⊗(l-1)}` (`TensorCat.CyclicAlgebra.mon`), which is separable
(`TensorCat.CyclicAlgebra.isSeparableAlgebra`) and connected
(`TensorCat.CyclicAlgebra.finrank_unit_hom_obj`).

The generator `z ⟶ A` is central for the half-braiding of `g` (`BimodCatB.central_of_powHom`)
and acts invertibly on both sides of every bimodule (`Bimod.isIso_generator_actLeft`,
`Bimod.isIso_generator_actRight`), so the bimodules of `A` carry the twist of
`BimodCatB.exists_twist`; it is not the identity because `gen ⊗ 1 ≠ 1 ⊗ gen`.

## Main results

* `TensorCat.CyclicAlgebra.rightUnitor_inv_gen_tensorHom_one_ne`: `gen ⊗ 1 ≠ 1 ⊗ gen`.
* `TensorCat.BimodCatB.exists_twist_of_boson`: the algebra and the twist.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj BraidRep FrobeniusSchur

namespace TensorCat

section Generic

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C]

/-- Let `ι : z ⟶ A` be a morphism from a non-zero object to an algebra and `π₀`, `π₁` morphisms
out of `A` such that `ι ≫ π₁` and `η ≫ π₀` are isomorphisms while `η ≫ π₁ = 0`: the unit and
`ι` lie in different summands of `A`. Then `ι ⊗ 1` and `1 ⊗ ι` are different morphisms from
`z` to `A ⊗ A`. -/
theorem rightUnitor_inv_tensorHom_one_ne {A : C} [MonObj A] {z P₀ P₁ : C} (ι : z ⟶ A)
    (π₀ : A ⟶ P₀) (π₁ : A ⟶ P₁) (h₁ : IsIso (ι ≫ π₁)) (h₀ : IsIso (η[A] ≫ π₀))
    (h : η[A] ≫ π₁ = 0) (hz : ¬ IsZero z) :
    (ρ_ z).inv ≫ (ι ⊗ₘ η[A]) ≠ (λ_ z).inv ≫ (η[A] ⊗ₘ ι) := by
  intro heq
  have h2 := congrArg (fun f => f ≫ (π₁ ⊗ₘ π₀)) heq
  simp only [Category.assoc, tensorHom_comp_tensorHom] at h2
  rw [h, MonoidalPreadditive.zero_tensor, comp_zero] at h2
  have : IsIso ((ρ_ z).inv ≫ ((ι ≫ π₁) ⊗ₘ (η[A] ≫ π₀))) := inferInstance
  refine hz ((IsZero.iff_id_eq_zero z).2 ?_)
  rw [← cancel_mono ((ρ_ z).inv ≫ ((ι ≫ π₁) ⊗ₘ (η[A] ≫ π₀))), h2, zero_comp, comp_zero]

end Generic

namespace CyclicAlgebra

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [HasFiniteBiproducts C]

/-- In the cyclic algebra of a non-zero object `z` with at least two summands, `gen ⊗ 1` and
`1 ⊗ gen` are different morphisms from `z` to `A ⊗ A`: the generator lies in the summand `z`
and the unit in the summand `𝟙`. -/
theorem rightUnitor_inv_gen_tensorHom_one_ne (z : C) (m : ℕ)
    (φ : tensorPow z (m + 2) ⟶ 𝟙_ C)
    (hφ : φ ▷ z ≫ (λ_ z).hom = (tensorPowShift z (m + 2)).hom ≫ z ◁ φ ≫ (ρ_ z).hom)
    (hz : ¬ IsZero z) :
    letI := monObj z (m + 1) φ hφ
    (ρ_ z).inv ≫ (gen z (m + 1) φ ⊗ₘ η[obj z (m + 1)]) ≠
      (λ_ z).inv ≫ (η[obj z (m + 1)] ⊗ₘ gen z (m + 1) φ) := by
  let _ := monObj z (m + 1) φ hφ
  have h1 : gen z (m + 1) φ ≫ proj z (m + 1) ⟨1, by omega⟩ = (ρ_ z).inv := by
    have h2 : pow z (m + 1) φ 1 = incl z (m + 1) ⟨1, by omega⟩ :=
      pow_val z (m + 1) φ ⟨1, by omega⟩
    have h3 : (ρ_ z).hom ≫ gen z (m + 1) φ ≫ proj z (m + 1) ⟨1, by omega⟩ = 𝟙 _ := by
      rw [reassoc_of% rightUnitor_hom_gen z (m + 1) φ, h2]
      exact incl_proj_self z (m + 1) ⟨1, by omega⟩
    exact (cancel_epi (ρ_ z).hom).1 (h3.trans (Iso.hom_inv_id _).symm)
  have h0 : η[obj z (m + 1)] ≫ proj z (m + 1) 0 = 𝟙 _ := incl_proj_self z (m + 1) 0
  refine rightUnitor_inv_tensorHom_one_ne (gen z (m + 1) φ) (proj z (m + 1) 0)
    (proj z (m + 1) ⟨1, by omega⟩) ?_ ?_ ?_ hz
  · rw [h1]
    exact (inferInstance : IsIso (ρ_ z).inv)
  · rw [h0]
    exact IsIso.id _
  · exact incl_proj_ne z (m + 1) (by simp)

end CyclicAlgebra

section Boson

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
variable {C : Type (max u v)} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [IsFusion k C] [MonoidalPreadditive C] [MonoidalLinear k C] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

open CyclicAlgebra in
/-- An invertible object `g` of prime order `l` of the Drinfeld centre with trivial
self-braiding that does not lie over the unit object gives a separable connected algebra `A`,
the sum of the powers of the object `z` under `g`, and a natural family of automorphisms of
its bimodules, compatible with the tensor product over `A`, that is not the identity: the
twist `z · m ↦ m · z`, where `z` is carried across `m` by the half-braiding of `g`. -/
theorem BimodCatB.exists_twist_of_boson (g : DrinfeldCenter C) (l : ℕ) (hl : l.Prime)
    (hg : IsInvertible g)
    (hgl : Nonempty (BraidRep.tensorPow g l ≅ 𝟙_ (DrinfeldCenter C)))
    (hβ : (β_ g g).hom = 𝟙 (g ⊗ g))
    (hF : IsEmpty ((DrinfeldCenter.forget C).obj g ≅ 𝟙_ C)) :
    ∃ A : Mon C, IsSeparableAlgebra A.X ∧ Module.finrank k (𝟙_ C ⟶ A.X) = 1 ∧
      ∃ T : ∀ M : BimodCatB A, M ⟶ M,
        (∀ {M N : BimodCatB A} (f : M ⟶ N), T M ≫ f = f ≫ T N) ∧
        (∀ M N : BimodCatB A, T (M ⊗ N) = T M ▷ N ≫ M ◁ T N) ∧
        (∀ M : BimodCatB A, IsIso (T M)) ∧ ∃ M : BimodCatB A, T M ≠ 𝟙 M := by
  obtain ⟨ψ⟩ := hgl
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 2 := ⟨l - 2, by have := hl.two_le; omega⟩
  have hbi : HasFiniteBiproducts C := IsLocallyFinite.hasFiniteBiproducts k C
  -- the object under `g`, its half-braiding, and the trivialisation of its power
  let z : C := (DrinfeldCenter.forget C).obj g
  let c : HalfBraiding z := (show Center C from g).2
  have hcc : (c.β z).hom = 𝟙 (z ⊗ z) := congrArg (fun f => (DrinfeldCenter.forget C).map f) hβ
  have hz : ¬ IsZero z :=
    have := (DrinfeldCenter.isInvertible_forget_obj hg).simple k
    Simple.not_isZero z
  let φ : tensorPow z (m + 2) ≅ 𝟙_ C :=
    tensorPowIso (DrinfeldCenter.forget C) g (m + 2) ≪≫ (DrinfeldCenter.forget C).mapIso ψ ≪≫
      (Functor.Monoidal.εIso (DrinfeldCenter.forget C)).symm
  have hφ : φ.hom ▷ z ≫ (λ_ z).hom = (tensorPowShift z (m + 2)).hom ≫ z ◁ φ.hom ≫ (ρ_ z).hom :=
    whiskerRight_comp_leftUnitor_hom_of_monoidal (DrinfeldCenter.forget C) g hβ (m + 2) ψ.hom
  -- the algebra
  let A : Mon C := mon z (m + 1) φ.hom hφ
  let ι : z ⟶ A.X := gen z (m + 1) φ.hom
  have hpow : ∀ n, pow z (m + 1) φ.hom n = BimodCatB.powHom ι n :=
    BimodCatB.eq_powHom ι (pow z (m + 1) φ.hom) rfl
      (pow_succ_eq_tensorHom_mul z (m + 1) φ.hom hφ)
  -- the generator is central and acts invertibly
  have hι : ι ▷ A.X ≫ μ[A.X] = (c.β A.X).hom ≫ A.X ◁ ι ≫ μ[A.X] :=
    BimodCatB.central_of_powHom hcc fun f g h =>
      hom_ext_whiskerLeft z (m + 1) fun i => by
        rw [← pow_val z (m + 1) φ.hom i, hpow]
        exact h i
  have hlast : pow z (m + 1) φ.hom (m + 1 + 1) = φ.hom ≫ η[A.X] := pow_last z (m + 1) φ.hom
  have hinv : ∀ M : BimodCatB A, IsIso (BimodCatB.zActLeft ι M) := fun M =>
    Bimod.isIso_generator_actLeft M ι (pow z (m + 1) φ.hom) rfl
      (pow_succ_eq_tensorHom_mul z (m + 1) φ.hom hφ) (m + 1) φ.hom hlast
  have hinvR : ∀ M : BimodCatB A, IsIso (BimodCatB.zActRight ι M) := fun M =>
    Bimod.isIso_generator_actRight M ι (pow z (m + 1) φ.hom) rfl
      (pow_succ_eq_tensorHom_mul z (m + 1) φ.hom hφ) (m + 1) φ.hom hlast
  have hne : ι ⊗ₘ η[A.X] ≠ (ρ_ z).hom ≫ (λ_ z).inv ≫ (η[A.X] ⊗ₘ ι) := fun h =>
    rightUnitor_inv_gen_tensorHom_one_ne z m φ.hom hφ hz ((Iso.inv_comp_eq (ρ_ z)).2 h)
  have hsep : IsSeparableAlgebra A.X :=
    isSeparableAlgebra z (m + 1) φ.hom k hφ (Nat.cast_ne_zero.2 (by omega))
  have hconn : Module.finrank k (𝟙_ C ⟶ A.X) = 1 :=
    finrank_unit_hom_obj k z (m + 1) hl φ hF
  exact ⟨A, hsep, hconn, BimodCatB.exists_twist c ι hinv hinvR hι hne⟩

end Boson

end TensorCat
