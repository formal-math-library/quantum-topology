import Canon.Bridge.Proofs.DrinfeldCategory.Extension

/-!
# Homomorphisms out of the Lie algebra of a reductive group

The Lie algebra of a group matched with a root datum is spanned by the image of Serre's Lie algebra
and the Lie algebra of the torus. So a homomorphism out of Serre's Lie algebra and a linear map out
of the torus with commuting values, which agree on the coroots and under which the generators have
their weights, extend to a homomorphism.

## Main results

* `Bridge.FockRosly.exists_lieHom_extension`: the homomorphism.
-/

noncomputable section

open LinearAlgebraicGroup

open scoped Matrix.Norms.L2Operator

namespace Bridge.FockRosly

open Canon.SerreAlgebra (genE genF genH)

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : Type} [Fintype n] [DecidableEq n] {I : Type} [DecidableEq I]
  {D : Canon.CartanDatum I} {Y : Type} [AddCommGroup Y] {G T : Subgroup (GL n ℂ)}
  {κ : LinearMap.BilinForm ℂ (lieAlgebra G)} {R : Canon.RootDatum D Y}
  {B : Y →ₗ[ℤ] Y →ₗ[ℤ] ℂ} {φ : Y →+ Module.Dual ℂ (lieSubalgebra G T)}
  {Ψ : D.lieAlgebra ℂ →ₗ⁅ℂ⁆ lieAlgebra G}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L]

/-- **A homomorphism out of Serre's Lie algebra and one out of the torus extend to the Lie
algebra of the group.** -/
theorem exists_lieHom_extension (h : Bridge.FormalRep.IsGroupMatch G T κ R B φ Ψ)
    (π : D.lieAlgebra ℂ →ₗ⁅ℂ⁆ L) (θ : lieSubalgebra G T →ₗ[ℂ] L)
    (hab : ∀ x y, ⁅θ x, θ y⁆ = 0)
    (hH : ∀ i, θ ⟨_, h.genH_mem i⟩ = π (genH ℂ (Matrix.of D.a) i))
    (hE : ∀ x i, ⁅θ x, π (genE ℂ (Matrix.of D.a) i)⁆ =
      φ (R.root i) x • π (genE ℂ (Matrix.of D.a) i))
    (hF : ∀ x i, ⁅θ x, π (genF ℂ (Matrix.of D.a) i)⁆ =
      -(φ (R.root i) x • π (genF ℂ (Matrix.of D.a) i))) :
    ∃ σ : lieAlgebra G →ₗ⁅ℂ⁆ L, (∀ a, σ (Ψ a) = π a) ∧
      ∀ x : lieSubalgebra G T, σ (x : lieAlgebra G) = θ x := by
  classical
  have hD := h.reductive.finiteType
  have := hD.1
  cases nonempty_fintype I
  let P : D.lieAlgebra ℂ × lieSubalgebra G T →ₗ[ℂ] lieAlgebra G :=
    (Ψ : D.lieAlgebra ℂ →ₗ[ℂ] lieAlgebra G).coprod
      ((lieSubalgebra G T).incl : lieSubalgebra G T →ₗ[ℂ] lieAlgebra G)
  have hP : ∀ p, P p = Ψ p.1 + (p.2 : lieAlgebra G) := fun p => rfl
  obtain ⟨s, hs⟩ := P.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 fun A => by
    obtain ⟨a, x, e⟩ := h.exists_add A
    exact ⟨(a, x), e⟩)
  let Q : D.lieAlgebra ℂ × lieSubalgebra G T →ₗ[ℂ] L := (π : D.lieAlgebra ℂ →ₗ[ℂ] L).coprod θ
  have hker : ∀ p, P p = 0 → Q p = 0 := by
    rintro ⟨a, x⟩ hp
    rw [hP] at hp
    have ha : Ψ a ∈ lieSubalgebra G T := by
      rw [eq_neg_of_add_eq_zero_left hp]
      exact neg_mem x.2
    obtain ⟨u, hu⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1
      (Canon.SerreAlgebra.mem_span_genH_of_lie_eq_zero hD fun i =>
        h.injective_hom (by rw [h.map_lie_genH_eq_zero ha i, map_zero]))
    have hx : x = -∑ i, u i • (⟨_, h.genH_mem i⟩ : lieSubalgebra G T) := Subtype.ext (by
      rw [eq_neg_of_add_eq_zero_right hp, ← hu]
      simp [map_sum, map_smul])
    show π a + θ x = 0
    rw [hx, ← hu, map_neg, map_sum, map_sum]
    simp only [map_smul, hH, add_neg_cancel]
  let σ₀ : lieAlgebra G →ₗ[ℂ] L := Q ∘ₗ s
  have hσ : ∀ (a : D.lieAlgebra ℂ) (x : lieSubalgebra G T),
      σ₀ (Ψ a + (x : lieAlgebra G)) = π a + θ x := fun a x => by
    have e : P (s (Ψ a + (x : lieAlgebra G)) - (a, x)) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact LinearMap.congr_fun hs _
    have := hker _ e
    rwa [map_sub, sub_eq_zero] at this
  have hσΨ : ∀ a, σ₀ (Ψ a) = π a := fun a => by simpa using hσ a 0
  have hσT : ∀ x : lieSubalgebra G T, σ₀ (x : lieAlgebra G) = θ x := fun x => by
    simpa using hσ 0 x
  let C : LieSubalgebra ℂ (D.lieAlgebra ℂ) :=
    { carrier := {a | ∀ x : lieSubalgebra G T, ∃ b, Ψ b = ⁅(x : lieAlgebra G), Ψ a⁆ ∧
        π b = ⁅θ x, π a⁆}
      add_mem' := fun {a a'} ha ha' x => by
        obtain ⟨b, e₁, e₂⟩ := ha x
        obtain ⟨b', e₁', e₂'⟩ := ha' x
        exact ⟨b + b', by rw [map_add, map_add, lie_add, e₁, e₁'],
          by rw [map_add, map_add, lie_add, e₂, e₂']⟩
      zero_mem' := fun x => ⟨0, by simp, by simp⟩
      smul_mem' := fun c a ha x => by
        obtain ⟨b, e₁, e₂⟩ := ha x
        exact ⟨c • b, by rw [map_smul, map_smul, lie_smul, e₁],
          by rw [map_smul, map_smul, lie_smul, e₂]⟩
      lie_mem' := fun {a a'} ha ha' x => by
        obtain ⟨b, e₁, e₂⟩ := ha x
        obtain ⟨b', e₁', e₂'⟩ := ha' x
        exact ⟨⁅b, a'⁆ + ⁅a, b'⁆,
          by rw [map_add, LieHom.map_lie, LieHom.map_lie, LieHom.map_lie, e₁, e₁',
            ← leibniz_lie],
          by rw [map_add, LieHom.map_lie, LieHom.map_lie, LieHom.map_lie, e₂, e₂',
            ← leibniz_lie]⟩ }
  have hC : ∀ a, a ∈ C := Canon.SerreAlgebra.eq_top_of_genE_genF_mem (Matrix.of D.a) C
    (fun i x => ⟨φ (R.root i) x • genE ℂ (Matrix.of D.a) i,
      by rw [map_smul, h.lie_genE], by rw [map_smul, hE]⟩)
    (fun i x => ⟨-(φ (R.root i) x • genF ℂ (Matrix.of D.a) i),
      by rw [map_neg, map_smul, h.lie_genF], by rw [map_neg, map_smul, hF]⟩)
  have hmix : ∀ (x : lieSubalgebra G T) a,
      σ₀ ⁅(x : lieAlgebra G), Ψ a⁆ = ⁅θ x, π a⁆ := fun x a => by
    obtain ⟨b, e₁, e₂⟩ := hC a x
    rw [← e₁, hσΨ, e₂]
  refine ⟨{ σ₀ with map_lie' := fun {A A'} => ?_ }, hσΨ, hσT⟩
  obtain ⟨a, x, rfl⟩ := h.exists_add A
  obtain ⟨b, y, rfl⟩ := h.exists_add A'
  show σ₀ _ = ⁅σ₀ _, σ₀ _⁆
  rw [hσ, hσ, add_lie, lie_add, lie_add, ← LieHom.map_lie, map_add, map_add, map_add, hσΨ,
    h.abelian x y, ← lie_skew (Ψ a) (y : lieAlgebra G), map_neg, hmix, hmix, map_zero, add_lie,
    lie_add, lie_add, LieHom.map_lie, ← lie_skew (π a) (θ y), hab]

end Bridge.FockRosly

end
