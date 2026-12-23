import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Algebra.Group.Subgroup.Ker

/-!
# Descent one-cocycles with values in unipotent groups

For a faithfully flat algebra `B` over `A`, a one-cocycle of the Amitsur complex of the additive
group is a coboundary. The same then holds for every group valued functor with a filtration whose
steps map to powers of the additive group, surjectively on `B`-points and with the next step as
kernel. In particular torsors under a unipotent group on an affine scheme are trivial.

The non-abelian part is stated for two coface maps `p₁, p₂ : G₁ →* G₂` and three coface maps
`q₁₂, q₁₃, q₂₃ : G₂ →* G₃`; a cocycle is an element with `q₁₃ g = q₁₂ g * q₂₃ g`.

## Main results

* `Algebra.TensorProduct.exists_sub_eq_of_amitsur_cocycle`: exactness of the Amitsur complex of
  the additive group in degree one.
* `MonoidHom.exists_twist_mem_ker_of_cocycle`: one step of the filtration.
* `Subgroup.exists_eq_inv_mul_of_filtration`: cocycles of a filtered group are coboundaries.
-/

open TensorProduct

namespace Algebra.TensorProduct

variable (A B : Type*) [CommRing A] [CommRing B] [Algebra A B]

/-- The first coface `b₁ ⊗ b₂ ↦ b₁ ⊗ (b₂ ⊗ 1)` into the triple tensor product. -/
abbrev coface₁₂ : B ⊗[A] B →ₐ[A] B ⊗[A] (B ⊗[A] B) :=
  map (AlgHom.id A B) includeLeft

/-- The second coface `b₁ ⊗ b₂ ↦ b₁ ⊗ (1 ⊗ b₂)` into the triple tensor product. -/
abbrev coface₁₃ : B ⊗[A] B →ₐ[A] B ⊗[A] (B ⊗[A] B) :=
  map (AlgHom.id A B) includeRight

/-- The third coface `x ↦ 1 ⊗ x` into the triple tensor product. -/
abbrev coface₂₃ : B ⊗[A] B →ₐ[A] B ⊗[A] (B ⊗[A] B) :=
  includeRight

variable {A B}

/-- Over a faithfully flat algebra every one-cocycle of the Amitsur complex is a coboundary. -/
theorem exists_sub_eq_of_amitsur_cocycle [Module.FaithfullyFlat A B] {x : B ⊗[A] B}
    (hx : coface₁₃ A B x = coface₁₂ A B x + coface₂₃ A B x) :
    ∃ y : B, (1 : B) ⊗ₜ[A] y - y ⊗ₜ 1 = x := by
  let d₀ : B →ₗ[A] B ⊗[A] B :=
    (includeRight : B →ₐ[A] B ⊗[A] B).toLinearMap -
      (includeLeft : B →ₐ[A] B ⊗[A] B).toLinearMap
  let d₁ : B ⊗[A] B →ₗ[A] B ⊗[A] (B ⊗[A] B) :=
    (coface₂₃ A B).toLinearMap - (coface₁₃ A B).toLinearMap + (coface₁₂ A B).toLinearMap
  let μ : B →ₗ[A] B →ₗ[A] B := LinearMap.mul A B
  let s₂ : B ⊗[A] (B ⊗[A] B) →ₗ[A] B ⊗[A] B :=
    (LinearMap.rTensor B (_root_.TensorProduct.lift μ)).comp
      (_root_.TensorProduct.assoc A B B B).symm.toLinearMap
  let s₃ : B ⊗[A] (B ⊗[A] (B ⊗[A] B)) →ₗ[A] B ⊗[A] (B ⊗[A] B) :=
    (LinearMap.rTensor (B ⊗[A] B) (_root_.TensorProduct.lift μ)).comp
      (_root_.TensorProduct.assoc A B B (B ⊗[A] B)).symm.toLinearMap
  have comp_zero : ∀ y : B, d₁ (d₀ y) = 0 := by
    intro y
    simp only [d₀, d₁, LinearMap.sub_apply, LinearMap.add_apply, AlgHom.toLinearMap_apply,
      map_sub, includeLeft_apply, includeRight_apply, map_tmul, AlgHom.id_apply]
    abel
  have homotopy : LinearMap.lTensor B d₀ ∘ₗ s₂ + s₃ ∘ₗ LinearMap.lTensor B d₁ = LinearMap.id := by
    apply _root_.TensorProduct.ext'
    intro b z
    induction z using _root_.TensorProduct.induction_on with
    | zero => simp
    | tmul b₁ b₂ =>
      simp [d₀, d₁, s₂, s₃, μ]
    | add z z' h h' => rw [_root_.TensorProduct.tmul_add, map_add, map_add, h, h']
  have exact : Function.Exact d₀ d₁ := by
    apply (Module.FaithfullyFlat.lTensor_exact_iff_exact A B _ _).mp
    intro z
    constructor
    · intro hz
      refine ⟨s₂ z, ?_⟩
      simpa [hz] using LinearMap.congr_fun homotopy z
    · rintro ⟨w, rfl⟩
      rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp,
        show d₁ ∘ₗ d₀ = 0 from LinearMap.ext comp_zero]
      simp
  have hx' : d₁ x = 0 := by
    simp only [d₁, LinearMap.sub_apply, LinearMap.add_apply, AlgHom.toLinearMap_apply, hx]
    abel
  exact (exact x).mp hx'

/-- The same for a family of cocycles, the additive group being replaced by a power of it. -/
theorem exists_sub_eq_of_amitsur_cocycle_pi [Module.FaithfullyFlat A B] {ι : Type*}
    {x : ι → B ⊗[A] B}
    (hx : ∀ i, coface₁₃ A B (x i) = coface₁₂ A B (x i) + coface₂₃ A B (x i)) :
    ∃ y : ι → B, ∀ i, (1 : B) ⊗ₜ[A] y i - y i ⊗ₜ 1 = x i := by
  choose y hy using fun i => exists_sub_eq_of_amitsur_cocycle (hx i)
  exact ⟨y, hy⟩

end Algebra.TensorProduct

namespace MonoidHom

variable {G₁ G₂ G₃ V₁ V₂ V₃ : Type*} [Group G₁] [Group G₂] [Group G₃]
  [AddCommGroup V₁] [AddCommGroup V₂] [AddCommGroup V₃]

/-- One step of the filtration: if the cocycles of the abelian quotient are coboundaries and the
quotient map is surjective in degree zero, every cocycle can be twisted into the kernel. -/
theorem exists_twist_mem_ker_of_cocycle (p₁ p₂ : G₁ →* G₂) (q₁₂ q₁₃ q₂₃ : G₂ →* G₃)
    (a₁ a₂ : V₁ →+ V₂) (b₁₂ b₁₃ b₂₃ : V₂ →+ V₃)
    (φ₁ : G₁ →* Multiplicative V₁) (φ₂ : G₂ →* Multiplicative V₂)
    (φ₃ : G₃ →* Multiplicative V₃) (hφ : Function.Surjective φ₁)
    (hp₁ : ∀ h, (φ₂ (p₁ h)).toAdd = a₁ (φ₁ h).toAdd)
    (hp₂ : ∀ h, (φ₂ (p₂ h)).toAdd = a₂ (φ₁ h).toAdd)
    (hq₁₂ : ∀ g, (φ₃ (q₁₂ g)).toAdd = b₁₂ (φ₂ g).toAdd)
    (hq₁₃ : ∀ g, (φ₃ (q₁₃ g)).toAdd = b₁₃ (φ₂ g).toAdd)
    (hq₂₃ : ∀ g, (φ₃ (q₂₃ g)).toAdd = b₂₃ (φ₂ g).toAdd)
    (hV : ∀ x, b₁₃ x = b₁₂ x + b₂₃ x → ∃ y, a₂ y - a₁ y = x)
    {g : G₂} (hg : q₁₃ g = q₁₂ g * q₂₃ g) :
    ∃ h : G₁, p₁ h * g * (p₂ h)⁻¹ ∈ φ₂.ker := by
  have hx := congrArg (fun z => (φ₃ z).toAdd) hg
  simp only [map_mul, toAdd_mul, hq₁₂, hq₁₃, hq₂₃] at hx
  obtain ⟨y, hy⟩ := hV _ hx
  obtain ⟨h, hh⟩ := hφ (.ofAdd y)
  refine ⟨h, ?_⟩
  rw [MonoidHom.mem_ker]
  apply Multiplicative.toAdd.injective
  simp only [map_mul, map_inv, toAdd_mul, toAdd_inv, toAdd_one, hp₁, hp₂, hh, toAdd_ofAdd, ← hy]
  abel

/-- Twisting a cocycle by an element of degree zero gives a cocycle. -/
theorem cocycle_twist (p₁ p₂ : G₁ →* G₂) (q₁₂ q₁₃ q₂₃ : G₂ →* G₃)
    (h₁ : ∀ h, q₁₃ (p₁ h) = q₁₂ (p₁ h)) (h₂ : ∀ h, q₁₃ (p₂ h) = q₂₃ (p₂ h))
    (h₁₂ : ∀ h, q₁₂ (p₂ h) = q₂₃ (p₁ h)) {g : G₂} (hg : q₁₃ g = q₁₂ g * q₂₃ g) (h : G₁) :
    q₁₃ (p₁ h * g * (p₂ h)⁻¹) =
      q₁₂ (p₁ h * g * (p₂ h)⁻¹) * q₂₃ (p₁ h * g * (p₂ h)⁻¹) := by
  simp only [map_mul, map_inv, hg, h₁, h₂, h₁₂]
  simp only [mul_assoc, inv_mul_cancel_left]

end MonoidHom

namespace Subgroup

variable {G₁ G₂ G₃ : Type*} [Group G₁] [Group G₂] [Group G₃]

/-- If every cocycle in each step of a finite filtration can be twisted into the next step, every
cocycle is a coboundary. -/
theorem exists_eq_inv_mul_of_filtration (p₁ p₂ : G₁ →* G₂) (q₁₂ q₁₃ q₂₃ : G₂ →* G₃)
    (h₁ : ∀ h, q₁₃ (p₁ h) = q₁₂ (p₁ h)) (h₂ : ∀ h, q₁₃ (p₂ h) = q₂₃ (p₂ h))
    (h₁₂ : ∀ h, q₁₂ (p₂ h) = q₂₃ (p₁ h)) (F : ℕ → Subgroup G₂) (N : ℕ)
    (hF₀ : F 0 = ⊤) (hFN : F N = ⊥)
    (step : ∀ m < N, ∀ g ∈ F m, q₁₃ g = q₁₂ g * q₂₃ g →
      ∃ h : G₁, p₁ h * g * (p₂ h)⁻¹ ∈ F (m + 1))
    {g : G₂} (hg : q₁₃ g = q₁₂ g * q₂₃ g) :
    ∃ h : G₁, g = (p₁ h)⁻¹ * p₂ h := by
  suffices ∀ m ≤ N, ∃ h : G₁, p₁ h * g * (p₂ h)⁻¹ ∈ F m by
    obtain ⟨h, hh⟩ := this N le_rfl
    rw [hFN, Subgroup.mem_bot, mul_inv_eq_one] at hh
    exact ⟨h, by rw [← hh, inv_mul_cancel_left]⟩
  intro m hm
  induction m with
  | zero => exact ⟨1, hF₀ ▸ Subgroup.mem_top _⟩
  | succ m ih =>
    obtain ⟨h, hh⟩ := ih (Nat.le_of_succ_le hm)
    obtain ⟨h', hh'⟩ := step m hm _ hh (MonoidHom.cocycle_twist p₁ p₂ q₁₂ q₁₃ q₂₃ h₁ h₂ h₁₂ hg h)
    refine ⟨h' * h, ?_⟩
    simpa [map_mul, mul_assoc] using hh'

end Subgroup
