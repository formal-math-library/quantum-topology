/-
A triangle map that composes with the next one to an isomorphism is injective on graded homology.
-/
import Canon.Lemmas.FloerAnalysis.HS.EntryProjection
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Triangle maps with a fixed cycle in the middle

Fixing a cycle `θ` in the second argument of a filtered chain map of two variables gives a
filtered chain map of one variable.  If two such maps and associativity give, up to a filtered
homotopy, the map of a cycle `θ''` that is bijective on the associated graded, then the first one
is injective on associated graded homology (HD, proof of Theorem 9.5).

## Main results

* `FloerAnalysis.HS.slot`, `FloerAnalysis.HS.slot_comm`, `FloerAnalysis.HS.slot_level_le`.
* `FloerAnalysis.HS.injective_sameLevel_slot`: the injectivity.
-/

noncomputable section

open scoped TensorProduct

namespace FloerAnalysis.HS

open HeegaardFloer

variable {G₁ G₂ G₃ : Type*}

/-- A map of two variables with its second argument fixed at the generator `θ`. -/
def slot (f : (G₁ →₀ ZMod 2) ⊗[ZMod 2] (G₂ →₀ ZMod 2) →ₗ[ZMod 2] (G₃ →₀ ZMod 2)) (θ : G₂) :
    (G₁ →₀ ZMod 2) →ₗ[ZMod 2] (G₃ →₀ ZMod 2) :=
  f ∘ₗ (TensorProduct.mk (ZMod 2) (G₁ →₀ ZMod 2) (G₂ →₀ ZMod 2)).flip (Finsupp.single θ 1)

/-- The value of a map with fixed second argument. -/
theorem slot_apply (f : (G₁ →₀ ZMod 2) ⊗[ZMod 2] (G₂ →₀ ZMod 2) →ₗ[ZMod 2] (G₃ →₀ ZMod 2))
    (θ : G₂) (v : G₁ →₀ ZMod 2) : slot f θ v = f (v ⊗ₜ Finsupp.single θ 1) :=
  rfl

/-- With a cycle in the second argument a chain map of two variables is a chain map. -/
theorem slot_comm {d₁ : (G₁ →₀ ZMod 2) →ₗ[ZMod 2] (G₁ →₀ ZMod 2)}
    {d₂ : (G₂ →₀ ZMod 2) →ₗ[ZMod 2] (G₂ →₀ ZMod 2)}
    {d₃ : (G₃ →₀ ZMod 2) →ₗ[ZMod 2] (G₃ →₀ ZMod 2)}
    {f : (G₁ →₀ ZMod 2) ⊗[ZMod 2] (G₂ →₀ ZMod 2) →ₗ[ZMod 2] (G₃ →₀ ZMod 2)} {θ : G₂}
    (hf : d₃ ∘ₗ f = f ∘ₗ (d₁.rTensor (G₂ →₀ ZMod 2) + d₂.lTensor (G₁ →₀ ZMod 2)))
    (hθ : d₂ (Finsupp.single θ 1) = 0) : slot f θ ∘ₗ d₁ = d₃ ∘ₗ slot f θ := by
  refine LinearMap.ext fun v => ?_
  have h := LinearMap.congr_fun hf (v ⊗ₜ Finsupp.single θ 1)
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.rTensor_tmul,
    LinearMap.lTensor_tmul, hθ, TensorProduct.tmul_zero, add_zero] at h
  exact h.symm

variable {Γ : Type*} [AddCommGroup Γ] [PartialOrder Γ] [IsOrderedAddMonoid Γ]

/-- With its second argument fixed a level-keeping map raises levels by at most that of the
argument. -/
theorem slot_level_le {A₁ : G₁ → Γ} {A₂ : G₂ → Γ} {A₃ : G₃ → Γ}
    {f : (G₁ →₀ ZMod 2) ⊗[ZMod 2] (G₂ →₀ ZMod 2) →ₗ[ZMod 2] (G₃ →₀ ZMod 2)}
    (hlev : ∀ x y, ∀ v ∈ (f (Finsupp.single x 1 ⊗ₜ Finsupp.single y 1)).support,
      A₃ v ≤ A₁ x + A₂ y) (θ : G₂) :
    ∀ x, ∀ v ∈ (slot f θ (Finsupp.single x 1)).support, A₃ v - A₂ θ ≤ A₁ x := fun x v hv =>
  sub_le_iff_le_add.2 (hlev x θ v hv)

variable {G₀₁ G₀₂ G₀₃ G₁₂ G₁₃ G₂₃ : Type*}

/-- **Injectivity.**  Let `f₁`, `f₂`, `f₃`, `f₄` be the maps of four triangles of a quadruple,
`f₁` and `f₂` filtered chain maps, associative up to a filtered homotopy, with cycles `θ`, `θ'`
whose product is the generator `θ''` of their summed level.  If `f₃ (· ⊗ θ'')` is bijective on
the associated graded, then `f₁ (· ⊗ θ)` is injective on associated graded homology. -/
theorem injective_sameLevel_slot
    {d₀₁ : (G₀₁ →₀ ZMod 2) →ₗ[ZMod 2] (G₀₁ →₀ ZMod 2)}
    {d₀₂ : (G₀₂ →₀ ZMod 2) →ₗ[ZMod 2] (G₀₂ →₀ ZMod 2)}
    {d₀₃ : (G₀₃ →₀ ZMod 2) →ₗ[ZMod 2] (G₀₃ →₀ ZMod 2)}
    {d₁₂ : (G₁₂ →₀ ZMod 2) →ₗ[ZMod 2] (G₁₂ →₀ ZMod 2)}
    {d₂₃ : (G₂₃ →₀ ZMod 2) →ₗ[ZMod 2] (G₂₃ →₀ ZMod 2)}
    {A₀₁ : G₀₁ → Γ} {A₀₂ : G₀₂ → Γ} {A₀₃ : G₀₃ → Γ} {A₁₂ : G₁₂ → Γ} {A₁₃ : G₁₃ → Γ}
    {A₂₃ : G₂₃ → Γ}
    {f₁ : (G₀₁ →₀ ZMod 2) ⊗[ZMod 2] (G₁₂ →₀ ZMod 2) →ₗ[ZMod 2] (G₀₂ →₀ ZMod 2)}
    {f₂ : (G₀₂ →₀ ZMod 2) ⊗[ZMod 2] (G₂₃ →₀ ZMod 2) →ₗ[ZMod 2] (G₀₃ →₀ ZMod 2)}
    {f₃ : (G₀₁ →₀ ZMod 2) ⊗[ZMod 2] (G₁₃ →₀ ZMod 2) →ₗ[ZMod 2] (G₀₃ →₀ ZMod 2)}
    {f₄ : (G₁₂ →₀ ZMod 2) ⊗[ZMod 2] (G₂₃ →₀ ZMod 2) →ₗ[ZMod 2] (G₁₃ →₀ ZMod 2)}
    {H : ((G₀₁ →₀ ZMod 2) ⊗[ZMod 2] (G₁₂ →₀ ZMod 2)) ⊗[ZMod 2] (G₂₃ →₀ ZMod 2) →ₗ[ZMod 2]
      (G₀₃ →₀ ZMod 2)} {θ : G₁₂} {θ' : G₂₃} {θ'' : G₁₃}
    (hd₁ : ∀ x, ∀ y ∈ (d₀₁ (Finsupp.single x 1)).support, A₀₁ y ≤ A₀₁ x)
    (hd₂ : ∀ x, ∀ y ∈ (d₀₂ (Finsupp.single x 1)).support, A₀₂ y ≤ A₀₂ x)
    (hd₃ : ∀ x, ∀ y ∈ (d₀₃ (Finsupp.single x 1)).support, A₀₃ y ≤ A₀₃ x)
    (hl₁ : ∀ x y, ∀ v ∈ (f₁ (Finsupp.single x 1 ⊗ₜ Finsupp.single y 1)).support,
      A₀₂ v ≤ A₀₁ x + A₁₂ y)
    (hf₂ : d₀₃ ∘ₗ f₂ = f₂ ∘ₗ
      (d₀₂.rTensor (G₂₃ →₀ ZMod 2) + d₂₃.lTensor (G₀₂ →₀ ZMod 2)))
    (hl₂ : ∀ x y, ∀ v ∈ (f₂ (Finsupp.single x 1 ⊗ₜ Finsupp.single y 1)).support,
      A₀₃ v ≤ A₀₂ x + A₂₃ y)
    (hH : f₂ ∘ₗ f₁.rTensor (G₂₃ →₀ ZMod 2) -
        (f₃ ∘ₗ f₄.lTensor (G₀₁ →₀ ZMod 2)) ∘ₗ (TensorProduct.assoc (ZMod 2) _ _ _).toLinearMap =
      d₀₃ ∘ₗ H + H ∘ₗ ((d₀₁.rTensor (G₁₂ →₀ ZMod 2) +
        d₁₂.lTensor (G₀₁ →₀ ZMod 2)).rTensor (G₂₃ →₀ ZMod 2) +
          d₂₃.lTensor ((G₀₁ →₀ ZMod 2) ⊗[ZMod 2] (G₁₂ →₀ ZMod 2))))
    (hlH : ∀ x y t, ∀ v ∈ (H ((Finsupp.single x 1 ⊗ₜ Finsupp.single y 1) ⊗ₜ
      Finsupp.single t 1)).support, A₀₃ v ≤ A₀₁ x + A₁₂ y + A₂₃ t)
    (hθ : d₁₂ (Finsupp.single θ 1) = 0) (hθ' : d₂₃ (Finsupp.single θ' 1) = 0)
    (hprod : f₄ (Finsupp.single θ 1 ⊗ₜ Finsupp.single θ' 1) = Finsupp.single θ'' 1)
    (hlev : A₁₃ θ'' = A₁₂ θ + A₂₃ θ')
    (hf₃ : slot f₃ θ'' ∘ₗ d₀₁ = d₀₃ ∘ₗ slot f₃ θ'')
    (hl₃ : ∀ x, ∀ v ∈ (slot f₃ θ'' (Finsupp.single x 1)).support, A₀₃ v - A₁₃ θ'' ≤ A₀₁ x)
    (hsmall : Function.Bijective
      (sameLevel A₀₁ (fun v => A₀₃ v - A₁₃ θ'') (slot f₃ θ'')))
    (hcomm : sameLevel A₀₁ (fun v => A₀₂ v - A₁₂ θ) (slot f₁ θ) ∘ₗ sameLevel A₀₁ A₀₁ d₀₁ =
      sameLevel (fun v => A₀₂ v - A₁₂ θ) (fun v => A₀₂ v - A₁₂ θ) d₀₂ ∘ₗ
        sameLevel A₀₁ (fun v => A₀₂ v - A₁₂ θ) (slot f₁ θ)) :
    Function.Injective
      (homologyMap (sameLevel A₀₁ (fun v => A₀₂ v - A₁₂ θ) (slot f₁ θ)) hcomm) := by
  set B₂ : G₀₂ → Γ := fun v => A₀₂ v - A₁₂ θ with hB₂
  set B₃ : G₀₃ → Γ := fun v => A₀₃ v - A₁₂ θ - A₂₃ θ' with hB₃
  have hB₃' : (fun v => A₀₃ v - A₁₃ θ'') = B₃ := funext fun v => by
    show A₀₃ v - _ = A₀₃ v - _ - _
    rw [hlev, sub_add_eq_sub_sub]
  rw [hB₃'] at hsmall
  let H₁ : (G₀₁ →₀ ZMod 2) →ₗ[ZMod 2] (G₀₃ →₀ ZMod 2) :=
    H ∘ₗ (TensorProduct.mk (ZMod 2) ((G₀₁ →₀ ZMod 2) ⊗[ZMod 2] (G₁₂ →₀ ZMod 2))
      (G₂₃ →₀ ZMod 2)).flip (Finsupp.single θ' 1) ∘ₗ
        (TensorProduct.mk (ZMod 2) (G₀₁ →₀ ZMod 2) (G₁₂ →₀ ZMod 2)).flip (Finsupp.single θ 1)
  have hgf : slot f₂ θ' ∘ₗ slot f₁ θ - slot f₃ θ'' = d₀₃ ∘ₗ H₁ + H₁ ∘ₗ d₀₁ := by
    refine LinearMap.ext fun v => ?_
    have h := LinearMap.congr_fun hH ((v ⊗ₜ Finsupp.single θ 1) ⊗ₜ Finsupp.single θ' 1)
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.add_apply,
      LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, LinearEquiv.coe_coe,
      TensorProduct.assoc_tmul, hθ, hθ', hprod, TensorProduct.tmul_zero, add_zero] at h
    exact h
  have l₁ : ∀ x, ∀ v ∈ (slot f₁ θ (Finsupp.single x 1)).support, B₂ v ≤ A₀₁ x :=
    slot_level_le hl₁ θ
  have l₂ : ∀ x, ∀ v ∈ (slot f₂ θ' (Finsupp.single x 1)).support, B₃ v ≤ B₂ x := by
    intro x v hv
    show A₀₃ v - _ - _ ≤ A₀₂ x - _
    rw [sub_right_comm]
    exact sub_le_sub_right (slot_level_le hl₂ θ' x v hv) _
  have l₁₃ : ∀ x, ∀ v ∈ (H₁ (Finsupp.single x 1)).support, B₃ v ≤ A₀₁ x := by
    intro x v hv
    show A₀₃ v - _ - _ ≤ A₀₁ x
    rw [sub_le_iff_le_add, sub_le_iff_le_add, add_right_comm]
    exact hlH x θ θ' v hv
  have e₂ : ∀ x, ∀ y ∈ (d₀₂ (Finsupp.single x 1)).support, B₂ y ≤ B₂ x :=
    fun x y hy => sub_le_sub_right (hd₂ x y hy) _
  have e₃ : ∀ x, ∀ y ∈ (d₀₃ (Finsupp.single x 1)).support, B₃ y ≤ B₃ x :=
    fun x y hy => sub_le_sub_right (sub_le_sub_right (hd₃ x y hy) _) _
  set p := sameLevel A₀₁ B₃ (slot f₃ θ'')
  set g := sameLevel B₂ B₃ (slot f₂ θ')
  set k := sameLevel A₀₁ B₃ H₁
  have hkey : g ∘ₗ sameLevel A₀₁ B₂ (slot f₁ θ) - p =
      sameLevel B₃ B₃ d₀₃ ∘ₗ k + k ∘ₗ sameLevel A₀₁ A₀₁ d₀₁ := by
    rw [← sameLevel_comp l₁ l₂, ← sameLevel_comp l₁₃ e₃, ← sameLevel_comp hd₁ l₁₃]
    show sameLevel A₀₁ B₃ _ - sameLevel A₀₁ B₃ _ = sameLevel A₀₁ B₃ _ + sameLevel A₀₁ B₃ _
    rw [sameLevel, sameLevel, sameLevel, sameLevel, ← projEntries_sub, ← projEntries_add, hgf]
  have hg : g ∘ₗ sameLevel B₂ B₂ d₀₂ = sameLevel B₃ B₃ d₀₃ ∘ₗ g := by
    rw [← sameLevel_comp e₂ l₂, slot_comm hf₂ hθ', sameLevel_comp l₂ e₃]
  rw [injective_iff_map_eq_zero]
  intro a ha
  obtain ⟨⟨c, hc⟩, rfl⟩ := homologyMk_surjective _ a
  rw [homologyMap_homologyMk, homologyMk_eq_zero_iff] at ha
  obtain ⟨e, he⟩ := ha
  rw [homologyMk_eq_zero_iff]
  have hc0 : sameLevel A₀₁ A₀₁ d₀₁ c = 0 := LinearMap.mem_ker.1 hc
  have h1 := LinearMap.congr_fun hkey c
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.add_apply, hc0, map_zero,
    add_zero] at h1
  have h2 : g (sameLevel B₂ B₂ d₀₂ e) = sameLevel B₃ B₃ d₀₃ (g e) :=
    LinearMap.congr_fun hg e
  have h3 : p c = sameLevel B₃ B₃ d₀₃ (g e - k c) := by
    rw [map_sub, ← h2, he, ← h1, sub_sub_cancel]
  -- the bijection commutes with the differentials
  have hp : p ∘ₗ sameLevel A₀₁ A₀₁ d₀₁ = sameLevel B₃ B₃ d₀₃ ∘ₗ p := by
    have l₃ : ∀ x, ∀ v ∈ (slot f₃ θ'' (Finsupp.single x 1)).support, B₃ v ≤ A₀₁ x :=
      fun x v hv => by rw [← hB₃']; exact hl₃ x v hv
    rw [← sameLevel_comp hd₁ l₃, hf₃, sameLevel_comp l₃ e₃]
  obtain ⟨b, hb⟩ := hsmall.2 (g e - k c)
  refine ⟨b, hsmall.1 ?_⟩
  show p (sameLevel A₀₁ A₀₁ d₀₁ b) = p c
  rw [h3, ← hb]
  exact LinearMap.congr_fun hp b

end FloerAnalysis.HS
