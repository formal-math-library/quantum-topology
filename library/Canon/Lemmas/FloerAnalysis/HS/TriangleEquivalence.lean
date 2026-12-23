/-
The triangle map of a handleslide is a filtered equivalence, from the maps of a quadruple.
-/
import Canon.Lemmas.FloerAnalysis.HS.LevelTransfer
import Canon.Lemmas.FloerAnalysis.HS.TriangleInjective

/-!
# The equivalence of a handleslide from the maps of a quadruple

The complexes of the six pairs of a quadruple of families carry rational levels, the complexes
that are to be compared also integer ones with the same differences.  From the chain map and
associativity equations, cycles `θ`, `θ'`, `θ''` and the small map at `θ''` follows first an
inequality of the dimensions of associated graded homology and, with the opposite inequality
(that of the reverse slide), the equivalence (HD, proof of Theorem 9.5).

## Main results

* `FloerAnalysis.HS.QuadrupleMaps`: the equations that enter.
* `FloerAnalysis.HS.QuadrupleMaps.finrank_le`: the inequality.
* `FloerAnalysis.HS.QuadrupleMaps.areFilteredHomotopyEquivalent`: the equivalence.
-/

noncomputable section

open scoped TensorProduct

namespace FloerAnalysis.HS

open HeegaardFloer

variable {G₀₁ G₀₂ G₀₃ G₁₂ G₁₃ G₂₃ : Type*}

/-- The equations between the maps of a quadruple with fixed cycles that prove invariance under a
handleslide: two filtered chain maps `f₁`, `f₂`, associative up to the filtered homotopy `H`
with `f₃` and `f₄`, where `f₄ (θ ⊗ θ') = θ''` and `f₃ (· ⊗ θ'')` is bijective on the associated
graded. -/
structure QuadrupleMaps
    (d₀₁ : (G₀₁ →₀ ZMod 2) →ₗ[ZMod 2] (G₀₁ →₀ ZMod 2))
    (d₀₂ : (G₀₂ →₀ ZMod 2) →ₗ[ZMod 2] (G₀₂ →₀ ZMod 2))
    (d₀₃ : (G₀₃ →₀ ZMod 2) →ₗ[ZMod 2] (G₀₃ →₀ ZMod 2))
    (A₀₁ : G₀₁ → ℚ) (A₀₂ : G₀₂ → ℚ) (A₀₃ : G₀₃ → ℚ) (A₁₂ : G₁₂ → ℚ) (A₁₃ : G₁₃ → ℚ)
    (A₂₃ : G₂₃ → ℚ)
    (f₁ : (G₀₁ →₀ ZMod 2) ⊗[ZMod 2] (G₁₂ →₀ ZMod 2) →ₗ[ZMod 2] (G₀₂ →₀ ZMod 2))
    (θ : G₁₂) : Prop where
  /-- The differentials do not raise the levels. -/
  level_le₀₁ : ∀ x, ∀ y ∈ (d₀₁ (Finsupp.single x 1)).support, A₀₁ y ≤ A₀₁ x
  /-- The differentials do not raise the levels. -/
  level_le₀₂ : ∀ x, ∀ y ∈ (d₀₂ (Finsupp.single x 1)).support, A₀₂ y ≤ A₀₂ x
  /-- The differentials do not raise the levels. -/
  level_le₀₃ : ∀ x, ∀ y ∈ (d₀₃ (Finsupp.single x 1)).support, A₀₃ y ≤ A₀₃ x
  /-- The first map commutes with the differentials when `θ` is put in its second argument. -/
  comm₁ : slot f₁ θ ∘ₗ d₀₁ = d₀₂ ∘ₗ slot f₁ θ
  /-- The first map does not raise the level. -/
  map_level_le₁ : ∀ x y, ∀ v ∈ (f₁ (Finsupp.single x 1 ⊗ₜ Finsupp.single y 1)).support,
    A₀₂ v ≤ A₀₁ x + A₁₂ y
  /-- The other maps, the cycles and the homotopy of associativity. -/
  assoc : ∃ (d₁₂ : (G₁₂ →₀ ZMod 2) →ₗ[ZMod 2] (G₁₂ →₀ ZMod 2))
    (d₂₃ : (G₂₃ →₀ ZMod 2) →ₗ[ZMod 2] (G₂₃ →₀ ZMod 2))
    (f₂ : (G₀₂ →₀ ZMod 2) ⊗[ZMod 2] (G₂₃ →₀ ZMod 2) →ₗ[ZMod 2] (G₀₃ →₀ ZMod 2))
    (f₃ : (G₀₁ →₀ ZMod 2) ⊗[ZMod 2] (G₁₃ →₀ ZMod 2) →ₗ[ZMod 2] (G₀₃ →₀ ZMod 2))
    (f₄ : (G₁₂ →₀ ZMod 2) ⊗[ZMod 2] (G₂₃ →₀ ZMod 2) →ₗ[ZMod 2] (G₁₃ →₀ ZMod 2))
    (H : ((G₀₁ →₀ ZMod 2) ⊗[ZMod 2] (G₁₂ →₀ ZMod 2)) ⊗[ZMod 2] (G₂₃ →₀ ZMod 2) →ₗ[ZMod 2]
      (G₀₃ →₀ ZMod 2)) (θ' : G₂₃) (θ'' : G₁₃),
    (d₀₃ ∘ₗ f₂ = f₂ ∘ₗ (d₀₂.rTensor (G₂₃ →₀ ZMod 2) + d₂₃.lTensor (G₀₂ →₀ ZMod 2))) ∧
    (∀ x y, ∀ v ∈ (f₂ (Finsupp.single x 1 ⊗ₜ Finsupp.single y 1)).support,
      A₀₃ v ≤ A₀₂ x + A₂₃ y) ∧
    (f₂ ∘ₗ f₁.rTensor (G₂₃ →₀ ZMod 2) -
        (f₃ ∘ₗ f₄.lTensor (G₀₁ →₀ ZMod 2)) ∘ₗ (TensorProduct.assoc (ZMod 2) _ _ _).toLinearMap =
      d₀₃ ∘ₗ H + H ∘ₗ ((d₀₁.rTensor (G₁₂ →₀ ZMod 2) +
        d₁₂.lTensor (G₀₁ →₀ ZMod 2)).rTensor (G₂₃ →₀ ZMod 2) +
          d₂₃.lTensor ((G₀₁ →₀ ZMod 2) ⊗[ZMod 2] (G₁₂ →₀ ZMod 2)))) ∧
    (∀ x y t, ∀ v ∈ (H ((Finsupp.single x 1 ⊗ₜ Finsupp.single y 1) ⊗ₜ
      Finsupp.single t 1)).support, A₀₃ v ≤ A₀₁ x + A₁₂ y + A₂₃ t) ∧
    d₁₂ (Finsupp.single θ 1) = 0 ∧ d₂₃ (Finsupp.single θ' 1) = 0 ∧
    f₄ (Finsupp.single θ 1 ⊗ₜ Finsupp.single θ' 1) = Finsupp.single θ'' 1 ∧
    A₁₃ θ'' = A₁₂ θ + A₂₃ θ' ∧
    slot f₃ θ'' ∘ₗ d₀₁ = d₀₃ ∘ₗ slot f₃ θ'' ∧
    (∀ x, ∀ v ∈ (slot f₃ θ'' (Finsupp.single x 1)).support, A₀₃ v - A₁₃ θ'' ≤ A₀₁ x) ∧
    Function.Bijective (sameLevel A₀₁ (fun v => A₀₃ v - A₁₃ θ'') (slot f₃ θ''))

namespace QuadrupleMaps

variable {d₀₁ : (G₀₁ →₀ ZMod 2) →ₗ[ZMod 2] (G₀₁ →₀ ZMod 2)}
  {d₀₂ : (G₀₂ →₀ ZMod 2) →ₗ[ZMod 2] (G₀₂ →₀ ZMod 2)}
  {d₀₃ : (G₀₃ →₀ ZMod 2) →ₗ[ZMod 2] (G₀₃ →₀ ZMod 2)}
  {A₀₁ : G₀₁ → ℚ} {A₀₂ : G₀₂ → ℚ} {A₀₃ : G₀₃ → ℚ} {A₁₂ : G₁₂ → ℚ} {A₁₃ : G₁₃ → ℚ}
  {A₂₃ : G₂₃ → ℚ}
  {f₁ : (G₀₁ →₀ ZMod 2) ⊗[ZMod 2] (G₁₂ →₀ ZMod 2) →ₗ[ZMod 2] (G₀₂ →₀ ZMod 2)} {θ : G₁₂}

/-- The first map with `θ` in its second argument commutes with the graded differentials. -/
theorem graded_comm (h : QuadrupleMaps d₀₁ d₀₂ d₀₃ A₀₁ A₀₂ A₀₃ A₁₂ A₁₃ A₂₃ f₁ θ) :
    sameLevel A₀₁ (fun v => A₀₂ v - A₁₂ θ) (slot f₁ θ) ∘ₗ sameLevel A₀₁ A₀₁ d₀₁ =
      sameLevel (fun v => A₀₂ v - A₁₂ θ) (fun v => A₀₂ v - A₁₂ θ) d₀₂ ∘ₗ
        sameLevel A₀₁ (fun v => A₀₂ v - A₁₂ θ) (slot f₁ θ) := by
  rw [← sameLevel_comp h.level_le₀₁ (slot_level_le h.map_level_le₁ θ), h.comm₁,
    sameLevel_comp (slot_level_le h.map_level_le₁ θ)
      fun x y hy => sub_le_sub_right (h.level_le₀₂ x y hy) _]

/-- It is injective on associated graded homology. -/
theorem injective (h : QuadrupleMaps d₀₁ d₀₂ d₀₃ A₀₁ A₀₂ A₀₃ A₁₂ A₁₃ A₂₃ f₁ θ) :
    Function.Injective (homologyMap (sameLevel A₀₁ (fun v => A₀₂ v - A₁₂ θ) (slot f₁ θ))
      h.graded_comm) := by
  obtain ⟨d₁₂, d₂₃, f₂, f₃, f₄, H, θ', θ'', hf₂, hl₂, hH, hlH, hθ, hθ', hprod, hlev, hf₃, hl₃,
    hsmall⟩ := h.assoc
  exact injective_sameLevel_slot h.level_le₀₁ h.level_le₀₂ h.level_le₀₃ h.map_level_le₁ hf₂ hl₂
    hH hlH hθ hθ' hprod hlev hf₃ hl₃ hsmall _

variable {deg : G₀₁ → G₀₁ → ℤ → Prop} {deg' : G₀₂ → G₀₂ → ℤ → Prop} {B : G₀₁ → ℤ} {B' : G₀₂ → ℤ}

/-- The dimension of associated graded homology does not grow from the target to the source. -/
theorem finrank_le [Finite G₀₂]
    (h : QuadrupleMaps d₀₁ d₀₂ d₀₃ A₀₁ A₀₂ A₀₃ A₁₂ A₁₃ A₂₃ f₁ θ)
    (hB : ∀ x, ∀ y ∈ (d₀₁ (Finsupp.single x 1)).support,
      ((B x - B y : ℤ) : ℚ) = A₀₁ x - A₀₁ y)
    (hB' : ∀ x, ∀ y ∈ (d₀₂ (Finsupp.single x 1)).support,
      ((B' x - B' y : ℤ) : ℚ) = A₀₂ x - A₀₂ y) :
    Module.finrank (ZMod 2) (differentialHomology (sameLevel B B d₀₁)) ≤
      Module.finrank (ZMod 2) (differentialHomology (sameLevel B' B' d₀₂)) := by
  rw [sameLevel_eq_of_difference hB,
    sameLevel_eq_of_difference (L := fun v => A₀₂ v - A₁₂ θ) (L' := fun v => A₀₂ v - A₁₂ θ)
      (fun x y hy => by rw [hB' x y hy, sub_sub_sub_cancel_right])]
  have := finite_differentialHomology
    (sameLevel (fun v => A₀₂ v - A₁₂ θ) (fun v => A₀₂ v - A₁₂ θ) d₀₂)
  exact LinearMap.finrank_le_finrank_of_injective h.injective

/-- **The equivalence.**  With the opposite inequality of dimensions the first map is a filtered
homotopy equivalence for integer levels that differ as the rational ones do along the differentials
and along its pairs. -/
theorem areFilteredHomotopyEquivalent [Finite G₀₁] [Finite G₀₂]
    (h : QuadrupleMaps d₀₁ d₀₂ d₀₃ A₀₁ A₀₂ A₀₃ A₁₂ A₁₃ A₂₃ f₁ θ)
    (hC : IsRelativelyGradedComplex d₀₁ deg B) (hC' : IsRelativelyGradedComplex d₀₂ deg' B')
    (hB : ∀ x, ∀ y ∈ (d₀₁ (Finsupp.single x 1)).support,
      ((B x - B y : ℤ) : ℚ) = A₀₁ x - A₀₁ y)
    (hB' : ∀ x, ∀ y ∈ (d₀₂ (Finsupp.single x 1)).support,
      ((B' x - B' y : ℤ) : ℚ) = A₀₂ x - A₀₂ y)
    {R : G₀₁ → G₀₂ → Prop}
    (hR : ∀ x, ∀ x' ∈ (f₁ (Finsupp.single x 1 ⊗ₜ Finsupp.single θ 1)).support, R x x')
    (hdeg : ∀ x x' y y' m, R x x' → R y y' → (deg x y m ↔ deg' x' y' m))
    (hlev : ∀ x x', R x x' → ((B x - B' x' : ℤ) : ℚ) = A₀₁ x + A₁₂ θ - A₀₂ x')
    (hdim : Module.finrank (ZMod 2) (differentialHomology (sameLevel B' B' d₀₂)) ≤
      Module.finrank (ZMod 2) (differentialHomology (sameLevel B B d₀₁))) :
    AreFilteredHomotopyEquivalent d₀₁ deg B d₀₂ deg' B' := by
  have eL : ∀ x, ∀ y ∈ (d₀₂ (Finsupp.single x 1)).support,
      ((B' x - B' y : ℤ) : ℚ) = (A₀₂ x - A₁₂ θ) - (A₀₂ y - A₁₂ θ) := fun x y hy => by
    rw [hB' x y hy, sub_sub_sub_cancel_right]
  rw [sameLevel_eq_of_difference eL, sameLevel_eq_of_difference hB] at hdim
  exact areFilteredHomotopyEquivalent_of_rationalLevels (f := slot f₁ θ) hC hC' hB eL h.comm₁ hR
    (slot_level_le h.map_level_le₁ θ)
    (fun x x' hx => by rw [hlev x x' hx]; ring) hdeg h.graded_comm h.injective hdim

end QuadrupleMaps

end FloerAnalysis.HS
