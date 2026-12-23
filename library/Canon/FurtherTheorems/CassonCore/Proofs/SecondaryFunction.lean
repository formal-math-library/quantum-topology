/-
The secondary function of a closed surface.
-/
import Canon.FurtherTheorems.CassonCore.Proofs.GenusFunction

/-!
# The secondary function of a closed surface

The tensors of the automorphisms of a marked closed surface give a crossed homomorphism of its
mapping class group with values in `Λ³H_ℚ`.  In an invariant form its pairing is a multiple of the
form of the word model, so the function of the word model gives a rational function on the mapping
class group whose coboundary is this pairing plus three times Meyer's signature.

## Main results

* `FurtherTheorems.CassonCore.exists_crossedHom`: the crossed homomorphism.
* `FurtherTheorems.CassonCore.exists_secondary`: the function.
-/

open Matrix Function AlgebraicTopology
open CategoryTheory hiding Aut
open scoped Manifold ContDiff TensorProduct

noncomputable section

namespace FurtherTheorems.CassonCore

open Surface.Johnson (wordStabilizer)
open FiniteTypeFoundations.MoritaCore
open FiniteTypeFoundations.JohnsonKernel (Realises)
open FiniteTypeFoundations (toRationalExterior rationalTripleModule)

variable {g : ℕ}

section Triple

variable {A : Type*} [AddCommGroup A] [Module ℤ A] {c : FreeGroup (Fin g ⊕ Fin g) → A}

/-- The rational triple product of the surviving part of the tensor of an automorphism. -/
def tripleValue (c : FreeGroup (Fin g ⊕ Fin g) → A) (α : wordStabilizer g) :
    ⋀[ℚ]^3 (ℚ ⊗[ℤ] A) :=
  toRationalExterior 3 A
    (tensorWedge (fun a => c (FreeGroup.of a)) (primitive (tensor (α : Aut g))))

/-- **The triple products form a crossed homomorphism.** -/
theorem tripleValue_mul (hc : ∀ x y, c (x * y) = c x + c y) {α : wordStabilizer g} {f : A →ₗ[ℤ] A}
    (hf : ∀ z, f (c z) = c ((α : Aut g) z)) (β : wordStabilizer g) :
    tripleValue c (α * β) =
      tripleValue c α + exteriorPower.map 3 (f.baseChange ℚ) (tripleValue c β) := by
  have h : ∀ s, f (c (FreeGroup.of s)) =
      ∑ r, classMatrix (α : Aut g) r s • c (FreeGroup.of r) := fun s =>
    (hf _).trans (eq_sum_of_additive c hc _)
  rw [tripleValue, tensor_mul, primitive_add, primitive_act, tensorWedge_add, map_add,
    tensorWedge_act _ _ h, toRationalExterior_map]
  rfl

/-- The triple product of an automorphism that is inner on the closed surface vanishes. -/
theorem tripleValue_of_realises (c : FreeGroup (Fin g ⊕ Fin g) → A) {κ : wordStabilizer g}
    {w : FreeGroup (Fin g ⊕ Fin g)} (hκ : Realises κ w) : tripleValue c κ = 0 := by
  have h := congrArg (toRationalExterior 3 A)
    (tensorWedge_alternate (fun a => c (FreeGroup.of a)) (primitive (tensor (κ : Aut g))))
  rw [alternate_primitive_of_realises hκ, toRationalExterior_zsmul,
    show tensorWedge (fun a => c (FreeGroup.of a)) 0 = 0 by simp [tensorWedge], map_zero] at h
  exact (smul_eq_zero.1 h.symm).resolve_left (by norm_num)

/-- The invariant form on the triple products is the form of the closed surface. -/
theorem detForm_tripleValue {Q : LinearMap.BilinForm ℤ A}
    (hQ : ∀ x y, Q (c x) (c y) = omega (cl x) (cl y)) (α β : wordStabilizer g) :
    3 * detForm (Q.baseChange ℚ) (tripleValue c α) (tripleValue c β) =
      2 * (2 * g - 2) * genusForm (tensor (α : Aut g)) (tensor (β : Aut g)) := by
  have h := detForm_primitive (fun a => c (FreeGroup.of a)) (Q := Q) (c := 1) (fun r s => by
    rw [hQ, cl_of, cl_of, one_mul, omega_eq_dotProduct]
    simp) (tensor (α : Aut g)) (tensor_swap (β : Aut g))
  rw [tripleValue, tripleValue, detForm_toRationalExterior]
  have h' := congrArg (fun z : ℤ => (z : ℚ)) h
  push_cast at h'
  linarith

/-- The rational form is invariant under the maps that preserve the integral one. -/
theorem baseChange_map {Q : LinearMap.BilinForm ℤ A} {f : A →ₗ[ℤ] A}
    (hf : ∀ u v, Q (f u) (f v) = Q u v) (x y : ℚ ⊗[ℤ] A) :
    Q.baseChange ℚ (f.baseChange ℚ x) (f.baseChange ℚ y) = Q.baseChange ℚ x y := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x x' h h' => simp [h, h']
  | tmul a u =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y y' h h' => rw [map_add, map_add, map_add, h, h']
    | tmul b v => simp [hf]

end Triple

section Closed

variable {S : Type} [TopologicalSpace S] {x₀ : S}

/-- The class in the homology of the loop of a word in a marking. -/
def wordClass (η : FreeGroup (Fin g ⊕ Fin g) →* FundamentalGroup S x₀)
    (z : FreeGroup (Fin g ⊕ Fin g)) : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S)) :=
  Hurewicz.loopClass (ULift.moduleEquiv (R := ℤ) (M := ℤ)) x₀ (Additive.ofMul (η z))

variable {η : FreeGroup (Fin g ⊕ Fin g) →* FundamentalGroup S x₀}

/-- The class is additive. -/
theorem wordClass_mul (x y : FreeGroup (Fin g ⊕ Fin g)) :
    wordClass η (x * y) = wordClass η x + wordClass η y := by
  rw [wordClass, map_mul, ofMul_mul, map_add, wordClass, wordClass]

/-- In a marking every class is that of a word. -/
theorem wordClass_surjective [PathConnectedSpace S] (hη : Surjective η) :
    Surjective (wordClass η) := fun y => by
  obtain ⟨q, hq⟩ := Hurewicz.loopClass_surjective (ULift.moduleEquiv (R := ℤ) (M := ℤ)) x₀ y
  obtain ⟨z, hz⟩ := hη q.toMul
  exact ⟨z, by rw [wordClass, hz]; exact hq⟩

variable [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
  {o : Manifold.Orientation (𝓡 2) S}

/-- **The crossed homomorphism of the closed surface**: the surviving parts of the tensors descend
to the mapping class group. -/
theorem exists_crossedHom {Φ : wordStabilizer g →* Surface.Mod o (∅ : Set S)} (hΦ : Surjective Φ)
    (hind : ∀ α : wordStabilizer g, ∃ f : Surface.diffeoGroup o (∅ : Set S),
      Φ α = QuotientGroup.mk f ∧ (f : S ≃ₜ S).Induces η (α : Aut g))
    (hker : ∀ α, Φ α = 1 ↔ ∃ w, Realises α w) :
    ∃ k : groupCohomology.cocycles₁ (rationalTripleModule o),
      ∀ α, k (Φ α) = tripleValue (wordClass η) α := by
  have hmul : ∀ α β, tripleValue (wordClass η) (α * β) = tripleValue (wordClass η) α +
      (rationalTripleModule o).ρ (Φ α) (tripleValue (wordClass η) β) := fun α β =>
    tripleValue_mul wordClass_mul (homologyAction_loopClass hind α) β
  have hwd : ∀ α β, Φ α = Φ β → tripleValue (wordClass η) α = tripleValue (wordClass η) β := by
    intro α β h
    obtain ⟨w, hw⟩ := (hker (α⁻¹ * β)).1 (by rw [map_mul, map_inv, h, inv_mul_cancel])
    have h' := hmul α (α⁻¹ * β)
    rw [mul_inv_cancel_left, tripleValue_of_realises _ hw, map_zero, add_zero] at h'
    exact h'.symm
  let s := surjInv hΦ
  have hs : ∀ φ, Φ (s φ) = φ := surjInv_eq hΦ
  refine ⟨⟨fun φ => tripleValue (wordClass η) (s φ),
    (groupCohomology.mem_cocycles₁_iff _).2 fun φ ψ => ?_⟩, fun α => hwd _ _ (hs _)⟩
  rw [hwd (s (φ * ψ)) (s φ * s ψ) (by rw [map_mul, hs, hs, hs]), hmul, hs, add_comm]

/-- **The secondary function of a closed surface.**  On a closed surface of genus at least two there
are a crossed homomorphism with values in `Λ³H_ℚ`, an invariant form and a rational function on the
mapping class group whose coboundary is the pairing of the crossed homomorphism plus three times
Meyer's signature. -/
theorem exists_secondary (hg : 2 ≤ g) (hS : Surface.IsOfType S g 0 0)
    {b : Module.Basis (Fin g ⊕ Fin g) ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S))} (hb : Surface.IsSymplecticBasis o b) :
    ∃ (k : groupCohomology.cocycles₁ (rationalTripleModule o))
      (B : LinearMap.BilinForm ℚ (rationalTripleModule o)) (D : Surface.Mod o (∅ : Set S) → ℚ),
      (∀ φ u v, B ((rationalTripleModule o).ρ φ u) ((rationalTripleModule o).ρ φ v) = B u v) ∧
      ∀ φ ψ, D φ + D ψ - D (φ * ψ) = B (k φ⁻¹) (k ψ) +
        3 * (Surface.HomeoMod.homologySignature o b
          (Surface.Mod.toHomeoMod o ∅ φ, Surface.Mod.toHomeoMod o ∅ ψ) : ℚ) := by
  have := hS.t2Space
  have := hS.connectedSpace
  have := hS.pathConnectedSpace
  obtain ⟨η, Φ, hη, -, hΦ, hind, hker, -⟩ := exists_marking o hg hS (Classical.arbitrary S)
  obtain ⟨c, -, hsig, -⟩ := exists_homologySignature_eq (by omega) hη hind hb
  obtain ⟨L, hL'⟩ := exists_classEquiv hη b
  have hL : ∀ z, L (wordClass η z) = cl z := hL'
  obtain ⟨k, hk⟩ := exists_crossedHom hΦ hind hker
  obtain ⟨f, hf, hfκ⟩ := exists_genus_fun hg
  let Q := omega.compl₁₂ L.toLinearMap L.toLinearMap
  have hinv : ∀ α u v, Q (Surface.HomeoMod.homologyAction o (Surface.Mod.toHomeoMod o ∅ (Φ α)) u)
      (Surface.HomeoMod.homologyAction o (Surface.Mod.toHomeoMod o ∅ (Φ α)) v) = Q u v := by
    intro α u v
    obtain ⟨x, rfl⟩ := wordClass_surjective hη u
    obtain ⟨y, rfl⟩ := wordClass_surjective hη v
    have h : ∀ z, L (Surface.HomeoMod.homologyAction o (Surface.Mod.toHomeoMod o ∅ (Φ α))
        (wordClass η z)) = classMatrix (α : Aut g) *ᵥ L (wordClass η z) := fun z => by
      rw [hL, ← cl_apply, ← hL]
      exact congrArg L (homologyAction_loopClass hind α z)
    simp only [Q, LinearMap.compl₁₂_apply, LinearEquiv.coe_coe, h, omega_mulVec]
  have hwd : ∀ α β, Φ α = Φ β → f α = f β := fun α β h => by
    obtain ⟨w, hw⟩ := (hker (α⁻¹ * β)).1 (by rw [map_mul, map_inv, h, inv_mul_cancel])
    rw [← hfκ _ w hw α, mul_inv_cancel_left]
  have hg' : (2 * g - 2 : ℚ) ≠ 0 := by
    have : (2 : ℚ) ≤ g := by exact_mod_cast hg
    linarith
  let s := surjInv hΦ
  have hs : ∀ φ, Φ (s φ) = φ := surjInv_eq hΦ
  let e : ℚ := -c / (36 * (2 * g + 1))
  refine ⟨k, (3 * e / (2 * (2 * g - 2))) • detForm (LinearMap.BilinForm.baseChange ℚ Q),
    fun φ => e * f (s φ),
    fun φ u v => ?_, fun φ ψ => ?_⟩
  · obtain ⟨α, rfl⟩ := hΦ φ
    exact congrArg (_ * ·) (detForm_map (baseChange_map (hinv α)) u v)
  · obtain ⟨α, rfl⟩ := hΦ φ
    obtain ⟨β, rfl⟩ := hΦ ψ
    have h1 := hf α β
    have h2 := detForm_tripleValue (c := wordClass η) (Q := Q) (fun x y => by
      simp only [Q, LinearMap.compl₁₂_apply, LinearEquiv.coe_coe, hL]) α⁻¹ β
    have h3 : e * f (s (Φ α)) + e * f (s (Φ β)) - e * f (s (Φ α * Φ β)) =
        e * (f α + f β - f (α * β)) := by
      rw [hwd (s (Φ α)) α (hs _), hwd (s (Φ β)) β (hs _),
        hwd (s (Φ α * Φ β)) (α * β) (by rw [hs, map_mul])]
      ring
    have h4 : detForm (LinearMap.BilinForm.baseChange ℚ Q) (k (Φ α)⁻¹) (k (Φ β)) =
        detForm (LinearMap.BilinForm.baseChange ℚ Q) (tripleValue (wordClass η) α⁻¹)
          (tripleValue (wordClass η) β) :=
      congrArg₂ (fun u v => detForm (LinearMap.BilinForm.baseChange ℚ Q) u v)
        ((congrArg k (map_inv Φ α)).symm.trans (hk α⁻¹)) (hk β)
    refine h3.trans ?_
    show _ = (3 * e / (2 * (2 * g - 2))) * detForm (LinearMap.BilinForm.baseChange ℚ Q) (k (Φ α)⁻¹)
        (k (Φ β)) + _
    rw [h1, h4, hsig, ← Subgroup.coe_inv]
    have h5 : 3 * e / (2 * (2 * g - 2)) * detForm (LinearMap.BilinForm.baseChange ℚ Q)
        (tripleValue (wordClass η) α⁻¹) (tripleValue (wordClass η) β) =
        e * genusForm (tensor ((α⁻¹ : wordStabilizer g) : Aut g)) (tensor (β : Aut g)) := by
      rw [div_mul_eq_mul_div, div_eq_iff (mul_ne_zero two_ne_zero hg')]
      linear_combination e * h2
    have h6 : e * (108 * (2 * g + 1)) = -(3 * c) := by
      have : (2 * g + 1 : ℚ) ≠ 0 := by positivity
      simp only [e]
      field_simp
      ring
    rw [h5]
    push_cast
    linear_combination -(sigma α β : ℚ) * h6

end Closed

end FurtherTheorems.CassonCore
