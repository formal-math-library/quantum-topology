/-
Deformed incidence loci on products of deformed diagrams.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Dots.DeformedDiagram
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Dots.DeformedLocus
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Charts.LocusPoints
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.SubquotientCyclic

/-!
# Deformed incidence loci on products of deformed diagrams

Let a relation between families be kept by base change and by the scalings of the torus and depend
only on the members up to the lengths. The functions vanishing at its pairs of deformed chains form
ideals on the products of opens of two deformed diagrams which restriction keeps and which contain
the weight components of their elements: the deformed locus is an equivariant closed subscheme.

## Main definitions and results

* `CautisKamnitzer.IsEquivariantRelation`
* `CautisKamnitzer.deformedFamilyIdeal`: the ideals.
* `CautisKamnitzer.res_mem_deformedFamilyIdeal`, `CautisKamnitzer.hasComponents_deformedFamilyIdeal`
-/

noncomputable section

open DualNumber TrivSqZeroExt LaurentPolynomial LaurentCoaction AlgebraicGeometry GradedRingDiagram
  Submodule Algebra.TensorProduct

open scoped TensorProduct

namespace CautisKamnitzer

open Chain

variable {N a b : ℕ}

/-- The relation is kept by base change and scalings and sees only the members up to the lengths. -/
structure IsEquivariantRelation (a b : ℕ) (Rel : DeformedRelation (Fin 2 × Fin N)) : Prop where
  map : ∀ (A B : Type) [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B] (f : A →ₐ[ℂ] B)
    (e : A) (M L : ℕ → Submodule A (Fin 2 × Fin N → A)), Rel A e M L →
      Rel B (f e) (fun k => coordMap f.toRingHom (M k)) fun k => coordMap f.toRingHom (L k)
  scale : ∀ (A : Type) [CommRing A] [Algebra ℂ A] (u : Fin 2 × Fin N → Aˣ) (x : Aˣ),
    IsShiftCompatible u x → ∀ (e : A) (M L : ℕ → Submodule A (Fin 2 × Fin N → A)), Rel A e M L →
      Rel A ((x : A) * e) (fun k => (M k).map (scaleEquiv u).toLinearMap)
        fun k => (L k).map (scaleEquiv u).toLinearMap
  congr : ∀ (A : Type) [CommRing A] [Algebra ℂ A] (e : A)
    (M M' L L' : ℕ → Submodule A (Fin 2 × Fin N → A)), (∀ k ≤ a, M k = M' k) →
      (∀ k ≤ b, L k = L' k) → Rel A e M L → Rel A e M' L'

variable (ha : a < N) (hb : b < N) (c : Fin a → ℂ) (c' : Fin b → ℂ)

/-- **The ideal of the pairs of related deformed chains** on a product of two opens. -/
abbrev deformedFamilyIdeal (Rel : DeformedRelation (Fin 2 × Fin N)) (U : ChartSet a × ChartSet b) :
    Ideal ((chartOverlap ha.le U.1)[ε] ⊗[ℂ] (chartOverlap hb.le U.2)[ε]) :=
  deformedLocusIdeal Rel (chartDeformedChain ha c U.1) (chartDeformedChain hb c' U.2)

variable {Rel : DeformedRelation (Fin 2 × Fin N)} {R R' R₂ R₂' : Type} [CommRing R] [Algebra ℂ R]
  [CommRing R'] [Algebra ℂ R'] [CommRing R₂] [Algebra ℂ R₂] [CommRing R₂'] [Algebra ℂ R₂']

/-- Maps of the factors that keep parameters and members carry one ideal into the other. -/
theorem map_mem_deformedLocusIdeal (hRel : IsEquivariantRelation a b Rel)
    {M : ℕ → Submodule R[ε] (Fin 2 × Fin N → R[ε])}
    {L : ℕ → Submodule R'[ε] (Fin 2 × Fin N → R'[ε])}
    {M₂ : ℕ → Submodule R₂[ε] (Fin 2 × Fin N → R₂[ε])}
    {L₂ : ℕ → Submodule R₂'[ε] (Fin 2 × Fin N → R₂'[ε])}
    {f : R[ε] →ₐ[ℂ] R₂[ε]} {g : R'[ε] →ₐ[ℂ] R₂'[ε]} (hfε : f ε = ε) (hgε : g ε = ε)
    (hf : ∀ k ≤ a, coordMap f.toRingHom (M k) = M₂ k)
    (hg : ∀ k ≤ b, coordMap g.toRingHom (L k) = L₂ k) {x : R[ε] ⊗[ℂ] R'[ε]}
    (hx : x ∈ deformedLocusIdeal Rel M L) :
    Algebra.TensorProduct.map f g x ∈ deformedLocusIdeal Rel M₂ L₂ := fun B _ _ φ hφ => by
  have hl : (φ.comp (Algebra.TensorProduct.map f g)).comp includeLeft =
      (φ.comp includeLeft).comp f := AlgHom.ext fun r => by simp
  have hr : (φ.comp (Algebra.TensorProduct.map f g)).comp includeRight =
      (φ.comp includeRight).comp g := AlgHom.ext fun r => by simp
  have he : φ.comp (Algebra.TensorProduct.map f g) (epsLeft R R') = φ (epsLeft R₂ R₂') := by
    simp [hfε]
  refine hx B (φ.comp (Algebra.TensorProduct.map f g)) ⟨?_, ?_⟩
  · rw [he, hφ.1]
    simp [hgε]
  · rw [he, hl, hr]
    refine hRel.congr _ _ _ _ _ _ (fun k hk => ?_) (fun k hk => ?_) hφ.2
    · rw [← hf k hk, coordMap_algHom_comp]
    · rw [← hg k hk, coordMap_algHom_comp]

/-- A family at the point moved by the torus. -/
theorem IsWeightCoaction.coordMap_mapCoeff {A : Type} [CommRing A] [Algebra ℂ A]
    {e : Fin 2 × Fin N → ℤ} {d : ℤ} {η : R} {L : ℕ → Submodule R (Fin 2 × Fin N → R)}
    {n : ℕ} {ρ : R →ₐ[ℂ] R[T;T⁻¹]} (hρ : IsWeightCoaction e d η L n ρ) (ψ : R →ₐ[ℂ] A) :
    (mapCoeff ψ).comp ρ η = ((unitT A ^ d : (A[T;T⁻¹])ˣ) : A[T;T⁻¹]) * C (ψ η) ∧
      ∀ k ≤ n, coordMap ((mapCoeff ψ).comp ρ).toRingHom (L k) =
        (coordMap C (coordMap ψ.toRingHom (L k))).map
          (scaleEquiv fun p => unitT A ^ e p).toLinearMap := by
  let ι : A →ₐ[ℂ] A[T;T⁻¹] := IsScalarTower.toAlgHom ℂ A A[T;T⁻¹]
  obtain ⟨χ, hχ, hχε, hm⟩ := hρ.exists_algHom_eval₂ (ι.comp ψ) (unitT A)
  have he : (mapCoeff ψ).comp ρ = χ := AlgHom.ext fun r => (hχ r).symm
  rw [he]
  refine ⟨hχε.trans (mul_comm _ _), fun k hk => ?_⟩
  rw [hm k hk, coordMap_coordMap]
  rfl

/-- **Stability under the torus**: an ideal of functions vanishing at all related pairs on a
product of opens contains the weight components of its elements. -/
theorem hasComponents_of_related {P Q : Type} [Preorder P] [Preorder Q] {X : GradedRingDiagram P}
    {Y : GradedRingDiagram Q} {U : P × Q} (hRel : IsEquivariantRelation a b Rel)
    {e : Fin 2 × Fin N → ℤ} {d : ℤ} (he : IsWeight e d) {η : X.ring U.1} {η' : Y.ring U.2}
    {M : ℕ → Submodule (X.ring U.1) (Fin 2 × Fin N → X.ring U.1)}
    {L : ℕ → Submodule (Y.ring U.2) (Fin 2 × Fin N → Y.ring U.2)}
    (h₁ : IsWeightCoaction e d η M a (X.coaction U.1))
    (h₂ : IsWeightCoaction e d η' L b (Y.coaction U.2))
    (J : Ideal ((X.prod Y).ring U))
    (hJ : ∀ x, x ∈ J ↔ ∀ (A : Type) [CommRing A] [Algebra ℂ A]
      (φ : X.ring U.1 ⊗[ℂ] Y.ring U.2 →ₐ[ℂ] A), φ (η ⊗ₜ 1) = φ (1 ⊗ₜ η') →
        Rel A (φ (η ⊗ₜ 1)) (fun k => coordMap (φ.comp includeLeft).toRingHom (M k))
          (fun k => coordMap (φ.comp includeRight).toRingHom (L k)) → φ x = 0) :
    HasComponents (X := X.prod Y) J := fun x hx k => (hJ _).2 fun A _ _ φ hη hrel => by
  obtain ⟨hl₁, hl₂⟩ := h₁.coordMap_mapCoeff (φ.comp includeLeft)
  obtain ⟨hr₁, hr₂⟩ := h₂.coordMap_mapCoeff (φ.comp includeRight)
  rw [← mapCoeff_prodCoaction_includeLeft X Y U φ] at hl₁ hl₂
  rw [← mapCoeff_prodCoaction_includeRight X Y U φ] at hr₁ hr₂
  let ψ := (mapCoeff φ).comp (prodCoaction X Y U)
  have h0 : mapCoeff φ (prodCoaction X Y U x) = 0 := (hJ x).1 hx (A[T;T⁻¹]) ψ ?_ ?_
  · show φ.toRingHom ((prodCoaction X Y U x).coeff k) = 0
    rw [← coeff_eval₂_C_comp φ.toRingHom (prodCoaction X Y U x) k]
    exact (congrArg (fun f : A[T;T⁻¹] => f.coeff k) h0).trans (by simp)
  · show (ψ.comp includeLeft) η = (ψ.comp includeRight) η'
    rw [hl₁, hr₁]
    exact congrArg (fun y => _ * C y) hη
  · show Rel _ ((ψ.comp includeLeft) η) _ _
    rw [hl₁]
    exact hRel.congr _ _ _ _ _ _ (fun k hk => (hl₂ k hk).symm) (fun k hk => (hr₂ k hk).symm)
      (hRel.scale _ _ _ (he.isShiftCompatible (unitT A)) _ _ _
        (hRel.map A _ (IsScalarTower.toAlgHom ℂ A A[T;T⁻¹]) _ _ _ hrel))

/-- Restriction keeps these ideals. -/
theorem res_mem_deformedFamilyIdeal (hRel : IsEquivariantRelation a b Rel)
    {U V : ChartSet a × ChartSet b} (h : U ≤ V)
    {x : (chartOverlap ha.le U.1)[ε] ⊗[ℂ] (chartOverlap hb.le U.2)[ε]}
    (hx : x ∈ deformedFamilyIdeal ha hb c c' Rel U) :
    Algebra.TensorProduct.map (deformedRes ha c h.1) (deformedRes hb c' h.2) x ∈
      deformedFamilyIdeal ha hb c c' Rel V :=
  map_mem_deformedLocusIdeal hRel (deformedRes_eps ha c h.1) (deformedRes_eps hb c' h.2)
    (fun _ hk => coordMap_deformedRes ha c h.1 hk) (fun _ hk => coordMap_deformedRes hb c' h.2 hk)
    hx

variable (d : ℤ) (w : Fin 2 → ℤ)

/-- **They contain the weight components of their elements.** -/
theorem hasComponents_deformedFamilyIdeal (hRel : IsEquivariantRelation a b Rel)
    (U : ChartSet a × ChartSet b) :
    HasComponents (X := (chartDeformation ha c d w).prod (chartDeformation hb c' d w))
      (deformedFamilyIdeal ha hb c c' Rel U) :=
  hasComponents_of_related (X := chartDeformation ha c d w) (Y := chartDeformation hb c' d w) hRel
    (isWeight_neg_torusWeight d w) (isWeightCoaction_deformedCoaction ha c d w U.1)
    (isWeightCoaction_deformedCoaction hb c' d w U.2) _
    fun _ => ⟨fun hx A _ _ φ h h' => hx A φ ⟨h, h'⟩, fun hx A _ _ φ h => hx A φ h.1 h.2⟩

end CautisKamnitzer

end
