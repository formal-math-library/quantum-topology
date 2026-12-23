/-
Both compositions of Hamiltonian algebras through the functions fixed by the middle groups.
-/
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.MomentAlgebra
import Canon.Lemmas.FurtherNotions.Hamiltonian.MiddleGroups

/-!
# Composition over reductive middle groups

Hamiltonian algebras compose through the zero fibre of the moment map of the middle groups, or
through the reduced zero fibre.  When the middle groups have normalised integrals, both composites
are quotients of the functions on the product that these groups fix.

## Main definitions

* `HamiltonianAlgebra.IsCompositeThrough`: the composite, through the reduced zero fibre or not.

## Main results

* `HamiltonianAlgebra.isCompositeThrough_iff_fixed`: the composite as a quotient of the fixed
  functions.
-/

noncomputable section

open TensorProduct RightComodule FurtherNotions.Hamiltonian
open FurtherTheorems.MooreTachikawa (fibreIdeal fibreIdeal_of fibreIdeal_of_not)

namespace HamiltonianAlgebra

variable {ι κ ν : Type} {a : ι → ComplexAlgebraicGroup} {b : κ → ComplexAlgebraicGroup}
  {c : ν → ComplexAlgebraicGroup}

/-- The composite through the zero fibre of the moment map of the middle groups, or through the
reduced zero fibre. -/
def IsCompositeThrough (reduced : Prop) (X : HamiltonianAlgebra (Sum.elim a b))
    (Y : HamiltonianAlgebra (Sum.elim b c)) (Z : HamiltonianAlgebra (Sum.elim a c)) : Prop :=
  (reduced → IsReducedComposite X Y Z) ∧ (¬reduced → IsComposite X Y Z)

variable {X : HamiltonianAlgebra (Sum.elim a b)} {Y : HamiltonianAlgebra (Sum.elim b c)}
  {Z : HamiltonianAlgebra (Sum.elim a c)}

/-- The remaining groups preserve the moment ideal of the middle ones. -/
theorem outer_act_mem_momentIdeal (s : ι ⊕ ν) (g : (Sum.elim a c s).Point)
    {z : X.carrier ⊗[ℂ] Y.carrier} (hz : z ∈ momentIdeal X Y) :
    ((outer X Y).action s).act g z ∈ momentIdeal X Y := by
  refine map_mem_momentIdeal (fun k ξ ↦ ?_) hz
  suffices h : ((outer X Y).action s).act g ((middleAction X Y k).comoment ξ) =
      (middleAction X Y k).comoment ξ by
    rw [h]
    exact comoment_mem_momentIdeal k ξ
  rcases s with i | m
  · exact (map_add _ _ _).trans (congrArg₂ (· + ·)
      ((HamiltonianAction.act_extendLeft (X.action (.inl i)) g _ _).trans
        (congrArg (· ⊗ₜ[ℂ] _) (X.act_comoment (.inl i) (.inr k) Sum.inl_ne_inr g ξ)))
      ((HamiltonianAction.act_extendLeft (X.action (.inl i)) g _ _).trans
        (congrArg (· ⊗ₜ[ℂ] _) (map_one ((X.action (.inl i)).act g)))))
  · exact (map_add _ _ _).trans (congrArg₂ (· + ·)
      ((HamiltonianAction.act_extendRight (Y.action (.inr m)) g _ _).trans
        (congrArg (_ ⊗ₜ[ℂ] ·) (map_one ((Y.action (.inr m)).act g))))
      ((HamiltonianAction.act_extendRight (Y.action (.inr m)) g _ _).trans
        (congrArg (_ ⊗ₜ[ℂ] ·) (Y.act_comoment (.inr m) (.inl k) Sum.inr_ne_inl g ξ))))

variable [∀ k, Algebra.Smooth ℂ (b k).functions] [Finite κ] {μ : ∀ k, (b k).functions →ₗ[ℂ] ℂ}

/-- Over middle groups with normalised integrals the composite is the quotient of the functions
fixed by these groups by the ideal of the zero fibre. -/
theorem isComposite_iff_fixed (hμ : ∀ k, IsNormalizedIntegral (μ k))
    {S : Subalgebra ℂ (X.carrier ⊗[ℂ] Y.carrier)}
    (hS : ∀ z, z ∈ S ↔ ∀ k g, diagonalAct X Y k g z = z) :
    IsComposite X Y Z ↔ ∃ π : S →ₐ[ℂ] Z.carrier,
      IsSubquotient (outer X Y) Z (momentIdeal X Y) S π := by
  obtain ⟨R, hR, hRJ, -⟩ := exists_middleAveraging hμ hS
  have hfix := fixed_le_invariantsModulo hS
  refine isComposite_iff.trans ⟨fun ⟨π, h⟩ ↦ ⟨_, h.restrict (hfix _) (hfix _)
    (fun z hz ↦ ⟨R z, hR z, hRJ z hz⟩)
    (fun x hx y hy ↦ (hS _).2 fun k g ↦ diagonalAct_bracket ((hS x).1 hx k g) ((hS y).1 hy k g))
    (fun s g x hx ↦ (hS _).2 fun k h ↦
      (diagonalAct_outer_act s g k h x).trans (congrArg _ ((hS x).1 hx k h)))
    fun s ξ ↦ (hS _).2 (diagonalAct_outer_comoment s ξ)⟩, fun ⟨π, h⟩ ↦ ?_⟩
  refine (h.exists_extension (hfix _)
    (fun z ↦ ⟨fun hz ↦ ⟨R z, hR z, hRJ z hz⟩, fun ⟨s, hs, hsz⟩ k g ↦ ?_⟩)
    (fun s g x ↦ outer_act_mem_momentIdeal s g)
    fun z hz w hw ↦ ⟨R z, hR z, R w, hR w, hRJ z hz, hRJ w hw, ?_⟩).imp fun _ ↦ And.left
  · have := sub_mem hsz (diagonalAct_mem_momentIdeal k g hsz)
    rwa [map_sub, (hS s).1 hs, sub_sub_sub_cancel_left] at this
  · have := sub_mem (bracket_mem_momentIdeal (hfix _ (hR z)) (hRJ w hw))
      (bracket_mem_momentIdeal hw (hRJ z hz))
    rwa [map_sub, map_sub, PoissonAlgebra.bracket_swap _ w (R z), PoissonAlgebra.bracket_swap _ w z,
      ← neg_sub', neg_sub, sub_sub, add_sub_cancel] at this

/-- Over middle groups with normalised integrals both composites are quotients of the functions
fixed by these groups. -/
theorem isCompositeThrough_iff_fixed {reduced : Prop} (hμ : ∀ k, IsNormalizedIntegral (μ k))
    {S : Subalgebra ℂ (X.carrier ⊗[ℂ] Y.carrier)}
    (hS : ∀ z, z ∈ S ↔ ∀ k g, diagonalAct X Y k g z = z) :
    IsCompositeThrough reduced X Y Z ↔ ∃ π : S →ₐ[ℂ] Z.carrier,
      IsSubquotient (outer X Y) Z (fibreIdeal reduced (momentIdeal X Y)) S π := by
  by_cases h : reduced
  · rw [fibreIdeal_of h, ← isReducedComposite_iff_fixed hμ hS]
    exact ⟨fun h' ↦ h'.1 h, fun h' ↦ ⟨fun _ ↦ h', fun h'' ↦ (h'' h).elim⟩⟩
  · rw [fibreIdeal_of_not h, ← isComposite_iff_fixed hμ hS]
    exact ⟨fun h' ↦ h'.2 h, fun h' ↦ ⟨fun h'' ↦ (h h'').elim, fun _ ↦ h'⟩⟩

end HamiltonianAlgebra
