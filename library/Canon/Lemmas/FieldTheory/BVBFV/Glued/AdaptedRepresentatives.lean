/-
Representatives of the classes of a glued manifold adapted to those of the pieces.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Identification
import Canon.Lemmas.FieldTheory.BVBFV.Glued.OuterIntegral
import Canon.Lemmas.FieldTheory.BVBFV.Glued.SeamForms
import Canon.Lemmas.FieldTheory.BVBFV.State.DerivativeIdentity
import Canon.Lemmas.Manifold.BoundaryFormExtension

/-!
# Adapted representatives

A class of `H(M, ∂₁M)` restricts to a class of the first piece, which has its chosen
representative there.  A closed form `α` of the class and a closed form `θ` on the second piece
are adapted when `θ` vanishes on the outer part of `∂₁M₂`, agrees with the chosen representative
on the seam, and the two forms on the pieces have the periods of `α`, on the boundary and against
closed forms which agree on the seam.  Such pairs exist linearly in the class, and are the
restrictions of `α` for a class with a representative which vanishes on the first piece.  The
same holds for `H(M, ∂₂M)` with the pieces exchanged.

## Main results

* `BVBFV.BoundaryGluing.exists_adaptedFormsA`: adapted pairs for `H(M, ∂₁M)`.
* `BVBFV.BoundaryGluing.exists_adaptedFormsB`: adapted pairs for `H(M, ∂₂M)`.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open Manifold Manifold.LocalCohomology Module Set Function

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

/-- A linear right inverse of a surjection which sends the image of a subspace into it. -/
theorem exists_rightInverse_preserving {A B : Type*} [AddCommMonoid A] [Module ℝ A] [AddCommGroup B]
    [Module ℝ B] (f : A →ₗ[ℝ] B) (hf : Surjective f) (S : Submodule ℝ A) :
    ∃ s : B →ₗ[ℝ] A, (∀ b, f (s b) = b) ∧ ∀ a ∈ S, s (f a) ∈ S := by
  obtain ⟨s₀, hs₀⟩ := exists_image_section f S
  obtain ⟨s₁, hs₁⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hf)
  have hs₁' : ∀ b, f (s₁ b) = b := fun b => LinearMap.congr_fun hs₁ b
  obtain ⟨C, hC⟩ := (LinearMap.range (f.comp S.subtype)).exists_isCompl
  refine ⟨S.subtype.comp (s₀.comp (Submodule.projectionOnto _ C hC)) +
    s₁.comp (C.subtype.comp (C.projectionOnto _ hC.symm)), fun b => ?_, fun a ha => ?_⟩
  · simp only [LinearMap.add_apply, LinearMap.comp_apply, Submodule.subtype_apply, map_add,
      hs₁']
    exact (congrArg (· + _) (hs₀ _)).trans (Submodule.projection_add_projection_eq_self hC b)
  · have hK : f a ∈ LinearMap.range (f.comp S.subtype) := ⟨⟨a, ha⟩, rfl⟩
    simp [Submodule.projectionOnto_apply_of_mem_left hC hK,
      Submodule.projectionOnto_apply_of_mem_right hC.symm hK]

/-- A linear section with values in a space of pairs, which on the classes of `V` lies in the
graph of `r`. -/
theorem exists_section_pairs {X Y C : Type*} [AddCommMonoid X] [Module ℝ X] [AddCommMonoid Y]
    [Module ℝ Y] [AddCommGroup C] [Module ℝ C] (W : Submodule ℝ (X × Y)) (f : X →ₗ[ℝ] C)
    (hf : ∀ c, ∃ w ∈ W, f w.1 = c) (V : Submodule ℝ X) (r : X →ₗ[ℝ] Y) :
    ∃ (L : C →ₗ[ℝ] X) (Θ : C →ₗ[ℝ] Y), (∀ c, f (L c) = c) ∧ (∀ c, (L c, Θ c) ∈ W) ∧
      ∀ x ∈ V, (x, r x) ∈ W → L (f x) ∈ V ∧ Θ (f x) = r (L (f x)) := by
  set fW : W →ₗ[ℝ] X := (LinearMap.fst ℝ X Y).comp W.subtype
  set sW : W →ₗ[ℝ] Y := (LinearMap.snd ℝ X Y).comp W.subtype
  obtain ⟨s, hs, hS⟩ := exists_rightInverse_preserving (f.comp fW)
    (fun c => (hf c).elim fun w hw => ⟨⟨w, hw.1⟩, hw.2⟩)
    (V.comap fW ⊓ LinearMap.eqLocus sW (r.comp fW))
  exact ⟨fW.comp s, sW.comp s, hs, fun c => (s c).2,
    fun x hx hxW => hS ⟨(x, r x), hxW⟩ ⟨hx, rfl⟩⟩

namespace PolarisedManifold

variable {n : ℕ} (P : PolarisedManifold n) {p q r : ℕ}

/-- Closed functions of one class of `H⁰(M, ∂₁M)` are equal. -/
theorem eq_of_classA_eq (α α' : P.closedA 0) (h : P.classA 0 α = P.classA 0 α') :
    α.1.1 = α'.1.1 := by
  have hmem := (Submodule.Quotient.eq _).1 h
  exact sub_eq_zero.1 ((Submodule.mem_bot ℝ).1 hmem : α.1.1 - α'.1.1 = 0)

/-- Closed functions of one class of `H⁰(M, ∂₂M)` are equal. -/
theorem eq_of_classB_eq (β β' : P.closedB 0) (h : P.classB 0 β = P.classB 0 β') :
    β.1.1 = β'.1.1 := by
  have hmem := (Submodule.Quotient.eq _).1 h
  exact sub_eq_zero.1 ((Submodule.mem_bot ℝ).1 hmem : β.1.1 - β'.1.1 = 0)

/-- Closed forms of one class of `H^{l+1}(M, ∂₁M)` differ by the differential of a relative
form. -/
theorem eq_add_extDeriv_of_classA_eq {l : ℕ} (α α' : P.closedA (l + 1))
    (h : P.classA (l + 1) α = P.classA (l + 1) α') :
    ∃ μ ∈ relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart l,
      α.1.1 = α'.1.1 + Manifold.extDeriv (𝓡∂ (n + 1)) μ := by
  obtain ⟨⟨μ, hμ⟩, hd⟩ := (Submodule.Quotient.eq _).1 h
  refine ⟨μ, hμ, ?_⟩
  rw [show Manifold.extDeriv (𝓡∂ (n + 1)) μ = α.1.1 - α'.1.1 from hd, add_sub_cancel]

/-- Closed forms of one class of `H^{l+1}(M, ∂₂M)` differ by the differential of a relative
form. -/
theorem eq_add_extDeriv_of_classB_eq {l : ℕ} (β β' : P.closedB (l + 1))
    (h : P.classB (l + 1) β = P.classB (l + 1) β') :
    ∃ μ ∈ relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.bPart l,
      β.1.1 = β'.1.1 + Manifold.extDeriv (𝓡∂ (n + 1)) μ := by
  obtain ⟨⟨μ, hμ⟩, hd⟩ := (Submodule.Quotient.eq _).1 h
  refine ⟨μ, hμ, ?_⟩
  rw [show Manifold.extDeriv (𝓡∂ (n + 1)) μ = β.1.1 - β'.1.1 from hd, add_sub_cancel]

/-- Two representatives of a class of `H(M, ∂₁M)` have the same periods on the boundary. -/
theorem boundaryWedgeIntegral_eq_of_classA_eq (α α' : P.closedA p)
    (h : P.classA p α = P.classA p α')
    {ψ : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin r]→L[ℝ] ℝ} (hψ : IsSmoothForm (𝓡 n) ψ)
    (hψd : Manifold.extDeriv (𝓡 n) ψ = 0) :
    boundaryWedgeIntegral ψ (pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl α.1.1) =
      boundaryWedgeIntegral ψ (pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl α'.1.1) := by
  cases p with
  | zero =>
    rw [P.eq_of_classA_eq α α' h]
  | succ l =>
    obtain ⟨μ, hμ, e⟩ := P.eq_add_extDeriv_of_classA_eq α α' h
    rw [e, pullback_add, ← extDeriv_pullback hμ.1 P.smooth_incl, boundaryWedgeIntegral,
      integral_wedgeForms_add_right _ hψ (α'.1.2.1.pullback P.smooth_incl)
        (hμ.1.pullback P.smooth_incl).extDeriv]
    rw [show integral (𝓡 n) P.boundaryOrientation (wedgeForms ψ (Manifold.extDeriv (𝓡 n)
      (pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl μ))) = 0 from
      boundaryWedgeIntegral_extDeriv_right hψ hψd (hμ.1.pullback P.smooth_incl), add_zero]
    rfl

/-- Two representatives of a class of `H(M, ∂₂M)` have the same periods on the boundary. -/
theorem boundaryWedgeIntegral_eq_of_classB_eq (β β' : P.closedB q)
    (h : P.classB q β = P.classB q β')
    {φ : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin r]→L[ℝ] ℝ} (hφ : IsSmoothForm (𝓡 n) φ)
    (hφd : Manifold.extDeriv (𝓡 n) φ = 0) :
    boundaryWedgeIntegral (pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl β.1.1) φ =
      boundaryWedgeIntegral (pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl β'.1.1) φ := by
  rw [boundaryWedgeIntegral_comm, boundaryWedgeIntegral_comm _ φ]
  refine congrArg _ ?_
  cases q with
  | zero =>
    rw [P.eq_of_classB_eq β β' h]
  | succ l =>
    obtain ⟨μ, hμ, e⟩ := P.eq_add_extDeriv_of_classB_eq β β' h
    rw [e, pullback_add, ← extDeriv_pullback hμ.1 P.smooth_incl, boundaryWedgeIntegral,
      integral_wedgeForms_add_right _ hφ (β'.1.2.1.pullback P.smooth_incl)
        (hμ.1.pullback P.smooth_incl).extDeriv]
    rw [show integral (𝓡 n) P.boundaryOrientation (wedgeForms φ (Manifold.extDeriv (𝓡 n)
      (pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl μ))) = 0 from
      boundaryWedgeIntegral_extDeriv_right hφ hφd (hμ.1.pullback P.smooth_incl), add_zero]
    rfl

end PolarisedManifold

namespace BoundaryGluing

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P) {p q : ℕ}

/-- A smooth form on the seam extends to the second piece, with zero restriction to the rest of
its boundary. -/
theorem exists_seamExtension₂ {κ : (s : G.S) → TangentSpace (𝓡 n) s [⋀^Fin p]→L[ℝ] ℝ}
    (hκ : IsSmoothForm (𝓡 n) κ) :
    ∃ ν : (x : P₂.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin p]→L[ℝ] ℝ,
      IsSmoothForm (𝓡∂ (n + 1)) ν ∧
      (∀ z ∉ range G.seam₂, pullback (𝓡 n) (𝓡∂ (n + 1)) P₂.incl ν z = 0) ∧
      (∀ z ∉ range G.seam₂, pullback (𝓡 n) (𝓡∂ (n + 1)) P₂.incl
        (Manifold.extDeriv (𝓡∂ (n + 1)) ν) z = 0) ∧
      pullback (𝓡 n) (𝓡∂ (n + 1)) (P₂.incl ∘ G.seam₂) ν = κ := by
  obtain ⟨K, hK⟩ := G.exists_formsOn_seam₂ hκ
  obtain ⟨ν, hν, hνK⟩ := exists_isSmoothForm_boundary_pullback_eq P₂.smooth_incl
    P₂.incl_spec.1.injective (fun x => P₂.incl_spec.2.1.subset ⟨x, rfl⟩) P₂.incl_spec.2.2 K.2.1
  refine ⟨ν, hν, fun z hz => by rw [hνK]; exact K.2.2 z hz, fun z hz => ?_, ?_⟩
  · rw [← extDeriv_pullback hν P₂.smooth_incl, hνK]
    exact (formsOnDeriv P₂ (range G.seam₂) G.seam₂_spec.2.2.2.1 p K).2.2 z hz
  · rw [pullback_comp (P₂.smooth_incl.mdifferentiable (by simp))
      (G.seam₂_spec.1.mdifferentiable (by simp)), hνK, hK]

/-- A smooth form on the seam extends to the first piece, with zero restriction to the rest of
its boundary. -/
theorem exists_seamExtension₁ {κ : (s : G.S) → TangentSpace (𝓡 n) s [⋀^Fin q]→L[ℝ] ℝ}
    (hκ : IsSmoothForm (𝓡 n) κ) :
    ∃ ν : (x : P₁.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ,
      IsSmoothForm (𝓡∂ (n + 1)) ν ∧
      (∀ z ∉ range G.seam₁, pullback (𝓡 n) (𝓡∂ (n + 1)) P₁.incl ν z = 0) ∧
      (∀ z ∉ range G.seam₁, pullback (𝓡 n) (𝓡∂ (n + 1)) P₁.incl
        (Manifold.extDeriv (𝓡∂ (n + 1)) ν) z = 0) ∧
      pullback (𝓡 n) (𝓡∂ (n + 1)) (P₁.incl ∘ G.seam₁) ν = κ := by
  obtain ⟨K, hK⟩ := G.exists_formsOn_seam₁ hκ
  obtain ⟨ν, hν, hνK⟩ := exists_isSmoothForm_boundary_pullback_eq P₁.smooth_incl
    P₁.incl_spec.1.injective (fun x => P₁.incl_spec.2.1.subset ⟨x, rfl⟩) P₁.incl_spec.2.2 K.2.1
  refine ⟨ν, hν, fun z hz => by rw [hνK]; exact K.2.2 z hz, fun z hz => ?_, ?_⟩
  · rw [← extDeriv_pullback hν P₁.smooth_incl, hνK]
    exact (formsOnDeriv P₁ (range G.seam₁) G.seam₁_spec.2.2.2.1 q K).2.2 z hz
  · rw [pullback_comp (P₁.smooth_incl.mdifferentiable (by simp))
      (G.seam₁_spec.1.mdifferentiable (by simp)), hνK, hK]

/-- The pairs of a closed form `α` on `M` relative to `∂₁M` and a form `θ` on the second piece
adapted to the representative `c α` of the restriction to the first. -/
def IsAdaptedA (c : P₁.closedA p) (α : P.closedA p)
    (θ : (x : P₂.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin p]→L[ℝ] ℝ) : Prop :=
  IsSmoothForm (𝓡∂ (n + 1)) θ ∧ Manifold.extDeriv (𝓡∂ (n + 1)) θ = 0 ∧
  (∀ z ∈ P₂.aPart, z ∉ range G.seam₂ → pullback (𝓡 n) (𝓡∂ (n + 1)) P₂.incl θ z = 0) ∧
  pullback (𝓡 n) (𝓡∂ (n + 1)) (P₂.incl ∘ G.seam₂) θ =
    pullback (𝓡 n) (𝓡∂ (n + 1)) (P₁.incl ∘ G.seam₁) c.1.1 ∧
  (∀ (r : ℕ) (ψ : (x : P₂.N) → TangentSpace (𝓡 n) x [⋀^Fin r]→L[ℝ] ℝ),
    IsSmoothForm (𝓡 n) ψ → Manifold.extDeriv (𝓡 n) ψ = 0 →
      boundaryWedgeIntegral ψ (pullback (𝓡 n) (𝓡∂ (n + 1)) P₂.incl
          (pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) α.1.1)) =
        boundaryWedgeIntegral ψ (pullback (𝓡 n) (𝓡∂ (n + 1)) P₂.incl θ)) ∧
  ∀ (q : ℕ) (b₁ : (x : P₁.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ)
    (b₂ : (x : P₂.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ), q + p = n + 1 →
    IsSmoothForm (𝓡∂ (n + 1)) b₁ → IsSmoothForm (𝓡∂ (n + 1)) b₂ →
    Manifold.extDeriv (𝓡∂ (n + 1)) b₁ = 0 → Manifold.extDeriv (𝓡∂ (n + 1)) b₂ = 0 →
    (∀ z ∈ P₁.bPart, z ∉ range G.seam₁ → pullback (𝓡 n) (𝓡∂ (n + 1)) P₁.incl b₁ z = 0) →
    pullback (𝓡 n) (𝓡∂ (n + 1)) (P₁.incl ∘ G.seam₁) b₁ =
      pullback (𝓡 n) (𝓡∂ (n + 1)) (P₂.incl ∘ G.seam₂) b₂ →
    P₁.wedgeIntegral b₁ (pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) α.1.1) +
        P₂.wedgeIntegral b₂ (pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) α.1.1) =
      P₁.wedgeIntegral b₁ c.1.1 + P₂.wedgeIntegral b₂ θ

/-- The pairs of a closed form `β` on `M` relative to `∂₂M` and a form `θ` on the first piece
adapted to the representative `c` of the restriction to the second. -/
def IsAdaptedB (c : P₂.closedB q) (β : P.closedB q)
    (θ : (x : P₁.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ) : Prop :=
  IsSmoothForm (𝓡∂ (n + 1)) θ ∧ Manifold.extDeriv (𝓡∂ (n + 1)) θ = 0 ∧
  (∀ z ∈ P₁.bPart, z ∉ range G.seam₁ → pullback (𝓡 n) (𝓡∂ (n + 1)) P₁.incl θ z = 0) ∧
  pullback (𝓡 n) (𝓡∂ (n + 1)) (P₁.incl ∘ G.seam₁) θ =
    pullback (𝓡 n) (𝓡∂ (n + 1)) (P₂.incl ∘ G.seam₂) c.1.1 ∧
  (∀ (r : ℕ) (φ : (x : P₁.N) → TangentSpace (𝓡 n) x [⋀^Fin r]→L[ℝ] ℝ),
    IsSmoothForm (𝓡 n) φ → Manifold.extDeriv (𝓡 n) φ = 0 →
      boundaryWedgeIntegral (pullback (𝓡 n) (𝓡∂ (n + 1)) P₁.incl
          (pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) β.1.1)) φ =
        boundaryWedgeIntegral (pullback (𝓡 n) (𝓡∂ (n + 1)) P₁.incl θ) φ) ∧
  ∀ (p : ℕ) (a₁ : (x : P₁.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin p]→L[ℝ] ℝ)
    (a₂ : (x : P₂.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin p]→L[ℝ] ℝ), q + p = n + 1 →
    IsSmoothForm (𝓡∂ (n + 1)) a₁ → IsSmoothForm (𝓡∂ (n + 1)) a₂ →
    Manifold.extDeriv (𝓡∂ (n + 1)) a₁ = 0 → Manifold.extDeriv (𝓡∂ (n + 1)) a₂ = 0 →
    (∀ z ∈ P₂.aPart, z ∉ range G.seam₂ → pullback (𝓡 n) (𝓡∂ (n + 1)) P₂.incl a₂ z = 0) →
    pullback (𝓡 n) (𝓡∂ (n + 1)) (P₁.incl ∘ G.seam₁) a₁ =
      pullback (𝓡 n) (𝓡∂ (n + 1)) (P₂.incl ∘ G.seam₂) a₂ →
    P₁.wedgeIntegral (pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) β.1.1) a₁ +
        P₂.wedgeIntegral (pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) β.1.1) a₂ =
      P₁.wedgeIntegral θ a₁ + P₂.wedgeIntegral c.1.1 a₂

variable {G} in
/-- Adapted pairs form a subspace: sums. -/
theorem IsAdaptedA.add {c c' : P₁.closedA p} {α α' : P.closedA p}
    {θ θ' : (x : P₂.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin p]→L[ℝ] ℝ}
    (h : G.IsAdaptedA c α θ) (h' : G.IsAdaptedA c' α' θ') :
    G.IsAdaptedA (c + c') (α + α') (θ + θ') := by
  obtain ⟨hs, hd, h0, he, hψ, hb⟩ := h
  obtain ⟨hs', hd', h0', he', hψ', hb'⟩ := h'
  have ec : (c + c').1.1 = c.1.1 + c'.1.1 := rfl
  refine ⟨hs.add hs', (extDeriv_add hs hs').trans (by rw [hd, hd', add_zero]),
    fun z hz hzs => ?_, ?_, fun r ψ h hd => ?_,
    fun q b₁ b₂ hq hb₁ hb₂ hb₁d hb₂d hb₁0 hb12 => ?_⟩
  · show pullback (𝓡 n) (𝓡∂ (n + 1)) P₂.incl (θ + θ') z = 0
    rw [pullback_add, Pi.add_apply, h0 z hz hzs, h0' z hz hzs, add_zero]
  · show pullback (𝓡 n) (𝓡∂ (n + 1)) (P₂.incl ∘ G.seam₂) (θ + θ') = _
    rw [ec, pullback_add, pullback_add, he, he']
  · show boundaryWedgeIntegral ψ (pullback _ _ _ (pullback _ _ _ (α.1.1 + α'.1.1))) =
      boundaryWedgeIntegral ψ (pullback _ _ _ (θ + θ'))
    rw [pullback_add, pullback_add, pullback_add, boundaryWedgeIntegral,
      boundaryWedgeIntegral,
      integral_wedgeForms_add_right _ h
        ((α.1.2.1.pullback G.contMDiff_fold_inr).pullback P₂.smooth_incl)
        ((α'.1.2.1.pullback G.contMDiff_fold_inr).pullback P₂.smooth_incl),
      integral_wedgeForms_add_right _ h (hs.pullback P₂.smooth_incl)
        (hs'.pullback P₂.smooth_incl)]
    exact congrArg₂ (· + ·) (hψ r ψ h hd) (hψ' r ψ h hd)
  · show P₁.wedgeIntegral b₁ (pullback _ _ _ (α.1.1 + α'.1.1)) +
      P₂.wedgeIntegral b₂ (pullback _ _ _ (α.1.1 + α'.1.1)) =
      _ + P₂.wedgeIntegral b₂ (θ + θ')
    rw [ec, pullback_add, pullback_add,
      P₁.wedgeIntegral_add_right hb₁ (α.1.2.1.pullback G.contMDiff_fold_inl)
        (α'.1.2.1.pullback G.contMDiff_fold_inl),
      P₂.wedgeIntegral_add_right hb₂ (α.1.2.1.pullback G.contMDiff_fold_inr)
        (α'.1.2.1.pullback G.contMDiff_fold_inr),
      P₁.wedgeIntegral_add_right hb₁ c.1.2.1 c'.1.2.1,
      P₂.wedgeIntegral_add_right hb₂ hs hs']
    linarith [hb q b₁ b₂ hq hb₁ hb₂ hb₁d hb₂d hb₁0 hb12,
      hb' q b₁ b₂ hq hb₁ hb₂ hb₁d hb₂d hb₁0 hb12]

/-- Adapted pairs form a subspace: zero. -/
theorem isAdaptedA_zero : G.IsAdaptedA (0 : P₁.closedA p) 0 0 := by
  have ec : (0 : P₁.closedA p).1.1 = 0 := rfl
  refine ⟨isSmoothForm_zero, (extDerivLinear (𝓡∂ (n + 1)) P₂.M p).map_zero,
    fun z _ _ => by
      show pullback (𝓡 n) (𝓡∂ (n + 1)) P₂.incl 0 z = 0
      rw [pullback_zero]; rfl, ?_, fun r ψ _ _ => ?_,
    fun q b₁ b₂ _ _ _ _ _ _ _ => ?_⟩
  · show pullback _ _ _ 0 = _
    rw [ec, pullback_zero, pullback_zero]
  · show boundaryWedgeIntegral ψ (pullback _ _ _ (pullback _ _ _ 0)) =
      boundaryWedgeIntegral ψ (pullback _ _ _ 0)
    rw [pullback_zero, pullback_zero]
  · show P₁.wedgeIntegral b₁ (pullback _ _ _ 0) + P₂.wedgeIntegral b₂ (pullback _ _ _ 0) =
      _ + P₂.wedgeIntegral b₂ 0
    rw [ec, pullback_zero, pullback_zero]

variable {G} in
/-- Adapted pairs form a subspace: multiples. -/
theorem IsAdaptedA.smul (t : ℝ) {c : P₁.closedA p} {α : P.closedA p}
    {θ : (x : P₂.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin p]→L[ℝ] ℝ}
    (h : G.IsAdaptedA c α θ) : G.IsAdaptedA (t • c) (t • α) (t • θ) := by
  obtain ⟨hs, hd, h0, he, hψ, hb⟩ := h
  have ec : (t • c).1.1 = t • c.1.1 := rfl
  refine ⟨hs.const_smul t, (Manifold.extDeriv_smul t θ).trans (by rw [hd, smul_zero]),
    fun z hz hzs => ?_, ?_, fun r ψ h hd => ?_,
    fun q b₁ b₂ hq hb₁ hb₂ hb₁d hb₂d hb₁0 hb12 => ?_⟩
  · show pullback (𝓡 n) (𝓡∂ (n + 1)) P₂.incl (t • θ) z = 0
    rw [pullback_smul, Pi.smul_apply, h0 z hz hzs, smul_zero]
  · show pullback (𝓡 n) (𝓡∂ (n + 1)) (P₂.incl ∘ G.seam₂) (t • θ) = _
    rw [ec, pullback_smul, pullback_smul, he]
  · show boundaryWedgeIntegral ψ (pullback _ _ _ (pullback _ _ _ (t • α.1.1))) =
      boundaryWedgeIntegral ψ (pullback _ _ _ (t • θ))
    rw [pullback_smul, pullback_smul, pullback_smul, boundaryWedgeIntegral,
      boundaryWedgeIntegral, integral_wedgeForms_smul_right, integral_wedgeForms_smul_right]
    exact congrArg _ (hψ r ψ h hd)
  · show P₁.wedgeIntegral b₁ (pullback _ _ _ (t • α.1.1)) +
      P₂.wedgeIntegral b₂ (pullback _ _ _ (t • α.1.1)) =
      _ + P₂.wedgeIntegral b₂ (t • θ)
    rw [ec, pullback_smul, pullback_smul]
    simp only [PolarisedManifold.wedgeIntegral, integral_wedgeForms_smul_right, ← mul_add]
    exact congrArg _ (hb q b₁ b₂ hq hb₁ hb₂ hb₁d hb₂d hb₁0 hb12)

variable {G} in
/-- Adapted pairs form a subspace: sums. -/
theorem IsAdaptedB.add {c c' : P₂.closedB q} {β β' : P.closedB q}
    {θ θ' : (x : P₁.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ}
    (h : G.IsAdaptedB c β θ) (h' : G.IsAdaptedB c' β' θ') :
    G.IsAdaptedB (c + c') (β + β') (θ + θ') := by
  obtain ⟨hs, hd, h0, he, hφ, ha⟩ := h
  obtain ⟨hs', hd', h0', he', hφ', ha'⟩ := h'
  have ec : (c + c').1.1 = c.1.1 + c'.1.1 := rfl
  refine ⟨hs.add hs', (extDeriv_add hs hs').trans (by rw [hd, hd', add_zero]),
    fun z hz hzs => ?_, ?_, fun r φ h hd => ?_,
    fun p a₁ a₂ hp ha₁ ha₂ ha₁d ha₂d ha₂0 ha12 => ?_⟩
  · show pullback (𝓡 n) (𝓡∂ (n + 1)) P₁.incl (θ + θ') z = 0
    rw [pullback_add, Pi.add_apply, h0 z hz hzs, h0' z hz hzs, add_zero]
  · show pullback (𝓡 n) (𝓡∂ (n + 1)) (P₁.incl ∘ G.seam₁) (θ + θ') = _
    rw [ec, pullback_add, pullback_add, he, he']
  · show boundaryWedgeIntegral (pullback _ _ _ (pullback _ _ _ (β.1.1 + β'.1.1))) φ =
      boundaryWedgeIntegral (pullback _ _ _ (θ + θ')) φ
    rw [pullback_add, pullback_add, pullback_add, boundaryWedgeIntegral,
      boundaryWedgeIntegral,
      integral_wedgeForms_add_left _
        ((β.1.2.1.pullback G.contMDiff_fold_inl).pullback P₁.smooth_incl)
        ((β'.1.2.1.pullback G.contMDiff_fold_inl).pullback P₁.smooth_incl) h,
      integral_wedgeForms_add_left _ (hs.pullback P₁.smooth_incl)
        (hs'.pullback P₁.smooth_incl) h]
    exact congrArg₂ (· + ·) (hφ r φ h hd) (hφ' r φ h hd)
  · show P₁.wedgeIntegral (pullback _ _ _ (β.1.1 + β'.1.1)) a₁ +
      P₂.wedgeIntegral (pullback _ _ _ (β.1.1 + β'.1.1)) a₂ =
      P₁.wedgeIntegral (θ + θ') a₁ + _
    rw [ec, pullback_add, pullback_add,
      P₁.wedgeIntegral_add_left (β.1.2.1.pullback G.contMDiff_fold_inl)
        (β'.1.2.1.pullback G.contMDiff_fold_inl) ha₁,
      P₂.wedgeIntegral_add_left (β.1.2.1.pullback G.contMDiff_fold_inr)
        (β'.1.2.1.pullback G.contMDiff_fold_inr) ha₂,
      P₂.wedgeIntegral_add_left c.1.2.1 c'.1.2.1 ha₂,
      P₁.wedgeIntegral_add_left hs hs' ha₁]
    linarith [ha p a₁ a₂ hp ha₁ ha₂ ha₁d ha₂d ha₂0 ha12,
      ha' p a₁ a₂ hp ha₁ ha₂ ha₁d ha₂d ha₂0 ha12]

/-- Adapted pairs form a subspace: zero. -/
theorem isAdaptedB_zero : G.IsAdaptedB (0 : P₂.closedB q) 0 0 := by
  have ec : (0 : P₂.closedB q).1.1 = 0 := rfl
  refine ⟨isSmoothForm_zero, (extDerivLinear (𝓡∂ (n + 1)) P₁.M q).map_zero,
    fun z _ _ => by
      show pullback (𝓡 n) (𝓡∂ (n + 1)) P₁.incl 0 z = 0
      rw [pullback_zero]; rfl, ?_, fun r φ _ _ => ?_,
    fun p a₁ a₂ _ _ _ _ _ _ _ => ?_⟩
  · show pullback _ _ _ 0 = _
    rw [ec, pullback_zero, pullback_zero]
  · show boundaryWedgeIntegral (pullback _ _ _ (pullback _ _ _ 0)) φ =
      boundaryWedgeIntegral (pullback _ _ _ 0) φ
    rw [pullback_zero, pullback_zero]
  · show P₁.wedgeIntegral (pullback _ _ _ 0) a₁ + P₂.wedgeIntegral (pullback _ _ _ 0) a₂ =
      P₁.wedgeIntegral 0 a₁ + _
    rw [ec, pullback_zero, pullback_zero]

variable {G} in
/-- Adapted pairs form a subspace: multiples. -/
theorem IsAdaptedB.smul (t : ℝ) {c : P₂.closedB q} {β : P.closedB q}
    {θ : (x : P₁.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ}
    (h : G.IsAdaptedB c β θ) : G.IsAdaptedB (t • c) (t • β) (t • θ) := by
  obtain ⟨hs, hd, h0, he, hφ, ha⟩ := h
  have ec : (t • c).1.1 = t • c.1.1 := rfl
  refine ⟨hs.const_smul t, (Manifold.extDeriv_smul t θ).trans (by rw [hd, smul_zero]),
    fun z hz hzs => ?_, ?_, fun r φ h hd => ?_,
    fun p a₁ a₂ hp ha₁ ha₂ ha₁d ha₂d ha₂0 ha12 => ?_⟩
  · show pullback (𝓡 n) (𝓡∂ (n + 1)) P₁.incl (t • θ) z = 0
    rw [pullback_smul, Pi.smul_apply, h0 z hz hzs, smul_zero]
  · show pullback (𝓡 n) (𝓡∂ (n + 1)) (P₁.incl ∘ G.seam₁) (t • θ) = _
    rw [ec, pullback_smul, pullback_smul, he]
  · show boundaryWedgeIntegral (pullback _ _ _ (pullback _ _ _ (t • β.1.1))) φ =
      boundaryWedgeIntegral (pullback _ _ _ (t • θ)) φ
    rw [pullback_smul, pullback_smul, pullback_smul, boundaryWedgeIntegral,
      boundaryWedgeIntegral, integral_wedgeForms_smul_left, integral_wedgeForms_smul_left]
    exact congrArg _ (hφ r φ h hd)
  · show P₁.wedgeIntegral (pullback _ _ _ (t • β.1.1)) a₁ +
      P₂.wedgeIntegral (pullback _ _ _ (t • β.1.1)) a₂ =
      P₁.wedgeIntegral (t • θ) a₁ + _
    rw [ec, pullback_smul, pullback_smul]
    simp only [PolarisedManifold.wedgeIntegral, integral_wedgeForms_smul_left, ← mul_add]
    exact congrArg _ (ha p a₁ a₂ hp ha₁ ha₂ ha₁d ha₂d ha₂0 ha12)

/-- A closed form which vanishes on the first piece is adapted to its restriction to the second. -/
theorem isAdaptedA_restriction {c : P₁.closedA p} {α : P.closedA p} (hc : c = 0)
    (hα : pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) α.1.1 = 0) :
    G.IsAdaptedA c α (pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) α.1.1) := by
  refine ⟨α.1.2.1.pullback G.contMDiff_fold_inr, ?_,
    fun z hz hzs => G.pullback_inr_aPart_eq_zero α.1.2 hz hzs, ?_, fun _ _ _ _ => rfl,
    fun q b₁ b₂ _ _ _ _ _ _ _ => ?_⟩
  · rw [extDeriv_pullback α.1.2.1 G.contMDiff_fold_inr, P.extDeriv_eq_zero α, pullback_zero]
  · rw [G.pullback_seam₂, ← G.pullback_seam₁, hα, hc]
    rfl
  · rw [hα, hc]
    rfl

/-- A closed form which vanishes on the second piece is adapted to its restriction to the first. -/
theorem isAdaptedB_restriction {c : P₂.closedB q} {β : P.closedB q} (hc : c = 0)
    (hβ : pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) β.1.1 = 0) :
    G.IsAdaptedB c β (pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) β.1.1) := by
  refine ⟨β.1.2.1.pullback G.contMDiff_fold_inl, ?_,
    fun z hz hzs => G.pullback_inl_bPart_eq_zero β.1.2 hz hzs, ?_, fun _ _ _ _ => rfl,
    fun p a₁ a₂ _ _ _ _ _ _ _ => ?_⟩
  · rw [extDeriv_pullback β.1.2.1 G.contMDiff_fold_inl, P.extDeriv_eq_zero β, pullback_zero]
  · rw [G.pullback_seam₁, ← G.pullback_seam₂, hβ, hc]
    rfl
  · rw [hβ, hc]
    rfl

/-- The space of adapted pairs of a linear choice `c` of forms on one piece. -/
def adaptedPairsA (c : P.closedA p →ₗ[ℝ] P₁.closedA p) :
    Submodule ℝ (P.closedA p × smoothForms (𝓡∂ (n + 1)) P₂.M p) where
  carrier := {w | G.IsAdaptedA (c w.1) w.1 w.2.1}
  add_mem' := fun {w w'} hw hw' => by
    show G.IsAdaptedA (c (w.1 + w'.1)) (w.1 + w'.1) (w.2.1 + w'.2.1)
    rw [map_add]
    exact hw.add hw'
  zero_mem' := by
    show G.IsAdaptedA (c 0) 0 0
    rw [map_zero]
    exact G.isAdaptedA_zero
  smul_mem' := fun t w hw => by
    show G.IsAdaptedA (c (t • w.1)) (t • w.1) (t • w.2.1)
    rw [map_smul]
    exact hw.smul t

/-- The space of adapted pairs of a linear choice `c` of forms on one piece. -/
def adaptedPairsB (c : P.closedB q →ₗ[ℝ] P₂.closedB q) :
    Submodule ℝ (P.closedB q × smoothForms (𝓡∂ (n + 1)) P₁.M q) where
  carrier := {w | G.IsAdaptedB (c w.1) w.1 w.2.1}
  add_mem' := fun {w w'} hw hw' => by
    show G.IsAdaptedB (c (w.1 + w'.1)) (w.1 + w'.1) (w.2.1 + w'.2.1)
    rw [map_add]
    exact hw.add hw'
  zero_mem' := by
    show G.IsAdaptedB (c 0) 0 0
    rw [map_zero]
    exact G.isAdaptedB_zero
  smul_mem' := fun t w hw => by
    show G.IsAdaptedB (c (t • w.1)) (t • w.1) (t • w.2.1)
    rw [map_smul]
    exact hw.smul t

/-- The restriction of closed forms relative to `∂₁M` to the second piece. -/
def restrictionInrA : P.closedA p →ₗ[ℝ] smoothForms (𝓡∂ (n + 1)) P₂.M p where
  toFun α := ⟨_, α.1.2.1.pullback G.contMDiff_fold_inr⟩
  map_add' α α' := Subtype.ext (pullback_add (G.fold ∘ Sum.inr) α.1.1 α'.1.1)
  map_smul' t α := Subtype.ext (pullback_smul (G.fold ∘ Sum.inr) t α.1.1)

/-- The restriction of closed forms relative to `∂₂M` to the first piece. -/
def restrictionInlB : P.closedB q →ₗ[ℝ] smoothForms (𝓡∂ (n + 1)) P₁.M q where
  toFun β := ⟨_, β.1.2.1.pullback G.contMDiff_fold_inl⟩
  map_add' β β' := Subtype.ext (pullback_add (G.fold ∘ Sum.inl) β.1.1 β'.1.1)
  map_smul' t β := Subtype.ext (pullback_smul (G.fold ∘ Sum.inl) t β.1.1)

variable (G₁ : GaugeFixing P₁) (G₂ : GaugeFixing P₂)

/-- A closed form on `M` relative to `∂₁M` has an adapted pair for each closed form on the first
piece which differs from its restriction by the differential of a relative form. -/
theorem exists_isAdaptedA_of_eq_add {l : ℕ} (c : P₁.closedA (l + 1)) (α : P.closedA (l + 1))
    {ν₁ : (x : P₁.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin l]→L[ℝ] ℝ}
    (hν₁ : ν₁ ∈ relativeForms (𝓡∂ (n + 1)) P₁.M (𝓡 n) P₁.incl P₁.aPart l)
    (e₁ : pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) α.1.1 =
      c.1.1 + Manifold.extDeriv (𝓡∂ (n + 1)) ν₁) :
    ∃ θ, G.IsAdaptedA c α θ := by
  obtain ⟨α₂, hα₂⟩ : ∃ η, η = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) α.1.1 :=
    ⟨_, rfl⟩
  have hα₂s : IsSmoothForm (𝓡∂ (n + 1)) α₂ := hα₂ ▸ α.1.2.1.pullback G.contMDiff_fold_inr
  have hα₂d : Manifold.extDeriv (𝓡∂ (n + 1)) α₂ = 0 := by
    rw [hα₂, extDeriv_pullback α.1.2.1 G.contMDiff_fold_inr, P.extDeriv_eq_zero α, pullback_zero]
  obtain ⟨ν₂, hν₂, hν₂0, hdν₂0, hν₂s⟩ :=
    G.exists_seamExtension₂ (hν₁.1.pullback G.contMDiff_incl_seam₁)
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = α₂ + (-1 : ℝ) • Manifold.extDeriv (𝓡∂ (n + 1)) ν₂ := ⟨_, rfl⟩
  have hθs : IsSmoothForm (𝓡∂ (n + 1)) θ := hθ ▸ hα₂s.add (hν₂.extDeriv.const_smul _)
  have hθd : Manifold.extDeriv (𝓡∂ (n + 1)) θ = 0 := by
    rw [hθ, extDeriv_add hα₂s (hν₂.extDeriv.const_smul _), hα₂d, Manifold.extDeriv_smul,
      extDeriv_extDeriv hν₂, smul_zero, add_zero]
  have e₂ : pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) α.1.1 =
      θ + Manifold.extDeriv (𝓡∂ (n + 1)) ν₂ := by
    rw [← hα₂, hθ, add_assoc, neg_one_smul, neg_add_cancel, add_zero]
  refine ⟨θ, hθs, hθd, fun z hz hzs => ?_, ?_, fun r ψ hψ hψd => ?_,
    fun q b₁ b₂ hq hb₁ hb₂ hb₁d hb₂d hb₁0 hb => ?_⟩
  · rw [hθ, pullback_add, Pi.add_apply, pullback_smul, Pi.smul_apply, hdν₂0 z hzs, smul_zero,
      add_zero]
    rw [hα₂]
    exact G.pullback_inr_aPart_eq_zero α.1.2 hz hzs
  · rw [hθ, pullback_add, pullback_smul, hα₂, G.pullback_seam₂,
      ← extDeriv_pullback hν₂ G.contMDiff_incl_seam₂, hν₂s,
      extDeriv_pullback hν₁.1 G.contMDiff_incl_seam₁, ← G.pullback_seam₁, e₁,
      pullback_add, add_assoc, neg_one_smul, add_neg_cancel, add_zero]
  · rw [e₂, pullback_add, ← extDeriv_pullback hν₂ P₂.smooth_incl, boundaryWedgeIntegral,
      integral_wedgeForms_add_right _ hψ (hθs.pullback P₂.smooth_incl)
        (hν₂.pullback P₂.smooth_incl).extDeriv]
    rw [show integral (𝓡 n) P₂.boundaryOrientation (wedgeForms ψ (Manifold.extDeriv (𝓡 n)
      (pullback (𝓡 n) (𝓡∂ (n + 1)) P₂.incl ν₂))) = 0 from
      boundaryWedgeIntegral_extDeriv_right hψ hψd (hν₂.pullback P₂.smooth_incl), add_zero]
    rfl
  · have hq' : q + l = n := by omega
    have h₁ := G.stokes_seam₁ hq' hb₁ hν₁.1 fun z hz => by
      by_cases ha : z ∈ P₁.aPart
      · exact Or.inr (hν₁.2 z ha)
      · exact Or.inl (hb₁0 z ha hz)
    have h₂ := G.stokes_seam₂ hq' hb₂ hν₂ fun z hz => Or.inr (hν₂0 z hz)
    rw [P₁.wedgeIntegral_eq_zero_left _ hb₁d, zero_add, hb] at h₁
    rw [P₂.wedgeIntegral_eq_zero_left _ hb₂d, zero_add, hν₂s] at h₂
    rw [e₁, e₂, P₁.wedgeIntegral_add_right hb₁ c.1.2.1 hν₁.1.extDeriv,
      P₂.wedgeIntegral_add_right hb₂ hθs hν₂.extDeriv]
    have key : (-1 : ℝ) ^ q * (P₁.wedgeIntegral b₁ (Manifold.extDeriv (𝓡∂ (n + 1)) ν₁) +
        P₂.wedgeIntegral b₂ (Manifold.extDeriv (𝓡∂ (n + 1)) ν₂)) = 0 := by
      linear_combination h₂ - h₁
    have := (mul_eq_zero.1 key).resolve_left (pow_ne_zero _ (by norm_num))
    linarith

/-- The chosen form of a closed form which vanishes on the first piece is zero. -/
theorem repA_eq_zero_of_pullback_eq_zero {res : P.closedA p →ₗ[ℝ] P₁.closedA p}
    {rA : P.cohomologyA p →ₗ[ℝ] P₁.cohomologyA p}
    (hres : ∀ α, (res α).1.1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) α.1.1)
    (hrA : ∀ α, rA (P.classA p α) = P₁.classA p (res α)) {α : P.closedA p}
    (hα : pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) α.1.1 = 0) :
    G₁.repA p (rA (P.classA p α)) = 0 := by
  have h : res α = 0 := Subtype.ext (Subtype.ext ((hres α).trans hα))
  rw [hrA, h, map_zero, map_zero]

/-- The chosen form of a closed form which vanishes on the second piece is zero. -/
theorem repB_eq_zero_of_pullback_eq_zero {res : P.closedB q →ₗ[ℝ] P₂.closedB q}
    {rB : P.cohomologyB q →ₗ[ℝ] P₂.cohomologyB q}
    (hres : ∀ β, (res β).1.1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) β.1.1)
    (hrB : ∀ β, rB (P.classB q β) = P₂.classB q (res β)) {β : P.closedB q}
    (hβ : pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) β.1.1 = 0) :
    G₂.repB q (rB (P.classB q β)) = 0 := by
  have h : res β = 0 := Subtype.ext (Subtype.ext ((hres β).trans hβ))
  rw [hrB, h, map_zero, map_zero]

/-- **Each class of `H(M, ∂₁M)` has an adapted pair.** -/
theorem exists_isAdaptedA {res : P.closedA p →ₗ[ℝ] P₁.closedA p}
    {rA : P.cohomologyA p →ₗ[ℝ] P₁.cohomologyA p}
    (hres : ∀ α, (res α).1.1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) α.1.1)
    (hrA : ∀ α, rA (P.classA p α) = P₁.classA p (res α)) (α : P.closedA p) :
    ∃ θ, G.IsAdaptedA (G₁.repA p (rA (P.classA p α))) α θ := by
  set c := G₁.repA p (rA (P.classA p α))
  set α₁ := pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) α.1.1 with hα₁
  set α₂ := pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) α.1.1 with hα₂
  have hα₂s : IsSmoothForm (𝓡∂ (n + 1)) α₂ := α.1.2.1.pullback G.contMDiff_fold_inr
  have hα₂d : Manifold.extDeriv (𝓡∂ (n + 1)) α₂ = 0 := by
    rw [hα₂, extDeriv_pullback α.1.2.1 G.contMDiff_fold_inr, P.extDeriv_eq_zero α, pullback_zero]
  have h : P₁.classA p (res α) = P₁.classA p c := ((G₁.classA_repA p _).trans (hrA α)).symm
  cases p with
  | zero =>
    have he : α₁ = c.1.1 := (hres α).symm.trans (P₁.eq_of_classA_eq (res α) c h)
    refine ⟨α₂, hα₂s, hα₂d, fun z hz hzs => G.pullback_inr_aPart_eq_zero α.1.2 hz hzs, ?_,
      fun _ _ _ _ => rfl, fun q b₁ b₂ _ _ _ _ _ _ _ =>
        congrArg (fun η => P₁.wedgeIntegral b₁ η + P₂.wedgeIntegral b₂ α₂) he⟩
    exact ((G.pullback_seam₂ α.1.1).trans (G.pullback_seam₁ α.1.1).symm).trans (congrArg _ he)
  | succ l =>
    obtain ⟨ν₁, hν₁, he⟩ := P₁.eq_add_extDeriv_of_classA_eq (res α) c h
    exact G.exists_isAdaptedA_of_eq_add c α hν₁ ((hres α).symm.trans he)

/-- A closed form on `M` relative to `∂₂M` has an adapted pair for each closed form on the second
piece which differs from its restriction by the differential of a relative form. -/
theorem exists_isAdaptedB_of_eq_add {l : ℕ} (c : P₂.closedB (l + 1)) (β : P.closedB (l + 1))
    {μ₂ : (x : P₂.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin l]→L[ℝ] ℝ}
    (hμ₂ : μ₂ ∈ relativeForms (𝓡∂ (n + 1)) P₂.M (𝓡 n) P₂.incl P₂.bPart l)
    (e₂ : pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) β.1.1 =
      c.1.1 + Manifold.extDeriv (𝓡∂ (n + 1)) μ₂) :
    ∃ θ, G.IsAdaptedB c β θ := by
  obtain ⟨β₁, hβ₁⟩ : ∃ η, η = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) β.1.1 :=
    ⟨_, rfl⟩
  have hβ₁s : IsSmoothForm (𝓡∂ (n + 1)) β₁ := hβ₁ ▸ β.1.2.1.pullback G.contMDiff_fold_inl
  have hβ₁d : Manifold.extDeriv (𝓡∂ (n + 1)) β₁ = 0 := by
    rw [hβ₁, extDeriv_pullback β.1.2.1 G.contMDiff_fold_inl, P.extDeriv_eq_zero β, pullback_zero]
  obtain ⟨μ₁, hμ₁, hμ₁0, hdμ₁0, hμ₁s⟩ :=
    G.exists_seamExtension₁ (hμ₂.1.pullback G.contMDiff_incl_seam₂)
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = β₁ + (-1 : ℝ) • Manifold.extDeriv (𝓡∂ (n + 1)) μ₁ := ⟨_, rfl⟩
  have hθs : IsSmoothForm (𝓡∂ (n + 1)) θ := hθ ▸ hβ₁s.add (hμ₁.extDeriv.const_smul _)
  have hθd : Manifold.extDeriv (𝓡∂ (n + 1)) θ = 0 := by
    rw [hθ, extDeriv_add hβ₁s (hμ₁.extDeriv.const_smul _), hβ₁d, Manifold.extDeriv_smul,
      extDeriv_extDeriv hμ₁, smul_zero, add_zero]
  have e₁ : pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) β.1.1 =
      θ + Manifold.extDeriv (𝓡∂ (n + 1)) μ₁ := by
    rw [← hβ₁, hθ, add_assoc, neg_one_smul, neg_add_cancel, add_zero]
  refine ⟨θ, hθs, hθd, fun z hz hzs => ?_, ?_, fun r φ hφ hφd => ?_,
    fun p a₁ a₂ hp ha₁ ha₂ ha₁d ha₂d ha₂0 ha => ?_⟩
  · rw [hθ, pullback_add, Pi.add_apply, pullback_smul, Pi.smul_apply, hdμ₁0 z hzs, smul_zero,
      add_zero]
    rw [hβ₁]
    exact G.pullback_inl_bPart_eq_zero β.1.2 hz hzs
  · rw [hθ, pullback_add, pullback_smul, hβ₁, G.pullback_seam₁,
      ← extDeriv_pullback hμ₁ G.contMDiff_incl_seam₁, hμ₁s,
      extDeriv_pullback hμ₂.1 G.contMDiff_incl_seam₂, ← G.pullback_seam₂, e₂,
      pullback_add, add_assoc, neg_one_smul, add_neg_cancel, add_zero]
  · rw [boundaryWedgeIntegral_comm, boundaryWedgeIntegral_comm _ φ]
    refine congrArg _ ?_
    rw [e₁, pullback_add, ← extDeriv_pullback hμ₁ P₁.smooth_incl, boundaryWedgeIntegral,
      integral_wedgeForms_add_right _ hφ (hθs.pullback P₁.smooth_incl)
        (hμ₁.pullback P₁.smooth_incl).extDeriv]
    rw [show integral (𝓡 n) P₁.boundaryOrientation (wedgeForms φ (Manifold.extDeriv (𝓡 n)
      (pullback (𝓡 n) (𝓡∂ (n + 1)) P₁.incl μ₁))) = 0 from
      boundaryWedgeIntegral_extDeriv_right hφ hφd (hμ₁.pullback P₁.smooth_incl), add_zero]
    rfl
  · have hp' : l + p = n := by omega
    have h₁ := G.stokes_seam₁ hp' hμ₁ ha₁ fun z hz => Or.inl (hμ₁0 z hz)
    have h₂ := G.stokes_seam₂ hp' hμ₂.1 ha₂ fun z hz => by
      by_cases hza : z ∈ P₂.aPart
      · exact Or.inr (ha₂0 z hza hz)
      · exact Or.inl (hμ₂.2 z hza)
    rw [P₁.wedgeIntegral_eq_zero_right _ ha₁d, mul_zero, add_zero, hμ₁s, ha] at h₁
    rw [P₂.wedgeIntegral_eq_zero_right _ ha₂d, mul_zero, add_zero] at h₂
    rw [e₁, e₂, P₁.wedgeIntegral_add_left hθs hμ₁.extDeriv ha₁,
      P₂.wedgeIntegral_add_left c.1.2.1 hμ₂.1.extDeriv ha₂]
    linarith

/-- **Each class of `H(M, ∂₂M)` has an adapted pair.** -/
theorem exists_isAdaptedB {res : P.closedB q →ₗ[ℝ] P₂.closedB q}
    {rB : P.cohomologyB q →ₗ[ℝ] P₂.cohomologyB q}
    (hres : ∀ β, (res β).1.1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) β.1.1)
    (hrB : ∀ β, rB (P.classB q β) = P₂.classB q (res β)) (β : P.closedB q) :
    ∃ θ, G.IsAdaptedB (G₂.repB q (rB (P.classB q β))) β θ := by
  set c := G₂.repB q (rB (P.classB q β))
  set β₁ := pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) β.1.1 with hβ₁
  set β₂ := pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) β.1.1 with hβ₂
  have hβ₁s : IsSmoothForm (𝓡∂ (n + 1)) β₁ := β.1.2.1.pullback G.contMDiff_fold_inl
  have hβ₁d : Manifold.extDeriv (𝓡∂ (n + 1)) β₁ = 0 := by
    rw [hβ₁, extDeriv_pullback β.1.2.1 G.contMDiff_fold_inl, P.extDeriv_eq_zero β, pullback_zero]
  have h : P₂.classB q (res β) = P₂.classB q c := ((G₂.classB_repB q _).trans (hrB β)).symm
  cases q with
  | zero =>
    have he : β₂ = c.1.1 := (hres β).symm.trans (P₂.eq_of_classB_eq (res β) c h)
    refine ⟨β₁, hβ₁s, hβ₁d, fun z hz hzs => G.pullback_inl_bPart_eq_zero β.1.2 hz hzs, ?_,
      fun _ _ _ _ => rfl, fun q a₁ a₂ _ _ _ _ _ _ _ =>
        congrArg (fun η => P₁.wedgeIntegral β₁ a₁ + P₂.wedgeIntegral η a₂) he⟩
    exact ((G.pullback_seam₁ β.1.1).trans (G.pullback_seam₂ β.1.1).symm).trans (congrArg _ he)
  | succ l =>
    obtain ⟨μ₂, hμ₂, he⟩ := P₂.eq_add_extDeriv_of_classB_eq (res β) c h
    exact G.exists_isAdaptedB_of_eq_add c β hμ₂ ((hres β).symm.trans he)

/-- Each class of `H(M, ∂₁M)` is that of the first form of an adapted pair. -/
theorem exists_mem_adaptedPairsA {res : P.closedA p →ₗ[ℝ] P₁.closedA p}
    {rA : P.cohomologyA p →ₗ[ℝ] P₁.cohomologyA p}
    (hres : ∀ α, (res α).1.1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) α.1.1)
    (hrA : ∀ α, rA (P.classA p α) = P₁.classA p (res α)) (x : P.cohomologyA p) :
    ∃ w ∈ G.adaptedPairsA ((G₁.repA p).comp (rA.comp (P.classA p))), P.classA p w.1 = x := by
  obtain ⟨α, hα⟩ := classA_surjective P _ x
  obtain ⟨θ, hθ⟩ := G.exists_isAdaptedA G₁ hres hrA α
  exact ⟨(α, ⟨θ, hθ.1⟩), hθ, hα⟩

/-- Each class of `H(M, ∂₂M)` is that of the first form of an adapted pair. -/
theorem exists_mem_adaptedPairsB {res : P.closedB q →ₗ[ℝ] P₂.closedB q}
    {rB : P.cohomologyB q →ₗ[ℝ] P₂.cohomologyB q}
    (hres : ∀ β, (res β).1.1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) β.1.1)
    (hrB : ∀ β, rB (P.classB q β) = P₂.classB q (res β)) (y : P.cohomologyB q) :
    ∃ w ∈ G.adaptedPairsB ((G₂.repB q).comp (rB.comp (P.classB q))), P.classB q w.1 = y := by
  obtain ⟨β, hβ⟩ := classB_surjective P _ y
  obtain ⟨θ, hθ⟩ := G.exists_isAdaptedB G₂ hres hrB β
  exact ⟨(β, ⟨θ, hθ.1⟩), hθ, hβ⟩

/-- **Adapted pairs for `H(M, ∂₁M)`, linear in the class**: for a class with a representative
vanishing on the first piece they are the restrictions of one. -/
theorem exists_adaptedFormsA {res : P.closedA p →ₗ[ℝ] P₁.closedA p}
    {rA : P.cohomologyA p →ₗ[ℝ] P₁.cohomologyA p}
    (hres : ∀ α, (res α).1.1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) α.1.1)
    (hrA : ∀ α, rA (P.classA p α) = P₁.classA p (res α)) :
    ∃ (L : P.cohomologyA p →ₗ[ℝ] P.closedA p)
      (Θ : P.cohomologyA p →ₗ[ℝ] smoothForms (𝓡∂ (n + 1)) P₂.M p),
      (∀ x, P.classA p (L x) = x) ∧ (∀ x, G.IsAdaptedA (G₁.repA p (rA x)) (L x) (Θ x).1) ∧
      ∀ α : P.closedA p, pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) α.1.1 = 0 →
        pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) (L (P.classA p α)).1.1 = 0 ∧
        (Θ (P.classA p α)).1 =
          pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) (L (P.classA p α)).1.1 := by
  let c : P.closedA p →ₗ[ℝ] P₁.closedA p := (G₁.repA p).comp (rA.comp (P.classA p))
  have hzero : ∀ α ∈ LinearMap.ker res,
      pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) α.1.1 = 0 := fun α h => by
    rw [← hres, LinearMap.mem_ker.1 h]
    rfl
  obtain ⟨L, Θ, hL, hW, hV⟩ := exists_section_pairs (G.adaptedPairsA c)
    (P.classA p) (G.exists_mem_adaptedPairsA G₁ hres hrA) (LinearMap.ker res)
      G.restrictionInrA
  refine ⟨L, Θ, hL, fun x => ?_, fun α hα => ?_⟩
  · have h : G.IsAdaptedA (c (L x)) (L x) (Θ x).1 := hW x
    rwa [show c (L x) = G₁.repA p (rA x) from congrArg (fun y => G₁.repA p (rA y)) (hL x)] at h
  · have hker : α ∈ LinearMap.ker res :=
      LinearMap.mem_ker.2 (Subtype.ext (Subtype.ext ((hres α).trans hα)))
    have hc : c α = 0 := G.repA_eq_zero_of_pullback_eq_zero G₁ hres hrA hα
    obtain ⟨h₁, h₂⟩ := hV α hker (G.isAdaptedA_restriction hc hα)
    exact ⟨hzero _ h₁, congrArg Subtype.val h₂⟩

/-- **Adapted pairs for `H(M, ∂₂M)`, linear in the class**: for a class with a representative
vanishing on the second piece they are the restrictions of one. -/
theorem exists_adaptedFormsB {res : P.closedB q →ₗ[ℝ] P₂.closedB q}
    {rB : P.cohomologyB q →ₗ[ℝ] P₂.cohomologyB q}
    (hres : ∀ β, (res β).1.1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) β.1.1)
    (hrB : ∀ β, rB (P.classB q β) = P₂.classB q (res β)) :
    ∃ (L : P.cohomologyB q →ₗ[ℝ] P.closedB q)
      (Θ : P.cohomologyB q →ₗ[ℝ] smoothForms (𝓡∂ (n + 1)) P₁.M q),
      (∀ y, P.classB q (L y) = y) ∧ (∀ y, G.IsAdaptedB (G₂.repB q (rB y)) (L y) (Θ y).1) ∧
      ∀ β : P.closedB q, pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) β.1.1 = 0 →
        pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) (L (P.classB q β)).1.1 = 0 ∧
        (Θ (P.classB q β)).1 =
          pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) (L (P.classB q β)).1.1 := by
  let c : P.closedB q →ₗ[ℝ] P₂.closedB q := (G₂.repB q).comp (rB.comp (P.classB q))
  have hzero : ∀ β ∈ LinearMap.ker res,
      pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) β.1.1 = 0 := fun β h => by
    rw [← hres, LinearMap.mem_ker.1 h]
    rfl
  obtain ⟨L, Θ, hL, hW, hV⟩ := exists_section_pairs (G.adaptedPairsB c)
    (P.classB q) (G.exists_mem_adaptedPairsB G₂ hres hrB) (LinearMap.ker res)
      G.restrictionInlB
  refine ⟨L, Θ, hL, fun y => ?_, fun β hβ => ?_⟩
  · have h : G.IsAdaptedB (c (L y)) (L y) (Θ y).1 := hW y
    rwa [show c (L y) = G₂.repB q (rB y) from congrArg (fun z => G₂.repB q (rB z)) (hL y)] at h
  · have hker : β ∈ LinearMap.ker res :=
      LinearMap.mem_ker.2 (Subtype.ext (Subtype.ext ((hres β).trans hβ)))
    have hc : c β = 0 := G.repB_eq_zero_of_pullback_eq_zero G₂ hres hrB hβ
    obtain ⟨h₁, h₂⟩ := hV β hker (G.isAdaptedB_restriction hc hβ)
    exact ⟨hzero _ h₁, congrArg Subtype.val h₂⟩

end BoundaryGluing

end BVBFV
