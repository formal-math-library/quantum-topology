/-
Compatible identifications of the residual fields of a glued manifold.
-/
import Canon.Lemmas.FieldTheory.BVBFV.GluingExact
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Identifying the residual fields of a glued manifold

The residual fields of a glued manifold embed in those of the two pieces, preserving the pairings:
`a` goes to its restriction to the first piece and `b` to that to the second, and the other two
components are chosen so that the pairings add up and agree with extension by zero where that is
defined.

## Main results

* `BVBFV.exists_adapted_lift`: the linear algebra of choosing one such component.
* `BVBFV.BoundaryGluing.exists_seamPairing`: the pairing on the seam of classes of the pieces.
* `BVBFV.BoundaryGluing.exists_compatibleIdentification`: compatible identifications exist.
-/

open scoped Manifold ContDiff
open Manifold Manifold.LocalCohomology Module Set Function

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

/-- A linear map with prescribed values on `K` which, paired against the image of `r`, gives on
`N` a prescribed pairing: it exists when the latter vanishes on `N` against the kernel of `r`. -/
theorem exists_adapted_lift {A A' B B' : Type*} [AddCommGroup A] [Module ℝ A] [AddCommGroup A']
    [Module ℝ A'] [AddCommGroup B] [Module ℝ B] [AddCommGroup B'] [Module ℝ B']
    (r : B →ₗ[ℝ] B') (Q : B →ₗ[ℝ] A →ₗ[ℝ] ℝ) (Q' : B' →ₗ[ℝ] A' →ₗ[ℝ] ℝ)
    (hQ' : Surjective Q'.flip) {K N : Submodule ℝ A} (hKN : K ≤ N) (τ₀ : K →ₗ[ℝ] A')
    (h₀ : ∀ (a : K) b, Q' (r b) (τ₀ a) = Q b a)
    (hN : ∀ a ∈ N, ∀ b, r b = 0 → Q b a = 0) :
    ∃ τ : A →ₗ[ℝ] A', (∀ a : K, τ a = τ₀ a) ∧ ∀ a ∈ N, ∀ b, Q' (r b) (τ a) = Q b a := by
  obtain ⟨s, hs⟩ := Q'.flip.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hQ')
  obtain ⟨e, he⟩ :=
    r.rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict r)
  obtain ⟨T, hT⟩ := (LinearMap.range r).exists_isCompl
  obtain ⟨C, hC⟩ := K.exists_isCompl
  set E : B' →ₗ[ℝ] B := e.comp ((LinearMap.range r).projectionOnto T hT)
  set τ₁ : A →ₗ[ℝ] A' := s.comp ((Q.comp E).flip)
  have h₁ : ∀ a ∈ N, ∀ b, Q' (r b) (τ₁ a) = Q b a := by
    intro a ha b
    have e₁ : ∀ φ : B' →ₗ[ℝ] ℝ, ∀ y, Q' y (s φ) = φ y := fun φ y =>
      LinearMap.congr_fun (LinearMap.congr_fun hs φ) y
    have e₂ : r (E (r b) - b) = 0 := by
      have := congrArg Subtype.val (LinearMap.congr_fun he ⟨r b, LinearMap.mem_range_self r b⟩)
      simp only [LinearMap.comp_apply, LinearMap.codRestrict_apply, LinearMap.id_coe, id_eq]
        at this
      rw [map_sub, sub_eq_zero]
      simp only [E, LinearMap.comp_apply,
        Submodule.projectionOnto_apply_of_mem_left hT (LinearMap.mem_range_self r b)]
      exact this
    have h := hN a ha _ e₂
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at h
    exact (e₁ _ _).trans h
  refine ⟨τ₀.comp (K.projectionOnto C hC) +
    τ₁.comp (C.subtype.comp (C.projectionOnto K hC.symm)), fun a => ?_, fun a ha b => ?_⟩
  · simp [Submodule.projectionOnto_apply_of_mem_left hC a.2,
      Submodule.projectionOnto_apply_of_mem_right hC.symm a.2]
  · have hsum : (K.projectionOnto C hC a : A) + C.projectionOnto K hC.symm a = a :=
      Submodule.projection_add_projection_eq_self hC a
    have hc : (C.projectionOnto K hC.symm a : A) ∈ N := by
      have := N.sub_mem ha (hKN (K.projectionOnto C hC a).2)
      rwa [← eq_sub_of_add_eq' hsum] at this
    simp only [LinearMap.add_apply, LinearMap.comp_apply, Submodule.subtype_apply, map_add, h₀,
      h₁ _ hc]
    rw [← map_add, hsum]

/-- A linear choice of preimages in a subspace of the points of its image. -/
theorem exists_image_section {A B : Type*} [AddCommMonoid A] [Module ℝ A] [AddCommGroup B]
    [Module ℝ B] (f : A →ₗ[ℝ] B) (S : Submodule ℝ A) :
    ∃ s : LinearMap.range (f.comp S.subtype) →ₗ[ℝ] S, ∀ b, f (s b : A) = b.1 := by
  obtain ⟨s, hs⟩ := (f.comp S.subtype).rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_rangeRestrict _)
  exact ⟨s, fun b => congrArg Subtype.val (LinearMap.congr_fun hs b)⟩

section residualMap

variable {n : ℕ} {P P' : PolarisedManifold n}
  (r : ∀ p, P.cohomologyA p →ₗ[ℝ] P'.cohomologyA p)
  (s : ∀ q, P.cohomologyB q →ₗ[ℝ] P'.cohomologyB q)

/-- The map of residual fields given by maps of the two cohomologies. -/
def residualMap (g : ℤ) : ResidualFields P g →ₗ[ℝ] ResidualFields P' g :=
  LinearMap.prodMap
    (LinearMap.pi fun k : {k : ℕ // (k : ℤ) = 1 - g} => (r k.1).comp
      (LinearMap.proj (R := ℝ) (φ := fun k : {k : ℕ // (k : ℤ) = 1 - g} => P.cohomologyA k.1) k))
    (LinearMap.pi fun k : {k : ℕ // (k : ℤ) = (n : ℤ) - 1 - g} => (s k.1).comp
      (LinearMap.proj (R := ℝ)
        (φ := fun k : {k : ℕ // (k : ℤ) = (n : ℤ) - 1 - g} => P.cohomologyB k.1) k))

theorem residualMap_residualA (p : ℕ) (x : P.cohomologyA p) :
    residualMap r s (1 - p) (residualA P p x) = residualA P' p (r p x) := by
  refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
  · obtain rfl : k = ⟨p, by ring⟩ := Subsingleton.elim _ _
    show r p (Pi.single (M := fun k : {k : ℕ // (k : ℤ) = 1 - (1 - (p : ℤ))} => P.cohomologyA k.1)
      ⟨p, by ring⟩ x ⟨p, by ring⟩) = Pi.single (M := fun k : {k : ℕ // (k : ℤ) = 1 - (1 - (p : ℤ))}
        => P'.cohomologyA k.1) ⟨p, by ring⟩ (r p x) ⟨p, by ring⟩
    rw [Pi.single_eq_same, Pi.single_eq_same]
  · exact map_zero (s k.1)

theorem residualMap_residualB (q : ℕ) (y : P.cohomologyB q) :
    residualMap r s ((n : ℤ) - 1 - q) (residualB P q y) = residualB P' q (s q y) := by
  refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
  · exact map_zero (r k.1)
  · obtain rfl : k = ⟨q, by ring⟩ := Subsingleton.elim _ _
    show s q (Pi.single (M := fun k : {k : ℕ // (k : ℤ) = (n : ℤ) - 1 - ((n : ℤ) - 1 - q)} =>
      P.cohomologyB k.1) ⟨q, by ring⟩ y ⟨q, by ring⟩) = Pi.single (M := fun k : {k : ℕ //
        (k : ℤ) = (n : ℤ) - 1 - ((n : ℤ) - 1 - q)} => P'.cohomologyB k.1) ⟨q, by ring⟩ (s q y)
        ⟨q, by ring⟩
    rw [Pi.single_eq_same, Pi.single_eq_same]

end residualMap

variable {n : ℕ}

theorem componentA_residualA (P : PolarisedManifold n) (p : ℕ) (x : P.cohomologyA p) :
    componentA P p (residualA P p x) = x := by
  refine Eq.trans ?_ (compA_residualA_self P p x)
  rw [compA, dif_pos (by ring)]
  rfl

theorem componentB_residualB (P : PolarisedManifold n) (q : ℕ) (y : P.cohomologyB q) :
    componentB P q (residualB P q y) = y := by
  refine Eq.trans ?_ (compB_residualB_self P q y)
  rw [compB, dif_pos (by ring)]
  rfl

/-- The BV pairing on classes of the two kinds. -/
theorem IsResidualPairing.apply_classes {P : PolarisedManifold n}
    {b : ∀ g h, ResidualFields P g →ₗ[ℝ] ResidualFields P h →ₗ[ℝ] ℝ}
    (hb : IsResidualPairing P b) {p q : ℕ} (x : P.cohomologyA p) (y : P.cohomologyB q) :
    b ((n : ℤ) - 1 - q) (1 - p) (residualB P q y) (residualA P p x) =
      (-1) ^ (1 + n * (1 + p)) * classPairing P p q y x := by
  obtain ⟨α, rfl⟩ := classA_surjective P _ x
  obtain ⟨β, rfl⟩ := classB_surjective P _ y
  rw [classPairing_apply]
  exact hb.2.2.2.2 p q α β

/-- Every form on `H(M, ∂₂M)` is the pairing with a class of `H(M, ∂₁M)`. -/
theorem surjective_classPairing_flip (P : PolarisedManifold n) {p q : ℕ} (hpq : q + p = n + 1) :
    Surjective (classPairing P p q).flip :=
  have := P.finiteDimensional_cohomologyB q
  LinearMap.flip_surjective_iff₁.2 <| (injective_iff_map_eq_zero _).2 fun y hy =>
    eq_zero_of_classPairing_right P hpq y fun x => by rw [hy, LinearMap.zero_apply]

/-- Every form on `H(M, ∂₁M)` is the pairing with a class of `H(M, ∂₂M)`. -/
theorem surjective_classPairing (P : PolarisedManifold n) {p q : ℕ} (hpq : q + p = n + 1) :
    Surjective (classPairing P p q) :=
  have := P.finiteDimensional_cohomologyA p
  LinearMap.flip_surjective_iff₁ (B := (classPairing P p q).flip) |>.2 <|
    (injective_iff_map_eq_zero _).2 fun x hx =>
      eq_zero_of_classPairing_left P hpq x fun y => LinearMap.congr_fun hx y

namespace BoundaryGluing

variable {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P) {p q : ℕ}

/-- A form which pulls back to zero at a point where the map preserves orientations vanishes at
the image. -/
theorem eq_zero_of_pullback {X Y : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [IsManifold (𝓡 n) ∞ X] [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y] [IsManifold (𝓡 n) ∞ Y]
    {oX : Manifold.Orientation (𝓡 n) X} {oY : Manifold.Orientation (𝓡 n) Y} {f : X → Y} {x : X}
    (hf : oX.PreservesAt oY f x) {a : (y : Y) → TangentSpace (𝓡 n) y [⋀^Fin p]→L[ℝ] ℝ}
    (h : pullback (𝓡 n) (𝓡 n) f a x = 0) : a (f x) = 0 := by
  obtain ⟨L, hL, -⟩ := hf
  ext v
  have hv : v = fun i => mfderiv (𝓡 n) (𝓡 n) f x (L.symm (v i)) :=
    funext fun i => by rw [← hL, L.apply_symm_apply]
  rw [hv, ← pullback_apply (I := 𝓡 n) (I' := 𝓡 n) f a x (fun i => L.symm (v i)), h]
  rfl

/-- A closed form relative to `∂₁M` which vanishes on the first piece restricts to one on the
second relative to `∂₁M₂`. -/
theorem pullback_inr_mem_of_inl_eq_zero (α : P.closedA p)
    (h : pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) α.1.1 = 0) :
    pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) α.1.1 ∈
      relativeForms (𝓡∂ (n + 1)) P₂.M (𝓡 n) P₂.incl P₂.aPart p := by
  refine ⟨α.1.2.1.pullback G.contMDiff_fold_inr, fun z hz => ?_⟩
  by_cases hzs : z ∈ range G.seam₂
  · obtain ⟨x, rfl⟩ := hzs
    refine eq_zero_of_pullback (G.seam₂_spec.2.2.1 x) ?_
    rw [← pullback_comp (P₂.smooth_incl.mdifferentiable (by simp))
      (G.seam₂_spec.1.mdifferentiable (by simp)), G.pullback_seam₂, ← G.pullback_seam₁, h,
      pullback_zero]
    rfl
  · exact G.pullback_inr_aPart_eq_zero α.1.2 hz hzs

/-- A closed form relative to `∂₂M` which vanishes on the second piece restricts to one on the
first relative to `∂₂M₁`. -/
theorem pullback_inl_mem_of_inr_eq_zero (β : P.closedB q)
    (h : pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) β.1.1 = 0) :
    pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) β.1.1 ∈
      relativeForms (𝓡∂ (n + 1)) P₁.M (𝓡 n) P₁.incl P₁.bPart q := by
  refine ⟨β.1.2.1.pullback G.contMDiff_fold_inl, fun z hz => ?_⟩
  by_cases hzs : z ∈ range G.seam₁
  · obtain ⟨x, rfl⟩ := hzs
    refine eq_zero_of_pullback (G.seam₁_spec.2.2.1 x) ?_
    rw [← pullback_comp (P₁.smooth_incl.mdifferentiable (by simp))
      (G.seam₁_spec.1.mdifferentiable (by simp)), G.pullback_seam₁, ← G.pullback_seam₂, h,
      pullback_zero]
    rfl
  · exact G.pullback_inl_bPart_eq_zero β.1.2 hz hzs

/-- The classes relative to `∂₁M` with a representative vanishing on the first piece go linearly
to classes on the second piece, by restricting such a representative. -/
theorem exists_zeroExtensionA {res : P.closedA p →ₗ[ℝ] P₁.closedA p}
    (hres : ∀ α, (res α).1.1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) α.1.1) :
    ∃ τ₀ : LinearMap.range ((P.classA p).comp (LinearMap.ker res).subtype) →ₗ[ℝ]
        P₂.cohomologyA p,
      ∀ a, ∃ (α : P.closedA p) (α₂ : P₂.closedA p),
        pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) α.1.1 = 0 ∧
        α₂.1.1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) α.1.1 ∧
        τ₀ a = P₂.classA p α₂ ∧ P.classA p α = a.1 := by
  have hsec := exists_image_section (P.classA p) (LinearMap.ker res)
  obtain ⟨s, hs⟩ := hsec
  have h0 : ∀ α : LinearMap.ker res,
      pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) α.1.1.1 = 0 := fun α => by
    rw [← hres, LinearMap.mem_ker.1 α.2]
    rfl
  have hd : ∀ α : P.closedA p, Manifold.extDeriv (𝓡∂ (n + 1))
      (pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) α.1.1) = 0 := fun α => by
    rw [extDeriv_pullback α.1.2.1 G.contMDiff_fold_inr, P.extDeriv_eq_zero α, pullback_zero]
  let res₂ : LinearMap.ker res →ₗ[ℝ] P₂.closedA p :=
    { toFun := fun α => ⟨⟨_, G.pullback_inr_mem_of_inl_eq_zero α.1 (h0 α)⟩,
        LinearMap.mem_ker.2 (hd α.1)⟩
      map_add' := fun α α' => Subtype.ext (Subtype.ext
        (pullback_add (G.fold ∘ Sum.inr) α.1.1.1 α'.1.1.1))
      map_smul' := fun t α => Subtype.ext (Subtype.ext
        (pullback_smul (G.fold ∘ Sum.inr) t α.1.1.1)) }
  exact ⟨(P₂.classA p).comp (res₂.comp s), fun a => ⟨(s a).1, res₂ (s a), h0 (s a), rfl, rfl,
    hs a⟩⟩

/-- The classes relative to `∂₂M` with a representative vanishing on the second piece go linearly
to classes on the first piece, by restricting such a representative. -/
theorem exists_zeroExtensionB {res : P.closedB q →ₗ[ℝ] P₂.closedB q}
    (hres : ∀ β, (res β).1.1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) β.1.1) :
    ∃ σ₀ : LinearMap.range ((P.classB q).comp (LinearMap.ker res).subtype) →ₗ[ℝ]
        P₁.cohomologyB q,
      ∀ b, ∃ (β : P.closedB q) (β₁ : P₁.closedB q),
        pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) β.1.1 = 0 ∧
        β₁.1.1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) β.1.1 ∧
        σ₀ b = P₁.classB q β₁ ∧ P.classB q β = b.1 := by
  have hsec := exists_image_section (P.classB q) (LinearMap.ker res)
  obtain ⟨s, hs⟩ := hsec
  have h0 : ∀ β : LinearMap.ker res,
      pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) β.1.1.1 = 0 := fun β => by
    rw [← hres, LinearMap.mem_ker.1 β.2]
    rfl
  have hd : ∀ β : P.closedB q, Manifold.extDeriv (𝓡∂ (n + 1))
      (pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) β.1.1) = 0 := fun β => by
    rw [extDeriv_pullback β.1.2.1 G.contMDiff_fold_inl, P.extDeriv_eq_zero β, pullback_zero]
  let res₁ : LinearMap.ker res →ₗ[ℝ] P₁.closedB q :=
    { toFun := fun β => ⟨⟨_, G.pullback_inl_mem_of_inr_eq_zero β.1 (h0 β)⟩,
        LinearMap.mem_ker.2 (hd β.1)⟩
      map_add' := fun β β' => Subtype.ext (Subtype.ext
        (pullback_add (G.fold ∘ Sum.inl) β.1.1.1 β'.1.1.1))
      map_smul' := fun t β => Subtype.ext (Subtype.ext
        (pullback_smul (G.fold ∘ Sum.inl) t β.1.1.1)) }
  exact ⟨(P₁.classB q).comp (res₁.comp s), fun b => ⟨(s b).1, res₁ (s b), h0 (s b), rfl, rfl,
    hs b⟩⟩

/-- **The pairing of classes on the seam**: `∫_Σ β₂ ∧ α₁` depends only on the classes. -/
theorem exists_seamPairing (p q : ℕ) :
    ∃ S : P₂.cohomologyB q →ₗ[ℝ] P₁.cohomologyA p →ₗ[ℝ] ℝ,
      ∀ (β : P₂.closedB q) (α : P₁.closedA p), S (P₂.classB q β) (P₁.classA p α) =
        integral (𝓡 n) G.seamOrientation
          (wedgeForms (pullback (𝓡 n) (𝓡∂ (n + 1)) (P₂.incl ∘ G.seam₂) β.1.1)
            (pullback (𝓡 n) (𝓡∂ (n + 1)) (P₁.incl ∘ G.seam₁) α.1.1)) := by
  by_cases hpq : q + p = n
  swap
  · refine ⟨0, fun β α => ?_⟩
    rw [integral, dif_neg (by rw [finrank_euclideanSpace_fin]; omega)]
    rfl
  have hdim : q + p = finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [finrank_euclideanSpace_fin]; exact hpq
  have hs₁ : ∀ {m} (α : P₁.closedA m),
      IsSmoothForm (𝓡 n) (pullback (𝓡 n) (𝓡∂ (n + 1)) (P₁.incl ∘ G.seam₁) α.1.1) :=
    fun α => α.1.2.1.pullback G.contMDiff_incl_seam₁
  have hs₂ : ∀ {m} (β : P₂.closedB m),
      IsSmoothForm (𝓡 n) (pullback (𝓡 n) (𝓡∂ (n + 1)) (P₂.incl ∘ G.seam₂) β.1.1) :=
    fun β => β.1.2.1.pullback G.contMDiff_incl_seam₂
  have hd₁ : ∀ α : P₁.closedA p, Manifold.extDeriv (𝓡 n)
      (pullback (𝓡 n) (𝓡∂ (n + 1)) (P₁.incl ∘ G.seam₁) α.1.1) = 0 := fun α => by
    rw [extDeriv_pullback α.1.2.1 G.contMDiff_incl_seam₁, P₁.extDeriv_eq_zero α, pullback_zero]
  have hd₂ : ∀ β : P₂.closedB q, Manifold.extDeriv (𝓡 n)
      (pullback (𝓡 n) (𝓡∂ (n + 1)) (P₂.incl ∘ G.seam₂) β.1.1) = 0 := fun β => by
    rw [extDeriv_pullback β.1.2.1 G.contMDiff_incl_seam₂, P₂.extDeriv_eq_zero β, pullback_zero]
  have e₁ : ∀ α α' : P₁.closedA p,
      pullback (𝓡 n) (𝓡∂ (n + 1)) (P₁.incl ∘ G.seam₁) (α + α').1.1 =
        pullback (𝓡 n) (𝓡∂ (n + 1)) (P₁.incl ∘ G.seam₁) α.1.1 +
          pullback (𝓡 n) (𝓡∂ (n + 1)) (P₁.incl ∘ G.seam₁) α'.1.1 :=
    fun α α' => pullback_add (P₁.incl ∘ G.seam₁) α.1.1 α'.1.1
  have e₂ : ∀ β β' : P₂.closedB q,
      pullback (𝓡 n) (𝓡∂ (n + 1)) (P₂.incl ∘ G.seam₂) (β + β').1.1 =
        pullback (𝓡 n) (𝓡∂ (n + 1)) (P₂.incl ∘ G.seam₂) β.1.1 +
          pullback (𝓡 n) (𝓡∂ (n + 1)) (P₂.incl ∘ G.seam₂) β'.1.1 :=
    fun β β' => pullback_add (P₂.incl ∘ G.seam₂) β.1.1 β'.1.1
  have c₁ : ∀ (c : ℝ) (α : P₁.closedA p),
      pullback (𝓡 n) (𝓡∂ (n + 1)) (P₁.incl ∘ G.seam₁) (c • α).1.1 =
        c • pullback (𝓡 n) (𝓡∂ (n + 1)) (P₁.incl ∘ G.seam₁) α.1.1 :=
    fun c α => pullback_smul (P₁.incl ∘ G.seam₁) c α.1.1
  have c₂ : ∀ (c : ℝ) (β : P₂.closedB q),
      pullback (𝓡 n) (𝓡∂ (n + 1)) (P₂.incl ∘ G.seam₂) (c • β).1.1 =
        c • pullback (𝓡 n) (𝓡∂ (n + 1)) (P₂.incl ∘ G.seam₂) β.1.1 :=
    fun c β => pullback_smul (P₂.incl ∘ G.seam₂) c β.1.1
  let F : P₂.closedB q →ₗ[ℝ] P₁.closedA p →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ
    (fun β α => LocalCohomology.pairing G.seamOrientation
      (pullback (𝓡 n) (𝓡∂ (n + 1)) (P₂.incl ∘ G.seam₂) β.1.1)
      (pullback (𝓡 n) (𝓡∂ (n + 1)) (P₁.incl ∘ G.seam₁) α.1.1))
    (fun β β' α => by
      rw [e₂]; exact integral_wedgeForms_add_left _ (hs₂ β) (hs₂ β') (hs₁ α))
    (fun c β α => by rw [c₂]; exact pairing_smul_left G.seamOrientation hdim c _ _)
    (fun β α α' => by
      rw [e₁]; exact integral_wedgeForms_add_right _ (hs₂ β) (hs₁ α) (hs₁ α'))
    (fun c β α => by rw [c₁]; exact pairing_smul_right G.seamOrientation hdim c _ _)
  refine PolarisedManifold.exists_descend (Submodule.mkQ_surjective _)
    (Submodule.mkQ_surjective _) F (fun β hβ α => ?_) fun α hα β => ?_
  · have hβ' := (Submodule.Quotient.mk_eq_zero _ (x := β)).1 hβ
    cases q with
    | zero =>
      refine BoundaryKernel.integral_eq_zero _ fun x => BoundaryKernel.wedgeForms_eq_zero_left ?_
      rw [show β.1.1 = 0 from (Submodule.mem_bot ℝ).1 hβ', pullback_zero]
      rfl
    | succ l =>
      obtain ⟨⟨lam, hlam⟩, hd⟩ := hβ'
      have h := G.seam_stokes (L' := pullback (𝓡 n) (𝓡∂ (n + 1)) (P₂.incl ∘ G.seam₂) β.1.1)
        (N' := 0) (show l + p + 1 = n by omega) (hlam.1.pullback G.contMDiff_incl_seam₂)
        (hs₁ α) (by rw [extDeriv_pullback hlam.1 G.contMDiff_incl_seam₂]; exact congrArg _ hd)
        (hd₁ α)
      rw [BoundaryKernel.integral_eq_zero G.seamOrientation
        (α := wedgeForms _ (0 : (x : G.S) → TangentSpace (𝓡 n) x [⋀^Fin (p + 1)]→L[ℝ] ℝ))
        fun x => BoundaryKernel.wedgeForms_eq_zero_right rfl, mul_zero, add_zero] at h
      exact h
  · have hα' := (Submodule.Quotient.mk_eq_zero _ (x := α)).1 hα
    cases p with
    | zero =>
      refine BoundaryKernel.integral_eq_zero _ fun x => BoundaryKernel.wedgeForms_eq_zero_right ?_
      rw [show α.1.1 = 0 from (Submodule.mem_bot ℝ).1 hα', pullback_zero]
      rfl
    | succ m =>
      obtain ⟨⟨mu, hmu⟩, hd⟩ := hα'
      have h := G.seam_stokes (L' := 0)
        (N' := pullback (𝓡 n) (𝓡∂ (n + 1)) (P₁.incl ∘ G.seam₁) α.1.1)
        (show q + m + 1 = n by omega) (hs₂ β) (hmu.1.pullback G.contMDiff_incl_seam₁) (hd₂ β)
        (by rw [extDeriv_pullback hmu.1 G.contMDiff_incl_seam₁]; exact congrArg _ hd)
      rw [BoundaryKernel.integral_eq_zero G.seamOrientation
        (α := wedgeForms (0 : (x : G.S) → TangentSpace (𝓡 n) x [⋀^Fin (q + 1)]→L[ℝ] ℝ) _)
        fun x => BoundaryKernel.wedgeForms_eq_zero_left rfl, zero_add, mul_eq_zero] at h
      exact h.resolve_left (pow_ne_zero _ (by norm_num))

/-- The second component of the image of a class of `H(M, ∂₁M)`, chosen with the given values on
the classes extended by zero and so that the pairings agree on those dying on the first piece. -/
theorem exists_adaptedA {res : P.closedA p →ₗ[ℝ] P₁.closedA p}
    {rA : P.cohomologyA p →ₗ[ℝ] P₁.cohomologyA p}
    (hres : ∀ α, (res α).1.1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) α.1.1)
    (hrA : ∀ α, rA (P.classA p α) = P₁.classA p (res α))
    {resB : ∀ q, P.closedB q →ₗ[ℝ] P₂.closedB q} {rB : ∀ q, P.cohomologyB q →ₗ[ℝ] P₂.cohomologyB q}
    (hresB : ∀ q β, (resB q β).1.1 =
      pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) β.1.1)
    (hrB : ∀ q β, rB q (P.classB q β) = P₂.classB q (resB q β))
    {K : Submodule ℝ (P.cohomologyA p)} (hK : K ≤ LinearMap.ker rA)
    (τ₀ : K →ₗ[ℝ] P₂.cohomologyA p)
    (hτ₀ : ∀ a : K, ∃ (α : P.closedA p) (α₂ : P₂.closedA p),
      pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) α.1.1 = 0 ∧
      α₂.1.1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) α.1.1 ∧
      τ₀ a = P₂.classA p α₂ ∧ P.classA p α = a.1) :
    ∃ τ : P.cohomologyA p →ₗ[ℝ] P₂.cohomologyA p, (∀ a : K, τ a.1 = τ₀ a) ∧
      ∀ q, ∀ a ∈ LinearMap.ker rA, ∀ b,
        classPairing P₂ p q (rB q b) (τ a) = classPairing P p q b a := by
  by_cases hp : p ≤ n + 1
  swap
  · refine ⟨0, fun a => (P₂.cohomologyA_eq_zero (by omega) _).symm, fun q a _ b => ?_⟩
    rw [classPairing_eq_zero P₂ (by omega), classPairing_eq_zero P (by omega)]
    rfl
  refine (exists_adapted_lift (rB (n + 1 - p)) (classPairing P p (n + 1 - p))
    (classPairing P₂ p (n + 1 - p)) (surjective_classPairing_flip P₂ (by omega)) hK
    τ₀ (fun a b => ?_) fun a ha b hb' => ?_).imp fun τ hτ => ⟨hτ.1, fun q a ha b => ?_⟩
  · obtain ⟨β, rfl⟩ := classB_surjective P _ b
    obtain ⟨α, α₂, hα, hα₂, hτa, hαa⟩ := hτ₀ a
    refine (congrArg₂ (fun y x => classPairing P₂ p _ y x) (hrB _ β) hτa).trans
      ((classPairing_apply P₂ _ _).trans (Eq.trans ?_
        ((classPairing_apply P β α).symm.trans
          (congrArg (classPairing P p _ (P.classB _ β)) hαa))))
    rw [hresB, hα₂, G.wedgeIntegral_eq_add β.1.2.1 α.1.2.1,
      P₁.wedgeIntegral_eq_zero_right _ hα, zero_add]
  · obtain ⟨β, rfl⟩ := classB_surjective P _ b
    obtain ⟨α, rfl⟩ := classA_surjective P _ a
    rw [classPairing_apply]
    refine G.wedgeIntegral_eq_zero_of_exact (by omega) β α ?_ ?_
    · rw [← hresB]
      exact (Submodule.Quotient.mk_eq_zero _ (x := resB _ β)).1 ((hrB _ β).symm.trans hb')
    · rw [← hres]
      exact (Submodule.Quotient.mk_eq_zero _ (x := res α)).1
        ((hrA α).symm.trans (LinearMap.mem_ker.1 ha))
  · by_cases hq : q = n + 1 - p
    · subst hq; exact hτ.2 a ha b
    · rw [classPairing_eq_zero P₂ (by omega), classPairing_eq_zero P (by omega)]
      rfl

/-- The first component of the image of a class of `H(M, ∂₂M)`, chosen with the given values on
the classes extended by zero and so that the pairings add up. -/
theorem exists_adaptedB {resA : ∀ p, P.closedA p →ₗ[ℝ] P₁.closedA p}
    {rA : ∀ p, P.cohomologyA p →ₗ[ℝ] P₁.cohomologyA p}
    (hresA : ∀ p α, (resA p α).1.1 =
      pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) α.1.1)
    (hrA : ∀ p α, rA p (P.classA p α) = P₁.classA p (resA p α))
    (rB : P.cohomologyB q →ₗ[ℝ] P₂.cohomologyB q)
    (τ : ∀ p, P.cohomologyA p →ₗ[ℝ] P₂.cohomologyA p)
    (hτ : ∀ p, ∀ a ∈ LinearMap.ker (rA p), ∀ b,
      classPairing P₂ p q (rB b) (τ p a) = classPairing P p q b a)
    {K : Submodule ℝ (P.cohomologyB q)} (hK : K ≤ LinearMap.ker rB)
    (σ₀ : K →ₗ[ℝ] P₁.cohomologyB q)
    (hσ₀ : ∀ b : K, ∃ (β : P.closedB q) (β₁ : P₁.closedB q),
      pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) β.1.1 = 0 ∧
      β₁.1.1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) β.1.1 ∧
      σ₀ b = P₁.classB q β₁ ∧ P.classB q β = b.1) :
    ∃ σ : P.cohomologyB q →ₗ[ℝ] P₁.cohomologyB q, (∀ b : K, σ b.1 = σ₀ b) ∧
      ∀ p b a, classPairing P₁ p q (σ b) (rA p a) + classPairing P₂ p q (rB b) (τ p a) =
        classPairing P p q b a := by
  by_cases hq : q ≤ n + 1
  swap
  · refine ⟨0, fun a => (P₁.cohomologyB_eq_zero (by omega) _).symm, fun p b a => ?_⟩
    rw [classPairing_eq_zero P₁ (by omega), classPairing_eq_zero P₂ (by omega),
      classPairing_eq_zero P (by omega)]
    simp
  refine (exists_adapted_lift (rA (n + 1 - q))
    (classPairing P (n + 1 - q) q -
      (classPairing P₂ (n + 1 - q) q).compl₁₂ rB (τ (n + 1 - q))).flip
    (classPairing P₁ (n + 1 - q) q).flip (surjective_classPairing P₁ (by omega))
    (N := ⊤) (K := K) le_top
    σ₀ (fun b a => ?_) fun b _ a ha => ?_).imp fun σ hσ => ⟨hσ.1, fun p b a => ?_⟩
  · obtain ⟨α, rfl⟩ := classA_surjective P _ a
    obtain ⟨β, β₁, hβ, hβ₁, hσb, hβb⟩ := hσ₀ b
    have e₁ := (congrArg₂ (fun y x => classPairing P₁ _ q y x) hσb (hrA _ α)).trans
      (classPairing_apply P₁ _ _)
    have e₂ : classPairing P₂ _ q (rB b.1) (τ (n + 1 - q) (P.classA _ α)) = 0 := by
      rw [LinearMap.mem_ker.1 (hK b.2), map_zero, LinearMap.zero_apply]
    have e₃ := (congrArg (fun y => classPairing P _ q y (P.classA _ α)) hβb).symm.trans
      (classPairing_apply P β α)
    refine e₁.trans (Eq.trans ?_ ((congrArg₂ (· - ·) e₃ e₂).trans (sub_zero _)).symm)
    rw [hresA, hβ₁, G.wedgeIntegral_eq_add β.1.2.1 α.1.2.1,
      P₂.wedgeIntegral_eq_zero_left _ hβ, add_zero]
  · simp only [LinearMap.flip_apply, LinearMap.sub_apply, LinearMap.compl₁₂_apply]
    rw [hτ _ a (LinearMap.mem_ker.2 ha), sub_self]
  · by_cases hp : p = n + 1 - q
    · subst hp
      have h := hσ.2 b Submodule.mem_top a
      simp only [LinearMap.flip_apply, LinearMap.sub_apply, LinearMap.compl₁₂_apply] at h
      rw [h, sub_add_cancel]
    · rw [classPairing_eq_zero P₁ (by omega), classPairing_eq_zero P₂ (by omega),
        classPairing_eq_zero P (by omega)]
      simp

omit G in
/-- The map given by the four maps of classes preserves the pairings and the kinds of classes,
when the pairings of the pieces add up. -/
theorem residualMap_spec {b₁ : ∀ g h, ResidualFields P₁ g →ₗ[ℝ] ResidualFields P₁ h →ₗ[ℝ] ℝ}
    {b₂ : ∀ g h, ResidualFields P₂ g →ₗ[ℝ] ResidualFields P₂ h →ₗ[ℝ] ℝ}
    {b : ∀ g h, ResidualFields P g →ₗ[ℝ] ResidualFields P h →ₗ[ℝ] ℝ}
    (hb₁ : IsResidualPairing P₁ b₁) (hb₂ : IsResidualPairing P₂ b₂) (hb : IsResidualPairing P b)
    (rA : ∀ p, P.cohomologyA p →ₗ[ℝ] P₁.cohomologyA p)
    (rB : ∀ q, P.cohomologyB q →ₗ[ℝ] P₂.cohomologyB q)
    (τ : ∀ p, P.cohomologyA p →ₗ[ℝ] P₂.cohomologyA p)
    (σ : ∀ q, P.cohomologyB q →ₗ[ℝ] P₁.cohomologyB q)
    (hσ : ∀ q p b a, classPairing P₁ p q (σ q b) (rA p a) +
      classPairing P₂ p q (rB q b) (τ p a) = classPairing P p q b a) :
    let Φ : ∀ g, ResidualFields P g →ₗ[ℝ] PairResidual P₁ P₂ g := fun g =>
      (residualMap rA σ g).prod (residualMap τ rB g)
    (∀ g h v w, pairForm b₁ b₂ g h (Φ g v) (Φ h w) = b g h v w) ∧
      (∀ g v, v.2 = 0 → (Φ g v).1.2 = 0 ∧ (Φ g v).2.2 = 0) ∧
      (∀ g v, v.1 = 0 → (Φ g v).1.1 = 0 ∧ (Φ g v).2.1 = 0) ∧
      (∀ (p : ℕ) x, Φ (1 - p) (residualA P p x) =
        (residualA P₁ p (rA p x), residualA P₂ p (τ p x))) ∧
      ∀ (q : ℕ) y, Φ ((n : ℤ) - 1 - q) (residualB P q y) =
        (residualB P₁ q (σ q y), residualB P₂ q (rB q y)) := by
  intro Φ
  have hΦA : ∀ (p : ℕ) x, Φ (1 - p) (residualA P p x) =
      (residualA P₁ p (rA p x), residualA P₂ p (τ p x)) := fun p x =>
    Prod.ext (residualMap_residualA rA σ p x) (residualMap_residualA τ rB p x)
  have hΦB : ∀ (q : ℕ) y, Φ ((n : ℤ) - 1 - q) (residualB P q y) =
      (residualB P₁ q (σ q y), residualB P₂ q (rB q y)) := fun q y =>
    Prod.ext (residualMap_residualB rA σ q y) (residualMap_residualB τ rB q y)
  have hpair : IsResidualPairing P fun g h => (pairForm b₁ b₂ g h).compl₁₂ (Φ g) (Φ h) := by
    refine ⟨fun g h v w => ?_, fun g h hgh => ?_, fun p p' x y => ?_, fun q q' x y => ?_,
      fun p q α β => ?_⟩
    · simp [pairForm, hb₁.1 g h (Φ g v).1 (Φ h w).1, hb₂.1 g h (Φ g v).2 (Φ h w).2]
    · refine LinearMap.ext fun v => LinearMap.ext fun w => ?_
      simp [pairForm, hb₁.2.1 g h hgh, hb₂.2.1 g h hgh]
    · simp [pairForm, hΦA, hb₁.2.2.1, hb₂.2.2.1]
    · simp [pairForm, hΦB, hb₁.2.2.2.1, hb₂.2.2.2.1]
    · simp only [pairForm, LinearMap.compl₁₂_apply, LinearMap.add_apply, hΦA, hΦB,
        LinearMap.fst_apply, LinearMap.snd_apply, hb₁.apply_classes, hb₂.apply_classes]
      rw [← mul_add, hσ, classPairing_apply]
  refine ⟨fun g h v w => ?_, fun g v hv => ?_, fun g v hv => ?_, hΦA, hΦB⟩
  · rw [hb.eq_residualPairing, ← hpair.eq_residualPairing]
    rfl
  · constructor <;> funext k
    · show σ k.1 (v.2 k) = 0
      rw [hv]; exact map_zero _
    · show rB k.1 (v.2 k) = 0
      rw [hv]; exact map_zero _
  · constructor <;> funext k
    · show rA k.1 (v.1 k) = 0
      rw [hv]; exact map_zero _
    · show τ k.1 (v.1 k) = 0
      rw [hv]; exact map_zero _

include G in
/-- **Compatible identifications exist.** -/
theorem exists_compatibleIdentification
    {b₁ : ∀ g h, ResidualFields P₁ g →ₗ[ℝ] ResidualFields P₁ h →ₗ[ℝ] ℝ}
    {b₂ : ∀ g h, ResidualFields P₂ g →ₗ[ℝ] ResidualFields P₂ h →ₗ[ℝ] ℝ}
    {b : ∀ g h, ResidualFields P g →ₗ[ℝ] ResidualFields P h →ₗ[ℝ] ℝ}
    (hb₁ : IsResidualPairing P₁ b₁) (hb₂ : IsResidualPairing P₂ b₂) (hb : IsResidualPairing P b) :
    ∃ Φ, IsCompatibleIdentification G b₁ b₂ b Φ := by
  choose resA rA hresA hrA using G.exists_restrictionA
  choose resB rB hresB hrB using G.exists_restrictionB
  choose τ₀ hτ₀ using fun p => G.exists_zeroExtensionA (hresA p)
  choose σ₀ hσ₀ using fun q => G.exists_zeroExtensionB (hresB q)
  have hKA : ∀ p, LinearMap.range ((P.classA p).comp (LinearMap.ker (resA p)).subtype) ≤
      LinearMap.ker (rA p) := by
    rintro p _ ⟨α, rfl⟩
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply, hrA,
      LinearMap.mem_ker.1 α.2, map_zero]
  have hKB : ∀ q, LinearMap.range ((P.classB q).comp (LinearMap.ker (resB q)).subtype) ≤
      LinearMap.ker (rB q) := by
    rintro q _ ⟨β, rfl⟩
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply, hrB,
      LinearMap.mem_ker.1 β.2, map_zero]
  choose τ hτ0 hτ using fun p =>
    G.exists_adaptedA (hresA p) (hrA p) hresB hrB (hKA p) (τ₀ p) (hτ₀ p)
  choose σ hσ0 hσ using fun q =>
    G.exists_adaptedB hresA hrA (rB q) τ (fun p a ha b => hτ p q a ha b) (hKB q) (σ₀ q) (hσ₀ q)
  refine ⟨fun g => (residualMap rA σ g).prod (residualMap τ rB g), ?_⟩
  obtain ⟨h₁, h₂, h₃, hA, hB⟩ := residualMap_spec hb₁ hb₂ hb rA rB τ σ hσ
  refine ⟨h₁, h₂, h₃, fun p α α₁ hα₁ => ?_, fun q β β₂ hβ₂ => ?_⟩
  · have e : resA p α = α₁ := Subtype.ext (Subtype.ext ((hresA p α).trans hα₁.symm))
    refine ⟨(congrArg (fun z => componentA P₁ p z.1) (hA p _)).trans
      ((componentA_residualA P₁ p _).trans ((hrA p α).trans (congrArg (P₁.classA p) e))),
      fun h0 => ?_⟩
    have hker : α ∈ LinearMap.ker (resA p) :=
      LinearMap.mem_ker.2 (e.trans (Subtype.ext (Subtype.ext h0)))
    exact (hτ₀ p ⟨P.classA p α, ⟨⟨α, hker⟩, rfl⟩⟩).imp fun α' => Exists.imp fun α₂ h =>
      ⟨h.1, h.2.1, (congrArg (fun z => componentA P₂ p z.2) (hA p _)).trans
        ((componentA_residualA P₂ p _).trans ((hτ0 p ⟨_, ⟨⟨α, hker⟩, rfl⟩⟩).trans h.2.2.1)),
        h.2.2.2⟩
  · have e : resB q β = β₂ := Subtype.ext (Subtype.ext ((hresB q β).trans hβ₂.symm))
    refine ⟨(congrArg (fun z => componentB P₂ q z.2) (hB q _)).trans
      ((componentB_residualB P₂ q _).trans ((hrB q β).trans (congrArg (P₂.classB q) e))),
      fun h0 => ?_⟩
    have hker : β ∈ LinearMap.ker (resB q) :=
      LinearMap.mem_ker.2 (e.trans (Subtype.ext (Subtype.ext h0)))
    exact (hσ₀ q ⟨P.classB q β, ⟨⟨β, hker⟩, rfl⟩⟩).imp fun β' => Exists.imp fun β₁ h =>
      ⟨h.1, h.2.1, (congrArg (fun z => componentB P₁ q z.1) (hB q _)).trans
        ((componentB_residualB P₁ q _).trans ((hσ0 q ⟨_, ⟨⟨β, hker⟩, rfl⟩⟩).trans h.2.2.1)),
        h.2.2.2⟩

end BoundaryGluing

end BVBFV
