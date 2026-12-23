/-
Chains with an embedded simplex have nonzero classes.
-/
import Canon.Lemmas.SingularHomology.Reflection
import Canon.Lemmas.SingularHomology.ClassConstancy
import Canon.Manifold3.GromovNorm.Proofs.LocalClass

/-!
# Chains with an embedded simplex have nonzero classes

Let one simplex of a chain of `X ≃ H³/Γ` be embedded, with interior open and met by no other
simplex of the chain.  At a point of that interior the class of the chain is the coefficient times
a generator, and a preconnected set off the boundary carries a vanishing class from one point to
all; so the class of the chain vanishes at no point of such a set holding that interior.

## Main results

* `LowDimensionalTopology.Tower.relativeClass_ne_zero_of_isEmbedding`: the classes do not vanish.
-/

open Finsupp Hyperbolic Hyperbolic.UpperHalfSpace SingularSubdivision Set Topology
open Manifold3.Straighten Manifold3.GromovThurston AlgebraicTopology

noncomputable section

universe u

namespace LowDimensionalTopology.Tower

variable {X : Type u} [TopologicalSpace X] (S : CompleteStructure X)

include S in
/-- **Chains with an embedded simplex have nonzero classes.**  If a simplex of nonzero coefficient
is embedded, its interior is open, lies in `O` and meets no other simplex of the chain, and `O` is
preconnected and misses the boundary, the class of the chain vanishes at no point of `O`. -/
theorem relativeClass_ne_zero_of_isEmbedding (c : SChain X 3) {O : Set X}
    (hO : IsPreconnected O) (hbd : ∀ τ ∈ (sbdry X 2 c).support, Disjoint O (range τ))
    {σ₀ : C(Splx 3, X)} (hσ₀ : c σ₀ ≠ 0) (hemb : IsEmbedding σ₀)
    (hopen : IsOpen (σ₀ '' {t | ∀ i, t i ≠ 0})) (hsub : σ₀ '' {t | ∀ i, t i ≠ 0} ⊆ O)
    (honly : ∀ σ ∈ c.support, σ ≠ σ₀ → Disjoint (σ₀ '' {t | ∀ i, t i ≠ 0}) (range σ))
    {q : X} (hq : q ∈ O) : relativeClass ({q}ᶜ : Set X) c ≠ 0 := by
  classical
  have := S.t2Space_and_secondCountableTopology.1
  intro hzero
  obtain ⟨b, hb, hgen⟩ :=
    relativeHomology.exists_bijective_smul_ofSimplex_of_mem_nhds_of_commRing.{u} ℤ 2
  have hbO : σ₀ b ∈ σ₀ '' {t | ∀ i, t i ≠ 0} := mem_image_of_mem σ₀ hb
  have hbij := (bijective_zsmul_iff _ _).1 (hgen σ₀ hemb
    (Filter.mem_of_superset (hopen.mem_nhds hbO) (image_subset_range _ _)))
  have hchart : ∀ y ∈ O, ∃ e : OpenPartialHomeomorph X (ULift.{u} (Fin 3 → ℝ)), y ∈ e.source := by
    intro y _
    obtain ⟨r, rfl⟩ := S.proj_isQuotientCoveringMap.surjective y
    obtain ⟨e, hre, he⟩ := isLocalHomeomorph_proj S r
    have : Nonempty UpperHalfSpace := ⟨r⟩
    refine ⟨e.symm.trans ((isOpenEmbedding_kleinMap.toOpenPartialHomeomorph kleinMap).trans
      Homeomorph.ulift.symm.toOpenPartialHomeomorph), ?_, ?_⟩
    · change S.proj r ∈ e.target
      rw [he]
      exact e.map_source hre
    · simp
  -- the class vanishes at the point of the simplex
  have hpzero : relativeClass ({σ₀ b}ᶜ : Set X) c = 0 :=
    relativeClass_eq_of_isPreconnected hO hchart c hbd (μ := fun _ => 0)
      (fun y _ => ⟨univ, isOpen_univ, mem_univ y, 0, fun _ _ => map_zero _⟩) hq hzero (hsub hbO)
  have hfaces : ∀ τ ∈ (sbdry X 2 (single σ₀ 1)).support, range τ ⊆ ({σ₀ b}ᶜ : Set X) := by
    intro τ hτ
    obtain ⟨i, rfl⟩ := exists_face_of_mem_support_sbdry_single hτ
    rintro _ ⟨t, rfl⟩ h
    exact hb i (hemb.injective h ▸ stdFace_apply_self i t)
  have hrest : ∀ τ ∈ ((c - c σ₀ • single σ₀ 1 : SChain X 3)).support,
      range τ ⊆ ({σ₀ b}ᶜ : Set X) := by
    intro τ hτ
    rw [Finsupp.mem_support_iff, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul] at hτ
    by_cases h : τ = σ₀
    · subst h
      simp at hτ
    rw [Finsupp.single_eq_of_ne h, mul_zero, sub_zero] at hτ
    rintro x hx (rfl : x = σ₀ b)
    exact disjoint_left.1 (honly τ (Finsupp.mem_support_iff.2 hτ) h) hbO hx
  have hcbd : ∀ τ ∈ (sbdry X 2 c).support, range τ ⊆ ({σ₀ b}ᶜ : Set X) := fun τ hτ x hx
      (h : x = σ₀ b) => disjoint_left.1 (hbd τ hτ) (hsub hbO) (h ▸ hx)
  have hsmul : ∀ τ ∈ (sbdry X 2 (c σ₀ • single σ₀ 1)).support, range τ ⊆ ({σ₀ b}ᶜ : Set X) :=
    fun τ hτ => hfaces τ (Finsupp.support_smul (by rwa [map_zsmul] at hτ))
  have hdiff : ∀ τ ∈ (sbdry X 2 (c - c σ₀ • single σ₀ 1)).support,
      range τ ⊆ ({σ₀ b}ᶜ : Set X) := fun τ hτ => by
    rcases Finset.mem_union.1 (Finsupp.support_sub (by rwa [map_sub] at hτ)) with h | h
    exacts [hcbd τ h, hsmul τ h]
  have h0 : relativeClass ({σ₀ b}ᶜ : Set X) (c - c σ₀ • single σ₀ 1) = 0 :=
    (relativeClass_eq_zero_iff _ hdiff).2 ⟨0, _, by rw [map_zero, zero_add], hrest⟩
  rw [relativeClass_sub _ _ hcbd hsmul, hpzero, relativeClass_zsmul _ _ hfaces,
    relativeClass_single, zero_sub, neg_eq_zero] at h0
  exact hσ₀ (hbij.1 (h0.trans (zero_smul ℤ _).symm))

end LowDimensionalTopology.Tower

end
