import Canon.AlgebraicTopology.KTheory.Reduced
import Canon.Lemmas.ComplementaryLemmas.ExteriorPowers.Sections
import Canon.Lemmas.KTheory.BundleTensor
import Mathlib.LinearAlgebra.TensorProduct.Prod

/-!
# The semiring of complex vector bundles

The tensor products of the fibres of complex vector bundles satisfy the laws of a product on the
classes of vector bundles over any space.

## Main definitions

* `ComplementaryLemmas.ExteriorPowers.tensorProductData`: the tensor product of complex vector bundles.
-/

noncomputable section

open Bundle Topology TensorProduct Supplements.AlgebraClasses ComplexVectorBundle

namespace ComplementaryLemmas.ExteriorPowers

section Span

variable {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]

/-- The products of vectors from two spanning sets span the tensor product. -/
theorem span_tmul_of_span {S : Set M} {T : Set N} (hS : Submodule.span ℂ S = ⊤)
    (hT : Submodule.span ℂ T = ⊤) :
    Submodule.span ℂ {v : M ⊗[ℂ] N | ∃ a ∈ S, ∃ b ∈ T, a ⊗ₜ b = v} = ⊤ := by
  rw [← TensorProduct.map₂_mk_top_top_eq_top, ← hS, ← hT, Submodule.map₂_span_span]
  rfl

/-- The images of the vectors of a spanning set under an isomorphism span. -/
theorem span_image_of_span (e : M ≃ₗ[ℂ] N) {S : Set M} (hS : Submodule.span ℂ S = ⊤) :
    Submodule.span ℂ (e '' S) = ⊤ := by
  rw [← LinearEquiv.coe_coe, Submodule.span_image, hS, Submodule.map_top, LinearEquiv.range]

end Span

variable {X : Type} [TopologicalSpace X] {ξ ξ' η η' ζ : ComplexVectorBundle X} {x₀ : X}

/-- A section of a sum of bundles is continuous if its two parts are. -/
theorem mem_sectionsAt_whitneySum_iff {s : ∀ x, (ξ.whitneySum η).E x} :
    s ∈ sectionsAt (ξ.whitneySum η) x₀ ↔
      (fun x => (s x).1) ∈ sectionsAt ξ x₀ ∧ (fun x => (s x).2) ∈ sectionsAt η x₀ := by
  have h := IsInducing.induced fun p : TotalSpace ℂ (fun x => ξ.E x × η.E x) =>
    ((⟨p.1, p.2.1⟩ : TotalSpace ℂ ξ.E), (⟨p.1, p.2.2⟩ : TotalSpace ℂ η.E))
  show ContinuousAt (fun x => (⟨x, s x⟩ : TotalSpace ℂ (ξ.whitneySum η).E)) x₀ ↔ _
  exact h.continuousAt_iff.trans ⟨fun h => ⟨h.fst, h.snd⟩, fun h => ContinuousAt.prodMk
    (f := fun x => (⟨x, (s x).1⟩ : TotalSpace ℂ ξ.E)) h.1 h.2⟩

/-- The bundle of the tensor products of the fibres of two bundles. -/
abbrev tensorBundle (ξ η : ComplexVectorBundle X) : ComplexVectorBundle X :=
  (tensorFamily ξ η).toBundle

/-- Products of continuous sections are continuous. -/
theorem tmul_mem_sectionsAt {s : ∀ x, ξ.E x} {t : ∀ x, η.E x} (hs : s ∈ sectionsAt ξ x₀)
    (ht : t ∈ sectionsAt η x₀) : (fun x => s x ⊗ₜ t x) ∈ sectionsAt (tensorBundle ξ η) x₀ :=
  (continuous_tensorFamily_tmul ξ η).continuousAt.comp
    (f := fun x => (⟨x, (s x, t x)⟩ : TotalSpace ℂ (ξ.whitneySum η).E)) 
    (continuousAt_whitneySum (b := id) hs ht)

/-- **Isomorphisms out of a tensor product of bundles** are continuous if they are so on products
of sections. -/
theorem isomorphic_of_tmul (e : ∀ x, ξ.E x ⊗[ℂ] η.E x ≃ₗ[ℂ] ζ.E x)
    (he : ∀ x, ∀ s ∈ sectionsAt ξ x, ∀ t ∈ sectionsAt η x,
      (fun y => e y (s y ⊗ₜ t y)) ∈ sectionsAt ζ x) : (tensorBundle ξ η).Isomorphic ζ := by
  refine isomorphic_of_sections (ξ := tensorBundle ξ η) e
    (fun x => {v | ∃ a b, a ⊗ₜ b = v}) (fun x => TensorProduct.span_tmul_eq_top ℂ _ _) ?_
  rintro x _ ⟨a, b, rfl⟩
  obtain ⟨s, hs, rfl⟩ := exists_section a
  obtain ⟨t, ht, rfl⟩ := exists_section b
  exact ⟨_, tmul_mem_sectionsAt hs ht, rfl, he x s hs t ht⟩

/-- Constant sections of trivial bundles are continuous. -/
theorem const_mem_sectionsAt {n : ℕ} (a : Fin n → ℂ) :
    (fun _ => a) ∈ sectionsAt (trivial n : ComplexVectorBundle X) x₀ := by
  have h := (Trivial.isInducing_toProd X (Fin n → ℂ)).comp (IsInducing.induced
    fun p : TotalSpace ℂ (trivial n : ComplexVectorBundle X).E =>
      (⟨p.1, p.2⟩ : TotalSpace (Fin n → ℂ) (Trivial X (Fin n → ℂ))))
  show ContinuousAt (fun x => (⟨x, a⟩ : TotalSpace ℂ (trivial n : ComplexVectorBundle X).E)) x₀
  exact h.continuousAt_iff.2 (continuousAt_id.prodMk (continuousAt_const (y := a)))

/-- Bundles with zero fibres are isomorphic. -/
theorem isomorphic_of_subsingleton (hξ : ∀ x, Subsingleton (ξ.E x))
    (hη : ∀ x, Subsingleton (η.E x)) : ξ.Isomorphic η :=
  isomorphic_of_sections (fun _ => LinearEquiv.ofSubsingleton _ _) (fun _ => Set.univ)
    (fun _ => Submodule.span_univ) fun x _ _ =>
      ⟨0, zero_mem _, Subsingleton.elim _ _, zero_mem (sectionsAt η x)⟩

variable (X) in
/-- **The tensor product of complex vector bundles**, formed fibre by fibre, with its laws. -/
def tensorProductData : TensorProductData X where
  tensor := tensorBundle
  fiberEquiv ξ η x := LinearEquiv.refl ℂ (ξ.E x ⊗[ℂ] η.E x)
  continuous_tmul := continuous_tensorFamily_tmul
  congr {ξ ξ' η η'} := fun ⟨h, h₁, _⟩ ⟨k, k₁, _⟩ =>
    isomorphic_of_tmul (fun x => TensorProduct.congr (h x) (k x)) fun x s hs t ht =>
      tmul_mem_sectionsAt (apply_mem_sectionsAt (g := fun x => (h x).toLinearMap) h₁ hs)
        (apply_mem_sectionsAt (g := fun x => (k x).toLinearMap) k₁ ht)
  assoc ξ η ζ := by
    refine isomorphic_of_sections (ξ := tensorBundle (tensorBundle ξ η) ζ)
      (η := tensorBundle ξ (tensorBundle η ζ)) (fun x => TensorProduct.assoc ℂ _ _ _) _
      (fun x => span_tmul_of_span (TensorProduct.span_tmul_eq_top ℂ (ξ.E x) (η.E x))
        (Submodule.span_univ (M := ζ.E x))) ?_
    rintro x _ ⟨_, ⟨a, b, rfl⟩, c, -, rfl⟩
    obtain ⟨s, hs, rfl⟩ := exists_section a
    obtain ⟨t, ht, rfl⟩ := exists_section b
    obtain ⟨u, hu, rfl⟩ := exists_section c
    exact ⟨_, tmul_mem_sectionsAt (tmul_mem_sectionsAt hs ht) hu, rfl,
      tmul_mem_sectionsAt hs (tmul_mem_sectionsAt ht hu)⟩
  comm ξ η := isomorphic_of_tmul (fun x => TensorProduct.comm ℂ _ _) fun x s hs t ht =>
    tmul_mem_sectionsAt ht hs
  one_tensor ξ := by
    have h₁ : Submodule.span ℂ {(1 : Fin 1 → ℂ)} = ⊤ := by
      refine eq_top_iff.2 fun a _ => Submodule.mem_span_singleton.2 ⟨a 0, ?_⟩
      exact funext fun i => by simp [Subsingleton.elim i 0]
    refine isomorphic_of_sections (ξ := tensorBundle (trivial 1) ξ)
      (fun x => (TensorProduct.congr (LinearEquiv.funUnique (Fin 1) ℂ ℂ) (.refl ℂ _)).trans
        (TensorProduct.lid ℂ _)) _
      (fun x => span_tmul_of_span h₁ (Submodule.span_univ (M := ξ.E x))) ?_
    rintro x _ ⟨_, rfl, b, -, rfl⟩
    obtain ⟨t, ht, rfl⟩ := exists_section b
    exact ⟨_, tmul_mem_sectionsAt (const_mem_sectionsAt 1) ht, rfl,
      mem_sectionsAt_of_eq ht fun y => one_smul ℂ (t y)⟩
  zero_tensor ξ := isomorphic_of_subsingleton (ξ := tensorBundle (trivial 0) ξ)
    (fun x => inferInstanceAs (Subsingleton ((Fin 0 → ℂ) ⊗[ℂ] ξ.E x)))
    fun x => inferInstanceAs (Subsingleton (Fin 0 → ℂ))
  tensor_whitneySum ξ η ζ := isomorphic_of_tmul (η := η.whitneySum ζ)
    (ζ := (tensorBundle ξ η).whitneySum (tensorBundle ξ ζ))
    (fun x => TensorProduct.prodRight ℂ ℂ _ _ _) fun x s hs t ht =>
      mem_sectionsAt_whitneySum_iff.2
        ⟨tmul_mem_sectionsAt hs (mem_sectionsAt_whitneySum_iff.1 ht).1,
          tmul_mem_sectionsAt hs (mem_sectionsAt_whitneySum_iff.1 ht).2⟩

end ComplementaryLemmas.ExteriorPowers
