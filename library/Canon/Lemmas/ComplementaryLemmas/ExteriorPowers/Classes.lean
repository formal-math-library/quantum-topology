import Canon.Lemmas.ComplementaryLemmas.ExteriorPowers.DirectSum
import Canon.Lemmas.ComplementaryLemmas.ExteriorPowers.PowerBundle
import Canon.Lemmas.ComplementaryLemmas.ExteriorPowers.TensorProducts
import Canon.Lemmas.KTheory.Monodromy
import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# The exterior powers on classes of vector bundles

The exterior powers of complex vector bundles over a space satisfy the laws of the exterior powers
on the semiring of classes of bundles.

## Main results

* `ComplementaryLemmas.ExteriorPowers.mk_powerBundle_whitneySum`: the exterior powers of a sum of bundles.
-/

noncomputable section

open Bundle Topology TensorProduct Supplements.AlgebraClasses ComplexVectorBundle
open KTheory.Monodromy (finite_fibre)

namespace ComplementaryLemmas.ExteriorPowers

variable {X : Type} [TopologicalSpace X] {ξ η ω : ComplexVectorBundle X}

/-- **Decompositions of a bundle.** A bundle whose fibres are the sums of the images of other
bundles, of complementary dimensions, is the sum of these bundles. -/
theorem mk_eq_sum {ι : Type*} (s : Finset ι) (ζ : ι → ComplexVectorBundle X)
    (g : ∀ i x, (ζ i).E x →ₗ[ℂ] ω.E x)
    (hg : ∀ i ∈ s, Continuous fun p : TotalSpace ℂ (ζ i).E =>
      (⟨p.proj, g i p.proj p.snd⟩ : TotalSpace ℂ ω.E))
    (hr : ∀ x, ⨆ i ∈ s, LinearMap.range (g i x) = ⊤)
    (hd : ∀ x, ∑ i ∈ s, Module.finrank ℂ ((ζ i).E x) = Module.finrank ℂ (ω.E x)) :
    Vect.mk ω = ∑ i ∈ s, Vect.mk (ζ i) := by
  obtain ⟨σ, hσ, G, hG, hGr, hGd⟩ : ∃ σ : ComplexVectorBundle X,
      Vect.mk σ = ∑ i ∈ s, Vect.mk (ζ i) ∧ ∃ G : ∀ x, σ.E x →ₗ[ℂ] ω.E x,
      (Continuous fun p : TotalSpace ℂ σ.E => (⟨p.proj, G p.proj p.snd⟩ : TotalSpace ℂ ω.E)) ∧
      (∀ x, LinearMap.range (G x) = ⨆ i ∈ s, LinearMap.range (g i x)) ∧
      ∀ x, Module.finrank ℂ (σ.E x) = ∑ i ∈ s, Module.finrank ℂ ((ζ i).E x) := by
    classical
    clear hr hd
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨trivial 0, rfl, 0, ?_, fun x => ?_, fun x => ?_⟩
      · exact continuous_of_sections 0 (fun _ => Set.univ) (fun _ => Submodule.span_univ)
          fun x v _ => (exists_section v).imp fun s hs =>
            ⟨hs.1, hs.2, zero_mem (sectionsAt ω x)⟩
      · simp
      · exact Module.finrank_fin_fun ℂ
    | insert a s ha ih =>
      obtain ⟨σ, hσ, G, hG, hr, hd⟩ := ih fun i hi => hg i (Finset.mem_insert_of_mem hi)
      refine ⟨(ζ a).whitneySum σ, ?_, fun x => (g a x).coprod (G x), ?_, fun x => ?_, fun x => ?_⟩
      · rw [Finset.sum_insert ha, ← hσ]
        rfl
      · refine continuous_of_sections (ξ := (ζ a).whitneySum σ) (fun x => (g a x).coprod (G x))
          (fun _ => Set.univ) (fun _ => Submodule.span_univ) fun x v _ => ?_
        obtain ⟨t, ht, hv⟩ := exists_section v
        rw [mem_sectionsAt_whitneySum_iff] at ht
        exact ⟨t, mem_sectionsAt_whitneySum_iff.2 ht, hv, add_mem (apply_mem_sectionsAt
          (hg a (Finset.mem_insert_self a s)) ht.1) (apply_mem_sectionsAt hG ht.2)⟩
      · rw [Finset.iSup_insert, ← hr]
        exact LinearMap.range_coprod _ _
      · rw [Finset.sum_insert ha, ← hd]
        have := finite_fibre (ζ a) x
        have := finite_fibre σ x
        exact Module.finrank_prod
  have hs (x : X) : Function.Surjective (G x) :=
    LinearMap.range_eq_top.1 ((hGr x).trans (hr x))
  have hi (x : X) : Function.Injective (G x) := by
    have := finite_fibre σ x
    have := finite_fibre ω x
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      ((hGd x).trans (hd x))).2 (hs x)
  rw [← hσ]
  exact (Quotient.sound (isomorphic_of_continuous (fun x => .ofBijective (G x) ⟨hi x, hs x⟩)
    hG)).symm

/-- The ranks of the exterior powers of a bundle are the binomial coefficients. -/
theorem finrank_powerBundle (k : ℕ) (ξ : ComplexVectorBundle X) (x : X) :
    Module.finrank ℂ ((powerBundle k ξ).E x) = (Module.finrank ℂ (ξ.E x)).choose k := by
  have := finite_fibre ξ x
  exact exteriorPower.finrank_eq ℂ k

/-- The exterior power of degree zero is the trivial line bundle. -/
theorem powerBundle_zero_isomorphic (ξ : ComplexVectorBundle X) :
    (powerBundle 0 ξ).Isomorphic (trivial 1) :=
  isomorphic_of_ιMulti (fun x => (exteriorPower.zeroEquiv ℂ (ξ.E x)).trans
    (LinearEquiv.funUnique (Fin 1) ℂ ℂ).symm) fun _ _ _ =>
      mem_sectionsAt_of_eq (const_mem_sectionsAt 1) fun _ => congrArg
        (LinearEquiv.funUnique (Fin 1) ℂ ℂ).symm (exteriorPower.zeroEquiv_ιMulti _)

/-- The exterior power of degree one is the bundle itself. -/
theorem powerBundle_one_isomorphic (ξ : ComplexVectorBundle X) : (powerBundle 1 ξ).Isomorphic ξ :=
  isomorphic_of_ιMulti (fun x => exteriorPower.oneEquiv ℂ (ξ.E x)) fun _ _ hs =>
    mem_sectionsAt_of_eq (hs 0) fun _ => exteriorPower.oneEquiv_ιMulti _

/-- The exterior powers above the rank vanish. -/
theorem powerBundle_isomorphic_zero {k : ℕ} (h : ∀ x, Module.finrank ℂ (ξ.E x) < k) :
    (powerBundle k ξ).Isomorphic (trivial 0) :=
  isomorphic_of_subsingleton (fun x => by
    have := finite_fibre (powerBundle k ξ) x
    exact Module.finrank_zero_iff.1
      ((finrank_powerBundle k ξ x).trans (Nat.choose_eq_zero_of_lt (h x))))
    fun x => inferInstanceAs (Subsingleton (Fin 0 → ℂ))

variable (T : TensorProductData X)

/-- The rank of a tensor product of bundles is the product of the ranks. -/
theorem finrank_tensor (ξ η : ComplexVectorBundle X) (x : X) :
    Module.finrank ℂ ((T.tensor ξ η).E x) =
      Module.finrank ℂ (ξ.E x) * Module.finrank ℂ (η.E x) :=
  (T.fiberEquiv ξ η x).finrank_eq.trans Module.finrank_tensorProduct

variable {T} in
/-- Bundles with an inverse for the tensor product are line bundles. -/
theorem finrank_eq_one (h : (T.tensor ξ η).Isomorphic (trivial 1)) (x : X) :
    Module.finrank ℂ (ξ.E x) = 1 := by
  obtain ⟨e, -⟩ := h
  have h : Module.finrank ℂ ((T.tensor ξ η).E x) = 1 :=
    (e x).finrank_eq.trans (Module.finrank_fin_fun ℂ)
  rw [finrank_tensor] at h
  exact Nat.eq_one_of_mul_eq_one_right h

/-- The exterior products of elements of the exterior powers of two bundles, in the exterior powers
of their sum. -/
def mulFibre (ξ η : ComplexVectorBundle X) (k : ℕ) (p : ℕ × ℕ) (x : X) :
    (T.tensor (powerBundle p.1 ξ) (powerBundle p.2 η)).E x →ₗ[ℂ]
      (powerBundle k (ξ.whitneySum η)).E x :=
  (mulMap (M := ξ.E x) (N := η.E x) k p) ∘ₗ
    (T.fiberEquiv (powerBundle p.1 ξ) (powerBundle p.2 η) x).toLinearMap

/-- Products of continuous sections are continuous. -/
theorem tensor_mem_sectionsAt {x₀ : X} {s : ∀ x, ξ.E x} {t : ∀ x, η.E x}
    (hs : s ∈ sectionsAt ξ x₀) (ht : t ∈ sectionsAt η x₀) :
    (fun x => (T.fiberEquiv ξ η x).symm (s x ⊗ₜ t x)) ∈ sectionsAt (T.tensor ξ η) x₀ :=
  (T.continuous_tmul ξ η).continuousAt.comp
    (f := fun x => (⟨x, (s x, t x)⟩ : TotalSpace ℂ (ξ.whitneySum η).E))
    (continuousAt_whitneySum (b := id) hs ht)

/-- The exterior products are continuous. -/
theorem continuous_mulFibre (i j : ℕ) :
    Continuous fun p : TotalSpace ℂ (T.tensor (powerBundle i ξ) (powerBundle j η)).E =>
      (⟨p.proj, mulFibre T ξ η (i + j) (i, j) p.proj p.snd⟩ :
        TotalSpace ℂ (powerBundle (i + j) (ξ.whitneySum η)).E) := by
  refine continuous_of_sections (ξ := T.tensor (powerBundle i ξ) (powerBundle j η))
    (mulFibre T ξ η (i + j) (i, j))
    (fun x => (T.fiberEquiv (powerBundle i ξ) (powerBundle j η) x).symm ''
      {v | ∃ a ∈ Set.range (exteriorPower.ιMulti ℂ i), ∃ b ∈ Set.range (exteriorPower.ιMulti ℂ j),
        a ⊗ₜ b = v}) (fun x => ?_) ?_
  · exact span_image_of_span (T.fiberEquiv (powerBundle i ξ) (powerBundle j η) x).symm
      (span_tmul_of_span (exteriorPower.ιMulti_span ℂ i _) (exteriorPower.ιMulti_span ℂ j _))
  · rintro x _ ⟨_, ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩, rfl⟩
    choose s hs ha using fun l => exists_section (a l)
    choose t ht hb using fun l => exists_section (b l)
    obtain rfl : (fun l => s l x) = a := funext ha
    obtain rfl : (fun l => t l x) = b := funext hb
    have hst : ∀ l, (fun y => Fin.append (fun l => (s l y, (0 : η.E y)))
        (fun l => ((0 : ξ.E y), t l y)) l) ∈ sectionsAt (ξ.whitneySum η) x :=
      Fin.addCases (fun l => mem_sectionsAt_of_eq (s := fun y => (s l y, (0 : η.E y)))
        (mem_sectionsAt_whitneySum_iff.2 ⟨hs l, zero_mem _⟩) fun y => Fin.append_left _ _ _)
        fun l => mem_sectionsAt_of_eq (s := fun y => ((0 : ξ.E y), t l y))
          (mem_sectionsAt_whitneySum_iff.2 ⟨zero_mem _, ht l⟩) fun y => Fin.append_right _ _ _
    exact ⟨_, tensor_mem_sectionsAt T (ιMulti_mem_sectionsAt hs) (ιMulti_mem_sectionsAt ht), rfl,
      mem_sectionsAt_of_eq (ιMulti_mem_sectionsAt hst) fun y =>
        (congrArg (mulMap (i + j) (i, j)) (LinearEquiv.apply_symm_apply _ _)).trans
          (mulMap_tmul_ιMulti _ _)⟩

/-- **The exterior powers of a sum of bundles**: `⋀ᵏ (ξ ⊕ η)` is the sum of the products
`⋀ⁱ ξ ⊗ ⋀ʲ η` with `i + j = k`. -/
theorem mk_powerBundle_whitneySum (k : ℕ) (ξ η : ComplexVectorBundle X) :
    Vect.mk (powerBundle k (ξ.whitneySum η)) = ∑ p ∈ Finset.antidiagonal k,
      Vect.mk (T.tensor (powerBundle p.1 ξ) (powerBundle p.2 η)) := by
  refine mk_eq_sum (ω := powerBundle k (ξ.whitneySum η)) (Finset.antidiagonal k)
    (fun p => T.tensor (powerBundle p.1 ξ) (powerBundle p.2 η)) (mulFibre T ξ η k) ?_
    (fun x => ?_) fun x => ?_
  · rintro ⟨i, j⟩ hp
    obtain rfl := Finset.mem_antidiagonal.1 hp
    exact continuous_mulFibre T i j
  · have h (p : ℕ × ℕ) : LinearMap.range (mulFibre T ξ η k p x) =
        LinearMap.range (mulMap (R := ℂ) (M := ξ.E x) (N := η.E x) k p) :=
      LinearEquiv.range_comp _ _
    simp only [h]
    exact iSup_range_mulMap k
  · have := finite_fibre ξ x
    have := finite_fibre η x
    have h : Module.finrank ℂ ((ξ.whitneySum η).E x) =
        Module.finrank ℂ (ξ.E x) + Module.finrank ℂ (η.E x) := Module.finrank_prod
    simp only [finrank_tensor, finrank_powerBundle, h, Nat.add_choose_eq]

end ComplementaryLemmas.ExteriorPowers
