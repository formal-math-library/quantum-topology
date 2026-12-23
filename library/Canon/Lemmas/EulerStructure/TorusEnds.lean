/-
The ends of the thickened torus, parametrised by the plane.
-/
import Canon.Lemmas.Manifold.FlatTorus
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# The ends of the thickened torus

The boundary of `T² × [0, 1]` consists of its two ends.  For an end `e` the map
`(a, b) ↦ (proj (b, a), e)` of the plane is a `C¹` immersion onto the end, with the cosets of
`ℤ × ℤ` as fibres; its first circles are those of the second coordinate.
-/

open scoped Manifold Topology
open Set Manifold.FlatTorus

noncomputable section

namespace SmoothEulerStructure

/-- The five properties of the parametrisation `(a, b) ↦ (proj (b, a), e)` of an end of the
thickened torus: smoothness, injective differential, the fibres, lying in the boundary and
openness there. -/
theorem thickenedTorus_end_parametrisation {e : unitInterval} (he : e = 0 ∨ e = 1) :
    let c : ℝ × ℝ → Manifold.FlatTorus 2 × unitInterval := fun p =>
      (proj (p.2 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) + p.1 • EuclideanSpace.single 1 1), e)
    ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod (𝓡∂ 1)) 1 c ∧
      (∀ p, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod (𝓡∂ 1)) c p)) ∧
      (∀ p q, c p = c q ↔ ∃ k : ℤ × ℤ, q = p + ((k.1 : ℝ), (k.2 : ℝ))) ∧
      (∀ p, c p ∈ ((𝓡 2).prod (𝓡∂ 1)).boundary (Manifold.FlatTorus 2 × unitInterval)) ∧
      ∀ p, range c ∈ 𝓝[((𝓡 2).prod (𝓡∂ 1)).boundary (Manifold.FlatTorus 2 × unitInterval)] c p := by
  let L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
      (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (EuclideanSpace.single 1 1)
  have hL : ∀ p, L p 0 = p.2 ∧ L p 1 = p.1 := fun p => by simp [L]
  have hd : ∀ p, HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod (𝓡∂ 1)) (fun p => (proj (L p), e)) p
      (((mfderiv (𝓡 2) (𝓡 2) proj (L p)).comp L).prod 0) := fun p =>
    ((((contMDiff_proj 1) (L p)).mdifferentiableAt one_ne_zero).hasMFDerivAt.comp p
      L.hasMFDerivAt).prodMk (hasMFDerivAt_const e p)
  refine ⟨((contMDiff_proj 1).comp L.contMDiff).prodMk contMDiff_const, fun p => ?_,
    fun p q => ?_, fun p => ?_, fun p => ?_⟩
  · show Function.Injective (mfderiv _ _ (fun p => (proj (L p), e)) p)
    rw [(hd p).mfderiv]
    intro a b hab
    have h1 := congrArg Prod.fst hab
    change mfderiv (𝓡 2) (𝓡 2) proj (L p) (L a) = mfderiv (𝓡 2) (𝓡 2) proj (L p) (L b) at h1
    rw [mfderiv_proj] at h1
    have h2 : L a = L b := h1
    exact Prod.ext ((hL a).2.symm.trans ((congrArg (fun z => z 1) h2).trans (hL b).2))
      ((hL a).1.symm.trans ((congrArg (fun z => z 0) h2).trans (hL b).1))
  · show (proj (L p), e) = (proj (L q), e) ↔ _
    rw [Prod.mk.injEq, and_iff_left rfl, proj_eq_proj_iff]
    simp only [Fin.forall_fin_two, hL]
    constructor
    · rintro ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
      exact ⟨(n, m), Prod.ext (by simp; linarith) (by simp; linarith)⟩
    · rintro ⟨⟨n, m⟩, rfl⟩
      exact ⟨⟨m, by simp⟩, ⟨n, by simp⟩⟩
  · rw [boundary_product]
    exact ⟨mem_univ _, he⟩
  · have hr : range (fun p => (proj (L p), e)) = univ ×ˢ {e} := by
      ext ⟨q, t⟩
      simp only [mem_range, mem_prod, mem_univ, mem_singleton_iff, true_and, Prod.mk.injEq]
      refine ⟨fun ⟨_, _, h⟩ => h.symm, fun h => ?_⟩
      obtain ⟨z, rfl⟩ := proj_surjective q
      refine ⟨(z 1, z 0), congrArg proj ?_, h.symm⟩
      ext i
      fin_cases i <;> simp [L]
    show range (fun p => (proj (L p), e)) ∈ _
    rw [hr, boundary_product]
    refine mem_nhdsWithin.2 ⟨{x | x.2 = e ∨ (x.2 ≠ 0 ∧ x.2 ≠ 1)}, ?_, Or.inl rfl, ?_⟩
    · have h : {x : Manifold.FlatTorus 2 × unitInterval | x.2 = e ∨ (x.2 ≠ 0 ∧ x.2 ≠ 1)} =
          Prod.snd ⁻¹' ({0, 1} \ {e})ᶜ := by
        ext x
        rcases he with rfl | rfl <;> simp only [mem_ofPred_eq, mem_preimage, mem_compl_iff,
          mem_sdiff, mem_insert_iff, mem_singleton_iff] <;> grind
      rw [h]
      exact (((toFinite _).subset sdiff_subset).isClosed.isOpen_compl).preimage continuous_snd
    · rintro ⟨q, t⟩ ⟨ht, -, ht'⟩
      refine ⟨mem_univ _, ?_⟩
      rcases ht with h | ⟨h0, h1⟩
      · exact h
      · rcases ht' with h | h
        · exact absurd h h0
        · exact absurd h h1

end SmoothEulerStructure
