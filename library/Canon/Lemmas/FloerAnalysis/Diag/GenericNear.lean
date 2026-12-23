/-
Generic divisors stay generic when their points move a little.
-/
import Canon.Lemmas.FloerAnalysis.Diag.HyperellipticForms

/-!
# Divisors near a general position

Genericity of a divisor on a hyperelliptic surface is open: the values of `x` are distinct and
`y ≠ 0`.  So a diffeomorphism brings finitely many points to a position in which also no sphere
passes through a divisor of points near distinct ones of them.  This is what is used when the
crossings of a diagram depend on a small parameter.

## Main results

* `FloerAnalysis.Diag.IsHyperellipticModel.exists_diffeomorph_nhds`.
-/

open Set Function Polynomial

open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Diag.IsHyperellipticModel

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {g : ℕ} {p q : ℂ[X]} {x y u v : S → ℂ} {U₀ U₁ : Set S}

/-- Finitely many points are carried, by a diffeomorphism that preserves every orientation, to a
position with neighbourhoods such that no non-constant sphere passes through a divisor whose
points lie in those of `g` distinct ones. -/
theorem exists_diffeomorph_nhds [ConnectedSpace S]
    (h : IsHyperellipticModel g p q x y u v U₀ U₁) {P : Set S} (hP : P.Finite) :
    ∃ ψ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S,
      (∀ o : Manifold.Orientation 𝓘(ℝ, ℂ) S, o.Preserves o ψ) ∧
      ∃ W : S → Set S, (∀ z, IsOpen (W z)) ∧ (∀ z ∈ P, z ∈ W z) ∧
        ∀ c : Fin g → S, Injective c → (∀ i, c i ∈ P) →
        ∀ a : Fin g → S, (∀ i, ψ (a i) ∈ W (c i)) →
        ∀ f f' : ℂ → SymmetricProductSpace S g,
          MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin g → ℂ) f → MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin g → ℂ) f' →
          (∀ z : ℂ, z ≠ 0 → f z = f' z⁻¹) → f 0 = SymmetricProductSpace.mk a →
          ∀ z, f z = f 0 := by
  obtain ⟨n, e, he, her⟩ := hP.fin_param
  obtain ⟨b, hb, hbx⟩ := h.exists_injective_comp n
  obtain ⟨ψ, hψ, -, hψo, -⟩ := Manifold.exists_diffeomorph_forall_apply_eq_of_isPreconnected
    (I := 𝓘(ℝ, ℂ)) (M := S) (by simp [Complex.finrank_real_complex]) isOpen_univ
    isPreconnected_univ (fun z _ => BoundarylessManifold.isInteriorPoint) (x := b) (y := e)
    (fun i j hij => hbx (congrArg x hij)) he (fun _ => mem_univ _) (fun _ => mem_univ _)
  obtain ⟨V, hV, hVd⟩ := (finite_range fun j => x (b j)).t2_separation
  have hxc : ContinuousOn x U₀ := fun t ht =>
    (h.left.mdifferentiableAt_x t ht).continuousAt.continuousWithinAt
  have hyc : ContinuousOn y U₀ := fun t ht =>
    (h.left.mdifferentiableAt_y t ht).continuousAt.continuousWithinAt
  set B : Fin n → Set S := fun j => (U₀ ∩ y ⁻¹' {0}ᶜ) ∩ (U₀ ∩ x ⁻¹' V (x (b j))) with hBdef
  have hB : ∀ j, IsOpen (B j) := fun j =>
    (hyc.isOpen_inter_preimage h.left.isOpen isOpen_compl_singleton).inter
      (hxc.isOpen_inter_preimage h.left.isOpen (hV _).2)
  refine ⟨ψ, hψo, fun z => ⋃ (j : Fin n) (_ : e j = z), ψ '' B j,
    fun z => isOpen_iUnion fun j => isOpen_iUnion fun _ =>
      ψ.toHomeomorph.isOpenMap _ (hB j), fun z hz => ?_, ?_⟩
  · obtain ⟨j, rfl⟩ := her.ge hz
    exact mem_iUnion₂.2 ⟨j, rfl, b j, ⟨⟨(hb j).1, (hb j).2⟩, (hb j).1, (hV _).1⟩, hψ j⟩
  intro c hc hcP a ha f f' hf hf' hff' h0
  choose j hj s hs hsa using fun i => mem_iUnion₂.1 (ha i)
  have hsa' : ∀ i, a i = s i := fun i => (ψ.injective (hsa i)).symm
  refine h.eq_apply_zero (fun i => hsa' i ▸ (hs i).1.1) (fun i => hsa' i ▸ (hs i).1.2)
    (fun i i' hii => ?_) hf hf' hff' h0
  by_contra hne
  have hx : x (b (j i)) ≠ x (b (j i')) := fun hxx => by
    have hjj : j i = j i' := hbx hxx
    exact hne (hc (by rw [← hj i, ← hj i', hjj]))
  refine disjoint_left.1 (hVd (mem_range_self _) (mem_range_self _) hx) (hsa' i ▸ (hs i).2.2) ?_
  show x (a i) ∈ V _
  rw [show x (a i) = x (a i') from hii]
  exact hsa' i' ▸ (hs i').2.2

end FloerAnalysis.Diag.IsHyperellipticModel

end
