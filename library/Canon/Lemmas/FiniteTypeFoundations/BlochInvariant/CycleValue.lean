/-
Values of relative cycles of a hyperbolic manifold are proportional.
-/
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.Independence
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.SmallSimplex

/-!
# Values of relative cycles

The relative cycles of an oriented hyperbolic manifold of finite volume modulo its ends form, up to
boundaries, an infinite cyclic group. So two values of a linear map on relative cycles are
proportional, and they are equal as soon as some homomorphism to the real numbers takes one nonzero
value on both.

## Main results

* `Hyperbolic.CompleteStructure.IsCuspCoordinates.exists_zsmul_value_eq`
* `Hyperbolic.CompleteStructure.IsCuspCoordinates.value_eq_of_apply_eq`
-/

noncomputable section

open Set Topology TopManifold AlgebraicTopology CuspChains SingularSubdivision Finsupp
open scoped MatrixGroups

namespace Hyperbolic.CompleteStructure.IsCuspCoordinates

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ} {m l : Fin k → S.Γ}
  {g : Fin k → SL(2, ℂ)} {a b : Fin k → ℂ}

/-- **Two values of a linear map on relative cycles are proportional**, if it vanishes on the ends
and on boundaries. -/
theorem exists_zsmul_value_eq (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b)
    {A : Type*} [AddCommGroup A] (W : SChain X 3 →ₗ[ℤ] A) :
    letI := cuspAction hΓ
    (∀ e : SChain X 3, (∀ τ ∈ e.support, range τ ⊆ (h.ballSystem hΓ).ends (projMap S)) →
      W e = 0) →
    (∀ c : SChain X 4, W (sbdry X 3 c) = 0) →
    ∀ z z' : SChain X 3,
      (∀ τ ∈ (sbdry X 2 z).support, range τ ⊆ (h.ballSystem hΓ).ends (projMap S)) →
      (∀ τ ∈ (sbdry X 2 z').support, range τ ⊆ (h.ballSystem hΓ).ends (projMap S)) →
      ∃ n n' : ℤ, ∀ a b : ℤ, a * n = b * n' → a • W z = b • W z' := by
  let _ := cuspAction hΓ
  intro hWe hWb z z' hz hz'
  have := h.t2Space_cuspCompactification hΓ
  have : T2Space X := S.t2Space_quotient
  obtain ⟨V, -, ⟨x, hx⟩, hVd⟩ := h.exists_isOpen_disjoint_ends hΓ
  obtain ⟨p, rfl⟩ := S.proj_surj x
  have hpe : S.proj p ∉ (h.ballSystem hΓ).ends (projMap S) := Set.disjoint_left.1 hVd hx
  obtain ⟨s, v, P, -, hsp, hP, -, hgen⟩ := S.exists_smallSimplex hΓ p
  set j : C(X, CuspCompactification S.Γ) := S.toCompactification
  have hPv : P v = j (S.proj p) := by rw [hP, hsp, S.toCompactification_proj]
  -- the boundary of a relative cycle misses the point
  have hmiss : ∀ c : SChain X 3,
      (∀ τ ∈ (sbdry X 2 c).support, range τ ⊆ (h.ballSystem hΓ).ends (projMap S)) →
      ∀ τ ∈ (sbdry _ 2 (push j 3 c)).support, range τ ⊆ ({P v}ᶜ : Set _) := fun c hc τ hτ => by
    classical
    rw [← push_sbdry] at hτ
    obtain ⟨τ', hτ', rfl⟩ := Finset.mem_image.1 (mapDomain_support hτ)
    rintro _ ⟨u, rfl⟩ hu
    rw [mem_singleton_iff, hPv] at hu
    exact hpe ((S.isOpenEmbedding_toCompactification hΓ).injective hu ▸ hc τ' hτ' ⟨u, rfl⟩)
  -- a combination with class zero at the point has value zero
  have hval : ∀ c : SChain X 3,
      (∀ τ ∈ (sbdry X 2 c).support, range τ ⊆ (h.ballSystem hΓ).ends (projMap S)) →
      relativeClass ({P v}ᶜ : Set _) (push j 3 c) = 0 → W c = 0 := fun c hc hcl => by
    obtain ⟨b, e, hbe, he⟩ := (relativeClass_eq_zero_iff _ (hmiss c hc)).1 hcl
    obtain ⟨b₁, e₁, hz₁, he₁⟩ := exists_eq_sbdry_add_of_local (exists_halfSpace_chart S)
      (h.isCompact_compl_ends hΓ) (h.isPreconnected_compl_ends hΓ) hpe c hc
      (exists_eq_sbdry_add_of_push (S.isOpenEmbedding_toCompactification hΓ) (S.proj p) c b e
        (fun τ hτ hmem => he τ hτ hmem hPv.symm) hbe)
    rw [hz₁, map_add, hWb, hWe e₁ he₁, add_zero]
  -- the classes of relative cycles at the point
  let Z : AddSubgroup (SChain X 3) := (LinearMap.ker ((supported ℤ ℤ
    {τ : C(Splx 2, X) | range τ ⊆ (h.ballSystem hΓ).ends (projMap S)}).mkQ ∘ₗ
      sbdry X 2)).toAddSubgroup
  have hZ : ∀ c : SChain X 3, c ∈ Z ↔
      ∀ τ ∈ (sbdry X 2 c).support, range τ ⊆ (h.ballSystem hΓ).ends (projMap S) := fun c =>
    (Submodule.Quotient.mk_eq_zero _)
  let φ : Z →+ relativeHomology ℤ univ ({P v}ᶜ : Set (CuspCompactification S.Γ))
      (subset_univ _) 3 :=
    AddMonoidHom.mk' (fun c => relativeClass ({P v}ᶜ : Set _) (push j 3 c.1)) fun c c' => by
      rw [AddSubgroup.coe_add, map_add, relativeClass_add _ _ (hmiss c ((hZ _).1 c.2))
        (hmiss c' ((hZ _).1 c'.2))]
  obtain ⟨n, hn⟩ := hgen.2 (φ ⟨z, (hZ z).2 hz⟩)
  obtain ⟨n', hn'⟩ := hgen.2 (φ ⟨z', (hZ z').2 hz'⟩)
  refine ⟨n, n', fun a b hab => ?_⟩
  let c : Z := a • ⟨z, (hZ z).2 hz⟩ - b • ⟨z', (hZ z').2 hz'⟩
  have hc : φ c = 0 := by
    rw [map_sub, map_zsmul, map_zsmul, ← hn, ← hn']
    simp only [smul_smul, hab, sub_self]
  have := hval c.1 ((hZ _).1 c.2) hc
  rwa [AddSubgroupClass.coe_sub, AddSubgroupClass.coe_zsmul, AddSubgroupClass.coe_zsmul, map_sub,
    map_zsmul, map_zsmul, sub_eq_zero] at this

/-- **Values of relative cycles with one nonzero image are equal.** -/
theorem value_eq_of_apply_eq (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b)
    {A : Type*} [AddCommGroup A] (W : SChain X 3 →ₗ[ℤ] A) (D : A →+ ℝ) :
    letI := cuspAction hΓ
    (∀ e : SChain X 3, (∀ τ ∈ e.support, range τ ⊆ (h.ballSystem hΓ).ends (projMap S)) →
      W e = 0) →
    (∀ c : SChain X 4, W (sbdry X 3 c) = 0) →
    ∀ z z' : SChain X 3,
      (∀ τ ∈ (sbdry X 2 z).support, range τ ⊆ (h.ballSystem hΓ).ends (projMap S)) →
      (∀ τ ∈ (sbdry X 2 z').support, range τ ⊆ (h.ballSystem hΓ).ends (projMap S)) →
      D (W z) = D (W z') → D (W z) ≠ 0 → W z = W z' := by
  intro hWe hWb z z' hz hz' hD h0
  obtain ⟨n, n', key⟩ := h.exists_zsmul_value_eq hΓ W hWe hWb z z' hz hz'
  have h1 := congrArg D (key n' n (mul_comm _ _))
  rw [map_zsmul, map_zsmul, ← hD, zsmul_eq_mul, zsmul_eq_mul, mul_left_inj' h0, Int.cast_inj] at h1
  simpa using key 1 1 (by rw [h1])

end Hyperbolic.CompleteStructure.IsCuspCoordinates

end
