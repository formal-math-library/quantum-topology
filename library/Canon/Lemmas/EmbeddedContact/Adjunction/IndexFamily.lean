/-
The index of a holomorphic current from a given component and a given section near one orbit.
-/
import Canon.Lemmas.EmbeddedContact.Adjunction.Inequality
import Canon.Lemmas.EmbeddedContact.Index.Unique

/-!
# The index of a current from given data

The index of a holomorphic current does not depend on the parametrisations of its components and the
section of the contact planes.  So one may prescribe the parametrisation of one component, and the
section near one orbit.

## Main results

* `EmbeddedContact.HasECHIndex.exists_hasFamilyIndex`
-/

open Manifold3 Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  {ψ ψ₀ : (x : M) → TangentSpace (𝓡 3) x} {p m : Set M →₀ ℕ} {𝒞 : Set (ℝ × M) →₀ ℕ}
  {I : ℤ} {v : Parametrisation M} {C : Set M}

/-- A section that is a frame on one orbit can be changed away from it into a frame on finitely many
others. -/
theorem IsFrameOn.exists_forall_isFrameOn [CompactSpace M] [T2Space M] (hα : IsContactForm o α)
    (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M))
    (hψα : ∀ x, α x (fun _ => ψ x) = 0)
    (hψ₀ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ₀ x⟩ : TangentBundle (𝓡 3) M))
    (hψ₀α : ∀ x, α x (fun _ => ψ₀ x) = 0) (hC : C ∈ reebOrbits α) (hψC : IsFrameOn α ψ C)
    {S : Finset (Set M)} (hS : ∀ g ∈ S, g ∈ reebOrbits α ∧ IsFrameOn α ψ₀ g) :
    ∃ ψ' : (x : M) → TangentSpace (𝓡 3) x,
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, ψ' x⟩ : TangentBundle (𝓡 3) M)) ∧
      (∀ x, α x (fun _ => ψ' x) = 0) ∧ (∀ᶠ x in 𝓝ˢ C, ψ' x = ψ x) ∧ ∀ g ∈ S, IsFrameOn α ψ' g := by
  classical
  have h1 : IsClosed (⋃ g ∈ S.erase C, g) := Set.Finite.isClosed_biUnion (S.erase C).finite_toSet
    fun g hg => (isCompact_of_mem_reebOrbits hα (hS g (Finset.mem_of_mem_erase hg)).1).isClosed
  have h2 : Disjoint (⋃ g ∈ S.erase C, g) C := disjoint_iUnion₂_left.2 fun g hg =>
    disjoint_left.2 fun x hx hx' => Finset.ne_of_mem_erase hg
      (eq_of_mem_reebOrbits hα (hS g (Finset.mem_of_mem_erase hg)).1 hC hx hx')
  obtain ⟨f, hf0, hf1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 3) (n := ⊤) h1
    (isCompact_of_mem_reebOrbits hα hC).isClosed h2
  have h3 (x : M) : α x (fun _ => f x • ψ x + (1 - f x) • ψ₀ x) = 0 := by
    let A : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := (ContinuousAlternatingMap.ofSubsingleton ℝ
      (EuclideanSpace ℝ (Fin 3)) ℝ (0 : Fin 1)).symm (α x)
    have h4 {a b : ℝ} {v w : EuclideanSpace ℝ (Fin 3)} (hv : A v = 0) (hw : A w = 0) :
        A (a • v + b • w) = 0 := by simp [hv, hw]
    exact h4 (hψα x) (hψ₀α x)
  refine ⟨fun x => f x • ψ x + (1 - f x) • ψ₀ x, (f.contMDiff.smul_section hψ).add_section
    ((contMDiff_const.sub f.contMDiff).smul_section hψ₀), h3, ?_, fun g hg x hx => ⟨h3 x, ?_⟩⟩
  · filter_upwards [hf1] with x hx
    simp [hx]
  · obtain rfl | hgC := eq_or_ne g C
    · simpa [hf1.self_of_nhdsSet x hx] using (hψC x hx).2
    · simpa [hf0.self_of_nhdsSet x (mem_biUnion (Finset.mem_erase.2 ⟨hgC, hg⟩) hx)] using
        ((hS g hg).2 x hx).2

/-- A component of a current can be parametrised in another way. -/
theorem Parametrises.update [T2Space M] [DecidableEq ↥𝒞.support] (hα : IsContactForm o α)
    (hJ : IsCompatibleStructure α J) {u : ↥𝒞.support → Parametrisation M}
    (h : Parametrises α J p m 𝒞 u) (hv : v.IsCurve α J) {i₀ : ↥𝒞.support}
    (hi₀ : v.image = i₀) : Parametrises α J p m 𝒞 (Function.update u i₀ v) := by
  obtain ⟨h1, h2, P, N, hPN, hp, hm⟩ := id h
  refine ⟨fun i => ?_, fun i => ?_, P, N, fun i => ?_, hp, hm⟩ <;> obtain rfl | hi := eq_or_ne i i₀
  · rwa [Function.update_self]
  · rw [Function.update_of_ne hi]
    exact h1 i
  · rwa [Function.update_self]
  · rw [Function.update_of_ne hi]
    exact h2 i
  · rw [Function.update_self]
    obtain ⟨φ, hφ⟩ := exists_isReparametrisation hα hJ (h1 i) hv ((h2 i).trans hi₀.symm)
    have := (h1 i).2.2.2.1
    have := hv.2.2.2.1
    exact hφ.hasEnds (hPN i)
  · rw [Function.update_of_ne hi]
    exact hPN i

/-- **The index of a current** from a given parametrisation of one component and a given section
near one orbit. -/
theorem HasECHIndex.exists_hasFamilyIndex [CompactSpace M] [T2Space M] (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (h : HasECHIndex α J p m 𝒞 I) (hv : v.IsCurve α J) {i : ↥𝒞.support} (hi : v.image = i)
    (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M))
    (hψα : ∀ x, α x (fun _ => ψ x) = 0) (hC : C ∈ reebOrbits α) (hψC : IsFrameOn α ψ C) :
    ∃ (ψ' : (x : M) → TangentSpace (𝓡 3) x) (u : ↥𝒞.support → Parametrisation M), u i = v ∧
      (∀ᶠ x in 𝓝ˢ C, ψ' x = ψ x) ∧
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, ψ' x⟩ : TangentBundle (𝓡 3) M)) ∧
      (∀ x, α x (fun _ => ψ' x) = 0) ∧ Parametrises α J p m 𝒞 u ∧
      HasFamilyIndex α J ψ' u (fun i => 𝒞 (i : Set (ℝ × M))) p m I := by
  classical
  obtain ⟨hJ, ψ₀, hψ₀, hψ₀α, u₀, hu₀, -, -, n₀, -, -, hn₀, -⟩ := id h
  have hS : ∀ g ∈ p.support ∪ m.support, g ∈ reebOrbits α ∧ IsFrameOn α ψ₀ g := fun g hg => by
    obtain ⟨-, h1, -, -, -, φ, γ, T, -, hγ, hg', -⟩ := hn₀ g hg 1 (Finset.mem_Icc.2 ⟨le_rfl, by
      rw [Finset.mem_union, Finsupp.mem_support_iff, Finsupp.mem_support_iff] at hg
      lia⟩)
    exact ⟨⟨γ, T, hγ, hg'⟩, h1⟩
  obtain ⟨ψ', hψ', hψ'α, hψ'C, hψ'S⟩ := hψC.exists_forall_isFrameOn hα hψ hψα hψ₀ hψ₀α hC hS
  have hu := hu₀.update hα hJ hv hi
  have hfr (j) : IsFramedSurface α ψ' (Function.update u₀ i v j) := by
    obtain ⟨σ, C, a, hue, -⟩ := hu.exists_isEnd
    obtain ⟨h1, h2, -, h3, h4, -⟩ := hu.isCurve j
    refine ⟨h3, h1, h2, h4, fun x hx => ⟨_, _, _, (hue j x hx).1, hψ'S _ ?_, fun y _ =>
      hψ'.continuous.continuousAt⟩⟩
    have h5 := (hue j x hx).1.1.trans_le (hue j x hx).2
    rw [Finset.mem_union, Finsupp.mem_support_iff, Finsupp.mem_support_iff]
    lia
  choose c hc using fun j => exists_hasRelativeChernNumber hα hψ' hψ'α (hfr j)
  choose q hq using fun j k => exists_hasRelativeIntersection hα he hψ' (hfr j) (hfr k)
  have hnn (g : Set M) (k : ℕ) :
      ∃ n, g ∈ p.support ∪ m.support → 0 < k → HasOrbitIndex α J ψ' g k n := by
    by_cases hg : g ∈ p.support ∪ m.support ∧ 0 < k
    · exact (exists_hasOrbitIndex hα hn hJ hψ' (hS g hg.1).1 (hψ'S g hg.1) hg.2).imp
        fun n hn _ _ => hn
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hg⟩
  choose n hn' using hnn
  have hn'' : ∀ g ∈ p.support ∪ m.support, ∀ k ∈ Finset.Icc 1 (max (p g) (m g)),
      HasOrbitIndex α J ψ' g k (n g k) := fun g hg k hk => hn' g k hg (Finset.mem_Icc.1 hk).1
  refine ⟨ψ', Function.update u₀ i v, Function.update_self .., hψ'C, hψ', hψ'α, hu, c, q, n, hc, hq,
    hn'', ?_⟩
  exact (existsUnique_hasECHIndex hα hn hJ he ⟨_, hu⟩).unique h
    ⟨hJ, ψ', hψ', hψ'α, _, hu, c, q, n, hc, hq, hn'', rfl⟩

end EmbeddedContact
