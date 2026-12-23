/-
The index of embedded contact homology is well defined.
-/
import Canon.Lemmas.EmbeddedContact.ChernNumber.ChangeFrame
import Canon.Lemmas.EmbeddedContact.ECHIndex.Balance
import Canon.Lemmas.EmbeddedContact.Intersection.ChangeFrame
import Canon.Lemmas.EmbeddedContact.Reparametrisation

/-!
# The ECH index is well defined

## Main results

* `EmbeddedContact.HasECHIndex.unique`: a current has at most one index.
-/

universe u

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace EmbeddedContact

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}

/-- **The ECH index of a current is well defined**: on a closed contact manifold it depends neither
on the parametrisation of its components nor on the trivialisation of the contact planes. -/
theorem HasECHIndex.unique [T2Space M] [CompactSpace M] (hα : Manifold3.IsContactForm o α)
    {p m : Set M →₀ ℕ} {𝒞 : Set (ℝ × M) →₀ ℕ} {I I' : ℤ} (h : HasECHIndex α J p m 𝒞 I)
    (h' : HasECHIndex α J p m 𝒞 I') : I = I' := by
  classical
  obtain ⟨hJ, ψ, hψ, -, u, hu, c, q, n, hc, hq, hn, rfl⟩ := h
  obtain ⟨-, ψ', hψ', -, u', hu', c', q', n', hc', hq', hn', rfl⟩ := h'
  obtain ⟨P, N, hPN, hp, hm⟩ := hu.exists_ends
  choose σ C k he hP hN using hPN
  have hmem : ∀ S ∈ p.support ∪ m.support, 1 ∈ Finset.Icc 1 (max (p S) (m S)) := fun S hS => by
    rw [Finset.mem_union, Finsupp.mem_support_iff, Finsupp.mem_support_iff] at hS
    rw [Finset.mem_Icc]
    omega
  have hC : ∀ i, ∀ z ∈ (u i).punctures, C i z ∈ p.support ∪ m.support := fun i z hz =>
    Finset.mem_union.2 (hu.mem_support hz (he i z hz))
  have hw : ∀ S ∈ p.support ∪ m.support, ∃ w, HasFrameTurns α ψ ψ' S w := fun S hS => by
    obtain ⟨-, h1, -, h2, -, φ, γ, T, -, hγ, rfl, -⟩ := hn S hS 1 (hmem S hS)
    obtain ⟨-, h3, -, h4, -⟩ := hn' _ hS 1 (hmem _ hS)
    exact exists_hasFrameTurns hα ⟨γ, T, hγ, rfl⟩ h1 h3 h2 h4
  choose! w hw using hw
  have hf : ∀ i, IsFramedSurface α ψ' (u i) := fun i => by
    obtain ⟨h1, h2, -, h3, h4, -⟩ := hu.isCurve i
    exact ⟨h3, h1, h2, h4, fun z hz => ⟨σ i z, C i z, k i z, he i z hz,
      (hn' _ (hC i z hz) 1 (hmem _ (hC i z hz))).2.1, fun y _ => hψ'.continuous.continuousAt⟩⟩
  have hΦ : ∀ i, ∃ Φ Ψ, IsPuncturedReparametrisation (u' i) (u i) Φ Ψ := fun i =>
    exists_isPuncturedReparametrisation hα hJ (hu'.isCurve i) (hu.isCurve i)
      ((hu'.image_eq i).trans (hu.image_eq i).symm)
  choose Φ Ψ hΦ using hΦ
  refine (indexValue_eq (w := w) hp hm (fun i => ?_) (fun i j => ?_) (fun S hS r hr => ?_)
    fun S hS r hr => ?_).symm
  · rw [← sum_punctures_eq (hP i) (hN i)]
    exact (hc i).change_frame hα ((hc' i).reparametrise (hf i) (hΦ i)) (he i)
      fun z hz => hw _ (hC i z hz)
  · rw [← sum_punctures_prod_eq (hP i) (hN i) (hP j) (hN j)]
    exact (hq i j).change_frame hα ((hq' i j).reparametrise (hf i) (hf j) (hΦ i) (hΦ j)) (he i)
      (he j) fun z hz => hw _ (hC i z hz)
  · have h1 := Finset.mem_union_left m.support hS
    have h2 := Finset.Icc_subset_Icc_right (le_max_left (p S) (m S)) hr
    exact (hn S h1 r h2).eq_sub hα hJ (hn' S h1 r h2) (hw S h1)
  · have h1 := Finset.mem_union_right p.support hS
    have h2 := Finset.Icc_subset_Icc_right (le_max_right (p S) (m S)) hr
    exact (hn S h1 r h2).eq_sub hα hJ (hn' S h1 r h2) (hw S h1)

end EmbeddedContact
