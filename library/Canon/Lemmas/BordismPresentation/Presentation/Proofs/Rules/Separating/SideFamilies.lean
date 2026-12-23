/-
Systems on a side of a separating curve from families of curves of handles.
-/
import Canon.Lemmas.BordismPresentation.Generation.MappingClass.HumphriesChain
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Separating.ClassForm
import Canon.Lemmas.Surface.CrossOnce
import Canon.Lemmas.Surface.Curve
import Canon.Lemmas.Surface.TypeCompact

/-!
# Systems on a side from curves of handles

The handles from one on, or up to one in the reverse order, again have curves of handles.  If
these lie on one side of a curve and the first meridian with a further curve cuts the surface into
a part with the curve and a part with the other handles, they give a system on that side.

## Main results

* `BordismPresentation.Separating.handleCurves_segment`, `handleCurves_reversed`: parts of a row.
* `BordismPresentation.Separating.isSideSystem_of_cut`: the system on a side.
-/

noncomputable section

open Set Topology Surface
open scoped Manifold ContDiff
open BordismPresentation.Generation

namespace BordismPresentation.Separating

variable {Y : Type*} [TopologicalSpace Y] {g n k : ℕ} {α β ν : ℕ → Set Y}

/-- An open embedding carries the curves of handles to curves of handles. -/
theorem handleCurves_image {X : Type*} [TopologicalSpace X] (h : IsHandleCurves g α β ν)
    (Φ : Y ≃ₜ X) :
    IsHandleCurves g (fun i => Φ '' α i) (fun i => Φ '' β i) (fun i => Φ '' ν i) := by
  have hs : ∀ {s : Set Y}, IsSimpleClosedCurve s → IsSimpleClosedCurve (Φ '' s) := by
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨Φ ∘ f, Φ.isEmbedding.comp hf, range_comp _ _⟩
  constructor
  · exact fun i hi => hs (h.isSimpleClosedCurve_a i hi)
  · exact fun i hi => hs (h.isSimpleClosedCurve_b i hi)
  · exact fun i hi => hs (h.isSimpleClosedCurve_v i hi)
  · exact fun i hi => (h.crossOnce_ab i hi).image Φ.isOpenEmbedding
  · exact fun i hi => (h.crossOnce_bv i hi).image Φ.isOpenEmbedding
  · exact fun i hi => (h.crossOnce_vb i hi).image Φ.isOpenEmbedding
  · exact fun i hi j hj e => disjoint_image_of_injective Φ.injective (h.disjoint_aa i hi j hj e)
  · exact fun i hi j hj e => disjoint_image_of_injective Φ.injective (h.disjoint_ab i hi j hj e)
  · exact fun i hi j hj => disjoint_image_of_injective Φ.injective (h.disjoint_av i hi j hj)
  · exact fun i hi j hj e => disjoint_image_of_injective Φ.injective (h.disjoint_bb i hi j hj e)
  · exact fun i hi j hj e e' =>
      disjoint_image_of_injective Φ.injective (h.disjoint_bv i hi j hj e e')
  · exact fun i hi j hj e => disjoint_image_of_injective Φ.injective (h.disjoint_vv i hi j hj e)

/-- The curves of `n` neighbouring handles. -/
theorem handleCurves_segment (h : IsHandleCurves g α β ν) (hk : k + n ≤ g) :
    IsHandleCurves n (fun i => α (k + i)) (fun i => β (k + i)) fun i => ν (k + i) := by
  constructor
  · exact fun i hi => h.isSimpleClosedCurve_a _ (by omega)
  · exact fun i hi => h.isSimpleClosedCurve_b _ (by omega)
  · exact fun i hi => h.isSimpleClosedCurve_v _ (by omega)
  · exact fun i hi => h.crossOnce_ab _ (by omega)
  · exact fun i hi => h.crossOnce_bv _ (by omega)
  · exact fun i hi => h.crossOnce_vb (k + i) (by omega)
  · exact fun i hi j hj e => h.disjoint_aa _ (by omega) _ (by omega) (by omega)
  · exact fun i hi j hj e => h.disjoint_ab _ (by omega) _ (by omega) (by omega)
  · exact fun i hi j hj => h.disjoint_av _ (by omega) _ (by omega)
  · exact fun i hi j hj e => h.disjoint_bb _ (by omega) _ (by omega) (by omega)
  · exact fun i hi j hj e e' =>
      h.disjoint_bv _ (by omega) _ (by omega) (by omega) (by omega)
  · exact fun i hi j hj e => h.disjoint_vv _ (by omega) _ (by omega) (by omega)

/-- The curves of the handles up to `k`, in the reverse order. -/
theorem handleCurves_reversed (h : IsHandleCurves g α β ν) (hk : k < g) :
    IsHandleCurves (k + 1) (fun i => α (k - i)) (fun i => β (k - i)) fun i => ν (k - 1 - i) := by
  constructor
  · exact fun i hi => h.isSimpleClosedCurve_a _ (by omega)
  · exact fun i hi => h.isSimpleClosedCurve_b _ (by omega)
  · exact fun i hi => h.isSimpleClosedCurve_v _ (by omega)
  · exact fun i hi => h.crossOnce_ab _ (by omega)
  · intro i hi
    have := (h.crossOnce_vb (k - 1 - i) (by omega)).symm
    rwa [show k - 1 - i + 1 = k - i by omega] at this
  · intro i hi
    have := (h.crossOnce_bv (k - 1 - i) (by omega)).symm
    rwa [show k - (i + 1) = k - 1 - i by omega]
  · exact fun i hi j hj e => h.disjoint_aa _ (by omega) _ (by omega) (by omega)
  · exact fun i hi j hj e => h.disjoint_ab _ (by omega) _ (by omega) (by omega)
  · exact fun i hi j hj => h.disjoint_av _ (by omega) _ (by omega)
  · exact fun i hi j hj e => h.disjoint_bb _ (by omega) _ (by omega) (by omega)
  · exact fun i hi j hj e e' =>
      h.disjoint_bv _ (by omega) _ (by omega) (by omega) (by omega)
  · exact fun i hi j hj e => h.disjoint_vv _ (by omega) _ (by omega) (by omega)

/-- A connected set off the common part of two closed sets covering the surface lies in one of
them only. -/
theorem subset_compl_of_cut {P Q s : Set Y} (hP : IsClosed P) (hQ : IsClosed Q)
    (hun : P ∪ Q = univ) (hs : IsPreconnected s) (hd : Disjoint s (P ∩ Q))
    (hne : (s ∩ Q).Nonempty) : s ⊆ Pᶜ := by
  refine hs.subset_left_of_subset_union hP.isOpen_compl hQ.isOpen_compl ?_ ?_ ?_
  · rw [Set.disjoint_left]
    exact fun w hw hw' => (hun.symm ▸ mem_univ w : w ∈ P ∪ Q).elim hw hw'
  · intro w hw
    by_cases h : w ∈ P
    exacts [.inr fun h' => Set.disjoint_left.1 hd hw ⟨h, h'⟩, .inl h]
  · obtain ⟨w, hw, hwQ⟩ := hne
    exact ⟨w, hw, fun h => Set.disjoint_left.1 hd hw ⟨h, hwQ⟩⟩

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]

/-- **The system on a side.** -/
theorem isSideSystem_of_cut (Sg : ClosedOriented X g)
    (K : Subgroup (HomeoMod Sg.orientation (∅ : Set X))) (Φ : Y ≃ₜ X)
    (h : IsHandleCurves n α β ν) {γ A y P Q : Set Y}
    (hα : ∀ i < n, α i ⊆ A) (hβ : ∀ i < n, β i ⊆ A) (hν : ∀ i, i + 1 < n → ν i ⊆ A)
    (hy : y ⊆ A) (hy0 : CrossOnce y (β 0)) (hya : ∀ i < n, Disjoint y (α i))
    (hyb : ∀ i < n, i ≠ 0 → Disjoint y (β i)) (hyv : ∀ i, i + 1 < n → Disjoint y (ν i))
    (hP : IsClosed P) (hQ : IsClosed Q) (hun : P ∪ Q = univ) (hint : P ∩ Q = α 0 ∪ y)
    (hγP : γ ⊆ P) (hfar : ∀ i < n, i ≠ 0 → α i ⊆ Q ∧ β i ⊆ Q)
    (hKα : ∀ i < n, i < 2 →
      ∃ τ, IsDehnTwist Sg.orientation ∅ (Φ '' α i) τ ∧ toHomeoMod Sg.orientation τ ∈ K)
    (hKβ : ∀ i < n,
      ∃ τ, IsDehnTwist Sg.orientation ∅ (Φ '' β i) τ ∧ toHomeoMod Sg.orientation τ ∈ K)
    (hKν : ∀ i, i + 1 < n →
      ∃ τ, IsDehnTwist Sg.orientation ∅ (Φ '' ν i) τ ∧ toHomeoMod Sg.orientation τ ∈ K)
    (hKy : ∃ τ, IsDehnTwist Sg.orientation ∅ (Φ '' y) τ ∧ toHomeoMod Sg.orientation τ ∈ K) :
    IsSideSystem Sg K (Φ '' γ) (Φ '' A) n
      (humphriesChain (fun i => Φ '' α i) (fun i => Φ '' β i) fun i => Φ '' ν i) (Φ '' y) := by
  have := Sg.isOfType.connectedSpace
  have hH := (handleCurves_image h Φ).isHumphriesSystem fun x : X =>
    ⟨(chartAt (EuclideanSpace ℝ (Fin 2)) x).trans
      Complex.orthonormalBasisOneI.repr.symm.toHomeomorph.toOpenPartialHomeomorph, by simp⟩
  have hcases := fun {i} (hi : i ∈ humphriesIndices n) =>
    IsHandleCurves.label_cases (a := fun i => Φ '' α i) (b := fun i => Φ '' β i)
      (v := fun i => Φ '' ν i) hi
  have htwo : humphriesChain (fun i => Φ '' α i) (fun i => Φ '' β i) (fun i => Φ '' ν i) 2 =
      Φ '' β 0 := by simp [humphriesChain]
  refine
    { subset := fun m hm => ?_
      subset_extra := image_mono hy
      crossOnce := hH.crossOnce
      disjoint := hH.disjoint
      crossOnce_extra := htwo ▸ hy0.image Φ.isOpenEmbedding
      disjoint_extra := fun m hm hm2 => ?_
      twist := fun m hm => ?_
      twist_extra := hKy
      separates := fun _ W hW hWγ m hm hm1 hm2 hWm => ?_ }
  · rcases hcases hm with ⟨i, hi, -, e⟩ | ⟨i, hi, -, e⟩ | ⟨i, hi, -, e⟩ <;> rw [e]
    exacts [image_mono (hα i hi), image_mono (hβ i hi), image_mono (hν i hi)]
  · rcases hcases hm with ⟨i, hi, -, e⟩ | ⟨i, hi, hmi, e⟩ | ⟨i, hi, -, e⟩ <;> rw [e] <;>
      refine disjoint_image_of_injective Φ.injective ?_
    exacts [hya i hi, hyb i hi (by omega), hyv i hi]
  · rcases hcases hm with ⟨i, hi, hmi, e⟩ | ⟨i, hi, -, e⟩ | ⟨i, hi, -, e⟩ <;> rw [e]
    exacts [hKα i hi (by omega), hKβ i hi, hKν i hi]
  · obtain ⟨s, hs, hsc, hsd, hsQ⟩ : ∃ s,
        humphriesChain (fun i => Φ '' α i) (fun i => Φ '' β i) (fun i => Φ '' ν i) m = Φ '' s ∧
          IsPreconnected s ∧ Disjoint s (α 0 ∪ y) ∧ (s ∩ Q).Nonempty := by
      rcases hcases hm with ⟨i, hi, hmi, e⟩ | ⟨i, hi, hmi, e⟩ | ⟨i, hi, hmi, e⟩
      · refine ⟨α i, e, (h.isSimpleClosedCurve_a i hi).isConnected.isPreconnected,
          (h.disjoint_aa i hi 0 (by omega) (by omega)).union_right (hya i hi).symm, ?_⟩
        rw [inter_eq_left.2 (hfar i hi (by omega)).1]
        exact (h.isSimpleClosedCurve_a i hi).isConnected.nonempty
      · refine ⟨β i, e, (h.isSimpleClosedCurve_b i hi).isConnected.isPreconnected,
          (h.disjoint_ab 0 (by omega) i hi (by omega)).symm.union_right
            (hyb i hi (by omega)).symm, ?_⟩
        rw [inter_eq_left.2 (hfar i hi (by omega)).2]
        exact (h.isSimpleClosedCurve_b i hi).isConnected.nonempty
      · refine ⟨ν i, e, (h.isSimpleClosedCurve_v i hi).isConnected.isPreconnected,
          (h.disjoint_av 0 (by omega) i hi).symm.union_right (hyv i hi).symm, ?_⟩
        obtain ⟨φ, -, hφ, -⟩ := h.crossOnce_vb i hi
        have := hφ.symm ▸ mem_singleton (φ (0, 0))
        exact ⟨_, this.1, (hfar (i + 1) hi (Nat.succ_ne_zero i)).2 this.2⟩
    by_contra hne
    have hWd : Disjoint (Φ ⁻¹' W) (α 0 ∪ y) := Set.disjoint_left.2 fun w hw hw' =>
      hne ⟨Φ w, hw, hw'.imp (mem_image_of_mem Φ) (mem_image_of_mem Φ)⟩
    have h₁ := subset_compl_of_cut hQ hP ((union_comm _ _).trans hun)
      (Φ.isPreconnected_preimage.2 hW) (by rwa [inter_comm, hint]) (by
        obtain ⟨_, hw, w, hwγ, rfl⟩ := hWγ
        exact ⟨w, hw, hγP hwγ⟩)
    have h₂ := subset_compl_of_cut hP hQ hun hsc (by rwa [hint]) hsQ
    obtain ⟨_, hw, hw'⟩ := hWm
    rw [hs] at hw'
    obtain ⟨w, hws, rfl⟩ := hw'
    exact (hun.symm ▸ mem_univ w : w ∈ P ∪ Q).elim (h₂ hws) (h₁ hw)

end BordismPresentation.Separating
