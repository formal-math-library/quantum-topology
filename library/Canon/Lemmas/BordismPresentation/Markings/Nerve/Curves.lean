/-
Essential curves inside an open piece, and when two of them can be in one marking.
-/
import Canon.Surface.CurveGraph
import Canon.Lemmas.BordismPresentation.Markings.Nerve.Parallel

/-!
# Compatible curves of a piece

An inner curve of `U` is a subset of `U` which is essential in it; two are compatible when they
are disjoint and not parallel in `U`.  A curve compatible with one side of a band and disjoint
from the other misses the band, so it is compatible with both sides; hence homeomorphisms
supported near the band give parallel curves common compatible curves.

## Main definitions and results

* `BordismPresentation.Markings.IsInnerCurve`, `Compat`.
* `BordismPresentation.Markings.exists_compat_of_isParallelIn`: two parallel curves.
* `BordismPresentation.Markings.exists_compat_triple`: three curves, two pairs parallel.
-/

open Set Topology Surface

noncomputable section

namespace BordismPresentation.Markings

variable {S : Type*} [TopologicalSpace S] {U c d e z : Set S} {φ : Circle × ℝ → S}

/-- The set `c` is a curve inside `U` which is essential there. -/
def IsInnerCurve (U c : Set S) : Prop :=
  c ⊆ U ∧ IsEssentialCurve (Subtype.val ⁻¹' c : Set U)

/-- Disjoint curves which do not cobound an annulus in `U`. -/
def Compat (U c d : Set S) : Prop :=
  Disjoint c d ∧ ¬ IsParallelIn U c d

/-- Compatibility is symmetric. -/
theorem Compat.symm (h : Compat U c d) : Compat U d c :=
  ⟨h.1.symm, fun k => h.2 k.symm⟩

omit [TopologicalSpace S] in
/-- A subset of `U` is the image of its trace. -/
theorem image_val_preimage (h : c ⊆ U) : Subtype.val '' (Subtype.val ⁻¹' c : Set U) = c := by
  rw [image_preimage_eq_inter_range, Subtype.range_coe, inter_eq_left.2 h]

/-- An inner curve is a simple closed curve. -/
theorem IsInnerCurve.isSimpleClosedCurve (h : IsInnerCurve U c) : IsSimpleClosedCurve c := by
  obtain ⟨γ, hγ, hr⟩ := h.2.1
  exact ⟨Subtype.val ∘ γ, IsEmbedding.subtypeVal.comp hγ,
    by rw [range_comp, hr, image_val_preimage h.1]⟩

/-- An essential curve of the subspace is an inner curve. -/
theorem isInnerCurve_image_val {C : Set U} (h : IsEssentialCurve C) :
    IsInnerCurve U (Subtype.val '' C) :=
  ⟨Subtype.coe_image_subset U C, by rwa [preimage_image_eq C Subtype.val_injective]⟩

/-- A homeomorphism keeping `U` restricted to it. -/
def restrictHomeo (g : S ≃ₜ S) (hg : g '' U = U) : U ≃ₜ U :=
  (g.image U).trans (Homeomorph.setCongr hg)

/-- The restriction on subsets. -/
theorem image_restrictHomeo (g : S ≃ₜ S) (hg : g '' U = U) (C : Set U) :
    Subtype.val '' (restrictHomeo g hg '' C) = g '' (Subtype.val '' C) := by
  rw [image_image, image_image]
  rfl

/-- A homeomorphism keeping `U` keeps inner curves. -/
theorem IsInnerCurve.image (h : IsInnerCurve U c) (g : S ≃ₜ S) (hg : g '' U = U) :
    IsInnerCurve U (g '' c) := by
  have := isInnerCurve_image_val (h.2.image (restrictHomeo g hg))
  rwa [image_restrictHomeo, image_val_preimage h.1] at this

/-- A homeomorphism keeping `U` keeps compatibility. -/
theorem Compat.image (h : Compat U c d) (g : S ≃ₜ S) (hg : g '' U = U) :
    Compat U (g '' c) (g '' d) :=
  ⟨(disjoint_image_iff g.injective).2 h.1, fun k => h.2 ((isParallelIn_image_iff g hg).1 k)⟩

omit [TopologicalSpace S] in
/-- A set which a map fixes pointwise is its own image. -/
theorem image_eq_of_forall_eq {g : S → S} (h : ∀ x ∈ c, g x = x) : g '' c = c :=
  (image_congr h).trans (image_id' _)

variable [T2Space S]

/-- A curve compatible with one side of a band and disjoint from the other misses the band. -/
theorem IsParallelChart.disjoint_closedStrip (h : IsParallelChart U c d φ)
    (hz : IsInnerCurve U z) (hc : Compat U c z) (hd : Disjoint z d) :
    Disjoint z (closedStrip φ) := by
  refine (h.subset_or_disjoint hz.isSimpleClosedCurve.isConnected.isPreconnected hc.1.symm
    hd).resolve_left fun hs => ?_
  rcases h.boundsDisk_or_isParallelIn hz.isSimpleClosedCurve hs with k | k
  exacts [hz.2.2.1 k, hc.2 k]

/-- A curve compatible with one side of a band and disjoint from the other is compatible with
both. -/
theorem compat_of_isParallelIn (h : IsParallelIn U c d) (hz : IsInnerCurve U z)
    (hc : Compat U c z) (hd : Disjoint z d) : Compat U d z := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨g, hgU, hgc, hgz⟩ := hφ.exists_carry hz.isSimpleClosedCurve.isCompact.isClosed
    (hφ.disjoint_closedStrip hz hc hd)
  have := hc.image g hgU
  rwa [hgc, image_eq_of_forall_eq hgz] at this

/-- A curve compatible with one side of a band is pushed to one compatible with both. -/
theorem exists_compat_of_isParallelIn (h : IsParallelIn U c d) (hz : IsInnerCurve U z)
    (hc : Compat U c z) : ∃ y, IsInnerCurve U y ∧ Compat U c y ∧ Compat U d y := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨g, hgU, hgc, -, hgz⟩ := hφ.exists_push isClosed_empty (empty_disjoint _)
    hz.isSimpleClosedCurve.isCompact hc.1.symm
  have hy := hz.image g hgU
  have hcy : Compat U c (g '' z) := by
    have := hc.image g hgU
    rwa [image_eq_of_forall_eq hgc] at this
  exact ⟨_, hy, hcy, compat_of_isParallelIn ⟨φ, hφ⟩ hy hcy
    (hgz.mono_right hφ.subset_closedStrip.2)⟩

/-- Of three disjoint curves let one be parallel to the other two.  A curve compatible with it is
pushed to one compatible with all three. -/
theorem exists_compat_triple (hd : IsInnerCurve U d) (he : IsInnerCurve U e)
    (hcd : IsParallelIn U c d) (hce : IsParallelIn U c e) (kcd : Disjoint c d) (kce : Disjoint c e)
    (kde : Disjoint d e) (hz : IsInnerCurve U z) (hc : Compat U c z) :
    ∃ y, IsInnerCurve U y ∧ Compat U c y ∧ Compat U d y ∧ Compat U e y := by
  obtain ⟨φ, hφ⟩ := hcd
  obtain ⟨ψ, hψ⟩ := hce
  -- it is enough to push the curve off both bands
  suffices k : ∃ g : S ≃ₜ S, g '' U = U ∧ (∀ x ∈ c, g x = x) ∧ Disjoint (g '' z) d ∧
      Disjoint (g '' z) e by
    obtain ⟨g, hgU, hgc, h1, h2⟩ := k
    have hcy : Compat U c (g '' z) := by
      have := hc.image g hgU
      rwa [image_eq_of_forall_eq hgc] at this
    exact ⟨_, hz.image g hgU, hcy, compat_of_isParallelIn ⟨φ, hφ⟩ (hz.image g hgU) hcy h1,
      compat_of_isParallelIn ⟨ψ, hψ⟩ (hz.image g hgU) hcy h2⟩
  have hone : ∀ {d e : Set S} {φ : Circle × ℝ → S}, IsParallelChart U c d φ →
      e ⊆ openStrip φ → ∃ g : S ≃ₜ S, g '' U = U ∧ (∀ x ∈ c, g x = x) ∧ Disjoint (g '' z) d ∧
        Disjoint (g '' z) e := fun {d e φ} h hs => by
    obtain ⟨g, hgU, hgc, -, hgz⟩ := h.exists_push isClosed_empty (empty_disjoint _)
      hz.isSimpleClosedCurve.isCompact hc.1.symm
    exact ⟨g, hgU, hgc, hgz.mono_right h.subset_closedStrip.2,
      hgz.mono_right (hs.trans (h.closedStrip_eq.symm ▸ subset_union_left))⟩
  rcases hφ.subset_or_disjoint he.isSimpleClosedCurve.isConnected.isPreconnected kce.symm
    kde.symm with k₁ | -
  · exact hone hφ k₁
  rcases hψ.subset_or_disjoint hd.isSimpleClosedCurve.isConnected.isPreconnected kcd.symm
    kde with k₂ | k₂
  · obtain ⟨g, hgU, hgc, h1, h2⟩ := hone hψ k₂
    exact ⟨g, hgU, hgc, h2, h1⟩
  obtain ⟨g₁, hU₁, hc₁, -, hz₁⟩ := hφ.exists_push isClosed_empty (empty_disjoint _)
    hz.isSimpleClosedCurve.isCompact hc.1.symm
  obtain ⟨g₂, hU₂, hc₂, hd₂, hz₂⟩ := hψ.exists_push
    hd.isSimpleClosedCurve.isCompact.isClosed k₂
    (hz.isSimpleClosedCurve.isCompact.image g₁.continuous) (by
      have := (disjoint_image_iff g₁.injective).2 hc.1.symm
      rwa [image_eq_of_forall_eq hc₁] at this)
  have e₀ : ∀ s : Set S, g₁.trans g₂ '' s = g₂ '' (g₁ '' s) := fun s => image_comp g₂ g₁ s
  refine ⟨g₁.trans g₂, ?_, fun x hx => ?_, ?_, ?_⟩
  · rw [e₀, hU₁, hU₂]
  · rw [Homeomorph.trans_apply, hc₁ x hx, hc₂ x hx]
  · rw [e₀, ← image_eq_of_forall_eq hd₂]
    exact (disjoint_image_iff g₂.injective).2 (hz₁.mono_right hφ.subset_closedStrip.2)
  · rw [e₀]
    exact hz₂.mono_right hψ.subset_closedStrip.2

end BordismPresentation.Markings
