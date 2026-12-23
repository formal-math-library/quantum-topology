/-
Pushed copies of a punctured surface.
-/
import Canon.Lemmas.EmbeddedContact.Intersection.Ends
import Canon.Lemmas.EmbeddedContact.Intersection.Joined

/-!
# Pushed copies of a punctured surface

## Main definitions

* `EmbeddedContact.Parametrisation.moved`: the surface moved by a map of the contact manifold.

## Main results

* `EmbeddedContact.IsPushed.areJoined`: a pushed copy is joined to the moved surface.
-/

universe u

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace EmbeddedContact

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The punctured surface with its component in the manifold moved by `φ`. -/
def Parametrisation.moved (v : Parametrisation M) [T1Space v.Domain] (φ : M → M) (z : v.surface) :
    ℝ × M :=
  ((v.map z).1, φ (v.map z).2)

variable {v : Parametrisation M} [T2Space v.Domain]
  {D : Type*} [TopologicalSpace D] {f : D → ℝ × M} {φ : M → M} {g : v.Domain → ℝ × M}

/-- A smooth map on the punctured surface. -/
theorem contMDiff_restrict (hg : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ g v.interior) :
    ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ fun z : v.surface => g z := fun z =>
  (hg.contMDiffAt (v.surface.isOpen.mem_nhds z.2)).comp z contMDiff_subtype_val.contMDiffAt

/-- A smooth map moves a smooth surface to a smooth one. -/
theorem contMDiff_moved (hv : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ v.map v.interior)
    (hφ : ContMDiff (𝓡 3) (𝓡 3) ∞ φ) :
    ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (v.moved φ) :=
  (contMDiff_fst.comp (contMDiff_restrict hv)).prodMk
    (hφ.comp (contMDiff_snd.comp (contMDiff_restrict hv)))

/-- A pushed surface is joined to the moved one. -/
theorem IsPushed.areJoined [T2Space M] (h : IsPushed v φ g) (hf : IsProperMap f)
    (hv : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ v.map v.interior)
    (hφ : ContMDiff (𝓡 3) (𝓡 3) ∞ φ)
    (hK : ∃ K : Set (D × v.surface), IsCompact K ∧ ∀ a b, f a = v.moved φ b → (a, b) ∈ K) :
    AreJoined f (v.moved φ) fun z => g z := by
  obtain ⟨-, L, H, hL, hLv, hH, hH01, hHL⟩ := h
  obtain ⟨K, hK, hKm⟩ := hK
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  let c : ℝ → ℝ := fun t => projIcc 0 1 h01 (3 * t - 1)
  have hc : Continuous c := continuous_subtype_val.comp (continuous_projIcc.comp (by fun_prop))
  have hcI : ∀ t, c t ∈ Icc (0 : ℝ) 1 := fun t => (projIcc 0 1 h01 _).2
  let L' : Set v.surface := Subtype.val ⁻¹' L
  have hL' : IsCompact L' := Topology.IsInducing.subtypeVal.isCompact_preimage' hL fun z hz =>
    ⟨⟨z, hLv hz⟩, rfl⟩
  have hcomp : IsCompact ((fun q : ℝ × v.Domain => H q.1 q.2) '' (Icc 0 1 ×ˢ L)) :=
    (isCompact_Icc.prod hL).image_of_continuousOn (hH.mono (prod_mono_right hLv))
  have hoff : ∀ t, ∀ b : v.surface, b ∉ L' → H (c t) b = v.moved φ b := fun t b hb =>
    hHL _ (hcI t) b ⟨b.2, hb⟩
  refine ⟨fun p => H (c p.1) p.2, hH.comp_continuous ((hc.comp continuous_fst).prodMk
    (continuous_subtype_val.comp continuous_snd)) fun p => ⟨hcI _, p.2.2⟩, fun t ht b => ?_,
    fun t ht b => ?_, ⟨K ∪ (f ⁻¹' _) ×ˢ L', hK.union ((hf.isCompact_preimage hcomp).prod hL'),
      fun t a b hab => ?_⟩, L', hL', fun t b hb => ?_⟩
  · have : c t = 0 := congrArg Subtype.val (projIcc_of_le_left h01 (by linarith))
    dsimp only
    rw [this]
    exact (hH01 b b.2).1
  · have : c t = 1 := congrArg Subtype.val (projIcc_of_right_le h01 (by linarith))
    dsimp only
    rw [this]
    exact (hH01 b b.2).2
  · by_cases hb : b ∈ L'
    · exact Or.inr ⟨⟨(c t, b), ⟨hcI t, hb⟩, hab.symm⟩, hb⟩
    · exact Or.inl (hKm a b (hab.trans (hoff t b hb)))
  · refine ((contMDiff_moved hv hφ).comp contMDiff_snd).contMDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [(hL'.isClosed.isOpen_compl.preimage continuous_snd).mem_nhds (x := (t, b)) hb]
      with p hp
    exact hoff _ _ hp

end EmbeddedContact
