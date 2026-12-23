/-
A collar of an edge gives coordinates of a strip along the boundary.
-/
import Canon.Bridge.Proofs.MullerSkein.Shift.CollarZeroPush
import Canon.Lemmas.Skein.MullerShift.StripChart
import Mathlib.Geometry.Manifold.Instances.Icc

/-!
# The coordinates of a collar of an edge

A collar of a component of the boundary of a surface, open on `x < 1`, has a smooth inverse
there, so it gives coordinates of a strip along the boundary.

## Main statements

* `Skein.exists_isStripChart_collar`: the coordinates.
-/

open scoped Manifold ContDiff Topology
open Set Manifold

noncomputable section

namespace Skein

/-- A collar of a component of the boundary, as given by `Skein.exists_edgeCollar`, is open on
`x < 1` and has smooth inverse there: it gives strip coordinates, in which it is the identity. -/
theorem exists_isStripChart_collar {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    {o : Manifold.Orientation (𝓡∂ 2) S} {κ : Icc (0 : ℝ) 1 × ℝ → S}
    (hκ : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞ κ) (hinj : Function.Injective κ)
    (hclosed : IsClosedMap κ) (hopen : IsOpen (κ '' {z | (z.1 : ℝ) < 1}))
    (hpres : Bigon.orientation.Preserves o κ)
    (hbd : ∀ z, (z.1 : ℝ) < 1 → (κ z ∈ (𝓡∂ 2).boundary S ↔ (z.1 : ℝ) = 0)) :
    ∃ (k : S → ℝ × ℝ) (e : ℝ × ℝ → S), IsStripChart (κ '' {z | (z.1 : ℝ) < 1}) k e ∧
      ∀ z : Icc (0 : ℝ) 1 × ℝ, e ((z.1 : ℝ), z.2) = κ z := by
  let Φ : (Icc (0 : ℝ) 1 × ℝ) ≃ₘ^∞⟮(𝓡∂ 1).prod 𝓘(ℝ, ℝ), 𝓡∂ 2⟯
      HalfLineProdRealOverHalfSpace (Icc (0 : ℝ) 1 × ℝ) :=
    ModelChange.diffeomorph ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2)
      (contMDiffOn_halfLineProdReal ∞ _) (contMDiffOn_halfLineProdReal_symm ∞ _) _ _
  have hΦo : (HalfLineProdRealOverHalfSpace.orientation Bigon.orientation).Preserves
      Bigon.orientation Φ.symm :=
    ModelChange.preserves_equiv_symm _ _ Bigon.orientation
  set κ₂ : HalfLineProdRealOverHalfSpace (Icc (0 : ℝ) 1 × ℝ) → S := κ ∘ Φ.symm with hκ₂
  have hκ₂s : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ κ₂ := hκ.comp Φ.symm.contMDiff
  have hκ₂o : (HalfLineProdRealOverHalfSpace.orientation Bigon.orientation).Preserves o κ₂ :=
    fun b => (hpres _).comp (hΦo b) (hκ.mdifferentiable (by simp) _)
      (Φ.symm.mdifferentiable (by simp) _)
  set g : S → Icc (0 : ℝ) 1 × ℝ := Function.invFun κ with hgdef
  have hgl : ∀ z, g (κ z) = z := Function.leftInverse_invFun hinj
  set O : Set S := κ '' {z | (z.1 : ℝ) < 1}
  have hgc : ContinuousOn g O := by
    rw [continuousOn_iff_isClosed]
    intro C hC
    refine ⟨κ '' C, hclosed C hC, ?_⟩
    ext y
    constructor
    · rintro ⟨hy, z, hz, rfl⟩
      exact ⟨⟨z, by rwa [mem_preimage, hgl] at hy, rfl⟩, z, hz, rfl⟩
    · rintro ⟨⟨w, hw, rfl⟩, hy⟩
      exact ⟨by rwa [mem_preimage, hgl], hy⟩
  have hgs : ContMDiffOn (𝓡∂ 2) ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ∞ g O := by
    have h : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ (Φ ∘ g) O := by
      refine contMDiffOn_of_comp hκ₂s (fun b => by
        obtain ⟨A, hA, -⟩ := hκ₂o b
        exact fun v w h => A.injective ((hA v).trans (h.trans (hA w).symm)))
        (Φ.continuous.comp_continuousOn hgc) (contMDiffOn_id.congr ?_)
      rintro _ ⟨z, -, rfl⟩
      simp [hκ₂, hgl]
    exact (Φ.symm.contMDiff.comp_contMDiffOn h).congr fun x _ => by simp
  have hproj : ∀ q ∈ Ico (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      ((projIcc 0 1 zero_le_one q.1 : Icc (0 : ℝ) 1) : ℝ) = q.1 := fun q hq => by
    rw [projIcc_of_mem _ (Ico_subset_Icc_self hq.1)]
  refine ⟨fun x => (((g x).1 : ℝ), (g x).2), fun q => κ (projIcc 0 1 zero_le_one q.1, q.2),
    { isOpen := hopen
      contMDiffOn_toCoord := ?_
      contMDiffOn_ofCoord := ?_
      ofCoord_mem := fun q hq => ?_
      toCoord_mem := ?_
      boundary_iff := fun q hq => ?_ }, fun z => by simp⟩
  · exact ((contMDiff_subtypeVal_Icc.comp contMDiff_fst).comp_contMDiffOn hgs).prodMk_space
      (contMDiff_snd.comp_contMDiffOn hgs)
  · have h1 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 1) ∞
        (fun q : ℝ × ℝ => projIcc (0 : ℝ) 1 zero_le_one q.1) (Ico 0 1 ×ˢ univ) :=
      contMDiffOn_projIcc.comp contDiff_fst.contMDiff.contMDiffOn
        fun q hq => Ico_subset_Icc_self hq.1
    exact hκ.comp_contMDiffOn (h1.prodMk contDiff_snd.contMDiff.contMDiffOn)
  · refine ⟨⟨_, ?_, rfl⟩, ?_⟩
    · show ((projIcc 0 1 zero_le_one q.1 : Icc (0 : ℝ) 1) : ℝ) < 1
      rw [hproj q hq]
      exact hq.1.2
    · simp only [hgl]
      exact Prod.ext (hproj q hq) rfl
  · rintro _ ⟨z, hz, rfl⟩
    simp only [hgl, projIcc_val]
    exact ⟨⟨⟨z.1.2.1, hz⟩, mem_univ _⟩, trivial⟩
  · rw [hbd _ (by rw [hproj q hq]; exact hq.1.2), hproj q hq]

end Skein
