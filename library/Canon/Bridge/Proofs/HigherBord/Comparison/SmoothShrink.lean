import Canon.Bridge.Proofs.HigherBord.Comparison.Shrink
import Canon.Bridge.Proofs.HigherBord.Families.Smooth

/-!
# Shrinking the intervals of smooth tuples of bordisms

A smooth family shrunk along an affine function of the parameter is smooth: the gaps are smooth
functions, since an inverse of a nowhere vanishing smooth function on an extended simplex is
smooth.

## Main results

* `HigherBord.ExtSimplex.IsSmooth.inv`
* `HigherBord.StablePBordTuple.exists_shrink`: smooth families stay smooth.
-/

open Set
open scoped ContDiff

namespace HigherBord

variable {n d m l : ℕ} {k : Fin d → ℕ}

/-- The inverse of a nowhere vanishing smooth function on an extended simplex is smooth. -/
theorem ExtSimplex.IsSmooth.inv {g : ExtSimplex l → ℝ} (hg : IsSmooth g) (h : ∀ s, g s ≠ 0) :
    IsSmooth fun s ↦ (g s)⁻¹ := by
  obtain ⟨G, hG, hGg⟩ := hg
  let π : (Fin (l + 1) → ℝ) → Fin (l + 1) → ℝ := fun x ↦ x + Pi.single 0 (1 - ∑ i, x i)
  have hπ : ∀ x, ∑ i, π x i = 1 := fun x ↦ by simp [π, Finset.sum_add_distrib]
  have hπc : ContDiff ℝ ∞ π := contDiff_id.add ((ContinuousLinearMap.single ℝ (fun _ ↦ ℝ)
    (0 : Fin (l + 1))).contDiff.comp (contDiff_const.sub
      (ContDiff.sum fun i _ ↦ contDiff_apply ℝ ℝ i)))
  refine ⟨fun x ↦ (G (π x))⁻¹, (hG.comp hπc).inv fun x ↦ ?_, fun s ↦ ?_⟩
  · show G (π x) ≠ 0
    rw [hGg ⟨π x, hπ x⟩]
    exact h _
  · show (G (π s.1))⁻¹ = (g s)⁻¹
    rw [show π s.1 = s.1 by simp [π, s.2], hGg]

/-- A finite sum of smooth functions on an extended simplex is smooth. -/
theorem ExtSimplex.isSmooth_sum {ι : Type*} (S : Finset ι) {g : ι → ExtSimplex l → ℝ}
    (hg : ∀ i, IsSmooth (g i)) : IsSmooth fun s ↦ ∑ i ∈ S, g i s := by
  choose G hG hGg using hg
  exact ⟨fun x ↦ ∑ i ∈ S, G i x, ContDiff.sum fun i _ ↦ hG i,
    fun s ↦ Finset.sum_congr rfl fun i _ ↦ hGg i s⟩

/-- The gap of a smooth family is smooth. -/
theorem StablePBordTuple.isSmooth_gap (p : StablePBordTuple n d m k l) (i : Fin d) :
    ExtSimplex.IsSmooth fun s ↦ (p.toFamily.member s).gap i := by
  refine ExtSimplex.IsSmooth.inv ((ExtSimplex.isSmooth_const _).mul
    (ExtSimplex.isSmooth_sum _ fun j ↦ ((p.1.1 i).smooth_b j |>.sub ((p.1.1 i).smooth_a j)).inv
      fun s ↦ (sub_pos.2 ((p.1.1 i).lt j s)).ne')) fun s ↦ ?_
  exact (inv_pos.1 (FamilyMember.gap_pos (μ := p.toFamily.member s)
    (fun i j ↦ (p.1.1 i).lt j s) i)).ne'

/-- A smooth family shrunk along an affine function of the parameter is smooth. -/
theorem StablePBordTuple.exists_shrink (p : StablePBordTuple n d m k l)
    (c : Fin (l + 1) → ℝ) : ∃ q : StablePBordTuple n d m k l, q.toFamily.member =
      fun s ↦ (p.toFamily.member s).shrink (ExtSimplex.affine c s) := by
  let μ := fun s ↦ p.toFamily.member s
  have hlt : ∀ s i j, (μ s).lo i j < (μ s).hi i j := fun s i j ↦ (p.1.1 i).lt j s
  obtain ⟨F, hF⟩ := IsMemberFamily.shrink ⟨p.toFamily, rfl⟩
    ⟨ExtSimplex.affine c, continuous_of_isSmooth (ExtSimplex.isSmooth_affine c)⟩
  have hψ : ExtSimplex.IsSmooth fun s ↦ Real.smoothTransition (ExtSimplex.affine c s) :=
    (ExtSimplex.isSmooth_affine c).comp_contDiff Real.smoothTransition.contDiff
  let I : ∀ i, IntSimplex (k i) l := fun i ↦
    { a := fun j s ↦ ((μ s).shrink (ExtSimplex.affine c s)).lo i j
      b := fun j s ↦ ((μ s).shrink (ExtSimplex.affine c s)).hi i j
      smooth_a := fun j ↦ ((p.1.1 i).smooth_a j).add
        (hψ.mul ((ExtSimplex.isSmooth_const _).mul (p.isSmooth_gap i)))
      smooth_b := fun j ↦ ((p.1.1 i).smooth_b j).sub
        (hψ.mul ((ExtSimplex.isSmooth_const _).mul (p.isSmooth_gap i)))
      lt := fun j s ↦ FamilyMember.shrink_lo_lt_hi (hlt s) _ i j
      a_mono := fun j j' h s ↦ by
        have := F.grid.monotone_lo i s h
        rwa [show (fun j ↦ F.grid.lo i j s) = fun j ↦ (F.member s).lo i j from rfl, hF] at this
      b_mono := fun j j' h s ↦ by
        have := F.grid.monotone_hi i s h
        rwa [show (fun j ↦ F.grid.hi i j s) = fun j ↦ (F.member s).hi i j from rfl, hF] at this }
  have hbox : boxFamily I = boxFamily p.1.1 := by
    ext q
    simp [boxFamily, I, μ, FamilyMember.shrink, ParamFamily.member, StablePBordTuple.toFamily,
      ParamGrid.ofIntSimplex]
  obtain ⟨r, h⟩ := p.2.1
  choose σ hσI hσM using h
  refine ⟨⟨(I, p.1.2), ⟨r, fun β ↦ ⟨
    { σ β with
      I := I
      subset_box := fun x hx ↦ hbox ▸ hσI β ▸ (σ β).subset_box x hx
      isClosed := fun x hx hb ↦ (σ β).isClosed x hx (hσI β ▸ hbox ▸ hb)
      proper := fun K hKB hK ↦ (σ β).proper K (hσI β ▸ hbox ▸ hKB) hK
      cut_submersive := fun i j x hx ha hb ↦ (σ β).cut_submersive i j x hx
        (hσI β ▸ (FamilyMember.lo_le_shrink_lo (hlt x.2.2) _ i j).trans ha)
        (hσI β ▸ hb.trans (FamilyMember.shrink_hi_le_hi (hlt x.2.2) _ i j)) },
    rfl, hσM β⟩⟩, p.2.2⟩, rfl⟩

end HigherBord
