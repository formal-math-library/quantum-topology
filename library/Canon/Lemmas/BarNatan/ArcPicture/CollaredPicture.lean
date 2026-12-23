/-
Drawing planar arc diagrams with arcs that are radial near the circles.
-/
import Canon.Lemmas.BarNatan.ArcPicture.Placing.Collared
import Canon.Lemmas.BarNatan.ArcPicture.Placing.Substitution
import Canon.Lemmas.BarNatan.ArcPicture.Ring
import Canon.Lemmas.BarNatan.RegionSubstUnit

/-!
# Collared pictures of planar arc diagrams

A picture becomes collared when it is placed into a ring and rings are placed into its holes.

## Main results

* `BarNatan.ArcPicture.exists_isRecord_isCollared`: every record has a collared picture.
-/

open Set

noncomputable section

namespace BarNatan.ArcPicture

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ} {k : ℕ}

/-- **Every planar arc diagram has a collared picture.** -/
theorem exists_isRecord_isCollared (c : PlanarArcCode ι ks k) :
    ∃ P : ArcPicture ι ks k, P.IsRecord c ∧ P.IsCollared := by
  obtain ⟨P, hP⟩ := exists_picture c
  -- rings in the holes
  let Q i := ring (strictMono_markAngle (ks i)) (P.angle_hole i) markAngle_mem
    fun _ => P.angle_mem _
  choose r hr using fun i => (Q i).exists_isRecord
  obtain ⟨P₁, h₁⟩ := exists_isPlacing_of_angle_eq (D := P) (E := Q)
    (Equiv.sigmaUnique ι fun _ => Fin 1) fun _ _ => rfl
  have hP₁ : P₁.IsRecord c := by
    obtain ⟨c₁, hc₁⟩ := P₁.exists_isRecord
    have h : c.IsSubst r (Equiv.sigmaUnique ι fun _ => Fin 1) c₁ :=
      ⟨h₁.toArcDiagram_eq hP hr hc₁, h₁.exists_isGluing hP hr hc₁⟩
    exact hc₁.of_iso (h.iso (c.isSubst_radial_right r
      fun i => toArcDiagram_eq_radial _ _ _ _ (hr i)))
  -- a ring around the picture
  let A := ring P₁.angle_outer (strictMono_markAngle k) (fun _ => P₁.angle_mem _) markAngle_mem
  obtain ⟨a, ha⟩ := A.exists_isRecord
  obtain ⟨F, h₂⟩ := exists_isPlacing_of_angle_eq (D := A) (E := fun _ => P₁)
    (Equiv.uniqueSigma fun _ : Fin 1 => ι) fun _ _ => rfl
  have hF : F.IsRecord c := by
    obtain ⟨c₁, hc₁⟩ := F.exists_isRecord
    have h : a.IsSubst (fun _ => c) (Equiv.uniqueSigma fun _ : Fin 1 => ι) c₁ :=
      ⟨h₂.toArcDiagram_eq ha (fun _ => hP₁) hc₁, h₂.exists_isGluing ha (fun _ => hP₁) hc₁⟩
    exact hc₁.of_iso (h.iso (a.isSubst_radial_left c (toArcDiagram_eq_radial _ _ _ _ ha)))
  refine ⟨F, hF, Circle.coe_injective ?_, ?_⟩
  · simpa [HoledDisc.point, A, ring, ringDisc] using h₂.point_none 0
  · obtain ⟨ε, ⟨⟨h₃, h₄⟩, h₅⟩, hε⟩ := (((h₂.eventually_outer.and h₂.eventually_hole).and
      h₁.eventually_hole).and (Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 8 by norm_num))).exists
    refine ⟨ε, hε.1, fun z hz hz' => (h₃ z hz hz').trans ?_, fun i w hw hw' =>
      (h₄ i w hw hw').trans ((h₅ i w hw hw').trans ?_)⟩
    · exact mem_ring_iff_outer _ _ _ _ (by linarith [hε.2]) hz'
    · exact mem_ring_iff_inner _ _ _ _ _ hw (by linarith [hε.2])

end BarNatan.ArcPicture
