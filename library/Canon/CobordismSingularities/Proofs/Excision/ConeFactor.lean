import Canon.CobordismSingularities.Collar.Proofs.ConfigProduct.Collar

/-!
# The cones at the greatest codimension

At the greatest codimension the cone on a link over a point of the wall is the product of the link
with the ray over the point, framed by the frame of the wall and the radial vector.  So the cones
over a stratum with one label form a product with the link, and for the point datum the cones are
these rays.

## Main definitions

* `CobordismSingularities.Excision.coneFactor k A`: the rays over a set of points with frames.

## Main results

* `CobordismSingularities.Excision.coneSet_last_eq`: cones at the top are products with the link.
* `CobordismSingularities.Excision.image_moveFactor_coneSet`: moving takes these rays to rays.
-/

open Set Bundle Canon.Bordism
open CobordismSingularities.Collar

noncomputable section

namespace CobordismSingularities.Excision

variable {n k l : ℕ} {X : SingularityShape n (k + 1)}

/-- The rays in the radial direction over a set of points with frames, framed by `coneFrame`. -/
def coneFactor (k : ℕ) (A : Set (Point n l × (Fin n → Ambient n))) :
    Set (Point n l × (Fin n → Ambient n)) :=
  {w | ∃ v ∈ A, ∃ a : ℝ, 0 ≤ a ∧
    w = (((Pi.single 0 a + v.1.1.1, v.1.1.2), v.1.2), coneFrame k v.2)}

/-- **Cones at the top are products.** When the stratum of greatest codimension of a set has only
the label `x`, the cones over it are the product of the rays over it with the link at `x`. -/
theorem coneSet_last_eq (hk : k < n) {x : X.Label (Fin.last k).succ}
    {S : Set (Point n l × ConfigValue X)}
    (hS : ∀ z ∈ S, codim z.2 = k + 1 → z.2.1.ofTopology = ⟨(Fin.last k).succ, x⟩) :
    coneSet (Fin.last k) S = productSet x
      (coneFactor k ((fun z ↦ (z.1, z.2.2)) '' {z | z ∈ S ∧ codim z.2 = k + 1})) := by
  have hrad : radialCoord (k + 1) k = 0 := by simp [radialCoord]
  ext z
  constructor
  · rintro ⟨zS, hzS, y, hy, j, zE, hE, a, ha, hpt, hlab, hd⟩
    have hc : codim zS.2 = k + 1 := by simp [codim, hy]
    obtain rfl : y = x := eq_of_heq (Sigma.mk.inj_iff.1 (hy.symm.trans (hS zS hzS hc))).2
    refine ⟨_, ⟨(zS.1, zS.2.2), ⟨zS, ⟨hzS, hc⟩, rfl⟩, a, ha, rfl⟩, j, zE, hE, ?_, hlab,
      fun d ↦ ?_⟩
    · rw [hpt]
      simp only [Fin.val_last, hrad]
      rw [← add_assoc, add_comm (linkEmb (k + 1) k _) (Pi.single 0 a)]
    · have h := hd d
      by_cases hdj : (d : ℕ) < n - (j : ℕ)
      · rw [dif_pos hdj] at h ⊢
        exact (isConeVector_last_iff hk _ _ _).1 h
      · rw [dif_neg hdj] at h ⊢
        exact h
  · rintro ⟨-, ⟨-, ⟨zS, ⟨hzS, hc⟩, rfl⟩, a, ha, rfl⟩, j, zE, hE, hpt, hlab, hd⟩
    refine ⟨zS, hzS, x, hS zS hzS hc, j, zE, hE, a, ha, ?_, hlab, fun d ↦ ?_⟩
    · rw [hpt]
      simp only [Fin.val_last, hrad]
      rw [← add_assoc, add_comm (linkEmb (k + 1) k _) (Pi.single 0 a)]
    · have h := hd d
      by_cases hdj : (d : ℕ) < n - (j : ℕ)
      · rw [dif_pos hdj] at h ⊢
        exact (isConeVector_last_iff hk _ _ _).2 h
      · rw [dif_neg hdj] at h ⊢
        exact h

/-- **Moving takes cones to cones.** -/
theorem image_moveFactor_coneSet (hk : k < n)
    (S : Set (Point n l × ConfigValue (pointShape n k))) :
    moveFactor k '' coneSet (Fin.last k) S =
      coneFactor k (moveFactor k '' {z | z ∈ S ∧ codim z.2 = k + 1}) := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨-, zS, hzS, hc, a, ha, h₁, h₂⟩ := (mem_coneSet_pointShape_iff hk).1 hz
    refine ⟨_, ⟨zS, ⟨hzS, hc⟩, rfl⟩, a, ha, ?_⟩
    simp only [moveFactor, h₁, h₂, collarMove_add, collarMove_single_zero, moveFrame_coneFrame]
  · rintro ⟨-, ⟨zS, ⟨hzS, hc⟩, rfl⟩, a, ha, rfl⟩
    let v : ConfigValue (pointShape n k) :=
      (WithTopology.toTopology ⊥ ⟨(Fin.last k).castSucc, ⟨le_rfl⟩⟩, coneFrame k zS.2.2)
    refine ⟨(((Pi.single 0 a + zS.1.1.1, zS.1.1.2), zS.1.2), v),
      (mem_coneSet_pointShape_iff hk).2 ⟨rfl, zS, hzS, hc, a, ha, rfl, rfl⟩, ?_⟩
    simp only [moveFactor, v, collarMove_add, collarMove_single_zero, moveFrame_coneFrame]

end CobordismSingularities.Excision
