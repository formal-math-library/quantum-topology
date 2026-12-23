/-
A normal filling is a label on its end link.
-/
import Canon.Lasagna.SphereProduct.Proofs.Cut.Evaluation
import Canon.Lemmas.Lasagna.SphereSquare.Cut.DiscsEuler
import Canon.Lemmas.Lasagna.SphereSquare.Cut.EndLink

/-!
# Cutting a normal filling

A bidisc of twice the radius holds the balls of a normal filling, and the surface crosses its
sphere along the end link of that radius.  Outside, one disc for each point at infinity is left,
so evaluation gives a label on the end link with bidegree raised by the number of discs.

## Main results

* `Lasagna.SphereSquare.EndData.exists_endLink_mk_eq`: the label on the end link.
-/

open scoped Manifold ContDiff
open Metric Set AlgebraicTopology

noncomputable section

namespace Lasagna.SphereSquare.EndData

variable {k : Type} [CommRing k] {A : Theory.{0} k 2}

/-- **Cutting.**  A normal filling has the class of a label on an end link, of bidegree raised by
the number of discs. -/
theorem exists_endLink_mk_eq (k₁ k₂ : ℕ) (D : EndData k₁ k₂)
    (F : LabelledFilling A productOrientation (OrientedFramedLink.empty ((𝓡 2).prod (𝓡 2))
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)))
    (hF : D.IsNormalFilling F.filling) :
    ∃ (D' : EndData k₁ k₂) (K : SphereLink)
      (G : Filling productOrientation (OrientedFramedLink.empty ((𝓡 2).prod (𝓡 2))
        (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
        fun _ : Fin 1 => K)
      (v : A.space K (F.degree + (0, ((k₁ + k₂ : ℕ) : ℤ)))),
      D'.IsEndLink K ∧
        SkeinModule.mk ⟨1, fun _ => K, G, fun _ => F.degree + (0, ((k₁ + k₂ : ℕ) : ℤ)),
          fun _ => v⟩ = SkeinModule.mk F := by
  have h : D.radius < 2 * D.radius := by linarith [D.radius_pos]
  have hR : 0 < 2 * D.radius := D.radius_pos.trans h
  obtain ⟨K, hK⟩ := (D.withRadius h.le).exists_isEndLink
  obtain ⟨G, d, v, hG, hd, hmk⟩ := SkeinModule.exists_mk_eq_of_crosses F
    (bidiscBall (2 * D.radius) hR) K
    (by simp [OrientedFramedLink.carrier, OrientedFramedLink.empty])
    (by simp [OrientedFramedLink.carrier, OrientedFramedLink.empty]) (fun i => fun x hx => by
      obtain ⟨z, hz, rfl⟩ := hF.image_subset i hx
      exact (mem_image_bidiscBall_ball_iff hR z).2 ((bidiscRadius_le_max z).trans_lt
        ((max_lt hz.1 hz.2).trans h)))
    (crosses_bidiscBall hF h hK)
  have hχ : eulerCharacteristic G.surface.carrier = ((k₁ + k₂ : ℕ) : ℤ) := by
    rw [hG, carrier_sdiff_bidiscBall hF h,
      D.eulerCharacteristic_discs (inv_pos.2 hR) (inv_strictAnti₀ D.radius_pos h)]
  obtain rfl : d = F.degree + (0, ((k₁ + k₂ : ℕ) : ℤ)) := by
    rw [← hd, hχ]
    ext <;> simp
    ring
  exact ⟨D.withRadius h.le, K, G, v, hK, hmk⟩

end Lasagna.SphereSquare.EndData

end
