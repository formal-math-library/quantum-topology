/-
Gluings of extended bordisms carrying the union of two framed links.
-/
import Canon.Bridge.Proofs.Bordism.LinkedGluing
import Canon.Bordism.Glue

/-!
# Gluings with links

Two extended bordisms have a gluing, and the images of two framed links in it together make a
framed link.

## Main results

* `BordismB.ExtendedBordismB.exists_gluing_links`.
-/

open scoped Manifold ContDiff
open Set Skein

noncomputable section

namespace BordismB.ExtendedBordismB

variable {M N P : ExtendedSurface}

/-- Two extended bordisms with framed links have a gluing with the union of the links. -/
theorem exists_gluing_links (W₁ : ExtendedBordismB M N) (W₂ : ExtendedBordismB N P)
    (K₁ : FramedLink (𝓡∂ (2 + 1)) W₁.toBordismB.carrier)
    (K₂ : FramedLink (𝓡∂ (2 + 1)) W₂.toBordismB.carrier) :
    ∃ (X : ExtendedBordismB M P) (K : FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier)
      (j₁ : W₁.toBordismB.carrier → X.toBordismB.carrier)
      (j₂ : W₂.toBordismB.carrier → X.toBordismB.carrier),
      W₁.IsGluing W₂ X j₁ j₂ ∧ (K : Set X.toBordismB.carrier) =
        j₁ '' (K₁ : Set W₁.toBordismB.carrier) ∪ j₂ '' (K₂ : Set W₂.toBordismB.carrier) := by
  obtain ⟨Y, j₁, j₂, hg⟩ := BordismB.exists_isGluing W₁.toBordismB W₂.toBordismB
  obtain ⟨β, hβ, -⟩ := N.isLagrangian
  let X : ExtendedBordismB M P := ⟨Y, W₁.weight + W₂.weight -
    β.maslovIndexB (W₁.toBordismB.pushLagrangian M.lagrangian) N.lagrangian
      (W₂.toBordismB.pullLagrangian P.lagrangian)⟩
  obtain ⟨n₁, b₁, hb₁, hbK₁, hi₁⟩ := W₁.toBordismB.exists_bands_interior K₁
  obtain ⟨n₂, b₂, hb₂, hbK₂, hi₂⟩ := W₂.toBordismB.exists_bands_interior K₂
  obtain ⟨hc₁, -⟩ := BordismB.isBandFamily_comp_interior hg.injective_left
    (fun w hw => hg.isLocalDiffeomorphAt_left w (notMem_seam _ hw).2) hb₁ hi₁
  obtain ⟨hc₂, -⟩ := BordismB.isBandFamily_comp_interior hg.injective_right
    (fun w hw => hg.isLocalDiffeomorphAt_right w (notMem_seam _ hw).1) hb₂ hi₂
  have hd : Disjoint (bandSet fun i p => j₁ (b₁ i p)) (bandSet fun i p => j₂ (b₂ i p)) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨i, s, t, ht, rfl⟩ ⟨k, s', t', ht', h'⟩
    obtain ⟨y, hy, -⟩ := (hg.eq_iff _ _).1 h'.symm
    exact (notMem_seam W₁.toBordismB (hi₁ i _)).2
      ((BordismB.IsGluing.mem_outSeam_iff _ _).2 ⟨y, hy⟩)
  exact ⟨X, ⟨_, _, _, hc₁.append hc₂ hd, rfl⟩, j₁, j₂, ⟨hg, β, hβ, rfl⟩,
    by rw [hbK₁, hbK₂, ← bandSet_comp, ← bandSet_comp]; exact bandSet_append _ _⟩

end BordismB.ExtendedBordismB
