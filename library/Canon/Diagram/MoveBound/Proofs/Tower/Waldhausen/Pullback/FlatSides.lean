/-
Flat surfaces with sides are proper surfaces with collars.
-/
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.TargetCrossings
import Canon.Lemmas.LowDimensionalTopology.Tower.KeptDiscs.Move
import Canon.Lemmas.Manifold3.SurfaceSetting
import Canon.Lemmas.NormalSurfaces.CutAlongCollar
import Canon.Lemmas.NormalSurfaces.Haken.Hierarchy.CornerLabels
import Canon.Lemmas.NormalSurfaces.Haken.Retriangulate.HalfCut
import Canon.Lemmas.TopManifold.SubmanifoldBoundary
import Canon.Manifold3.Hierarchy.Proofs.StageSound.FlatSurface

/-!
# Flat surfaces with sides

A flat surface with sides in a listed manifold is a compact surface whose boundary lies on that of
the manifold, with a bicollar.  The surface of a cut of a target has sides.

## Main results

* `LowDimensionalTopology.Tower.exists_flatCollar`.
* `LowDimensionalTopology.Tower.IsTargetCut.exists_isEdgeSideChoice`.
-/

open Set Function Topology NormalSurface NormalSurfaces NormalSurfaces.Retriangulate Manifold3
open NormalSurfaces.Haken NormalSurfaces.Haken.Hierarchy

noncomputable section

namespace LowDimensionalTopology.Tower

section General

variable {τ : Type} {N : ℕ} (x : τ × Fin 10 → ℕ)

/-- The placed flat discs form a closed set. -/
theorem isClosed_placedBand_zero [Finite τ] (V : τ → Fin 4 → Fin N) :
    IsClosed (placedBand V x {0}) := by
  refine isClosed_iUnion_of_finite fun t => (IsCompact.image ?_
    ((placeMap V t).continuous_of_finiteDimensional.comp continuous_subtype_val)).isClosed
  rw [show flatBand x t {0} = ⋃ p : Σ k : Fin 7, Fin (x (t, k.castLE (by norm_num))),
      flatPiece x t p.1 p.2.1 from ext fun y => by
      simp only [flatBand, mem_ofPred_eq, mem_singleton_iff, mem_iUnion, mem_flatPiece_iff,
        sub_eq_zero, Sigma.exists]
      exact exists_congr fun k => ⟨fun ⟨j, hj, e⟩ => ⟨⟨j, hj⟩, e⟩, fun ⟨j, e⟩ => ⟨j.1, j.2, e⟩⟩]
  exact (isClosed_iUnion_of_finite fun p : Σ k : Fin 7, Fin (x (t, k.castLE (by norm_num))) =>
    isClosed_flatPiece x t p.1 p.2.1).isCompact

end General

variable {d : ℕ × List (List ℕ)} {m : ℕ} {V : Fin m → Fin 4 → Fin (d.1 + 1)}
  {x : Fin m × Fin 10 → ℕ} {ν : Fin m × Fin 7 × ℕ → Bool}

/-- **A flat surface with sides is a surface with a bicollar.** -/
theorem exists_flatCollar
    (hspace : tetrahedraSpace d = ⋃ t, (fun v : stdSimplex ℝ (Fin 4) => placeMap V t v) '' univ)
    (hM : TopManifold.IsTopologicalManifold 3 (tetrahedraSpace d))
    (hx : IsLabelledNumbers V x) (hν : IsEdgeSideChoice V x ν) :
    TopManifold.IsTopologicalManifold 2 (flatSet V x) ∧
      (∀ p : flatSet V x, p ∈ TopManifold.boundary 2 (flatSet V x) ↔
        (p : tetrahedraSpace d) ∈ TopManifold.boundary 3 (tetrahedraSpace d)) ∧
      ∃ c : flatSet V x × ℝ → tetrahedraSpace d, IsOpenEmbedding c ∧ ∀ p, c (p, 0) = p := by
  obtain ⟨g, z, μ, i, hz, hμ, hi, hzx, hrange, hplace⟩ := exists_flatHalf hspace hM hx hν
  have hcl : IsClosed (flatSet V x) := by
    rw [show flatSet V x = Subtype.val ⁻¹' placedBand V x {0} by ext p; simp [flatSet, placedBand]]
    exact (isClosed_placedBand_zero x V).preimage continuous_subtype_val
  have hS : flatSet V x = i ⁻¹' flatSurface z g := by
    ext p
    obtain ⟨t, v, -, hv⟩ := by simpa only [hspace, mem_iUnion, mem_image] using p.2
    rw [mem_preimage, ← hz.flatSlab_singleton,
      mem_flatSlab_iff_of_placeMap hz hzx hplace (by simp) (by simp) hv]
    exact ⟨fun ⟨u, w, hw, hu⟩ => (hx.mem_flatBand_iff (by simp) (by simp) (hv.trans hu.symm)).1 hw,
      fun h => ⟨t, v, h, hv⟩⟩
  have hsub := isProperSubmanifold_flatSet hspace hx hz hμ hzx hplace hM hcl
  obtain ⟨c, hc, h0, -, -⟩ := exists_collar_of_isCutAlong
    (hS ▸ isCutAlong_preimage_flatSlab hz hμ hi hrange :
      IsCutAlong (flatSet V x) (i ⁻¹' (flatSlab g z {r | |r| < 1 / 4})ᶜ))
  exact ⟨hsub.isTopologicalManifold hM, hsub.mem_boundary_subtype_iff, c, hc, h0⟩

/-- **The surface of a cut of a target has sides.** -/
theorem IsTargetCut.exists_isEdgeSideChoice {s j : ℕ}
    {V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)}
    {y : Fin (tetraList d).length × Fin 10 → ℕ} (hy : IsTargetCut s j d V y) :
    ∃ ν, IsEdgeSideChoice V y ν := by
  classical
  obtain ⟨pos, hpos⟩ := hy.two_sided
  choose A hA B hB using fun k : Fin 7 =>
    (by decide : ∀ k : Fin 7, ∃ a, a ∈ separatedCorners k ∧ ∃ b, b ∉ separatedCorners k) k
  refine ⟨fun p => decide (pos (V p.1 (A p.2.1)) (V p.1 (B p.2.1))), ?_⟩
  -- the side read from a corner of the support of a point on an edge
  have hread : ∀ t k j (z : stdSimplex ℝ (Fin 4)) b, j < y (t, k.castLE (by norm_num)) →
      z ∈ flatPiece y t k j → (z : Fin 4 → ℝ) b ≠ 0 → ∃ a, a ≠ b ∧ (z : Fin 4 → ℝ) a ≠ 0 ∧
        xor (decide (b ∈ separatedCorners k)) (decide (pos (V t (A k)) (V t (B k)))) =
          decide (pos (V t a) (V t b)) := by
    intro t k j z b hj hz hb
    have hk : y (t, k.castLE (by norm_num)) ≠ 0 := Nat.ne_zero_of_lt hj
    obtain rfl : j = 0 := by have := hy.eq_one hk; omega
    rw [mem_flatPiece_iff, hy.discLevel_eq hk] at hz
    have htot := (Finset.sum_add_sum_compl (separatedCorners k) (z : Fin 4 → ℝ)).trans z.2.2
    simp only [Nat.cast_zero, zero_add] at hz
    obtain ⟨a₁, ha₁, ha₁'⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (show ∑ i ∈ separatedCorners k, (z : Fin 4 → ℝ) i ≠ 0 by intro h; linarith)
    obtain ⟨b₁, hb₁, hb₁'⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (show ∑ i ∈ (separatedCorners k)ᶜ, (z : Fin 4 → ℝ) i ≠ 0 by intro h; linarith)
    rw [Finset.mem_compl] at hb₁
    by_cases hbk : b ∈ separatedCorners k
    · refine ⟨b₁, fun e => hb₁ (e ▸ hbk), hb₁', ?_⟩
      obtain ⟨h₁, h₂⟩ := hpos t k b b₁ hk hbk hb₁
      have h₃ := h₂ _ _ (hA k) (hB k)
      simp only [hbk, decide_true]
      by_cases h : pos (V t b₁) (V t b) <;> simp [h, ← h₃, h₁]
    · refine ⟨a₁, fun e => hbk (e ▸ ha₁), ha₁', ?_⟩
      have h₃ := (hpos t k a₁ b hk ha₁ hbk).2 _ _ (hA k) (hB k)
      simp [hbk, h₃]
  intro t u k k' i i' z z' b b' hi hi' hz hz' he hcard hb hbb
  obtain ⟨a, hab, ha, e⟩ := hread t k i z b hi hz hb
  obtain ⟨b'', hb'', hzb⟩ := exists_label_of_ne_zero hy.numbers.label_injective he hb
  obtain rfl : b'' = b' := hy.numbers.label_injective u (hb''.trans hbb)
  obtain ⟨a', hab', ha', e'⟩ := hread u k' i' z' b'' hi' hz' (hzb ▸ hb)
  obtain ⟨a'', ha'', -⟩ := exists_label_of_ne_zero hy.numbers.label_injective he.symm ha'
  have hcor : a'' = a := by
    have hmem : ∀ c, (z : Fin 4 → ℝ) c ≠ 0 → c = a ∨ c = b := fun c hc => by
      by_contra hcon
      rw [not_or] at hcon
      refine absurd hcard (not_le.2 ?_)
      refine lt_of_lt_of_le ?_ (Finset.card_le_card (s := {c, a, b}) fun i hi => ?_)
      · simp [hcon.1, hcon.2, hab]
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl <;> simp [hc, ha, hb]
    obtain ⟨c, hc, hcz⟩ := exists_label_of_ne_zero hy.numbers.label_injective he.symm ha'
    obtain rfl : c = a'' := hy.numbers.label_injective t (hc.trans ha''.symm)
    refine (hmem c (hcz ▸ ha')).resolve_right fun hcb => hab' ?_
    exact hy.numbers.label_injective u (by rw [← ha'', hcb, hbb])
  rw [e, e', ← ha'', hcor, hbb]

end LowDimensionalTopology.Tower
