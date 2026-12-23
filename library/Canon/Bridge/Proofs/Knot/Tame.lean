import Canon.Other.Proofs.Knot.Sphere.Tame
import Canon.Knot.Tame
import Canon.Knot.Peripheral
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Tame knots as cores of tubes

A knot with a closed tube that is a neighbourhood of it has, after shrinking, a tube that extends
to an open embedding of `S¹ × ℂ`, and conversely; so having a tube, and in the sphere `Knot.IsTame`, is `Canon.IsTameKnot`.
-/

noncomputable section

open Set Topology

namespace Knot

variable {M : Type*} [TopologicalSpace M] {K : Set M}

omit [TopologicalSpace M] in
/-- The core of a solid torus map is the image of the points with vanishing disc coordinate. -/
theorem tubeCore_eq_image (τ : Canon.SolidTorus → M) :
    Canon.tubeCore τ = τ '' {p | (p.2 : ℂ) = 0} := by
  rw [Canon.tubeCore, range_comp]
  congr 1
  ext p
  exact ⟨fun ⟨z, hz⟩ => hz ▸ rfl, fun hp => ⟨p.1, Prod.ext rfl (Subtype.ext hp.symm)⟩⟩

/-- A tube that extends to an open embedding of `S¹ × ℂ` is a tube of its core. -/
theorem isTube_of_isTube {τ : Canon.SolidTorus → M} (hτ : Canon.IsTube τ) :
    IsTube (Canon.tubeCore τ) τ := by
  refine ⟨hτ.isEmbedding, (tubeCore_eq_image τ).symm, ?_⟩
  obtain ⟨f, hf, hτf⟩ := hτ
  refine mem_nhdsSet_iff_exists.2 ⟨f '' (univ ×ˢ Metric.ball (0 : ℂ) 1),
    hf.isOpenMap _ (isOpen_univ.prod Metric.isOpen_ball), ?_, ?_⟩
  · rintro _ ⟨z, rfl⟩
    exact ⟨(z, 0), ⟨mem_univ _, Metric.mem_ball_self one_pos⟩, (hτf (Canon.SolidTorus.core z)).symm⟩
  · rintro _ ⟨⟨z, w⟩, ⟨-, hw⟩, rfl⟩
    exact ⟨(z, ⟨w, Metric.ball_subset_closedBall hw⟩), hτf _⟩

/-- A closed tube shrinks, with the same core, to one that extends to an open embedding of
`S¹ × ℂ`. -/
theorem IsTube.exists_isTube {ν : Circle × Metric.closedBall (0 : ℂ) 1 → M} (h : IsTube K ν) :
    ∃ τ : Canon.SolidTorus → M, Canon.IsTube τ ∧ Canon.tubeCore τ = K := by
  obtain ⟨he, hK, hnb⟩ := h
  obtain ⟨U, hU, hKU, hUν⟩ := mem_nhdsSet_iff_exists.1 hnb
  let c : Metric.closedBall (0 : ℂ) 1 := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hV : IsOpen (ν ⁻¹' U) := hU.preimage he.continuous
  obtain ⟨a, b, -, hb, hua, hcb, hab⟩ := generalized_tube_lemma
    (isCompact_univ (X := Circle)) (isCompact_singleton (x := c)) hV <| by
      rintro ⟨z, w⟩ ⟨-, rfl⟩
      exact hKU (hK ▸ ⟨(z, c), rfl, rfl⟩)
  obtain ⟨B, hB, rfl⟩ := isOpen_induced_iff.1 hb
  obtain ⟨r, hr, hrB⟩ := Metric.isOpen_iff.1 hB 0 (hcb rfl)
  let s : ℝ := min r 1
  have hs : 0 < s := lt_min hr one_pos
  let u := OpenPartialHomeomorph.univBall (0 : ℂ) s
  let g : Circle × ℂ → Circle × ℂ := Prod.map id u
  have hg : IsOpenEmbedding g :=
    IsOpenEmbedding.id.prodMap (u.isOpenEmbedding (OpenPartialHomeomorph.univBall_source _ _))
  have hnorm : ∀ p, ‖(g p).2‖ < s := fun p => mem_ball_zero_iff.1 <|
    OpenPartialHomeomorph.univBall_target (0 : ℂ) hs ▸
      u.map_source (OpenPartialHomeomorph.univBall_source (0 : ℂ) s ▸ mem_univ p.2)
  let j : Circle × ℂ → Circle × Metric.closedBall (0 : ℂ) 1 := fun p =>
    (p.1, ⟨(g p).2, mem_closedBall_zero_iff.2 ((hnorm p).le.trans (min_le_right _ _))⟩)
  let v : Circle × Metric.closedBall (0 : ℂ) 1 → Circle × ℂ := Prod.map id Subtype.val
  have hv : IsEmbedding v := IsEmbedding.id.prodMap IsEmbedding.subtypeVal
  have hj : IsOpenEmbedding j := by
    refine ⟨hv.of_comp_iff.1 hg.isEmbedding, ?_⟩
    have : range j = v ⁻¹' range g := by
      rw [← hv.injective.preimage_image (range j), ← range_comp]
      rfl
    rw [this]
    exact hg.isOpen_range.preimage hv.continuous
  have hjU : ∀ p, ν (j p) ∈ U := fun p => hab ⟨hua (mem_univ _),
    hrB (mem_ball_zero_iff.2 ((hnorm p).trans_le (min_le_left _ _)))⟩
  have hf : IsOpenEmbedding (ν ∘ j) := by
    refine ⟨he.comp hj.isEmbedding, ?_⟩
    obtain ⟨O, hO, hOe⟩ := he.isInducing.isOpen_iff.1 hj.isOpen_range
    have : range (ν ∘ j) = O ∩ U := by
      refine subset_antisymm ?_ fun y hy => ?_
      · rintro _ ⟨p, rfl⟩
        exact ⟨hOe.symm.subset (mem_range_self p), hjU p⟩
      · obtain ⟨q, rfl⟩ := hUν hy.2
        obtain ⟨p, rfl⟩ := hOe.subset hy.1
        exact ⟨p, rfl⟩
    rw [this]
    exact hO.inter hU
  refine ⟨fun p => ν (j (p.1, p.2)), ⟨ν ∘ j, hf, fun _ => rfl⟩, ?_⟩
  rw [← hK]
  have h0 : ∀ z, j (z, 0) = (z, c) := fun z => Prod.ext rfl (Subtype.ext (by
    simp [j, g, u, c]))
  ext y
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨(z, c), rfl, congrArg ν (h0 z).symm⟩
  · rintro ⟨⟨z, w⟩, hw, rfl⟩
    exact ⟨z, (congrArg ν (h0 z)).trans (congrArg ν (Prod.ext rfl (Subtype.ext hw.symm)))⟩

/-- A subset has a tube exactly when it is the core of a tube that extends to an open
embedding. -/
theorem exists_isTube_iff_isTameKnot : (∃ ν, IsTube K ν) ↔ Canon.IsTameKnot K := by
  refine ⟨fun ⟨ν, h⟩ => IsTube.exists_isTube h, ?_⟩
  rintro ⟨τ, hτ, rfl⟩
  exact ⟨τ, isTube_of_isTube hτ⟩

/-- A subset of the sphere is tame exactly when it is the core of a tube that extends to an open
embedding. -/
theorem isTame_iff_isTameKnot {K : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} :
    IsTame K ↔ Canon.IsTameKnot K :=
  exists_isTube_iff_isTameKnot

end Knot
