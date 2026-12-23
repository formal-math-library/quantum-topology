/-
Tests for the cube of resolutions in singular instanton homology and for the differential of its
first page.
-/
import Canon.AlgebraicTopology.InstantonFloer.Cube.SpectralSequencePage
import Canon.Diagram.ResolutionCube.Sanity
import Canon.InstantonFloer.ArcLink.Sanity
import Canon.InstantonFloer.ResolutionCube
import Canon.InstantonFloer.TangentField.Sanity
import Canon.Khovanov.Homology
import Canon.Knot.SaddleCobordism.Sanity
import Canon.Lemmas.InstantonFloer.CobordismEnds
import Canon.Lemmas.InstantonFloer.ComplexOrientation
import Canon.Lemmas.InstantonFloer.CubeExample.Saddle
import Canon.Lemmas.InstantonFloer.CubeSum
import Canon.Lemmas.InstantonFloer.LineSurface
import Canon.Lemmas.InstantonFloer.SobolevSections.PathOperators
import Canon.Lemmas.InstantonFloer.SobolevSections.Unperturbed
import Canon.Lemmas.InstantonFloer.SphereIntegral
import Canon.Lemmas.InstantonFloer.OrthogonalStructure
import Canon.Lemmas.Supplements.InstantonFloer.CrossingSaddle
import Canon.Lemmas.FurtherProofs.SingularCube.CrossingBalls
import Canon.Lemmas.FurtherProofs.SingularForms.Tame.BanachSpace

/-!
# Tests for `SingularInstanton.ResolutionCubeData` and its first differential

* The surface of a cobordism with the Hopf link: for a product cobordism it is the cylinder over
  the link `K♯`, that is, over `K`, the unknotted circle and its meridian; a point of the
  cobordism lies on it at its own height only.
* The smooth arcs and saddles: the arcs are isotopic to the pictures of an unoriented skein triple;
  the links of a cube with one ball are made of these arcs; the saddle `j` joins the arcs `j` to
  the arcs `j - 1`, is one smooth surface for all times, and is isotopic to the model saddle.
* The differential of a cube of groups: its components, their signs `δ̃`
  (`InstantonFloer.cubeEdgeSignTilde`), and its values on the square with the group `ℤ`; it squares
  to zero when the faces commute, and on a square that does not commute it does not; with the
  unsigned Khovanov maps of the edges it is isomorphic to the Khovanov differential of the diagram.
* The cube of resolutions of a diagram: the link `K (2, …, 2)` has the given diagram and its number
  of components, and different vertices have different links; the surface of a pair `v ≥ u` begins
  with the link of `v` and ends with that of `u`, its boundary is `K_u - K_v`, and `S_vv` is a
  product; the links of a pair, the metrics and the almost complex structures agree outside the
  balls of the crossings where the vertices differ; around a face the two ways give one structure.
* The laws of the cube with examples of what satisfies them and what does not: smoothings directed
  by a checkerboard colouring (the kink), the smoothings at the vertices, the saddles, the Hopf
  link on the surfaces, closed balls, fields that run along the links, metrics that are products
  near the ends, composites in time and their deformation into the concatenation, and complex
  curves with their orientation.
* What the pairs of vertices share: the singular set moves in the balls of the changed crossings
  only, outside all balls there is one metric, the secondary perturbations have differentiable
  gradients, and the almost complex structures are orthogonal already.
* The first differential: its component from the upper to the lower vertex of an edge is the
  map of the cobordism of the edge with the sign of `δ̃`, `-1` on the edges into `(0, …, 0)`
  and `(-1) ^ (N - i)` below vertices that are `1` from `i` on; its other components vanish; it
  squares to zero when the maps commute around the faces; it is the Khovanov differential when the
  maps of the edges are Khovanov's; other framings of the base points give an isomorphic page and
  differential.
-/

noncomputable section

namespace SingularInstanton

namespace ResolutionCubeSanity

open scoped Manifold Quaternion RealInnerProductSpace
open Metric

/-! ### The surface of an edge -/

section Surface

variable {n : ℕ} (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (B : HopfBall L.toSphere)

/-- The components of `K` in the link `K♯`. -/
theorem arcLink_link_castSucc_castSucc (j : Fin n) :
    B.arcLink.link j.castSucc.castSucc = L.toSphere j := by
  show B.meridianDisk.arcLink.link j.castSucc.castSucc = _
  rw [MeridianDisk.arcLink_link_castSucc, HopfBall.link_castSucc]

/-- The unknotted circle of the Hopf link in the link `K♯`. -/
theorem arcLink_link_castSucc_last (θ : ℝ) :
    B.arcLink.link (Fin.last n).castSucc θ = B (ballCircle θ) := by
  show B.meridianDisk.arcLink.link (Fin.last n).castSucc θ = _
  rw [MeridianDisk.arcLink_link_castSucc, HopfBall.link_last]
  rfl

/-- The meridian circle of the Hopf link in the link `K♯`. -/
theorem arcLink_link_last (θ : ℝ) :
    B.arcLink.link (Fin.last (n + 1)) θ = B (ballDisk (Complex.exp (θ * Complex.I))) := by
  show B.meridianDisk.arcLink.link (Fin.last (n + 1)) θ = _
  rw [MeridianDisk.arcLink_link_last]
  rfl

/-- For a product cobordism, the surface with the cylinder over the Hopf link is the cylinder
over the link `K♯`: the pairs of a time and a point of `K`, of the unknotted circle or of its
meridian. -/
theorem hopfSurface_product :
    hopfSurface (L.carrier ×ˢ Set.univ) B =
      {p | ∃ i θ, p.2 = toQuaternion (B.arcLink.link i θ)} := by
  ext p
  constructor
  · rintro (⟨x, ⟨hx, -⟩, hp⟩ | ⟨θ, hp | hp⟩)
    · obtain ⟨j, θ, rfl⟩ : ∃ j θ, L j θ = x := by
        simpa [Knot.Link.carrier] using hx
      exact ⟨j.castSucc.castSucc, θ, by rw [hp, arcLink_link_castSucc_castSucc]; rfl⟩
    · exact ⟨(Fin.last n).castSucc, θ, by rw [hp, arcLink_link_castSucc_last]⟩
    · exact ⟨Fin.last (n + 1), θ, by rw [hp, arcLink_link_last]⟩
  · rintro ⟨i, θ, hp⟩
    induction i using Fin.lastCases with
    | last => exact Or.inr ⟨θ, Or.inr (by rw [hp, arcLink_link_last])⟩
    | cast i =>
      induction i using Fin.lastCases with
      | last => exact Or.inr ⟨θ, Or.inl (by rw [hp, arcLink_link_castSucc_last])⟩
      | cast j =>
        refine Or.inl ⟨L j θ, ⟨Set.mem_iUnion.2 ⟨j, Set.mem_range_self θ⟩, Set.mem_univ _⟩, ?_⟩
        rw [hp, arcLink_link_castSucc_castSucc]
        rfl

/-- The surface at a time `t` is the level `t` of the cobordism: for the cobordism with the one
point `x` at the height `0`, and the ball that is constant with the value of another point `y`,
the image of `x` is not on the surface at a time `t ≠ 0`. -/
theorem notMem_hopfSurface_singleton (x : EuclideanSpace ℝ (Fin 3)) {t : ℝ} (ht : t ≠ 0)
    (y : EuclideanSpace ℝ (Fin 3)) (hxy : x ≠ y) :
    (t, toQuaternion (Knot.stereoInv x)) ∉
      hopfSurface {(x, (0 : ℝ))} fun _ => Knot.stereoInv y := by
  have hq : ∀ z : EuclideanSpace ℝ (Fin 3),
      toQuaternion (Knot.stereoInv x) = toQuaternion (Knot.stereoInv z) → x = z := fun z h =>
    Knot.stereoInv_injective (Subtype.ext (ArcLinkSanity.toQuaternion_injective h))
  rintro (⟨z, hz, e⟩ | ⟨θ, e | e⟩)
  · exact ht (Prod.mk.inj hz).2
  · exact hxy (hq y e)
  · exact hxy (hq y e)

end Surface

/-! ### The smooth arcs and saddles of the balls -/

section Standard

open InstantonFloer.CubeExample Supplements
open scoped ContDiff

/-- The smooth arcs with the number `j` are the image of those of the crossing under the turn that
takes the picture `2` to the picture `j`. -/
theorem crossingArcs_eq (j : ZMod 3) : crossingArcs j = Knot.saddleTurn j '' innerArcs := by
  ext p
  rw [mem_image_innerArcs]
  rfl

/-- The smooth arcs with the number `j` are isotopic in the ball to the picture `j`. -/
theorem isBallIsotopic_crossingArcs (j : ZMod 3) :
    Knot.IsBallIsotopic (Knot.skeinPicture j) (crossingArcs j) :=
  crossingArcs_eq j ▸ isBallIsotopic_innerArcs j

/-- The smooth saddle `j` goes from the arcs `j` to the arcs `j - 1`, and is a product near both
ends. -/
theorem mem_crossingSaddle (j : ZMod 3) (p : EuclideanSpace ℝ (Fin 3)) {t : ℝ} :
    (t ≤ 1 / 8 → ((p, t) ∈ crossingSaddle j ↔ p ∈ crossingArcs j)) ∧
      (7 / 8 ≤ t → ((p, t) ∈ crossingSaddle j ↔ p ∈ crossingArcs (j - 1))) :=
  ⟨fun ht => iff_of_eq (if_pos ht), fun ht =>
    iff_of_eq ((if_neg (by dsimp only; linarith)).trans (if_pos ht))⟩

/-- The pieces of the smooth saddle fit together: it is the part in the closed ball of one smooth
surface, the regular zero set of a smooth map. -/
theorem exists_equation_crossingSaddle (j : ZMod 3) :
    ∃ F : EuclideanSpace ℝ (Fin 3) × ℝ → ℂ, ContDiff ℝ ∞ F ∧
      (∀ x, F x = 0 → Function.Surjective (fderiv ℝ F x)) ∧
        crossingSaddle j = {x | ‖x.1‖ ≤ 1 ∧ F x = 0} := by
  refine ⟨turnEquation j ∘ Prod.swap, (contDiff_turnEquation j).comp
    (contDiff_snd.prodMk contDiff_fst), fun x hx => ?_, crossingSaddle_eq j⟩
  have h := (((contDiff_turnEquation j).differentiable (by simp) x.swap).hasFDerivAt).comp x
    (ContinuousLinearEquiv.prodComm ℝ (EuclideanSpace ℝ (Fin 3)) ℝ).hasFDerivAt
  exact h.fderiv ▸ (surjective_fderiv_turnEquation j hx).comp
    (ContinuousLinearEquiv.prodComm ℝ (EuclideanSpace ℝ (Fin 3)) ℝ).surjective

/-- Between the times `0` and `1` the smooth saddle is the model saddle, up to a homeomorphism that
keeps the time and is the identity outside the open ball. -/
theorem exists_image_saddlePicture_eq (j : ZMod 3) :
    ∃ H : (EuclideanSpace ℝ (Fin 3) × ℝ) ≃ₜ (EuclideanSpace ℝ (Fin 3) × ℝ),
      (∀ q, (H q).2 = q.2) ∧ (∀ q, 1 ≤ ‖q.1‖ → H q = q) ∧
        H '' Knot.saddlePicture j = crossingSaddle j ∩ {x | x.2 ∈ Set.Icc (0 : ℝ) 1} := by
  obtain ⟨H, h₁, h₂, h₃⟩ := exists_homeomorph_image_saddlePicture j
  refine ⟨H, h₁, h₂, h₃.trans (Set.ext fun x => ?_)⟩
  rw [mem_examplePiece, crossingSaddle_eq]
  exact and_comm

/-- The arcs of the crossing pass above and below the centre of the ball, those of the 0-smoothing
on both sides of it, and those of the 1-smoothing before and behind it. -/
theorem single_mem_crossingArcs_iff (j : ZMod 3) (k : Fin 3) :
    EuclideanSpace.single k (√3)⁻¹ ∈ crossingArcs j ↔ k = ![1, 2, 0] j := by
  have h3 : √3 * (√3)⁻¹ = (1 : ℝ) := mul_inv_cancel₀ (by positivity)
  have key (p : EuclideanSpace ℝ (Fin 3)) : p ∈ innerArcs ↔ ‖p‖ ≤ 1 ∧
      (√3 * p 0) ^ 2 - (√3 * p 2) ^ 2 = bend (2 - ((√3 * p 0) ^ 2 + (√3 * p 2) ^ 2)) ∧
        (√3 * p 1) ^ 2 = (√3 * p 2) ^ 2 ∧ 0 ≤ √3 * p 0 * (√3 * p 1) * (√3 * p 2) :=
    and_congr_right fun _ => saddleEquation_eq_zero_iff_first (by norm_num) (√3 • p)
  have h1 : bend (2 - 1) = 1 := by
    rw [bend_of_ge (by norm_num)]
    norm_num
  have h2 : bend 2 = 2 := bend_of_ge (by norm_num)
  have hr (p : EuclideanSpace ℝ (Fin 3)) :
      (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3))).symm p = p := rfl
  have hn : (√3)⁻¹ ≤ (1 : ℝ) := inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by norm_num))
  have hp : ‖EuclideanSpace.single k (√3 : ℝ)⁻¹‖ ≤ 1 := by
    rwa [PiLp.norm_single, Real.norm_of_nonneg (by positivity)]
  rw [crossingArcs_eq, mem_image_innerArcs, and_iff_right hp]
  have e : ballEquation (0, (Knot.saddleTurn j).symm (EuclideanSpace.single k (√3)⁻¹)) = 0 ↔
      (Knot.saddleTurn j).symm (EuclideanSpace.single k (√3)⁻¹) ∈ innerArcs :=
    (and_iff_right (by rwa [LinearIsometryEquiv.norm_map])).symm
  rw [e, key, and_iff_right (by rwa [LinearIsometryEquiv.norm_map])]
  fin_cases j <;> fin_cases k <;>
    simp [Knot.saddleTurn, Knot.thirdTurn_symm_apply, hr, h1, h2]

/-- The links of the cube of resolutions with one ball meet the ball in the smooth arcs. -/
theorem exists_link_standard : ∃ (n : (Fin 1 → ZMod 3) → ℕ)
    (K : ∀ w, Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n w)),
    Knot.IsCubeOfResolutionsWith (Manifold.Orientation.euclidean 3) K (fun _ : Fin 1 => id) ∧
      ∀ w, (K w).carrier ∩ closedBall 0 1 = crossingArcs (w 0) := by
  obtain ⟨n, K, hK⟩ := exists_links
  exact ⟨n, K, isCubeOfResolutionsWith_exampleSet hK, fun w => by
    rw [hK, exampleSet_inter_closedBall, crossingArcs_eq]⟩

end Standard

/-! ### Balls, composites and collars -/

section Helpers

variable {N : ℕ} (φ : Fin N → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))

/-- The balls of disjoint sets of crossings do not meet, when no two of the balls meet. -/
theorem disjoint_crossingBalls
    (hφ : Pairwise fun i j => Disjoint (φ i '' closedBall 0 1) (φ j '' closedBall 0 1))
    {s s' : Set (Fin N)} (h : Disjoint s s') :
    Disjoint (crossingBalls φ s) (crossingBalls φ s') := by
  rw [Set.disjoint_left]
  intro x hx hx'
  obtain ⟨i, hi, p, hp, rfl⟩ := Set.mem_iUnion₂.1 hx
  obtain ⟨j, hj, q, hq, e⟩ := Set.mem_iUnion₂.1 hx'
  have e' : φ j q = φ i p :=
    Knot.stereoInv_injective (Subtype.ext (ArcLinkSanity.toQuaternion_injective e))
  exact Set.disjoint_left.1 (hφ (h.ne_of_mem hi hj)) ⟨p, hp, rfl⟩ ⟨q, hq, e'⟩

/-- The balls form a closed set when the charts are continuous. -/
theorem isClosed_crossingBalls (hφ : ∀ i, Continuous (φ i)) (s : Set (Fin N)) :
    IsClosed (crossingBalls φ s) :=
  (Set.toFinite s).isClosed_biUnion fun i _ =>
    ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1).image
      (continuous_toQuaternion.comp
        (continuous_subtype_val.comp (Knot.continuous_stereoInv.comp (hφ i))))).isClosed

/-- A composite is deformed into the concatenation by sliding the shift: over a set `O` of points
on which both fields are continuous, the first is constant in time on the closed set `B`, the
second off `B`, and the first ends where the second begins, there is a continuous family from one
to the other. -/
theorem exists_homotopy_concatenate {α : Type*} [TopologicalSpace α] [T2Space α] {B : Set ℍ[ℝ]}
    (hB : IsClosed B) {O : Set ℍ[ℝ]} (hO : O ⊆ sphere 0 1) {F₁ F₂ F : ℝ → ℍ[ℝ] → α}
    (hc₁ : ContinuousOn (fun p : ℝ × ℍ[ℝ] => F₁ p.1 p.2) (Set.univ ×ˢ O))
    (hc₂ : ContinuousOn (fun p : ℝ × ℍ[ℝ] => F₂ p.1 p.2) (Set.univ ×ˢ O))
    (h₁ : ∀ t, ∀ x ∈ B ∩ O, F₁ t x = F₁ 1 x)
    (h₂ : ∀ t, ∀ x ∈ O, x ∉ B → F₂ t x = F₂ 0 x)
    (hg : ∀ x ∈ O, F₁ 1 x = F₂ 0 x)
    (hF : IsCompositeAlong (fun _ => sphere 0 1) B F₁ F₂ F) :
    ∃ H : ℝ → ℝ → ℍ[ℝ] → α,
      ContinuousOn (fun p : ℝ × ℝ × ℍ[ℝ] => H p.1 p.2.1 p.2.2)
        (Set.univ ×ˢ Set.univ ×ˢ O) ∧
      ∀ t, ∀ x ∈ O, H 0 t x = concatenate F₁ F₂ t x ∧ H 1 t x = F t x := by
  classical
  refine ⟨fun r t x => concatenate F₁ F₂ (if x ∈ B then t + r else t) x, ?_,
    fun t x hx => ⟨by simp, (hF t x (hO hx)).symm⟩⟩
  -- the concatenation is continuous on the cylinder over `O`
  have hG : ContinuousOn (fun p : ℝ × ℍ[ℝ] => concatenate F₁ F₂ p.1 p.2)
      (Set.univ ×ˢ O) := by
    have h2 : ContinuousOn (fun p : ℝ × ℍ[ℝ] => F₂ (p.1 - 1) p.2) (Set.univ ×ˢ O) :=
      hc₂.comp ((continuous_fst.sub continuous_const).prodMk continuous_snd).continuousOn
        fun p hp => ⟨trivial, hp.2⟩
    refine ContinuousOn.if ?_ (hc₁.mono Set.inter_subset_left) (h2.mono Set.inter_subset_left)
    rintro p ⟨hp, hf⟩
    have e : p.1 = 1 := frontier_le_subset_eq continuous_fst continuous_const hf
    rw [e, sub_self, hg p.2 hp.2]
  -- on the boundary of `B` the two halves of the concatenation do not depend on the time
  have h₂' : ∀ t, ∀ x ∈ O, x ∈ closure (Bᶜ ∩ O) → F₂ t x = F₂ 0 x := by
    intro t x hx hcl
    exact Set.EqOn.of_subset_closure (fun y hy => h₂ t y hy.2 hy.1)
      ((hc₂.comp (continuous_const.prodMk continuous_id).continuousOn
        fun y hy => ⟨trivial, hy⟩).mono Set.inter_subset_right)
      ((hc₂.comp (continuous_const.prodMk continuous_id).continuousOn
        fun y hy => ⟨trivial, hy⟩).mono Set.inter_subset_right)
      (fun y hy => ⟨subset_closure hy, hy.2⟩) (fun y hy => hy.1)
      (⟨hcl, hx⟩ : x ∈ closure (Bᶜ ∩ O) ∩ O)
  have hconst : ∀ t t', ∀ x ∈ O, x ∈ B → x ∈ closure (Bᶜ ∩ O) →
      concatenate F₁ F₂ t x = concatenate F₁ F₂ t' x := by
    intro t t' x hx hxB hcl
    have e : ∀ r, concatenate F₁ F₂ r x = F₁ 1 x := fun r => by
      unfold concatenate
      split_ifs
      · exact h₁ r x ⟨hxB, hx⟩
      · rw [h₂' _ x hx hcl, hg x hx]
    rw [e, e]
  -- glue the two formulas along the closed sets over `B` and over the closure of its complement
  set D : Set (ℝ × ℝ × ℍ[ℝ]) := Set.univ ×ˢ Set.univ ×ˢ O
  set C₁ : Set (ℝ × ℝ × ℍ[ℝ]) := {p | p.2.2 ∈ B}
  set C₂ : Set (ℝ × ℝ × ℍ[ℝ]) := {p | p.2.2 ∈ closure (Bᶜ ∩ O)}
  have hC₁ : IsClosed C₁ := hB.preimage continuous_snd.snd
  have hC₂ : IsClosed C₂ := isClosed_closure.preimage continuous_snd.snd
  have hcov : D ⊆ C₁ ∪ C₂ := fun p hp =>
    (em (p.2.2 ∈ B)).imp id fun h => subset_closure ⟨h, hp.2.2⟩
  have hG₁ : ContinuousOn (fun p : ℝ × ℝ × ℍ[ℝ] =>
      concatenate F₁ F₂ (if p.2.2 ∈ B then p.2.1 + p.1 else p.2.1) p.2.2) (C₁ ∩ D) := by
    refine ContinuousOn.congr (f := fun p => concatenate F₁ F₂ (p.2.1 + p.1) p.2.2) ?_ ?_
    · exact hG.comp (((continuous_snd.fst).add continuous_fst).prodMk
        continuous_snd.snd).continuousOn fun p hp => ⟨trivial, hp.2.2.2⟩
    · exact fun p hp => by simp only [if_pos (show p.2.2 ∈ B from hp.1)]
  have hG₂ : ContinuousOn (fun p : ℝ × ℝ × ℍ[ℝ] =>
      concatenate F₁ F₂ (if p.2.2 ∈ B then p.2.1 + p.1 else p.2.1) p.2.2) (C₂ ∩ D) := by
    refine ContinuousOn.congr (f := fun p => concatenate F₁ F₂ p.2.1 p.2.2) ?_ ?_
    · exact hG.comp ((continuous_snd.fst).prodMk continuous_snd.snd).continuousOn
        fun p hp => ⟨trivial, hp.2.2.2⟩
    · intro p hp
      by_cases h : p.2.2 ∈ B
      · simp only [if_pos h]
        exact hconst _ _ _ hp.2.2.2 h hp.1
      · simp only [if_neg h]
  intro p hp
  have key : ∀ C : Set (ℝ × ℝ × ℍ[ℝ]), IsClosed C → ContinuousOn (fun p : ℝ × ℝ × ℍ[ℝ] =>
      concatenate F₁ F₂ (if p.2.2 ∈ B then p.2.1 + p.1 else p.2.1) p.2.2) (C ∩ D) →
      ContinuousWithinAt (fun p : ℝ × ℝ × ℍ[ℝ] =>
        concatenate F₁ F₂ (if p.2.2 ∈ B then p.2.1 + p.1 else p.2.1) p.2.2) (C ∩ D) p := by
    intro C hC hcont
    by_cases h : p ∈ C
    · exact hcont p ⟨h, hp⟩
    · exact continuousWithinAt_of_notMem_closure fun h' =>
        h (closure_minimal Set.inter_subset_left hC h')
  exact ((key C₁ hC₁ hG₁).union (key C₂ hC₂ hG₂)).mono fun q hq =>
    (hcov hq).imp (fun h => ⟨h, hq⟩) fun h => ⟨h, hq⟩

end Helpers

/-! ### The differential of a cube of groups -/

section Cube

variable {N : ℕ} (M : (Fin N → Fin 2) → Type) [∀ v, AddCommGroup (M v)]
  (f : ∀ (u : Fin N → Fin 2) (i : Fin N), u i = 0 → M (Function.update u i 1) →+ M u)

/-- A vertex with the coordinate `i` equal to `0` is the lower vertex of one edge only in each
direction: raising the coordinate `i'` gives the same vertex as raising `i` only if `i' = i`. -/
theorem update_one_injective {u : Fin N → Fin 2} {i i' : Fin N} (h : u i = 0)
    (e : Function.update u i' 1 = Function.update u i 1) : i' = i := by
  by_contra hne
  have h1 := congrFun e i
  rw [Function.update_self, Function.update_of_ne (Ne.symm hne), h] at h1
  exact absurd h1 (by decide)

/-- The component at `u` of a multiple of an element of the sum of the groups of a cube. -/
theorem zsmul_apply (c : ℤ) (z : DirectSum (Fin N → Fin 2) M) (u : Fin N → Fin 2) :
    (c • z) u = c • z u :=
  map_zsmul (DFinsupp.evalAddMonoidHom u) c z

/-- The component at `u` of an element of the sum of the groups of a cube, as an additive
map. -/
theorem evalAddMonoidHom_apply (z : DirectSum (Fin N → Fin 2) M) (u : Fin N → Fin 2) :
    DFinsupp.evalAddMonoidHom u z = z u :=
  rfl

/-- The differential of a cube of groups carries an element `x` of the group of the upper
vertex `v` of an edge to an element whose component at the lower vertex `u` is the image of `x`
under the map of the edge, with the sign `(-1)^{δ̃(v, u)}`, `δ̃(v, u) = ∑_{k ≥ i} v_k`. -/
theorem cubeDifferential_of_apply (u : Fin N → Fin 2) (i : Fin N) (h : u i = 0)
    (x : M (Function.update u i 1)) :
    cubeDifferential M f (DirectSum.of M (Function.update u i 1) x) u =
      (-1 : ℤ) ^ (∑ k ∈ Finset.Ici i, (Function.update u i 1 k : ℕ)) • f u i h x := by
  classical
  unfold cubeDifferential
  rw [AddMonoidHom.finsetSum_apply, DFinsupp.finsetSum_apply, Finset.sum_eq_single u]
  · rw [AddMonoidHom.finsetSum_apply, DFinsupp.finsetSum_apply, Finset.sum_eq_single i]
    · rw [dif_pos h, AddMonoidHom.smul_apply, zsmul_apply, AddMonoidHom.comp_apply,
        AddMonoidHom.comp_apply, DirectSum.of_eq_same, evalAddMonoidHom_apply,
        DirectSum.of_eq_same]
    · intro i' _ hi'
      by_cases h' : u i' = 0
      · rw [dif_pos h']
        have hne : Function.update u i' 1 ≠ Function.update u i 1 := fun e =>
          hi' (update_one_injective h e)
        rw [AddMonoidHom.smul_apply, zsmul_apply, AddMonoidHom.comp_apply,
          AddMonoidHom.comp_apply, evalAddMonoidHom_apply,
          DirectSum.of_eq_of_ne _ _ _ hne, map_zero, map_zero, DirectSum.zero_apply, smul_zero]
      · rw [dif_neg h']
        rfl
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  · intro u' _ hu'
    rw [AddMonoidHom.finsetSum_apply, DFinsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun i' _ => ?_
    by_cases h' : u' i' = 0
    · rw [dif_pos h', AddMonoidHom.smul_apply, zsmul_apply, AddMonoidHom.comp_apply,
        DirectSum.of_eq_of_ne _ _ _ hu'.symm, smul_zero]
    · rw [dif_neg h']
      rfl
  · intro hu
    exact absurd (Finset.mem_univ u) hu

/-- The differential of a cube of groups carries the group of a vertex `v` into the groups of
the vertices one step below `v` only: the component at `w` of the image of an element of the
group of `v` vanishes unless `v` is `w` with one coordinate raised from `0` to `1`. -/
theorem cubeDifferential_of_apply_eq_zero (v w : Fin N → Fin 2) (x : M v)
    (h : ∀ i, w i = 0 → Function.update w i 1 ≠ v) :
    cubeDifferential M f (DirectSum.of M v x) w = 0 := by
  classical
  unfold cubeDifferential
  rw [AddMonoidHom.finsetSum_apply, DFinsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun u _ => ?_
  rw [AddMonoidHom.finsetSum_apply, DFinsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases h' : u i = 0
  · rw [dif_pos h', AddMonoidHom.smul_apply, zsmul_apply, AddMonoidHom.comp_apply,
      AddMonoidHom.comp_apply, evalAddMonoidHom_apply]
    by_cases huw : u = w
    · subst huw
      rw [DirectSum.of_eq_of_ne _ _ _ (h i h'), map_zero, map_zero, DirectSum.zero_apply,
        smul_zero]
    · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm huw), smul_zero]
  · rw [dif_neg h']
    rfl

/-- A cube of dimension zero has the differential zero. -/
theorem cubeDifferential_zero (M : (Fin 0 → Fin 2) → Type) [∀ v, AddCommGroup (M v)]
    (f : ∀ (u : Fin 0 → Fin 2) (i : Fin 0), u i = 0 → M (Function.update u i 1) →+ M u) :
    cubeDifferential M f = 0 := by
  unfold cubeDifferential
  simp

/-- The exponent of the sign of an edge is Kronheimer and Mrowka's number `δ̃(v, u)`, the sum
of the coordinates of the upper vertex `v` from the coordinate at which `v` and `u` differ on
(`InstantonFloer.cubeEdgeSignTilde`). -/
theorem sum_Ici_eq_cubeEdgeSignTilde (u : Fin N → Fin 2) (i : Fin N) (h : u i = 0) :
    ((∑ k ∈ Finset.Ici i, (Function.update u i 1 k : ℕ) : ℕ) : ℤ) =
      InstantonFloer.cubeEdgeSignTilde (fun k => ((Function.update u i 1 k : ℕ) : ℤ))
        fun k => ((u k : ℕ) : ℤ) := by
  classical
  unfold InstantonFloer.cubeEdgeSignTilde
  have hs : Finset.univ.filter (fun k : Fin N => ∃ j ≤ k,
      ((Function.update u i 1 j : ℕ) : ℤ) ≠ ((u j : ℕ) : ℤ)) = Finset.Ici i := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ici]
    constructor
    · rintro ⟨j, hj, hne⟩
      by_cases hji : j = i
      · exact hji ▸ hj
      · rw [Function.update_of_ne hji] at hne
        exact absurd rfl hne
    · intro hk
      refine ⟨i, hk, ?_⟩
      rw [Function.update_self, h]
      norm_num
  rw [hs]
  push_cast
  rfl

/-- Raising a coordinate `j` of a vertex from `0` to `1` adds one to the sum of its coordinates
from `i` on when `i ≤ j`, and does not change it otherwise. -/
theorem sum_Ici_update (w : Fin N → Fin 2) (j : Fin N) (hw : w j = 0) (i : Fin N) :
    ∑ k ∈ Finset.Ici i, (Function.update w j 1 k : ℕ) =
      ∑ k ∈ Finset.Ici i, (w k : ℕ) + if i ≤ j then 1 else 0 := by
  classical
  have e : (fun k => ((Function.update w j 1 k : Fin 2) : ℕ)) =
      Function.update (fun k => (w k : ℕ)) j 1 := by
    funext k
    by_cases hk : k = j
    · subst hk
      simp
    · simp [Function.update_of_ne hk]
  rw [show ∑ k ∈ Finset.Ici i, (Function.update w j 1 k : ℕ) =
    ∑ k ∈ Finset.Ici i, Function.update (fun k => (w k : ℕ)) j 1 k from by rw [← e]]
  split_ifs with hij
  · rw [Finset.sum_update_of_mem (Finset.mem_Ici.2 hij),
      ← Finset.add_sum_erase _ (fun k => (w k : ℕ)) (Finset.mem_Ici.2 hij), hw,
      Finset.sdiff_singleton_eq_erase]
    simp
    ring
  · rw [Finset.sum_update_of_notMem (fun hm => hij (Finset.mem_Ici.1 hm)), add_zero]

/-- The two ways around a square face of the cube have opposite signs: for a vertex `u` with
the coordinates `i < j` equal to `0`, the sum of the four exponents of the edges of the face is
odd.  So the differential of a cube of groups squares to zero when the maps of the edges commute
around every face. -/
theorem odd_sum_square (u : Fin N → Fin 2) {i j : Fin N} (hij : i < j) (hi : u i = 0)
    (hj : u j = 0) :
    Odd ((∑ k ∈ Finset.Ici i, (Function.update (Function.update u j 1) i 1 k : ℕ)) +
      (∑ k ∈ Finset.Ici j, (Function.update u j 1 k : ℕ)) +
      ((∑ k ∈ Finset.Ici j, (Function.update (Function.update u i 1) j 1 k : ℕ)) +
        ∑ k ∈ Finset.Ici i, (Function.update u i 1 k : ℕ))) := by
  have hji : (Function.update u j 1) i = 0 := by
    rw [Function.update_of_ne hij.ne, hi]
  have hij' : (Function.update u i 1) j = 0 := by
    rw [Function.update_of_ne hij.ne', hj]
  rw [sum_Ici_update _ i hji i, sum_Ici_update u j hj i, sum_Ici_update u j hj j,
    sum_Ici_update _ j hij' j, sum_Ici_update u i hi j, sum_Ici_update u i hi i,
    if_pos le_rfl, if_pos hij.le, if_pos le_rfl, if_neg (not_le.2 hij)]
  exact ⟨(∑ k ∈ Finset.Ici i, (u k : ℕ)) + ∑ k ∈ Finset.Ici j, (u k : ℕ) + 2, by ring⟩

/-- Two signs whose exponents have an odd sum are opposite. -/
theorem neg_one_pow_add_eq_zero {p q : ℕ} (h : Odd (p + q)) :
    (-1 : ℤ) ^ p + (-1 : ℤ) ^ q = 0 := by
  rcases Nat.even_or_odd p with hp | hp
  · rw [hp.neg_one_pow, (Nat.odd_add.1 h).not.1 (Nat.not_odd_iff_even.2 hp) |>
      Nat.not_even_iff_odd.1 |>.neg_one_pow]
    norm_num
  · rw [hp.neg_one_pow, ((Nat.odd_add.1 h).1 hp).neg_one_pow]
    norm_num

/-- The component at a vertex `u` of the image of an element under the differential of a cube
of groups: the signed sum of the images of the components at the upper ends of the edges
that end at `u`. -/
theorem cubeDifferential_apply (z : DirectSum (Fin N → Fin 2) M) (u : Fin N → Fin 2) :
    cubeDifferential M f z u = ∑ i : Fin N,
      if h : u i = 0 then
        (-1 : ℤ) ^ (∑ k ∈ Finset.Ici i, (Function.update u i 1 k : ℕ)) •
          f u i h (z (Function.update u i 1))
      else 0 := by
  classical
  unfold cubeDifferential
  rw [AddMonoidHom.finsetSum_apply, DFinsupp.finsetSum_apply, Finset.sum_eq_single u]
  · rw [AddMonoidHom.finsetSum_apply, DFinsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with h
    · rw [AddMonoidHom.smul_apply, zsmul_apply, AddMonoidHom.comp_apply,
        AddMonoidHom.comp_apply, DirectSum.of_eq_same, evalAddMonoidHom_apply]
    · rfl
  · intro u' _ hu'
    rw [AddMonoidHom.finsetSum_apply, DFinsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    split_ifs with h
    · rw [AddMonoidHom.smul_apply, zsmul_apply, AddMonoidHom.comp_apply,
        DirectSum.of_eq_of_ne _ _ _ hu'.symm, smul_zero]
    · rfl
  · intro hu
    exact absurd (Finset.mem_univ u) hu

/-- The anticommutation around the faces: when the maps of the edges commute around every
square face, the differential of the cube squares to zero. -/
theorem cubeDifferential_comp_self
    (hc : ∀ (z : DirectSum (Fin N → Fin 2) M) (u : Fin N → Fin 2) (i j : Fin N) (hi : u i = 0)
      (hj : u j = 0) (hij : Function.update u i 1 j = 0) (hji : Function.update u j 1 i = 0),
      f u i hi (f (Function.update u i 1) j hij
          (z (Function.update (Function.update u i 1) j 1))) =
        f u j hj (f (Function.update u j 1) i hji
          (z (Function.update (Function.update u j 1) i 1))))
    (z : DirectSum (Fin N → Fin 2) M) : cubeDifferential M f (cubeDifferential M f z) = 0 := by
  classical
  refine DFinsupp.ext fun u => ?_
  let g : Fin N × Fin N → M u := fun p =>
    if hi : u p.1 = 0 then
      if hj : Function.update u p.1 1 p.2 = 0 then
        ((-1 : ℤ) ^ (∑ k ∈ Finset.Ici p.1, (Function.update u p.1 1 k : ℕ)) *
          (-1 : ℤ) ^ (∑ k ∈ Finset.Ici p.2,
            (Function.update (Function.update u p.1 1) p.2 1 k : ℕ))) •
          f u p.1 hi (f (Function.update u p.1 1) p.2 hj
            (z (Function.update (Function.update u p.1 1) p.2 1)))
      else 0
    else 0
  have e : cubeDifferential M f (cubeDifferential M f z) u = ∑ p, g p := by
    rw [cubeDifferential_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [g]
    split_ifs with hi
    · rw [cubeDifferential_apply, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs with hj
      · rw [map_zsmul, smul_smul]
      · rw [map_zero, smul_zero]
    · simp
  rw [e, DirectSum.zero_apply]
  refine Finset.sum_involution (fun p _ => p.swap) ?_ ?_ (fun p _ => Finset.mem_univ _)
    fun p _ => p.swap_swap
  · rintro ⟨i, j⟩ -
    simp only [g, Prod.swap_prod_mk]
    by_cases hij : i = j
    · subst hij
      simp
    · by_cases hi : u i = 0
      · by_cases hj : u j = 0
        · have h1 : Function.update u i 1 j = 0 := by rw [Function.update_of_ne (Ne.symm hij), hj]
          have h2 : Function.update u j 1 i = 0 := by rw [Function.update_of_ne hij, hi]
          rw [dif_pos hi, dif_pos h1, dif_pos hj, dif_pos h2, hc z u i j hi hj h1 h2, ← add_smul]
          rcases lt_or_gt_of_ne hij with hlt | hlt
          · have := odd_sum_square u hlt hi hj
            rw [← pow_add, ← pow_add]
            convert zero_smul ℤ _
            exact neg_one_pow_add_eq_zero (by
              convert this using 1
              ring)
          · have := odd_sum_square u hlt hj hi
            rw [← pow_add, ← pow_add]
            convert zero_smul ℤ _
            exact neg_one_pow_add_eq_zero (by
              convert this using 1
              ring)
        · have h1 : Function.update u i 1 j ≠ 0 := by rwa [Function.update_of_ne (Ne.symm hij)]
          rw [dif_pos hi, dif_neg h1, dif_neg hj, add_zero]
      · rw [dif_neg hi]
        by_cases hj : u j = 0
        · have h2 : Function.update u j 1 i ≠ 0 := by rwa [Function.update_of_ne hij]
          rw [dif_pos hj, dif_neg h2, add_zero]
        · rw [dif_neg hj, add_zero]
  · rintro ⟨i, j⟩ - hp e'
    have hji : j = i := (Prod.mk.inj e').1
    subst hji
    simp [g] at hp

/-- On the square with the group `ℤ` at every vertex the commutation is needed: with the map of
one edge doubled and the identity along the others, the square of the differential carries the
top vertex to a non-zero element. -/
theorem cubeDifferential_comp_self_ne_zero :
    cubeDifferential (fun _ : Fin 2 → Fin 2 => ℤ)
      (fun u i _ => if u = ![0, 0] ∧ i = 0 then 2 • AddMonoidHom.id ℤ else AddMonoidHom.id ℤ)
      (cubeDifferential (fun _ : Fin 2 → Fin 2 => ℤ)
        (fun u i _ => if u = ![0, 0] ∧ i = 0 then 2 • AddMonoidHom.id ℤ else AddMonoidHom.id ℤ)
        (DirectSum.of (fun _ : Fin 2 → Fin 2 => ℤ) ![1, 1] 1)) ![0, 0] = 1 := by
  simp [cubeDifferential_apply, Fin.sum_univ_two, of_const_apply]
  decide

/-- On the square, the edge from `(1, 1)` to `(0, 1)` has the sign `+`, and the edges from
`(1, 1)` to `(1, 0)`, from `(0, 1)` to `(0, 0)` and from `(1, 0)` to `(0, 0)` have the sign
`-`. -/
theorem signs_square :
    (-1 : ℤ) ^ (∑ k ∈ Finset.Ici (0 : Fin 2), (Function.update ![0, 1] 0 1 k : ℕ)) = 1 ∧
      (-1 : ℤ) ^ (∑ k ∈ Finset.Ici (1 : Fin 2), (Function.update ![1, 0] 1 1 k : ℕ)) = -1 ∧
      (-1 : ℤ) ^ (∑ k ∈ Finset.Ici (1 : Fin 2), (Function.update ![0, 0] 1 1 k : ℕ)) = -1 ∧
      (-1 : ℤ) ^ (∑ k ∈ Finset.Ici (0 : Fin 2), (Function.update ![0, 0] 0 1 k : ℕ)) = -1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-- The cube of dimension two with the group `ℤ` at every vertex and the identity along every
edge: the differential carries the generator of the vertex `(1, 1)` to the generator of the
vertex `(0, 1)` minus the generator of the vertex `(1, 0)`, the signs of `δ̃ = 2` and
`δ̃ = 1`. -/
theorem cubeDifferential_square :
    cubeDifferential (fun _ : Fin 2 → Fin 2 => ℤ) (fun _ _ _ => AddMonoidHom.id ℤ)
        (DirectSum.of (fun _ : Fin 2 → Fin 2 => ℤ) (Function.update ![0, 1] 0 1) 1) ![0, 1] = 1 ∧
      cubeDifferential (fun _ : Fin 2 → Fin 2 => ℤ) (fun _ _ _ => AddMonoidHom.id ℤ)
        (DirectSum.of (fun _ : Fin 2 → Fin 2 => ℤ) (Function.update ![1, 0] 1 1) 1) ![1, 0] =
          -1 := by
  constructor
  · rw [cubeDifferential_of_apply (fun _ : Fin 2 → Fin 2 => ℤ) (fun _ _ _ => AddMonoidHom.id ℤ)
      ![0, 1] 0 rfl]
    decide
  · rw [cubeDifferential_of_apply (fun _ : Fin 2 → Fin 2 => ℤ) (fun _ _ _ => AddMonoidHom.id ℤ)
      ![1, 0] 1 rfl]
    decide

end Cube

/-! ### Comparison with the Khovanov complex -/

section Khovanov

open KhovanovB

variable {D : Diagram.PD}

/-- The labels of the circles of the smoothing at a vertex, the coordinate `0` of the cube being
the 1-smoothing: the cube of instanton groups lowers the coordinates. -/
abbrev LabelsAt (D : Diagram.PD) (v : Fin D.numCrossings → Fin 2) : Type :=
  D.Circle (fun c => decide (v c = 0)) → Bool

/-- The map of an edge of the Khovanov cube without its sign, as a map between the free groups on
the labels at its upper and at its lower vertex. -/
def edgeMapAt (u : Fin D.numCrossings → Fin 2) (i : Fin D.numCrossings) :
    (LabelsAt D (Function.update u i 1) → ℤ) →+ (LabelsAt D u → ℤ) where
  toFun g l := ∑ l', g l' *
    edgeIncidence mulCoeff comulCoeff D i ⟨fun c => decide (Function.update u i 1 c = 0), l'⟩
      ⟨fun c => decide (u c = 0), l⟩
  map_zero' := by
    funext l
    simp
  map_add' g g' := by
    funext l
    simp [add_mul, Finset.sum_add_distrib]

/-- The vertices of the cube are the states of the diagram. -/
def vertexEquiv (D : Diagram.PD) : (Fin D.numCrossings → Fin 2) ≃ D.State where
  toFun v c := decide (v c = 0)
  invFun s c := if s c then 0 else 1
  left_inv v := by
    funext c
    by_cases h : v c = 0
    · simp [h]
    · simp [Fin.eq_one_of_ne_zero _ h]
  right_inv s := by
    funext c
    cases h : s c <;> simp [h]

/-- The vertices with their labels are the enhanced states. -/
def labelEquiv (D : Diagram.PD) :
    (Σ v : Fin D.numCrossings → Fin 2, LabelsAt D v) ≃ EnhancedState D :=
  (Equiv.sigmaCongrLeft (β := fun s : D.State => D.Circle s → Bool) (vertexEquiv D)).trans
    (EnhancedState.equivSigma D).symm

/-- The sign of a vertex by which the two sign conventions of the cube differ: `-1` to the sum
of the numbers of its coordinates `1` and of the binomial coefficient `C(|v| + 1, 2)`. -/
def vertexSign {N : ℕ} (v : Fin N → Fin 2) : ℤ :=
  (-1) ^ (∑ k : Fin N, (k : ℕ) * (v k : ℕ) + ((∑ k : Fin N, (v k : ℕ)) + 1).choose 2)

/-- The square of the sign of a vertex is one. -/
theorem vertexSign_mul_self {N : ℕ} (v : Fin N → Fin 2) : vertexSign v * vertexSign v = 1 := by
  rw [vertexSign, ← mul_pow, show (-1 : ℤ) * -1 = 1 by norm_num, one_pow]

/-- The sign `δ̃` of an edge and the sign that counts the 1-smoothings before the crossing of the
edge differ by the signs of the two ends. -/
theorem vertexSign_mul_edgeSign (u : Fin D.numCrossings → Fin 2) (i : Fin D.numCrossings)
    (h : u i = 0) :
    vertexSign u * (-1) ^ (∑ k ∈ Finset.Ici i, (Function.update u i 1 k : ℕ)) =
      vertexSign (Function.update u i 1) *
        edgeSign (fun c => decide (Function.update u i 1 c = 0)) i := by
  classical
  have hz : ∀ k : Fin D.numCrossings, (Function.update u i 1 k : ℕ) =
      (u k : ℕ) + if k = i then 1 else 0 := fun k => by
    by_cases hk : k = i
    · subst hk
      simp [h]
    · simp [hk]
  have hS : ∑ k, (Function.update u i 1 k : ℕ) = ∑ k, (u k : ℕ) + 1 := by
    simp [hz, Finset.sum_add_distrib]
  have hW : ∑ k : Fin D.numCrossings, (k : ℕ) * (Function.update u i 1 k : ℕ) =
      ∑ k : Fin D.numCrossings, (k : ℕ) * (u k : ℕ) + i := by
    simp [hz, mul_add, Finset.sum_add_distrib]
  have hI : ∑ k ∈ Finset.Ici i, (Function.update u i 1 k : ℕ) =
      ∑ k ∈ Finset.Ici i, (u k : ℕ) + 1 := by
    simp [hz, Finset.sum_add_distrib]
  have hc : (Finset.univ.filter fun k : Fin D.numCrossings =>
      k < i ∧ decide (Function.update u i 1 k = 0) = true) =
      (Finset.Iio i).filter fun k => u k = 0 := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq, Finset.mem_Iio]
    constructor
    · exact fun ⟨hk, e⟩ => ⟨hk, by rwa [Function.update_of_ne hk.ne] at e⟩
    · exact fun ⟨hk, e⟩ => ⟨hk, by rwa [Function.update_of_ne hk.ne]⟩
  have hn : ((Finset.Iio i).filter fun k => u k = 0).card +
      ∑ k ∈ Finset.Iio i, (u k : ℕ) = i := by
    rw [Finset.card_filter, ← Finset.sum_add_distrib]
    trans ∑ _k ∈ Finset.Iio i, 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : u k = 0
      · simp [hk]
      · simp [Fin.eq_one_of_ne_zero _ hk]
    · simp
  have hs : ∑ k ∈ Finset.Iio i, (u k : ℕ) + ∑ k ∈ Finset.Ici i, (u k : ℕ) =
      ∑ k, (u k : ℕ) := by
    rw [← Finset.sum_union]
    · congr 1
      ext k
      simpa using lt_or_ge k i
    · exact Finset.disjoint_left.2 fun k hk hk' =>
        not_le.2 (Finset.mem_Iio.1 hk) (Finset.mem_Ici.1 hk')
  unfold vertexSign edgeSign
  have hC : ∀ m : ℕ, (m + 1 + 1).choose 2 = (m + 1) + (m + 1).choose 2 := fun m => by
    rw [Nat.choose_succ_succ', Nat.choose_one_right]
  rw [hS, hW, hI, hc, hC, ← pow_add, ← pow_add]
  refine neg_one_pow_congr ?_
  simp only [Nat.even_iff]
  omega

/-- The comparison with Khovanov's complex: with the unsigned maps of the edges of the Khovanov
cube of a diagram as the maps of the edges, the differential of the cube of groups, with the signs
of `δ̃`, is isomorphic to the Khovanov differential on the free group on the enhanced states. -/
theorem exists_addEquiv_khovanov (D : Diagram.PD) :
    ∃ e : (DirectSum (Fin D.numCrossings → Fin 2) fun v => (LabelsAt D v → ℤ)) ≃+
        (EnhancedState D → ℤ),
      ∀ x, e (cubeDifferential (fun v => LabelsAt D v → ℤ) (fun u i _ => edgeMapAt u i) x) =
        KhovanovB.differential ℤ D (e x) := by
  classical
  let σ := labelEquiv D
  let G : (DirectSum (Fin D.numCrossings → Fin 2) fun v => (LabelsAt D v → ℤ)) →
      (Σ v : Fin D.numCrossings → Fin 2, LabelsAt D v) → ℤ :=
    fun x p => vertexSign p.1 * x p.1 p.2
  have hG : ∀ x p, G x (σ.symm (σ p)) = G x p := fun x p => congrArg (G x) (σ.symm_apply_apply p)
  let e : (DirectSum (Fin D.numCrossings → Fin 2) fun v => (LabelsAt D v → ℤ)) ≃+
      (EnhancedState D → ℤ) :=
    { toFun := fun x y => G x (σ.symm y)
      invFun := fun g => DFinsupp.equivFunOnFintype.symm fun v l => vertexSign v * g (σ ⟨v, l⟩)
      left_inv := fun x => DFinsupp.ext fun v => funext fun l => by
        show vertexSign v * G x (σ.symm (σ ⟨v, l⟩)) = x v l
        rw [hG]
        show vertexSign v * (vertexSign v * x v l) = x v l
        rw [← mul_assoc, vertexSign_mul_self, one_mul]
      right_inv := fun g => funext fun y => by
        obtain ⟨⟨v, l⟩, rfl⟩ := σ.surjective y
        refine (hG _ _).trans ?_
        show vertexSign v * (vertexSign v * g (σ ⟨v, l⟩)) = g (σ ⟨v, l⟩)
        rw [← mul_assoc, vertexSign_mul_self, one_mul]
      map_add' := fun x x' => funext fun y => by
        simp [G, DirectSum.add_apply, mul_add] }
  have he : ∀ x p, e x (σ p) = vertexSign p.1 * x p.1 p.2 := fun x p => hG x p
  refine ⟨e, fun x => funext fun y => ?_⟩
  obtain ⟨⟨u, l⟩, rfl⟩ := σ.surjective y
  rw [he, cubeDifferential_apply, Finset.sum_apply, Finset.mul_sum]
  simp only [KhovanovB.differential, Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct,
    Matrix.of_apply, Int.cast_id, Finset.mul_sum]
  rw [Finset.sum_comm (γ := EnhancedState D)]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : u i = 0
  · rw [dif_pos hi, ← σ.sum_comp, ← Finset.univ_sigma_univ, Finset.sum_sigma,
      Finset.sum_eq_single (Function.update u i 1)]
    · simp only [Pi.smul_apply, smul_eq_mul, edgeMapAt, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
        Finset.mul_sum, he]
      refine Finset.sum_congr rfl fun l' _ => ?_
      have e := vertexSign_mul_edgeSign u i hi
      have hσ : ∀ v l, σ ⟨v, l⟩ = ⟨fun c => decide (v c = 0), l⟩ := fun v l => rfl
      rw [hσ, hσ]
      linear_combination (x (Function.update u i 1) l' *
        edgeIncidence mulCoeff comulCoeff D i
          ⟨fun c => decide (Function.update u i 1 c = 0), l'⟩ ⟨fun c => decide (u c = 0), l⟩) * e
    · intro w _ hw
      refine Finset.sum_eq_zero fun l' _ => ?_
      have hne : ¬ ((σ ⟨w, l'⟩).state i = false ∧
          (σ ⟨u, l⟩).state = Function.update (σ ⟨w, l'⟩).state i true) := by
        rintro ⟨h1, h2⟩
        refine hw (funext fun k => ?_)
        have hk : decide (u k = 0) = Function.update (fun c => decide (w c = 0)) i true k :=
          congrFun h2 k
        have h1' : decide (w i = 0) = false := h1
        by_cases hki : k = i
        · subst hki
          rw [Function.update_self]
          exact Fin.eq_one_of_ne_zero _ (of_decide_eq_false h1')
        · rw [Function.update_of_ne hki] at hk ⊢
          revert hk
          generalize u k = a
          generalize w k = b
          revert a b
          decide
      rw [edgeIncidence, if_neg fun h => hne ⟨h.1, h.2.1⟩, mul_zero, mul_zero]
    · intro hu
      exact absurd (Finset.mem_univ _) hu
  · rw [dif_neg hi, Pi.zero_apply, mul_zero, eq_comm]
    refine Finset.sum_eq_zero fun z _ => ?_
    have hne : ¬ (z.state i = false ∧ (σ ⟨u, l⟩).state = Function.update z.state i true) := by
      rintro ⟨-, h2⟩
      have hk : decide (u i = 0) = Function.update z.state i true i := congrFun h2 i
      rw [Function.update_self] at hk
      exact hi (of_decide_eq_true hk)
    rw [edgeIncidence, if_neg fun h => hne ⟨h.1, h.2.1⟩, mul_zero, mul_zero]

end Khovanov

/-! ### The cube of resolutions of a diagram -/

section Data

variable {P : Diagram.PD} {o : P.Orientation} (X : ResolutionCubeData P o)

/-- The link `K (2, …, 2)` of a cube of resolutions has the given diagram. -/
theorem isDiagramOf : P.IsDiagramOf o (X.link fun _ => 2) :=
  Diagram.PD.ResolutionCubeSanity.isDiagramOf X.isDirectedCube.1

/-- The equations at a vertex do not depend on a choice: a 2-form that represents the derivative
of the perturbation of the vertex at a connection is the variation that the instanton complex of
the vertex uses there. -/
theorem variation_aux_eq (v : Fin P.numCrossings → Fin 2) {B ν : Form}
    (hν : IsVariation (X.ball v).arcLink.complement (X.aux v).perturbation B ν) :
    variation (X.ball v).arcLink.complement (X.aux v).perturbation B = ν :=
  (X.aux v).variation_eq hν

/-- No choice enters the framings of the base points: whatever forms `ν B` represent the
derivative of the perturbation of the vertex `v` at the connections `B`, the perturbed Hessian,
from which the operators of the base points and so the first differential are built, is the
Hessian of these forms. -/
theorem perturbedHessian_aux_eq (v : Fin P.numCrossings → Fin 2) {ν : Form → Form}
    (hν : ∀ B, IsVariation (X.ball v).arcLink.complement (X.aux v).perturbation B (ν B))
    (B : Form) (u : Pair) :
    perturbedHessian (X.ball v).arcLink.complement (X.aux v).metric (X.aux v).perturbation B u =
      extendedHessian (X.aux v).metric B u +
        (0, starTwo (X.aux v).metric fun a x =>
          deriv (fun s : ℝ => ν (B + s • u.2) a x) 0) := by
  simp only [perturbedHessian, (X.aux v).variation_eq (hν _)]

/-- The ball of the Hopf link does not meet the link of a vertex. -/
theorem ball_ne_link (v : Fin P.numCrossings → Fin 2) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : ‖p‖ ≤ 1) (j : Fin (X.n fun k => ((v k : ℕ) : ZMod 3))) (s : ℝ) :
    X.ball v p ≠ Knot.stereoInv (X.link (fun k => ((v k : ℕ) : ZMod 3)) j s) :=
  (X.ball v).apply_ne hp j s

/-- For `t ≤ 0` the surface of a pair of vertices `v ≥ u` is the cylinder over the link `K_v♯`
of the upper vertex `v`. -/
theorem mem_surface_iff_of_nonpos (v u : Fin P.numCrossings → Fin 2) (h : u ≤ v) {t : ℝ}
    (ht : t ≤ 0) (q : ℍ[ℝ]) :
    (t, q) ∈ hopfSurface (X.surface v u h).carrier (X.ball u) ↔
      ∃ j θ, q = toQuaternion ((X.ball v).arcLink.link j θ) :=
  (X.cobordism v u h).mem_iff_of_nonpos t ht q

/-- For `t ≥ 1` the surface of a pair of vertices `v ≥ u` is the cylinder over the link `K_u♯`
of the lower vertex `u`. -/
theorem mem_surface_iff_of_one_le (v u : Fin P.numCrossings → Fin 2) (h : u ≤ v) {t : ℝ}
    (ht : 1 ≤ t) (q : ℍ[ℝ]) :
    (t, q) ∈ hopfSurface (X.surface v u h).carrier (X.ball u) ↔
      ∃ j θ, q = toQuaternion ((X.ball u).arcLink.link j θ) :=
  (X.cobordism v u h).mem_iff_of_one_le t ht q

/-- The surface `S_vv` of a vertex is the product of the link `K_v` with the interval
`[0, 1]`. -/
theorem surface_self (v : Fin P.numCrossings → Fin 2) :
    (X.surface v v le_rfl).surface =
      (X.link fun k => ((v k : ℕ) : ZMod 3)).carrier ×ˢ Set.Icc (0 : ℝ) 1 :=
  (Knot.SaddleCobordismSanity.isEdgeCobordism_self_iff.1 (X.isEdgeCobordism v v le_rfl)).2

/-- The boundary of `S_vu` is `K_u - K_v`, outward normal first: at the bottom the pair (downward
vector, opposite of the velocity of `K_v`) is positive for the orientation of the surface, and at
the top the pair (upward vector, velocity of `K_u`). -/
theorem boundary_orientation (v u : Fin P.numCrossings → Fin 2) (h : u ≤ v) :
    ∃ ε > 0,
      (∀ t < ε, ∀ j s, 0 < Knot.wedge
        ((X.surface v u h).coframe ((X.link fun k => ((v k : ℕ) : ZMod 3)) j s, t)) (0, -1)
        (-deriv ((X.link fun k => ((v k : ℕ) : ZMod 3)) j) s, 0)) ∧
      ∀ t > 1 - ε, ∀ j s, 0 < Knot.wedge
        ((X.surface v u h).coframe ((X.link fun k => ((u k : ℕ) : ZMod 3)) j s, t)) (0, 1)
        (deriv ((X.link fun k => ((u k : ℕ) : ZMod 3)) j) s, 0) := by
  obtain ⟨ε, hε, hb⟩ := (X.surface v u h).bottom'
  obtain ⟨δ, hδ, hd⟩ := (X.surface v u h).top'
  refine ⟨min ε δ, lt_min hε hδ, fun t ht j s => ?_, fun t ht j s => ?_⟩
  · set L := X.link fun k => ((v k : ℕ) : ZMod 3)
    have he := (hb t (ht.trans_le (min_le_left _ _))).2 j (-s)
    have e1 : (L.reverse j : ℝ → EuclideanSpace ℝ (Fin 3)) = fun r => L j (-r) := rfl
    rw [e1, deriv_comp_neg] at he
    simp only [neg_neg] at he
    rw [he]
    have := L.deriv_ne_zero j s
    simp [Knot.wedge, Knot.collarCoframe]
    exact real_inner_self_pos.2 this
  · set L := X.link fun k => ((u k : ℕ) : ZMod 3)
    have he := (hd t (lt_of_le_of_lt (by linarith [min_le_right ε δ]) ht)).2 j (-s)
    have e1 : (L.reverse j : ℝ → EuclideanSpace ℝ (Fin 3)) = fun r => L j (-r) := rfl
    rw [e1, deriv_comp_neg] at he
    simp only [neg_neg] at he
    rw [he]
    have := L.deriv_ne_zero j s
    simp [Knot.wedge, Knot.collarCoframe]
    exact real_inner_self_pos.2 this

/-- A cube for a diagram with a crossing does not use one link twice: different vertices have
different links.  So a constant family of links carries no such data. -/
theorem carrier_ne {v w : Fin P.numCrossings → Fin 2} (hvw : v ≠ w) :
    (X.link fun k => ((v k : ℕ) : ZMod 3)).carrier ≠
      (X.link fun k => ((w k : ℕ) : ZMod 3)).carrier := by
  refine Diagram.PD.ResolutionCubeSanity.carrier_ne X.isDirectedCube.1 fun e =>
    hvw (funext fun k => ?_)
  have := congrFun e k
  revert this
  generalize v k = a
  generalize w k = b
  revert a b
  decide

/-- The link `K (2, …, 2)` has as many components as the diagram.  So no cube of resolutions of
the code with two loops has a knot as this link. -/
theorem n_eq_numComponents : X.n (fun _ => 2) = P.numComponentsB :=
  (Diagram.PD.PresentsSanity.numComponents_eq_of_isDiagramOf P o _ (isDiagramOf X)).symm

/-- The two links of a pair of vertices `v ≥ u` are the same set outside the balls of the
crossings at which `v` is `1` and `u` is `0`. -/
theorem carrier_diff (v u : Fin P.numCrossings → Fin 2) (h : u ≤ v) :
    (X.link fun k => ((v k : ℕ) : ZMod 3)).carrier \
        ⋃ i ∈ {i | ((v i : ℕ) : ZMod 3) = ((u i : ℕ) : ZMod 3) + 1},
          X.chart i '' closedBall 0 1 =
      (X.link fun k => ((u k : ℕ) : ZMod 3)).carrier \
        ⋃ i ∈ {i | ((v i : ℕ) : ZMod 3) = ((u i : ℕ) : ZMod 3) + 1},
          X.chart i '' closedBall 0 1 :=
  Knot.SaddleCobordismSanity.carrier_diff (X.isEdgeCobordism v u h)

/-- The surface of an edge of the cube has one saddle, in the ball of the crossing `i` of the
edge: there the link of the lower vertex `u` is a pair of arcs isotopic to the picture `0`,
the 0-smoothing, and the link of the upper vertex is a pair of arcs isotopic to the picture
`1`, the 1-smoothing. -/
theorem exists_isBallIsotopic_edge (u : Fin P.numCrossings → Fin 2) (i : Fin P.numCrossings)
    (h : u i = 0) :
    (∃ T, Knot.IsBallIsotopic (Knot.skeinPicture 1) T ∧
      (X.link fun k => ((Function.update u i 1 k : ℕ) : ZMod 3)).carrier ∩
        X.chart i '' closedBall 0 1 = X.chart i '' T) ∧
    ∃ T, Knot.IsBallIsotopic (Knot.skeinPicture 0) T ∧
      (X.link fun k => ((u k : ℕ) : ZMod 3)).carrier ∩ X.chart i '' closedBall 0 1 =
        X.chart i '' T := by
  have hi : (fun k => ((Function.update u i 1 k : ℕ) : ZMod 3)) i =
      (fun k => ((u k : ℕ) : ZMod 3)) i + 1 := by
    simp [h]
  have hE := X.isEdgeCobordism (Function.update u i 1) u (le_update_one u i)
  obtain ⟨T, hT, e⟩ := Knot.SaddleCobordismSanity.exists_bottom hE hi
  obtain ⟨T', hT', e'⟩ := Knot.SaddleCobordismSanity.exists_top hE hi
  simp only [vertexIndex, Function.update_self, h] at hT hT'
  exact ⟨⟨T, by simpa using hT, e⟩, ⟨T', by simpa using hT', e'⟩⟩

/-- Along the link of a vertex the velocity of the link does not vanish and is a positive
multiple of the vector field of the vertex: the link is directed by the field. -/
theorem exists_deriv_eq_smul_field_vector (v : Fin P.numCrossings → Fin 2)
    (j : Fin (X.n fun k => ((v k : ℕ) : ZMod 3))) (t : ℝ) :
    ∃ c : ℝ, 0 < c ∧
      toQuaternion (deriv (fun s =>
        ((X.link fun k => ((v k : ℕ) : ZMod 3)).toSphere j s : EuclideanSpace ℝ (Fin 4))) t) =
        c • (X.field v).vector
          (toQuaternion ((X.link fun k => ((v k : ℕ) : ZMod 3)).toSphere j t)) := by
  obtain ⟨c, hc, h⟩ := X.field_pos v j t
  exact ⟨c⁻¹, inv_pos.mpr hc, by rw [h, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]⟩

/-- Along the link of a vertex the velocity of the link is not zero. -/
theorem deriv_link_ne_zero (v : Fin P.numCrossings → Fin 2)
    (j : Fin (X.n fun k => ((v k : ℕ) : ZMod 3))) (t : ℝ) :
    deriv (fun s =>
      ((X.link fun k => ((v k : ℕ) : ZMod 3)).toSphere j s : EuclideanSpace ℝ (Fin 4))) t ≠ 0 := by
  intro h0
  obtain ⟨c, -, h⟩ := X.field_pos v j t
  have hm : ‖toQuaternion ((X.link fun k => ((v k : ℕ) : ZMod 3)).toSphere j t :
      EuclideanSpace ℝ (Fin 4))‖ = 1 := by
    rw [norm_toQuaternion]
    exact mem_sphere_zero_iff_norm.mp ((X.link fun k => ((v k : ℕ) : ZMod 3)).toSphere j t).2
  refine TangentFieldSanity.vector_ne_zero (X.field v) hm ?_
  rw [h, h0]
  have hz : toQuaternion 0 = 0 := by ext <;> rfl
  rw [hz, smul_zero]

/-- At a crossing where two comparable vertices `v ≥ u` differ, the vertices above `v` do not
differ from `v`. -/
theorem disjoint_changed {w v u : Fin P.numCrossings → Fin 2} (hwv : v ≤ w) (hvu : u ≤ v) :
    Disjoint {i | w i ≠ v i} {i | v i ≠ u i} := by
  refine Set.disjoint_left.2 fun i h₁ h₂ => ?_
  have a := hwv i
  have b := hvu i
  simp only [Set.mem_ofPred_eq] at h₁ h₂
  simp only [Fin.le_def] at a b
  omega

/-- The balls of the crossings of a cube are pairwise disjoint, their maps are continuous, and
their images in the sphere form a closed set. -/
theorem chart_balls :
    (Pairwise fun i j => Disjoint (X.chart i '' closedBall 0 1) (X.chart j '' closedBall 0 1)) ∧
      ∀ s, IsClosed (crossingBalls X.chart s) := by
  obtain ⟨D, comp, par, T, -, -, -, hφ, hdis, -⟩ := X.isDirectedCube.1
  exact ⟨hdis, isClosed_crossingBalls X.chart fun i => (hφ i).1.1.continuous⟩

/-- The product of a vertex with the line: its almost complex structure does not depend on the
time anywhere. -/
theorem complex_self (v : Fin P.numCrossings → Fin 2) (t : ℝ) {x : ℍ[ℝ]} (hx : ‖x‖ = 1) :
    (X.complex v v le_rfl).toFun t x = (X.complex v v le_rfl).toFun 0 x :=
  X.complex_product v v le_rfl t x hx (by simp [crossingBalls])

/-- The structure of a pair `v ≥ u` starts at every point of the sphere with that of the
product cobordism of `v`. -/
theorem complex_zero_eq (v u : Fin P.numCrossings → Fin 2) (h : u ≤ v) {x : ℍ[ℝ]}
    (hx : ‖x‖ = 1) :
    (X.complex v u h).toFun 0 x = (X.complex v v le_rfl).toFun 0 x := by
  have e := X.complex_comp v v u le_rfl h 0 x (by simpa using hx)
  by_cases hB : x ∈ crossingBalls X.chart {i | v i ≠ u i}
  · rw [if_pos hB, concatenate, if_pos (by norm_num), complex_self X v _ hx] at e
    exact e
  · rw [if_neg hB, concatenate, if_pos (by norm_num), complex_self X v _ hx] at e
    exact e

/-- The entries of an almost complex structure of the cube are continuous. -/
theorem continuousOn_complex (v u : Fin P.numCrossings → Fin 2) (h : u ≤ v) :
    ContinuousOn (fun p : ℝ × ℍ[ℝ] => (X.complex v u h).toFun p.1 p.2) {p | ‖p.2‖ = 1} := by
  refine continuousOn_pi.2 fun μ => continuousOn_pi.2 fun ν => ?_
  refine (((X.complex v u h).isAlmostComplex.contDiffOn μ ν).continuousOn.mono
    fun p hp h0 => ?_).congr fun p hp => ?_
  · simp [h0] at hp
  · dsimp only
    rw [show ‖p.2‖ = 1 from hp, inv_one, one_smul]

/-- After the time `1` the structure of a pair `w ≥ v` is that of the product cobordism of `v`. -/
theorem complex_one_eq (w v : Fin P.numCrossings → Fin 2) (h : v ≤ w) {x : ℍ[ℝ]} (hx : ‖x‖ = 1) :
    (X.complex w v h).toFun 1 x = (X.complex v v le_rfl).toFun 0 x := by
  refine Set.EqOn.of_subset_closure (s := Set.Ioi (1 : ℝ)) (t := Set.Ici 1)
    (f := fun t => (X.complex w v h).toFun t x) (fun t ht => ?_) ?_ continuousOn_const
    Set.Ioi_subset_Ici_self (closure_Ioi (1 : ℝ)).ge (Set.self_mem_Ici)
  · have e := X.complex_comp w v v h le_rfl t x (by simpa using hx)
    rw [if_neg (by simp [crossingBalls]), concatenate, if_neg (not_le.2 ht),
      complex_self X v _ hx] at e
    exact e
  · exact (continuousOn_complex X w v h).comp
      (continuous_id.prodMk continuous_const).continuousOn fun t ht => hx

/-- In the ball of a crossing the metric of a vertex depends only on the smoothing that the
vertex takes there. -/
theorem aux_metric_local (v v' : Fin P.numCrossings → Fin 2) (i : Fin P.numCrossings)
    (hi : v i = v' i) {x : ℍ[ℝ]} (hB : x ∈ crossingBalls X.chart {i})
    (hx : x ∈ (X.ball v).arcLink.complement) (hx' : x ∈ (X.ball v').arcLink.complement) :
    (X.aux v).metric x = (X.aux v').metric x := by
  have c₁ := (X.cobordism v v le_rfl).complement_of_nonpos (le_refl (0 : ℝ))
  have c₂ := (X.cobordism v' v' le_rfl).complement_of_nonpos (le_refl (0 : ℝ))
  have e := X.metric_local v v le_rfl v' v' le_rfl i hi hi 0 x hB (c₁ ▸ hx) (c₂ ▸ hx')
  rw [(X.cobordism v v le_rfl).metric_ends.1 0 le_rfl x hx.1
      fun i θ e' => hx.2 (Or.inl ⟨i, θ, e'⟩),
    (X.cobordism v' v' le_rfl).metric_ends.1 0 le_rfl x hx'.1
      fun i θ e' => hx'.2 (Or.inl ⟨i, θ, e'⟩)] at e
  exact Matrix.ext fun k l => congrFun (congrFun e k.succ) l.succ

/-- The complexes of the cube are formed with its own data, not with the default for wild
perturbations. -/
theorem tame_aux (v : Fin P.numCrossings → Fin 2) : (X.aux v).tame = X.aux v :=
  AuxData.tame_eq (X.isTame v)

/-- The model connections of the vertices are flat near the links and the arcs. -/
theorem eventually_curvatureForm_model (v : Fin P.numCrossings → Fin 2) {q : ℍ[ℝ]}
    (hq : q ∈ (X.ball v).arcLink.singularSet) :
    ∀ᶠ x in nhds q, x ∈ (X.ball v).arcLink.complement → ∀ k,
      curvatureForm (X.model v) k x = 0 := by
  have ht : (-1 : ℝ) ≤ 0 := by norm_num
  have hc := (X.cobordism v v le_rfl).complement_of_nonpos ht
  have hmem : ((-1 : ℝ), q) ∈ hopfSurface (X.surface v v le_rfl).carrier (X.ball v) ∪
      (X.cobordism v v le_rfl).sheet :=
    hq.imp (mem_surface_iff_of_nonpos X v v le_rfl ht q).2
      fun h => (Set.ext_iff.1 ((X.cobordism v v le_rfl).sheet_ends.1 (-1) ht) q).2 h
  filter_upwards [(Continuous.prodMk_right (-1 : ℝ)).continuousAt.eventually
    (X.model_flat v v le_rfl _ hmem)] with x hx hxV k
  rw [← (hx (hc ▸ hxV) k).2]
  refine curvatureForm_congr_of_eqOn (V := (X.ball v).arcLink.complement)
    (X.ball v).arcLink.isClosed_singularSet.isOpen_compl
    (Set.ext fun y => ⟨fun hy => ⟨hy.2, mem_sphere_zero_iff_norm.2 hy.1⟩,
      fun hy => ⟨mem_sphere_zero_iff_norm.1 hy.2, hy.1⟩⟩)
    (fun a y hy => (((X.cobordism v v le_rfl).model_ends.1 (-1) ht y hy).2 a).symm) k hxV

/-- Around a face of the cube the two ways give the same I-orientation: whenever `w ≥ v ≥ u`
and `w ≥ v' ≥ u`, the two concatenations, each slid back over its own balls, are one structure,
that of `(w, u)`. -/
theorem complex_square (w v v' u : Fin P.numCrossings → Fin 2) (hwv : v ≤ w) (hvu : u ≤ v)
    (hwv' : v' ≤ w) (hvu' : u ≤ v') (t : ℝ) {x : ℍ[ℝ]} (hx : ‖x‖ = 1) :
    open Classical in
    concatenate (X.complex w v hwv).toFun (X.complex v u hvu).toFun
        (if x ∈ crossingBalls X.chart {i | v i ≠ u i} then t + 1 else t) x =
      concatenate (X.complex w v' hwv').toFun (X.complex v' u hvu').toFun
        (if x ∈ crossingBalls X.chart {i | v' i ≠ u i} then t + 1 else t) x :=
  (X.complex_comp w v u hwv hvu t x (by simpa using hx)).symm.trans
    (X.complex_comp w v' u hwv' hvu' t x (by simpa using hx))

/-! ### What the pairs of vertices share -/

variable (v u : Fin P.numCrossings → Fin 2) (h : u ≤ v)

/-- The singular set of a pair moves in the balls of the changed crossings only: elsewhere the
link, the Hopf link and the arc between its circles stand still. -/
theorem mem_complement_iff {x : ℍ[ℝ]} (hx : x ∉ crossingBalls X.chart {i | v i ≠ u i}) (t : ℝ) :
    x ∈ (X.cobordism v u h).complement t ↔ x ∈ (X.ball v).arcLink.complement := by
  rw [← (X.cobordism v u h).complement_of_nonpos (le_refl (0 : ℝ))]
  simp only [CobordismData.complement, sliceComplement, X.sheet_eq, Set.mem_ofPred_eq,
    FurtherProofs.SingularCube.mem_hopfSurface_iff X h hx]

/-- Outside the balls of all crossings there is one metric, on all cobordisms and at all times. -/
theorem metric_eq {v' u' : Fin P.numCrossings → Fin 2} (h' : u' ≤ v') {x : ℍ[ℝ]}
    (hx : x ∉ crossingBalls X.chart Set.univ) {t t' : ℝ}
    (ht : x ∈ (X.cobordism v u h).complement t) (ht' : x ∈ (X.cobordism v' u' h').complement t') :
    (X.cobordism v u h).metric t x = (X.cobordism v' u' h').metric t' x := by
  have hs (s : Set (Fin P.numCrossings)) : x ∉ crossingBalls X.chart s := fun h =>
    hx (Set.biUnion_subset_biUnion_left (Set.subset_univ s) h)
  rw [X.metric_product v u h t x ht (hs _), X.metric_product v' u' h' t' x ht' (hs _),
    X.metric_eq_outside v v' x ((mem_complement_iff X v u h (hs _) t).1 ht)
      ((mem_complement_iff X v' u' h' (hs _) t').1 ht') hx]

/-- The secondary perturbations have differentiable gradients. -/
theorem hasDifferentiableGradient_secondary :
    HasDifferentiableGradient (X.ball v).arcLink.complement (X.aux v).metric (X.model v)
        (X.cobordism v u h).secondary₁ ∧
      HasDifferentiableGradient (X.ball u).arcLink.complement (X.aux u).metric (X.model u)
        (X.cobordism v u h).secondary₀ :=
  ⟨(X.cobordism_isTame v u h).1.hasDifferentiableGradient,
    (X.cobordism_isTame v u h).2.hasDifferentiableGradient⟩

/-- The almost complex structures are orthogonal already: the orthogonal structures that orient the
moduli spaces are these. -/
theorem orthogonal_complex {t : ℝ} {x : ℍ[ℝ]} (hx : ‖x‖ = 1)
    (hS : (t, x) ∉ hopfSurface (X.surface v u h).carrier (X.ball u)) :
    (X.complex v u h).orthogonal (X.cobordism v u h).metric t x = (X.complex v u h).toFun t x :=
  (X.complex_isOrthogonal v u h).orthogonal_eq hx hS

end Data

/-! ### Laws of the cube, with examples -/

section Examples

open Diagram Diagram.Example

/-- The links of a cube of resolutions are the smoothings of its diagram, directed by a checkerboard
colouring.  The two smoothings of the positive kink, two lobes and a band, with the insides of the
lobes black, are such a family.  What fails: with one lobe run backwards the saddle between the
smoothings is no oriented surface, and with the smoothings exchanged they are no cube of the
kink. -/
theorem isDirectedCube_kink :
    (∀ (P : PD) (o : P.Orientation) (X : ResolutionCubeData P o),
      IsDirectedCube P o X.link X.chart) ∧
    IsDirectedCube (kinkCode true) (kinkCodeOrientation true)
      (fun v => Knot.Link.ofTriple KinkCube.zeroLink KinkCube.oneKnot KinkCube.crossKnot
        (v (0 : Fin 1))) (fun _ => Knot.thirdTurn) ∧
    ¬ IsDirectedCube (kinkCode true) (kinkCodeOrientation true)
      (fun v => Knot.Link.ofTriple (KinkCube.zeroLink.reorient ![true, false]) KinkCube.oneKnot
        KinkCube.crossKnot (v (0 : Fin 1))) (fun _ => Knot.thirdTurn) ∧
    ¬ IsDirectedCube (kinkCode true) (kinkCodeOrientation true)
      (fun v => Knot.Link.ofTriple KinkCube.oneKnot KinkCube.zeroLink KinkCube.crossKnot
        (v (0 : Fin 1))) (fun _ => Knot.thirdTurn) :=
  ⟨fun _ _ X => X.isDirectedCube, CheckerboardSanity.isCheckerboardOriented_kink,
    CheckerboardSanity.not_isCheckerboardOriented_kink_reorient, fun h =>
      PD.ResolutionCubeSanity.not_kink_cube_swap h.1⟩

/-- The map of a ball of a cube of resolutions is injective on the unit ball. -/
theorem injOn_chart {P : PD} {o : P.Orientation} (X : ResolutionCubeData P o)
    (i : Fin P.numCrossings) : Set.InjOn (X.chart i) (closedBall 0 1) := by
  obtain ⟨D, comp, par, T, -, -, -, hφ, -⟩ := X.isDirectedCube.1
  have hs : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ⊆ Skein.standardBall := fun p hp k =>
    ((PiLp.norm_apply_le p k).trans (mem_closedBall_zero_iff.1 hp)).trans (by norm_num)
  exact (hφ i).1.2.2.mono hs

/-- Which smoothing stands at a vertex: in the ball of the crossing `i` the link of `v` passes
through the point of the second axis at the distance `1/√3` from the centre if `v i = 0`, and
through that of the third axis if `v i = 1`.  In the unit ball the arcs of the 0-smoothing, of the
1-smoothing and of the crossing pass through the points of the second, the third and the first
axis. -/
theorem chart_single_mem_link_iff :
    (∀ (P : PD) (o : P.Orientation) (X : ResolutionCubeData P o)
        (v : Fin P.numCrossings → Fin 2) i k,
      X.chart i (EuclideanSpace.single k (√3)⁻¹) ∈ (X.link (vertexIndex v)).carrier ↔
        k = ![1, 2] (v i)) ∧
    (∀ (j : ZMod 3) (k : Fin 3),
      EuclideanSpace.single k (√3)⁻¹ ∈ crossingArcs j ↔ k = ![1, 2, 0] j) ∧
    vertexIndex ![(0 : Fin 2), 1] = ![0, 1] := by
  refine ⟨fun P o X v i k => ?_, single_mem_crossingArcs_iff, by decide⟩
  have hp : EuclideanSpace.single k (√3)⁻¹ ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    rw [mem_closedBall_zero_iff, PiLp.norm_single, Real.norm_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by norm_num))
  have e := Set.ext_iff.1 (X.link_standard (vertexIndex v) i)
    (X.chart i (EuclideanSpace.single k (√3)⁻¹))
  rw [Set.mem_inter_iff, and_iff_left (Set.mem_image_of_mem _ hp),
    (injOn_chart X i).mem_image_iff (fun _ h => mem_closedBall_zero_iff.2 h.1) hp,
    single_mem_crossingArcs_iff] at e
  rw [e]
  show k = ![1, 2, 0] ((v i : ℕ) : ZMod 3) ↔ k = ![1, 2] (v i)
  generalize v i = a
  fin_cases a <;> rfl

/-- The saddles of the surfaces: in the ball of a crossing where `v` and `u` differ, the surface of
`v ≥ u` shows the arcs of the 1-smoothing up to the time `1/8` and those of the 0-smoothing from the
time `7/8` on.  In the unit ball the saddle `j` goes from the arcs `j` to the arcs `j - 1`. -/
theorem chart_mem_surface_iff :
    (∀ (P : PD) (o : P.Orientation) (X : ResolutionCubeData P o) v u (h : u ≤ v) i p t,
      v i ≠ u i → ‖p‖ ≤ 1 →
        (t ≤ 1 / 8 → ((X.chart i p, t) ∈ (X.surface v u h).carrier ↔ p ∈ crossingArcs 1)) ∧
          (7 / 8 ≤ t → ((X.chart i p, t) ∈ (X.surface v u h).carrier ↔ p ∈ crossingArcs 0))) ∧
    ∀ (j : ZMod 3) p t, (t ≤ 1 / 8 → ((p, t) ∈ crossingSaddle j ↔ p ∈ crossingArcs j)) ∧
      (7 / 8 ≤ t → ((p, t) ∈ crossingSaddle j ↔ p ∈ crossingArcs (j - 1))) := by
  refine ⟨fun P o X v u h i p t hi hp => ?_, fun j p t => mem_crossingSaddle j p⟩
  have hp' := mem_closedBall_zero_iff.2 hp
  have e : (X.chart i p, t) ∈ (X.surface v u h).carrier ↔ (p, t) ∈ crossingSaddle 1 := by
    have e := Set.ext_iff.1 (X.surface_standard v u h i hi) (X.chart i p, t)
    rw [Set.mem_inter_iff, and_iff_left ⟨Set.mem_image_of_mem _ hp', trivial⟩] at e
    rw [e]
    constructor
    · rintro ⟨⟨q, s⟩, hq, e'⟩
      obtain ⟨e₁, rfl⟩ := Prod.mk.inj e'
      rwa [← injOn_chart X i
        (mem_closedBall_zero_iff.2 ((Supplements.crossingSaddle_eq 1).le hq).1) hp' e₁]
    · exact fun hq => ⟨(p, t), hq, rfl⟩
  rw [e]
  exact mem_crossingSaddle 1 p

/-- The Hopf link on the surfaces: the meridian passes through the centre of the ball, which the
unknotted circle of radius `1/4` goes around, so that the image of the centre is on the surface at
every time, whatever the cobordism. -/
theorem ball_zero_mem_surface :
    (∀ (P : PD) (o : P.Orientation) (X : ResolutionCubeData P o) v u (h : u ≤ v) t,
      (t, toQuaternion (X.ball v 0)) ∈ hopfSurface (X.surface v u h).carrier (X.ball u)) ∧
    ∀ (B : EuclideanSpace ℝ (Fin 3) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) T t,
      (t, toQuaternion (B 0)) ∈ hopfSurface T B := by
  have key (B : EuclideanSpace ℝ (Fin 3) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (T t) :
      (t, toQuaternion (B 0)) ∈ hopfSurface T B := by
    refine Or.inr ⟨Real.pi, Or.inr ?_⟩
    have h0 : ballDisk (Complex.exp (Real.pi * Complex.I)) = 0 := by
      rw [Complex.exp_pi_mul_I]
      ext k
      fin_cases k <;> simp [ballDisk]
    rw [h0]
  refine ⟨fun P o X v u h t => ?_, key⟩
  have e : X.ball v 0 = X.ball u 0 := congrFun (X.ball_eq v u) 0
  exact e ▸ key (X.ball u) _ t

/-- The balls of the crossings are closed: they contain the images of the unit vectors.  The ball of
the Hopf link does not meet them. -/
theorem ball_notMem_crossingBalls :
    (∀ (P : PD) (o : P.Orientation) (X : ResolutionCubeData P o) v p, ‖p‖ ≤ 1 →
      toQuaternion (X.ball v p) ∉ crossingBalls X.chart Set.univ) ∧
    ∀ (φ : Fin 1 → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) p, ‖p‖ = 1 →
      toQuaternion (Knot.stereoInv (φ 0 p)) ∈ crossingBalls φ Set.univ := by
  refine ⟨fun P o X v p hp h => ?_, fun φ p hp =>
    Set.mem_biUnion (Set.mem_univ 0) ⟨p, by simp [hp], rfl⟩⟩
  obtain ⟨i, -, q, hq, e⟩ := Set.mem_iUnion₂.1 h
  exact Set.disjoint_left.1 (X.ball_disjoint v i) ⟨p, by simpa using hp, rfl⟩
    ⟨_, ⟨q, hq, rfl⟩, Subtype.ext (ArcLinkSanity.toQuaternion_injective e)⟩

/-- The fields run along the links: at every point of the link of a vertex its field has a positive
inner product with the velocity.  The field `e₁`, multiplication by `i` on the right, is directed
along the first great circle of the Hopf link; what fails: along the second one, which it runs
against. -/
theorem inner_field_deriv_pos :
    (∀ (P : PD) (o : P.Orientation) (X : ResolutionCubeData P o) v j t,
      0 < ⟪(X.field v).vector (toQuaternion ((X.link (vertexIndex v)).toSphere j t)),
        toQuaternion (deriv (fun s =>
          ((X.link (vertexIndex v)).toSphere j s : EuclideanSpace ℝ (Fin 4))) t)⟫) ∧
    IsDirectedAlong (fun x : ℍ[ℝ] => x * imUnit 0) (greatLink.component 0) ∧
    ¬ IsDirectedAlong (fun x : ℍ[ℝ] => x * imUnit 0) (greatLink.component 1) := by
  refine ⟨fun P o X v j t => ?_, fun _ t => ⟨1, one_pos, ?_⟩, fun h => ?_⟩
  · obtain ⟨c, hc, e⟩ := X.field_pos v j t
    rw [e, real_inner_smul_left, real_inner_self_eq_norm_sq]
    exact mul_pos hc (pow_pos (norm_pos_iff.2 fun h => deriv_link_ne_zero X v j t
      (ArcLinkSanity.toQuaternion_injective (h.trans (by ext <;> rfl)))) 2)
  · rw [one_smul]
    exact greatCircle_zero_mul_imUnit t
  · obtain ⟨c, hc, e⟩ := h 0 0
    have e' : (-1 : ℝ) • toQuaternion (deriv (greatCircle 1) 0) =
        c • toQuaternion (deriv (greatCircle 1) 0) := (greatCircle_one_mul_imUnit 0).symm.trans e
    rw [← sub_eq_zero, ← sub_smul, smul_eq_zero] at e'
    refine e'.elim (fun h => by linarith) fun h => deriv_greatCircle_ne_zero 1 0
      (ArcLinkSanity.toQuaternion_injective (h.trans (by ext <;> rfl)))

/-- The metrics at the ends: at the time `0` the metric of a pair `v ≥ u` is the product of that of
`v`, at the time `1` of that of `u`.  A metric that changes at the time `1/3` from one product to
another is a product near the ends with the first one at the first end; what fails: with the two
exchanged. -/
theorem metric_at_ends :
    (∀ (P : PD) (o : P.Orientation) (X : ResolutionCubeData P o) v u (h : u ≤ v) x,
      (x ∈ (X.cobordism v u h).complement 0 →
        (X.cobordism v u h).metric 0 x = productGram ((X.aux v).metric x)) ∧
      (x ∈ (X.cobordism v u h).complement 1 →
        (X.cobordism v u h).metric 1 x = productGram ((X.aux u).metric x))) ∧
    IsProductNearEnds (fun _ => Set.univ)
      (fun t _ => if t < 1 / 3 then productGram 1 else productGram 0) (fun _ => 1) (fun _ => 0) ∧
    ¬ IsProductNearEnds (fun _ => Set.univ)
      (fun t _ => if t < 1 / 3 then productGram 1 else productGram 0) (fun _ => 0)
      (fun _ => 1) := by
  refine ⟨fun P o X v u h x => ?_, ⟨1 / 3, by norm_num, fun t x _ =>
    ⟨fun h => if_pos h, fun h => if_neg (by linarith)⟩⟩, ?_⟩
  · obtain ⟨ε, hε, he⟩ := X.metric_near_ends v u h
    exact ⟨fun hx => (he 0 x hx).1 hε, fun hx => (he 1 x hx).2 (by linarith)⟩
  · rintro ⟨ε, hε, h⟩
    have h1 : productGram 1 = productGram 0 :=
      (if_pos (by norm_num)).symm.trans ((h 0 0 trivial).1 hε)
    have h0 : (1 : Matrix (Fin 3) (Fin 3) ℝ) 0 0 = 0 :=
      congrFun (congrFun h1 (0 : Fin 3).succ) (0 : Fin 3).succ
    simp at h0

/-- A product near the ends has collars: a metric that is the first product up to the time `0` and
not beyond is none, nor is one that is the second product from the time `1` on and not before. -/
theorem not_isProductNearEnds_of_no_collar :
    ¬ IsProductNearEnds (fun _ => Set.univ)
        (fun t _ => if t ≤ 0 then productGram 1 else productGram 0) (fun _ => 1) (fun _ => 0) ∧
      ¬ IsProductNearEnds (fun _ => Set.univ)
        (fun t _ => if t < 1 then productGram 1 else productGram 0) (fun _ => 1) (fun _ => 0) := by
  have hne : productGram 0 ≠ productGram 1 := fun h => by
    have h0 : 0 = (1 : Matrix (Fin 3) (Fin 3) ℝ) 0 0 :=
      congrFun (congrFun h (0 : Fin 3).succ) (0 : Fin 3).succ
    simp at h0
  refine ⟨fun ⟨ε, hε, h⟩ => hne ?_, fun ⟨ε, hε, h⟩ => hne ?_⟩
  · exact (if_neg (not_le.2 (half_pos hε))).symm.trans ((h (ε / 2) 0 trivial).1 (half_lt_self hε))
  · exact ((if_pos (by linarith)).symm.trans ((h (1 - ε / 2) 0 trivial).2 (by linarith))).symm

/-- The metrics of the vertices agree outside the balls of the crossings where the vertices
differ.  Metrics are compared at the given points only: on the set `{1}` a metric that is wrong away
from the point `1` is a product near the ends. -/
theorem aux_metric_eq :
    (∀ (P : PD) (o : P.Orientation) (X : ResolutionCubeData P o) v u, u ≤ v →
      ∀ x ∈ (X.ball u).arcLink.complement, x ∉ crossingBalls X.chart {i | v i ≠ u i} →
        (X.aux v).metric x = (X.aux u).metric x) ∧
    IsProductNearEnds (fun _ => {1}) (fun _ x => if x.re = 1 then productGram 1 else 0)
      (fun _ => 1) (fun _ => 1) := by
  refine ⟨fun P o X v u h x hx hB => ?_, 1, one_pos, fun t x hx =>
    ⟨fun _ => if_pos (by simp [Set.mem_singleton_iff.1 hx]),
      fun _ => if_pos (by simp [Set.mem_singleton_iff.1 hx])⟩⟩
  have hx₁ : x ∈ (X.cobordism v u h).complement 1 := by
    rw [(X.cobordism v u h).complement_of_one_le le_rfl]
    exact hx
  have e := (X.metric_product v u h 1 x hx₁ hB).symm.trans
    ((X.cobordism v u h).metric_ends.2 1 le_rfl x hx.1 fun i θ e' => hx.2 (Or.inl ⟨i, θ, e'⟩))
  exact Matrix.ext fun k l => congrFun (congrFun e k.succ) l.succ

/-- The composition law of the surfaces: over the balls where `v` and `u` differ, from the time
`0` on, the surface of `(w, u)` is that of `(v, u)`; elsewhere, up to the time `1`, it is that
of `(w, v)`.  Composites are compared at the given points only: on the set `{1}` a field that is
wrong away from the point `1` is one. -/
theorem surface_split :
    (∀ (P : PD) (o : P.Orientation) (X : ResolutionCubeData P o) w v u (hwv : v ≤ w)
        (hvu : u ≤ v) t q, ‖q‖ = 1 →
      (q ∈ crossingBalls X.chart {i | v i ≠ u i} → 0 < t →
        ((t, q) ∈ hopfSurface (X.surface w u (hvu.trans hwv)).carrier (X.ball u) ↔
          (t, q) ∈ hopfSurface (X.surface v u hvu).carrier (X.ball u))) ∧
      (q ∉ crossingBalls X.chart {i | v i ≠ u i} → t ≤ 1 →
        ((t, q) ∈ hopfSurface (X.surface w u (hvu.trans hwv)).carrier (X.ball u) ↔
          (t, q) ∈ hopfSurface (X.surface w v hwv).carrier (X.ball v)))) ∧
    IsCompositeAlong (fun _ => {1}) ∅ (fun _ _ => 0) (fun _ _ => 0)
      (fun _ x => if x.re = 1 then 0 else 1) := by
  refine ⟨fun P o X w v u hwv hvu t q hq => ?_, fun t x hx => by
    simp [concatenate, Set.mem_singleton_iff.1 hx]⟩
  have e := X.surface_comp w v u hwv hvu t q (by simpa using hq)
  refine ⟨fun hB ht => ?_, fun hB ht => ?_⟩
  · rw [if_pos hB, concatenate, if_neg (by linarith), add_sub_cancel_right] at e
    exact iff_of_eq e
  · rw [if_neg hB, concatenate, if_pos ht] at e
    exact iff_of_eq e

/-- The composition law of the structures: over the balls where `v` and `u` differ, from the time
`0` on, the structure of `(w, u)` is that of `(v, u)`; elsewhere, up to the time `1`, it is that of
`(w, v)`.  With a step at the time `1/2` over the point `0` as the second field, and no change as
the first one, the composite has the step at the time `1/2` too; what fails: at the time `3/2`, as
the concatenation not moved back. -/
theorem complex_split :
    (∀ (P : PD) (o : P.Orientation) (X : ResolutionCubeData P o) w v u (hwv : v ≤ w)
        (hvu : u ≤ v) t x, ‖x‖ = 1 →
      (x ∈ crossingBalls X.chart {i | v i ≠ u i} → 0 < t →
        (X.complex w u (hvu.trans hwv)).toFun t x = (X.complex v u hvu).toFun t x) ∧
      (x ∉ crossingBalls X.chart {i | v i ≠ u i} → t ≤ 1 →
        (X.complex w u (hvu.trans hwv)).toFun t x = (X.complex w v hwv).toFun t x)) ∧
    IsCompositeAlong (fun _ => Set.univ) ({0} : Set ℍ[ℝ]) (fun _ _ => False)
      (fun t x => x = 0 ∧ 1 / 2 < t) (fun t x => x = 0 ∧ 1 / 2 < t) ∧
    ¬ IsCompositeAlong (fun _ => Set.univ) ({0} : Set ℍ[ℝ]) (fun _ _ => False)
      (fun t x => x = 0 ∧ 1 / 2 < t) (fun t x => x = 0 ∧ 3 / 2 < t) := by
  refine ⟨fun P o X w v u hwv hvu t x hx => ?_, fun t x _ => propext ?_, fun h => ?_⟩
  · have e := X.complex_comp w v u hwv hvu t x (by simpa using hx)
    refine ⟨fun hB ht => ?_, fun hB ht => ?_⟩
    · rw [if_pos hB, concatenate, if_neg (by linarith), add_sub_cancel_right] at e
      exact e
    · rw [if_neg hB, concatenate, if_pos ht] at e
      exact e
  · by_cases hx : x = 0
    · simp only [concatenate, Set.mem_singleton_iff, hx, true_and, if_pos]
      split_ifs with ht
      · exact ⟨fun h => absurd h (by linarith), False.elim⟩
      · constructor <;> intro h <;> linarith
    · simp [concatenate, hx]
  · have h1 := h 1 0 trivial
    simp [concatenate] at h1
    norm_num at h1

/-- The composition law of the I-orientations: the structure of `(w, u)` is the end of a continuous
family that begins with the structure of `(w, v)` followed in time by that of `(v, u)`.  A field
followed by a second one is the first one at the times `0` and `1`, and the second one, delayed by
one, at the time `3/2`. -/
theorem complex_homotopy :
    (∀ (P : PD) (o : P.Orientation) (X : ResolutionCubeData P o) w v u (hwv : v ≤ w)
        (hvu : u ≤ v), ∃ H : ℝ → Gram4,
      ContinuousOn (fun p : ℝ × ℝ × ℍ[ℝ] => H p.1 p.2.1 p.2.2)
        (Set.univ ×ˢ Set.univ ×ˢ {x | ‖x‖ = 1}) ∧
      ∀ t x, ‖x‖ = 1 →
        H 0 t x = concatenate (X.complex w v hwv).toFun (X.complex v u hvu).toFun t x ∧
          H 1 t x = (X.complex w u (hvu.trans hwv)).toFun t x) ∧
    ∀ x, concatenate (fun _ _ => (7 : ℕ)) (fun _ _ => 9) 0 x = 7 ∧
      concatenate (fun _ _ => (7 : ℕ)) (fun _ _ => 9) 1 x = 7 ∧
      concatenate (fun t _ => t) (fun t _ => t + 10) (3 / 2) x = 21 / 2 := by
  refine ⟨fun P o X w v u hwv hvu => ?_, fun x => by norm_num [concatenate]⟩
  refine exists_homotopy_concatenate ((chart_balls X).2 _)
    (fun x hx => mem_sphere_zero_iff_norm.2 hx)
    ((continuousOn_complex X w v hwv).mono fun p hp => hp.2)
    ((continuousOn_complex X v u hvu).mono fun p hp => hp.2)
    (fun t x hx => ?_) (fun t x hx hB => ?_) (fun x hx => ?_)
    (X.complex_comp w v u hwv hvu)
  · have hn : x ∉ crossingBalls X.chart {i | w i ≠ v i} :=
      Set.disjoint_right.1 (disjoint_crossingBalls X.chart (chart_balls X).1
        (disjoint_changed hwv hvu)) hx.1
    rw [X.complex_product w v hwv t x hx.2 hn, ← X.complex_product w v hwv 1 x hx.2 hn]
  · exact X.complex_product v u hvu t x hx hB
  · rw [complex_one_eq X w v hwv hx, complex_zero_eq X v u hvu hx]

/-- The surfaces of the cube are complex curves with their orientation.  The plane over the first
axis, oriented as the cylinder over that axis run backwards, is a complex curve with this
orientation for the structure that carries `∂/∂t` to `e₃` and `e₁` to `e₂`; what fails: for the
opposite structure. -/
theorem isOrientedAsComplexCurve_surface :
    (∀ (P : PD) (o : P.Orientation) (X : ResolutionCubeData P o) v u (h : u ≤ v),
      IsOrientedAsComplexCurve (X.surface v u h).carrier (X.surface v u h).coframe
        (X.complex v u h).toFun) ∧
    IsOrientedAsComplexCurve lineSurface lineCoframe
      (fun _ _ => !![0, 0, 0, -1; 0, 0, -1, 0; 0, 1, 0, 0; 1, 0, 0, 0]) ∧
    ¬ IsOrientedAsComplexCurve lineSurface lineCoframe
      (fun _ _ => -!![0, 0, 0, -1; 0, 0, -1, 0; 0, 1, 0, 0; 1, 0, 0, 0]) := by
  refine ⟨fun _ _ X => X.complex_orients, fun V φ hφ a ha => ?_, fun h => ?_⟩
  · obtain ⟨hD, k, hk, e⟩ := exists_velocities_lineSurface hφ ha
    set u := fderiv ℝ φ a (1, 0)
    set w := fderiv ℝ φ a (0, 1)
    set D := u.2 * w.1 0 - u.1 0 * w.2 with hDdef
    have hu : u.2 ≠ 0 ∨ u.1 0 ≠ 0 := by
      by_contra h0
      push Not at h0
      rw [hDdef, h0.1, h0.2] at hD
      simp at hD
    refine ⟨![u.2, 0, 0, k * u.1 0], (-k * u.1 0 * w.1 0 - w.2 * u.2 / k) / D,
      (u.2 * u.2 / k + k * (u.1 0 * u.1 0)) / D, ?_, ?_, ?_⟩
    · refine div_pos ?_ hD
      rcases hu with h0 | h0
      · exact add_pos_of_pos_of_nonneg (div_pos (mul_self_pos.2 h0) hk)
          (mul_nonneg hk.le (mul_self_nonneg _))
      · exact add_pos_of_nonneg_of_pos (div_nonneg (mul_self_nonneg _) hk.le)
          (mul_pos hk (mul_self_pos.2 h0))
    · simpa using e 1 0
    · rw [e]
      congr 1
      ext j
      fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;>
        field_simp <;> rw [hDdef] <;> ring
  · obtain ⟨c, r, s, hs, h1, h2⟩ := h _ _ isPositiveChart_lineSurface 0 trivial
    obtain ⟨-, k, hk, e⟩ := exists_velocities_lineSurface isPositiveChart_lineSurface
      (Set.mem_univ (0 : ℝ × ℝ))
    have hd : HasFDerivAt (fun b : ℝ × ℝ => (b.2 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ), b.1))
        (((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
          (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).prod
            (ContinuousLinearMap.fst ℝ ℝ ℝ)) 0 :=
      (hasFDerivAt_snd.smul_const _).prodMk hasFDerivAt_fst
    rw [e, hd.fderiv] at h1 h2
    simp [liftVector, Fin.sum_univ_three, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at h1 h2
    have h3 := congrArg (fun q : ℍ[ℝ] => q.re) h2.2
    obtain ⟨a0, a1, a2, a3⟩ : (imUnit 0).imK = 0 ∧ (imUnit 1).imK = 0 ∧ (imUnit 2).imK = 1 ∧
        (imUnit 2).re = 0 := ⟨rfl, rfl, rfl, rfl⟩
    obtain ⟨q0, q1, q2, q3⟩ : (toQuaternion (Knot.stereoInv 0)).re = 0 ∧
        (toQuaternion (Knot.stereoInv 0)).imI = 0 ∧ (toQuaternion (Knot.stereoInv 0)).imJ = 0 ∧
        (toQuaternion (Knot.stereoInv 0)).imK = -1 := by
      simp [toQuaternion, Knot.stereoInv_zero]
    simp [q0, q1, q2, q3, a0, a1, a2, a3] at h3
    nlinarith [h1.1, mul_pos hk hs]

/-- The structure is read at the time of each point: one that turns into its opposite after the
time `0` does not make the plane over the axis a complex curve. -/
theorem not_isOrientedAsComplexCurve_turned :
    ¬ IsOrientedAsComplexCurve lineSurface lineCoframe fun t _ =>
      (if t ≤ 0 then 1 else -1 : ℝ) • !![0, 0, 0, -1; 0, 0, -1, 0; 0, 1, 0, 0; 1, 0, 0, 0] :=
    fun h => by
  obtain ⟨c, r, s, hs, h1, h2⟩ := h _ _ isPositiveChart_lineSurface (1, 0) trivial
  obtain ⟨-, k, hk, e⟩ := exists_velocities_lineSurface isPositiveChart_lineSurface
    (Set.mem_univ ((1, 0) : ℝ × ℝ))
  have hd : HasFDerivAt (fun b : ℝ × ℝ => (b.2 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ), b.1))
      (((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).prod
          (ContinuousLinearMap.fst ℝ ℝ ℝ)) (1, 0) :=
    (hasFDerivAt_snd.smul_const _).prodMk hasFDerivAt_fst
  rw [e, hd.fderiv] at h1 h2
  simp [liftVector, Fin.sum_univ_three, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
    not_le.2 (one_pos (α := ℝ))] at h1 h2
  have h3 := congrArg (fun q : ℍ[ℝ] => q.re) h2.2
  obtain ⟨a0, a1, a2, a3⟩ : (imUnit 0).imK = 0 ∧ (imUnit 1).imK = 0 ∧ (imUnit 2).imK = 1 ∧
      (imUnit 2).re = 0 := ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨q0, q1, q2, q3⟩ : (toQuaternion (Knot.stereoInv 0)).re = 0 ∧
      (toQuaternion (Knot.stereoInv 0)).imI = 0 ∧ (toQuaternion (Knot.stereoInv 0)).imJ = 0 ∧
      (toQuaternion (Knot.stereoInv 0)).imK = -1 := by
    simp [toQuaternion, Knot.stereoInv_zero]
  simp [q0, q1, q2, q3, a0, a1, a2, a3] at h3
  nlinarith [h1.1, mul_pos hk hs]

end Examples

/-! ### The first differential -/

section Differential

variable {P : Diagram.PD} {o : P.Orientation}

variable (X : ResolutionCubeData P o)

/-- The group `I♯(K_v)` of the vertex `v`. -/
abbrev VertexGroup (v : Fin P.numCrossings → Fin 2) : Type :=
  unreducedHomology (X.ball v) (X.aux v) (X.field v)

/-- The first page: the sum of the groups of the vertices. -/
abbrev FirstPage : Type := DirectSum _ (VertexGroup X)

/-- The map of the cobordism of the edge from `u`, with the coordinate `i` changed to `1`, to the
vertex `u`. -/
abbrev edgeMap (u : Fin P.numCrossings → Fin 2) (i : Fin P.numCrossings) :
    VertexGroup X (Function.update u i 1) →+ VertexGroup X u :=
  cobordismMap (X.cobordism (Function.update u i 1) u (le_update_one u i))
    (X.complex (Function.update u i 1) u (le_update_one u i)) (X.hasNoClosedComponent _ _ _)
    (X.isRegular _ _ _)
    ⟨X.base (Function.update u i 1), X.base_isFraming _⟩ ⟨X.base u, X.base_isFraming u⟩

/-- The first differential carries a class `x` of the group `I♯(K_v)` of the upper vertex `v` of
an edge to an element whose component at the lower vertex `u` is the image of `x` under the map
of the cobordism of the edge, with the sign `(-1)^{δ̃(v, u)}`. -/
theorem firstDifferential_of_apply (u : Fin P.numCrossings → Fin 2) (i : Fin P.numCrossings)
    (h : u i = 0) (x : unreducedHomology (X.ball (Function.update u i 1))
      (X.aux (Function.update u i 1)) (X.field (Function.update u i 1))) :
    X.firstDifferential (DirectSum.of (fun v => unreducedHomology (X.ball v) (X.aux v) (X.field v))
        (Function.update u i 1) x) u =
      (-1 : ℤ) ^ (∑ k ∈ Finset.Ici i, (Function.update u i 1 k : ℕ)) • edgeMap X u i x :=
  cubeDifferential_of_apply (fun v => unreducedHomology (X.ball v) (X.aux v) (X.field v))
    (fun u i _ => edgeMap X u i) u i h x

/-- The first differential carries the group of a vertex `v` into the groups of the vertices
one step below `v` only. -/
theorem firstDifferential_of_apply_eq_zero (v w : Fin P.numCrossings → Fin 2) (x : VertexGroup X v)
    (h : ∀ i, w i = 0 → Function.update w i 1 ≠ v) :
    X.firstDifferential
      (DirectSum.of (fun v => unreducedHomology (X.ball v) (X.aux v) (X.field v)) v x) w = 0 :=
  cubeDifferential_of_apply_eq_zero (fun v => unreducedHomology (X.ball v) (X.aux v) (X.field v))
    (fun u i _ => edgeMap X u i) v w x h

/-- The value of the sign on the edges into the lowest vertex `(0, …, 0)`: there the crossing of
the edge is the only one at which the upper vertex is `1`, and it is counted in `δ̃`.  So `δ̃ = 1`,
and the component of the first differential is minus the map of the cobordism. -/
theorem firstDifferential_of_apply_zero (i : Fin P.numCrossings)
    (x : unreducedHomology (X.ball (Function.update (fun _ => 0) i 1))
      (X.aux (Function.update (fun _ => 0) i 1)) (X.field (Function.update (fun _ => 0) i 1))) :
    X.firstDifferential (DirectSum.of (fun v => unreducedHomology (X.ball v) (X.aux v) (X.field v))
        (Function.update (fun _ => 0) i 1) x) (fun _ => 0) = -edgeMap X (fun _ => 0) i x := by
  rw [firstDifferential_of_apply X (fun _ => 0) i rfl x, sum_Ici_update _ i rfl i, if_pos le_rfl]
  simp

/-- The value of the sign on the edge into the vertex `u` at its last crossing with the coordinate
`0`, when `u` is `1` at every later crossing: each of them is counted, so the component of the
first differential is the map of the cobordism with the sign `(-1) ^ (N - i)`. -/
theorem firstDifferential_of_apply_top (i : Fin P.numCrossings)
    (u : Fin P.numCrossings → Fin 2) (hi : u i = 0) (hu : ∀ k, i < k → u k = 1)
    (x : unreducedHomology (X.ball (Function.update u i 1)) (X.aux (Function.update u i 1))
      (X.field (Function.update u i 1))) :
    X.firstDifferential (DirectSum.of (fun v => unreducedHomology (X.ball v) (X.aux v) (X.field v))
        (Function.update u i 1) x) u =
      (-1 : ℤ) ^ (P.numCrossings - i.val) • edgeMap X u i x := by
  rw [firstDifferential_of_apply X u i hi x]
  congr 2
  have h1 : ∀ k ∈ Finset.Ici i, (Function.update u i 1 k : ℕ) = 1 := fun k hk => by
    rcases (Finset.mem_Ici.1 hk).eq_or_lt with rfl | hlt
    · simp
    · simp [Function.update_of_ne hlt.ne', hu k hlt]
  rw [Finset.sum_congr rfl h1]
  simp

/-- The first differential lowers the vertices: it vanishes on the group of the lowest vertex
`(0, …, 0)`.  On the cube of dimension one with the group `ℤ` at both vertices and the identity
along its edge, the differential carries the generator of the upper vertex to minus the generator
of the lower one, since `δ̃ = 1` for the one edge. -/
theorem firstDifferential_of_zero :
    (∀ (P : Diagram.PD) (o : P.Orientation) (X : ResolutionCubeData P o) x,
      X.firstDifferential (DirectSum.of
        (fun v => unreducedHomology (X.ball v) (X.aux v) (X.field v)) (fun _ => 0) x) = 0) ∧
    cubeDifferential (fun _ : Fin 1 → Fin 2 => ℤ) (fun _ _ _ => AddMonoidHom.id ℤ)
      (DirectSum.of (fun _ : Fin 1 → Fin 2 => ℤ) (Function.update (fun _ => 0) 0 1) 1)
      (fun _ => 0) = -1 := by
  refine ⟨fun P o X x => DFinsupp.ext fun w => ?_, ?_⟩
  · rw [firstDifferential_of_apply_eq_zero X _ w x fun i _ e => ?_]
    · rfl
    · have h1 := congrFun e i
      rw [Function.update_self] at h1
      exact absurd h1 (by decide)
  · rw [cubeDifferential_of_apply (fun _ : Fin 1 → Fin 2 => ℤ) (fun _ _ _ => AddMonoidHom.id ℤ)
      (fun _ => 0) 0 rfl]
    decide

/-- The face anticommutation for the first differential: when the maps of the cobordisms commute
around every face, as coherent I-orientations make them, `d₁` squares to zero. -/
theorem firstDifferential_comp_self
    (hc : ∀ (z : FirstPage X) u i j, u i = 0 → u j = 0 → i ≠ j →
      edgeMap X u i (edgeMap X _ j (z (Function.update (Function.update u i 1) j 1))) =
        edgeMap X u j (edgeMap X _ i (z (Function.update (Function.update u j 1) i 1))))
    (z : FirstPage X) : X.firstDifferential (X.firstDifferential z) = 0 :=
  cubeDifferential_comp_self (fun v => unreducedHomology (X.ball v) (X.aux v) (X.field v))
    (fun u i _ => edgeMap X u i)
    (fun z u i j hi hj hij _ => hc z u i j hi hj fun e => by simp [e] at hij) z

/-- The comparison with Khovanov homology: when isomorphisms `g v` of the groups of the vertices
with the free groups on the labels of the circles of the smoothings carry the maps of the edges to
Khovanov's maps without signs, the first page with its differential is isomorphic to the Khovanov
complex of the diagram. -/
theorem exists_addEquiv_khovanov_firstPage
    (g : ∀ v, unreducedHomology (X.ball v) (X.aux v) (X.field v) ≃+ (LabelsAt P v → ℤ))
    (hg : ∀ u i x, u i = 0 → g u (edgeMap X u i x) = edgeMapAt u i (g _ x)) :
    ∃ e : FirstPage X ≃+ (KhovanovB.EnhancedState P → ℤ),
      ∀ z, e (X.firstDifferential z) = KhovanovB.differential ℤ P (e z) := by
  obtain ⟨e, he⟩ := exists_addEquiv_khovanov P
  refine ⟨(DFinsupp.mapRange.addEquiv g).trans e, fun z =>
    (congrArg e (DFinsupp.ext fun u => ?_)).trans (he (DFinsupp.mapRange.addEquiv g z))⟩
  show g u (cubeDifferential _ (fun u i _ => edgeMap X u i) z u) = _
  rw [cubeDifferential_apply, cubeDifferential_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h
  · rw [map_zsmul, hg u i _ h]
    rfl
  · exact map_zero _

end Differential

/-! ### The orientations of the base points -/

section BasePoint

open SobolevData

/-- The oriented critical points from which the chain groups are made. -/
abbrev OrientedCritical {n : ℕ} {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {M : Form}
    (a : AuxData Γ M) (J : TangentField Γ.link) : Type :=
  Generator Γ.complement a.tame.metric M a.tame.perturbation (unitField a.tame.metric J.toFun)
    a.tame.basepoint

/-- The framings of the base point of the auxiliary data `a` have the signs `σ`: the relative sign
of two of them is the product of their signs. -/
abbrev HaveBaseSigns {n : ℕ} {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {M : Form}
    (a : AuxData Γ M) (J : TangentField Γ.link) (σ : Border PairPath PairPath → ℤ) : Prop :=
  (cylinderData Γ.complement a.metric).HasFramingSigns (endOperator Γ.complement a.metric
    a.perturbation (unitField a.metric J.toFun) a.basepoint) σ

/-- The sign of a framing of the base point is `1` or `-1`, and it can stand in an oriented critical
point. -/
theorem HaveBaseSigns.isUnit_and_isFraming {n : ℕ}
    {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {M : Form} {a : AuxData Γ M}
    {J : TangentField Γ.link} {σ : Border PairPath PairPath → ℤ} (h : HaveBaseSigns a J σ)
    (ha : a.tame = a) (τ : baseFramings a J) :
    IsUnit (σ τ) ∧ (cylinderData Γ.complement a.tame.metric).IsFraming
      (endOperator Γ.complement a.tame.metric a.tame.perturbation
        (unitField a.tame.metric J.toFun) a.tame.basepoint) τ := by
  obtain ⟨o, ho, hτ⟩ := τ.2
  have h1 := (h.eq_of_mem ho.1 hτ hτ).1
  exact ⟨h.isUnit h1, by rwa [ha]⟩

/-- Oriented critical points that differ in the framings `τ` and `τ'` of the base point alone are
the same chain up to the relative sign of these framings. -/
theorem mk_single_change_base {n : ℕ} {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {M : Form} {a : AuxData Γ M} {J : TangentField Γ.link} (ha : a.tame = a)
    {σ : Border PairPath PairPath → ℤ} (h : HaveBaseSigns a J σ) {p q : OrientedCritical a J}
    (hβ : p.1.1 = q.1.1) (hb : p.1.2.2 = q.1.2.2) :
    (QuotientAddGroup.mk (Finsupp.single p 1) : FloerChain a J) =
      (σ p.1.2.1 * σ q.1.2.1) • QuotientAddGroup.mk (Finsupp.single q 1) := by
  rw [← ha] at h
  have hp := p.2.2.2.1
  have hq := q.2.2.2.1
  rw [← QuotientAddGroup.mk_zsmul, Finsupp.smul_single, eq_comm, QuotientAddGroup.eq,
    neg_add_eq_sub]
  refine AddSubgroup.subset_closure (Or.inl ⟨p, q, _, 1, hβ,
    by rw [mul_one]; exact ((h.isUnit hp).mul (h.isUnit hq)).ne_zero, h.hasRelSign hp hq, ?_, rfl⟩)
  rw [hb]
  exact q.2.2.2.2.hasRelSign_self a.tame.isQuadratic_cylinderData a.tame.isQuadratic_cylinderData
    (transitionOperator_zero ..)

variable {n₁ n₀ : ℕ} {Γ₁ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁}
  {Γ₀ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₀} {M₁ M₀ : Form}
  {a₁ : AuxData Γ₁ M₁} {a₀ : AuxData Γ₀ M₀} {J₁ : TangentField Γ₁.link}
  {J₀ : TangentField Γ₀.link} {S : Set (ℝ × ℍ[ℝ])} {c : CobordismData S a₁ a₀}
  {j : AlmostComplexStructure S J₁ J₀} {σ₁ σ₀ ρ : Border PairPath PairPath → ℤ}

/-- A signed count between the oriented critical points with given framings of the base points: with
other framings it changes by their relative signs. -/
theorem countHom_change_base {X : Type} (h₁ : HaveBaseSigns a₁ J₁ σ₁) (h₀ : HaveBaseSigns a₀ J₀ σ₀)
    (ha₁ : a₁.tame = a₁) (ha₀ : a₀.tame = a₀)
    (R : Form × Border PairPath PairPath → Form × Border PairPath PairPath → X → ℤ → Prop)
    (τ₁ τ₁' : baseFramings a₁ J₁) (τ₀ τ₀' : baseFramings a₀ J₀) :
    (countHom fun (p : OrientedCritical a₁ J₁) (q : OrientedCritical a₀ J₀) x σ =>
        p.1.2.1 = ↑τ₁' ∧ q.1.2.1 = ↑τ₀' ∧ R (p.1.1, p.1.2.2) (q.1.1, q.1.2.2) x σ :
          FloerChain a₁ J₁ →+ FloerChain a₀ J₀) =
      (σ₁ τ₁ * σ₁ τ₁' * (σ₀ τ₀ * σ₀ τ₀')) •
        countHom fun (p : OrientedCritical a₁ J₁) (q : OrientedCritical a₀ J₀) x σ =>
          p.1.2.1 = ↑τ₁ ∧ q.1.2.1 = ↑τ₀ ∧ R (p.1.1, p.1.2.2) (q.1.1, q.1.2.2) x σ := by
  have k₁ := h₁.isUnit_and_isFraming ha₁
  have k₀ := h₀.isUnit_and_isFraming ha₀
  let N (τ₁ : baseFramings a₁ J₁) (τ₀ : baseFramings a₀ J₀) (p : OrientedCritical a₁ J₁)
      (q : OrientedCritical a₀ J₀) (O : X) (σ : ℤ) : Prop :=
    p.1.2.1 = ↑τ₁ ∧ q.1.2.1 = ↑τ₀ ∧ R (p.1.1, p.1.2.2) (q.1.1, q.1.2.2) O σ
  let C (τ₁ : baseFramings a₁ J₁) (τ₀ : baseFramings a₀ J₀) (O : X) (x : FloerChain a₁ J₁)
      (z : FloerChain a₀ J₀) : Prop :=
    ∃ (ε : ℤˣ) (p : OrientedCritical a₁ J₁) (q : OrientedCritical a₀ J₀) (σ : ℤ),
      N τ₁ τ₀ p q O σ ∧ x = (ε : ℤ) • QuotientAddGroup.mk (Finsupp.single p 1) ∧
        z = ((ε : ℤ) * σ) • QuotientAddGroup.mk (Finsupp.single q 1)
  have hC {τ₁ τ₁' : baseFramings a₁ J₁} {τ₀ τ₀' : baseFramings a₀ J₀} {O x z}
      (h : C τ₁' τ₀' O x z) : C τ₁ τ₀ O x ((σ₁ τ₁ * σ₁ τ₁' * (σ₀ τ₀ * σ₀ τ₀')) • z) := by
    obtain ⟨ε, p, q, σ, ⟨hp, hq, hR⟩, rfl, rfl⟩ := h
    let p' : OrientedCritical a₁ J₁ := ⟨(p.1.1, τ₁, p.1.2.2), p.2.1, p.2.2.1, (k₁ τ₁).2, p.2.2.2.2⟩
    let q' : OrientedCritical a₀ J₀ := ⟨(q.1.1, τ₀, q.1.2.2), q.2.1, q.2.2.1, (k₀ τ₀).2, q.2.2.2.2⟩
    obtain ⟨u, hu⟩ := (k₁ τ₁).1.mul (k₁ τ₁').1
    refine ⟨ε * u, p', q', σ, ⟨rfl, rfl, hR⟩, ?_, ?_⟩
    · rw [mk_single_change_base ha₁ h₁ (p := p) (q := p') rfl rfl, smul_smul, Units.val_mul, hu, hp]
      congr 2
      exact mul_comm _ _
    · have h2 := Int.isUnit_mul_self ((k₀ τ₀).1.mul (k₀ τ₀').1)
      rw [mk_single_change_base ha₀ h₀ (p := q) (q := q') rfl rfl, smul_smul, smul_smul,
        Units.val_mul, hu, hq]
      congr 1
      show _ * (σ₀ τ₀' * σ₀ τ₀) = _
      linear_combination (σ₁ τ₁ * σ₁ τ₁' * ε * σ) * h2
  have hs := ((k₁ τ₁).1.mul (k₁ τ₁').1).mul ((k₀ τ₀).1.mul (k₀ τ₀').1)
  have hn (x : FloerChain a₁ J₁) (z : FloerChain a₀ J₀) : signedCount (N τ₁' τ₀') x z =
      signedCount (N τ₁ τ₀) x ((σ₁ τ₁ * σ₁ τ₁' * (σ₀ τ₀ * σ₀ τ₀')) • z) :=
    Nat.card_congr (Equiv.subtypeEquivRight fun O => ⟨hC, fun h => by
      have h2 := hC (τ₁ := τ₁') (τ₀ := τ₀') h
      rwa [smul_smul, mul_comm (σ₁ τ₁'), mul_comm (σ₀ τ₀'), Int.isUnit_mul_self hs,
        one_smul] at h2⟩)
  refine QuotientAddGroup.addMonoidHom_ext _ (Finsupp.addHom_ext fun p k => ?_)
  show (countHom (N τ₁' τ₀') (QuotientAddGroup.mk _) : FloerChain a₀ J₀) =
    (_ : ℤ) • (countHom (N τ₁ τ₀) (QuotientAddGroup.mk _) : FloerChain a₀ J₀)
  rw [countHom_single, countHom_single, smul_comm]
  refine congrArg _ ?_
  unfold signedSum
  rcases Int.isUnit_iff.1 hs with h | h
  · simp [hn, h]
  · simp only [hn, h, neg_one_zsmul]
    rw [← finsum_neg_distrib]
    exact finsum_eq_of_bijective Neg.neg neg_involutive.bijective fun z => by
      rw [neg_nsmul, neg_neg]

/-- The chain map of a cobordism depends on the framings of the base points only through the
orientations that they give: other framings multiply it by their relative signs. -/
theorem cobordismChainMap_change_base (hρ : HasBaseSigns c j σ₁ σ₀ ρ) (h₁ : HaveBaseSigns a₁ J₁ σ₁)
    (h₀ : HaveBaseSigns a₀ J₀ σ₀) (ha₁ : a₁.tame = a₁) (ha₀ : a₀.tame = a₀)
    (hT : IsClosedPart S ∅) (hreg : ∀ c' ∈ c.bundles ∅, c'.IsTransverse)
    (τ₁ τ₁' : baseFramings a₁ J₁) (τ₀ τ₀' : baseFramings a₀ J₀) :
    cobordismChainMap c j hT hreg τ₁' τ₀' =
      (σ₁ τ₁ * σ₁ τ₁' * (σ₀ τ₀ * σ₀ τ₀')) • cobordismChainMap c j hT hreg τ₁ τ₀ := by
  let R (x y : Form × Border PairPath PairPath) (O : Set PairPath) (σ : ℤ) : Prop :=
    O ∈ c.fullModuliSpace ∅ x.1 y.1 0 ∧ ∃ A, ∃ o₁ ∈ endOrientations a₁ J₁ x.1,
      ∃ o₀ ∈ endOrientations a₀ J₀ y.1, O = cobordismGaugeOrbit c.complement A ∧ x.2 ∈ o₁ ∧
        y.2 ∈ o₀ ∧ (x.1 ∈ criticalSet Γ₁.complement a₁.metric M₁ a₁.perturbation ∧
          y.1 ∈ criticalSet Γ₀.complement a₀.metric M₀ a₀.perturbation) ∧
        (c.IsInstanton x.1 y.1 A ∧
          IsIsolatedInstanton c.complement c.metric c.perturbation c.model M₁ M₀ x.1 y.1 A) ∧
        c.HasProductSign j A {b | b.m = 0 ∧ b.n = 0} o₁ o₀ σ
  have key (τ₁ : baseFramings a₁ J₁) (τ₀ : baseFramings a₀ J₀) :
      cobordismChainMap c j hT hreg τ₁ τ₀ = countHom fun p q O σ =>
        p.1.2.1 = ↑τ₁ ∧ q.1.2.1 = ↑τ₀ ∧ R (p.1.1, p.1.2.2) (q.1.1, q.1.2.2) O σ := by
    refine congrArg countHom (funext fun p => funext fun q => funext fun O => funext fun σ =>
      propext (and_congr_right fun hp => and_congr_right fun hq => and_congr_right fun _ => ?_))
    rw [c.bundles_empty]
    constructor
    · rintro ⟨_, rfl, A, o₁, o₀, hO, hb₁, hb₀, h⟩
      have h' := (hρ.isCobordismSign_iff h₁ h₀ h.2.2.2.1 h.2.2.2.2.1 (hp ▸ hb₁.1) (hq ▸ hb₀.1)).1 h
      exact ⟨A, o₁.2, h.2.2.2.1.2, o₀.2, h.2.2.2.2.1.2, hO, hb₁.2, hb₀.2, h'⟩
    · rintro ⟨A, o₁, ho₁, o₀, ho₀, hO, hb₁, hb₀, h⟩
      obtain ⟨t₁, ht₁, hτ₁⟩ := τ₁.2
      obtain ⟨t₀, ht₀, hτ₀⟩ := τ₀.2
      exact ⟨c, rfl, A, (t₁, o₁), (t₀, o₀), hO, ⟨hp ▸ hτ₁, hb₁⟩, ⟨hq ▸ hτ₀, hb₀⟩,
        (hρ.isCobordismSign_iff h₁ h₀ (o₁ := (t₁, o₁)) (o₀ := (t₀, o₀)) ⟨ht₁, ho₁⟩ ⟨ht₀, ho₀⟩
          hτ₁ hτ₀).2 h⟩
  rw [key, key]
  exact countHom_change_base h₁ h₀ ha₁ ha₀ R τ₁ τ₁' τ₀ τ₀'

/-- Opposite maps of complexes induce opposite maps of homology. -/
theorem inducedHom_smul {C₁ C₀ : Type} [AddCommGroup C₁] [AddCommGroup C₀] {D₁ : C₁ →+ C₁}
    {D₀ : C₀ →+ C₀} (m : C₁ →+ C₀) {s : ℤ} (hs : IsUnit s) (x : homologyOfBoundary D₁) :
    inducedHom D₁ D₀ (s • m) x = s • inducedHom D₁ D₀ m x := by
  have key {m : C₁ →+ C₀} (h : IsChainHom D₁ D₀ m) : IsChainHom D₁ D₀ (s • m) := fun c => by
    rw [AddMonoidHom.smul_apply, map_zsmul, h, AddMonoidHom.smul_apply]
  by_cases h : IsChainHom D₁ D₀ m
  · have e {m : C₁ →+ C₀} (h : IsChainHom D₁ D₀ m) :
        inducedHom D₁ D₀ m = QuotientAddGroup.lift _ h.cycleHom h.range_le_ker := dif_pos h
    obtain ⟨c, rfl⟩ := QuotientAddGroup.mk'_surjective _ x
    rw [e h, e (key h)]
    exact map_zsmul (QuotientAddGroup.mk' (D₀.range.addSubgroupOf D₀.ker)) s
      ⟨m c, h.map_cycle_mem c⟩
  · have e {m : C₁ →+ C₀} (h : ¬ IsChainHom D₁ D₀ m) : inducedHom D₁ D₀ m = 0 := dif_neg h
    have h' : ¬ IsChainHom D₁ D₀ (s • m) := fun h' => h (by
      have h2 := key h'
      rwa [smul_smul, Int.isUnit_mul_self hs, one_smul] at h2)
    rw [e h', e h]
    exact (smul_zero s).symm

/-- Other framings of the base points multiply the map of a cobordism by their relative signs. -/
theorem cobordismMap_change_base (hρ : HasBaseSigns c j σ₁ σ₀ ρ) (h₁ : HaveBaseSigns a₁ J₁ σ₁)
    (h₀ : HaveBaseSigns a₀ J₀ σ₀) (ha₁ : a₁.tame = a₁) (ha₀ : a₀.tame = a₀)
    (hT : IsClosedPart S ∅) (hreg : ∀ c' ∈ c.bundles ∅, c'.IsTransverse)
    (τ₁ τ₁' : baseFramings a₁ J₁) (τ₀ τ₀' : baseFramings a₀ J₀)
    (x : homologyOfBoundary (floerDifferential a₁ J₁)) :
    cobordismMap c j hT hreg τ₁' τ₀' x =
      (σ₁ τ₁ * σ₁ τ₁' * (σ₀ τ₀ * σ₀ τ₀')) • cobordismMap c j hT hreg τ₁ τ₀ x := by
  have e := cobordismChainMap_change_base hρ h₁ h₀ ha₁ ha₀ hT hreg τ₁ τ₁' τ₀ τ₀'
  have k₁ := h₁.isUnit_and_isFraming ha₁
  have k₀ := h₀.isUnit_and_isFraming ha₀
  exact (DFunLike.congr_fun (congrArg (inducedHom _ _) e) x).trans (inducedHom_smul _
    (((k₁ τ₁).1.mul (k₁ τ₁').1).mul ((k₀ τ₀).1.mul (k₀ τ₀').1)) x)

/-- A cube of groups whose maps of the edges are multiplied by signs `s u s v` of the vertices
has, up to the automorphism that multiplies the group of `v` by `s v`, the same differential. -/
theorem cubeDifferential_change_signs {N : ℕ} {M : (Fin N → Fin 2) → Type}
    [∀ v, AddCommGroup (M v)] (f f' : ∀ u i, u i = 0 → M (Function.update u i 1) →+ M u)
    {s : (Fin N → Fin 2) → ℤ} (hs : ∀ v, IsUnit (s v))
    (hf : ∀ u i h x, f' u i h x = (s (Function.update u i 1) * s u) • f u i h x) :
    ∃ e : DirectSum (Fin N → Fin 2) M ≃+ DirectSum (Fin N → Fin 2) M,
      (∀ z v, e z v = s v • z v) ∧
        ∀ z, e (cubeDifferential M f' z) = cubeDifferential M f (e z) := by
  let g (v) : M v ≃+ M v :=
    { toFun := fun x => s v • x
      invFun := fun x => s v • x
      left_inv := fun x => by simp [smul_smul, Int.isUnit_mul_self (hs v)]
      right_inv := fun x => by simp [smul_smul, Int.isUnit_mul_self (hs v)]
      map_add' := fun x y => zsmul_add x y _ }
  refine ⟨DFinsupp.mapRange.addEquiv g, fun z v => rfl, fun z => DFinsupp.ext fun u => ?_⟩
  show s u • cubeDifferential M f' z u = _
  rw [cubeDifferential_apply, cubeDifferential_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h
  · show _ = _ • f u i h (s (Function.update u i 1) • z (Function.update u i 1))
    rw [hf, map_zsmul, smul_smul, smul_smul, smul_smul]
    congr 1
    linear_combination ((-1 : ℤ) ^ (∑ k ∈ Finset.Ici i, (Function.update u i 1 k : ℕ)) *
      s (Function.update u i 1)) * Int.isUnit_mul_self (hs u)
  · exact smul_zero _

variable {P : Diagram.PD} {o : P.Orientation}

/-- The cube of resolutions with other framings of the base points. -/
abbrev withBase (X : ResolutionCubeData P o) (b : ∀ v, baseFramings (X.aux v) (X.field v)) :
    ResolutionCubeData P o :=
  { X with base := fun v => (b v).1, base_isFraming := fun v => (b v).2 }

/-- The choice of orientations of the base points is harmless: with other framings, the first page
with its differential is isomorphic to the first one, by the isomorphism that multiplies the group
of the vertex `v` by the relative sign of the two framings.  The framings have signs
(`SingularInstanton.CobordismData.exists_hasBaseSigns_of_isTame`). -/
theorem firstDifferential_change_base (X : ResolutionCubeData P o)
    {σ : (Fin P.numCrossings → Fin 2) → Border PairPath PairPath → ℤ}
    (hσ : ∀ v, HaveBaseSigns (X.aux v) (X.field v) (σ v))
    (hρ : ∀ v u h, ∃ ρ, HasBaseSigns (X.cobordism v u h) (X.complex v u h) (σ v) (σ u) ρ)
    (b : ∀ v, baseFramings (X.aux v) (X.field v)) :
    ∃ e : FirstPage X ≃+ FirstPage X,
      (∀ z v, e z v = (σ v (X.base v) * σ v (b v)) • z v) ∧
        ∀ z : FirstPage X, e ((withBase X b).firstDifferential z) = X.firstDifferential (e z) :=
  cubeDifferential_change_signs _ _ (s := fun v => σ v (X.base v) * σ v (b v))
    (fun v => ((hσ v).isUnit_and_isFraming (AuxData.tame_eq (X.isTame v))
      ⟨X.base v, X.base_isFraming v⟩).1.mul
        ((hσ v).isUnit_and_isFraming (AuxData.tame_eq (X.isTame v)) (b v)).1)
    fun u i _ x => by
      obtain ⟨ρ, hρ⟩ := hρ (Function.update u i 1) u (le_update_one u i)
      exact cobordismMap_change_base hρ (hσ _) (hσ u) (AuxData.tame_eq (X.isTame _))
        (AuxData.tame_eq (X.isTame u)) _ _ ⟨X.base _, X.base_isFraming _⟩ (b _)
          ⟨X.base u, X.base_isFraming u⟩ (b u) x

end BasePoint

end ResolutionCubeSanity

end SingularInstanton

end
