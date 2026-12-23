/-
Tests for vertical links and shells.
-/
import Canon.Lasagna.KhovanovRozanskyTheory
import Canon.Lasagna.KhovanovTheory.Sanity
import Canon.Lemmas.Knot.ConnectedSum

/-!
# Tests for `Lasagna.IsVerticalLink` and `Lasagna.Diagram.IsShellOver`

* A vertical link is the vertical mirror image of the mirror image; every link of a frame has a
  vertically framed copy in the sphere, directed along the link.
* The empty cobordism has a shell; a shell runs from radius `1/2` to radius `1` and does not
  mirror, unlike that of the `gl₂` theory.
-/

noncomputable section

namespace Lasagna

namespace KhovanovRozanskyTheorySanity

open scoped Manifold ContDiff
open Metric

section vertical

variable {n : ℕ} (K : SphereLink) (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)

/-- A link is vertically framed when it is the vertically framed mirror image of the mirror
image. -/
theorem isVerticalLink_iff_isVerticalMirror :
    IsVerticalLink K L ↔ IsVerticalMirror K L.mirror := by
  rw [IsVerticalMirror, Knot.Link.mirror_mirror]
  rfl

theorem isVerticalMirror_iff_isVerticalLink :
    IsVerticalMirror K L ↔ IsVerticalLink K L.mirror := Iff.rfl

/-- A link with regular vertical projection has a vertically framed copy in the sphere. -/
theorem exists_isVerticalLink {n : ℕ} (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (hL : ∀ i t, deriv (L i) t 0 ≠ 0 ∨ deriv (L i) t 1 ≠ 0) : ∃ K, IsVerticalLink K L := by
  obtain ⟨K, hK⟩ := KhovanovTheorySanity.exists_isVerticalMirror L.mirror fun i t => by
    have hd : deriv (L.mirror i) t = Knot.mirrorMap (deriv (L i) t) :=
      ((Knot.mirrorMap : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)).hasFDerivAt
        |>.comp_hasDerivAt t ((L.contDiff i).differentiable (by simp) t).hasDerivAt).deriv
    rw [hd, Knot.mirrorMap_apply]
    simpa using hL i t
  exact ⟨K, (isVerticalLink_iff_isVerticalMirror K L).2 hK⟩

/-- The link of a frame of a diagram has a vertically framed copy in the sphere. -/
theorem exists_isVerticalLink_frame {X : Σ P : _root_.Diagram.PD, P.Orientation}
    (F : Knot.Frame X) : ∃ K, IsVerticalLink K F.link := by
  refine exists_isVerticalLink F.link fun i t => ?_
  by_contra h
  push Not at h
  refine F.diagram.deriv_ne_zero i t ?_
  have e : (F.diagram i : ℝ → EuclideanSpace ℝ (Fin 2)) = fun s => !₂[F.link i s 0, F.link i s 1] :=
    funext fun s => (F.isProjectionOf.1 i s).trans rfl
  have hd := (F.link.contDiff i).differentiable (by simp) t
  rw [e]
  ext j
  have hj := ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt t
    (((F.diagram.contDiff i).differentiable (by simp) t).hasDerivAt)).deriv
  simp only [e] at hj
  fin_cases j <;> simp [Function.comp_def] at hj ⊢ <;> rw [← hj]
  · exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt t
      hd.hasDerivAt).deriv.trans h.1
  · exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt t
      hd.hasDerivAt).deriv.trans h.2

/-- The vertical copy of the circle at height `1` lies above the equatorial plane, is directed
along the circle, and the images of the upward unit vectors are its framing. -/
theorem isVerticalLink_height_one :
    ∃ L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1, (∀ t, L 0 t 2 = 1) ∧
      ∃ K, IsVerticalLink K L ∧ K.carrier.Nonempty ∧
        (∀ p ∈ K.carrier, 0 < (p : EuclideanSpace ℝ (Fin 4)) 2) ∧
        (⟨L.toSphere 0 0, mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L.toSphere 0) 0 (1 : ℝ)⟩ :
            TangentBundle (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) ∈ K.tangents ∧
        tangentMap (𝓡 3) (𝓡 3) Knot.stereoInv
          ⟨L 0 0, EuclideanSpace.single (2 : Fin 3) (1 : ℝ)⟩ ∈ K.framing := by
  obtain ⟨K, hK⟩ := exists_isVerticalLink KhovanovTheorySanity.highCircle fun i t => by
    obtain ⟨h0, h1⟩ := KhovanovTheorySanity.deriv_highCurve t
    show deriv KhovanovTheorySanity.highCurve t 0 ≠ 0 ∨
      deriv KhovanovTheorySanity.highCurve t 1 ≠ 0
    rw [h0, h1]
    by_contra h
    push Not at h
    have := Real.sin_sq_add_cos_sq t
    simp [neg_eq_zero.1 h.1, h.2] at this
  refine ⟨KhovanovTheorySanity.highCircle,
    fun t => show KhovanovTheorySanity.highCurve t 2 = 1 by
      simp [KhovanovTheorySanity.highCurve],
    K, hK, ?_, fun p hp => ?_, ?_, ?_⟩
  · refine ⟨KhovanovTheorySanity.highCircle.toSphere 0 0, ?_⟩
    refine ⟨⟨_, (1 : ℝ) •
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (KhovanovTheorySanity.highCircle.toSphere 0) 0 (1 : ℝ)⟩, ?_, rfl⟩
    rw [hK.1]
    exact ⟨0, 0, 1, one_pos, rfl⟩
  · obtain ⟨v, hv, rfl⟩ := hp
    rw [hK.1] at hv
    obtain ⟨i, t, a, -, rfl⟩ := hv
    show 0 < (Knot.stereoInv (KhovanovTheorySanity.highCurve t) : EuclideanSpace ℝ (Fin 4)) 2
    rw [Knot.stereoInv_apply]
    simp [KhovanovTheorySanity.highCurve]
    positivity
  · rw [hK.1]
    exact ⟨0, 0, 1, one_pos, by rw [one_smul]⟩
  · rw [hK.2]
    exact ⟨0, 0, rfl⟩

end vertical

section shell

/-- The empty cobordism in the shell outside the ball of radius `1/2`. -/
theorem exists_isShellOver :
    ∃ (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 0) (S : Knot.LinkCobordism L L)
      (E : Diagram (fun _ : Unit => SphereLink.empty) SphereLink.empty),
      E.IsShellOver S ∧ (E.ball ()).toFun !₂[1, 0, 0, 0] = !₂[1 / 2, 0, 0, 0] := by
  refine ⟨_, KhovanovTheorySanity.emptyCobordism,
    KhovanovTheorySanity.ballsDiagram (fun _ => Ball.affine 0 (1 / 2) (by norm_num))
      (fun i j h => (h rfl).elim)
      (fun _ => KhovanovTheorySanity.image_affine_subset 0 _ (by norm_num)),
    ⟨fun p _ => zero_add _, by simp [KhovanovTheorySanity.ballsDiagram, Surface.empty,
      KhovanovTheorySanity.emptyCobordism, Knot.LinkCobordism.surface]⟩, ?_⟩
  ext i
  fin_cases i <;> simp [KhovanovTheorySanity.ballsDiagram, Ball.affine]

/-- The shell runs from radius `1/2` at height `0` to the unit sphere at height `1` and does not
mirror: the point one unit above the origin goes above the equatorial plane. -/
theorem radialPoint_values :
    (∀ x, ‖radialPoint (x, 0)‖ = 1 / 2 ∧ ‖radialPoint (x, 1)‖ = 1) ∧
      radialPoint (!₂[0, 0, 1], 1) 2 = 1 := by
  have h : ∀ x, ‖(Knot.stereoInv x : EuclideanSpace ℝ (Fin 4))‖ = 1 :=
    fun x => mem_sphere_zero_iff_norm.1 (Knot.stereoInv x).2
  refine ⟨fun x => ⟨?_, ?_⟩, ?_⟩
  · simp [radialPoint, norm_smul, h]
  · norm_num [radialPoint, norm_smul, h]
  · simp only [radialPoint, Knot.stereoInv_apply, Knot.norm_sq_eq_sum_three]
    norm_num [Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

/-- The mirrored shell of the `gl₂` theory is this shell over the mirror image. -/
theorem shellPoint_eq_radialPoint (q : EuclideanSpace ℝ (Fin 3) × ℝ) :
    shellPoint q = radialPoint (Knot.mirrorMap q.1, q.2) := rfl

/-- The surface of a shell consists of the radial points of the cobordism. -/
theorem radialPoint_mem_of_isShellOver {K K' : SphereLink}
    {D : Diagram (fun _ : Unit => K) K'} {m m' : ℕ}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    {L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m'} {S : Knot.LinkCobordism L L'}
    (h : D.IsShellOver S) {q : EuclideanSpace ℝ (Fin 3) × ℝ} (hq : q ∈ S.surface) :
    radialPoint q ∈ D.surface.carrier :=
  h.2.symm ▸ ⟨q, hq, rfl⟩

end shell

end KhovanovRozanskyTheorySanity

end Lasagna

end
