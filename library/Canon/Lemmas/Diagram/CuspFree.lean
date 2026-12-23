/-
Families of links without vertical tangents.
-/
import Canon.Lemmas.Diagram.Kink
import Canon.Lemmas.Diagram.OfLink
import Canon.Lemmas.Diagram.PlaneIsotopyLink
import Canon.Lemmas.Diagram.PlaneReidemeister
import Canon.Lemmas.Diagram.PlaneUnique

/-!
# Isotopies of links without vertical tangents

An isotopy of links in `ℝ³` none of whose members has a vertical tangent projects to a regular
homotopy of plane curves: no cusp appears, so the diagrams change by plane isotopies and by second
and third Reidemeister moves only.  This file provides such isotopies.

## Main results

* `Diagram.PlaneDiagram.IsProjectionOf.exists_family_noCusp`: two links over the same plane
  diagram are joined by a smooth family of links without vertical tangents.
* `Diagram.PlaneDiagram.NumberedIsotopic.exists_family_noCusp`: a plane isotopy of diagrams, curve
  by curve, lifts to a smooth family of links without vertical tangents.
* `Diagram.CuspFreeIsotopic`: the relation of being joined by such a family; it is symmetric and
  transitive, and the diagrams of related links are equivalent under the moves of the framed
  Reidemeister theorem (`Diagram.CuspFreeIsotopic.framedReidemeisterEquivalent`).
* `Diagram.exists_cuspFreeIsotopic_kinked`, `Diagram.cuspFreeIsotopic_kinked_of_size`: a kink
  inserted in a link can be carried along such a family, and its size can be changed.
* `Diagram.CuspFreeIsotopic.kinked`: kinks of one shape, inserted at any places and of any
  admissible sizes in two links joined by such a family, give links joined by such a family.
* `Diagram.PlaneDiagram.Curled.framedReidemeisterEquivalent`,
  `Diagram.PlaneDiagram.Curled.framedReidemeisterEquivalent_of_numberedIsotopic`: adding a kink of a
  given oriented form to a knot diagram is well defined up to the moves of the framed Reidemeister
  theorem, and compatible with isotopies of the plane.
-/

open scoped Manifold ContDiff

namespace Diagram

variable {n : ℕ}

namespace PlaneDiagram

/-- The horizontal part of the velocity of a link over a plane diagram is the velocity of the
diagram. -/
theorem IsProjectionOf.vertProj_deriv {D : PlaneDiagram n}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : D.IsProjectionOf L) (i : Fin n) (t : ℝ) : vertProj (deriv (L i) t) = deriv (D i) t := by
  have hL : DifferentiableAt ℝ (L i) t := (L.contDiff i).differentiable (by simp) t
  rw [← deriv_vertProj_comp hL]
  congr 1
  funext s
  exact (h.1 i s).symm

/-- A link over a plane diagram has no vertical tangent. -/
theorem IsProjectionOf.vertProj_deriv_ne_zero {D : PlaneDiagram n}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : D.IsProjectionOf L) (i : Fin n) (t : ℝ) : vertProj (deriv (L i) t) ≠ 0 := by
  rw [h.vertProj_deriv]
  exact D.deriv_ne_zero i t

/-- **Change of lift.**  Two links over the same plane diagram are joined by a smooth family of
links that all lie over this diagram: the straight-line homotopy moves every point vertically. -/
theorem IsProjectionOf.exists_family {D : PlaneDiagram n}
    {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : D.IsProjectionOf L) (h' : D.IsProjectionOf L') :
    ∃ F : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
      (∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 i p.2) ∧ F 0 = L ∧ F 1 = L' ∧
        ∀ u i t, vertProj (deriv (F u i) t) = deriv (D i) t := by
  have hσ : ∀ u : ℝ, Real.smoothTransition u ∈ Set.Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  refine ⟨fun u => Knot.Link.ofContDiff
    (fun i t => (1 - Real.smoothTransition u) • L i t + Real.smoothTransition u • L' i t)
    (fun i => ((L.contDiff i).const_smul _).add ((L'.contDiff i).const_smul _))
    (fun i t => by
      show (1 - Real.smoothTransition u) • L i (t + 2 * Real.pi) +
        Real.smoothTransition u • L' i (t + 2 * Real.pi) = _
      rw [L.periodic i t, L'.periodic i t])
    (fun i t => by
      rw [Knot.Link.deriv_segment]
      exact h.segment_deriv_ne_zero h' _ i t)
    (fun i j s t heq => h.segment_injective h' (hσ u) heq), fun i => ?_, ?_, ?_, fun u i t => ?_⟩
  · have hu : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.smoothTransition p.1 :=
      Real.smoothTransition.contDiff.comp contDiff_fst
    have hL : ContDiff ℝ ∞ fun p : ℝ × ℝ => L i p.2 := (L.contDiff i).comp contDiff_snd
    have hL' : ContDiff ℝ ∞ fun p : ℝ × ℝ => L' i p.2 := (L'.contDiff i).comp contDiff_snd
    exact ((contDiff_const.sub hu).smul hL).add (hu.smul hL')
  · ext i t
    simp [Real.smoothTransition.zero]
  · ext i t
    simp [Real.smoothTransition.one]
  · have h1 : deriv (fun t => (1 - Real.smoothTransition u) • L i t +
        Real.smoothTransition u • L' i t) t = (1 - Real.smoothTransition u) • deriv (L i) t +
        Real.smoothTransition u • deriv (L' i) t := Knot.Link.deriv_segment L L' _ i t
    have h2 : vertProj ((1 - Real.smoothTransition u) • deriv (L i) t +
        Real.smoothTransition u • deriv (L' i) t) = (1 - Real.smoothTransition u) •
        vertProj (deriv (L i) t) + Real.smoothTransition u • vertProj (deriv (L' i) t) := by
      rw [← vertProjL_apply, map_add, map_smul, map_smul]
      rfl
    show vertProj (deriv (fun t => (1 - Real.smoothTransition u) • L i t +
        Real.smoothTransition u • L' i t) t) = _
    rw [h1, h2, h.vertProj_deriv, h'.vertProj_deriv, ← add_smul]
    simp

/-- **Change of lift without vertical tangents.**  Two links over the same plane diagram are joined
by a smooth family of links without vertical tangents. -/
theorem IsProjectionOf.exists_family_noCusp {D : PlaneDiagram n}
    {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : D.IsProjectionOf L) (h' : D.IsProjectionOf L') :
    ∃ F : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
      (∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 i p.2) ∧ F 0 = L ∧ F 1 = L' ∧
        ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i t, vertProj (deriv (F u i) t) ≠ 0 := by
  obtain ⟨F, hF, h0, h1, hv⟩ := h.exists_family h'
  refine ⟨F, hF, h0, h1, fun u _ i t => ?_⟩
  rw [hv]
  exact D.deriv_ne_zero i t

/-- The image of a differentiable curve under a differentiable map whose differential at the point
of the curve is injective has a non-zero velocity where the curve has one. -/
theorem deriv_comp_ne_zero_of_injective_fderiv {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} {c : ℝ → E} {t : ℝ}
    (hg : DifferentiableAt ℝ g (c t)) (hinj : Function.Injective (fderiv ℝ g (c t)))
    (hc : DifferentiableAt ℝ c t) (h : deriv c t ≠ 0) : deriv (fun s => g (c s)) t ≠ 0 := by
  have h1 : deriv (fun s => g (c s)) t = fderiv ℝ g (c t) (deriv c t) :=
    (hg.hasFDerivAt.comp_hasDerivAt t hc.hasDerivAt).deriv
  rw [h1]
  intro h0
  exact h (hinj (h0.trans (map_zero _).symm))

/-- **Lift of a plane isotopy without vertical tangents.**  If the plane diagram `D` is plane
isotopic to `D'` and `L` is a link over `D`, then `L` is joined to a link over `D'` by a smooth
family of links without vertical tangents: the ambient isotopy of the plane is applied to the
first two coordinates while the circles are reparametrised. -/
theorem NumberedIsotopic.exists_family_noCusp {D D' : PlaneDiagram n} (h : D.NumberedIsotopic D')
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hL : D.IsProjectionOf L) :
    ∃ F : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
      (∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 i p.2) ∧ F 0 = L ∧ D'.IsProjectionOf (F 1) ∧
        ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i t, vertProj (deriv (F u i) t) ≠ 0 := by
  obtain ⟨φ, hφ, ⟨-, -, ψ, hψ, hψ0, hψ1⟩, hover⟩ := h
  have hper : ∀ i t, φ i (t + 2 * Real.pi) = φ i t + 2 * Real.pi := fun i => (hφ i).2.1
  have hpos : ∀ i t, 0 < deriv (φ i) t := fun i => (hφ i).2.2
  have hφs : ∀ i, ContDiff ℝ ∞ (φ i) := fun i => (hφ i).1
  set σ : ℝ → ℝ := Real.smoothTransition with hσ
  have hσs : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff
  have hσ0 : σ 0 = 0 := Real.smoothTransition.zero
  have hσ1 : σ 1 = 1 := Real.smoothTransition.one
  -- the changes of parameter, joined to the identity
  have hχ : ∀ (u : ℝ) (i : Fin n), ContDiff ℝ ∞ fun t : ℝ => (1 - σ u) * t + σ u * φ i t :=
    fun u i => (contDiff_const.mul contDiff_id).add (contDiff_const.mul (hφs i))
  have hχd : ∀ (u : ℝ) (i : Fin n) (t : ℝ), HasDerivAt (fun t : ℝ =>
      (1 - σ u) * t + σ u * φ i t) ((1 - σ u) * 1 + σ u * deriv (φ i) t) t := fun u i t =>
    ((hasDerivAt_id t).const_mul _).add
      ((((hφs i).differentiable (by simp)).differentiableAt).hasDerivAt.const_mul _)
  have hχpos : ∀ (u : ℝ) (i : Fin n) (t : ℝ),
      0 < deriv (fun t : ℝ => (1 - σ u) * t + σ u * φ i t) t := by
    intro u i t
    rw [(hχd u i t).deriv]
    have h0 : 0 ≤ σ u := Real.smoothTransition.nonneg u
    have h1 : σ u ≤ 1 := Real.smoothTransition.le_one u
    have hp := hpos i t
    rcases h1.lt_or_eq with h | h
    · have : 0 ≤ σ u * deriv (φ i) t := mul_nonneg h0 hp.le
      linarith
    · rw [h]
      linarith
  have hχper : ∀ (u : ℝ) (i : Fin n) (t : ℝ),
      (1 - σ u) * (t + 2 * Real.pi) + σ u * φ i (t + 2 * Real.pi) =
        (1 - σ u) * t + σ u * φ i t + 2 * Real.pi := by
    intro u i t
    rw [hper]
    ring
  set M : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n :=
    fun u => L.reparam (fun i t => (1 - σ u) * t + σ u * φ i t) (hχ u) (hχpos u) (hχper u)
    with hMdef
  have hMapp : ∀ u i t, M u i t = L i ((1 - σ u) * t + σ u * φ i t) := fun u i t => rfl
  have hψc : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 2) => ψ p.1 p.2 :=
    contDiff_of_contMDiff_line_prod_plane hψ
  have hjoint : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => liftPlane (ψ (σ p.1)) (M p.1 i p.2) := by
    intro i
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => liftPlane (ψ p.1) (L i p.2) :=
      contDiff_liftPlane_family (ψ := fun u => ⇑(ψ u)) hψc (L.contDiff i)
    have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => (σ p.1, (1 - σ p.1) * p.2 + σ p.1 * φ i p.2) :=
      (hσs.comp contDiff_fst).prodMk
        (((contDiff_const.sub (hσs.comp contDiff_fst)).mul contDiff_snd).add
          ((hσs.comp contDiff_fst).mul ((hφs i).comp contDiff_snd)))
    exact h1.comp h2
  have hcurve : ∀ u i, ContDiff ℝ ∞ fun t => liftPlane (ψ (σ u)) (M u i t) := fun u i =>
    (hjoint i).comp (contDiff_const (c := u).prodMk contDiff_id)
  let F : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n := fun u =>
    Knot.Link.ofContDiff (fun i t => liftPlane (ψ (σ u)) (M u i t)) (hcurve u)
      (fun i t => by
        show liftPlane (ψ (σ u)) (M u i (t + 2 * Real.pi)) = liftPlane (ψ (σ u)) (M u i t)
        rw [(M u).periodic i t])
      (fun i t => deriv_liftPlane_comp_ne_zero (ψ (σ u)).contDiff
        (injective_fderiv_diffeomorph (ψ (σ u))) ((M u).contDiff i) t ((M u).deriv_ne_zero i t))
      (fun i j s t heq => by
        apply (M u).injective
        apply eq_of_vertProj_eq_of_height_eq
        · have hv := congrArg vertProj heq
          rw [vertProj_liftPlane, vertProj_liftPlane] at hv
          exact (ψ (σ u)).injective hv
        · have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) heq
          simp only [liftPlane_apply_two] at h2
          exact h2)
  have hFapp : ∀ u i t, F u i t = liftPlane (ψ (σ u)) (L i ((1 - σ u) * t + σ u * φ i t)) :=
    fun u i t => rfl
  have hD' : ∀ i t, D' i t = ψ 1 (D i (φ i t)) := fun i t => (congrFun hψ1 (i, t)).symm
  have hF1 : ∀ i t, F 1 i t = liftPlane (ψ 1) (L i (φ i t)) := by
    intro i t
    rw [hFapp, hσ1]
    simp
  refine ⟨F, hjoint, ?_, ⟨?_, ?_⟩, fun u _ i t => ?_⟩
  · refine Knot.Link.ext fun i t => ?_
    rw [hFapp, hσ0, hψ0]
    simp only [sub_zero, one_mul, zero_mul, add_zero]
    exact liftPlane_id _
  · intro i t
    rw [hF1, vertProj_liftPlane, ← hL.1, hD']
  · intro i j s t hst hne
    rw [hF1, hF1, liftPlane_apply_two, liftPlane_apply_two, hover]
    have hD : D i (φ i s) = D j (φ j t) := by
      have h1 := hst
      rw [hD', hD'] at h1
      exact (ψ 1).injective h1
    refine hL.2 i j (φ i s) (φ j t) hD ?_
    rintro ⟨rfl, k, hk⟩
    apply hne
    refine ⟨rfl, k, ?_⟩
    have hmono : StrictMono (φ i) := strictMono_of_deriv_pos (hpos i)
    have hs : φ i s = φ i (t + k * (2 * Real.pi)) := by
      rw [Knot.Link.add_int_mul_two_pi_of_add_two_pi (hper i)]
      linarith
    have := hmono.injective hs
    linarith
  · have hFd : DifferentiableAt ℝ (F u i) t := ((F u).contDiff i).differentiable (by simp) t
    rw [← deriv_vertProj_comp hFd]
    have h1 : (fun s => vertProj (F u i s)) =
        fun s => ψ (σ u) (D i ((1 - σ u) * s + σ u * φ i s)) := by
      funext s
      rw [hFapp, vertProj_liftPlane, ← hL.1]
    rw [h1]
    have hDd : DifferentiableAt ℝ (D i) ((1 - σ u) * t + σ u * φ i t) :=
      (D.contDiff i).differentiable (by simp) _
    have h2 : HasDerivAt (fun s => D i ((1 - σ u) * s + σ u * φ i s))
        (((1 - σ u) * 1 + σ u * deriv (φ i) t) • deriv (D i) ((1 - σ u) * t + σ u * φ i t)) t :=
      hDd.hasDerivAt.scomp t (hχd u i t)
    refine deriv_comp_ne_zero_of_injective_fderiv (c := fun s => D i ((1 - σ u) * s + σ u * φ i s))
      ((ψ (σ u)).contDiff.differentiable (by simp) _) (injective_fderiv_diffeomorph (ψ (σ u)) _)
      h2.differentiableAt ?_
    rw [h2.deriv]
    have h3 := hχpos u i t
    rw [(hχd u i t).deriv] at h3
    exact smul_ne_zero h3.ne' (D.deriv_ne_zero i _)

end PlaneDiagram

/-! ### Isotopies without vertical tangents as a relation -/

/-- Two links in `ℝ³` are joined by an isotopy without vertical tangents: there is a smooth family
of links `F u` with `F 0 = L` and `F 1 = L'` such that no member `F u`, `0 ≤ u ≤ 1`, has a
vertical velocity. -/
def CuspFreeIsotopic
    (L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) : Prop :=
  ∃ F : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
    (∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 i p.2) ∧ F 0 = L ∧ F 1 = L' ∧
      ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i t, vertProj (deriv (F u i) t) ≠ 0

namespace CuspFreeIsotopic

variable {L L' L'' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}

/-- An isotopy without vertical tangents can be run backwards. -/
theorem symm (h : CuspFreeIsotopic L L') : CuspFreeIsotopic L' L := by
  obtain ⟨F, hF, h0, h1, hc⟩ := h
  refine ⟨fun u => F (1 - u), fun i => ?_, by simpa using h1, by simpa using h0,
    fun u hu i t => hc (1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩ i t⟩
  exact (hF i).comp ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd)

/-- Two isotopies without vertical tangents, slowed down near their ends by a smooth transition
function, can be run one after the other. -/
theorem trans (h : CuspFreeIsotopic L L') (h' : CuspFreeIsotopic L' L'') :
    CuspFreeIsotopic L L'' := by
  obtain ⟨F, hF, hF0, hF1, hFc⟩ := h
  obtain ⟨G, hG, hG0, hG1, hGc⟩ := h'
  have hσmem : ∀ x : ℝ, Real.smoothTransition x ∈ Set.Icc (0 : ℝ) 1 := fun x =>
    ⟨Real.smoothTransition.nonneg x, Real.smoothTransition.le_one x⟩
  have hFs : Knot.Link.IsSmoothFamily F := fun i => Knot.Link.contMDiff_prod_iff_contDiff.2 (hF i)
  have hGs : Knot.Link.IsSmoothFamily G := fun i => Knot.Link.contMDiff_prod_iff_contDiff.2 (hG i)
  have hF' : Knot.Link.IsSmoothFamily fun u => F (Real.smoothTransition (3 * u)) :=
    Knot.Link.IsSmoothFamily.comp hFs (φ := fun u => Real.smoothTransition (3 * u))
      (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id))
  have hG' : Knot.Link.IsSmoothFamily fun u => G (Real.smoothTransition (3 * u - 2)) :=
    Knot.Link.IsSmoothFamily.comp hGs (φ := fun u => Real.smoothTransition (3 * u - 2))
      (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))
  have hglue := Knot.Link.IsSmoothFamily.glue hF' hG' (a := 1 / 3) (b := 1 / 2) (c := 2 / 3)
    (by norm_num) (by norm_num) (fun u hu hu' => by
      have h1 : Real.smoothTransition (3 * u) = 1 :=
        Real.smoothTransition.one_of_one_le (by linarith)
      have h2 : Real.smoothTransition (3 * u - 2) = 0 :=
        Real.smoothTransition.zero_of_nonpos (by linarith)
      simp only [h1, h2, hF1, hG0])
  refine ⟨fun u => if u < 1 / 2 then F (Real.smoothTransition (3 * u))
      else G (Real.smoothTransition (3 * u - 2)),
    fun i => Knot.Link.contMDiff_prod_iff_contDiff.1 (hglue i), ?_, ?_, fun u _ i t => ?_⟩
  · simp [hF0]
  · have h1 : ¬ ((1 : ℝ) < 1 / 2) := by norm_num
    have h2 : Real.smoothTransition (3 * 1 - 2) = 1 :=
      Real.smoothTransition.one_of_one_le (by norm_num)
    simp only [h1, if_false, h2, hG1]
  · by_cases hu : u < 1 / 2
    · simp only [hu, if_true]
      exact hFc _ (hσmem _) i t
    · simp only [hu, if_false]
      exact hGc _ (hσmem _) i t

/-- **Regular isotopies give framed Reidemeister moves.**  The diagrams of two links joined by an
isotopy without vertical tangents are related by isotopies of the plane and second and third
Reidemeister moves, so they are equivalent under the moves of the framed Reidemeister theorem. -/
theorem framedReidemeisterEquivalent (h : CuspFreeIsotopic L L') {D D' : PlaneDiagram n}
    (hD : D.IsProjectionOf L) (hD' : D'.IsProjectionOf L') : D.FramedReidemeisterEquivalent D' := by
  obtain ⟨F, hF, rfl, rfl, hc⟩ := h
  exact framedReidemeisterEquivalent_of_noCusp F hF hc D D' hD hD'

end CuspFreeIsotopic

/-- Two links over the same plane diagram are joined by an isotopy without vertical tangents. -/
theorem PlaneDiagram.IsProjectionOf.cuspFreeIsotopic {D : PlaneDiagram n}
    {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : D.IsProjectionOf L) (h' : D.IsProjectionOf L') : CuspFreeIsotopic L L' :=
  h.exists_family_noCusp h'

/-! ### Kinks -/

/-- **Kinks carried along an isotopy.**  Let `Φ u` be a smooth family of links in `ℝ³` whose
velocities are not vertical for `u ∈ [0, 1]`, and `l u` a smooth family of parameters of the
`i`-th component.  Then for every small size the link `Φ 0` with a kink inserted at `l 0` and the
link `Φ 1` with a kink of the same size and shape inserted at `l 1` are joined by an isotopy
without vertical tangents. -/
theorem exists_cuspFreeIsotopic_kinked
    (Φ : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (hΦ : ∀ j, ContDiff ℝ ∞ fun p : ℝ × ℝ => Φ p.1 j p.2) (i : Fin n) {l : ℝ → ℝ}
    (hl : ContDiff ℝ ∞ l)
    (hcusp : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ j t, vertProj (deriv (Φ u j) t) ≠ 0) {h μ : ℝ}
    (hh : h ≠ 0) (hμ : μ ≠ 0) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ →
      ∀ K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
        (∀ t, K i t = kinkedCurve (Φ 0 i) (l 0) ε h μ t) → (∀ j, j ≠ i → ∀ t, K j t = Φ 0 j t) →
        (∀ t, K' i t = kinkedCurve (Φ 1 i) (l 1) ε h μ t) →
        (∀ j, j ≠ i → ∀ t, K' j t = Φ 1 j t) → CuspFreeIsotopic K K' := by
  obtain ⟨ε₀, hε₀, hfam⟩ := exists_kink_family Φ hΦ i hl hcusp hh hμ
  refine ⟨ε₀, hε₀, fun ε hε hle K K' hK hKj hK' hKj' => ?_⟩
  obtain ⟨Ψ, hΨ, hΨc, h0, h0j, h1, h1j⟩ := hfam (fun _ => ε) contDiff_const fun u _ => ⟨hε, hle⟩
  refine ⟨Ψ, hΨ, ?_, ?_, hΨc⟩
  · refine Knot.Link.ext fun j t => ?_
    by_cases hj : j = i
    · subst hj
      rw [h0, hK]
    · rw [h0j j hj, hKj j hj]
  · refine Knot.Link.ext fun j t => ?_
    by_cases hj : j = i
    · subst hj
      rw [h1, hK']
    · rw [h1j j hj, hKj' j hj]

/-- **Change of size of a kink.**  Let `K` be a link in `ℝ³` without vertical tangents, and `l` a
parameter of its `i`-th component with the data of a chart as in `exists_kink_link`.  Then the
links obtained by inserting at `l` kinks of two sizes that the chart allows are joined by an
isotopy without vertical tangents: the size runs from one to the other. -/
theorem cuspFreeIsotopic_kinked_of_size
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n)
    {l r₀ ρ M ε ε' h μ : ℝ} (hr₀ : r₀ ≤ Real.pi / 2)
    (hchart : ∀ x ∈ Set.Icc (l - r₀) (l + r₀), 0 < horizInner (deriv (K i) x) (deriv (K i) l))
    (hM : ∀ x ∈ Set.Icc (l - r₀) (l + r₀), ‖deriv (K i) x‖ ≤ M)
    (hfar : ∀ j t, (j ≠ i ∨ ∀ m : ℤ, r₀ ≤ |t - l - m * (2 * Real.pi)|) →
      ρ < dist (K j t) (K i l))
    (hε' : 0 < ε') (hle : ε' ≤ ε) (hε₁ : 8 * ε ≤ r₀)
    (hε₂ : (8 * M + |h| * M + 2 * |μ|) * ε ≤ ρ) (hh : h ≠ 0) (hμ : μ ≠ 0)
    (hK : ∀ j t, vertProj (deriv (K j) t) ≠ 0)
    {K₁ K₂ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h₁ : ∀ t, K₁ i t = kinkedCurve (K i) l ε h μ t) (h₁' : ∀ j, j ≠ i → ∀ t, K₁ j t = K j t)
    (h₂ : ∀ t, K₂ i t = kinkedCurve (K i) l ε' h μ t) (h₂' : ∀ j, j ≠ i → ∀ t, K₂ j t = K j t) :
    CuspFreeIsotopic K₁ K₂ := by
  set σ : ℝ → ℝ := Real.smoothTransition with hσ
  have hσs : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff
  have hσ0 : σ 0 = 0 := Real.smoothTransition.zero
  have hσ1 : σ 1 = 1 := Real.smoothTransition.one
  have hσm : ∀ u, 0 ≤ σ u ∧ σ u ≤ 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hr₀0 : 0 < r₀ := by linarith
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM l ⟨by linarith, by linarith⟩)
  have hC0 : 0 ≤ 8 * M + |h| * M + 2 * |μ| := by positivity
  set e : ℝ → ℝ := fun u => (1 - σ u) * ε + σ u * ε' with he
  have hes : ContDiff ℝ ∞ e :=
    ((contDiff_const.sub hσs).mul contDiff_const).add (hσs.mul contDiff_const)
  have hel : ∀ u, ε' ≤ e u := fun u => by
    have h1 : e u = ε' + (1 - σ u) * (ε - ε') := by simp only [he]; ring
    rw [h1]
    nlinarith [mul_nonneg (sub_nonneg.2 (hσm u).2) (sub_nonneg.2 hle)]
  have heu : ∀ u, e u ≤ ε := fun u => by
    have h1 : e u = ε - σ u * (ε - ε') := by simp only [he]; ring
    rw [h1]
    nlinarith [mul_nonneg (hσm u).1 (sub_nonneg.2 hle)]
  have hepos : ∀ u, 0 < e u := fun u => hε'.trans_le (hel u)
  have hex : ∀ u, ∃ K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
      (∀ t, K' i t = kinkedCurve (K i) l (e u) h μ t) ∧ (∀ j, j ≠ i → ∀ t, K' j t = K j t) ∧
      ((∀ j t, vertProj (deriv (K j) t) ≠ 0) → ∀ j t, vertProj (deriv (K' j) t) ≠ 0) :=
    fun u => exists_kink_link K i hr₀ hchart hM hfar (hepos u) (by linarith [heu u])
      ((mul_le_mul_of_nonneg_left (heu u) hC0).trans hε₂) hh hμ
  choose Ψ hΨi hΨj hΨc using hex
  refine ⟨Ψ, fun j => ?_, ?_, ?_, fun u _ => hΨc u hK⟩
  · by_cases hj : j = i
    · subst hj
      have h1 := contDiff_kinkedCurve_family (Γ := fun _ t => K j t)
        ((K.contDiff j).comp contDiff_snd) (l := fun _ => l) (e := e) contDiff_const hes
        (fun u => (hepos u).ne') h μ
      have h2 : (fun p : ℝ × ℝ => Ψ p.1 j p.2) = fun p : ℝ × ℝ =>
          kinkedCurve (K j) l (e p.1) h μ p.2 := funext fun p => hΨi p.1 p.2
      rw [h2]
      exact h1
    · have h2 : (fun p : ℝ × ℝ => Ψ p.1 j p.2) = fun p : ℝ × ℝ => K j p.2 :=
        funext fun p => hΨj p.1 j hj p.2
      rw [h2]
      exact (K.contDiff j).comp contDiff_snd
  · refine Knot.Link.ext fun j t => ?_
    by_cases hj : j = i
    · subst hj
      rw [hΨi, h₁]
      simp [he, hσ0]
    · rw [hΨj 0 j hj, h₁' j hj]
  · refine Knot.Link.ext fun j t => ?_
    by_cases hj : j = i
    · subst hj
      rw [hΨi, h₂]
      simp [he, hσ1]
    · rw [hΨj 1 j hj, h₂' j hj]

/-- **Kinks carried along an isotopy, at any places and of any sizes.**  Let `K₁` and `K₂` be two
links joined by an isotopy without vertical tangents.  The link `K₁` with a kink inserted at a
parameter `l₁` and the link `K₂` with a kink of the same shape inserted at any parameter `l₂` of
the same component, of any two sizes that the charts allow, are joined by an isotopy without
vertical tangents: the first kink is shrunk, it is carried along the isotopy while it slides
along the component, and it is blown up to the size of the second. -/
theorem CuspFreeIsotopic.kinked
    {K₁ K₂ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hK : CuspFreeIsotopic K₁ K₂) (i : Fin n) {l₁ l₂ ε₁ ε₂ h μ : ℝ}
    (hh : h ≠ 0) (hμ : μ ≠ 0) (hs₁ : IsKinkSize K₁ i l₁ ε₁ h μ) (hs₂ : IsKinkSize K₂ i l₂ ε₂ h μ)
    {K₁' K₂' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h₁ : ∀ t, K₁' i t = kinkedCurve (K₁ i) l₁ ε₁ h μ t) (h₁' : ∀ j, j ≠ i → ∀ t, K₁' j t = K₁ j t)
    (h₂ : ∀ t, K₂' i t = kinkedCurve (K₂ i) l₂ ε₂ h μ t)
    (h₂' : ∀ j, j ≠ i → ∀ t, K₂' j t = K₂ j t) : CuspFreeIsotopic K₁' K₂' := by
  obtain ⟨r₁, ρ₁, M₁, hr₁, hc₁, hM₁, hf₁, hε₁, he₁, hb₁⟩ := hs₁
  obtain ⟨r₂, ρ₂, M₂, hr₂, hc₂, hM₂, hf₂, hε₂, he₂, hb₂⟩ := hs₂
  have hf₁' : ∀ j t, (j ≠ i ∨ ∀ m : ℤ, r₁ ≤ |t - l₁ - m * (2 * Real.pi)|) →
      ρ₁ < dist (K₁ j t) (K₁ i l₁) := fun j t hjt =>
    (hf₁ j t hjt).trans_le (dist_vertProj_le _ _)
  have hf₂' : ∀ j t, (j ≠ i ∨ ∀ m : ℤ, r₂ ≤ |t - l₂ - m * (2 * Real.pi)|) →
      ρ₂ < dist (K₂ j t) (K₂ i l₂) := fun j t hjt =>
    (hf₂ j t hjt).trans_le (dist_vertProj_le _ _)
  obtain ⟨Φ, hΦ, rfl, rfl, hΦc⟩ := hK
  have hl : ContDiff ℝ ∞ fun u : ℝ => l₁ + u * (l₂ - l₁) :=
    contDiff_const.add (contDiff_id.mul contDiff_const)
  obtain ⟨ε₀, hε₀, hcarry⟩ := exists_cuspFreeIsotopic_kinked Φ hΦ i hl hΦc hh hμ
  set δ := min ε₀ (min ε₁ ε₂) with hδ
  have hδ0 : 0 < δ := lt_min hε₀ (lt_min hε₁ hε₂)
  have hδ₁ : δ ≤ ε₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hδ₂ : δ ≤ ε₂ := (min_le_right _ _).trans (min_le_right _ _)
  have hM₁0 : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ l₁ ⟨by linarith, by linarith⟩)
  have hM₂0 : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ l₂ ⟨by linarith, by linarith⟩)
  have hC₁ : 0 ≤ 8 * M₁ + |h| * M₁ + 2 * |μ| := by positivity
  have hC₂ : 0 ≤ 8 * M₂ + |h| * M₂ + 2 * |μ| := by positivity
  obtain ⟨J₁, hJ₁, hJ₁', -⟩ := exists_kink_link (Φ 0) i hr₁ hc₁ hM₁ hf₁' hδ0 (by linarith)
    ((mul_le_mul_of_nonneg_left hδ₁ hC₁).trans hb₁) hh hμ
  obtain ⟨J₂, hJ₂, hJ₂', -⟩ := exists_kink_link (Φ 1) i hr₂ hc₂ hM₂ hf₂' hδ0 (by linarith)
    ((mul_le_mul_of_nonneg_left hδ₂ hC₂).trans hb₂) hh hμ
  have hA : CuspFreeIsotopic K₁' J₁ :=
    cuspFreeIsotopic_kinked_of_size (Φ 0) i hr₁ hc₁ hM₁ hf₁' hδ0 hδ₁ he₁ hb₁ hh hμ
      (hΦc 0 ⟨le_rfl, zero_le_one⟩) h₁ h₁' hJ₁ hJ₁'
  have hC : CuspFreeIsotopic K₂' J₂ :=
    cuspFreeIsotopic_kinked_of_size (Φ 1) i hr₂ hc₂ hM₂ hf₂' hδ0 hδ₂ he₂ hb₂ hh hμ
      (hΦc 1 ⟨zero_le_one, le_rfl⟩) h₂ h₂' hJ₂ hJ₂'
  have hB : CuspFreeIsotopic J₁ J₂ := by
    refine hcarry δ hδ0 (min_le_left _ _) J₁ J₂ ?_ hJ₁' ?_ hJ₂'
    · intro t
      rw [hJ₁]
      simp
    · intro t
      rw [hJ₂]
      simp
  exact (hA.trans hB).trans hC.symm

namespace PlaneDiagram

/-- A link over a plane diagram that is plane isotopic to a second diagram is joined to every link
over the second diagram by an isotopy without vertical tangents. -/
theorem NumberedIsotopic.cuspFreeIsotopic {D E : PlaneDiagram n} (hDE : D.NumberedIsotopic E)
    {K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hK : D.IsProjectionOf K) (hK' : E.IsProjectionOf K') : CuspFreeIsotopic K K' := by
  obtain ⟨F, hF, hF0, hF1, hFc⟩ := hDE.exists_family_noCusp hK
  exact CuspFreeIsotopic.trans ⟨F, hF, hF0, rfl, hFc⟩ (hF1.cuspFreeIsotopic hK')

/-- **A kink is well defined up to the framed moves, along plane isotopies.**  If the diagram `D`
is plane isotopic to `E`, then every diagram obtained from `D` by adding a kink of a given
oriented form is equivalent, under the moves of the framed Reidemeister theorem, to every diagram
obtained from `E` by adding a kink of the same form. -/
theorem Curled.framedReidemeisterEquivalent_of_numberedIsotopic {τ : Bool × Bool}
    {D E D' E' : PlaneDiagram 1} (hD : Curled τ D D') (hE : Curled τ E E')
    (hDE : D.NumberedIsotopic E) : D'.FramedReidemeisterEquivalent E' := by
  obtain ⟨K₁, K₁', l₁, ε₁, hK₁, hK₁', hs₁, h₁⟩ := hD
  obtain ⟨K₂, K₂', l₂, ε₂, hK₂, hK₂', hs₂, h₂⟩ := hE
  have hh : (if τ.1 then (1 : ℝ) else -1) ≠ 0 := by split_ifs <;> norm_num
  have hμ : (if τ.2 then (-1 : ℝ) else 1) ≠ 0 := by split_ifs <;> norm_num
  have hne : ∀ j : Fin 1, j ≠ 0 → False := fun j hj => hj (Subsingleton.elim j 0)
  exact ((hDE.cuspFreeIsotopic hK₁ hK₂).kinked 0 hh hμ hs₁ hs₂ h₁ (fun j hj => (hne j hj).elim) h₂
    (fun j hj => (hne j hj).elim)).framedReidemeisterEquivalent hK₁' hK₂'

/-- **A kink is well defined up to the framed moves.**  Any two diagrams obtained from one diagram
by adding a kink of a given oriented form, at any two places and of any two sizes, are equivalent
under the moves of the framed Reidemeister theorem: the kink slides along the knot. -/
theorem Curled.framedReidemeisterEquivalent {τ : Bool × Bool} {D D' D'' : PlaneDiagram 1}
    (h : Curled τ D D') (h' : Curled τ D D'') : D'.FramedReidemeisterEquivalent D'' := by
  obtain ⟨K₁, K₁', l₁, ε₁, hK₁, hK₁', hs₁, h₁⟩ := h
  obtain ⟨K₂, K₂', l₂, ε₂, hK₂, hK₂', hs₂, h₂⟩ := h'
  have hh : (if τ.1 then (1 : ℝ) else -1) ≠ 0 := by split_ifs <;> norm_num
  have hμ : (if τ.2 then (-1 : ℝ) else 1) ≠ 0 := by split_ifs <;> norm_num
  have hne : ∀ j : Fin 1, j ≠ 0 → False := fun j hj => hj (Subsingleton.elim j 0)
  exact ((hK₁.cuspFreeIsotopic hK₂).kinked 0 hh hμ hs₁ hs₂ h₁ (fun j hj => (hne j hj).elim) h₂
    (fun j hj => (hne j hj).elim)).framedReidemeisterEquivalent hK₁' hK₂'

end PlaneDiagram

end Diagram
