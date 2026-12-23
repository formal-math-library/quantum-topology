/-
Plane isotopic diagrams are diagrams of the same links.
-/
import Canon.Diagram.Projection
import Canon.Diagram.PlaneIsotopy
import Canon.Lemmas.Knot.Reparam
import Canon.Lemmas.Analysis.EuclideanDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Plane isotopy does not change the link of a diagram

An ambient isotopy `ψ` of the plane acts on `ℝ³` by `(x, y, z) ↦ (ψ (x, y), z)`.  Applying it to a
link whose vertical projection is the diagram `D` gives an isotopy of links that ends at a link
whose vertical projection is the image of `D`.  Together with the invariance of the isotopy class
under changes of parameter of the circles this shows that two diagrams of which an isotopy of the
plane carries one onto the other curve by curve (`Diagram.PlaneDiagram.NumberedIsotopic`) are
diagrams of the same links.

## Main results

* `Diagram.PlaneDiagram.NumberedIsotopic.isDiagramOf`: if an isotopy of the plane carries `D` onto
  `D'` curve by curve and `D` is a diagram of the link `L`, then `D'` is a diagram of `L`.
-/

open scoped Manifold ContDiff

namespace Diagram

variable {n : ℕ}

/-- The map of `ℝ³` that applies a map `g` of the plane to the first two coordinates and keeps the
third coordinate. -/
noncomputable def liftPlane (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[g (vertProj p) 0, g (vertProj p) 1, p 2]

theorem vertProj_liftPlane (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 3)) : vertProj (liftPlane g p) = g (vertProj p) := by
  ext k
  fin_cases k <;> simp [vertProj, liftPlane]

theorem liftPlane_apply_two (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 3)) : liftPlane g p 2 = p 2 := by
  simp [liftPlane]

/-- A point of `ℝ³` is determined by its vertical projection and its height. -/
theorem eq_of_vertProj_eq_of_height_eq {p q : EuclideanSpace ℝ (Fin 3)}
    (h : vertProj p = vertProj q) (h2 : p 2 = q 2) : p = q := by
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
  simp only [vertProj] at h0 h1
  ext k
  fin_cases k
  · simpa using h0
  · simpa using h1
  · simpa using h2

theorem liftPlane_id (p : EuclideanSpace ℝ (Fin 3)) : liftPlane id p = p :=
  eq_of_vertProj_eq_of_height_eq (vertProj_liftPlane id p) (liftPlane_apply_two id p)

/-- The vertical projection is smooth. -/
theorem contDiff_vertProj : ContDiff ℝ ∞ vertProj := by
  rw [contDiff_euclidean]
  intro k
  fin_cases k
  · simpa [vertProj] using (contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (i := (0 : Fin 3)))
  · simpa [vertProj] using (contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (i := (1 : Fin 3)))

/-- A map from the product of the line and the plane to a normed space that is smooth for the
product manifold structure is smooth in the usual sense. -/
theorem contDiff_of_contMDiff_line_prod_plane {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × EuclideanSpace ℝ (Fin 2) → F}
    (h : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) 𝓘(ℝ, F) ∞ f) :
    ContDiff ℝ ∞ f := by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
  exact contMDiff_iff_contDiff.1 h

/-- The lift to `ℝ³` of a smooth family of maps of the plane, applied to a smooth curve, is jointly
smooth in the parameter of the family and the parameter of the curve. -/
theorem contDiff_liftPlane_family
    {ψ : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hψ : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 2) => ψ p.1 p.2)
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : ContDiff ℝ ∞ γ) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => liftPlane (ψ p.1) (γ p.2) := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => ψ p.1 (vertProj (γ p.2)) :=
    hψ.comp (contDiff_fst.prodMk (contDiff_vertProj.comp (hγ.comp contDiff_snd)))
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => γ p.2 := hγ.comp contDiff_snd
  rw [contDiff_euclidean]
  intro k
  fin_cases k
  · simpa [liftPlane] using (contDiff_euclidean.1 h1) 0
  · simpa [liftPlane] using (contDiff_euclidean.1 h1) 1
  · simpa [liftPlane] using (contDiff_euclidean.1 h2) 2

/-- The lift to `ℝ³` of a smooth map of the plane with injective differentials carries a curve with
non-zero velocity to a curve with non-zero velocity. -/
theorem deriv_liftPlane_comp_ne_zero
    {g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hg : ContDiff ℝ ∞ g)
    (hinj : ∀ x, Function.Injective (fderiv ℝ g x))
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : ContDiff ℝ ∞ γ) (t : ℝ) (h : deriv γ t ≠ 0) :
    deriv (fun s => liftPlane g (γ s)) t ≠ 0 := by
  intro h0
  apply h
  have hγd : DifferentiableAt ℝ γ t := hγ.differentiable (by simp) t
  have hpd : DifferentiableAt ℝ (fun s => vertProj (γ s)) t :=
    (contDiff_vertProj.comp hγ).differentiable (by simp) t
  have hgd : DifferentiableAt ℝ g (vertProj (γ t)) := hg.differentiable (by simp) _
  have hcomp : ContDiff ℝ ∞ fun s => liftPlane g (γ s) := by
    have := contDiff_liftPlane_family (ψ := fun _ => g) (hg.comp contDiff_snd) hγ
    exact this.comp (contDiff_const (c := (0 : ℝ)).prodMk contDiff_id)
  have hcd : DifferentiableAt ℝ (fun s => liftPlane g (γ s)) t := hcomp.differentiable (by simp) t
  -- the plane part of the velocity vanishes
  have hplane : deriv (fun s => g (vertProj (γ s))) t = 0 := by
    have hd : DifferentiableAt ℝ (fun s => g (vertProj (γ s))) t := hgd.comp t hpd
    ext k
    rw [deriv_euclidean_apply hd]
    fin_cases k
    · have e := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h0
      simp only [PiLp.zero_apply] at e
      rw [deriv_euclidean_apply hcd] at e
      simpa [liftPlane] using e
    · have e := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h0
      simp only [PiLp.zero_apply] at e
      rw [deriv_euclidean_apply hcd] at e
      simpa [liftPlane] using e
  have hchain : deriv (fun s => g (vertProj (γ s))) t =
      fderiv ℝ g (vertProj (γ t)) (deriv (fun s => vertProj (γ s)) t) :=
    (hgd.hasFDerivAt.comp_hasDerivAt t hpd.hasDerivAt).deriv
  have hproj0 : deriv (fun s => vertProj (γ s)) t = 0 := by
    apply hinj (vertProj (γ t))
    rw [← hchain, hplane, map_zero]
  have e2 : deriv (fun s => γ s 2) t = 0 := by
    have e := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h0
    simp only [PiLp.zero_apply] at e
    rw [deriv_euclidean_apply hcd] at e
    simpa [liftPlane] using e
  ext k
  rw [deriv_euclidean_apply hγd]
  fin_cases k
  · have e := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hproj0
    simp only [PiLp.zero_apply] at e
    rw [deriv_euclidean_apply hpd] at e
    simpa [vertProj] using e
  · have e := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hproj0
    simp only [PiLp.zero_apply] at e
    rw [deriv_euclidean_apply hpd] at e
    simpa [vertProj] using e
  · simpa using e2

/-- The differential of a diffeomorphism of the plane is injective at every point. -/
theorem injective_fderiv_diffeomorph
    (Φ : EuclideanSpace ℝ (Fin 2) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯ EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    Function.Injective (fderiv ℝ Φ x) := by
  have h1 : DifferentiableAt ℝ Φ x := Φ.contDiff.differentiable (by simp) x
  have h2 : DifferentiableAt ℝ Φ.symm (Φ x) := Φ.symm.contDiff.differentiable (by simp) _
  have h3 : fderiv ℝ (Φ.symm ∘ Φ) x = (fderiv ℝ Φ.symm (Φ x)).comp (fderiv ℝ Φ x) :=
    fderiv_comp x h2 h1
  have h4 : (Φ.symm ∘ Φ) = id := funext fun y => Φ.symm_apply_apply y
  rw [h4, fderiv_id] at h3
  intro v w hvw
  have := congrArg (fun A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => A v) h3
  have hw := congrArg (fun A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => A w) h3
  simp only [ContinuousLinearMap.coe_id', id_eq, ContinuousLinearMap.coe_comp,
    Function.comp_apply] at this hw
  rw [this, hw, hvw]

namespace PlaneDiagram

/-- **Plane isotopy does not change the link of a diagram.**  If the plane diagram `D` is plane
isotopic to `D'` and `D` is a diagram of the link `L` in `ℝ³`, then `D'` is a diagram of `L`. -/
theorem NumberedIsotopic.isDiagramOf {D D' : PlaneDiagram n} (h : D.NumberedIsotopic D')
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hL : D.IsDiagramOf L) : D'.IsDiagramOf L := by
  obtain ⟨φ, hφ, ⟨-, -, ψ, hψ, hψ0, hψ1⟩, hover⟩ := h
  obtain ⟨L₀, hLL₀, hproj⟩ := hL
  have hper : ∀ i t, φ i (t + 2 * Real.pi) = φ i t + 2 * Real.pi := fun i => (hφ i).2.1
  have hpos : ∀ i t, 0 < deriv (φ i) t := fun i => (hφ i).2.2
  set M := L₀.reparam φ (fun i => (hφ i).1) hpos hper with hMdef
  have hM : L₀.IsotopicB M := Knot.Link.isotopic_reparam L₀ φ _ hpos hper
  have hψc : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 2) => ψ p.1 p.2 :=
    contDiff_of_contMDiff_line_prod_plane hψ
  have hjoint : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => liftPlane (ψ p.1) (M i p.2) := fun i =>
    contDiff_liftPlane_family (ψ := fun u => ⇑(ψ u)) hψc (M.contDiff i)
  have hcurve : ∀ u i, ContDiff ℝ ∞ fun t => liftPlane (ψ u) (M i t) := fun u i =>
    (hjoint i).comp (contDiff_const (c := u).prodMk contDiff_id)
  let F : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n := fun u =>
    Knot.Link.ofContDiff (fun i t => liftPlane (ψ u) (M i t)) (hcurve u)
      (fun i t => by
        show liftPlane (ψ u) (M i (t + 2 * Real.pi)) = liftPlane (ψ u) (M i t)
        rw [M.periodic i t])
      (fun i t => deriv_liftPlane_comp_ne_zero (ψ u).contDiff (injective_fderiv_diffeomorph (ψ u))
        (M.contDiff i) t (M.deriv_ne_zero i t))
      (fun i j s t heq => by
        apply M.injective
        apply eq_of_vertProj_eq_of_height_eq
        · have hv := congrArg vertProj heq
          rw [vertProj_liftPlane, vertProj_liftPlane] at hv
          exact (ψ u).injective hv
        · have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) heq
          simp only [liftPlane_apply_two] at h2
          exact h2)
  have hF0 : F 0 = M := by
    refine Knot.Link.ext fun i t => ?_
    show liftPlane (ψ 0) (M i t) = M i t
    rw [hψ0]
    exact liftPlane_id _
  have hFiso : M.IsotopicB (F 1) :=
    ⟨F, fun i => by
      have h := (hjoint i).contMDiff
      rwa [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h, hF0, rfl⟩
  have hF1 : ∀ i t, F 1 i t = liftPlane (ψ 1) (L₀ i (φ i t)) := fun i t => rfl
  have hD' : ∀ i t, D' i t = ψ 1 (D i (φ i t)) := fun i t => (congrFun hψ1 (i, t)).symm
  refine ⟨F 1, hLL₀.trans (hM.trans hFiso), ?_, ?_⟩
  · intro i t
    rw [hF1, vertProj_liftPlane, ← hproj.1, hD']
  · intro i j s t hst hne
    rw [hF1, hF1, liftPlane_apply_two, liftPlane_apply_two, hover]
    have hD : D i (φ i s) = D j (φ j t) := by
      have h1 := hst
      rw [hD', hD'] at h1
      exact (ψ 1).injective h1
    refine hproj.2 i j (φ i s) (φ j t) hD ?_
    rintro ⟨rfl, k, hk⟩
    apply hne
    refine ⟨rfl, k, ?_⟩
    have hmono : StrictMono (φ i) := strictMono_of_deriv_pos (hpos i)
    have hs : φ i s = φ i (t + k * (2 * Real.pi)) := by
      rw [Knot.Link.add_int_mul_two_pi_of_add_two_pi (hper i)]
      exact le_antisymm (sub_le_iff_le_add'.1 hk.le) (le_sub_iff_add_le'.1 hk.ge)
    have := hmono.injective hs
    exact sub_eq_iff_eq_add'.2 this

end PlaneDiagram

end Diagram
