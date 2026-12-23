/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Diagram.SphereIsotopy
import Canon.Lemmas.Diagram.MeetsConnected
import Canon.Lemmas.Diagram.PlaneExamples
import Canon.Lemmas.Diagram.PresentsErase
import Canon.Lemmas.Diagram.PresentsNatural
import Canon.Lemmas.Knot.LinearIsotopy
import Canon.Lemmas.Knot.SmoothIsotopyExtension
import Canon.Lemmas.Manifold.SphereIsometry

/-!
# Isotopy of diagrams on the 2-sphere

An isotopy of the sphere keeps the orientation, also where it is read in the plane through the
stereographic chart, although in between it may sweep over the pole.  Hence it keeps the code of a
diagram.  An isotopy of the plane is cut off outside a large disc and extended over the pole.

## Main results

* `Diagram.PlaneDiagram.SphereIsotopic.refl`, `symm`, `trans`.
* `Diagram.PlaneDiagram.exists_sphereIsotopic_of_family`: an isotopy of the sphere whose end keeps
  the diagram off the pole gives a sphere isotopic diagram.
* `Diagram.PlaneDiagram.PlaneIsotopic.sphereIsotopic`: plane isotopy is sphere isotopy.
* `Diagram.PlaneDiagram.SphereIsotopic.presents`,
  `Diagram.PlaneDiagram.SphereIsotopic.crossingNumber_eq`: sphere isotopy keeps codes and the
  number of crossings.
* `Diagram.PlaneDiagram.exists_sphereIsotopic_inversion`: the half turn of the sphere about a
  point off the diagram.
-/

open scoped Manifold ContDiff Topology
open Metric Set

noncomputable section

namespace Diagram

/-! ### The stereographic chart -/

/-- The stereographic projection from the pole `(0, 0, 1)`, as a map of space. -/
def twoSphereProj (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[p 0 / (1 - p 2), p 1 / (1 - p 2)]

/-- The coordinates of the point of the sphere over a point of the plane. -/
theorem coe_toTwoSphere (x : EuclideanSpace ℝ (Fin 2)) :
    (toTwoSphere x : EuclideanSpace ℝ (Fin 3)) =
      (x 0 ^ 2 + x 1 ^ 2 + 1)⁻¹ • twoSphereVec x := by
  have h : ‖twoSphereVec x‖ = x 0 ^ 2 + x 1 ^ 2 + 1 := by
    rw [← pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp [twoSphereVec]
    ring
  rw [← h]
  rfl

/-- The point over a point of the plane is below the pole. -/
theorem toTwoSphere_two_ne_one (x : EuclideanSpace ℝ (Fin 2)) :
    (toTwoSphere x : EuclideanSpace ℝ (Fin 3)) 2 ≠ 1 := by
  have h0 : x 0 ^ 2 + x 1 ^ 2 + 1 ≠ 0 := by positivity
  rw [coe_toTwoSphere]
  simp [twoSphereVec, inv_mul_eq_div, div_eq_iff h0]
  linarith

/-- The projection undoes the inclusion of the plane. -/
theorem twoSphereProj_toTwoSphere (x : EuclideanSpace ℝ (Fin 2)) :
    twoSphereProj (toTwoSphere x) = x := by
  have h0 : x 0 ^ 2 + x 1 ^ 2 + 1 ≠ 0 := by positivity
  have h2 : 1 - (x 0 ^ 2 + x 1 ^ 2 + 1)⁻¹ * (x 0 ^ 2 + x 1 ^ 2 - 1) =
      2 / (x 0 ^ 2 + x 1 ^ 2 + 1) := by
    field_simp
    ring
  rw [coe_toTwoSphere]
  ext i
  fin_cases i <;> simp [twoSphereProj, twoSphereVec, h2] <;> field_simp

/-- Every point of the sphere below the pole lies over its projection. -/
theorem toTwoSphere_twoSphereProj (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hp : (p : EuclideanSpace ℝ (Fin 3)) 2 ≠ 1) :
    toTwoSphere (twoSphereProj p) = p := by
  set a := (p : EuclideanSpace ℝ (Fin 3)) 0 with ha
  set b := (p : EuclideanSpace ℝ (Fin 3)) 1 with hb
  set c := (p : EuclideanSpace ℝ (Fin 3)) 2 with hc
  have h1 : 1 - c ≠ 0 := sub_ne_zero.2 hp.symm
  have hn : a ^ 2 + b ^ 2 + c ^ 2 = 1 := by
    have h := norm_eq_of_mem_sphere p
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_three] at h
    exact h
  have e : (a / (1 - c)) ^ 2 + (b / (1 - c)) ^ 2 + 1 = 2 / (1 - c) := by
    field_simp
    linear_combination hn
  have e' : (a / (1 - c)) ^ 2 + (b / (1 - c)) ^ 2 - 1 = 2 * c / (1 - c) := by
    field_simp
    linear_combination hn
  refine Subtype.ext ?_
  rw [coe_toTwoSphere]
  ext i
  fin_cases i <;> simp [twoSphereProj, twoSphereVec, ← ha, ← hb, ← hc, e, e'] <;> field_simp

/-- The inclusion of the plane in space as the sphere without the pole is smooth. -/
theorem contDiff_coe_toTwoSphere :
    ContDiff ℝ ∞ fun x => (toTwoSphere x : EuclideanSpace ℝ (Fin 3)) := by
  have hi : ∀ i : Fin 2, ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 2) => x i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hr : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 2) => x 0 ^ 2 + x 1 ^ 2 :=
    ((hi 0).pow 2).add ((hi 1).pow 2)
  simp_rw [coe_toTwoSphere]
  refine ((hr.add contDiff_const).inv fun x => by positivity).smul
    (contDiff_euclidean.2 fun i => ?_)
  fin_cases i
  · exact contDiff_const.mul (hi 0)
  · exact contDiff_const.mul (hi 1)
  · exact hr.sub contDiff_const

/-- The inclusion of the plane in the sphere is smooth. -/
theorem contMDiff_toTwoSphere :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2) ∞ toTwoSphere := by
  have := Manifold.fact_finrank_euclideanSpace_succ 2
  exact ContMDiff.codRestrict_sphere contDiff_coe_toTwoSphere.contMDiff fun x => (toTwoSphere x).2

/-- The stereographic projection is smooth below the pole. -/
theorem contDiffAt_twoSphereProj {p : EuclideanSpace ℝ (Fin 3)} (hp : p 2 ≠ 1) :
    ContDiffAt ℝ ∞ twoSphereProj p := by
  have hi : ∀ i : Fin 3, ContDiffAt ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) => x i) p := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt
  refine contDiffAt_euclidean.2 fun i => ?_
  fin_cases i
  · exact (hi 0).div (contDiffAt_const.sub (hi 2)) (sub_ne_zero.2 hp.symm)
  · exact (hi 1).div (contDiffAt_const.sub (hi 2)) (sub_ne_zero.2 hp.symm)

/-- The points of the sphere below the pole form an open set. -/
theorem isOpen_twoSphere_two_ne_one :
    IsOpen {p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | (p : EuclideanSpace ℝ (Fin 3)) 2 ≠ 1} :=
  isOpen_ne_fun ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_subtype_val)
    continuous_const

/-! ### Orientation -/

/-- The triple product of three vectors of space. -/
def tripleProd (a b c : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  a 0 * (b 1 * c 2 - b 2 * c 1) - a 1 * (b 0 * c 2 - b 2 * c 0) + a 2 * (b 0 * c 1 - b 1 * c 0)

/-- Composing with a linear map of the plane multiplies the triple product by its determinant. -/
theorem tripleProd_comp (a : EuclideanSpace ℝ (Fin 3))
    (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (u v : EuclideanSpace ℝ (Fin 2)) :
    tripleProd a (L u) (L v) = planeDet u v *
      tripleProd a (L (EuclideanSpace.single 0 1)) (L (EuclideanSpace.single 1 1)) := by
  have hu : ∀ w : EuclideanSpace ℝ (Fin 2), L w =
      w 0 • L (EuclideanSpace.single 0 1) + w 1 • L (EuclideanSpace.single 1 1) := fun w => by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    ext i
    fin_cases i <;> simp
  rw [hu u, hu v]
  simp only [tripleProd, planeDet, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- A smooth map of the plane to the unit sphere whose derivative is injective at a point has
nonzero triple product there with its value. -/
theorem tripleProd_fderiv_ne_zero {G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    (hG : ∀ y, ‖G y‖ = 1) {x : EuclideanSpace ℝ (Fin 2)} (hd : DifferentiableAt ℝ G x)
    (hinj : Function.Injective (fderiv ℝ G x)) :
    tripleProd (G x) (fderiv ℝ G x (EuclideanSpace.single 0 1))
      (fderiv ℝ G x (EuclideanSpace.single 1 1)) ≠ 0 := by
  set L := fderiv ℝ G x with hL
  have horth : ∀ v, inner ℝ (G x) (L v) = 0 := fun v => by
    have h1 := (hd.hasFDerivAt.inner ℝ hd.hasFDerivAt)
    have h2 : (fun y => inner ℝ (G y) (G y)) = fun _ => (1 : ℝ) := funext fun y => by
      rw [real_inner_self_eq_norm_sq, hG, one_pow]
    rw [h2] at h1
    have h3 := congrArg (fun T : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ => T v)
      (h1.unique (hasFDerivAt_const (1 : ℝ) x))
    simp [real_inner_comm (G x) (L v), ← hL] at h3
    linarith
  intro h0
  have hdet : Matrix.det (Matrix.of fun i j : Fin 3 => ![G x, L (EuclideanSpace.single 0 1),
      L (EuclideanSpace.single 1 1)] i j) = 0 := by
    rw [Matrix.det_fin_three, ← h0]
    simp [tripleProd]
    ring
  obtain ⟨w, hw, hwv⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hdet
  have hsum : w 0 • G x + w 1 • L (EuclideanSpace.single 0 1) +
      w 2 • L (EuclideanSpace.single 1 1) = 0 := by
    ext j
    have := congrFun hwv j
    simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_three] using this
  have hw0 : w 0 = 0 := by
    have h := congrArg (fun y => inner ℝ (G x) y) hsum
    simpa [inner_add_right, inner_smul_right, horth, real_inner_self_eq_norm_sq, hG] using h
  rw [hw0, zero_smul, zero_add, ← map_smul, ← map_smul, ← map_add] at hsum
  have hz := hinj (hsum.trans (map_zero L).symm)
  refine hw (funext fun i => ?_)
  fin_cases i
  · exact hw0
  · simpa using congrArg (fun y : EuclideanSpace ℝ (Fin 2) => y 0) hz
  · simpa using congrArg (fun y : EuclideanSpace ℝ (Fin 2) => y 1) hz

/-- The triple product of a smooth family of maps of the plane to the unit sphere with injective
derivatives has one sign. -/
theorem tripleProd_fderiv_pos {G : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    (hG : ContDiff ℝ ∞ G) (hnorm : ∀ q, ‖G q‖ = 1)
    (hinj : ∀ s y, Function.Injective (fderiv ℝ (fun z => G (s, z)) y))
    (q q' : ℝ × EuclideanSpace ℝ (Fin 2))
    (h : 0 < tripleProd (G q) (fderiv ℝ (fun z => G (q.1, z)) q.2 (EuclideanSpace.single 0 1))
      (fderiv ℝ (fun z => G (q.1, z)) q.2 (EuclideanSpace.single 1 1))) :
    0 < tripleProd (G q') (fderiv ℝ (fun z => G (q'.1, z)) q'.2 (EuclideanSpace.single 0 1))
      (fderiv ℝ (fun z => G (q'.1, z)) q'.2 (EuclideanSpace.single 1 1)) := by
  set J := fun r : ℝ × EuclideanSpace ℝ (Fin 2) => tripleProd (G r)
    (fderiv ℝ (fun z => G (r.1, z)) r.2 (EuclideanSpace.single 0 1))
    (fderiv ℝ (fun z => G (r.1, z)) r.2 (EuclideanSpace.single 1 1)) with hJ
  have hne : ∀ r, J r ≠ 0 := fun r => by
    refine tripleProd_fderiv_ne_zero (G := fun z => G (r.1, z)) (fun z => hnorm _) ?_
      (hinj r.1 r.2)
    exact (hG.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) r.2
  have hd : ∀ w, Continuous fun r : ℝ × EuclideanSpace ℝ (Fin 2) =>
      fderiv ℝ (fun z => G (r.1, z)) r.2 w := fun w => by
    simp_rw [SmoothPerturbation.fderiv_comp_prodMk hG]
    exact ((hG.continuous_fderiv (by simp)).clm_comp continuous_const).clm_apply continuous_const
  have hcont : Continuous J := by
    have hi : ∀ {f : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}, Continuous f →
        ∀ i : Fin 3, Continuous fun r => f r i := fun hf i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hf
    simp only [hJ, tripleProd]
    exact (((hi hG.continuous 0).mul (((hi (hd _) 1).mul (hi (hd _) 2)).sub
      ((hi (hd _) 2).mul (hi (hd _) 1)))).sub ((hi hG.continuous 1).mul
      (((hi (hd _) 0).mul (hi (hd _) 2)).sub ((hi (hd _) 2).mul (hi (hd _) 0))))).add
      ((hi hG.continuous 2).mul (((hi (hd _) 0).mul (hi (hd _) 1)).sub
        ((hi (hd _) 1).mul (hi (hd _) 0))))
  by_contra hq'
  obtain ⟨r, hr⟩ := intermediate_value_univ q' q hcont ⟨le_of_not_gt hq', h.le⟩
  exact hne r hr

section Family

variable {ψ : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₘ⟮𝓡 2, 𝓡 2⟯
    sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}

/-- A family of the sphere read on the plane, in space, is smooth. -/
theorem contDiff_coe_family_toTwoSphere
    (hψ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
      fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => ψ p.1 p.2) :
    ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 2) =>
      (ψ q.1 (toTwoSphere q.2) : EuclideanSpace ℝ (Fin 3)) := by
  have := Manifold.fact_finrank_euclideanSpace_succ 2
  have h : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin 2) =>
        (ψ q.1 (toTwoSphere q.2) : EuclideanSpace ℝ (Fin 3))) :=
    contMDiff_coe_sphere.comp
      (hψ.comp (contMDiff_fst.prodMk (contMDiff_toTwoSphere.comp contMDiff_snd)))
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
  exact contMDiff_iff_contDiff.1 h

/-- A diffeomorphism of the sphere read on the plane, in space, has injective derivatives. -/
theorem injective_fderiv_coe_toTwoSphere
    (φ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₘ⟮𝓡 2, 𝓡 2⟯
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (x : EuclideanSpace ℝ (Fin 2)) :
    Function.Injective
      (fderiv ℝ (fun y => (φ (toTwoSphere y) : EuclideanSpace ℝ (Fin 3))) x) := by
  have := Manifold.fact_finrank_euclideanSpace_succ 2
  set F := fun y : EuclideanSpace ℝ (Fin 2) => φ (toTwoSphere y) with hFdef
  set h := fun p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
    twoSphereProj (φ.symm p : EuclideanSpace ℝ (Fin 3)) with hhdef
  have hF : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2) F x :=
    ((φ.contMDiff.comp contMDiff_toTwoSphere) x).mdifferentiableAt (by simp)
  have hh : MDifferentiableAt (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) h (F x) := by
    refine ((contDiffAt_twoSphereProj ?_).contMDiffAt.comp (F x)
      ((contMDiff_coe_sphere.comp φ.symm.contMDiff) (F x))).mdifferentiableAt (by simp)
    simp [hFdef, toTwoSphere_two_ne_one]
  have hid : h ∘ F = id := funext fun y => by simp [hhdef, hFdef, twoSphereProj_toTwoSphere]
  have hcomp := mfderiv_comp x hh hF
  rw [hid, mfderiv_id] at hcomp
  have hcoe : MDifferentiableAt (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3)) (F x) :=
    (contMDiff_coe_sphere (m := ∞) (F x)).mdifferentiableAt (by simp)
  rw [← mfderiv_eq_fderiv,
    show (fun y => (φ (toTwoSphere y) : EuclideanSpace ℝ (Fin 3))) = Subtype.val ∘ F from rfl,
    mfderiv_comp x hcoe hF]
  refine (mfderiv_coe_sphere_injective (F x)).comp fun u v huv => ?_
  have := congrArg (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) h (F x)) huv
  have e : ∀ w, mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) h (F x)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2) F x w) = w := fun w =>
    (congrArg (fun T => T w) hcomp).symm
  exact (e u).symm.trans (this.trans (e v))

/-- **An isotopy of the sphere keeps the orientation of the plane.** Where the end of the isotopy
does not reach the pole, read in the chart it has positive Jacobian determinant. -/
theorem planeDet_fderiv_sphereFamily_pos
    (hψ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
      fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => ψ p.1 p.2)
    (hψ0 : ψ 0 = Diffeomorph.refl _ _ _) (u : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (hx : (ψ u (toTwoSphere x) : EuclideanSpace ℝ (Fin 3)) 2 ≠ 1) :
    0 < planeDet
      (fderiv ℝ (fun y => twoSphereProj (ψ u (toTwoSphere y))) x (EuclideanSpace.single 0 1))
      (fderiv ℝ (fun y => twoSphereProj (ψ u (toTwoSphere y))) x (EuclideanSpace.single 1 1)) := by
  obtain ⟨G, hGq⟩ : ∃ G : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3),
      ∀ q, G q = ψ q.1 (toTwoSphere q.2) := ⟨_, fun _ => rfl⟩
  have hG : ContDiff ℝ ∞ G := funext hGq ▸ contDiff_coe_family_toTwoSphere hψ
  have hsl : ∀ s, (fun z => G (s, z)) = fun z => (ψ s (toTwoSphere z) : EuclideanSpace ℝ (Fin 3)) :=
    fun s => funext fun z => hGq (s, z)
  have hnorm : ∀ q, ‖G q‖ = 1 := fun q => by rw [hGq]; exact norm_eq_of_mem_sphere _
  have hinj : ∀ s y, Function.Injective (fderiv ℝ (fun z => G (s, z)) y) := fun s y => by
    rw [hsl]
    exact injective_fderiv_coe_toTwoSphere (ψ s) y
  obtain ⟨g, hg⟩ : ∃ g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      g = fun y => twoSphereProj (ψ u (toTwoSphere y)) := ⟨_, rfl⟩
  rw [← hg]
  have hdiff : ∀ s y, DifferentiableAt ℝ (fun z => G (s, z)) y := fun s y =>
    (hG.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) y
  have hgd : DifferentiableAt ℝ g x := by
    have h := hdiff u x
    rw [hsl] at h
    rw [hg]
    exact DifferentiableAt.comp (g := twoSphereProj) x
      ((contDiffAt_twoSphereProj hx).differentiableAt (by simp)) h
  have hev : (fun z => G (u, z)) =ᶠ[𝓝 x] fun z => G (0, g z) := by
    have hop : IsOpen {z | G (u, z) 2 ≠ 1} := isOpen_ne_fun
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp
        (hG.continuous.comp (Continuous.prodMk_right u))) continuous_const
    filter_upwards [hop.mem_nhds (by rw [Set.mem_ofPred_eq, hGq]; exact hx)] with z hz
    rw [hGq] at hz
    rw [hGq, hGq, hg, hψ0, Diffeomorph.coe_refl, id_eq, toTwoSphere_twoSphereProj _ hz]
  have hd : fderiv ℝ (fun z => G (u, z)) x =
      (fderiv ℝ (fun z => G (0, z)) (g x)).comp (fderiv ℝ g x) := by
    rw [hev.fderiv_eq]
    exact fderiv_comp x (hdiff 0 (g x)) hgd
  have hA : tripleProd (G (u, x)) (fderiv ℝ (fun z => G (u, z)) x (EuclideanSpace.single 0 1))
        (fderiv ℝ (fun z => G (u, z)) x (EuclideanSpace.single 1 1)) =
      planeDet (fderiv ℝ g x (EuclideanSpace.single 0 1))
        (fderiv ℝ g x (EuclideanSpace.single 1 1)) *
      tripleProd (G (0, g x)) (fderiv ℝ (fun z => G (0, z)) (g x) (EuclideanSpace.single 0 1))
        (fderiv ℝ (fun z => G (0, z)) (g x) (EuclideanSpace.single 1 1)) := by
    simp only [hd, hev.eq_of_nhds, ContinuousLinearMap.comp_apply]
    exact tripleProd_comp _ _ _ _
  have h1 := tripleProd_fderiv_pos hG hnorm hinj (u, x) (0, g x)
  have h2 := tripleProd_fderiv_pos hG hnorm hinj (0, g x) (u, x)
  simp only [hA] at h1 h2
  have h3 : ∀ s y, tripleProd (G (s, y))
      (fderiv ℝ (fun z => G (s, z)) y (EuclideanSpace.single 0 1))
      (fderiv ℝ (fun z => G (s, z)) y (EuclideanSpace.single 1 1)) ≠ 0 := fun s y =>
    tripleProd_fderiv_ne_zero (G := fun z => G (s, z)) (fun z => hnorm _) (hdiff s y) (hinj s y)
  have h4 := h3 u x
  rw [hA] at h4
  rcases (h3 0 (g x)).lt_or_gt with h | h
  · by_contra hle
    exact not_lt_of_gt h (h1 (mul_pos_of_neg_of_neg
      ((left_ne_zero_of_mul h4).lt_of_le (le_of_not_gt hle)) h))
  · exact (pos_iff_pos_of_mul_pos (h2 h)).2 h

end Family

/-! ### Extension over the pole -/

open scoped Classical in
/-- A map of the plane, carried to the sphere, fixing the pole. -/
def sphereExtend (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  if (p : EuclideanSpace ℝ (Fin 3)) 2 = 1 then p else toTwoSphere (g (twoSphereProj p))

/-- The extension is the map on the plane. -/
theorem sphereExtend_toTwoSphere (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : sphereExtend g (toTwoSphere x) = toTwoSphere (g x) := by
  rw [sphereExtend, if_neg (toTwoSphere_two_ne_one x), twoSphereProj_toTwoSphere]

/-- The extensions of inverse maps are inverse. -/
theorem sphereExtend_leftInverse {g g' : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (h : ∀ x, g' (g x) = x) (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    sphereExtend g' (sphereExtend g p) = p := by
  by_cases hp : (p : EuclideanSpace ℝ (Fin 3)) 2 = 1
  · simp [sphereExtend, hp]
  · conv_rhs => rw [← toTwoSphere_twoSphereProj p hp]
    rw [show sphereExtend g p = toTwoSphere (g (twoSphereProj p)) from if_neg hp,
      sphereExtend_toTwoSphere, h]

/-- The extensions of a smooth family of maps that fix the outside of one compact set are smooth
in time and point. -/
theorem contMDiff_sphereExtend {Θ : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hΘ : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 2) => Θ q.1 q.2)
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K) (hΘK : ∀ u, ∀ x ∉ K, Θ u x = x) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
      fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => sphereExtend (Θ q.1) q.2 := by
  have := Manifold.fact_finrank_euclideanSpace_succ 2
  intro q
  by_cases hq : q.2 ∈ toTwoSphere '' K
  · have hq2 : (q.2 : EuclideanSpace ℝ (Fin 3)) 2 ≠ 1 := by
      obtain ⟨x, -, hx⟩ := hq
      rw [← hx]
      exact toTwoSphere_two_ne_one x
    have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) ∞
        (fun r : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
          (r.1, twoSphereProj (r.2 : EuclideanSpace ℝ (Fin 3)))) q :=
      contMDiffAt_fst.prodMk (ContMDiffAt.comp (g := twoSphereProj)
        (f := fun r : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
          (r.2 : EuclideanSpace ℝ (Fin 3))) q (contDiffAt_twoSphereProj hq2).contMDiffAt
        ((contMDiff_coe_sphere.comp contMDiff_snd) q))
    have h2 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
        𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ fun r : ℝ × EuclideanSpace ℝ (Fin 2) => Θ r.1 r.2 :=
      Knot.Link.contMDiff_prod_self_iff_contDiff.2 hΘ
    refine (((contMDiff_toTwoSphere.comp h2).contMDiffAt).comp q h1).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_twoSphere_two_ne_one.preimage continuous_snd).mem_nhds hq2] with r hr
    exact if_neg hr
  · have hopen : IsOpen {r : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
        r.2 ∈ (toTwoSphere '' K)ᶜ} :=
      (hK.image contMDiff_toTwoSphere.continuous).isClosed.isOpen_compl.preimage continuous_snd
    refine contMDiffAt_snd.congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hq] with r hr
    by_cases hr2 : (r.2 : EuclideanSpace ℝ (Fin 3)) 2 = 1
    · exact if_pos hr2
    · rw [sphereExtend, if_neg hr2, hΘK _ _ fun hm => hr ⟨_, hm, toTwoSphere_twoSphereProj _ hr2⟩,
        toTwoSphere_twoSphereProj _ hr2]

/-- A compactly supported isotopy of the plane is an isotopy of the sphere. -/
theorem smoothAmbientIsotopic_toTwoSphere_of_support {X : Type*}
    (Θ : ℝ → EuclideanSpace ℝ (Fin 2) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯ EuclideanSpace ℝ (Fin 2))
    (hΘ : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 2) => Θ q.1 q.2)
    (h0 : ∀ x, Θ 0 x = x) {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K)
    (hΘK : ∀ u, ∀ x ∉ K, Θ u x = x) (f : X → EuclideanSpace ℝ (Fin 2)) :
    Knot.SmoothAmbientIsotopic (𝓡 2) (fun x => toTwoSphere (f x))
      fun x => toTwoSphere (Θ 1 (f x)) := by
  have := Manifold.fact_finrank_euclideanSpace_succ 2
  have hfix : ∀ u, ∀ x ∉ K, (Θ u).symm x = x := fun u x hx => by
    conv_lhs => rw [← hΘK u x hx]
    exact (Θ u).symm_apply_apply x
  have hsl : ∀ g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2), ContDiff ℝ ∞ g →
      (∀ x ∉ K, g x = x) → ContMDiff (𝓡 2) (𝓡 2) ∞ (sphereExtend g) := fun g hg hgK =>
    (contMDiff_sphereExtend (Θ := fun _ => g) (hg.comp contDiff_snd) hK fun _ => hgK).comp
      ((contMDiff_const (c := (0 : ℝ))).prodMk contMDiff_id)
  have h1 : ∀ u, ContMDiff (𝓡 2) (𝓡 2) ∞ (sphereExtend (Θ u)) := fun u =>
    hsl _ (Θ u).contDiff (hΘK u)
  have h2 : ∀ u, ContMDiff (𝓡 2) (𝓡 2) ∞ (sphereExtend (Θ u).symm) := fun u =>
    hsl _ (Θ u).symm.contDiff (hfix u)
  obtain ⟨e, happ⟩ : ∃ e : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₘ⟮𝓡 2, 𝓡 2⟯
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ∀ u p, e u p = sphereExtend (Θ u) p :=
    ⟨fun u =>
      { toEquiv := ⟨sphereExtend (Θ u), sphereExtend (Θ u).symm,
          sphereExtend_leftInverse (Θ u).symm_apply_apply,
          sphereExtend_leftInverse (Θ u).apply_symm_apply⟩
        contMDiff_toFun := h1 u
        contMDiff_invFun := h2 u }, fun _ _ => rfl⟩
  have he : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
      fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => e q.1 q.2 := by
    simp_rw [happ]
    exact contMDiff_sphereExtend (Θ := fun u x => Θ u x) hΘ hK hΘK
  refine Knot.SmoothAmbientIsotopic.of_family (f := fun x => toTwoSphere (f x))
    (g := fun x => toTwoSphere (Θ 1 (f x))) e he ?_ ?_
  swap
  · funext x
    rw [Function.comp_apply, happ]
    exact sphereExtend_toTwoSphere _ _
  refine Diffeomorph.ext fun p => ?_
  rw [happ, Diffeomorph.coe_refl, id_eq]
  by_cases hp : (p : EuclideanSpace ℝ (Fin 3)) 2 = 1
  · exact if_pos hp
  · rw [sphereExtend, if_neg hp, h0, toTwoSphere_twoSphereProj _ hp]

/-- An isotopy of the plane carries a bounded set as an isotopy of the sphere does: cut it off
outside a large disc and extend it over the pole. -/
theorem smoothAmbientIsotopic_toTwoSphere {X : Type*} {f g : X → EuclideanSpace ℝ (Fin 2)}
    (h : Knot.SmoothAmbientIsotopic 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) f g)
    {C : Set (EuclideanSpace ℝ (Fin 2))} (hC : IsCompact C) (hf : ∀ x, f x ∈ C) :
    Knot.SmoothAmbientIsotopic (𝓡 2) (fun x => toTwoSphere (f x))
      fun x => toTwoSphere (g x) := by
  have := Manifold.fact_finrank_euclideanSpace_succ 2
  obtain ⟨-, -, ψ, hψ, h0, rfl⟩ := h
  have hψc : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 2) => ψ q.1 q.2 :=
    Knot.Link.contMDiff_prod_self_iff_contDiff.1 hψ
  obtain ⟨Ψ, hΨdef⟩ : ∃ Ψ : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      ∀ u x, Ψ u x = ψ (Real.smoothTransition u) x := ⟨_, fun _ _ => rfl⟩
  have hΨ : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 2) => Ψ q.1 q.2 := by
    simp_rw [hΨdef]
    exact hψc.comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd)
  obtain ⟨r, hr⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod hC).image hψc.continuous
    |>.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))
  set R : ℝ := max r 1
  have hR : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) := ⟨R, R + 1, hR, by linarith⟩
  have hmem : ∀ u x, Ψ u (f x) ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) R := fun u x => by
    rw [hΨdef]
    exact closedBall_subset_closedBall (le_max_left _ _) (hr ⟨(_, f x),
      ⟨⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩, hf x⟩, rfl⟩)
  let Rel : ℝ → ℝ → Prop := fun a b => Knot.SmoothAmbientIsotopic (𝓡 2)
    (fun x => toTwoSphere (Ψ a (f x))) fun x => toTwoSphere (Ψ b (f x))
  -- nearby times
  have hloc : ∀ a, ∃ δ > 0, ∀ b, |b - a| < δ → Rel a b := by
    intro a
    have hinv : ContDiff ℝ ∞ (ψ (Real.smoothTransition a)).symm :=
      (ψ (Real.smoothTransition a)).symm.contDiff
    let H : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun q =>
      χ q.2 • (Ψ q.1 ((ψ (Real.smoothTransition a)).symm q.2) - q.2)
    have hH : ContDiff ℝ ∞ H := (χ.contDiff.comp contDiff_snd).smul
      ((hΨ.comp (contDiff_fst.prodMk (hinv.comp contDiff_snd))).sub contDiff_snd)
    have hH0 : ∀ x, H (a, x) = 0 := fun x => by simp [H, hΨdef]
    have hHK : ∀ u x, x ∉ closedBall (0 : EuclideanSpace ℝ (Fin 2)) (R + 1) → H (u, x) = 0 :=
      fun u x hx => by
        have h1 : χ x = 0 :=
          χ.zero_of_le_dist (le_of_lt (not_le.1 fun h => hx (mem_closedBall.2 h)))
        simp [H, h1]
    obtain ⟨δ, hδ, hLip⟩ := SmoothPerturbation.exists_forall_lipschitzWith hH
      (isCompact_closedBall 0 (R + 1)) hHK hH0 (c := 1 / 2) (by norm_num)
    refine ⟨δ, hδ, fun b hb => ?_⟩
    let τ : ℝ → ℝ := fun s => a + (b - a) * Real.smoothTransition s
    have hτ : ∀ s, |τ s - a| < δ := fun s => by
      simp only [τ, add_sub_cancel_left, abs_mul]
      refine lt_of_le_of_lt ?_ hb
      refine mul_le_of_le_one_right (abs_nonneg _) ?_
      rw [abs_of_nonneg (Real.smoothTransition.nonneg s)]
      exact Real.smoothTransition.le_one s
    have hτc : ContDiff ℝ ∞ τ :=
      contDiff_const.add (contDiff_const.mul Real.smoothTransition.contDiff)
    have key := smoothAmbientIsotopic_toTwoSphere_of_support
      (fun s => SmoothPerturbation.diffeomorph (fun x => H (τ s, x)) (hLip _ (hτ s)) (by norm_num)
        (hH.comp (contDiff_const.prodMk contDiff_id)))
      (contDiff_snd.add (hH.comp ((hτc.comp contDiff_fst).prodMk contDiff_snd)))
      (fun x => by simp [τ, Real.smoothTransition.zero, hH0]) (isCompact_closedBall 0 (R + 1))
      (fun s x hx => by simp [hHK _ x hx]) fun x => Ψ a (f x)
    have hb' : ∀ x, Ψ a (f x) + H (τ 1, Ψ a (f x)) = Ψ b (f x) := fun x => by
      have h1 : χ (Ψ a (f x)) = 1 := χ.one_of_mem_closedBall (hmem a x)
      have h2 : (ψ (Real.smoothTransition a)).symm (Ψ a (f x)) = f x := by
        rw [hΨdef]
        exact (ψ _).symm_apply_apply _
      simp [H, h1, h2, τ, Real.smoothTransition.one]
    simpa [Rel, hb'] using key
  have hclopen : IsClopen {b | Rel 0 b} := by
    constructor
    · rw [← closure_subset_iff_isClosed]
      intro b hb
      obtain ⟨δ, hδ, hb'⟩ := hloc b
      obtain ⟨c, hc, hcb⟩ := Metric.mem_closure_iff.1 hb δ hδ
      exact hc.trans (hb' c (by rwa [← Real.dist_eq, dist_comm])).symm
    · rw [Metric.isOpen_iff]
      intro b hb
      obtain ⟨δ, hδ, hb'⟩ := hloc b
      exact ⟨δ, hδ, fun c hc => hb.trans (hb' c (by rwa [← Real.dist_eq]))⟩
  have h1 : Rel 0 1 := eq_univ_iff_forall.1
    (hclopen.eq_univ ⟨0, Knot.SmoothAmbientIsotopic.refl _⟩) 1
  simpa [Rel, hΨdef, Real.smoothTransition.zero, Real.smoothTransition.one, h0] using h1

namespace PlaneDiagram

variable {n : ℕ} {D D' D'' : PlaneDiagram n}

/-! ### Sphere isotopy is an equivalence relation -/

/-- Every diagram is sphere isotopic to itself. -/
theorem SphereIsotopic.refl (D : PlaneDiagram n) : D.SphereIsotopic D :=
  have := Manifold.fact_finrank_euclideanSpace_succ 2
  ⟨Equiv.refl _, fun _ => id, fun _ => isCircleReparam_id, Knot.SmoothAmbientIsotopic.refl _,
    fun _ _ => Iff.rfl⟩

/-- Sphere isotopy is symmetric. -/
theorem SphereIsotopic.symm (h : D.SphereIsotopic D') : D'.SphereIsotopic D := by
  obtain ⟨σ, φ, hφ, hψ, hover⟩ := h
  refine ⟨σ.symm, fun i => Function.invFun (φ (σ.symm i)), fun i => (hφ _).invFun, ?_,
    fun i t => ?_⟩
  · have h1 := hψ.symm.comp_right fun x : Fin n × ℝ =>
      (σ.symm x.1, Function.invFun (φ (σ.symm x.1)) x.2)
    have e : (fun x : Fin n × ℝ => toTwoSphere (D x.1 x.2)) =
        (fun x => toTwoSphere (D (σ x.1) (φ x.1 x.2))) ∘ fun x =>
          (σ.symm x.1, Function.invFun (φ (σ.symm x.1)) x.2) := funext fun x => by
      rw [Function.comp_apply, Equiv.apply_symm_apply, (hφ _).apply_invFun]
    rw [e]
    exact h1
  · rw [hover, (hφ _).apply_invFun, Equiv.apply_symm_apply]

/-- Sphere isotopy is transitive. -/
theorem SphereIsotopic.trans (h : D.SphereIsotopic D') (h' : D'.SphereIsotopic D'') :
    D.SphereIsotopic D'' := by
  obtain ⟨σ, φ, hφ, hψ, hover⟩ := h
  obtain ⟨σ', φ', hφ', hψ', hover'⟩ := h'
  refine ⟨σ'.trans σ, fun i => φ (σ' i) ∘ φ' i, fun i => (hφ _).comp (hφ' i), ?_, fun i t => ?_⟩
  · exact Knot.SmoothAmbientIsotopic.trans
      (hψ.comp_right fun x : Fin n × ℝ => (σ' x.1, φ' x.1 x.2)) hψ'
  · rw [hover', hover]
    rfl

/-- **Plane isotopy is sphere isotopy.** -/
theorem PlaneIsotopic.sphereIsotopic (h : D.PlaneIsotopic D') : D.SphereIsotopic D' := by
  obtain ⟨σ, φ, hφ, hψ, hover⟩ := h
  refine ⟨σ, φ, hφ, ?_, hover⟩
  refine smoothAmbientIsotopic_toTwoSphere hψ (Knot.isCompact_iUnion_range_of_periodic
    (fun i => (D.contDiff i).continuous) D.periodic) fun x => ?_
  exact mem_iUnion.2 ⟨σ x.1, _, rfl⟩

/-! ### Images of diagrams -/

/-- The image of a diagram under a map that is smooth, injective and orientation preserving along
it is a diagram. -/
theorem exists_image (D : PlaneDiagram n)
    {g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hg : ∀ i t, ContDiffAt ℝ ∞ g (D i t))
    (hinj : ∀ i j s t, g (D i s) = g (D j t) → D i s = D j t)
    (hpos : ∀ i t, 0 < planeDet (fderiv ℝ g (D i t) (EuclideanSpace.single 0 1))
      (fderiv ℝ g (D i t) (EuclideanSpace.single 1 1))) :
    ∃ D' : PlaneDiagram n, (∀ i t, D' i t = g (D i t)) ∧
      ∀ i t, D'.IsOver i t ↔ D.IsOver i t := by
  have hd : ∀ i t, deriv (fun s => g (D i s)) t = fderiv ℝ g (D i t) (deriv (D i) t) := fun i t =>
    (((hg i t).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
      ((D.contDiff i).differentiable (by simp) t).hasDerivAt).deriv
  have hL : ∀ i t, Function.Injective (fderiv ℝ g (D i t)) := fun i t u v huv => by
    have key : ∀ w, planeDet (u - v) w = 0 := fun w => by
      refine (mul_eq_zero.1 ((planeDet_map (fderiv ℝ g (D i t)) (u - v) w).symm.trans ?_))
        |>.resolve_left (hpos i t).ne'
      simp [planeDet, map_sub, huv]
    have h0 := key (EuclideanSpace.single 1 1)
    have h1 := key (EuclideanSpace.single 0 1)
    simp [planeDet] at h0 h1
    ext a
    fin_cases a
    · show u 0 = v 0
      linarith
    · show u 1 = v 1
      linarith
  refine ⟨
    { toFun := fun i t => g (D i t)
      contDiff' := fun i => contDiff_iff_contDiffAt.2 fun t =>
        (hg i t).comp t (D.contDiff i).contDiffAt
      periodic' := fun i t => congrArg g (D.periodic i t)
      deriv_ne_zero' := fun i t h0 => D.deriv_ne_zero i t
        (hL i t ((hd i t).symm.trans h0 |>.trans (map_zero _).symm))
      transversal' := fun i j s t h hne => by
        have hp := hinj i j s t h
        rw [hd i s, hd j t, ← hp]
        refine linearIndependent_of_planeDet_ne_zero ?_
        rw [planeDet_map]
        exact mul_ne_zero (hpos i s).ne'
          (planeDet_ne_zero_of_linearIndependent (D.transversal hp hne))
      no_triple' := fun i j k s t u h h' => D.no_triple (hinj _ _ _ _ h) (hinj _ _ _ _ h')
      IsOver := D.IsOver
      isOver_periodic' := D.isOver_periodic
      isOver_crossing' := fun i s h => by
        obtain ⟨j, t, h1, h2⟩ := D.isOver_crossing h
        exact ⟨j, t, congrArg g h1, h2⟩
      isOver_xor' := fun i j s t h hne => D.isOver_xor (hinj _ _ _ _ h) hne },
    fun _ _ => rfl, fun _ _ => Iff.rfl⟩

variable {φ : Fin n → ℝ → ℝ} {g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}

/-- The crossings of the image are the images of the crossings, for a map injective along the
diagram. -/
theorem crossings_eq_image' (hφ : ∀ i, IsCircleReparam (φ i))
    (hinj : ∀ i j s t, g (D i s) = g (D j t) → D i s = D j t)
    (hD' : ∀ i t, D' i t = g (D i (φ i t))) : D'.crossings = g '' D.crossings := by
  ext p'
  constructor
  · rintro ⟨i, j, s, t, h1, h2, hne⟩
    rw [hD'] at h1 h2
    exact ⟨D i (φ i s), ⟨i, j, φ i s, φ j t, rfl, hinj _ _ _ _ (h2.trans h1.symm),
      fun h => hne ((sameParam_reparam_iff hφ).1 h)⟩, h1⟩
  · rintro ⟨p, ⟨i, j, s, t, h1, h2, hne⟩, rfl⟩
    obtain ⟨s', rfl⟩ := (hφ i).surjective s
    obtain ⟨t', rfl⟩ := (hφ j).surjective t
    exact ⟨i, j, s', t', by rw [hD', h1], by rw [hD', h2],
      fun h => hne ((sameParam_reparam_iff hφ).2 h)⟩

/-- A placing of a code goes over to the image of the diagram under a map that is injective and
orientation preserving along it. -/
theorem _root_.Diagram.PD.IsMarking.of_image {P : PD} {o : P.Orientation} {comp : P.Dart → Fin n}
    {par : P.Dart → ℝ} (h : P.IsMarking o D comp par) (hφ : ∀ i, IsCircleReparam (φ i))
    (hgd : ∀ i t, DifferentiableAt ℝ g (D i t))
    (hinj : ∀ i j s t, g (D i s) = g (D j t) → D i s = D j t)
    (hpos : ∀ i t, 0 < planeDet (fderiv ℝ g (D i t) (EuclideanSpace.single 0 1))
      (fderiv ℝ g (D i t) (EuclideanSpace.single 1 1)))
    (hD' : ∀ i t, D' i t = g (D i (φ i t))) (hover : ∀ i t, D'.IsOver i t ↔ D.IsOver i (φ i t)) :
    ∃ par' : P.Dart → ℝ, P.IsMarking o D' comp par' := by
  have hcr := crossings_eq_image' hφ hinj hD'
  have hderiv : ∀ i t, deriv (D' i) t =
      fderiv ℝ g (D i (φ i t)) (deriv (φ i) t • deriv (D i) (φ i t)) := fun i t => by
    rw [funext (hD' i)]
    exact (HasFDerivAt.comp_hasDerivAt (f := fun s => D i (φ i s)) t
      (hgd i (φ i t)).hasFDerivAt
      (HasDerivAt.scomp (g₁ := D i) (h := φ i) t
        ((D.contDiff i).differentiable (by simp) _).hasDerivAt
        ((hφ i).1.differentiable (by simp) t).hasDerivAt)).deriv
  obtain ⟨par', hpar'⟩ : ∃ par' : P.Dart → ℝ, ∀ d, par' d = Function.invFun (φ (comp d)) (par d) :=
    ⟨_, fun _ => rfl⟩
  have hφpar : ∀ d, φ (comp d) (par' d) = par d := fun d => by
    rw [hpar', (hφ (comp d)).apply_invFun]
  have hval : ∀ d, D' (comp d) (par' d) = g (D (comp d) (par d)) := fun d => by rw [hD', hφpar]
  have hmemiff : ∀ i t, D' i t ∈ D'.crossings ↔ D i (φ i t) ∈ D.crossings := by
    intro i t
    rw [hcr, hD']
    refine ⟨?_, mem_image_of_mem g⟩
    rintro ⟨p, ⟨a, b, s, u, ha, hb, hne⟩, hpe⟩
    rw [← hinj a i s (φ i t) (by rw [ha, hpe]), ha]
    exact ⟨a, b, s, u, ha, hb, hne⟩
  refine ⟨par', fun d => ⟨h.comp_opp d, ?_⟩, fun c => ⟨?_, ?_⟩, fun c => ?_, fun c => ?_, ?_,
    fun d hd => ?_, ?_⟩
  · rw [hpar', hpar', h.comp_opp, h.par_opp]
  · rw [hval, hval, h.apply_eq c]
  · intro hs
    have := (sameParam_reparam_iff hφ).2 hs
    rw [hφpar, hφpar] at this
    exact h.not_sameParam c this
  · rw [hover, hφpar]
    exact h.oddOver_iff c
  · rw [hderiv, hderiv, hφpar, hφpar, ← h.apply_eq c, planeDet_map, h.out_eq_iff c,
      mul_pos_iff_of_pos_left (hpos _ _)]
    simp only [planeDet, PiLp.smul_apply, smul_eq_mul]
    rw [← mul_pos_iff_of_pos_left (mul_pos ((hφ (comp (c, 0))).2.2 (par' (c, 0)))
      ((hφ (comp (c, 1))).2.2 (par' (c, 1))))]
    ring_nf
  · rw [hcr]
    have hinjOn : InjOn g D.crossings := by
      rintro _ ⟨a, b, s, u, rfl, -, -⟩ _ ⟨a', b', s', u', rfl, -, -⟩ he
      exact hinj _ _ _ _ he
    rw [show (fun c => D' (comp (c, 0)) (par' (c, 0))) =
      g ∘ fun c => D (comp (c, 0)) (par (c, 0)) from funext fun c => hval (c, 0)]
    exact hinjOn.bijOn_image.comp h.bijOn
  · obtain ⟨δ, hδ, hsδ, hfree⟩ := h.2.2.2.2.2.1 d hd
    have hinv := (hφ (comp d)).invFun
    refine ⟨Function.invFun (φ (comp d)) (par d + δ) - par' d, ?_, ?_, fun θ hθ => ?_⟩
    · rw [hpar' d]
      exact sub_pos.2 (hinv.strictMono (by linarith))
    · obtain ⟨hc, m, hm⟩ := hsδ
      refine ⟨hc, m, ?_⟩
      rw [hpar' (P.edge d), hc, show par (P.edge d) = par d + δ + m * (2 * Real.pi) by linarith,
        hinv.add_int_mul]
      ring
    · rw [hmemiff]
      have e0 : φ (comp d) (par' d + (Function.invFun (φ (comp d)) (par d + δ) - par' d)) =
          par d + δ := by
        rw [add_sub_cancel, (hφ (comp d)).apply_invFun]
      have hm := (hφ (comp d)).strictMono
      have l1 : par d < φ (comp d) (par' d + θ) := by
        rw [← hφpar d]
        exact hm (by linarith [hθ.1])
      have l2 : φ (comp d) (par' d + θ) < par d + δ := by
        rw [← e0]
        exact hm (by linarith [hθ.2])
      have := hfree (φ (comp d) (par' d + θ) - par d) ⟨by linarith, by linarith⟩
      rwa [add_sub_cancel] at this
  · rw [h.loops_eq]
    congr 1
    have : ∀ i, (∀ t, D' i t ∉ D'.crossings) ↔ ∀ t, D i t ∉ D.crossings := fun i => by
      constructor
      · intro hall t
        obtain ⟨t', rfl⟩ := (hφ i).surjective t
        exact fun hin => hall t' ((hmemiff i t').2 hin)
      · exact fun hall t hin => hall _ ((hmemiff i t).1 hin)
    simp only [this]

/-! ### What sphere isotopy keeps -/

/-- In the chart, an isotopy of the sphere between two diagrams is a map that is smooth, injective
and orientation preserving along the first. -/
theorem SphereIsotopic.exists_chart_map (h : D.SphereIsotopic D') :
    ∃ (σ : Equiv.Perm (Fin n)) (φ : Fin n → ℝ → ℝ)
      (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      (∀ i, IsCircleReparam (φ i)) ∧
      (∀ i t, DifferentiableAt ℝ g (D.reindex σ i t)) ∧
      (∀ i j s t, g (D.reindex σ i s) = g (D.reindex σ j t) →
        D.reindex σ i s = D.reindex σ j t) ∧
      (∀ i t, 0 < planeDet (fderiv ℝ g (D.reindex σ i t) (EuclideanSpace.single 0 1))
        (fderiv ℝ g (D.reindex σ i t) (EuclideanSpace.single 1 1))) ∧
      (∀ i t, D' i t = g (D.reindex σ i (φ i t))) ∧
      ∀ i t, D'.IsOver i t ↔ (D.reindex σ).IsOver i (φ i t) := by
  obtain ⟨σ, φ, hφ, ⟨-, -, ψ, hψ, hψ0, hψ1⟩, hover⟩ := h
  have hne : ∀ i t, (ψ 1 (toTwoSphere (D (σ i) t)) : EuclideanSpace ℝ (Fin 3)) 2 ≠ 1 :=
    fun i t => by
    obtain ⟨t, rfl⟩ := (hφ i).surjective t
    rw [show ψ 1 (toTwoSphere (D (σ i) (φ i t))) = toTwoSphere (D' i t) from congrFun hψ1 (i, t)]
    exact toTwoSphere_two_ne_one _
  refine ⟨σ, φ, fun y => twoSphereProj (ψ 1 (toTwoSphere y)), hφ, fun i t => ?_,
    fun i j s t he => ?_, fun i t => planeDet_fderiv_sphereFamily_pos hψ hψ0 1 _ (hne i t),
    fun i t => ?_, hover⟩
  · exact DifferentiableAt.comp (g := twoSphereProj) _
      ((contDiffAt_twoSphereProj (hne i t)).differentiableAt (by simp))
      (((contDiff_coe_family_toTwoSphere hψ).comp
        (contDiff_const.prodMk contDiff_id)).differentiable (by simp) _)
  · have h1 : toTwoSphere (twoSphereProj (ψ 1 (toTwoSphere (D (σ i) s)))) =
        toTwoSphere (twoSphereProj (ψ 1 (toTwoSphere (D (σ j) t)))) := congrArg toTwoSphere he
    rw [toTwoSphere_twoSphereProj _ (hne i s), toTwoSphere_twoSphereProj _ (hne j t)] at h1
    exact toTwoSphere_injective' ((ψ 1).injective h1)
  · show D' i t = twoSphereProj (ψ 1 (toTwoSphere (D (σ i) (φ i t))))
    rw [show ψ 1 (toTwoSphere (D (σ i) (φ i t))) = toTwoSphere (D' i t) from congrFun hψ1 (i, t),
      twoSphereProj_toTwoSphere]

/-- **Sphere isotopy keeps codes.** -/
theorem SphereIsotopic.presents (h : D.SphereIsotopic D') {P : PD} {o : P.Orientation}
    (hP : P.Presents o D) : P.Presents o D' := by
  obtain ⟨σ, φ, g, hφ, hgd, hinj, hpos, hD', hover⟩ := h.exists_chart_map
  obtain ⟨comp, par, hm⟩ := hP.reindex σ
  obtain ⟨par', hm'⟩ := hm.of_image hφ hgd hinj hpos hD' hover
  exact ⟨comp, par', hm'⟩

/-- Sphere isotopy keeps the number of crossings. -/
theorem SphereIsotopic.crossingNumber_eq (h : D.SphereIsotopic D') :
    D'.crossingNumber = D.crossingNumber := by
  obtain ⟨σ, φ, g, hφ, -, hinj, -, hD', -⟩ := h.exists_chart_map
  rw [crossingNumber, crossings_eq_image' hφ hinj hD', InjOn.ncard_image, ← crossingNumber,
    crossingNumber_reindex]
  rintro _ ⟨a, b, s, u, rfl, -, -⟩ _ ⟨a', b', s', u', rfl, -, -⟩ he
  exact hinj _ _ _ _ he

/-- An isotopy of the sphere whose end keeps the diagram off the pole carries it to a sphere
isotopic diagram. -/
theorem exists_sphereIsotopic_of_family (D : PlaneDiagram n)
    (ψ : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₘ⟮𝓡 2, 𝓡 2⟯
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hψ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
      fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => ψ p.1 p.2)
    (hψ0 : ψ 0 = Diffeomorph.refl _ _ _)
    (hne : ∀ i t, (ψ 1 (toTwoSphere (D i t)) : EuclideanSpace ℝ (Fin 3)) 2 ≠ 1) :
    ∃ D' : PlaneDiagram n, (∀ i t, toTwoSphere (D' i t) = ψ 1 (toTwoSphere (D i t))) ∧
      (∀ i t, D'.IsOver i t ↔ D.IsOver i t) ∧ D.SphereIsotopic D' := by
  have := Manifold.fact_finrank_euclideanSpace_succ 2
  obtain ⟨D', hD', hover⟩ := D.exists_image
    (g := fun y => twoSphereProj (ψ 1 (toTwoSphere y)))
    (fun i t => (contDiffAt_twoSphereProj (hne i t)).comp (f := fun y =>
      (ψ 1 (toTwoSphere y) : EuclideanSpace ℝ (Fin 3))) _
      ((contDiff_coe_family_toTwoSphere hψ).comp
        (contDiff_const.prodMk contDiff_id)).contDiffAt)
    (fun i j s t he => by
      have h1 := congrArg toTwoSphere he
      rw [toTwoSphere_twoSphereProj _ (hne i s), toTwoSphere_twoSphereProj _ (hne j t)] at h1
      exact toTwoSphere_injective' ((ψ 1).injective h1))
    fun i t => planeDet_fderiv_sphereFamily_pos hψ hψ0 1 _ (hne i t)
  have hι : ∀ i t, toTwoSphere (D' i t) = ψ 1 (toTwoSphere (D i t)) := fun i t => by
    rw [hD', toTwoSphere_twoSphereProj _ (hne i t)]
  exact ⟨D', hι, hover, Equiv.refl _, fun _ => id, fun _ => isCircleReparam_id,
    Knot.SmoothAmbientIsotopic.of_family ψ hψ hψ0 (funext fun x => (hι x.1 x.2).symm),
    hover⟩

/-- **The half turn of the sphere.** For a point `c` off the diagram there is a sphere isotopic
diagram whose curves are the images of the given ones under `z ↦ 1 / (z - c)`, written in
coordinates. -/
theorem exists_sphereIsotopic_inversion (D : PlaneDiagram n) (c : EuclideanSpace ℝ (Fin 2))
    (hc : ∀ i t, D i t ≠ c) :
    ∃ D' : PlaneDiagram n, D.SphereIsotopic D' ∧ (∀ i t, D'.IsOver i t ↔ D.IsOver i t) ∧
      ∀ i t, D' i t = !₂[(D i t 0 - c 0) / ((D i t 0 - c 0) ^ 2 + (D i t 1 - c 1) ^ 2),
        -(D i t 1 - c 1) / ((D i t 0 - c 0) ^ 2 + (D i t 1 - c 1) ^ 2)] := by
  have := Manifold.fact_finrank_euclideanSpace_succ 2
  obtain ⟨D₁, hD₁, hover₁⟩ := D.exists_image (g := fun y => y + -c)
    (fun _ _ => (contDiff_id.add contDiff_const).contDiffAt) (fun _ _ _ _ h => add_right_cancel h)
    fun i t => by simp [planeDet]
  have hplane : D.PlaneIsotopic D₁ := by
    refine NumberedIsotopic.planeIsotopic ⟨fun _ => id, fun _ => isCircleReparam_id, ?_, hover₁⟩
    have e : (fun x : Fin n × ℝ => D₁ x.1 x.2) = fun x => D x.1 x.2 + -c :=
      funext fun x => hD₁ x.1 x.2
    rw [e]
    exact smoothAmbientIsotopic_add_const (fun x : Fin n × ℝ => D x.1 x.2) (-c)
  have hA : ∀ θ p, ‖Knot.rotX θ p‖ = ‖p‖ := fun θ p => by
    refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three,
      Fin.sum_univ_three, Knot.rotX_apply_zero, Knot.rotX_apply_one, Knot.rotX_apply_two]
    linear_combination (p 1 ^ 2 + p 2 ^ 2) * Real.cos_sq_add_sin_sq θ
  let ψ : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₘ⟮𝓡 2, 𝓡 2⟯
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun u =>
    let A : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
      { (Knot.rotX (u * Real.pi)).toLinearEquiv with norm_map' := hA _ }
    { toEquiv := Manifold.sphereEquiv A
      contMDiff_toFun := (Manifold.contMDiff_sphereEquiv A).of_le le_top
      contMDiff_invFun := (Manifold.contMDiff_sphereEquiv A.symm).of_le le_top }
  have happ : ∀ u p, (ψ u p : EuclideanSpace ℝ (Fin 3)) = Knot.rotX (u * Real.pi) p :=
    fun _ _ => rfl
  have hψ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
      fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => ψ p.1 p.2 := by
    have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) ∞
        (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
          (q.1, (q.2 : EuclideanSpace ℝ (Fin 3)))) :=
      contMDiff_fst.prodMk_space (contMDiff_coe_sphere.comp contMDiff_snd)
    have h2 : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 3) =>
        Knot.rotX (q.1 * Real.pi) q.2 :=
      Knot.contDiff_rotX_comp (contDiff_fst.mul contDiff_const) contDiff_snd
    exact ContMDiff.codRestrict_sphere (h2.contMDiff.comp h1) fun q => (ψ q.1 q.2).2
  have hψ0 : ψ 0 = Diffeomorph.refl _ _ _ := Diffeomorph.ext fun p => Subtype.ext <| by
    rw [happ, zero_mul, Knot.rotX_zero]
    rfl
  have hr : ∀ i t, 0 < D₁ i t 0 ^ 2 + D₁ i t 1 ^ 2 := fun i t => by
    refine lt_of_le_of_ne (by positivity) fun h0 => hc i t ?_
    have e0 : D₁ i t 0 = 0 := by nlinarith [sq_nonneg (D₁ i t 0), sq_nonneg (D₁ i t 1)]
    have e1 : D₁ i t 1 = 0 := by nlinarith [sq_nonneg (D₁ i t 0), sq_nonneg (D₁ i t 1)]
    rw [hD₁] at e0 e1
    ext a
    fin_cases a <;> simp at e0 e1 ⊢ <;> linarith
  have hturn : ∀ i t, (ψ 1 (toTwoSphere (D₁ i t)) : EuclideanSpace ℝ (Fin 3)) =
      toTwoSphere (!₂[D₁ i t 0 / (D₁ i t 0 ^ 2 + D₁ i t 1 ^ 2),
        -D₁ i t 1 / (D₁ i t 0 ^ 2 + D₁ i t 1 ^ 2)]) := fun i t => by
    have h0 := (hr i t).ne'
    have e : (D₁ i t 0 / (D₁ i t 0 ^ 2 + D₁ i t 1 ^ 2)) ^ 2 +
        (-D₁ i t 1 / (D₁ i t 0 ^ 2 + D₁ i t 1 ^ 2)) ^ 2 = 1 / (D₁ i t 0 ^ 2 + D₁ i t 1 ^ 2) := by
      field_simp
    rw [happ, one_mul, coe_toTwoSphere, coe_toTwoSphere]
    ext a
    fin_cases a <;> simp [twoSphereVec, e] <;> field_simp <;> ring
  obtain ⟨D', hι, hover, hiso⟩ := exists_sphereIsotopic_of_family D₁ ψ hψ hψ0 fun i t => by
    rw [hturn]
    exact toTwoSphere_two_ne_one _
  refine ⟨D', hplane.sphereIsotopic.trans hiso, fun i t => (hover i t).trans (hover₁ i t),
    fun i t => toTwoSphere_injective' ((hι i t).trans (Subtype.ext ?_))⟩
  rw [hturn, hD₁]
  simp [sub_eq_add_neg]

end PlaneDiagram

end Diagram
