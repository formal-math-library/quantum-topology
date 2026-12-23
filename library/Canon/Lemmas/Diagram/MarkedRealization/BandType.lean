/-
The type of a band with immersed shadow is determined by its shadow.
-/
import Canon.Lemmas.Skein.MarkedReidemeister.Framed
import Canon.Lemmas.Diagram.MarkedShadow.Chart
import Canon.Lemmas.Diagram.MarkedRealization.Direction

/-!
# Annuli and Möbius bands over the curves of a diagram

A band of a family which realises a marked diagram on a surface `F` is an annulus or a Möbius
band, and its projection to `F` is immersed.  Which of the two it is depends only on its core
curve on `F`: the band is an annulus exactly if going once around the curve preserves the local
orientation of the surface.  This file proves this in the form in which it is used: two bands
with immersed shadows over the same closed curve of `F` are of the same type, and so are two
bands over curves which agree except on arcs lying in the domain of one chart of `F`.

## Main results

* `Diagram.MarkedRealization.eq_of_shift_of_eventuallyEq_or_mem`: the statement for two maps of
  the strip into the surface which are immersed along the axis.
* `Diagram.MarkedDiagram.IsRealizationBand.sameType_of_eventuallyEq_or_mem`,
  `Diagram.MarkedDiagram.IsRealizationBand.sameType_of_chart`: two families of bands which
  realise marked diagrams whose curves agree except on arcs in the domain of one chart have the
  same types.

The proof compares, at the points of the axis, the sign of the Jacobian of the two maps read in
a chart of the surface; the product of the two signs does not depend on the chart where the two
curves pass through the same point, so it is defined along the whole circle, and it is locally
constant; after one turn it is multiplied by the product of the signs of the two types.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Diagram.MarkedRealization

/-! ### Determinants of frames read through linear maps -/

/-- A linear map of the plane multiplies the determinant of two vectors by a constant. -/
theorem planeDet_map_map (K : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (x y : EuclideanSpace ℝ (Fin 2)) :
    planeDet (K x) (K y) =
      planeDet (K (EuclideanSpace.single 0 1)) (K (EuclideanSpace.single 1 1)) * planeDet x y := by
  have key : ∀ z : EuclideanSpace ℝ (Fin 2),
      K z = z 0 • K (EuclideanSpace.single 0 1) + z 1 • K (EuclideanSpace.single 1 1) := by
    intro z
    have hz : z =
        z 0 • EuclideanSpace.single 0 (1 : ℝ) + z 1 • EuclideanSpace.single 1 (1 : ℝ) := by
      ext i
      fin_cases i <;> simp
    conv_lhs => rw [hz]
    rw [map_add, map_smul, map_smul]
  rw [key x, key y]
  simp only [planeDet, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The determinants of pairs of vectors of a two-dimensional space read through two linear maps
to the plane, the first of them injective, differ by a constant factor. -/
theorem exists_planeDet_eq_mul [FiniteDimensional ℝ V] (hV : Module.finrank ℝ V = 2)
    (L₁ L₂ : V →L[ℝ] EuclideanSpace ℝ (Fin 2)) (h₁ : Injective L₁) :
    ∃ d : ℝ, ∀ x y, planeDet (L₂ x) (L₂ y) = d * planeDet (L₁ x) (L₁ y) := by
  have hdim : Module.finrank ℝ V = Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [hV, finrank_euclideanSpace_fin]
  set Λ : V ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (L₁ : V →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).linearEquivOfInjective h₁ hdim with hΛ
  set K : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (L₂ : V →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) ∘ₗ (Λ.symm : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] V)
    with hK
  have hKL : ∀ x, K (L₁ x) = L₂ x := by
    intro x
    have h1 : L₁ x = Λ x := rfl
    rw [h1, hK, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    rfl
  refine ⟨planeDet (K (EuclideanSpace.single 0 1)) (K (EuclideanSpace.single 1 1)), fun x y => ?_⟩
  rw [← hKL x, ← hKL y, planeDet_map_map]

/-- The product of the determinants of two frames of a two-dimensional space, read through linear
maps `L`, `L'` to the plane: the frames are the images of the standard basis of `ℝ × ℝ` under
`A` and `A'`. -/
def framePair (L L' : V →L[ℝ] EuclideanSpace ℝ (Fin 2)) (A A' : ℝ × ℝ →L[ℝ] V) : ℝ :=
  planeDet (L (A (1, 0))) (L (A (0, 1))) * planeDet (L' (A' (1, 0))) (L' (A' (0, 1)))

/-- The product of the determinants of two frames of a two-dimensional space has the same sign
through every injective linear map to the plane. -/
theorem framePair_pos_iff [FiniteDimensional ℝ V] (hV : Module.finrank ℝ V = 2)
    {L₁ L₂ : V →L[ℝ] EuclideanSpace ℝ (Fin 2)} (h₁ : Injective L₁) (h₂ : Injective L₂)
    (A A' : ℝ × ℝ →L[ℝ] V) : 0 < framePair L₁ L₁ A A' ↔ 0 < framePair L₂ L₂ A A' := by
  have key : ∀ L L' : V →L[ℝ] EuclideanSpace ℝ (Fin 2), Injective L → Injective L' →
      0 < framePair L L A A' → 0 < framePair L' L' A A' := by
    intro L L' hL hL' hpos
    obtain ⟨d, hd⟩ := exists_planeDet_eq_mul hV L L' hL
    obtain ⟨d', hd'⟩ := exists_planeDet_eq_mul hV L' L hL'
    unfold framePair at hpos ⊢
    rw [hd, hd]
    rw [hd', hd', hd, hd] at hpos
    have hd0 : d ≠ 0 := by
      rintro rfl
      simp at hpos
    have h1 : 0 < d * d := mul_self_pos.2 hd0
    have h2 : 0 ≤ d' * d' := mul_self_nonneg d'
    by_contra hn
    have hn' := not_lt.1 hn
    nlinarith
  exact ⟨key L₁ L₂ h₁ h₂, key L₂ L₁ h₂ h₁⟩

/-- The product of the determinants of two injective frames read through injective linear maps
does not vanish. -/
theorem framePair_ne_zero {L L' : V →L[ℝ] EuclideanSpace ℝ (Fin 2)} (hL : Injective L)
    (hL' : Injective L') {A A' : ℝ × ℝ →L[ℝ] V} (hA : Injective A) (hA' : Injective A') :
    framePair L L' A A' ≠ 0 := by
  have h1 := (injective_iff_planeDet_ne_zero (ContinuousLinearEquiv.refl ℝ _) (L.comp A)).1
    (hL.comp hA)
  have h2 := (injective_iff_planeDet_ne_zero (ContinuousLinearEquiv.refl ℝ _) (L'.comp A')).1
    (hL'.comp hA')
  exact mul_ne_zero h1 h2

/-- Multiplying the second vectors of two frames by `ε` and `ε'` multiplies the product of the
determinants by `ε * ε'`. -/
theorem framePair_comp_prod (L L' : V →L[ℝ] EuclideanSpace ℝ (Fin 2)) (A A' : ℝ × ℝ →L[ℝ] V)
    (ε ε' : ℝ) :
    framePair L L'
        (A.comp ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ε • ContinuousLinearMap.snd ℝ ℝ ℝ)))
        (A'.comp ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ε' • ContinuousLinearMap.snd ℝ ℝ ℝ))) =
      ε * ε' * framePair L L' A A' := by
  have h1 : ∀ (B : ℝ × ℝ →L[ℝ] V) (c : ℝ),
      B.comp ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (c • ContinuousLinearMap.snd ℝ ℝ ℝ)) (1, 0) =
        B (1, 0) := by
    intro B c
    simp
  have h2 : ∀ (B : ℝ × ℝ →L[ℝ] V) (c : ℝ),
      B.comp ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (c • ContinuousLinearMap.snd ℝ ℝ ℝ)) (0, 1) =
        c • B (0, 1) := by
    intro B c
    have e : ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (c • ContinuousLinearMap.snd ℝ ℝ ℝ))
        ((0, 1) : ℝ × ℝ) = c • ((0, 1) : ℝ × ℝ) := by
      ext <;> simp
    rw [ContinuousLinearMap.comp_apply, e, map_smul]
  unfold framePair
  rw [h1, h1, h2, h2, map_smul, map_smul]
  simp only [planeDet, PiLp.smul_apply, smul_eq_mul]
  ring

/-! ### The Jacobian along the axis of a map of the strip -/

/-- The Jacobian determinant at the point `(s, 0)` of the axis of a map of the strip into the
plane. -/
def axisJac (Q : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) : ℝ :=
  planeDet (fderiv ℝ Q (s, 0) (1, 0)) (fderiv ℝ Q (s, 0) (0, 1))

/-- The Jacobian determinant along the axis of a smooth map is continuous. -/
theorem continuousAt_axisJac {Q : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)} {s : ℝ}
    (hQ : ContDiffAt ℝ ∞ Q (s, 0)) : ContinuousAt (axisJac Q) s := by
  have h1 : ContinuousAt (fderiv ℝ Q) (s, 0) :=
    (hQ.fderiv_right (m := 0) (by simp)).continuousAt
  have h2 : ContinuousAt (fun s : ℝ => fderiv ℝ Q (s, 0)) s :=
    ContinuousAt.comp (g := fderiv ℝ Q) (f := fun s : ℝ => ((s, 0) : ℝ × ℝ)) h1
      (by fun_prop)
  have hc : ∀ (i : Fin 2) (v : ℝ × ℝ),
      ContinuousAt (fun s : ℝ => fderiv ℝ Q (s, 0) v i) s := fun i v =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.continuousAt.comp
      (h2.clm_apply continuousAt_const)
  exact ((hc 0 _).mul (hc 1 _)).sub ((hc 1 _).mul (hc 0 _))

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H' F]

/-- The product of the Jacobians along the axis of two maps of the strip into a surface, read in
a chart, is the product of the determinants of their frames read through the differentials of the
chart. -/
theorem axisJac_mul_axisJac {P P' : ℝ × ℝ → F} {ψ : F → EuclideanSpace ℝ (Fin 2)} {s : ℝ}
    (hP : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) J P (s, 0))
    (hP' : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) J P' (s, 0))
    (hψ : MDifferentiableAt J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ψ (P (s, 0)))
    (hψ' : MDifferentiableAt J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ψ (P' (s, 0))) :
    axisJac (fun x => ψ (P x)) s * axisJac (fun x => ψ (P' x)) s =
      framePair (V := E') (mfderiv J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ψ (P (s, 0)))
        (mfderiv J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ψ (P' (s, 0)))
        (mfderiv 𝓘(ℝ, ℝ × ℝ) J P (s, 0)) (mfderiv 𝓘(ℝ, ℝ × ℝ) J P' (s, 0)) := by
  have key : ∀ Q : ℝ × ℝ → F, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) J Q (s, 0) →
      MDifferentiableAt J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ψ (Q (s, 0)) →
      fderiv ℝ (fun x => ψ (Q x)) (s, 0) =
        (mfderiv J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ψ (Q (s, 0))).comp
          (mfderiv 𝓘(ℝ, ℝ × ℝ) J Q (s, 0)) := by
    intro Q hQ hψQ
    have hcomp : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (ψ ∘ Q) (s, 0) =
        (mfderiv J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ψ (Q (s, 0))).comp
          (mfderiv 𝓘(ℝ, ℝ × ℝ) J Q (s, 0)) := mfderiv_comp (s, 0) hψQ hQ
    rw [mfderiv_eq_fderiv] at hcomp
    exact hcomp
  unfold axisJac framePair
  rw [key P hP hψ, key P' hP' hψ']
  rfl

/-- Going once around: if a smooth map of the strip takes the same value at `(s + T, u)` and at
`(s, ε u)`, its differential at `(s + T, 0)` is its differential at `(s, 0)` composed with the
map `(x, y) ↦ (x, ε y)`. -/
theorem mfderiv_add_of_apply_add {P : ℝ × ℝ → F} (hP : ContMDiff 𝓘(ℝ, ℝ × ℝ) J ∞ P) {T ε : ℝ}
    (h : ∀ s u, P (s + T, u) = P (s, ε * u)) (s : ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ) J P (s + T, 0) : ℝ × ℝ →L[ℝ] E') =
      (mfderiv 𝓘(ℝ, ℝ × ℝ) J P (s, 0) : ℝ × ℝ →L[ℝ] E').comp
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ε • ContinuousLinearMap.snd ℝ ℝ ℝ)) := by
  set B : ℝ × ℝ → ℝ × ℝ := fun q => (q.1 - T, ε * q.2) with hB
  have hBd : HasFDerivAt B
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ε • ContinuousLinearMap.snd ℝ ℝ ℝ)) (s + T, 0) :=
    (hasFDerivAt_fst.sub_const T).prodMk (hasFDerivAt_snd.const_mul ε)
  have hBm : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) B (s + T, 0) :=
    hBd.differentiableAt.mdifferentiableAt
  have hBp : B (s + T, 0) = (s, 0) := by simp [hB]
  have hfd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) J P (B (s + T, 0)) := hP.mdifferentiableAt (by simp)
  have e0 : P ∘ B = P := by
    funext q
    rw [Function.comp_apply, hB]
    have := h (q.1 - T) q.2
    rw [sub_add_cancel] at this
    exact this.symm
  have hcomp := mfderiv_comp (s + T, 0) hfd hBm
  rw [e0, mfderiv_eq_fderiv, hBd.fderiv, hBp] at hcomp
  exact hcomp

/-- Along the axis, near a point where two smooth maps of the strip into a surface, immersed at
this point, both take values in the domain of a chart, the product of the determinants of their
frames read in the chart keeps its sign. -/
theorem eventually_framePair_pos_iff {P P' : ℝ × ℝ → F} (hP : ContMDiff 𝓘(ℝ, ℝ × ℝ) J ∞ P)
    (hP' : ContMDiff 𝓘(ℝ, ℝ × ℝ) J ∞ P') {ψ : F → EuclideanSpace ℝ (Fin 2)} {V : Set F}
    (hV : IsOpen V) (hψ : ContMDiffOn J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ ψ V)
    (hψi : ∀ y ∈ V, Injective (mfderiv J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ψ y)) {s : ℝ}
    (himm : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) J P (s, 0)))
    (himm' : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) J P' (s, 0)))
    (hs : P (s, 0) ∈ V) (hs' : P' (s, 0) ∈ V) :
    ∀ᶠ u in 𝓝 s,
      (0 < framePair (V := E') (mfderiv J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ψ (P (u, 0)))
          (mfderiv J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ψ (P' (u, 0)))
          (mfderiv 𝓘(ℝ, ℝ × ℝ) J P (u, 0)) (mfderiv 𝓘(ℝ, ℝ × ℝ) J P' (u, 0)) ↔
        0 < framePair (V := E') (mfderiv J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ψ (P (s, 0)))
          (mfderiv J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ψ (P' (s, 0)))
          (mfderiv 𝓘(ℝ, ℝ × ℝ) J P (s, 0)) (mfderiv 𝓘(ℝ, ℝ × ℝ) J P' (s, 0))) := by
  set f : ℝ → ℝ := fun u => axisJac (fun x => ψ (P x)) u * axisJac (fun x => ψ (P' x)) u with hf
  have haxis : Continuous fun u : ℝ => ((u, 0) : ℝ × ℝ) := by fun_prop
  have hmd : ∀ (Q : ℝ × ℝ → F), ContMDiff 𝓘(ℝ, ℝ × ℝ) J ∞ Q → ∀ u : ℝ, Q (u, 0) ∈ V →
      MDifferentiableAt J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ψ (Q (u, 0)) := fun Q _ u hu =>
    (hψ.contMDiffAt (hV.mem_nhds hu)).mdifferentiableAt (by simp)
  have hcd : ∀ (Q : ℝ × ℝ → F), ContMDiff 𝓘(ℝ, ℝ × ℝ) J ∞ Q → Q (s, 0) ∈ V →
      ContDiffAt ℝ ∞ (fun x => ψ (Q x)) (s, 0) := fun Q hQ hu =>
    contMDiffAt_iff_contDiffAt.1
      (ContMDiffAt.comp (g := ψ) (f := Q) (s, 0) (hψ.contMDiffAt (hV.mem_nhds hu)) (hQ (s, 0)))
  have hcont : ContinuousAt f s :=
    (continuousAt_axisJac (hcd P hP hs)).mul (continuousAt_axisJac (hcd P' hP' hs'))
  have hmem : ∀ᶠ u in 𝓝 s, P (u, 0) ∈ V ∧ P' (u, 0) ∈ V :=
    ((hP.continuous.comp haxis).continuousAt.eventually (hV.mem_nhds hs)).and
      ((hP'.continuous.comp haxis).continuousAt.eventually (hV.mem_nhds hs'))
  have heq : ∀ u : ℝ, P (u, 0) ∈ V → P' (u, 0) ∈ V →
      f u = framePair (V := E') (mfderiv J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ψ (P (u, 0)))
        (mfderiv J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ψ (P' (u, 0)))
        (mfderiv 𝓘(ℝ, ℝ × ℝ) J P (u, 0)) (mfderiv 𝓘(ℝ, ℝ × ℝ) J P' (u, 0)) := fun u hu hu' =>
    axisJac_mul_axisJac (hP.mdifferentiableAt (by simp)) (hP'.mdifferentiableAt (by simp))
      (hmd P hP u hu) (hmd P' hP' u hu')
  have hne : f s ≠ 0 := by
    rw [heq s hs hs']
    exact framePair_ne_zero (V := E')
      (L := mfderiv J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ψ (P (s, 0)))
      (L' := mfderiv J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ψ (P' (s, 0)))
      (A := mfderiv 𝓘(ℝ, ℝ × ℝ) J P (s, 0)) (A' := mfderiv 𝓘(ℝ, ℝ × ℝ) J P' (s, 0))
      (hψi _ hs) (hψi _ hs') himm himm'
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · filter_upwards [hmem, hcont.eventually (isOpen_Iio.mem_nhds hneg)] with u hu hfu
    rw [← heq u hu.1 hu.2, ← heq s hs hs']
    exact ⟨fun h => absurd h (not_lt.2 (le_of_lt hfu)), fun h => absurd h (not_lt.2 hneg.le)⟩
  · filter_upwards [hmem, hcont.eventually (isOpen_Ioi.mem_nhds hpos)] with u hu hfu
    rw [← heq u hu.1 hu.2, ← heq s hs hs']
    exact ⟨fun _ => hpos, fun _ => hfu⟩

/-! ### The type is determined by the shadow -/

/-- **The type of a band with immersed shadow.**  Let `P`, `P'` be smooth maps of the strip into
a surface, immersed at the points of the axis, such that going once around, that is adding `T` to
the first variable, multiplies the second variable by the sign `ε`, respectively `ε'`.  Suppose
that near every parameter the two maps agree on the axis, except at the parameters of a set over
which both curves on the axis lie in the domain `W` of a chart `φ` of the surface.  Then
`ε = ε'`: both maps are of the type of an annulus or both of the type of a Möbius band. -/
theorem eq_of_shift_of_eventuallyEq_or_mem [IsManifold J ∞ F] (hE' : Module.finrank ℝ E' = 2)
    {P P' : ℝ × ℝ → F} {T ε ε' : ℝ}
    (hP : ContMDiff 𝓘(ℝ, ℝ × ℝ) J ∞ P) (hP' : ContMDiff 𝓘(ℝ, ℝ × ℝ) J ∞ P')
    (hε : ε = 1 ∨ ε = -1) (hε' : ε' = 1 ∨ ε' = -1)
    (hper : ∀ s u, P (s + T, u) = P (s, ε * u)) (hper' : ∀ s u, P' (s + T, u) = P' (s, ε' * u))
    (himm : ∀ s, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) J P (s, 0)))
    (himm' : ∀ s, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) J P' (s, 0)))
    {φ : F → EuclideanSpace ℝ (Fin 2)} {W : Set F} (hW : IsOpen W)
    (hφ : ContMDiffOn J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ φ W)
    (hφi : ∀ y ∈ W, Injective (mfderiv J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) φ y))
    (hcov : ∀ s, (∀ᶠ s' in 𝓝 s, P' (s', 0) = P (s', 0)) ∨ (P (s, 0) ∈ W ∧ P' (s, 0) ∈ W)) :
    ε = ε' := by
  have : FiniteDimensional ℝ E' := Module.finite_of_finrank_pos (by rw [hE']; norm_num)
  have haxis : Continuous fun u : ℝ => ((u, 0) : ℝ × ℝ) := by fun_prop
  -- a linear identification of the model space of the surface with the plane
  have hdim : Module.finrank ℝ E' = Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [hE', finrank_euclideanSpace_fin]
  set Φ : E' ≃L[ℝ] EuclideanSpace ℝ (Fin 2) := ContinuousLinearEquiv.ofFinrankEq hdim with hΦ
  set A : ℝ → (ℝ × ℝ →L[ℝ] E') := fun u => mfderiv 𝓘(ℝ, ℝ × ℝ) J P (u, 0) with hA
  set A' : ℝ → (ℝ × ℝ →L[ℝ] E') := fun u => mfderiv 𝓘(ℝ, ℝ × ℝ) J P' (u, 0) with hA'
  -- the differential of a chart, and the two products of signs
  set dc : (F → EuclideanSpace ℝ (Fin 2)) → F → (E' →L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
    fun ψ y => mfderiv J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ψ y with hdc
  set ρ : ℝ → ℝ := fun u => framePair (Φ : E' →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (Φ : E' →L[ℝ] EuclideanSpace ℝ (Fin 2)) (A u) (A' u) with hρ
  set τ : (F → EuclideanSpace ℝ (Fin 2)) → ℝ → ℝ := fun ψ u =>
    framePair (dc ψ (P (u, 0))) (dc ψ (P' (u, 0))) (A u) (A' u) with hτ
  set U₁ : Set ℝ := {u | ∀ᶠ u' in 𝓝 u, P' (u', 0) = P (u', 0)} with hU₁
  set U₂ : Set ℝ := {u | P (u, 0) ∈ W ∧ P' (u, 0) ∈ W} with hU₂
  set Pos : ℝ → Prop := fun u => (u ∈ U₁ ∧ 0 < ρ u) ∨ (u ∈ U₂ ∧ 0 < τ φ u) with hPos
  -- where the curves agree, the sign can be read in every chart
  have hchart : ∀ u ∈ U₁, ∀ (ψ : F → EuclideanSpace ℝ (Fin 2)) (V : Set F),
      (∀ y ∈ V, Injective (mfderiv J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ψ y)) → P (u, 0) ∈ V →
      (0 < ρ u ↔ 0 < τ ψ u) := by
    intro u hu ψ V hψi huV
    have heq : P' (u, 0) = P (u, 0) := hu.self_of_nhds
    simp only [hρ, hτ, heq]
    exact framePair_pos_iff hE' Φ.injective (hψi _ huV) (A u) (A' u)
  have hPos₁ : ∀ u ∈ U₁, (Pos u ↔ 0 < ρ u) := by
    intro u hu
    constructor
    · rintro (⟨-, h⟩ | ⟨h2, h⟩)
      · exact h
      · exact (hchart u hu φ W hφi h2.1).2 h
    · exact fun h => Or.inl ⟨hu, h⟩
  have hPos₂ : ∀ u ∈ U₂, (Pos u ↔ 0 < τ φ u) := by
    intro u hu
    constructor
    · rintro (⟨h1, h⟩ | ⟨-, h⟩)
      · exact (hchart u h1 φ W hφi hu.1).1 h
      · exact h
    · exact fun h => Or.inr ⟨hu, h⟩
  -- the sign is locally constant
  have hloc : IsLocallyConstant Pos := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro u
    rcases hcov u with h1 | h2
    · -- a chart of the surface about the common point of the two curves
      set x₀ : F := P (u, 0) with hx₀
      set ψ : F → EuclideanSpace ℝ (Fin 2) := fun y => Φ (extChartAt J x₀ y) with hψdef
      set V : Set F := (extChartAt J x₀).source with hVdef
      have hV : IsOpen V := isOpen_extChartAt_source x₀
      have hext : ContMDiffOn J 𝓘(ℝ, E') ∞ (extChartAt J x₀) V := by
        rw [hVdef, extChartAt_source]
        exact contMDiffOn_extChartAt
      have hψ : ContMDiffOn J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ ψ V :=
        Φ.contDiff.contMDiff.comp_contMDiffOn hext
      have hψi : ∀ y ∈ V, Injective (mfderiv J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ψ y) := by
        intro y hy
        have hcomp : mfderiv J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (Φ ∘ extChartAt J x₀) y =
            (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) Φ (extChartAt J x₀ y)).comp
              (mfderiv J 𝓘(ℝ, E') (extChartAt J x₀) y) :=
          mfderiv_comp y Φ.mdifferentiableAt
            ((hext.contMDiffAt (hV.mem_nhds hy)).mdifferentiableAt (by simp))
        have hψe : ψ = Φ ∘ extChartAt J x₀ := rfl
        rw [hψe, hcomp, ContinuousLinearEquiv.mfderiv_eq]
        exact Φ.injective.comp (isInvertible_mfderiv_extChartAt hy).injective
      have huV : P (u, 0) ∈ V := mem_extChartAt_source x₀
      have huV' : P' (u, 0) ∈ V := by
        rw [h1.self_of_nhds]
        exact huV
      have hev := eventually_framePair_pos_iff hP hP' hV hψ hψi (himm u) (himm' u) huV huV'
      filter_upwards [h1.eventually_nhds, hev,
        (hP.continuous.comp haxis).continuousAt.eventually (hV.mem_nhds huV)] with u' hu' hsign
        hu'V
      refine propext ?_
      rw [hPos₁ u' hu', hPos₁ u h1, hchart u' hu' ψ V hψi hu'V, hchart u h1 ψ V hψi huV]
      exact hsign
    · have hev := eventually_framePair_pos_iff hP hP' hW hφ hφi (himm u) (himm' u) h2.1 h2.2
      filter_upwards [hev,
        (hP.continuous.comp haxis).continuousAt.eventually (hW.mem_nhds h2.1),
        (hP'.continuous.comp haxis).continuousAt.eventually (hW.mem_nhds h2.2)] with u' hsign
        hu'W hu'W'
      refine propext ?_
      rw [hPos₂ u' ⟨hu'W, hu'W'⟩, hPos₂ u h2]
      exact hsign
  -- going once around
  have hP0 : ∀ u, P (u + T, 0) = P (u, 0) := fun u => by
    have := hper u 0
    rwa [mul_zero] at this
  have hP0' : ∀ u, P' (u + T, 0) = P' (u, 0) := fun u => by
    have := hper' u 0
    rwa [mul_zero] at this
  have hAT : ∀ u, A (u + T) = (A u).comp
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ε • ContinuousLinearMap.snd ℝ ℝ ℝ)) := fun u =>
    mfderiv_add_of_apply_add hP hper u
  have hAT' : ∀ u, A' (u + T) = (A' u).comp
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ε' • ContinuousLinearMap.snd ℝ ℝ ℝ)) := fun u =>
    mfderiv_add_of_apply_add hP' hper' u
  have hconst : Pos (0 + T) = Pos 0 := hloc.apply_eq_of_preconnectedSpace _ _
  -- a nonzero number whose sign is kept by the multiplication by `ε * ε'`
  have key : ∃ r : ℝ, r ≠ 0 ∧ (0 < ε * ε' * r ↔ 0 < r) := by
    rcases hcov 0 with h1 | h2
    · have h1T : (0 : ℝ) + T ∈ U₁ := by
        have ht : Tendsto (fun v : ℝ => v - T) (𝓝 (0 + T)) (𝓝 0) := by
          have hc : Continuous fun v : ℝ => v - T := by fun_prop
          simpa using hc.tendsto (0 + T)
        filter_upwards [ht.eventually h1] with v hv
        have e1 := hP0 (v - T)
        have e2 := hP0' (v - T)
        rw [sub_add_cancel] at e1 e2
        rw [e1, e2, hv]
      refine ⟨ρ 0, framePair_ne_zero Φ.injective Φ.injective (himm 0) (himm' 0), ?_⟩
      have e : ρ (0 + T) = ε * ε' * ρ 0 := by
        simp only [hρ]
        rw [hAT, hAT', framePair_comp_prod]
      rw [← e, ← hPos₁ _ h1T, ← hPos₁ _ h1, hconst]
    · have h2T : (0 : ℝ) + T ∈ U₂ := by
        show P (0 + T, 0) ∈ W ∧ P' (0 + T, 0) ∈ W
        rw [hP0, hP0']
        exact h2
      refine ⟨τ φ 0, framePair_ne_zero (V := E') (L := dc φ (P (0, 0))) (L' := dc φ (P' (0, 0)))
        (A := A 0) (A' := A' 0) (hφi _ h2.1) (hφi _ h2.2) (himm 0) (himm' 0), ?_⟩
      have e : τ φ (0 + T) = ε * ε' * τ φ 0 := by
        simp only [hτ]
        rw [hAT, hAT', hP0, hP0', framePair_comp_prod]
      rw [← e, ← hPos₂ _ h2T, ← hPos₂ _ h2, hconst]
  obtain ⟨r, hr, hiff⟩ := key
  rcases hε with rfl | rfl <;> rcases hε' with rfl | rfl
  · rfl
  · exfalso
    rcases lt_or_gt_of_ne hr with h | h
    · have := hiff.1 (by linarith)
      linarith
    · have := hiff.2 h
      linarith
  · exfalso
    rcases lt_or_gt_of_ne hr with h | h
    · have := hiff.1 (by linarith)
      linarith
    · have := hiff.2 h
      linarith
  · rfl

end Diagram.MarkedRealization

namespace Diagram.MarkedDiagram

variable {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {J : ModelWithCorners ℝ E' H'} {F : Type*} [TopologicalSpace F] [ChartedSpace H' F]
  [IsManifold J ∞ F] {n : ℕ} {D D' : MarkedDiagram J F n} {o : Manifold.Orientation I M}
  {p : M → F} {b b' : Fin n → ℝ × ℝ → M}

/-- **The types of the bands are determined by the diagram, up to changes in a chart.**  Let the
families of bands `b` and `b'` realise the marked diagrams `D` and `D'` on a surface, and suppose
that near every parameter the curves of `D` and `D'` agree, except at the parameters of a set
over which both curves lie in the domain `W` of a chart `φ` of the surface.  Then the `i`-th
bands of `b` and `b'` are both annuli or both Möbius bands. -/
theorem IsRealizationBand.sameType_of_eventuallyEq_or_mem (hb : IsRealizationBand D o p b)
    (hb' : IsRealizationBand D' o p b') (hp : ContMDiff I J ∞ p)
    (hE' : Module.finrank ℝ E' = 2) {φ : F → EuclideanSpace ℝ (Fin 2)} {W : Set F}
    (hW : IsOpen W) (hφ : ContMDiffOn J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ φ W)
    (hφi : ∀ y ∈ W, Injective (mfderiv J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) φ y))
    (hcov : ∀ i u, (∀ᶠ u' in 𝓝 u, D' i u' = D i u') ∨ (D i u ∈ W ∧ D' i u ∈ W)) :
    SameType b b' := by
  intro i
  -- the shadows of the two bands
  have hsm : ∀ {X : MarkedDiagram J F n} {c : Fin n → ℝ × ℝ → M}, IsRealizationBand X o p c →
      ContMDiff 𝓘(ℝ, ℝ × ℝ) J ∞ (fun x => p (c i x)) := fun hc => hp.comp (hc.1.1 i)
  have himm : ∀ {X : MarkedDiagram J F n} {c : Fin n → ℝ × ℝ → M}, IsRealizationBand X o p c →
      ∀ s, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) J (fun x => p (c i x)) (s, 0)) := fun hc s =>
    hc.2.2.1 i s 0 (by simp)
  have hcovP : ∀ s, (∀ᶠ s' in 𝓝 s, p (b' i (s', 0)) = p (b i (s', 0))) ∨
      (p (b i (s, 0)) ∈ W ∧ p (b' i (s, 0)) ∈ W) := by
    intro s
    simp only [hb.2.1, hb'.2.1]
    exact hcov i s
  -- the signs of the two bands agree
  have key : ∀ ε ε' : ℝ, ε = 1 ∨ ε = -1 → ε' = 1 ∨ ε' = -1 →
      (∀ s u, b i (s + 2 * Real.pi, u) = b i (s, ε * u)) →
      (∀ s u, b' i (s + 2 * Real.pi, u) = b' i (s, ε' * u)) → ε = ε' := fun ε ε' hε hε' h h' =>
    MarkedRealization.eq_of_shift_of_eventuallyEq_or_mem hE' (hsm hb) (hsm hb') hε hε'
      (fun s u => congrArg p (h s u)) (fun s u => congrArg p (h' s u)) (himm hb) (himm hb') hW hφ
      hφi hcovP
  -- a band is not both an annulus and a Möbius band
  have excl : ∀ {X : MarkedDiagram J F n} {c : Fin n → ℝ × ℝ → M}, IsRealizationBand X o p c →
      (∀ s u, c i (s + 2 * Real.pi, u) = c i (s, u)) →
      (∀ s u, c i (s + 2 * Real.pi, u) = c i (s, -u)) → False := by
    intro X c hc h h'
    have h1 : (1 : ℝ) = -1 :=
      MarkedRealization.eq_of_shift_of_eventuallyEq_or_mem hE' (hsm hc) (hsm hc) (Or.inl rfl)
        (Or.inr rfl) (fun s u => by rw [one_mul]; exact congrArg p (h s u))
        (fun s u => by rw [neg_one_mul]; exact congrArg p (h' s u)) (himm hc) (himm hc) hW hφ hφi
        (fun s => Or.inl (Eventually.of_forall fun _ => rfl))
    norm_num at h1
  rcases hb.1.2.1 i with h | h <;> rcases hb'.1.2.1 i with h' | h'
  · exact ⟨fun _ => h', fun _ => h⟩
  · have h1 := key 1 (-1) (Or.inl rfl) (Or.inr rfl) (fun s u => by rw [one_mul]; exact h s u)
      (fun s u => by rw [neg_one_mul]; exact h' s u)
    norm_num at h1
  · have h1 := key (-1) 1 (Or.inr rfl) (Or.inl rfl) (fun s u => by rw [neg_one_mul]; exact h s u)
      (fun s u => by rw [one_mul]; exact h' s u)
    norm_num at h1
  · exact ⟨fun hper => (excl hb hper h).elim, fun hper => (excl hb' hper h').elim⟩

/-- **The types of the bands do not change in a move.**  Let the families of bands `b` and `b'`
realise marked diagrams `D` and `D'` whose curves agree near every parameter, except at the
parameters of a set over which both curves lie in the domain of one smooth chart `e` of the
surface.  Then `b` and `b'` have the same types. -/
theorem IsRealizationBand.sameType_of_chart (hb : IsRealizationBand D o p b)
    (hb' : IsRealizationBand D' o p b') (hp : ContMDiff I J ∞ p)
    (hE' : Module.finrank ℝ E' = 2) {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    (he : ContMDiffOn J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ e e.source)
    (he' : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ e.symm e.target)
    (hcov : ∀ i u, (∀ᶠ u' in 𝓝 u, D' i u' = D i u') ∨ (D i u ∈ e.source ∧ D' i u ∈ e.source)) :
    SameType b b' :=
  hb.sameType_of_eventuallyEq_or_mem hb' hp hE' e.open_source he
    (fun _ hy => injective_mfderiv_chart he he' hy) hcov

end Diagram.MarkedDiagram
