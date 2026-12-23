/-
A band direction along a closed curve whose shadow on a surface is immersed.
-/
import Canon.Diagram.Plane
import Canon.Lemmas.Diagram.MarkedRealization.Angle
import Canon.Lemmas.Diagram.MarkedRealization.ThinBand

/-!
# Directions with immersed shadow along a closed curve

Let `Ξ : ℝ × ℝ × ℝ → F` be a smooth map into a surface which has period `T` in the first
variable, is a submersion along the axis `ℝ × {0} × {0}` and restricts to an immersed curve on
the axis.  At every parameter `s` exactly one line of directions `(a, b)` normal to the axis is
collapsed by the differential of `Ξ` onto the tangent line of the curve.  The main result,
`Diagram.MarkedRealization.exists_contDiff_direction`, gives a smooth angle `φ` such that the
strip `(s, u) ↦ Ξ (s, u cos φ(s), u sin φ(s))` is immersed along the axis, and such that the
unit vector `(cos φ, sin φ)` is multiplied by a sign after one period.

In the application `Ξ` is the projection of a tubular map around a closed curve in an
`I`-bundle over `F`; the strip is then a germ of a band around the curve whose projection is
immersed, and the sign tells an annulus from a Möbius band.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Diagram.MarkedRealization

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H' F]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {P' : Type*} [NormedAddCommGroup P'] [NormedSpace ℝ P']

/-- The linear map `(x, y) ↦ (x, a y, b y)` of the plane onto the plane spanned by the axis and
the direction `(a, b)` normal to it. -/
def planeEmb (a b : ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    ((a • ContinuousLinearMap.snd ℝ ℝ ℝ).prod (b • ContinuousLinearMap.snd ℝ ℝ ℝ))

/-- The map `planeEmb a b` sends the point `(x, y)` of the plane to `(x, a * y, b * y)`. -/
theorem planeEmb_apply (a b : ℝ) (q : ℝ × ℝ) : planeEmb a b q = (q.1, a * q.2, b * q.2) :=
  rfl

/-- A linear map from the plane to a two-dimensional space is injective exactly when the images
of the two basis vectors, read in coordinates, have nonzero determinant. -/
theorem injective_iff_planeDet_ne_zero (Λ : E' ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
    (L : ℝ × ℝ →L[ℝ] E') :
    Function.Injective L ↔ Diagram.planeDet (Λ (L (1, 0))) (Λ (L (0, 1))) ≠ 0 := by
  set u : EuclideanSpace ℝ (Fin 2) := Λ (L (1, 0)) with hu
  set v : EuclideanSpace ℝ (Fin 2) := Λ (L (0, 1)) with hv
  have hL : ∀ x y : ℝ, Λ (L (x, y)) = x • u + y • v := by
    intro x y
    have e : ((x, y) : ℝ × ℝ) = x • ((1, 0) : ℝ × ℝ) + y • ((0, 1) : ℝ × ℝ) := by
      ext <;> simp
    rw [e, map_add, map_smul, map_smul, map_add, map_smul, map_smul]
  have hcoord : ∀ (x y : ℝ) (k : Fin 2), (x • u + y • v) k = x * u k + y * v k := by
    intro x y k
    simp
  unfold Diagram.planeDet
  constructor
  · intro hinj hdet
    have h1 : Λ (L (v 1, -(u 1))) = 0 := by
      rw [hL]
      ext k
      fin_cases k
      · rw [hcoord]
        simp only [Fin.zero_eta, PiLp.zero_apply]
        linarith
      · rw [hcoord]
        simp only [Fin.mk_one, PiLp.zero_apply]
        ring
    have h2 : Λ (L (v 0, -(u 0))) = 0 := by
      rw [hL]
      ext k
      fin_cases k
      · rw [hcoord]
        simp only [Fin.zero_eta, PiLp.zero_apply]
        ring
      · rw [hcoord]
        simp only [Fin.mk_one, PiLp.zero_apply]
        linarith
    have h1' : ((v 1, -(u 1)) : ℝ × ℝ) = 0 := by
      apply hinj
      rw [map_zero]
      exact Λ.injective (by rw [h1, map_zero])
    have h2' : ((v 0, -(u 0)) : ℝ × ℝ) = 0 := by
      apply hinj
      rw [map_zero]
      exact Λ.injective (by rw [h2, map_zero])
    have hu0 : u 0 = 0 := by simpa using (Prod.mk.inj h2').2
    have hu1 : u 1 = 0 := by simpa using (Prod.mk.inj h1').2
    have hu' : u = 0 := by
      ext k
      fin_cases k
      · simpa using hu0
      · simpa using hu1
    have h3 : ((1, 0) : ℝ × ℝ) = 0 := by
      apply hinj
      rw [map_zero]
      exact Λ.injective (by rw [← hu, hu', map_zero])
    have := (Prod.mk.inj h3).1
    norm_num at this
  · intro hdet
    rw [injective_iff_map_eq_zero]
    rintro ⟨x, y⟩ hxy
    have h0 : x • u + y • v = 0 := by rw [← hL, hxy, map_zero]
    have e0 : x * u 0 + y * v 0 = 0 := by rw [← hcoord, h0]; rfl
    have e1 : x * u 1 + y * v 1 = 0 := by rw [← hcoord, h0]; rfl
    have hx : x * (u 0 * v 1 - u 1 * v 0) = 0 := by linear_combination v 1 * e0 - v 0 * e1
    have hy : y * (u 0 * v 1 - u 1 * v 0) = 0 := by linear_combination u 0 * e1 - u 1 * e0
    have hx0 : x = 0 := (mul_eq_zero.1 hx).resolve_right hdet
    have hy0 : y = 0 := (mul_eq_zero.1 hy).resolve_right hdet
    rw [hx0, hy0]
    rfl

/-- The differential of a composition `Ξ ∘ κ`, where `κ` is a map of normed spaces, is injective
at a point exactly when the differential of `Ξ` composed with the derivative of `κ` is. -/
theorem injective_mfderiv_comp_iff_of_hasFDerivAt {Ξ : P' → F} {κ : P → P'} {L : P →L[ℝ] P'}
    {x : P} {y : P'} (hy : κ x = y) (hΞ : MDifferentiableAt 𝓘(ℝ, P') J Ξ y)
    (hκ : HasFDerivAt κ L x) :
    Function.Injective (mfderiv 𝓘(ℝ, P) J (fun q => Ξ (κ q)) x) ↔
      Function.Injective ((mfderiv 𝓘(ℝ, P') J Ξ y).comp L) := by
  subst hy
  have hκm : MDifferentiableAt 𝓘(ℝ, P) 𝓘(ℝ, P') κ x := hκ.differentiableAt.mdifferentiableAt
  have hcomp : mfderiv 𝓘(ℝ, P) J (fun q => Ξ (κ q)) x =
      (mfderiv 𝓘(ℝ, P') J Ξ (κ x)).comp (mfderiv 𝓘(ℝ, P) 𝓘(ℝ, P') κ x) :=
    mfderiv_comp x hΞ hκm
  rw [hcomp, mfderiv_eq_fderiv, hκ.fderiv]
  exact Iff.rfl

variable [IsManifold J ∞ F]

/-- The derivative of a smooth map from a normed space into a manifold, read in a chart of the
target, is onto as soon as the differential of the map is. -/
theorem surjective_fderiv_extChartAt_comp {f : P → F} (hf : ContMDiff 𝓘(ℝ, P) J ∞ f) (y : F)
    {x : P} (hx : f x ∈ (extChartAt J y).source)
    (h : Function.Surjective (mfderiv 𝓘(ℝ, P) J f x)) :
    Function.Surjective (fderiv ℝ (extChartAt J y ∘ f) x) := by
  have hfd : MDifferentiableAt 𝓘(ℝ, P) J f x := (hf.mdifferentiable (by simp)) x
  have hcd : MDifferentiableAt J 𝓘(ℝ, E') (extChartAt J y) (f x) :=
    mdifferentiableAt_extChartAt (by rwa [extChartAt_source] at hx)
  have hcomp := mfderiv_comp x hcd hfd
  rw [mfderiv_eq_fderiv] at hcomp
  rw [hcomp]
  have hinv := isInvertible_mfderiv_extChartAt (I := J) hx
  exact hinv.bijective.2.comp h

/-- **A band direction with immersed shadow.**  Let `Ξ : ℝ × ℝ × ℝ → F` be a smooth map into a
surface, of period `T` in the first variable, whose differential is onto along the axis and
whose restriction to the axis is an immersed curve.  Then there is a smooth angle `φ` such that
the strip `(s, u) ↦ Ξ (s, u cos φ(s), u sin φ(s))` has injective differential along the axis;
after one period the unit vector `(cos φ, sin φ)` is multiplied by a sign `σ`. -/
theorem exists_contDiff_direction (hE' : Module.finrank ℝ E' = 2) {Ξ : ℝ × ℝ × ℝ → F} {T : ℝ}
    (hΞ : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) J ∞ Ξ) (hper : ∀ s t r, Ξ (s + T, t, r) = Ξ (s, t, r))
    (hsurj : ∀ s, Function.Surjective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) J Ξ (s, 0, 0)))
    (himm : ∀ s, Function.Injective (mfderiv 𝓘(ℝ, ℝ) J (fun t => Ξ (t, 0, 0)) s)) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧
      (∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ s, Real.cos (φ (s + T)) = σ * Real.cos (φ s) ∧
        Real.sin (φ (s + T)) = σ * Real.sin (φ s)) ∧
      ∀ s, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) J
        (fun x : ℝ × ℝ => Ξ (x.1, x.2 * Real.cos (φ x.1), x.2 * Real.sin (φ x.1))) (s, 0)) := by
  have : FiniteDimensional ℝ E' := Module.finite_of_finrank_pos (by omega)
  obtain ⟨Λ⟩ : Nonempty (E' ≃L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
    FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq (by simp [hE'])
  have hΞd : ∀ x, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) J Ξ x := fun x =>
    hΞ.mdifferentiableAt (by simp)
  have hfab : ∀ a b : ℝ, ContMDiff 𝓘(ℝ, ℝ × ℝ) J ∞ (fun q : ℝ × ℝ => Ξ (planeEmb a b q)) :=
    fun a b => hΞ.comp (planeEmb a b).contMDiff
  -- the directions collapsed onto the tangent line of the curve
  set Bad : ℝ → ℝ → ℝ → Prop := fun s a b =>
    ¬ Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) J (fun q : ℝ × ℝ => Ξ (planeEmb a b q)) (s, 0))
    with hBad
  have hloc : ∀ s₁ : ℝ, ∃ U ∈ 𝓝 s₁, ∃ P Q : ℝ → ℝ, ContDiffOn ℝ ∞ P U ∧ ContDiffOn ℝ ∞ Q U ∧
      ∀ s ∈ U, (P s ≠ 0 ∨ Q s ≠ 0) ∧ ∀ a b, Bad s a b ↔ a * P s + b * Q s = 0 := by
    intro s₁
    set y : F := Ξ (s₁, 0, 0) with hy
    set W : Set (ℝ × ℝ × ℝ) := Ξ ⁻¹' (extChartAt J y).source with hWdef
    have hW : IsOpen W := Skein.isOpen_preimage_extChartAt_source hΞ.continuous y
    set ξ : ℝ × ℝ × ℝ → E' := extChartAt J y ∘ Ξ with hξ
    have hξW : ContDiffOn ℝ ∞ ξ W := Skein.contDiffOn_extChartAt_comp hΞ y
    set ι : ℝ → ℝ × ℝ × ℝ := fun s => (s, 0, 0) with hι
    have hιc : ContDiff ℝ ∞ ι := contDiff_id.prodMk contDiff_const
    have hιd : ∀ s, HasFDerivAt ι ((ContinuousLinearMap.id ℝ ℝ).prod 0) s := fun s =>
      (hasFDerivAt_id s).prodMk (hasFDerivAt_const ((0 : ℝ), (0 : ℝ)) s)
    set U : Set ℝ := ι ⁻¹' W with hUdef
    have hU : IsOpen U := hW.preimage hιc.continuous
    have hs₁ : s₁ ∈ U := mem_extChartAt_source (I := J) y
    have hdξ : ContDiffOn ℝ ∞ (fderiv ℝ ξ) W := hξW.fderiv_of_isOpen hW (by simp)
    have hcol : ∀ v : ℝ × ℝ × ℝ, ContDiffOn ℝ ∞ (fun s => Λ (fderiv ℝ ξ (ι s) v)) U := by
      intro v
      have h1 : ContDiffOn ℝ ∞ (fun s => fderiv ℝ ξ (ι s)) U :=
        hdξ.comp hιc.contDiffOn (fun s hs => hs)
      have h2 : ContDiffOn ℝ ∞ (fun s => fderiv ℝ ξ (ι s) v) U := h1.clm_apply contDiffOn_const
      exact Λ.contDiff.comp_contDiffOn h2
    have hcoord : ∀ (v : ℝ × ℝ × ℝ) (k : Fin 2),
        ContDiffOn ℝ ∞ (fun s => Λ (fderiv ℝ ξ (ι s) v) k) U := by
      intro v k
      exact (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.comp_contDiffOn
        (hcol v)
    set A : ℝ → EuclideanSpace ℝ (Fin 2) := fun s => Λ (fderiv ℝ ξ (ι s) (1, 0, 0)) with hA
    set B : ℝ → EuclideanSpace ℝ (Fin 2) := fun s => Λ (fderiv ℝ ξ (ι s) (0, 1, 0)) with hB
    set C : ℝ → EuclideanSpace ℝ (Fin 2) := fun s => Λ (fderiv ℝ ξ (ι s) (0, 0, 1)) with hC
    have hdetAdd : ∀ (u v w : EuclideanSpace ℝ (Fin 2)) (a b : ℝ),
        Diagram.planeDet u (a • v + b • w) =
          a * Diagram.planeDet u v + b * Diagram.planeDet u w := by
      intro u v w a b
      unfold Diagram.planeDet
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    refine ⟨U, hU.mem_nhds hs₁, fun s => Diagram.planeDet (A s) (B s),
      fun s => Diagram.planeDet (A s) (C s), ?_, ?_, ?_⟩
    · unfold Diagram.planeDet
      exact ((hcoord _ 0).mul (hcoord _ 1)).sub ((hcoord _ 1).mul (hcoord _ 0))
    · unfold Diagram.planeDet
      exact ((hcoord _ 0).mul (hcoord _ 1)).sub ((hcoord _ 1).mul (hcoord _ 0))
    · intro s hs
      have hsW : Ξ (s, 0, 0) ∈ (extChartAt J y).source := hs
      have hξd : DifferentiableAt ℝ ξ (ι s) :=
        ((hξW.contDiffAt (hW.mem_nhds hs)).differentiableAt (by simp))
      set L : ℝ × ℝ × ℝ →L[ℝ] E' := fderiv ℝ ξ (ι s) with hL
      have hLv : ∀ x y z : ℝ, Λ (L (x, y, z)) = x • A s + y • B s + z • C s := by
        intro x y z
        have e : ((x, y, z) : ℝ × ℝ × ℝ) = x • ((1, 0, 0) : ℝ × ℝ × ℝ) +
            y • ((0, 1, 0) : ℝ × ℝ × ℝ) + z • ((0, 0, 1) : ℝ × ℝ × ℝ) := by
          ext <;> simp
        rw [e]
        simp only [map_add, map_smul, hA, hB, hC]
        rfl
      have hkey : ∀ a b, Bad s a b ↔
          a * Diagram.planeDet (A s) (B s) + b * Diagram.planeDet (A s) (C s) = 0 := by
        intro a b
        have hmem : (fun q : ℝ × ℝ => Ξ (planeEmb a b q)) (s, 0) ∈ (extChartAt J y).source := by
          simpa [planeEmb_apply] using hsW
        have h1 := Skein.injective_mfderiv_iff_fderiv_extChartAt_comp (hfab a b) y hmem
        have hι0 : planeEmb a b (s, 0) = ι s := by simp [planeEmb_apply, hι]
        have h2 : fderiv ℝ (extChartAt J y ∘ fun q : ℝ × ℝ => Ξ (planeEmb a b q)) (s, 0) =
            L.comp (planeEmb a b) := by
          have hd : HasFDerivAt ξ L (planeEmb a b (s, 0)) := by
            rw [hι0]
            exact hξd.hasFDerivAt
          exact (hd.comp (s, 0) (planeEmb a b).hasFDerivAt).fderiv
        have h3 := injective_iff_planeDet_ne_zero Λ (L.comp (planeEmb a b))
        have h4 : Diagram.planeDet (Λ ((L.comp (planeEmb a b)) (1, 0)))
            (Λ ((L.comp (planeEmb a b)) (0, 1))) =
            a * Diagram.planeDet (A s) (B s) + b * Diagram.planeDet (A s) (C s) := by
          have e1 : Λ ((L.comp (planeEmb a b)) (1, 0)) = A s := by
            simp [planeEmb_apply, hA, hL]
          have e2 : Λ ((L.comp (planeEmb a b)) (0, 1)) = a • B s + b • C s := by
            have := hLv 0 a b
            simpa [planeEmb_apply] using this
          rw [e1, e2, hdetAdd]
        rw [h4] at h3
        simp only [hBad]
        rw [h1, h2, h3, not_not]
      refine ⟨?_, hkey⟩
      by_contra hPQ
      rw [not_or, not_not, not_not] at hPQ
      obtain ⟨hP0, hQ0⟩ := hPQ
      simp only at hP0 hQ0
      -- the differential is onto, so the tangent vector of the curve would vanish
      have hLsurj : Function.Surjective L :=
        surjective_fderiv_extChartAt_comp hΞ y hsW (hsurj s)
      obtain ⟨v, hv⟩ := hLsurj (Λ.symm !₂[-(A s 1), A s 0])
      have hdet0 : Diagram.planeDet (A s) (Λ (L v)) = 0 := by
        obtain ⟨x, y', z⟩ := v
        have e : Diagram.planeDet (A s) (x • A s + y' • B s + z • C s) =
            y' * Diagram.planeDet (A s) (B s) + z * Diagram.planeDet (A s) (C s) := by
          unfold Diagram.planeDet
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          ring
        rw [hLv, e, hP0, hQ0]
        ring
      rw [hv, ContinuousLinearEquiv.apply_symm_apply] at hdet0
      have hsq : A s 0 * A s 0 + A s 1 * A s 1 = 0 := by
        unfold Diagram.planeDet at hdet0
        simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one] at hdet0
        linarith
      have hA0 : A s 0 = 0 := by nlinarith [mul_self_nonneg (A s 0), mul_self_nonneg (A s 1)]
      have hA1 : A s 1 = 0 := by nlinarith [mul_self_nonneg (A s 0), mul_self_nonneg (A s 1)]
      have hAs : A s = 0 := by
        ext k
        fin_cases k
        · simpa using hA0
        · simpa using hA1
      have hL0 : L (1, 0, 0) = 0 := Λ.injective (by rw [map_zero]; exact hAs)
      -- but the curve is immersed
      have hg : ContMDiff 𝓘(ℝ, ℝ) J ∞ (fun t : ℝ => Ξ (t, 0, 0)) :=
        hΞ.comp (contMDiff_iff_contDiff.2 hιc)
      have h1 := (Skein.injective_mfderiv_iff_fderiv_extChartAt_comp hg y hsW).1 (himm s)
      have h2 : fderiv ℝ (extChartAt J y ∘ fun t : ℝ => Ξ (t, 0, 0)) s =
          L.comp ((ContinuousLinearMap.id ℝ ℝ).prod 0) :=
        (hξd.hasFDerivAt.comp s (hιd s)).fderiv
      rw [h2] at h1
      have h3 : (1 : ℝ) = 0 := by
        apply h1
        rw [map_zero]
        exact hL0
      exact one_ne_zero h3
  have hper' : ∀ s a b, Bad (s + T) a b ↔ Bad s a b := by
    intro s a b
    have hp1 : ∀ x : ℝ × ℝ, (fun q : ℝ × ℝ => Ξ (planeEmb a b q)) (x + (T, 0)) =
        (fun q : ℝ × ℝ => Ξ (planeEmb a b q)) x := by
      intro x
      simp only [planeEmb_apply, Prod.fst_add, Prod.snd_add, add_zero]
      exact hper _ _ _
    have hp2 : ∀ x : ℝ × ℝ, (fun q : ℝ × ℝ => Ξ (planeEmb a b q)) (x + (-T, 0)) =
        (fun q : ℝ × ℝ => Ξ (planeEmb a b q)) x := by
      intro x
      simp only [planeEmb_apply, Prod.fst_add, Prod.snd_add, add_zero]
      have := hper (x.1 + -T) (a * x.2) (b * x.2)
      rw [neg_add_cancel_right] at this
      exact this.symm
    have e1 : ((s, 0) : ℝ × ℝ) + (T, 0) = (s + T, 0) := by simp
    have e2 : ((s + T, 0) : ℝ × ℝ) + (-T, 0) = (s, 0) := by simp
    simp only [hBad]
    rw [not_iff_not]
    constructor
    · intro h
      have := Skein.injective_mfderiv_add_of_periodic (hfab a b) hp2 h
      rwa [e2] at this
    · intro h
      have := Skein.injective_mfderiv_add_of_periodic (hfab a b) hp1 h
      rwa [e1] at this
  obtain ⟨φ, hφ, hσ, hgood⟩ := exists_contDiff_angle hloc hper'
  refine ⟨φ, hφ, hσ, fun s => ?_⟩
  have hg := hgood s
  simp only [hBad, not_not] at hg
  rw [injective_mfderiv_comp_iff_of_hasFDerivAt (y := (s, 0, 0)) (by simp [planeEmb_apply])
    (hΞd _) (planeEmb _ _).hasFDerivAt] at hg
  have hcos : HasFDerivAt (fun x : ℝ × ℝ => x.2 * Real.cos (φ x.1))
      (Real.cos (φ s) • ContinuousLinearMap.snd ℝ ℝ ℝ) (s, 0) := by
    have hd : DifferentiableAt ℝ (fun x : ℝ × ℝ => Real.cos (φ x.1)) (s, 0) :=
      ((Real.contDiff_cos.comp (hφ.comp contDiff_fst)).differentiable (by simp)).differentiableAt
    have h := (hasFDerivAt_snd (𝕜 := ℝ) (p := ((s, 0) : ℝ × ℝ))).fun_mul hd.hasFDerivAt
    simpa using h
  have hsin : HasFDerivAt (fun x : ℝ × ℝ => x.2 * Real.sin (φ x.1))
      (Real.sin (φ s) • ContinuousLinearMap.snd ℝ ℝ ℝ) (s, 0) := by
    have hd : DifferentiableAt ℝ (fun x : ℝ × ℝ => Real.sin (φ x.1)) (s, 0) :=
      ((Real.contDiff_sin.comp (hφ.comp contDiff_fst)).differentiable (by simp)).differentiableAt
    have h := (hasFDerivAt_snd (𝕜 := ℝ) (p := ((s, 0) : ℝ × ℝ))).fun_mul hd.hasFDerivAt
    simpa using h
  have hκ : HasFDerivAt
      (fun x : ℝ × ℝ => (x.1, x.2 * Real.cos (φ x.1), x.2 * Real.sin (φ x.1)))
      (planeEmb (Real.cos (φ s)) (Real.sin (φ s))) (s, 0) :=
    (hasFDerivAt_fst (𝕜 := ℝ) (p := ((s, 0) : ℝ × ℝ))).prodMk (hcos.prodMk hsin)
  exact (injective_mfderiv_comp_iff_of_hasFDerivAt (y := (s, 0, 0)) (by simp) (hΞd _) hκ).2 hg

end Diagram.MarkedRealization
