import Canon.Geometry.Manifold.Bordism.OpenClosed
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

universe u v

namespace OpenClosedCobordism

open Set Manifold Topology
open scoped ContDiff

local notation "𝓠" m:max => modelWithCornersEuclideanQuadrant m
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {S : Type v}

/-- A chart composed with an affine involution `q ↦ c + L q` of its source `B`: if `Φ` is a
boundary chart for the tangent field `σ` and `L` carries `τ` to `σ` (`L (τ q) = σ (c + L q)` on
`B`), and `τ q` lies in the span of the tangent cone of `B` at `q`, then `Φ ∘ ρ` is a boundary chart
for `τ`, `ρ` the involution restricted to `B`.
Catalogue: qt-con-gluing-of-cobordisms-along-a-boundary-component. -/
theorem isBoundaryChart_comp_affineInvolution (C : OpenClosedCobordism.{u} S) {B : Set ℝ²}
    {τ σ : ℝ² → ℝ²} (Φ : B → C.carrier) (A : Set C.carrier) (c : ℝ²) (L : ℝ² →L[ℝ] ℝ²)
    (hrr : ∀ q, c + L (c + L q) = q) (ρ : B → B) (hρ : ∀ p, (ρ p : ℝ²) = c + L p)
    (hτ : ∀ q ∈ B, L (τ q) = σ (c + L q))
    (hspan : ∀ q ∈ B, τ q ∈ Submodule.span ℝ (tangentConeAt ℝ B q))
    (h : C.IsBoundaryChart B σ Φ A) : C.IsBoundaryChart B τ (Φ ∘ ρ) A := by
  obtain ⟨hA, hcl, hrange, ⟨Ψ, hΨ, hΨΦ⟩, hsm⟩ := h
  set r : ℝ² → ℝ² := fun q => c + L q with hr_def
  have hrd : ∀ q, HasFDerivAt r L q := fun q => (L.hasFDerivAt).const_add c
  have hrs : ContDiff ℝ ∞ r := contDiff_const.add L.contDiff
  have hB : ∀ q ∈ B, r q ∈ B := fun q hq => by
    have := (ρ ⟨q, hq⟩).2
    rwa [hρ] at this
  have hρρ : ∀ p, ρ (ρ p) = p := fun p => Subtype.ext (by rw [hρ, hρ]; exact hrr p)
  have hρsurj : Function.Surjective ρ := fun p => ⟨ρ p, hρρ p⟩
  refine ⟨hA, hcl, ?_, ⟨r ∘ Ψ, ?_, ?_⟩, ?_⟩
  · rw [range_comp, hρsurj.range_eq, image_univ, hrange]
  · exact hrs.contMDiff.comp_contMDiffOn hΨ
  · intro p
    simp only [Function.comp_apply, hΨΦ, hρ, hr_def]
    exact hrr p
  · intro p
    have hF : Function.extend Subtype.val (Φ ∘ ρ) (fun _ => (Φ ∘ ρ) p) =
        Function.extend Subtype.val Φ (fun _ => Φ (ρ p)) ∘ r := by
      funext q
      by_cases hq : q ∈ B
      · have e1 := Subtype.val_injective.extend_apply (Φ ∘ ρ) (fun _ : ℝ² => (Φ ∘ ρ) p) ⟨q, hq⟩
        have e2 := Subtype.val_injective.extend_apply Φ (fun _ : ℝ² => Φ (ρ p)) ⟨r q, hB q hq⟩
        rw [Function.comp_apply]
        refine e1.trans (Eq.trans ?_ e2.symm)
        rw [Function.comp_apply]
        congr 1
        exact Subtype.ext (hρ _)
      · have hrq : r q ∉ B := fun h' => hq (by simpa only [hr_def, hrr] using hB _ h')
        show Function.extend Subtype.val (Φ ∘ ρ) (fun _ => (Φ ∘ ρ) p) q =
          Function.extend Subtype.val Φ (fun _ => Φ (ρ p)) (r q)
        rw [Function.extend_apply' (f := Subtype.val) (Φ ∘ ρ) (fun _ => (Φ ∘ ρ) p) q
            (by rintro ⟨a, ha⟩; rw [← ha] at hq; exact hq a.2),
          Function.extend_apply' (f := Subtype.val) Φ (fun _ => Φ (ρ p)) (r q)
            (by rintro ⟨a, ha⟩; rw [← ha] at hrq; exact hrq a.2)]
        rfl
    have hpt : r p = ρ p := (hρ p).symm
    obtain ⟨hsmR, horR⟩ := hsm (ρ p)
    have hsmL : ContMDiffWithinAt (𝓡 2) (𝓠 2) ∞
        (Function.extend Subtype.val (Φ ∘ ρ) fun _ => (Φ ∘ ρ) p) B p := by
      rw [hF]
      refine ContMDiffWithinAt.comp (p : ℝ²) ?_ (hrs.contMDiff (p : ℝ²)).contMDiffWithinAt
        (fun q hq => hB q hq)
      rw [hpt]
      exact hsmR
    refine ⟨hsmL, fun hidx b hb hout => horR hidx b ?_ hout⟩
    rw [hb]
    have hdR := (hsmR.mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
    have hdL := (hsmL.mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
    let L' : TangentSpace (𝓡 2) (p : ℝ²) →L[ℝ] TangentSpace (𝓡 2) (r p) := L
    have hr' : HasMFDerivWithinAt (𝓡 2) (𝓡 2) r B p L' :=
      hasMFDerivWithinAt_iff_hasFDerivWithinAt.2 (hrd p).hasFDerivWithinAt
    rw [← hpt] at hdR ⊢
    have hcomp := hdR.comp (p : ℝ²) hr' (fun q hq => hB q hq)
    rw [← hF] at hcomp
    have h1 : HasFDerivWithinAt (𝕜 := ℝ) (E := ℝ²) (F := ℝ²) _ _ _ _ := hdL.2
    have h2 : HasFDerivWithinAt (𝕜 := ℝ) (E := ℝ²) (F := ℝ²) _ _ _ _ := hcomp.2
    have huniq := h1.unique_on h2
    have hset : (extChartAt (𝓡 2) (p : ℝ²)).symm ⁻¹' B ∩ range (𝓡 2) = B := by
      simp [chartAt_self_eq]
    have hpt' : extChartAt (𝓡 2) (p : ℝ²) p = p := by simp [chartAt_self_eq]
    rw [hset, hpt'] at huniq
    have key := LinearMap.eqOn_span' huniq (hspan p p.2)
    refine key.trans ?_
    show (mfderivWithin (𝓡 2) (𝓠 2) (Function.extend Subtype.val Φ fun _ => Φ (ρ p)) B (r p))
      (L (τ p)) = _
    rw [hτ p p.2]

/-- The reflection form: if `L` carries `τ` to `-τ` (`L (τ q) = -τ (c + L q)` on `B`), then `Φ ∘ ρ`
is a boundary chart for `τ` if and only if `Φ` is one for `-τ`.
Catalogue: qt-con-gluing-of-cobordisms-along-a-boundary-component. -/
theorem isBoundaryChart_comp_affineInvolution_iff (C : OpenClosedCobordism.{u} S) {B : Set ℝ²}
    {τ : ℝ² → ℝ²} (Φ : B → C.carrier) (A : Set C.carrier) (c : ℝ²) (L : ℝ² →L[ℝ] ℝ²)
    (hrr : ∀ q, c + L (c + L q) = q) (ρ : B → B) (hρ : ∀ p, (ρ p : ℝ²) = c + L p)
    (hτ : ∀ q ∈ B, L (τ q) = -τ (c + L q))
    (hspan : ∀ q ∈ B, τ q ∈ Submodule.span ℝ (tangentConeAt ℝ B q)) :
    C.IsBoundaryChart B τ (Φ ∘ ρ) A ↔ C.IsBoundaryChart B (-τ) Φ A := by
  have hρρ : ∀ p, ρ (ρ p) = p := fun p => Subtype.ext (by rw [hρ, hρ]; exact hrr p)
  constructor
  · intro h
    have h' := C.isBoundaryChart_comp_affineInvolution (τ := -τ) (σ := τ) (Φ ∘ ρ) A c L hrr ρ hρ
      (fun q hq => by rw [Pi.neg_apply, map_neg, hτ q hq, neg_neg])
      (fun q hq => by rw [Pi.neg_apply]; exact neg_mem (hspan q hq)) h
    have e : (Φ ∘ ρ) ∘ ρ = Φ := funext fun p => by simp [hρρ p]
    rwa [e] at h'
  · exact C.isBoundaryChart_comp_affineInvolution Φ A c L hrr ρ hρ
      (fun q hq => by rw [Pi.neg_apply]; exact hτ q hq) hspan

/-- A point of the one-piece standard 1-manifold `C_(n)`: on the circle of radius `1/4` about
`(1, 0)` when `n = (0)`, on the interval `[3/4, 5/4] × {0}` when `n = (1)`.
Catalogue: qt-con-standard-embedded-1-manifold-c-n-representing-a-0-1-sequence. -/
theorem mem_stdOneManifold_one_iff (n : Fin 1 → Fin 2) (q : ℝ²) :
    q ∈ stdOneManifold 0 n ↔ if n 0 = 0 then (q 0 - 1) ^ 2 + q 1 ^ 2 = (1 / 4) ^ 2
      else q 1 = 0 ∧ q 0 ∈ Icc (3 / 4 : ℝ) (5 / 4) := by
  by_cases h : n 0 = 0
  · simp [stdOneManifold, h]
  · simp [stdOneManifold, h]
    intro _
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- The positive tangent of the one-piece `C_(n)` at its points: `4 (-(y), x - 1)` on the circle
(counterclockwise), `(1, 0)` on the interval.
Catalogue: qt-con-standard-embedded-1-manifold-c-n-representing-a-0-1-sequence. -/
theorem stdTangent_one_of_mem (n : Fin 1 → Fin 2) {q : ℝ²} (hq : q ∈ stdOneManifold 0 n) :
    stdTangent 0 n q = if n 0 = 0 then !₂[-(4 * q 1), 4 * (q 0 - 1)] else !₂[1, 0] := by
  rw [mem_stdOneManifold_one_iff] at hq
  by_cases h : n 0 = 0
  · rw [if_pos h] at hq
    have h1 : round (q 0) = 1 := by
      rw [round_eq_iff]
      constructor <;> push_cast <;> nlinarith [sq_nonneg (q 1)]
    rw [if_pos h, stdTangent, if_pos ⟨0, h, by simpa using hq⟩, h1]
    simp
  · rw [if_neg h, stdTangent, if_neg]
    rintro ⟨j, hj, -⟩
    exact h (by simpa [Fin.fin_one_eq_zero j] using hj)

/-- The positive tangent of the one-piece `C_(n)` is tangent to it: it lies in the span of the
tangent cone of `C_(n)` at each of its points.
Catalogue: qt-con-standard-embedded-1-manifold-c-n-representing-a-0-1-sequence. -/
theorem stdTangent_one_mem_span (n : Fin 1 → Fin 2) {q : ℝ²} (hq : q ∈ stdOneManifold 0 n) :
    stdTangent 0 n q ∈ Submodule.span ℝ (tangentConeAt ℝ (stdOneManifold 0 n) q) := by
  rw [stdTangent_one_of_mem n hq]
  have hq' := (mem_stdOneManifold_one_iff n q).1 hq
  by_cases h : n 0 = 0
  · rw [if_pos h] at hq' ⊢
    set c0 : ℝ² := !₂[1, 0]
    set w : ℝ² := !₂[-(q 1), q 0 - 1]
    set f : ℝ → ℝ² := fun t => c0 + Real.cos t • (q - c0) + Real.sin t • w
    have hf : HasDerivAt f w 0 := by
      have := ((hasDerivAt_const (0 : ℝ) c0).add
        ((Real.hasDerivAt_cos 0).smul_const (q - c0))).add ((Real.hasDerivAt_sin 0).smul_const w)
      exact this.congr_deriv (by simp)
    have hf0 : f 0 = q := by simp [f]
    have himg : f '' univ ⊆ stdOneManifold 0 n := by
      rintro _ ⟨t, -, rfl⟩
      rw [mem_stdOneManifold_one_iff, if_pos h]
      simp only [f, c0, w, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      simp
      linear_combination ((q 0 - 1) ^ 2 + q 1 ^ 2) * Real.cos_sq_add_sin_sq t + hq'
    have hw : w ∈ tangentConeAt ℝ (stdOneManifold 0 n) q := by
      have hm := hf.hasFDerivAt.hasFDerivWithinAt (s := univ) |>.mapsTo_tangent_cone
        (show (1 : ℝ) ∈ tangentConeAt ℝ univ (0 : ℝ) by simp [tangentConeAt_univ])
      rw [hf0] at hm
      simpa using tangentConeAt_mono himg hm
    have e : !₂[-(4 * q 1), 4 * (q 0 - 1)] = (4 : ℝ) • w := by
      ext i
      fin_cases i <;> simp [w]
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span hw)
  · rw [if_neg h] at hq' ⊢
    obtain ⟨hq1, hq0⟩ := hq'
    have hseg : ∀ y ∈ Icc (3 / 4 : ℝ) (5 / 4), segment ℝ q !₂[y, 0] ⊆ stdOneManifold 0 n := by
      intro y hy z hz
      rw [segment_eq_image] at hz
      obtain ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩ := hz
      rw [mem_stdOneManifold_one_iff, if_neg h]
      simp [hq1]
      constructor <;> nlinarith [hq0.1, hq0.2, hy.1, hy.2]
    have key : ∀ y ∈ Icc (3 / 4 : ℝ) (5 / 4), y ≠ q 0 →
        !₂[(1 : ℝ), 0] ∈ Submodule.span ℝ (tangentConeAt ℝ (stdOneManifold 0 n) q) := by
      intro y hy hyq
      have hv := mem_tangentConeAt_of_segment_subset (hseg y hy)
      have e : !₂[(1 : ℝ), 0] = (y - q 0)⁻¹ • (!₂[y, 0] - q) := by
        have hne : y - q 0 ≠ 0 := sub_ne_zero.2 hyq
        ext i
        fin_cases i <;> simp [hq1, hne]
      rw [e]
      exact Submodule.smul_mem _ _ (Submodule.subset_span hv)
    by_cases hle : q 0 ≤ 1
    · exact key (5 / 4) (by norm_num) (by intro h'; linarith)
    · exact key (3 / 4) (by norm_num) (by intro h'; linarith)

/-- Reflecting the one-piece standard 1-manifold `C_(n)` in the line `x = 1` reverses its
orientation: `Φ ∘ ρ` is a boundary chart for `stdTangent` if and only if `Φ` is one for
`-stdTangent`. At `n = (1)` the interval `[0,1]` and `[0,1]*` are exchanged, the reversal behind
the interval gluing.
Catalogue: qt-con-standard-embedded-1-manifold-c-n-representing-a-0-1-sequence. -/
theorem isBoundaryChart_reflect (C : OpenClosedCobordism.{u} S) (n : Fin 1 → Fin 2)
    (Φ : stdOneManifold 0 n → C.carrier) (A : Set C.carrier)
    (ρ : stdOneManifold 0 n → stdOneManifold 0 n)
    (hρ : ∀ p, (ρ p : ℝ²) = !₂[2 - (p : ℝ²) 0, (p : ℝ²) 1]) :
    C.IsBoundaryChart _ (stdTangent 0 n) (Φ ∘ ρ) A ↔
      C.IsBoundaryChart _ (-stdTangent 0 n) Φ A := by
  let Lℓ : ℝ² →ₗ[ℝ] ℝ² :=
    { toFun := fun q => !₂[-q 0, q 1]
      map_add' := fun x y => by ext i; fin_cases i <;> simp [add_comm]
      map_smul' := fun a x => by ext i; fin_cases i <;> simp }
  let L : ℝ² →L[ℝ] ℝ² := LinearMap.toContinuousLinearMap Lℓ
  have hL : ∀ q, (!₂[2, 0] : ℝ²) + L q = !₂[2 - q 0, q 1] := fun q => by
    ext i
    fin_cases i
    · simp [L, Lℓ]
      ring
    · simp [L, Lℓ]
  have hrr : ∀ q, (!₂[2, 0] : ℝ²) + L (!₂[2, 0] + L q) = q := fun q => by
    rw [hL, hL]
    ext i
    fin_cases i <;> simp
  refine C.isBoundaryChart_comp_affineInvolution_iff Φ A !₂[2, 0] L hrr ρ
    (fun p => by rw [hρ, hL]) (fun q hq => ?_) (fun q hq => stdTangent_one_mem_span n hq)
  have hrq : (!₂[2, 0] : ℝ²) + L q ∈ stdOneManifold 0 n := by
    rw [hL]
    have := (mem_stdOneManifold_one_iff n q).1 hq
    rw [mem_stdOneManifold_one_iff]
    split_ifs at this ⊢
    · simp
      linear_combination this
    · simp
      exact ⟨this.1, by linarith [this.2.2], by linarith [this.2.1]⟩
  rw [stdTangent_one_of_mem n hq, stdTangent_one_of_mem n hrq, hL]
  split_ifs
  · ext i
    fin_cases i
    · simp [L, Lℓ]
    · simp [L, Lℓ]
      ring
  · ext i
    fin_cases i <;> simp [L, Lℓ]

/-- Reflecting the circle `S¹ = C_(0)` in the `x`-axis reverses its orientation: `Φ` is a boundary
chart for `stdTangent` if and only if `Φ ∘ ρ` is one for `-stdTangent`. The counterclockwise
orientation of `stdTangent` is the one that the disc induces with the outward vector first.
Catalogue: qt-con-standard-embedded-1-manifold-c-n-representing-a-0-1-sequence. -/
theorem isBoundaryChart_circle_reflect {S : Type v} (C : OpenClosedCobordism.{u} S)
    (Φ : stdOneManifold 0 ![0] → C.carrier) (A : Set C.carrier)
    (ρ : stdOneManifold 0 ![0] → stdOneManifold 0 ![0])
    (hρ : ∀ p, (ρ p : ℝ²) = !₂[(p : ℝ²) 0, -(p : ℝ²) 1]) :
    C.IsBoundaryChart (stdOneManifold 0 ![0]) (stdTangent 0 ![0]) Φ A ↔
      C.IsBoundaryChart (stdOneManifold 0 ![0]) (-stdTangent 0 ![0]) (Φ ∘ ρ) A := by
  let Lℓ : ℝ² →ₗ[ℝ] ℝ² :=
    { toFun := fun q => !₂[q 0, -q 1]
      map_add' := fun x y => by ext i; fin_cases i <;> simp [add_comm]
      map_smul' := fun a x => by ext i; fin_cases i <;> simp }
  let L : ℝ² →L[ℝ] ℝ² := LinearMap.toContinuousLinearMap Lℓ
  have hL : ∀ q, (0 : ℝ²) + L q = !₂[q 0, -q 1] := fun q => by
    ext i
    fin_cases i <;> simp [L, Lℓ]
  have hrr : ∀ q, (0 : ℝ²) + L (0 + L q) = q := fun q => by
    rw [hL, hL]
    ext i
    fin_cases i <;> simp
  have hn : (![0] : Fin 1 → Fin 2) 0 = 0 := rfl
  have hτ : ∀ q ∈ stdOneManifold 0 ![0], L (stdTangent 0 ![0] q) =
      -stdTangent 0 ![0] (0 + L q) := fun q hq => by
    have hrq : (0 : ℝ²) + L q ∈ stdOneManifold 0 ![0] := by
      rw [hL]
      have := (mem_stdOneManifold_one_iff ![0] q).1 hq
      rw [mem_stdOneManifold_one_iff, if_pos hn]
      rw [if_pos hn] at this
      simp
      linear_combination this
    rw [stdTangent_one_of_mem _ hq, stdTangent_one_of_mem _ hrq, hL, if_pos hn, if_pos hn]
    ext i
    fin_cases i <;> simp [L, Lℓ]
  have h := C.isBoundaryChart_comp_affineInvolution_iff (τ := -stdTangent 0 ![0]) Φ A 0 L hrr ρ
    (fun p => by rw [hρ, hL]) (fun q hq => by rw [Pi.neg_apply, Pi.neg_apply, map_neg, hτ q hq])
    (fun q hq => by rw [Pi.neg_apply]; exact neg_mem (stdTangent_one_mem_span _ hq))
  rw [neg_neg] at h
  exact h.symm

/-- The interval `[0,1] = C_(1)` and `[0,1]*`: reflecting `[3/4, 5/4] × {0}` in the line `x = 1`,
`Φ ∘ ρ` is a boundary chart for `stdTangent` (the interval read forwards) if and only if `Φ` is one
for `-stdTangent` (the starred interval). This is the reversal behind the interval gluing, where
the starred interval sits on `M`.
Catalogue: qt-con-gluing-of-cobordisms-along-a-boundary-component-2. -/
theorem isBoundaryChart_interval_reflect (C : OpenClosedCobordism.{u} S)
    (Φ : stdOneManifold 0 ![1] → C.carrier) (A : Set C.carrier)
    (ρ : stdOneManifold 0 ![1] → stdOneManifold 0 ![1])
    (hρ : ∀ p, (ρ p : ℝ²) = !₂[2 - (p : ℝ²) 0, (p : ℝ²) 1]) :
    C.IsBoundaryChart _ (stdTangent 0 ![1]) (Φ ∘ ρ) A ↔
      C.IsBoundaryChart _ (-stdTangent 0 ![1]) Φ A :=
  C.isBoundaryChart_reflect ![1] Φ A ρ hρ

/-- Gluing is symmetric: `T` is `M ⊔_{f,g} N` along `(B, τ)` through `j`, `j'` if and only if it is
`N ⊔_{g,f} M` along `(B, -τ)` through `j'`, `j`. Exchanging the two
sides exchanges `(M, f, j)` and `(N, g, j')` and reverses the tangent of the seam; this is the
dictionary between the interval gluing, starred on `M`, and a gluing starred on `N`.
Catalogue: qt-con-gluing-of-cobordisms-along-a-boundary-component-2. -/
theorem isGluing_swap {S : Type v} {M N T : OpenClosedCobordism.{u} S} {B : Set ℝ²}
    {τ : ℝ² → ℝ²} {f : B → M.carrier} {g : B → N.carrier} {j : M.carrier → T.carrier}
    {j' : N.carrier → T.carrier} :
    M.IsGluing N T B τ f g j j' ↔ N.IsGluing M T B (-τ) g f j' j := by
  have key : ∀ {M N : OpenClosedCobordism.{u} S} {τ : ℝ² → ℝ²} {f : B → M.carrier}
      {g : B → N.carrier} {j : M.carrier → T.carrier} {j' : N.carrier → T.carrier},
      M.IsGluing N T B τ f g j j' → N.IsGluing M T B (-τ) g f j' j := by
    intro M N τ f g j j' h
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ := h
    refine ⟨h2, by rw [neg_neg]; exact h1, h6, h7, h8, h3, h4, h5, h10, h9,
      by rw [union_comm]; exact h11, by rw [inter_comm, h12, h13], h13.symm,
      by rw [h14, union_comm], by rw [h15, union_comm], h17, h16⟩
  refine ⟨key, fun h => ?_⟩
  have h' := key h
  rwa [neg_neg] at h'

end OpenClosedCobordism
