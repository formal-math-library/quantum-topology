/-
The isomorphisms from alternating cables to cables with directions sorted.
-/
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Periodicity.Operators
import Canon.FoamCategories.Kirby.LasagnaModule.Proofs.Cables.CupArcs
import Canon.Lasagna.SphereProduct.Proofs.Shapes.MotionBraids

/-!
# Targets

A correspondence of the parallels of an alternating cable with the strands of a cable, keeping
components and directions, has one isomorphism of homologies when braids act through permutations:
every motion within the disc from the parallels to their strands gives it.  A permutation of the
strands composed with the correspondence composes its map with the isomorphism.

## Main definitions and results

* `FoamCat.KirbyColour.IsTarget`, `FoamCat.KirbyColour.IsTargetMotion`.
* `FoamCat.KirbyColour.targetMap`: the isomorphism.
* `FoamCat.KirbyColour.targetMap_eq`: the map of every such motion.
* `FoamCat.KirbyColour.targetMap_trans`: correspondences differing by a permutation.
-/

open scoped Manifold ContDiff DirectSum
open Metric Set
open Lasagna (copyRadius Strand cable)

noncomputable section

namespace Lasagna

variable {m : ℕ} {σ τ : Type} {cmp : σ → Fin m} {dir : σ → ℝ} {P : σ → ℝ → ℂ}

/-- A motion, its parallels renamed. -/
theorem Shape.IsMotion.reindex (h : Shape.IsMotion cmp dir P) (f : τ ≃ σ) :
    Shape.IsMotion (cmp ∘ f) (dir ∘ f) (P ∘ f) :=
  ⟨fun a => h.contDiff (f a), fun a => h.dir_sq (f a),
    fun a b s hs hc e => f.injective (h.injective (f a) (f b) s hs hc e)⟩

variable {R : Type} [CommRing R] {N : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {T : Knot.Tube L}
  {K K' : SphereLink}

/-- The map of a motion does not depend on the names of the parallels. -/
theorem Theory.IsMotionMap.reindex {A : Theory.{0} R N} {x y : ℝ} (f : τ ≃ σ)
    {e : (⨁ d, A.space K d) →ₗ[R] ⨁ d, A.space K' d}
    (he : A.IsMotionMap cmp dir P T x y e) :
    A.IsMotionMap (cmp ∘ f) (dir ∘ f) (P ∘ f) T x y e := by
  intro r hr φ hφ D hb hS
  refine he r hr φ hφ D hb ?_
  convert hS using 1
  ext q
  constructor
  · rintro ⟨a, u, hu, s, hs, rfl⟩
    obtain ⟨b, rfl⟩ := f.surjective a
    exact ⟨b, u, hu, s, hs, rfl⟩
  · rintro ⟨a, u, hu, s, hs, rfl⟩
    exact ⟨f a, u, hu, s, hs, rfl⟩

end Lasagna

namespace FoamCat.KirbyColour

variable {n : ℕ} {m : Fin n → ℕ} {k : (Fin n → ℕ) × (Fin n → ℕ)}

/-- A correspondence of parallels with strands that keeps components and directions. -/
def IsTarget (f : Parallel m ≃ Strand k) : Prop :=
  ∀ a, (f a).1 = a.1 ∧ (f a).direction = parallelSign a.2

/-- A motion within the disc from the parallels to their strands. -/
structure IsTargetMotion (f : Parallel m ≃ Strand k) (P : Parallel m → ℝ → ℂ) : Prop where
  /-- It is a motion. -/
  motion : Lasagna.Shape.IsMotion (fun a : Parallel m => a.1) (fun a => parallelSign a.2) P
  /-- It starts at the parallels. -/
  apply_zero : ∀ a, P a 0 = (copyRadius a.2 : ℂ)
  /-- It ends at the strands. -/
  apply_one : ∀ a, P a 1 = (f a).point
  /-- It stays in the open disc. -/
  norm_lt : ∀ a, ∀ s ∈ Icc (0 : ℝ) 1, ‖P a s‖ < 1

/-- A height below the margin left by the places. -/
theorem exists_margin (f : Parallel m ≃ Strand k) : ∃ H > (0 : ℝ),
    ∀ a : Parallel m, copyRadius a.2 + 4 * H < 1 ∧ |(f a).point.re| + 4 * H < 1 := by
  have hpt : ∀ b : Strand k, |b.point.re| < 1 := fun b => by
    obtain ⟨i, x | x⟩ := b <;> simp [Strand.point, abs_of_pos (Strand.copyRadius_pos _),
      copyRadius_lt_one]
  let g : Option (Parallel m ⊕ Parallel m) → ℝ := fun o => o.elim 0
    (Sum.elim (fun a => copyRadius a.2) fun a => |(f a).point.re|)
  obtain ⟨o, ho⟩ := Finite.exists_max g
  have hg : g o < 1 := by
    rcases o with _ | a | a
    exacts [one_pos, copyRadius_lt_one _, hpt _]
  refine ⟨(1 - g o) / 8, by linarith, fun a => ⟨?_, ?_⟩⟩
  · have h : copyRadius a.2 ≤ g o := ho (some (.inl a))
    linarith
  · have h : |(f a).point.re| ≤ g o := ho (some (.inr a))
    linarith

/-- A point within the margin lies in the open disc. -/
theorem norm_lt_of_margin {z : ℂ} {M H : ℝ} (hre : |z.re| ≤ M) (him : |z.im| ≤ H)
    (h : M + H < 1) : ‖z‖ < 1 :=
  lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im z) (by linarith)

/-- **There is a motion to every target**, lifted to heights of their own on the way. -/
theorem exists_isTargetMotion {f : Parallel m ≃ Strand k} (hf : IsTarget f) :
    ∃ P, IsTargetMotion f P := by
  obtain ⟨H, hH, hM⟩ := exists_margin f
  refine ⟨fun a s => (((1 - s) * copyRadius a.2 + s * (f a).point.re : ℝ) : ℂ) +
      ((cupLift H a * (s * (1 - s)) : ℝ) : ℂ) * Complex.I,
    ⟨fun a => ?_, fun a => parallelSign_mul_self _, fun a b s hs hc e => ?_⟩,
    fun a => by simp, fun a => ?_, fun a s hs => ?_⟩
  · exact (Complex.ofRealCLM.contDiff.comp (((contDiff_const.sub contDiff_id).mul
      contDiff_const).add (contDiff_id.mul contDiff_const))).add
      ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul
        (contDiff_id.mul (contDiff_const.sub contDiff_id)))).mul contDiff_const)
  · have er := congrArg Complex.re e
    have ei := congrArg Complex.im e
    simp at er ei
    by_cases h0 : s = 0
    · subst h0
      simp at er
      exact parallel_ext hc (Strand.copyRadius_injective er)
    by_cases h1 : s = 1
    · subst h1
      simp at er
      refine f.injective (Strand.point_injective (((hf a).1.trans hc).trans (hf b).1.symm)
        (Complex.ext er ?_))
      rw [Lasagna.Shape.point_im, Lasagna.Shape.point_im]
    · rcases ei with ei | ei
      · exact cupLift_injective hH ei
      · exact absurd ei (not_or.2 ⟨h0, fun h => h1 (by linarith)⟩)
  · refine Complex.ext ?_ ?_ <;> simp [Lasagna.Shape.point_im]
  · have hl := cupLift_mem hH a
    refine norm_lt_of_margin (M := max (copyRadius a.2) |(f a).point.re|) (H := H) ?_ ?_ ?_
    · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, zero_mul, sub_self, add_zero]
      have h1 := abs_add_le ((1 - s) * copyRadius a.2) (s * (f a).point.re)
      rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 hs.2), abs_of_nonneg hs.1,
        abs_of_pos (Strand.copyRadius_pos _)] at h1
      nlinarith [le_max_left (copyRadius a.2) |(f a).point.re|,
        le_max_right (copyRadius a.2) |(f a).point.re|, hs.1, hs.2]
    · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, mul_zero,
        Complex.ofReal_re, Complex.I_im, mul_one, add_zero, zero_add]
      rw [abs_of_nonneg (mul_nonneg hl.1.le (mul_nonneg hs.1 (sub_nonneg.2 hs.2)))]
      nlinarith [mul_le_mul hl.2 (show s * (1 - s) ≤ 1 by nlinarith [hs.1, hs.2])
        (mul_nonneg hs.1 (sub_nonneg.2 hs.2)) hH.le]
    · rcases max_choice (copyRadius a.2) |(f a).point.re| with e | e <;> rw [e] <;>
        linarith [(hM a).1, (hM a).2]

variable {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {T : Knot.Tube L}
  {R : Type} [Field R] {A : Lasagna.Theory.{0} R 2} {f g : Parallel m ≃ Strand k}
  {P : Parallel m → ℝ → ℂ}

/-- The parallels stand at their places at the start. -/
theorem IsTargetMotion.isPlaced_start (T : Knot.Tube L) (hP : IsTargetMotion f P) :
    Lasagna.Shape.IsPlaced T.toSphere (framedCable T m) (fun a : Parallel m => a.1)
      (fun a => P a 0) fun a => parallelSign a.2 := by
  simpa only [hP.apply_zero] using isPlaced_framedCable T m

/-- They stand at the strands at the end. -/
theorem IsTargetMotion.isPlaced_end (T : Knot.Tube L) (hf : IsTarget f) (hP : IsTargetMotion f P) :
    Lasagna.Shape.IsPlaced T.toSphere (cable T.toSphere k) (fun a : Parallel m => a.1)
      (fun a => P a 1) fun a => parallelSign a.2 :=
  (Lasagna.Shape.isPlaced_cable T.toSphere k).reindex f (fun a => (hf a).1.symm) hP.apply_one
    fun a => (hf a).2.symm

variable (hfac : ∀ q, A.FactorsThroughSymmetricGroups T.toSphere q)

include hfac in
/-- The maps of motions to targets differ by the map of the permutation between the targets. -/
theorem eq_permMap_comp {P' : Parallel m → ℝ → ℂ} (hf : IsTarget f) (hg : IsTarget g)
    (hP : IsTargetMotion f P) (hP' : IsTargetMotion g P')
    (π : Lasagna.CablePerm k) (hπ : ∀ a, π.onStrands (f a) = g a)
    {e e' : (⨁ d, A.space (framedCable T m) d) →ₗ[R] ⨁ d, A.space (cable T.toSphere k) d}
    (he : A.IsMotionMap (fun a : Parallel m => a.1) (fun a => parallelSign a.2) P T.toSphere 0 1 e)
    (he' : A.IsMotionMap (fun a : Parallel m => a.1) (fun a => parallelSign a.2) P' T.toSphere 0 1
      e') : e' = A.permMap (hfac k) π ∘ₗ e := by
  obtain ⟨b, E, hE, hb, h⟩ := A.exists_braid_motionMap hP'.motion hP.motion
    (fun a => (hP'.apply_zero a).trans (hP.apply_zero a).symm)
    (fun a s hs => ⟨hP'.norm_lt a s hs, hP.norm_lt a s hs⟩) (hP'.isPlaced_start T) g f
    (fun a => ⟨⟨(hg a).1, (hg a).2, hP'.apply_one a⟩, (hf a).1, (hf a).2, hP.apply_one a⟩) he' he
  have hbπ : b.perm = π := Lasagna.CablePerm.ext_onStrands fun c => by
    obtain ⟨a, rfl⟩ := f.surjective c
    rw [hb, hπ]
  rw [← h, Lasagna.Theory.totalMap_eq_permMap hfac hE, hbπ]

variable (A T) in
include hfac in
/-- A target has an isomorphism that every motion to it gives. -/
theorem exists_targetEquiv (hf : IsTarget f) :
    ∃ e : (⨁ d, A.space (framedCable T m) d) ≃ₗ[R] ⨁ d, A.space (cable T.toSphere k) d,
      ∀ P, IsTargetMotion f P → A.IsMotionMap (fun a : Parallel m => a.1)
        (fun a => parallelSign a.2) P T.toSphere 0 1 e.toLinearMap := by
  obtain ⟨P₀, h₀⟩ := exists_isTargetMotion hf
  obtain ⟨e, he, -⟩ :=
    A.exists_motionEquiv h₀.motion (h₀.isPlaced_start T) (h₀.isPlaced_end T hf)
  refine ⟨e, fun P hP => ?_⟩
  obtain ⟨e', he'⟩ := A.exists_isMotionMap hP.motion (x := 0) (y := 1) (by simp) (by simp)
    (hP.isPlaced_start T) (hP.isPlaced_end T hf)
  have h := eq_permMap_comp hfac hf hf h₀ hP 1 (fun a => Lasagna.CablePerm.onStrands_one _) he he'
  rw [Lasagna.Theory.permMap_one hfac, Module.End.one_eq_id, LinearMap.id_comp] at h
  exact h ▸ he'

variable (T) in
/-- **The isomorphism to a target.** -/
def targetMap (hf : IsTarget f) :
    (⨁ d, A.space (framedCable T m) d) ≃ₗ[R] ⨁ d, A.space (cable T.toSphere k) d :=
  (exists_targetEquiv T A hfac hf).choose

/-- It is the map of every motion to the target. -/
theorem isMotionMap_targetMap (hf : IsTarget f) (hP : IsTargetMotion f P) :
    A.IsMotionMap (fun a : Parallel m => a.1) (fun a => parallelSign a.2) P T.toSphere 0 1
      (targetMap T hfac hf).toLinearMap :=
  (exists_targetEquiv T A hfac hf).choose_spec P hP

/-- **Every motion to the target has its map.** -/
theorem targetMap_eq (hf : IsTarget f) (hP : IsTargetMotion f P)
    {e : (⨁ d, A.space (framedCable T m) d) →ₗ[R] ⨁ d, A.space (cable T.toSphere k) d}
    (he : A.IsMotionMap (fun a : Parallel m => a.1) (fun a => parallelSign a.2) P T.toSphere 0 1
      e) : (targetMap T hfac hf).toLinearMap = e := by
  rw [eq_permMap_comp hfac hf hf hP hP 1 (fun a => Lasagna.CablePerm.onStrands_one _) he
    (isMotionMap_targetMap hfac hf hP), Lasagna.Theory.permMap_one hfac, Module.End.one_eq_id,
    LinearMap.id_comp]

/-- **Targets that differ by a permutation.** -/
theorem targetMap_trans (hf : IsTarget f) (hg : IsTarget g) (π : Lasagna.CablePerm k)
    (hπ : ∀ a, π.onStrands (f a) = g a) :
    (targetMap T hfac hg).toLinearMap =
      A.permMap (hfac k) π ∘ₗ (targetMap T hfac hf).toLinearMap := by
  obtain ⟨P, hP⟩ := exists_isTargetMotion hf
  obtain ⟨P', hP'⟩ := exists_isTargetMotion hg
  exact eq_permMap_comp hfac hf hg hP hP' π hπ (isMotionMap_targetMap hfac hf hP)
    (isMotionMap_targetMap hfac hg hP')

end FoamCat.KirbyColour

end
