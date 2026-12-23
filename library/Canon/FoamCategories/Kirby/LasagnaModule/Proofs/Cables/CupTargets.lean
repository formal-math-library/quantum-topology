/-
Cups read at targets.
-/
import Canon.FoamCategories.Kirby.LasagnaModule.Proofs.Cables.CupNaturality
import Canon.FoamCategories.Kirby.LasagnaModule.Proofs.Cables.Targets

/-!
# Cups at targets

A target of the parallels after a birth extends one of the old parallels when it takes the old
parallels to the old strands and the pair to the new strands of equal directions.  Between the
isomorphisms of two such targets the map of a birth is the bare annulus, whatever the place of the
birth.

## Main definitions and results

* `FoamCat.KirbyColour.IsExtendedTarget`: the extension.
* `FoamCat.KirbyColour.targetMap_comp_birth`: births at targets.
-/

open scoped Manifold ContDiff DirectSum
open Metric Set
open Lasagna (copyRadius Strand cable bornArc)

noncomputable section

namespace FoamCat.KirbyColour

variable {n : ℕ} {m : Fin n → ℕ} {i : Fin n} {j : ℕ} {k : (Fin n → ℕ) × (Fin n → ℕ)} {H : ℝ}

/-- The target `g` extends `f` over a birth at the places `j`, `j + 1`. -/
def IsExtendedTarget (hj : j ≤ m i) (f : Parallel m ≃ Strand k)
    (g : Parallel (addPair m i) ≃ Strand (Lasagna.addPair k i)) : Prop :=
  ∀ c, g (pairEquiv hj c) = pairTarget f i c

variable {hj : j ≤ m i} {f : Parallel m ≃ Strand k}
  {g : Parallel (addPair m i) ≃ Strand (Lasagna.addPair k i)}

/-- An extension of a target is a target. -/
theorem IsExtendedTarget.isTarget (hg : IsExtendedTarget hj f g) (hf : IsTarget f) :
    IsTarget g := by
  intro b
  obtain ⟨c, rfl⟩ := (pairEquiv hj).surjective b
  rw [hg c]
  rcases c with a | b
  · exact ⟨(Strand.fst_old _).trans (hf a).1, (Strand.direction_old _).trans
      ((hf a).2.trans (parallelSign_newNumber i j a).symm)⟩
  · refine ⟨Strand.fst_born b, (Strand.direction_born b).trans ?_⟩
    cases b
    exacts [(parallelSign_posNumber j).2.symm, (parallelSign_posNumber j).1.symm]

/-- Within the margin of an extension the paths of a cup stay in the disc. -/
theorem norm_cupPath_lt (hH : 0 < H) (hg : IsExtendedTarget hj f g)
    (hM : ∀ b : Parallel (addPair m i),
      copyRadius b.2 + 4 * H < 1 ∧ |(g b).point.re| + 4 * H < 1) (a : Parallel m) (s : ℝ) :
    ‖cupPath i j H f a s‖ < 1 := by
  obtain ⟨hnew, hpt⟩ := hM (pairEquiv hj (.inl a))
  rw [hg] at hpt
  replace hpt : |(f a).point.re| + 4 * H < 1 := by
    rw [show pairTarget f i (.inl a) = Strand.old i (f a) from rfl, Strand.point_old] at hpt
    exact hpt
  replace hnew : copyRadius (newNumber i j a) + 4 * H < 1 := hnew
  have hold : copyRadius a.2 ≤ copyRadius (newNumber i j a) := by
    refine copyRadius_strictMono.monotone ?_
    unfold newNumber skipPair
    split_ifs <;> omega
  have hl := cupLift_mem hH a
  have hr := Real.smoothTransition.nonneg (3 * s)
  have hr' := Real.smoothTransition.le_one (3 * s)
  have hμ := Real.smoothTransition.nonneg (6 * s - 4)
  have hμ' := Real.smoothTransition.le_one (6 * s - 4)
  refine norm_lt_of_margin (M := max (copyRadius (newNumber i j a)) |(f a).point.re|) (H := H)
    ?_ ?_ ?_
  · rw [re_cupPath]
    set u := copyRadius a.2 + (copyRadius (newNumber i j a) - copyRadius a.2) * roomStage s with hu
    have hu0 : 0 ≤ u := by
      rw [hu]
      exact add_nonneg (Strand.copyRadius_pos _).le (mul_nonneg (sub_nonneg.2 hold) hr)
    have hu1 : u ≤ copyRadius (newNumber i j a) := by
      rw [hu]
      nlinarith [mul_le_mul_of_nonneg_left hr' (sub_nonneg.2 hold),
        show roomStage s = Real.smoothTransition (3 * s) from rfl]
    have h1 := abs_add_le ((1 - moveStage s) * u) (moveStage s * (f a).point.re)
    rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ 1 - moveStage s from sub_nonneg.2 hμ'),
      abs_of_nonneg (show 0 ≤ moveStage s from hμ), abs_of_nonneg hu0] at h1
    nlinarith [le_max_left (copyRadius (newNumber i j a)) |(f a).point.re|,
      le_max_right (copyRadius (newNumber i j a)) |(f a).point.re|,
      show moveStage s = Real.smoothTransition (6 * s - 4) from rfl]
  · rw [im_cupPath, moveStage, abs_of_nonneg
      (mul_nonneg hl.1.le (mul_nonneg hμ (sub_nonneg.2 hμ')))]
    nlinarith [mul_le_mul hl.2 (show Real.smoothTransition (6 * s - 4) *
      (1 - Real.smoothTransition (6 * s - 4)) ≤ 1 by nlinarith)
      (mul_nonneg hμ (sub_nonneg.2 hμ')) hH.le]
  · rcases max_choice (copyRadius (newNumber i j a)) |(f a).point.re| with e | e <;> rw [e] <;>
      linarith

/-- Within the margin the ends of the arc of a cup stay in the disc. -/
theorem norm_cupArcAt_lt (hH : 0 < H) (hg : IsExtendedTarget hj f g)
    (hM : ∀ b : Parallel (addPair m i),
      copyRadius b.2 + 4 * H < 1 ∧ |(g b).point.re| + 4 * H < 1) (b : Bool) (s : ℝ) :
    ‖cupArcAt k i j H s (if b then 0 else 1)‖ < 1 := by
  obtain ⟨hnew, hpt⟩ := hM (pairEquiv hj (.inr b))
  rw [hg] at hpt
  replace hpt : |(Strand.born k i b).point.re| + 4 * H < 1 := hpt
  replace hnew : copyRadius (if b then posNumber j else negNumber j) + 4 * H < 1 := hnew
  have hl : liftStage s ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
      mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
        (Real.smoothTransition.le_one _)⟩
  have hμ : moveStage s ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hseg : cupSegment j (if b then 0 else 1) =
      copyRadius (if b then posNumber j else negNumber j) := by
    cases b <;> simp [cupSegment]
  rw [Strand.point_born] at hpt
  refine norm_lt_of_margin (M := max (copyRadius (if b then posNumber j else negNumber j))
    |(bornArc k i (if b then 0 else 1)).re|) (H := 2 * H) ?_ ?_ ?_
  · rw [re_cupArcAt, hseg]
    set c := copyRadius (if b then posNumber j else negNumber j)
    have h1 := abs_add_le ((1 - moveStage s) * c)
      (moveStage s * (bornArc k i (if b then 0 else 1)).re)
    rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 hμ.2), abs_of_nonneg hμ.1,
      abs_of_pos (Strand.copyRadius_pos _)] at h1
    nlinarith [le_max_left c |(bornArc k i (if b then 0 else 1)).re|,
      le_max_right c |(bornArc k i (if b then 0 else 1)).re|, hμ.1, hμ.2]
  · rw [im_cupArcAt, show (bornArc k i (if b then 0 else 1)).im = 0 by
      rw [← Strand.point_born, Lasagna.Shape.point_im], mul_zero, zero_add]
    have hw : (1 : ℝ) + (if b then (0 : ℝ) else 1) ∈ Icc (0 : ℝ) 2 := by
      cases b <;> norm_num
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg hH.le hl.1) hw.1)]
    nlinarith [mul_le_mul hl.2 hw.2 hw.1 zero_le_one, hH]
  · rcases max_choice (copyRadius (if b then posNumber j else negNumber j))
      |(bornArc k i (if b then 0 else 1)).re| with e | e <;> rw [e] <;> linarith

variable {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {T : Knot.Tube L}
  {R : Type} [Field R] {A : Lasagna.Theory.{0} R 2}
  (hfac : ∀ q, A.FactorsThroughSymmetricGroups T.toSphere q)

/-- **A birth at targets** is the bare annulus. -/
theorem targetMap_comp_birth (hF : A.IgnoresSweptFields T.toSphere)
    (hU : HasUniqueGeneratorShells A T) (hf : IsTarget f) (hg : IsExtendedTarget hj f g)
    {S : Knot.LinkCobordism (alternatingCable T m) (alternatingCable T (addPair m i))}
    {E : Lasagna.Diagram (fun _ : Unit => framedCable T m) (framedCable T (addPair m i))}
    (hS : IsPairBirth T m i j S) (hE : E.IsShellOver S) :
    (targetMap T hfac (hg.isTarget hf)).toLinearMap ∘ₗ A.totalMap E =
      A.bareMap T.toSphere k i ∘ₗ (targetMap T hfac hf).toLinearMap := by
  obtain ⟨H, hH, hM⟩ := exists_margin g
  have hb := isBornMotion_cup (i := i) (j := j) (k := k) hH hf
  have h₁ : IsTargetMotion f (cupPath i j H f) :=
    ⟨hb.motion, fun a => (cupPath_ends a).1, fun a => (cupPath_ends a).2.2,
      fun a s _ => norm_cupPath_lt hH hg hM a s⟩
  have hQ := hb.isMotion_pairPath (show (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num)
  set ψ := pairEquiv hj
  set Q : Parallel m ⊕ Bool → ℝ → ℂ := fun c s =>
    Lasagna.Shape.pairPath (cupPath i j H f) (cupArcAt k i j H) c (1 / 2 + (1 - 1 / 2) * s)
  have hm := isPlaced_cupMiddle (H := H) (f := f) T hj
  have he' := isPlaced_cupEnd (H := H) (i := i) (j := j) T hf
  have hc : (fun b : Parallel (addPair m i) => b.1) =
      Lasagna.Shape.pairComp (fun a : Parallel m => a.1) i ∘ ψ.symm := funext fun b => by
    obtain ⟨c, rfl⟩ := ψ.surjective b
    rw [Function.comp_apply, ψ.symm_apply_apply]
    rcases c with a | a <;> rfl
  have hd : (fun b : Parallel (addPair m i) => parallelSign b.2) =
      Lasagna.Shape.pairDir (fun a : Parallel m => parallelSign a.2) ∘ ψ.symm := funext fun b => by
    obtain ⟨c, rfl⟩ := ψ.surjective b
    rw [Function.comp_apply, ψ.symm_apply_apply]
    rcases c with a | a
    · exact parallelSign_newNumber i j a
    · cases a
      exacts [(parallelSign_posNumber j).2, (parallelSign_posNumber j).1]
  have h₂ : IsTargetMotion g (Q ∘ ψ.symm) := by
    refine ⟨by rw [hc, hd]; exact hQ.reindex ψ.symm, fun b => ?_, fun b => ?_, fun b s _ => ?_⟩
      <;> obtain ⟨c, rfl⟩ := ψ.surjective b
      <;> simp only [Function.comp_apply, ψ.symm_apply_apply, Q]
    · norm_num only
      rcases c with a | a
      · exact (cupPath_ends a).2.1
      · simp only [Lasagna.Shape.pairPath, Sum.elim_inr, (cupArcAt_ends _).1]
        cases a <;> simp [cupSegment] <;> rfl
    · norm_num only
      rw [hg c]
      rcases c with a | a
      · exact (cupPath_ends a).2.2.trans (Strand.point_old _).symm
      · simp only [Lasagna.Shape.pairPath, Sum.elim_inr, (cupArcAt_ends _).2]
        exact (Strand.point_born a).symm
    · rcases c with a | a
      exacts [norm_cupPath_lt hH hg hM a _, norm_cupArcAt_lt hH hg hM a _]
  obtain ⟨e, he⟩ := A.exists_isMotionMap (T := T.toSphere) (K := framedCable T (addPair m i))
    (K' := cable T.toSphere (Lasagna.addPair k i)) hQ (x := 0) (y := 1) (by simp) (by simp)
    (by simpa [Q] using hm) (by simpa [Q, show (2⁻¹ : ℝ) + (1 - 2⁻¹) = 1 by norm_num] using he')
  have he₂ : A.IsMotionMap (fun b : Parallel (addPair m i) => b.1)
      (fun b => parallelSign b.2) (Q ∘ ψ.symm) T.toSphere 0 1 e := by
    rw [hc, hd]
    exact he.reindex ψ.symm
  rw [targetMap_eq hfac (hg.isTarget hf) h₂ he₂]
  exact totalMap_birth_eq_bareMap hF hU hH hf hS hE (isMotionMap_targetMap hfac hf h₁) he

end FoamCat.KirbyColour

end
