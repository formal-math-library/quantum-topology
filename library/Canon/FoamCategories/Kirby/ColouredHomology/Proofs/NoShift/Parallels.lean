/-
Three parallels of the great circle with framing minus one.
-/
import Canon.FoamCategories.Kirby.FramedTube
import Canon.Lasagna.Cable
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.Knot.SphereLinkingNumber
import Canon.Lemmas.Knot.TubePoints
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.NoShift.Shift

/-!
# Three parallels with framing minus one

Three parallels of the great circle in its tube with framing `-1` form a link with all linking
numbers and framings `-1`; each component carries a small tube, and components may be reversed.

## Main definitions and results

* `FoamCat.KirbyColour.StatementNotions.parallelsTube`: the tube of the parallels.
* `FoamCat.KirbyColour.StatementNotions.parallelsFramed`: the framed link.
* `FoamCat.KirbyColour.StatementNotions.linkingMatrix_parallelsFramed`: its linking matrix.
-/

open scoped Manifold ContDiff
open Metric Lasagna

noncomputable section

namespace FoamCat.KirbyColour.StatementNotions

/-- The great circle with the tube of framing `-1`. -/
abbrev baseTube : Knot.Tube Knot.SphereTube.greatCircle := Knot.SphereTube.tube (-1)

/-- The points of the strands of the cable with two parallels and a reversed one. -/
def centre : Fin 3 → ℂ := ![(copyRadius 0 : ℂ), (copyRadius 1 : ℂ), -(copyRadius 0 : ℂ)]

/-- The points of the single strands on the small tubes. -/
def ownPoint : Fin 3 → ℂ := ![(copyRadius 0 : ℂ), (copyRadius 0 : ℂ), -(copyRadius 0 : ℂ)]

/-- The disc coordinate of a point of the small tube of the `j`-th parallel. -/
def bump (j : Fin 3) : ℂ → ℂ := shift (centre j) (ownPoint j)

theorem bump_ownPoint (j : Fin 3) : bump j (ownPoint j) = centre j := shift_self _ _

theorem norm_centre_le (j : Fin 3) : ‖centre j‖ ≤ 2 / 3 := by
  fin_cases j <;> simp [centre, copyRadius] <;> norm_num

theorem norm_bump_lt_one (j : Fin 3) (w : ℂ) : ‖bump j w‖ < 1 := by
  have h := norm_shift_sub_lt (centre j) (ownPoint j) w
  have h' := norm_le_norm_add_norm_sub' (bump j w) (centre j)
  have := norm_centre_le j
  unfold bump at *
  rw [discRadius] at h
  linarith

/-- The small tubes are disjoint. -/
theorem bump_eq_bump {i j : Fin 3} {w w' : ℂ} (h : bump i w = bump j w') : i = j ∧ w = w' := by
  by_cases hij : i = j
  · subst hij
    exact ⟨rfl, shift_injective _ _ h⟩
  exfalso
  have h1 := norm_shift_sub_lt (centre i) (ownPoint i) w
  have h2 := norm_shift_sub_lt (centre j) (ownPoint j) w'
  unfold bump at h
  rw [h] at h1
  have h3 : ‖centre i - centre j‖ < 1 / 6 := by
    have := norm_sub_le_norm_sub_add_norm_sub (centre i) (shift (centre j) (ownPoint j) w')
      (centre j)
    rw [norm_sub_rev (centre i) (shift (centre j) (ownPoint j) w')] at this
    rw [discRadius] at h1 h2
    linarith
  have h4 : |(centre i - centre j).re| ≤ ‖centre i - centre j‖ := Complex.abs_re_le_norm _
  have h5 : (1 : ℝ) / 6 ≤ |(centre i - centre j).re| := by
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | (simp [centre, copyRadius]; norm_num)
  linarith

theorem bump_injective (w : Fin 3 → ℂ) : Function.Injective fun j => bump j (w j) := fun _ _ h =>
  (bump_eq_bump h).1

/-- Constant parallels at the places of the small tubes. -/
theorem exists_bumpLink :
    ∃ D : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3,
      ∀ j t, D j t = baseTube 0 (t, bump j 0) :=
  baseTube.exists_constLink _ (bump_injective fun _ => 0)

/-- The three parallels, those marked by `ε` reversed. -/
def parallelsLink (ε : Fin 3 → Bool) :
    Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3 :=
  exists_bumpLink.choose.reorient ε

theorem parallelsLink_apply (ε : Fin 3 → Bool) (j : Fin 3) (t : ℝ) :
    parallelsLink ε j t = baseTube 0 (Knot.Link.flip (ε j) t, bump j 0) := by
  rw [parallelsLink, Knot.Link.reorient_apply, exists_bumpLink.choose_spec]

/-- The orientation of a component as a sign. -/
def sign (b : Bool) : ℤ := bif b then -1 else 1

theorem flip_eq_sign_mul (b : Bool) (t : ℝ) : Knot.Link.flip b t = (sign b : ℝ) * t := by
  cases b <;> simp [sign, Knot.Link.flip]

/-- The coordinates in the tube of the great circle of a point of the small tube. -/
def coord (b : Bool) (j : Fin 3) (p : ℝ × ℂ) : ℝ × ℂ := (Knot.Link.flip b p.1, bump j p.2)

theorem contMDiff_coord (b : Bool) (j : Fin 3) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) ∞ (coord b j) := by
  refine (ContMDiff.prodMk ?_ ?_)
  · simp only [flip_eq_sign_mul]
    exact (contMDiff_iff_contDiff.2 (contDiff_const.mul contDiff_id)).comp contMDiff_fst
  · exact (contMDiff_iff_contDiff.2 (contDiff_shift _ _)).comp contMDiff_snd

theorem hasMFDerivAt_coord (b : Bool) (j : Fin 3) (p : ℝ × ℂ) :
    HasMFDerivAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (coord b j) p
      (((sign b : ℝ) • ContinuousLinearMap.id ℝ ℝ).comp (ContinuousLinearMap.fst ℝ ℝ ℂ) |>.prod
        ((fderiv ℝ (bump j) p.2).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))) := by
  refine HasMFDerivAt.prodMk ?_ ?_
  · rw [show (fun q : ℝ × ℂ => Knot.Link.flip b q.1) = fun q => (sign b : ℝ) * q.1 from
      funext fun q => flip_eq_sign_mul b q.1]
    exact HasMFDerivAt.comp (g := fun t : ℝ => (sign b : ℝ) * t) p
      (hasMFDerivAt_iff_hasFDerivAt.2 ((hasFDerivAt_id p.1).const_mul (sign b : ℝ)))
      (hasMFDerivAt_fst p)
  · exact HasMFDerivAt.comp (g := bump j) p
      (hasMFDerivAt_iff_hasFDerivAt.2
        ((contDiff_shift _ _).differentiable (by simp) p.2).hasFDerivAt)
      (hasMFDerivAt_snd p)

/-- The small tubes of the three parallels. -/
def parallelsTube (ε : Fin 3 → Bool) : Knot.Tube (parallelsLink ε) where
  toFun j p := baseTube 0 (coord (ε j) j p)
  contMDiff' j := (baseTube.contMDiff 0).comp (contMDiff_coord _ _)
  periodic' j t w := by
    show baseTube 0 (Knot.Link.flip (ε j) (t + 2 * Real.pi), bump j w) = _
    cases h : ε j
    · exact baseTube.periodic 0 t _
    · show baseTube 0 (-(t + 2 * Real.pi), bump j w) = _
      rw [← baseTube.periodic 0 (-(t + 2 * Real.pi)) (bump j w)]
      simp [coord, Knot.Link.flip]
  mfderiv_injective' j p := by
    have h := HasMFDerivAt.comp p
      (((baseTube.contMDiff 0).mdifferentiable (by simp)) (coord (ε j) j p)).hasMFDerivAt
      (hasMFDerivAt_coord (ε j) j p)
    have he : (fun p => baseTube 0 (coord (ε j) j p)) = baseTube 0 ∘ coord (ε j) j := rfl
    rw [he, h.mfderiv]
    refine (baseTube.mfderiv_injective 0 _).comp (fun u v e => ?_)
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    refine Prod.ext ?_ (fderiv_shift_injective _ _ _ e2)
    have hs : (sign (ε j) : ℝ) ≠ 0 := by cases ε j <;> simp [sign]
    exact smul_right_injective ℝ hs e1
  injective' i j s t w w' h := by
    obtain ⟨-, hw, k, hk⟩ := baseTube.injective h
    obtain ⟨rfl, rfl⟩ := bump_eq_bump hw
    refine ⟨rfl, rfl, ?_⟩
    cases hb : ε i <;> simp only [hb, Knot.Link.flip, cond_true, cond_false] at hk
    · exact ⟨k, hk⟩
    · exact ⟨-k, by push_cast; linarith⟩
  core' j t := (parallelsLink_apply ε j t).symm

theorem parallelsTube_apply (ε : Fin 3 → Bool) (j : Fin 3) (t : ℝ) (w : ℂ) :
    parallelsTube ε j (t, w) = baseTube 0 (Knot.Link.flip (ε j) t, bump j w) := rfl

/-- Two parallels at different points link `-1` times. -/
theorem sphereLinkingNumber_constLink {k : ℕ}
    {D : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k} {a : Fin k → ℂ}
    (ha : Function.Injective a) (hD : ∀ j t, D j t = baseTube 0 (t, a j)) {i j : Fin k}
    (h : i ≠ j) : D.sphereLinkingNumber i j = -1 := by
  let f : Fin 2 ↪ Fin k := ⟨![i, j], fun x y e => by
    fin_cases x <;> fin_cases y <;> simp_all [eq_comm]⟩
  have hb : Function.Injective fun l : Fin 2 => ((l : ℕ) : ℂ) := fun x y e =>
    Fin.ext (Nat.cast_injective (R := ℂ) e)
  have hiso := baseTube.isotopic_constLinks (D := D.sublink f) (D' := baseTube.corePair 0)
    (a := a ∘ f) (ha.comp f.injective) hb (fun l t => hD (f l) t) fun l t => rfl
  have e := hiso.sphereLinkingNumber_eq 0 1
  rw [Knot.Link.sphereLinkingNumber_sublink,
    Knot.SphereTube.sphereLinkingNumber_corePair_tube] at e
  exact e

theorem sphereLinkingNumber_parallelsLink (ε : Fin 3 → Bool) {i j : Fin 3} (h : i ≠ j) :
    (parallelsLink ε).sphereLinkingNumber i j = -(sign (ε i) * sign (ε j)) := by
  rw [parallelsLink, Knot.Link.sphereLinkingNumber_reorient,
    sphereLinkingNumber_constLink (bump_injective fun _ => 0) exists_bumpLink.choose_spec h]
  simp only [sign]
  ring

theorem sphereLinkingNumber_corePair_parallelsTube (ε : Fin 3 → Bool) (j : Fin 3) :
    ((parallelsTube ε).corePair j).sphereLinkingNumber 0 1 = -1 := by
  have ha : Function.Injective fun l : Fin 2 => bump j ((l : ℕ) : ℂ) := fun x y e =>
    Fin.ext (Nat.cast_injective (R := ℂ) (bump_eq_bump e).2)
  obtain ⟨D, hD⟩ := baseTube.exists_constLink _ ha
  have e : (parallelsTube ε).corePair j = D.reorient fun _ => ε j := Knot.Link.ext fun l t => by
    rw [Knot.Link.reorient_apply, hD]
    rfl
  rw [e, Knot.Link.sphereLinkingNumber_reorient,
    sphereLinkingNumber_constLink ha hD Fin.zero_ne_one]
  cases ε j <;> simp

/-- The three parallels with framings `-1`. -/
def parallelsFramed (ε : Fin 3 → Bool) :
    Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3 where
  toLink := parallelsLink ε
  framing _ := -1

theorem isFramedBy_parallelsTube (ε : Fin 3 → Bool) :
    (parallelsFramed ε).IsFramedBy (parallelsTube ε) :=
  fun j => sphereLinkingNumber_corePair_parallelsTube ε j

/-- **The linking matrix** of the parallels is minus the product of the signs. -/
theorem linkingMatrix_parallelsFramed (ε : Fin 3 → Bool) (i j : Fin 3) :
    (parallelsLink ε).linkingMatrix (parallelsFramed ε).framing i j =
      -(sign (ε i) * sign (ε j)) := by
  rw [Knot.Link.linkingMatrix, Matrix.of_apply]
  split_ifs with h
  · subst h
    cases ε i <;> simp [sign, parallelsFramed]
  · exact sphereLinkingNumber_parallelsLink ε h

/-- Reversing components gives an isotopic framed link. -/
theorem isotopicB_parallelsFramed (ε : Fin 3 → Bool) :
    (parallelsFramed fun _ => false).IsotopicB (parallelsFramed ε) := by
  refine ⟨Equiv.refl _, ε, Knot.Link.IsotopicB.of_eq (Knot.Link.ext fun j t => ?_), fun _ => rfl⟩
  show parallelsLink (fun _ => false) j (Knot.Link.flip (ε j) t) = parallelsLink ε j t
  rw [parallelsLink_apply, parallelsLink_apply]
  rfl

end FoamCat.KirbyColour.StatementNotions

end
