/-
The normalised trace of a banded link and full twists of its bands.
-/
import Canon.Lemmas.Knot.TubeBoundary
import Canon.Lemmas.Knot.TubeFraming
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.WRT.BracketTools
import Canon.WRT.LinkTrace

/-!
# Full twists of the bands of a coloured link

The normalised trace of a coloured banded link in a 3-manifold is attached to a link with bands.
When the bands are not specified it is defined up to a unit: a full twist of the band of a
component of colour `n` multiplies the trace by the factor `μ_(n-1)` of a twist or by its inverse.

## Main results

* `Checks.BandTwist.exists_isColouredLinkTrace_twist`: the trace after full twists of the bands.
* `Checks.BandTwist.isColouredLinkTrace_twist`: bands in the orientation of the manifold.
-/

open scoped Manifold ContDiff
open Polynomial Metric

namespace Checks.BandTwist

open WRT

section Colours

variable {R : Type*} [CommRing R]

/-- Each further full twist multiplies the colour of a banded component by the twist factor. -/
theorem bandColor_add (A : Rˣ) (n : ℕ) (m e : ℤ) :
    bandColor A n (m + e) = C ((twistFactor A (n - 1) ^ e : Rˣ) : R) * bandColor A n m := by
  rw [bandColor, bandColor, ← mul_assoc, ← C_mul, ← Units.val_mul, ← zpow_add, add_comm e]

/-- The trivial colour does not see the twists. -/
theorem bandColor_one (A : Rˣ) (m : ℤ) : bandColor A 1 m = 1 := by
  simp [bandColor, twistFactor]

/-- The bracket of a presentation after full twists of the bands. -/
theorem traceBracket_add (A : Rˣ) (r : ℕ) (D : Diagram.PD) (o : D.Orientation) {n k : ℕ}
    {lab : D.Component → Fin (n + k)} (hlab : Function.Bijective lab) (f : Fin (n + k) → ℤ)
    (e : Fin k → ℤ) (c : Fin k → ℕ) :
    traceBracket A r D o lab (fun i => f i + Fin.append (fun _ : Fin n => 0) e i) c =
      (∏ j, ((twistFactor A (c j - 1) ^ e j : Rˣ) : R)) * traceBracket A r D o lab f c := by
  have h : ∏ j, ((twistFactor A (c j - 1) ^ e j : Rˣ) : R) =
      ∏ s, Fin.addCases (motive := fun _ => R) (fun _ => 1)
        (fun j => ((twistFactor A (c j - 1) ^ e j : Rˣ) : R)) (lab s) := by
    rw [hlab.prod_comp fun i => Fin.addCases (motive := fun _ => R) (fun _ => 1)
      (fun j => ((twistFactor A (c j - 1) ^ e j : Rˣ) : R)) i, Fin.prod_univ_add]
    simp
  rw [h, traceBracket, traceBracket, ← LinkPoly.multiBracketAt_C_mul]
  congr 1
  funext s
  generalize lab s = i
  induction i using Fin.addCases with
  | left i => simp
  | right j =>
    simp only [Fin.addCases_right, Fin.append_right]
    rw [← bandColor_add]
    congr 1
    ring

end Colours

variable {F : Type*} [CommRing F] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {k : ℕ}
  {K : Knot.Link (𝓡 3) M k}

/-- In a surgery presentation of a banded link with bands in the orientation of the manifold, the
solid tori of the banded link are oriented as the sphere. -/
theorem sphereLinkingNumber_meridianPair_eq_one {n : ℕ}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + k)} {T : Knot.Tube L}
    {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M} {o : Manifold.Orientation (𝓡 3) M}
    {TK : Knot.Tube K} (hs : IsSurgeryAlong (T.sublink (Fin.castAddEmb k)) o g)
    (hg : ∀ (j : Fin k) (s : ℝ), ∀ w ∈ closedBall (0 : ℂ) 1,
      g (T (Fin.natAdd n j) (s, w)) = TK j (s, w))
    (hTK : TK.PreservesOrientation o) (j : Fin k) :
    (T.meridianPair (Fin.natAdd n j)).sphereLinkingNumber 0 1 = 1 := by
  obtain ⟨-, -, hsm, hpr⟩ := hs
  have hx : T (Fin.natAdd n j) (0, 0) ∉ (T.sublink (Fin.castAddEmb k)).closedTube := fun h => by
    obtain ⟨i, ⟨s, w⟩, -, hp⟩ := Set.mem_iUnion.1 h
    have h1 := congrArg Fin.val (T.injective (i := Fin.castAdd k i) hp).1
    simp only [Fin.val_castAdd, Fin.val_natAdd] at h1
    omega
  have hgd : MDifferentiableAt (𝓡 3) (𝓡 3) g (T (Fin.natAdd n j) (0, 0)) :=
    (hsm.contMDiffAt ((Knot.Tube.isClosed_closedTube _).isOpen_compl.mem_nhds hx)).mdifferentiableAt
      (by simp)
  have hTd : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T (Fin.natAdd n j)) (0, 0) :=
    ((T.contMDiff_self _) _).mdifferentiableAt (by simp)
  have hev : TK j =ᶠ[nhds (0, 0)] g ∘ T (Fin.natAdd n j) := by
    have h1 : {p : ℝ × ℂ | p.2 ∈ ball (0 : ℂ) 1} ∈ nhds ((0 : ℝ), (0 : ℂ)) :=
      (isOpen_ball.preimage continuous_snd).mem_nhds (mem_ball_self one_pos)
    filter_upwards [h1] with p hp
    exact (hg j p.1 p.2 (ball_subset_closedBall hp)).symm
  exact (T.sphereLinkingNumber_meridianPair_eq_one_iff _).2
    ((Manifold.preservesAt_stdOrientationRealComplex_sphereOrientation_iff hTd).1
      (Manifold.Orientation.PreservesAt.of_comp_left (hpr _ hx)
        ((hTK j (0, 0)).congr_of_eventuallyEq hev) hgd hTd))

/-- **Full twists of the bands multiply the trace by a unit**: `κ j` twists of the band of the
`j`-th component, of the colour `c j`, multiply it by the `κ j`-th power of the twist factor of
the colour, if the tube is in the orientation of the manifold, and in general by this power or
its inverse. -/
theorem exists_isColouredLinkTrace_twist {A : Fˣ} {r : ℕ} {o : Manifold.Orientation (𝓡 3) M}
    {TK : Knot.Tube K} {c : Fin k → ℕ} {t : F} (h : IsColouredLinkTrace A r o TK c t)
    (κ : Fin k → ℤ) :
    ∃ ε : Fin k → ℤ, (∀ j, ε j = 1 ∨ ε j = -1) ∧ (TK.PreservesOrientation o → ∀ j, ε j = 1) ∧
      IsColouredLinkTrace A r o (TK.twist κ) c
        ((∏ j, ((twistFactor A (c j - 1) ^ (ε j * κ j) : Fˣ) : F)) * t) := by
  obtain ⟨h2, hr, n, L, T, g, D, oD, lab, hfr, hs, hg, hm, hu, ht⟩ := h
  have hone : ∀ e : Fin k → ℤ,
      ∏ j, ((twistFactor A ((fun _ => 1 : Fin k → ℕ) j - 1) ^ e j : Fˣ) : F) = 1 :=
    fun e => Finset.prod_eq_one fun j _ => by simp [twistFactor]
  refine ⟨fun j => (T.meridianPair (Fin.natAdd n j)).sphereLinkingNumber 0 1, fun j => ?_,
    sphereLinkingNumber_meridianPair_eq_one hs hg, h2, hr, n,
    ⟨L.toLink, fun i => L.framing i + Fin.append (fun _ : Fin n => 0)
      (fun j => (T.meridianPair (Fin.natAdd n j)).sphereLinkingNumber 0 1 * κ j) i⟩,
    T.twist (Fin.append (fun _ : Fin n => 0) κ), g, D, oD, lab, fun i => ?_, ?_,
    fun j s w hw => ?_, hm, ?_, ?_⟩
  · obtain ⟨e, he, -, hme, -⟩ := T.exists_sign_frameDet_sphereLinkingNumber (Fin.natAdd n j)
    simp only [hme]
    exact he
  · refine (Knot.Tube.sphereLinkingNumber_corePair_twist _ _ _).trans ?_
    rw [hfr]
    induction i using Fin.addCases with
    | left i => simp
    | right j => simp
  · have e : (T.twist (Fin.append (fun _ : Fin n => 0) κ)).sublink (Fin.castAddEmb k) =
        T.sublink (Fin.castAddEmb k) := by
      unfold Knot.Tube.sublink
      congr 1
      funext i p
      obtain ⟨t, w⟩ := p
      rw [Knot.Tube.twist_apply, Fin.castAddEmb_apply, Fin.append_left]
      simp
    rw [e]
    exact hs
  · rw [Knot.Tube.twist_apply, Knot.Tube.twist_apply, Fin.append_right]
    refine hg j s _ ?_
    rw [mem_closedBall_zero_iff] at hw ⊢
    rwa [norm_mul, show (κ j : ℂ) * (s : ℂ) * Complex.I = ((κ j * s : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]
  · rw [traceBracket_add A r D oD hm.1, hone, one_mul]
    exact hu
  · rw [traceBracket_add A r D oD hm.1, traceBracket_add A r D oD hm.1, hone, one_mul, mul_assoc,
      ht]

/-- `κ j` full twists of the band of the `j`-th component, of the colour `c j`, multiply the trace
by the `κ j`-th power of the twist factor of the colour, if the tube is in the orientation of the
manifold. -/
theorem isColouredLinkTrace_twist {A : Fˣ} {r : ℕ} {o : Manifold.Orientation (𝓡 3) M}
    {TK : Knot.Tube K} (hTK : TK.PreservesOrientation o) {c : Fin k → ℕ} {t : F}
    (h : IsColouredLinkTrace A r o TK c t) (κ : Fin k → ℤ) :
    IsColouredLinkTrace A r o (TK.twist κ) c
      ((∏ j, ((twistFactor A (c j - 1) ^ κ j : Fˣ) : F)) * t) := by
  obtain ⟨ε, -, hε, h'⟩ := exists_isColouredLinkTrace_twist h κ
  simpa only [hε hTK, one_mul] using h'

end Checks.BandTwist
