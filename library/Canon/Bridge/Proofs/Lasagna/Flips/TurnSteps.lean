/-
The conditions of a turn for the flips followed by motions along the paths of a turn.
-/
import Canon.Bridge.Proofs.Lasagna.Flips.Tube
import Canon.Bridge.Proofs.Lasagna.Flips.TurnMotions
import Canon.Bridge.Proofs.Lasagna.Flips.TurnPaths
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Periodicity.Assembly
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Periodicity.SaddleLocal.Balanced
import Canon.Lasagna.SphereProduct.Proofs.Shapes.BornPictureGlue
import Canon.Lasagna.SphereProduct.Proofs.Shapes.FlippedBorn
import Canon.Lasagna.SphereProduct.Proofs.Shapes.MotionDots
import Canon.Lemmas.Lasagna.GlTwo.Framing.Additive
import Canon.Lemmas.Lasagna.GlTwo.Framing.Cable

/-!
# The steps of a turn

Turn a copy in place, by the flip of its tube, then move the parallels along the straight paths to
the places of the turned cable.  The flip keeps bare annuli, dots and braids up to scalars since
their collared diagrams have the points of diagrams between the turned links; the motion carries
these to the same of the turned cable.

## Main results

* `Lasagna.isFlippedPair_turned`: the link with the copy turned in place.
* `Lasagna.flipNumber_turned`: the shift of the bidegree.
* `Lasagna.Theory.flip_motion_bareMap`, `Lasagna.Theory.flip_motion_strandDot`,
  `Lasagna.Theory.flip_motion_braid`: the three squares.
-/

open scoped Manifold ContDiff Topology DirectSum Matrix
open Metric Set Function

noncomputable section

namespace Lasagna

open Shape FoamCat.KirbyColour

attribute [local instance] optionOrder

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {F : Type} [Field F] {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : E4) 1) m}
  {A : Theory.{0} F 2} {T : Knot.Tube L} {k : (Fin m → ℕ) × (Fin m → ℕ)} {i j : Fin m}
  {K : SphereLink}

/-- The link with the copy turned in place is a flipped cable. -/
theorem isFlippedPair_turned (h : 1 ≤ k.1 i)
    (hK : IsPlaced T K (fun a : Strand k => a.1) Strand.point
      fun a => (Strand.flip h a).direction) :
    IsFlippedPair T (cable T k) K :=
  ⟨Strand k, inferInstance, _, _, _, _, point_im k, norm_point_lt_one, isPlaced_cable T k,
    hK⟩

/-- The turned link is moved along the straight paths to the cable with the copy turned. -/
theorem isPlaced_turnPath_zero (h : 1 ≤ k.1 i)
    (hK : IsPlaced T K (fun a : Strand k => a.1) Strand.point
      fun a => (Strand.flip h a).direction) :
    IsPlaced T K (fun a : Strand k => a.1) (fun a => Strand.turnPath h a 0)
      fun a => (Strand.flip h a).direction := by
  simpa only [Strand.turnPath_zero] using hK

/-- At the last time the straight paths are at the cable with the copy turned. -/
theorem isPlaced_turnPath_one (h : 1 ≤ k.1 i) :
    IsPlaced T (cable T (flipIndex i k)) (fun a : Strand k => a.1)
      (fun a => Strand.turnPath h a 1) fun a => (Strand.flip h a).direction :=
  (isPlaced_cable T _).reindex (Strand.flip h) (fun a => (Strand.flip_fst h a).symm)
    (fun a => Strand.turnPath_one h a) fun _ => rfl

/-- **The shift of the bidegree** of the turn in place. -/
theorem flipNumber_turned (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : E4) 1) m)
    {T : Knot.Tube L.toLink} (hT : L.IsFramedBy T) {α : Fin m → ℤ} (k : Multiplicity α)
    (h : 1 ≤ k.1.1 i) {K : SphereLink}
    (hK : IsPlaced T K (fun a : Strand k.1 => a.1) Strand.point
      fun a => (Strand.flip h a).direction) :
    flipNumber (cable T k.1) K = -turnShift (L.toLink.linkingMatrix L.framing) α i := by
  have hP := Strand.isMotion_turnPath h (dir := fun a => (Strand.flip h a).direction)
    (Strand.flip_dir_sq h)
  have h2 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  obtain ⟨φ, hφ, -⟩ :=
    exists_isSchedule h2.2 (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  obtain ⟨D, -, -⟩ := exists_motionDiagram hP h2 hφ (isPlaced_turnPath_zero h hK)
    (isPlaced_turnPath_one (T := T) h)
  have hF := GlTwo.framingNumber_eq_sum D
  rw [Fintype.sum_unique] at hF
  rw [flipNumber, ← hF, GlTwo.framingNumber_cable T hT, GlTwo.framingNumber_cable T hT]
  have hα : (fun l => (k.1.1 l : ℤ) - k.1.2 l) = α := funext fun l => k.2 l
  have hα' : (fun l => ((flipIndex i k.1).1 l : ℤ) - (flipIndex i k.1).2 l) =
      α - Pi.single i 2 := funext fun l => by
    have := k.2 l
    rcases eq_or_ne l i with rfl | hl
    · simp [flipIndex]; omega
    · simp [flipIndex, hl, this]
  rw [hα, hα']
  have hM := Knot.Link.linkingMatrix_isSymm L.toLink L.framing
  set M := L.toLink.linkingMatrix L.framing
  have hcol : α ⬝ᵥ (M *ᵥ Pi.single i 2) = 2 * (M *ᵥ α) i := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM.eq, dotProduct_single, mul_comm]
  have hdiag : (M *ᵥ Pi.single i 2) i = 2 * M i i := by
    simp [Matrix.mulVec, dotProduct_single, mul_comm]
  rw [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct, hcol,
    single_dotProduct, single_dotProduct, hdiag, turnShift]
  omega

variable {Φ : ∀ K K', IsFlippedPair T K K' →
    ((⨁ p, A.space K p) ≃ₗ[F] ⨁ p, A.space K' p)}
  (hΦ : ∀ K K' M M' (hK : IsFlippedPair T K K') (hM : IsFlippedPair T M M')
    (E : Diagram (fun _ : Unit => K) M) (E' : Diagram (fun _ : Unit => K') M'),
    E.IsTubularShell T → E'.IsTubularShell T → E'.surface.carrier = E.surface.carrier →
      ∃ s : F, (s = 1 ∨ s = -1) ∧
        ∀ v, A.totalMap E' (Φ K K' hK v) = s • Φ M M' hM (A.totalMap E v))

include hΦ

/-- **Turns keep bare annuli.** -/
theorem Theory.flip_motion_bareMap (hF : A.IgnoresSweptFields T) (h : 1 ≤ k.1 i) (j : Fin m)
    (hK : IsPlaced T K (fun a : Strand k => a.1) Strand.point
      fun a => (Strand.flip h a).direction)
    {K₁ : SphereLink}
    (hK₁ : IsPlaced T K₁ (fun a : Strand (addPair k j) => a.1) Strand.point
      fun a => (Strand.flip (le_addPair_fst (j := j) h) a).direction)
    {e : (⨁ d, A.space K d) →ₗ[F] CableSpaces A T (flipIndex i k)}
    (he : A.IsMotionMap (fun a : Strand k => a.1) (fun a => (Strand.flip h a).direction)
      (Strand.turnPath h) T 0 1 e)
    {e₁ : (⨁ d, A.space K₁ d) →ₗ[F] CableSpaces A T (flipIndex i (addPair k j))}
    (he₁ : A.IsMotionMap (fun a : Strand (addPair k j) => a.1)
      (fun a => (Strand.flip (le_addPair_fst (j := j) h) a).direction)
      (Strand.turnPath (le_addPair_fst (j := j) h)) T 0 1 e₁) :
    ∃ c : F, c ≠ 0 ∧ ∀ v,
      (⟨_, e₁ (Φ _ _ (isFlippedPair_turned (T := T) (le_addPair_fst (j := j) h) hK₁)
          (A.bareMap T k j v))⟩ : Σ l : (Fin m → ℕ) × (Fin m → ℕ), CableSpaces A T l) =
        ⟨_, c • A.bareMap T (flipIndex i k) j
          (e (Φ _ _ (isFlippedPair_turned h hK) v))⟩ := by
  set h' := le_addPair_fst (j := j) h
  set dir : Strand k → ℝ := fun a => (Strand.flip h a).direction
  set q := strandPairEquiv k j
  have hsq : ∀ a : Strand k, a.direction * a.direction = 1 := fun a => by
    rcases a.direction_eq with e | e <;> rw [e] <;> norm_num
  have hB := Strand.isBornMotion_turnPath (j := j) h (dir := Strand.direction) hsq
  have hB' := Strand.isBornMotion_turnPath (j := j) h (dir := dir) (Strand.flip_dir_sq h)
  have hW0 : ∀ a, Strand.turnPath h a 0 = a.point := Strand.turnPath_zero h
  have hqc : ∀ b, pairComp (fun a : Strand k => a.1) j b = (q b).1 := by
    rintro (a | b)
    exacts [(Strand.fst_old a).symm, (Strand.fst_born b).symm]
  have hqp : ∀ b s, pairPath (Strand.turnPath h) (Strand.turnArc i j k) b s =
      Strand.turnPath h' (q b) s := fun b s => Strand.pairPath_turnPath h b s
  have hqd : ∀ b, pairDir dir b = (Strand.flip h' (q b)).direction := by
    rintro (a | b)
    exacts [(Strand.flip_old_spec j h a).2.symm, (Strand.flip_born_spec j h b).2.symm]
  have c0 : IsPlaced T (cable T (addPair k j)) (pairComp (fun a : Strand k => a.1) j)
      (fun b => pairPath (Strand.turnPath h) (Strand.turnArc i j k) b 0)
      (pairDir Strand.direction) :=
    (isPlaced_cable T _).reindex q hqc (fun b => by rw [hqp, Strand.turnPath_zero]) (by
      rintro (a | b)
      exacts [(Strand.direction_old a).symm, (Strand.direction_born b).symm])
  have d0 : IsPlaced T K₁ (pairComp (fun a : Strand k => a.1) j)
      (fun b => pairPath (Strand.turnPath h) (Strand.turnArc i j k) b 0) (pairDir dir) :=
    hK₁.reindex q hqc (fun b => by rw [hqp, Strand.turnPath_zero]) hqd
  set q' := (Equiv.sumCongr (Strand.flip h) (Equiv.refl Bool)).trans
    (strandPairEquiv (flipIndex i k) j)
  have d1 : IsPlaced T (cable T (addPair (flipIndex i k) j))
      (pairComp (fun a : Strand k => a.1) j)
      (fun b => pairPath (Strand.turnPath h) (Strand.turnArc i j k) b 1) (pairDir dir) := by
    refine (isPlaced_cable T _).reindex q' ?_ ?_ ?_
    · rintro (a | b)
      exacts [((Strand.fst_old _).trans (Strand.flip_fst h a)).symm, (Strand.fst_born b).symm]
    · rintro (a | b)
      · exact (Strand.turnPath_one h a).trans (Strand.point_old _).symm
      · exact (congrFun Strand.turnArc_one _).trans (Strand.point_born b).symm
    · rintro (a | b)
      exacts [(Strand.direction_old _).symm, (Strand.direction_born b).symm]
  set ε := min (endWidth T k j) (endWidth T (flipIndex i k) j) / 2
  have w₁ := endWidth_spec T k j
  have w₂ := endWidth_spec T (flipIndex i k) j
  have hε : 0 < ε := half_pos (lt_min w₁.1 w₂.1)
  have hε₁ : ε < endWidth T k j :=
    (half_lt_self (lt_min w₁.1 w₂.1)).trans_le (min_le_left _ _)
  have hε₂ : ε < endWidth T (flipIndex i k) j :=
    (half_lt_self (lt_min w₁.1 w₂.1)).trans_le (min_le_right _ _)
  have hε' : ε < 1 / 4 := hε₁.trans_le w₁.2
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hre : ∀ s ∈ Icc (0 : ℝ) 1, (deriv (Strand.turnArc i j k s) (1 / 2)).re ≠ 0 := fun s hs =>
    (Strand.deriv_turnArc_half_re i hs).ne
  have k0 : IsPlaced T (cable T k) (fun a : Strand k => a.1)
      (fun a => Strand.turnPath h a 0) Strand.direction := by
    simpa only [hW0] using isPlaced_cable T k
  have l0 := isPlaced_turnPath_zero h hK
  obtain ⟨D, hbD, hD⟩ := exists_bornDiagram (r := 1 / 2) (c := 1) hB (by norm_num) (by norm_num)
    le_rfl hε hε' (isSchedule_const h01) (fun _ _ => le_rfl) (hre 0 h01) k0 c0
  obtain ⟨D', hbD', hD'⟩ := exists_bornDiagram (r := 1 / 2) (c := 1) hB' (by norm_num)
    (by norm_num) le_rfl hε hε' (isSchedule_const h01) (fun _ _ => le_rfl) (hre 0 h01) l0 d0
  obtain ⟨B, hbB, hB₁⟩ := exists_bornDiagram (r := 1 / 2) (c := 1) hB' (by norm_num)
    (by norm_num) le_rfl hε hε' (isSchedule_const h11) (fun _ _ => zero_le_one) (hre 1 h11)
    (isPlaced_turnPath_one (T := T) h) d1
  have eD : A.totalMap D = A.bareMap T k j := A.totalMap_eq_bareMap ⟨hε, hε₁⟩ D hbD (by
    rw [bornPicture_const hB (Equiv.refl _) (fun a => ⟨rfl, rfl, hW0 a⟩) Strand.turnArc_zero
      (by norm_num)] at hD
    exact hD)
  have eB : A.totalMap B = A.bareMap T (flipIndex i k) j :=
    A.totalMap_eq_bareMap ⟨hε, hε₂⟩ B hbB (by
      rw [bornPicture_const hB' (Strand.flip h)
        (fun a => ⟨Strand.flip_fst h a, rfl, Strand.turnPath_one h a⟩) Strand.turnArc_one
        (by norm_num)] at hB₁
      exact hB₁)
  have hn : ∀ a, ‖Strand.turnPath h a 0‖ ≤ 1 := fun a => (Strand.norm_turnPath_lt h a h01).le
  have hn' : ∀ t ∈ Icc (0 : ℝ) 1, ‖Strand.turnArc i j k 0 t‖ ≤ 1 := fun t ht =>
    (Strand.norm_turnArc_lt i h01 ht).le
  obtain ⟨s, hs, hflip⟩ := hΦ _ _ _ _ (isFlippedPair_turned h hK) (isFlippedPair_turned h' hK₁)
    D D' (Diagram.isTubularShell_of_bornPicture hB hn hn' hε hε' k0 c0 hbD hD)
    (Diagram.isTubularShell_of_bornPicture hB' hn hn' hε hε' l0 d0 hbD' hD')
    (by
      rw [hD'.carrier_eq, hD.carrier_eq,
        carrier_bornPicture_congr hB hB' (by norm_num) contDiff_const])
  have hup := hB'.isMotion_pairPath h01
  have u0 : IsPlaced T K₁ (pairComp (fun a : Strand k => a.1) j)
      (fun b => pairPath (Strand.turnPath h) (Strand.turnArc i j k) b (0 + (1 - 0) * 0))
      (pairDir dir) := by simpa using d0
  have u1 : IsPlaced T (cable T (addPair (flipIndex i k) j))
      (pairComp (fun a : Strand k => a.1) j)
      (fun b => pairPath (Strand.turnPath h) (Strand.turnArc i j k) b (0 + (1 - 0) * 1))
      (pairDir dir) := by simpa using d1
  obtain ⟨u, hu⟩ := A.exists_isMotionMap hup h01 h11 u0 u1
  have hcomm := A.totalMap_birth_comm hF hB' h01 hup (hre 0 h01) (hre 1 h11) hε hε' l0
    (isPlaced_turnPath_one (T := T) h) d0 d1 (isSchedule_const h01) (fun _ _ => rfl) D' hbD' hD'
    B hbB hB₁ hu he
  have he₁' : A.IsMotionMap (pairComp (fun a : Strand k => a.1) j) (pairDir dir)
      (fun b s => pairPath (Strand.turnPath h) (Strand.turnArc i j k) b (0 + (1 - 0) * s))
      T 0 1 e₁ := by
    have hc : pairComp (fun a : Strand k => a.1) j = fun b => (q b).1 := funext hqc
    have hd : pairDir dir = fun b => (Strand.flip h' (q b)).direction := funext hqd
    have hp : (fun b s => pairPath (Strand.turnPath h) (Strand.turnArc i j k) b (0 + (1 - 0) * s)) =
        fun b => Strand.turnPath h' (q b) :=
      funext fun b => funext fun s => by rw [zero_add, sub_zero, one_mul, hqp]
    rw [hc, hd, hp]
    exact he₁.reindex q
  refine ⟨s, ?_, fun v => ?_⟩
  · rcases hs with rfl | rfl <;> simp
  rw [Theory.IsMotionMap.sigma_eq hup u0 (flipIndex_addPair h) u1 he₁' hu]
  refine congrArg (Sigma.mk _) ?_
  have hv := hflip v
  rw [eD] at hv
  have hv' : Φ _ _ (isFlippedPair_turned h' hK₁) (A.bareMap T k j v) =
      s • A.totalMap D' (Φ _ _ (isFlippedPair_turned h hK) v) := by
    rw [hv, smul_smul]
    rcases hs with rfl | rfl <;> simp
  rw [hv', map_smul, ← eB]
  exact congrArg (s • ·) (LinearMap.congr_fun hcomm _)

/-- **Turns keep braids that keep the copy.** -/
theorem Theory.flip_motion_braid (hfac : ∀ l, A.FactorsThroughSymmetricGroups T l)
    (h : 1 ≤ k.1 i)
    (hK : IsPlaced T K (fun a : Strand k => a.1) Strand.point
      fun a => (Strand.flip h a).direction)
    {e : (⨁ d, A.space K d) →ₗ[F] CableSpaces A T (flipIndex i k)}
    (he : A.IsMotionMap (fun a : Strand k => a.1) (fun a => (Strand.flip h a).direction)
      (Strand.turnPath h) T 0 1 e)
    (b : CableBraid k) (b' : CableBraid (flipIndex i k))
    {E : Diagram (fun _ : Unit => cable T k) (cable T k)}
    {E' : Diagram (fun _ : Unit => cable T (flipIndex i k)) (cable T (flipIndex i k))}
    (hE : E.IsBraid T b) (hE' : E'.IsBraid T b')
    (hfirst : b.perm.onStrands (Strand.first h) = Strand.first h)
    (hperm : ∀ a, b'.perm.onStrands (Strand.flip h a) = Strand.flip h (b.perm.onStrands a)) :
    ∃ c : F, c ≠ 0 ∧ ∀ v, e (Φ _ _ (isFlippedPair_turned h hK) (A.totalMap E v)) =
      c • A.totalMap E' (e (Φ _ _ (isFlippedPair_turned h hK) v)) := by
  set σ := b.perm
  set dir : Strand k → ℝ := fun a => (Strand.flip h a).direction
  obtain ⟨hsm, hends, hnorm, hinj⟩ := b.isBraidPath
  set P : Strand k → ℝ → ℂ := fun a s => b.path a ((1 + s) / 2)
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, (1 + s) / 2 ∈ Icc (1 / 2 : ℝ) 1 := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hP : ∀ {d : Strand k → ℝ}, (∀ a, d a * d a = 1) →
      IsMotion (fun a : Strand k => a.1) d P := fun hd =>
    ⟨fun a => (hsm a).comp ((contDiff_const.add contDiff_id).div_const 2), hd,
      fun a c s hs hc e' => hinj a c _ (hmem s hs) hc e'⟩
  have hsq : ∀ a : Strand k, a.direction * a.direction = 1 := fun a => by
    rcases a.direction_eq with e' | e' <;> rw [e'] <;> norm_num
  have hP₀ := hP hsq
  have hP₁ := hP (d := dir) (Strand.flip_dir_sq h)
  have p0 : ∀ a, P a 0 = a.point := fun a => by
    simp only [P, add_zero]; exact (hends a).1
  have p1 : ∀ a, P a 1 = (σ.onStrands a).point := fun a => by
    simp only [P]; norm_num; exact (hends a).2
  have pn : ∀ a, ∀ s ∈ Icc (0 : ℝ) 1, ‖P a s‖ < 1 := fun a s hs => hnorm a _ (hmem s hs)
  have hσc : ∀ a : Strand k, (σ.onStrands a).1 = a.1 := fun _ => rfl
  have k0 : IsPlaced T (cable T k) (fun a : Strand k => a.1) (fun a => P a 0) Strand.direction := by
    simpa only [p0] using isPlaced_cable T k
  have k1 : IsPlaced T (cable T k) (fun a : Strand k => a.1) (fun a => P a 1) Strand.direction :=
    (isPlaced_cable T k).reindex σ.onStrands (fun a => (hσc a).symm) p1
      fun a => (CablePerm.direction_onStrands σ a).symm
  have l0 : IsPlaced T K (fun a : Strand k => a.1) (fun a => P a 0) dir := by
    simpa only [p0] using hK
  have l1 : IsPlaced T K (fun a : Strand k => a.1) (fun a => P a 1) dir :=
    hK.reindex σ.onStrands (fun a => (hσc a).symm) p1
      fun a => (Strand.direction_flip_onStrands h hfirst a).symm
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  obtain ⟨e₀, he₀⟩ := A.exists_isMotionMap hP₀ h01 h11 k0 k1
  obtain ⟨e₁, he₁⟩ := A.exists_isMotionMap hP₁ h01 h11 l0 l1
  -- the braid before turning
  have eE : A.totalMap E = e₀ := by
    have hC : IsMotion (fun a : Strand k => a.1) Strand.direction fun a (_ : ℝ) => a.point :=
      ⟨fun _ => contDiff_const, hsq, fun _ _ _ _ hc e' => Strand.point_injective hc e'⟩
    obtain ⟨u, hu⟩ := A.exists_isMotionMap (K := cable T k) (K' := cable T k) hC h01 h11
      (isPlaced_cable T k) (isPlaced_cable T k)
    have eu := Theory.IsMotionMap.eq_id_of_const hC (fun _ _ => rfl) (isPlaced_cable T k) hu
    rw [Theory.totalMap_eq_permMap hfac hE,
      Theory.IsMotionMap.eq_permMap_comp hfac hP₀ hC p0
        (fun a s hs => ⟨pn a s hs, norm_point_lt_one a⟩) k0 σ.onStrands (Equiv.refl _)
        (fun a => ⟨⟨hσc a, CablePerm.direction_onStrands σ a, p1 a⟩, rfl, rfl, rfl⟩)
        (π := σ) (fun _ => rfl) he₀ hu, eu, LinearMap.comp_id]
  -- the square of the flip
  have h2 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  obtain ⟨φ, hφ, -⟩ := exists_isSchedule h2.2 h01 h11
  obtain ⟨D, hbD, hD⟩ := exists_motionDiagram hP₀ h2 hφ k0 k1
  obtain ⟨D', hbD', hD'⟩ := exists_motionDiagram hP₁ h2 hφ l0 l1
  obtain ⟨s, hs, hflip⟩ := hΦ _ _ _ _ (isFlippedPair_turned h hK) (isFlippedPair_turned h hK) D D'
    (Diagram.isTubularShell_of_motion hP₀ (fun a s hs => (pn a s hs).le) hφ k0 k1 hbD hD)
    (Diagram.isTubularShell_of_motion hP₁ (fun a s hs => (pn a s hs).le) hφ l0 l1 hbD' hD')
    (by rw [hD'.carrier_eq, hD.carrier_eq,
      carrier_motionShape_congr hP₀ hP₁ h2.2 hφ.contDiff])
  rw [he₀ _ h2 φ hφ D hbD hD, he₁ _ h2 φ hφ D' hbD' hD'] at hflip
  -- the braid after turning
  have hW := Strand.isMotion_turnPath h (dir := dir) (Strand.flip_dir_sq h)
  have hW' : IsMotion (fun a : Strand k => a.1) dir
      fun a => Strand.turnPath h (σ.onStrands a) := by
    have hd : dir = fun a => dir (σ.onStrands a) :=
      funext fun a => (Strand.direction_flip_onStrands h hfirst a).symm
    rw [hd]
    exact hW.reindex σ.onStrands
  have heσ : A.IsMotionMap (fun a : Strand k => a.1) dir
      (fun a => Strand.turnPath h (σ.onStrands a)) T 0 1 e := by
    have hd : dir = fun a => dir (σ.onStrands a) :=
      funext fun a => (Strand.direction_flip_onStrands h hfirst a).symm
    rw [hd]
    exact he.reindex σ.onStrands
  have w1 : ∀ a, Strand.turnPath h (σ.onStrands a) 1 =
      (Strand.flip h (σ.onStrands a)).point := fun a => Strand.turnPath_one h _
  have m1 : IsPlaced T (cable T (flipIndex i k)) (fun a : Strand k => a.1)
      (fun a => Strand.turnPath h (σ.onStrands a) 1) dir :=
    (isPlaced_turnPath_one (T := T) h).reindex σ.onStrands (fun a => (hσc a).symm) (fun _ => rfl)
      fun a => (Strand.direction_flip_onStrands h hfirst a).symm
  obtain ⟨Q, hQ, hQe, hQn, hQm⟩ := Theory.IsMotionMap.exists_concat hP₁ hW'
    (fun a => by rw [p1, Strand.turnPath_zero])
    (fun a s hs => ⟨pn a s hs, Strand.norm_turnPath_lt h _ hs⟩) l0 l1 m1 he₁ heσ
  have hnat : e ∘ₗ e₁ = A.permMap (hfac _) b'.perm ∘ₗ e :=
    Theory.IsMotionMap.eq_permMap_comp hfac hQ hW
      (fun a => by rw [(hQe a).1, p0, Strand.turnPath_zero])
      (fun a s hs => ⟨hQn a s hs, Strand.norm_turnPath_lt h a hs⟩)
      (by simpa only [(hQe _).1] using l0) (σ.onStrands.trans (Strand.flip h)) (Strand.flip h)
      (fun a => ⟨⟨(Strand.flip_fst h _).trans (hσc a),
        Strand.direction_flip_onStrands h hfirst a, (hQe a).2.trans (w1 a)⟩,
        Strand.flip_fst h a, rfl, Strand.turnPath_one h a⟩) hperm hQm he
  refine ⟨s, ?_, fun v => ?_⟩
  · rcases hs with rfl | rfl <;> simp
  have hv : Φ _ _ (isFlippedPair_turned h hK) (e₀ v) =
      s • e₁ (Φ _ _ (isFlippedPair_turned h hK) v) := by
    rw [hflip v, smul_smul]
    rcases hs with rfl | rfl <;> simp
  rw [eE, hv, map_smul, Theory.totalMap_eq_permMap hfac hE']
  exact congrArg (s • ·) (LinearMap.congr_fun hnat _)

/-- **Turns keep dots**, given collared diagrams with points free of the directions which are
multiples of dots. -/
theorem Theory.flip_motion_strandDot (x : A.space roundUnknot (0, ((2 : ℕ) : ℤ) - 1))
    (h : 1 ≤ k.1 i)
    (hK : IsPlaced T K (fun a : Strand k => a.1) Strand.point
      fun a => (Strand.flip h a).direction)
    {e : (⨁ d, A.space K d) →ₗ[F] CableSpaces A T (flipIndex i k)}
    (he : A.IsMotionMap (fun a : Strand k => a.1) (fun a => (Strand.flip h a).direction)
      (Strand.turnPath h) T 0 1 e) (a : Strand k)
    (hdot : ∃ C : Set E4, ∀ (dir : Strand k → ℝ) (J : SphereLink),
      IsPlaced T J (fun b : Strand k => b.1) Strand.point dir →
      ∃ (I : Diagram (fun _ : Unit => J) J)
        (Fd : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => J) J)
        (E : Diagram (fun _ : Unit => J) J) (ρ t : ℝ) (c : F),
        (∀ q, (I.ball ()).toFun q = (1 / 2 : ℝ) • q) ∧
        I.surface.HasShape T (motionShape (fun b : Strand k => b.1) dir (fun b _ => b.point)
          (1 / 2) fun _ => 0) ∧
        I.IsDottedOn Fd ∧ ρ ∈ Ioo (1 / 2 : ℝ) 1 ∧
        (Fd.ball none).toFun 0 = shellMap T a.1 (ρ, t, a.point) ∧
        E.IsTubularShell T ∧ E.surface.carrier = C ∧ c ≠ 0 ∧
        A.totalMap E = c • A.dotMap Fd x) :
    ∃ c : F, c ≠ 0 ∧ ∀ v, e (Φ _ _ (isFlippedPair_turned h hK) (A.strandDot T a x v)) =
      c • A.strandDot T (Strand.flip h a) x (e (Φ _ _ (isFlippedPair_turned h hK) v)) := by
  set dir : Strand k → ℝ := fun a => (Strand.flip h a).direction
  obtain ⟨C, hC⟩ := hdot
  obtain ⟨I₀, F₀, E₀, ρ₀, t₀, c₀, hb₀, hI₀, hF₀, hρ₀, hcen₀, hE₀, hC₀, hc₀, hm₀⟩ :=
    hC _ _ (isPlaced_cable T k)
  obtain ⟨I₁, F₁, E₁, ρ₁, t₁, c₁, hb₁, hI₁, hF₁, hρ₁, hcen₁, hE₁, hC₁, hc₁, hm₁⟩ := hC _ _ hK
  have hp : Even ((0 : ℤ), ((2 : ℕ) : ℤ) - 1).1 := by simp
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hS : IsMotion (fun b : Strand k => b.1) Strand.direction fun b (_ : ℝ) => b.point :=
    ⟨fun _ => contDiff_const, fun b => by
      rcases b.direction_eq with e' | e' <;> rw [e'] <;> norm_num,
      fun _ _ _ _ hc e' => Strand.point_injective hc e'⟩
  obtain ⟨u, hu⟩ := A.exists_isMotionMap (K := cable T k) (K' := cable T k) hS h01 h11
    (isPlaced_cable T k) (isPlaced_cable T k)
  have d₀ : A.dotMap F₀ x = A.strandDot T a x := by
    have := hu.comp_dotMap hS (isPlaced_cable T k) (Equiv.refl _) (fun _ => ⟨rfl, rfl, rfl⟩) hb₀
      hI₀ hF₀ (a := a) ⟨ρ₀, hρ₀, t₀, hcen₀⟩ hp x
    rwa [Theory.IsMotionMap.eq_id_of_const hS (fun _ _ => rfl) (isPlaced_cable T k) hu,
      LinearMap.id_comp, LinearMap.comp_id] at this
  have hW := Strand.isMotion_turnPath h (dir := dir) (Strand.flip_dir_sq h)
  have hS' : IsMotion (fun b : Strand k => b.1) dir fun b (_ : ℝ) => b.point :=
    ⟨fun _ => contDiff_const, Strand.flip_dir_sq h,
      fun _ _ _ _ hc e' => Strand.point_injective hc e'⟩
  have d₁ : e ∘ₗ A.dotMap F₁ x = A.strandDot T (Strand.flip h a) x ∘ₗ e :=
    he.comp_dotMap hW (isPlaced_turnPath_zero h hK) (Strand.flip h)
      (fun b => ⟨Strand.flip_fst h b, rfl, Strand.turnPath_one h b⟩) hb₁
      (by
        rw [motionShape_stand hW hS' (y := (0 : ℝ)) (by norm_num) (Strand.turnPath_zero h)]
        exact hI₁)
      hF₁ (a := a) ⟨ρ₁, hρ₁, t₁, by rw [hcen₁, Strand.turnPath_zero]⟩ hp x
  obtain ⟨s, hs, hflip⟩ := hΦ _ _ _ _ (isFlippedPair_turned h hK) (isFlippedPair_turned h hK)
    E₀ E₁ hE₀ hE₁ (hC₁.trans hC₀.symm)
  refine ⟨s * c₁ * c₀⁻¹, ?_, fun v => ?_⟩
  · rcases hs with rfl | rfl <;> simp [hc₀, hc₁]
  have hv := hflip v
  rw [hm₀, hm₁, d₀, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, smul_smul] at hv
  have hv' : Φ _ _ (isFlippedPair_turned h hK) (A.strandDot T a x v) =
      (s * c₁ * c₀⁻¹) • A.dotMap F₁ x (Φ _ _ (isFlippedPair_turned h hK) v) := by
    rw [mul_assoc, mul_comm c₁, ← mul_assoc, ← smul_smul, hv, smul_smul]
    rcases hs with rfl | rfl <;> field_simp <;> simp
  rw [hv', map_smul]
  exact congrArg _ (LinearMap.congr_fun d₁ _)

end Lasagna

end
