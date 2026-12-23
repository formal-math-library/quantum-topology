/-
The transport along the exchange of two parallels is the map of their transposition.
-/
import Canon.Lasagna.SphereProduct.Proofs.Exchange.Map
import Canon.Lasagna.SphereProduct.Proofs.Exchange.Transport
import Canon.Lasagna.SphereProduct.Proofs.Shapes.MotionBraids
import Canon.Lasagna.SphereProduct.Proofs.Shapes.FoldMotion
import Canon.Lasagna.SphereProduct.Proofs.Shapes.Flipped
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Periodicity.Operators

/-!
# The transport along the exchange

If braids act through permutations, the transport along the diffeomorphism that exchanges two
parallels of one direction is the map of their transposition: both are the map of the motion that
turns the parallels about each other.

## Main definitions and results

* `Lasagna.exchangeMotion`: the motion.
* `Lasagna.Theory.transportSum_isExchange`: the theorem.
-/

open Metric Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Lasagna

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The sphere `S³`. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {m : ℕ} {L : Knot.Link (𝓡 3) S3 m} {c : (Fin m → ℕ) × (Fin m → ℕ)} {i : Fin m}
  {σ : CablePerm c} {w : ℤ} {B : ℝ}

/-- The motion of the exchange: the two parallels turn about each other by `w` half turns. -/
def exchangeMotion (i : Fin m) (w : ℤ) (a : Strand c) (s : ℝ) : ℂ :=
  if a.1 = i then
    7 / 12 + Complex.exp ((s * (w * Real.pi) : ℝ) * Complex.I) * (a.point - 7 / 12)
  else a.point

/-- It is a motion of parallels. -/
theorem isMotion_exchangeMotion (i : Fin m) (w : ℤ) :
    Shape.IsMotion (fun a : Strand c => a.1) Strand.direction (exchangeMotion i w) where
  contDiff a := by
    show ContDiff ℝ ∞ fun s => exchangeMotion i w a s
    by_cases ha : a.1 = i
    · simp only [exchangeMotion, ha, if_true]
      exact contDiff_const.add (((Complex.ofRealCLM.contDiff.comp
        (contDiff_id.mul contDiff_const)).mul contDiff_const).cexp.mul contDiff_const)
    · simp only [exchangeMotion, ha, if_false]
      exact contDiff_const
  dir_sq a := by rcases a.direction_eq with h | h <;> rw [h] <;> norm_num
  injective a b s _ hab h := by
    refine Strand.point_injective hab ?_
    by_cases ha : a.1 = i
    · have hb : b.1 = i := hab ▸ ha
      simp only [exchangeMotion, ha, hb, if_true] at h
      exact sub_left_injective (mul_left_cancel₀ (Complex.exp_ne_zero _) (add_left_cancel h))
    · have hb : b.1 ≠ i := hab ▸ ha
      simpa only [exchangeMotion, ha, hb, if_false] using h

/-- Parallels that stand still. -/
theorem isMotion_standing :
    Shape.IsMotion (fun a : Strand c => a.1) Strand.direction fun a _ => a.point where
  contDiff _ := contDiff_const
  dir_sq a := by rcases a.direction_eq with h | h <;> rw [h] <;> norm_num
  injective _ _ _ _ hab h := Strand.point_injective hab h

/-- The motion begins at the places. -/
theorem exchangeMotion_zero (w : ℤ) (a : Strand c) : exchangeMotion i w a 0 = a.point := by
  simp [exchangeMotion]

/-- The motion ends at the exchanged places. -/
theorem exchangeMotion_one {w : ℤ} (hw : Odd w) (h1 : c.1 i = 2) (h2 : c.2 i = 0)
    (hσ : ∀ a : Strand c, a.1 = i → σ.onStrands a ≠ a)
    (hσ' : ∀ a : Strand c, a.1 ≠ i → σ.onStrands a = a) (a : Strand c) :
    exchangeMotion i w a 1 = (σ.onStrands a).point := by
  by_cases ha : a.1 = i
  · rw [Strand.point_exchange h1 h2 hσ ha, exchangeMotion, if_pos ha, one_mul]
    have e : Complex.exp ((w * Real.pi : ℝ) * Complex.I) = -1 := by
      obtain ⟨k, rfl⟩ := hw
      have h : ((((2 * k + 1 : ℤ) : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I =
          Real.pi * Complex.I + k * (2 * Real.pi * Complex.I) := by
        push_cast
        ring
      rw [h, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [e]
    ring
  · rw [exchangeMotion, if_neg ha, hσ' a ha]

/-- The motion stays in the disc. -/
theorem norm_exchangeMotion_lt (w : ℤ) (h1 : c.1 i = 2) (h2 : c.2 i = 0) (a : Strand c) (s : ℝ) :
    ‖exchangeMotion i w a s‖ < 1 := by
  by_cases ha : a.1 = i
  · have hp : ‖a.point - 7 / 12‖ = 1 / 12 := by
      rcases (Strand.point_of_two h1 h2 ha).1 with h | h <;> rw [h] <;> norm_num
    rw [exchangeMotion, if_pos ha]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, hp]
    norm_num
  · rw [exchangeMotion, if_neg ha]
    exact norm_point_lt_one a

/-- **The transport along the exchange is the map of the permutation.** -/
theorem Theory.transportSum_isExchange {F : Type} [Field F] {A : Theory.{0} F 2}
    (hI : ∀ K : SphereLink, A.IgnoresFraming K) {T : Knot.Tube L}
    (hfac : ∀ k, A.FactorsThroughSymmetricGroups T k) (hw : Odd w) (hB : 1 / 36 ≤ B)
    (h1 : c.1 i = 2) (h2 : c.2 i = 0) (hσ : ∀ a : Strand c, a.1 = i → σ.onStrands a ≠ a)
    (hσ' : ∀ a : Strand c, a.1 ≠ i → σ.onStrands a = a) {g} (hg : IsExchange T i w B g)
    (hgo : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g)
    (hmap : (cable T c).IsMappedTo g (cable T c)) :
    (A.transportSum g hgo (cable T c) (cable T c) hmap).toLinearMap = A.permMap (hfac c) σ := by
  have hh : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  obtain ⟨φ, hφ, -⟩ := Shape.exists_isSchedule (r := 1 / 2) hh.2 h01 h11
  have hm := isMotion_exchangeMotion (c := c) i w
  have hpl := Shape.isPlaced_cable T c
  have hpl0 : Shape.IsPlaced T (cable T c) (fun a : Strand c => a.1)
      (fun a => exchangeMotion i w a 0) Strand.direction := by
    simpa only [exchangeMotion_zero] using hpl
  have hpl1 : Shape.IsPlaced T (cable T c) (fun a : Strand c => a.1)
      (fun a => exchangeMotion i w a 1) Strand.direction :=
    hpl.reindex σ.onStrands (fun a => rfl) (fun a => exchangeMotion_one hw h1 h2 hσ hσ' a)
      fun a => (σ.direction_onStrands a).symm
  -- the standing diagram
  obtain ⟨D₀, hb₀, hD₀⟩ := Shape.exists_motionDiagram isMotion_standing hh
    (Shape.isSchedule_const h01) hpl hpl
  have hid := A.isMotionMap_id isMotion_standing h01 hpl
  have e₀ : A.totalMap D₀ = LinearMap.id := hid _ hh _ (Shape.isSchedule_const h01) D₀ hb₀ hD₀
  -- it is carried to a diagram of the motion
  obtain ⟨δ, hδ, hlow, hhigh⟩ := hφ.exists_margin
  obtain ⟨R, hF, hF'⟩ := isSolidFamily_exchange w hφ.contDiff B
  have hF0 : ∀ ρ ≤ (1 / 2 : ℝ), ∀ x : ℝ × ℂ,
      Knot.slide (7 / 12) B (Knot.turning w) (φ ρ) (Knot.spins (φ ρ) x) = x := fun ρ hρ x => by
    rw [hlow ρ (by linarith), Knot.spins_zero, Knot.slide_zero]
  obtain ⟨Φ, hΦo, hn, hΦ⟩ := exists_levelDiffeomorph_solidMove T i hF hF'
    (fun s x => by rw [Knot.slide_neg_slide, Knot.unspins_spins])
    (fun s x => by rw [Knot.spins_unspins, Knot.slide_slide_neg]) hh.1 hF0
  have hΦ1 : ∀ p : S3, Φ p = g p := fun p => by
    have h := hΦ p 1 one_pos
    rw [one_smul, one_smul] at h
    rw [h, hg, hhigh 1 (by linarith)]
  obtain ⟨D₁, hball, hc₁, hmap₁⟩ := A.exists_carried_outer hh.1 hn hΦo (fun p => by
    rw [hΦ p _ hh.1, T.solidMove_of_forall_eq i hF (hF0 _ le_rfl)]) hΦ1 hgo hmap D₀ fun q _ => hb₀ q
  rw [e₀, LinearMap.comp_id] at hmap₁
  -- its points are those of the motion
  have hc : D₁.surface.carrier = Shape.carrier T (Shape.motionShape (fun a : Strand c => a.1)
      Strand.direction (exchangeMotion i w) (1 / 2) φ) := by
    have key : ∀ (a : Strand c), ∀ ρ ∈ Icc (1 / 2 : ℝ) 1, ∀ t : ℝ,
        Φ (ρ • (T a.1 (t, a.point) : E4)) = ρ • (T a.1
          (if a.1 = i then t + φ ρ * (2 * Real.pi) else t, exchangeMotion i w a (φ ρ)) : E4) := by
      intro a ρ hρ t
      rw [hΦ _ _ (hh.1.trans_le hρ.1)]
      by_cases ha : a.1 = i
      · have hp := (Strand.point_of_two h1 h2 ha).1
        rw [exchangeMotion, if_pos ha, if_pos ha, ha, T.solidMove_apply i hF, Knot.spins_self hp,
          Knot.slide_turning]
        refine le_trans ?_ hB
        show Complex.normSq (a.point - 7 / 12) ≤ 1 / 36
        rw [Complex.normSq_eq_norm_sq]
        rcases hp with h | h <;> rw [h] <;> norm_num
      · rw [exchangeMotion, if_neg ha, if_neg ha, T.solidMove_of_ne hF _ ha]
    ext y
    rw [hc₁, hD₀.carrier_eq, Shape.mem_carrier_motionShape hm hh.2 hφ.contDiff]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨a, ρ, hρ, t, rfl⟩ := (Shape.mem_carrier_motionShape isMotion_standing hh.2
        contDiff_const).1 hx
      exact ⟨a, ρ, hρ, _, key a ρ hρ t⟩
    · rintro ⟨a, ρ, hρ, t, rfl⟩
      refine ⟨_, (Shape.mem_carrier_motionShape isMotion_standing hh.2 contDiff_const).2
        ⟨a, ρ, hρ, if a.1 = i then t - φ ρ * (2 * Real.pi) else t, rfl⟩, ?_⟩
      rw [key a ρ hρ]
      split_ifs <;> simp
  -- so it has the map of the permutation
  obtain ⟨e, he⟩ := A.exists_isMotionMap hm h01 h11 hpl0 hpl1
  have hD₁ : A.totalMap D₁ = e := Theory.IsMotionMap.totalMap_eq hI hm hh hφ hpl0 hpl1 he D₁
    (fun q _ => by rw [hball]; exact hb₀ q) hc
  obtain ⟨b, E, hE, hb, hbe⟩ := A.exists_braid_motionMap hm isMotion_standing
    (fun a => exchangeMotion_zero w a)
    (fun a s _ => ⟨norm_exchangeMotion_lt w h1 h2 a s, norm_point_lt_one a⟩) hpl0 σ.onStrands
    (Equiv.refl _) (fun a => ⟨⟨rfl, σ.direction_onStrands a, exchangeMotion_one hw h1 h2 hσ hσ' a⟩,
      rfl, rfl, rfl⟩) he fun r hr φ _ D hbD hD =>
        hid r hr (fun _ => 0) (Shape.isSchedule_const h01) D hbD hD
  rw [← hmap₁, hD₁, ← hbe, LinearMap.comp_id, Theory.totalMap_eq_permMap hfac hE,
    CablePerm.ext_onStrands hb]

end Lasagna

end
