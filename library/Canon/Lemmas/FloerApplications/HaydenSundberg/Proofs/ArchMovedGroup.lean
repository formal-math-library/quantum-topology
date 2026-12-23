/-
The group of the two cores placed with the bore of the arch moved dies with the loops of the shelf.
-/
import Canon.Lemmas.FloerApplications.HaydenSundberg.MeridianBox
import Canon.Lemmas.FloerApplications.HaydenSundberg.SheetPoints
import Canon.Lemmas.FloerApplications.HaydenSundberg.Proofs.PairPlacement
import Canon.Lemmas.FloerApplications.HaydenSundberg.Proofs.PairStrands
import Canon.Lemmas.FloerApplications.HaydenSundberg.Proofs.SheetKilling

/-!
# The side with the arch moved

The second placement moves only points next to the sheet, to places near the path of the bore of
the arch.  In the complement of the two placed cores the shelf loop round the bore of the arch
slides off the sheet to a plane across the cores, where a cut leaves a meridian of the first core
and a loop that slides over the second core to a point.  In the complement of the second core
alone the shelf loop round the bore of the band is then a meridian.  So a homomorphism of the
group that kills these two loops is trivial.

## Main results

* `FarFloer.HaydenSundberg.eq_one_of_shelf_killed_archMoved`.
-/

open Set Knot Knot.PolygonChain
open scoped Real Manifold ContDiff unitInterval

noncomputable section

namespace FarFloer.HaydenSundberg

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

variable {L : Knot.Link (𝓡 3) E3 2} {K : Fin 2 → ℝ → E3} {e : Fin 2 → ℕ → ℝ}
  (hLK : ∀ i t, L i t = pairPlacement 1 (K i t))
  (hregion : ∀ i t, K i t ∈ pairSheet.modelRegion)
  (hKp : ∀ i, Function.Periodic (K i) (2 * π))
  (hlen : ∀ i, e i (pairCorePolygons i).length = e i 0 + 2 * π)
  (hnear : ∀ i k, ∀ t ∈ Icc (e i k) (e i (k + 1)), ∃ x ∈ segment ℝ
    (point ((200000 : ℕ) : ℝ)⁻¹
      ((pairCorePolygons i).getD (k % (pairCorePolygons i).length) (0, 0, 0)))
    (point ((200000 : ℕ) : ℝ)⁻¹
      ((pairCorePolygons i).getD ((k + 1) % (pairCorePolygons i).length) (0, 0, 0))),
    ‖K i t - x‖ ≤ 1/10000)

namespace ArchMoved

/-! ### Points that are not moved -/

/-- A point that the second placement cannot reach from elsewhere: it is a unit from the sheet,
or between the path of the moving bore and the bore. -/
def Unmoved (p : E3) : Prop :=
  1 ≤ pairSheet.across p ^ 2 ∨ (815 < p 1 ∧ p 1 < 3540 ∧ -9 < p 2)

/-- A point a unit off the sheet comes only from itself. -/
theorem pairPlacement_eq_self {s : Fin 2} {x : E3} (hx : x ∈ pairSheet.modelRegion)
    (h : 1 ≤ pairSheet.across (pairPlacement s x) ^ 2) : pairPlacement s x = x := by
  rcases hx with hx | hx
  · exact pairPlacement_of_mem_outerSet hx
  obtain ⟨i, hi⟩ := mem_iUnion.1 hx
  rw [pairPlacement_of_mem_boreSet hi] at h ⊢
  rw [BoreMoves.across_move] at h
  exact BoreMoves.move_eq_self _ i h

/-- **Unmoved points come from themselves.** -/
theorem pairPlacement_one_eq_self {x : E3} (hx : x ∈ pairSheet.modelRegion)
    (h : Unmoved (pairPlacement 1 x)) : pairPlacement 1 x = x := by
  rcases h with h | ⟨h₁, h₂, h₃⟩
  · exact pairPlacement_eq_self hx h
  rcases hx with hx | hx
  · exact pairPlacement_of_mem_outerSet hx
  obtain ⟨i, hi⟩ := mem_iUnion.1 hx
  rw [pairPlacement_of_mem_boreSet hi] at h₁ h₂ h₃ ⊢
  fin_cases i
  swap
  · refine (sheetCoord pairX).injective ((BoreMoves.sheetCoord_move _ _ _).trans ?_)
    exact Prod.ext rfl (by simp [fibreMove, pairMoves, movingBore, pairSheet])
  exfalso
  set t := (sheetCoord pairX x).1
  set q := (sheetCoord pairX x).2
  set w := (fibreMove (boreCentre 0) (fingerShift 1) fingerScale fingerTurn (t, q)).2 with hw
  have hp : sheetPlane ((pairMoves 1).move 0 x) = planePoint w := by
    rw [BoreMoves.sheetPlane_move]
    simp [hw, t, q, pairMoves, movingBore, pairSheet]
  have e₁ : (pairMoves 1).move 0 x 1 = w.re := congrArg Prod.fst hp
  have e₂ : (pairMoves 1).move 0 x 2 = w.im := congrArg Prod.snd hp
  simp only [Fin.zero_eta] at h₁ h₂ h₃
  rw [e₁] at h₁ h₂
  rw [e₂] at h₃
  have hhole : |q.re - 3550| < 4 ∧ |q.im| < 1 := by
    have hq : pairSheet.holeQ (SheetData.boreHole 0) (planePoint q) < 4 := hi
    obtain ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨-, hh⟩ | ⟨h0, -⟩ := hole_bounds hq
    · exact absurd h0 (by decide)
    · exact absurd h0 (by decide)
    · exact hh
    · exact absurd h0 (by decide)
  have hc : boreCentre 0 = (⟨movingCentre 1, 0⟩ : ℂ) := rfl
  have hwe : w = boreCentre 0 + fingerShift 1 t +
      (fingerScale t : ℂ) * Complex.exp ((fingerTurn t : ℂ) * Complex.I) *
        (q - boreCentre 0) := rfl
  by_cases hmid : -4/5 < t ∧ t < 9/10
  · set s := 35/8 * (t + 4/5)
    have hd : ‖w - polyRun (fingerPoint 1) 7 s‖ ≤ 1/4 := by
      have hn : ‖q - boreCentre 0‖ ≤ 5 := by
        refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
        simp [boreCentre]
        linarith [hhole.1, hhole.2]
      have : w - polyRun (fingerPoint 1) 7 s = (fingerScale t : ℂ) *
          Complex.exp ((fingerTurn t : ℂ) * Complex.I) * (q - boreCentre 0) := by
        rw [hwe, fingerShift, ← hc]
        ring
      rw [this, norm_mul, norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I,
        Real.norm_eq_abs, fingerScale_middle hmid.1.le hmid.2.le, abs_of_pos (by norm_num),
        mul_one]
      linarith
    obtain ⟨a₁, a₂⟩ := abs_le.1 ((Complex.abs_re_le_norm _).trans hd)
    obtain ⟨b₁, b₂⟩ := abs_le.1 ((Complex.abs_im_le_norm _).trans hd)
    rw [Complex.sub_re] at a₁ a₂
    rw [Complex.sub_im] at b₁ b₂
    obtain ⟨k, hk, hseg⟩ :=
      polyRun_mem_segment (v := fingerPoint 1) (by norm_num : 0 < 7) s
    rcases exists_box_of_mem_segment hk hseg with ⟨e, -, -⟩ | ⟨e, -, -⟩ | ⟨e, -, -⟩ | ⟨-, -, e⟩
    all_goals
      have hmc : movingCentre 1 = 3550 := rfl
      have hfc : fingerCentre 1 = 805 := rfl
    · linarith
    · rcases e with e | e <;> linarith
    · rcases e with e | e <;> linarith
    · linarith
  · obtain ⟨hl, he⟩ := finger_still (s := 1) (t := t) (by
      rcases not_and_or.1 hmid with h | h
      exacts [Or.inl (not_lt.1 h), Or.inr (not_lt.1 h)])
    have hr := fingerScale_mem t
    rw [hwe, hl, he, add_zero, mul_one] at h₂
    simp [boreCentre] at h₂
    nlinarith [abs_lt.1 hhole.1]

/-- Away from the heights of the two bores nothing is moved. -/
theorem pairPlacement_one_of_off_bores {x : E3} (hx : x ∈ pairSheet.modelRegion)
    (h₂ : 4 ≤ |x 1 - 3550|) (h₃ : 4 ≤ |x 1 - 3250|) : pairPlacement 1 x = x := by
  rcases hx with hx | hx
  · exact pairPlacement_of_mem_outerSet hx
  obtain ⟨i, hi⟩ := mem_iUnion.1 hx
  obtain ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩ := hole_bounds hi
  · exact absurd h (by fin_cases i <;> decide)
  · exact absurd h (by fin_cases i <;> decide)
  · exact absurd h₂ (not_le.2 h)
  · exact absurd h₃ (not_le.2 h)

/-! ### Boxes beside the polygons -/

/-- An edge lies beyond a box, in units of `1/200000`, in one coordinate and by more than
`1/10000`. -/
def Clear (lo hi A B : Point) : Prop :=
  (A.1 + 21 ≤ lo.1 ∧ B.1 + 21 ≤ lo.1) ∨ (hi.1 + 21 ≤ A.1 ∧ hi.1 + 21 ≤ B.1) ∨
  (A.2.1 + 21 ≤ lo.2.1 ∧ B.2.1 + 21 ≤ lo.2.1) ∨
  (hi.2.1 + 21 ≤ A.2.1 ∧ hi.2.1 + 21 ≤ B.2.1) ∨
  (A.2.2 + 21 ≤ lo.2.2 ∧ B.2.2 + 21 ≤ lo.2.2) ∨ (hi.2.2 + 21 ≤ A.2.2 ∧ hi.2.2 + 21 ≤ B.2.2)

instance (lo hi A B : Point) : Decidable (Clear lo hi A B) := by
  unfold Clear
  infer_instance

/-- `Clear`, decided by the booleans of the order. -/
def clearB (lo hi A B : Point) : Bool :=
  (ltB (A.1 + 20) lo.1 && ltB (B.1 + 20) lo.1) || (ltB (hi.1 + 20) A.1 && ltB (hi.1 + 20) B.1) ||
  (ltB (A.2.1 + 20) lo.2.1 && ltB (B.2.1 + 20) lo.2.1) ||
  (ltB (hi.2.1 + 20) A.2.1 && ltB (hi.2.1 + 20) B.2.1) ||
  (ltB (A.2.2 + 20) lo.2.2 && ltB (B.2.2 + 20) lo.2.2) ||
  (ltB (hi.2.2 + 20) A.2.2 && ltB (hi.2.2 + 20) B.2.2)

/-- One pass along a closed polygon shows every edge but those passed over clear of a box. -/
theorem clear_of_clearB {P : List Point} {skip : ℕ → Bool} {lo hi : Point}
    (h : ((P.zip (P.rotate 1)).zipIdx.all fun e =>
      skip e.2 || clearB lo hi e.1.1 e.1.2) = true)
    {k : ℕ} (hk : k < P.length) (hs : skip k = false) :
    Clear lo hi (P.getD (k % P.length) (0, 0, 0)) (P.getD ((k + 1) % P.length) (0, 0, 0)) := by
  have hk' : (k + 1) % P.length < P.length := Nat.mod_lt _ (by omega)
  have := List.all_eq_true.1 h ((P.zip (P.rotate 1))[k]'(by simp [hk]), k)
    (List.mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem _))
  rw [Nat.mod_eq_of_lt hk, List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ hk']
  have step : ∀ x y : ℤ, x + 20 < y ↔ x + 21 ≤ y := fun x y => by omega
  simpa [hs, clearB, Clear, ltB_iff, step, List.getElem_rotate, or_assoc] using this

/-- The box with the given corners in units of `1/200000`. -/
def intBox (b : Point × Point) : Set E3 :=
  {p | ((b.1.1 : ℝ) ≤ 200000 * p 0 ∧ 200000 * p 0 ≤ b.2.1) ∧
    ((b.1.2.1 : ℝ) ≤ 200000 * p 1 ∧ 200000 * p 1 ≤ b.2.2.1) ∧
    ((b.1.2.2 : ℝ) ≤ 200000 * p 2 ∧ 200000 * p 2 ≤ b.2.2.2)}

/-- The coordinates of a point near an edge, in units of `1/200000`. -/
theorem exists_combination_near {A B : Point} {p x : E3}
    (hx : x ∈ segment ℝ (point ((200000 : ℕ) : ℝ)⁻¹ A) (point ((200000 : ℕ) : ℝ)⁻¹ B))
    (hp : ‖p - x‖ ≤ 1/10000) : ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ α + β = 1 ∧
      |200000 * p 0 - (α * A.1 + β * B.1)| ≤ 20 ∧
      |200000 * p 1 - (α * A.2.1 + β * B.2.1)| ≤ 20 ∧
      |200000 * p 2 - (α * A.2.2 + β * B.2.2)| ≤ 20 := by
  obtain ⟨α, β, hα, hβ, hsum, rfl⟩ := hx
  have hd : ∀ i, |p i - (α • point ((200000 : ℕ) : ℝ)⁻¹ A +
      β • point ((200000 : ℕ) : ℝ)⁻¹ B) i| ≤ 1/10000 := fun i => by
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le _ i).trans hp
  refine ⟨α, β, hα, hβ, hsum, ?_, ?_, ?_⟩
  all_goals
    have h₀ := hd 0
    have h₁ := hd 1
    have h₂ := hd 2
    simp [point, abs_le] at h₀ h₁ h₂ ⊢
    constructor <;> linarith

/-- A point given by its coordinates is in a box when they are between those of the corners. -/
theorem mk_mem_intBox_iff {x y z : ℝ} {b : Point × Point} : !₂[x, y, z] ∈ intBox b ↔
    ((b.1.1 : ℝ) ≤ 200000 * x ∧ 200000 * x ≤ b.2.1) ∧
    ((b.1.2.1 : ℝ) ≤ 200000 * y ∧ 200000 * y ≤ b.2.2.1) ∧
    ((b.1.2.2 : ℝ) ≤ 200000 * z ∧ 200000 * z ≤ b.2.2.2) :=
  Iff.rfl

/-- Near an edge that lies beyond a box there is no point of the box. -/
theorem notMem_intBox_of_clear {lo hi A B : Point} (h : Clear lo hi A B) {p x : E3}
    (hx : x ∈ segment ℝ (point ((200000 : ℕ) : ℝ)⁻¹ A) (point ((200000 : ℕ) : ℝ)⁻¹ B))
    (hp : ‖p - x‖ ≤ 1/10000) : p ∉ intBox (lo, hi) := by
  rintro ⟨⟨l₀, u₀⟩, ⟨l₁, u₁⟩, l₂, u₂⟩
  obtain ⟨α, β, hα, hβ, hsum, d₀, d₁, d₂⟩ := exists_combination_near hx hp
  rw [abs_le] at d₀ d₁ d₂
  have cmb : ∀ {a b c : ℤ}, a + 21 ≤ c → b + 21 ≤ c → α * (a : ℝ) + β * b + 21 ≤ c := by
    intro a b c ha hb
    have ha' : (a : ℝ) + 21 ≤ c := by exact_mod_cast ha
    have hb' : (b : ℝ) + 21 ≤ c := by exact_mod_cast hb
    have e : α * (c : ℝ) + β * c = c := by rw [← add_mul, hsum, one_mul]
    linarith [mul_le_mul_of_nonneg_left ha' hα, mul_le_mul_of_nonneg_left hb' hβ]
  have cmb' : ∀ {a b c : ℤ}, c + 21 ≤ a → c + 21 ≤ b → (c : ℝ) + 21 ≤ α * a + β * b := by
    intro a b c ha hb
    have ha' : (c : ℝ) + 21 ≤ a := by exact_mod_cast ha
    have hb' : (c : ℝ) + 21 ≤ b := by exact_mod_cast hb
    have e : α * (c : ℝ) + β * c = c := by rw [← add_mul, hsum, one_mul]
    linarith [mul_le_mul_of_nonneg_left ha' hα, mul_le_mul_of_nonneg_left hb' hβ]
  rcases h with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
  · linarith [cmb a b]
  · linarith [cmb' a b]
  · linarith [cmb a b]
  · linarith [cmb' a b]
  · linarith [cmb a b]
  · linarith [cmb' a b]

/-- The boxes that no placed core meets at an unmoved point. -/
def clearBoxes : List (Point × Point) :=
  [((-10000000, 647000000, 400000), (110400000, 711000000, 400000)),
    ((-10000000, 647000000, -400000), (110400000, 711000000, -400000)),
    ((-10000000, 700000000, -400000), (-7400000, 711000000, 400000)),
    ((107800000, 700000000, -400000), (110400000, 711000000, 400000)),
    ((30000000, 654000000, -400000), (30000000, 700000000, 400000)),
    ((107800000, 654000000, -400000), (110400000, 700000000, 400000)),
    ((30000000, 654000000, -400000), (78000000, 654000000, 400000)),
    ((100000000, 654000000, -400000), (110400000, 654000000, 400000)),
    ((30000000, 654000000, -400000), (110400000, 654000000, -200000)),
    ((30000000, 654000000, 100), (110400000, 654000000, 400000)),
    ((78000000, 647000000, -200000), (78000000, 654000000, 100)),
    ((100000000, 647000000, -200000), (100000000, 654000000, 100)),
    ((78000000, 647000000, -200000), (100000000, 654000000, -200000)),
    ((78000000, 647000000, 100), (100000000, 654000000, 100)),
    ((78000000, 647000000, -200000), (100000000, 647000000, 100)),
    ((66800000, 648600000, -400000), (73800000, 651000000, 400000)),
    ((87200000, 648600000, -400000), (94200000, 651000000, 400000))]

/-- The polygons lie beside these boxes. -/
theorem clear_clearBoxes : ∀ j : Fin 2, ∀ k < (pairCorePolygons j).length, ∀ b ∈ clearBoxes,
    Clear b.1 b.2 ((pairCorePolygons j).getD (k % (pairCorePolygons j).length) (0, 0, 0))
      ((pairCorePolygons j).getD ((k + 1) % (pairCorePolygons j).length) (0, 0, 0)) := by
  have h : ∀ j : Fin 2, clearBoxes.all (fun b =>
      ((pairCorePolygons j).zip ((pairCorePolygons j).rotate 1)).zipIdx.all fun e =>
        false || clearB b.1 b.2 e.1.1 e.1.2) = true := by decide +kernel
  exact fun j k hk b hb => clear_of_clearB (skip := fun _ => false)
    (List.all_eq_true.1 (h j) b hb) hk rfl

/-- The box round the upright middle of the first core. -/
def archBox : Point × Point :=
  ((-10000000, 699800000, -400000), (30000000, 700200000, 400000))

/-- The box round the upright middle of the second core. -/
def bandBox : Point × Point :=
  ((66800000, 648400000, -400000), (94200000, 648800000, 400000))

/-- The first box meets only one edge. -/
theorem clear_archBox : ∀ j : Fin 2, ∀ k < (pairCorePolygons j).length, ¬(j = 0 ∧ k = 41) →
    Clear archBox.1 archBox.2
      ((pairCorePolygons j).getD (k % (pairCorePolygons j).length) (0, 0, 0))
      ((pairCorePolygons j).getD ((k + 1) % (pairCorePolygons j).length) (0, 0, 0)) := by
  have h : ∀ j : Fin 2, (((pairCorePolygons j).zip ((pairCorePolygons j).rotate 1)).zipIdx.all
      fun e => (j.1 == 0 && e.2 == 41) || clearB archBox.1 archBox.2 e.1.1 e.1.2) = true := by
    decide +kernel
  intro j k hk hne
  refine clear_of_clearB (skip := fun n => j.1 == 0 && n == 41) (h j) hk ?_
  simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
  by_contra! hc
  exact hne ⟨Fin.ext hc.1, hc.2⟩

/-- The second box meets only one edge of the second core. -/
theorem clear_bandBox : ∀ k < (pairCorePolygons 1).length, k ≠ 78 →
    Clear bandBox.1 bandBox.2
      ((pairCorePolygons 1).getD (k % (pairCorePolygons 1).length) (0, 0, 0))
      ((pairCorePolygons 1).getD ((k + 1) % (pairCorePolygons 1).length) (0, 0, 0)) := by
  have h : (((pairCorePolygons 1).zip ((pairCorePolygons 1).rotate 1)).zipIdx.all fun e =>
      e.2 == 78 || clearB bandBox.1 bandBox.2 e.1.1 e.1.2) = true := by decide +kernel
  exact fun k hk hne =>
    clear_of_clearB (skip := fun n => n == 78) h hk (beq_eq_false_iff_ne.2 hne)

/-- A time of a closed curve repeats one of an interval between break points. -/
theorem exists_break_interval {X : Type*} {γ : ℝ → X} (hp : Function.Periodic γ (2 * π))
    {e : ℕ → ℝ} {m : ℕ} (hm : e m = e 0 + 2 * π) (t : ℝ) :
    ∃ k < m, ∃ s ∈ Icc (e k) (e (k + 1)), γ s = γ t := by
  have key : ∀ n, ∀ s, e 0 ≤ s → s < e n → ∃ k < n, s ∈ Icc (e k) (e (k + 1)) := by
    intro n
    induction n with
    | zero => exact fun s h h' => absurd h' (not_lt.2 h)
    | succ n ih =>
      intro s h h'
      rcases lt_or_ge s (e n) with hs | hs
      · obtain ⟨k, hk, hks⟩ := ih s h hs
        exact ⟨k, by omega, hks⟩
      · exact ⟨n, by omega, hs, h'.le⟩
  set s := toIcoMod Real.two_pi_pos (e 0) t
  obtain ⟨hs₁, hs₂⟩ := toIcoMod_mem_Ico Real.two_pi_pos (e 0) t
  obtain ⟨k, hk, hks⟩ := key m s hs₁ (hm ▸ hs₂)
  exact ⟨k, hk, s, hks, hp.sub_zsmul_eq _⟩

/-- A continuous function that is injective where it is between two levels and lies beyond them on
both sides at the ends of an interval takes the values between them on a subinterval, each once. -/
theorem exists_bijOn_levels {f : ℝ → ℝ} (hf : Continuous f) {l h u v : ℝ} (hlh : l ≤ h)
    (huv : u < v) (hl : f l < u) (hh : v < f h)
    (hinj : InjOn f {t ∈ Icc l h | f t ∈ Icc u v}) :
    ∃ a b, a < b ∧ l ≤ a ∧ b ≤ h ∧ BijOn f (Icc a b) (Icc u v) ∧
      ∀ t ∈ Icc l h, f t ∈ Icc u v → t ∈ Icc a b := by
  obtain ⟨a, ha, hfa⟩ := intermediate_value_Icc hlh hf.continuousOn
    (show u ∈ Icc (f l) (f h) from ⟨hl.le, by linarith⟩)
  obtain ⟨b, hb, hfb⟩ := intermediate_value_Icc hlh hf.continuousOn
    (show v ∈ Icc (f l) (f h) from ⟨by linarith, hh.le⟩)
  have huA : u ∈ Icc u v := left_mem_Icc.2 huv.le
  have hvA : v ∈ Icc u v := right_mem_Icc.2 huv.le
  have onlya : ∀ t ∈ Icc l h, f t = u → t = a := fun t ht he =>
    hinj ⟨ht, he ▸ huA⟩ ⟨ha, hfa ▸ huA⟩ (he.trans hfa.symm)
  have onlyb : ∀ t ∈ Icc l h, f t = v → t = b := fun t ht he =>
    hinj ⟨ht, he ▸ hvA⟩ ⟨hb, hfb ▸ hvA⟩ (he.trans hfb.symm)
  have below : ∀ t ∈ Icc l h, t < a → f t < u := by
    intro t ht hta
    by_contra hn
    obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc ht.1 hf.continuousOn
      (show u ∈ Icc (f l) (f t) from ⟨hl.le, not_lt.1 hn⟩)
    linarith [hc.2, onlya c ⟨hc.1, hc.2.trans ht.2⟩ hfc]
  have above : ∀ t ∈ Icc l h, b < t → v < f t := by
    intro t ht hbt
    by_contra hn
    obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc ht.2 hf.continuousOn
      (show v ∈ Icc (f t) (f h) from ⟨not_lt.1 hn, hh.le⟩)
    linarith [hc.1, onlyb c ⟨ht.1.trans hc.1, hc.2⟩ hfc]
  have hab : a < b := by
    rcases lt_trichotomy a b with h' | h' | h'
    · exact h'
    · rw [h', hfb] at hfa
      linarith
    · linarith [below b hb h']
  have hsub : ∀ t ∈ Icc l h, f t ∈ Icc u v → t ∈ Icc a b := fun t ht hft =>
    ⟨le_of_not_gt fun hlt => not_le.2 (below t ht hlt) hft.1,
      le_of_not_gt fun hlt => not_le.2 (above t ht hlt) hft.2⟩
  have hmid : ∀ t ∈ Icc a b, f t ∈ Icc u v := by
    intro t ht
    have ht' : t ∈ Icc l h := ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩
    by_contra hn
    rcases not_and_or.1 hn with h' | h'
    · obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc ht.2 hf.continuousOn
        (show u ∈ Icc (f t) (f b) from ⟨(not_le.1 h').le, hfb ▸ huv.le⟩)
      have := onlya c ⟨ht'.1.trans hc.1, hc.2.trans hb.2⟩ hfc
      have hta : t = a := le_antisymm (this ▸ hc.1) ht.1
      exact h' (hta ▸ hfa.ge)
    · obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc ht.1 hf.continuousOn
        (show v ∈ Icc (f a) (f t) from ⟨hfa ▸ huv.le, (not_le.1 h').le⟩)
      have := onlyb c ⟨ha.1.trans hc.1, hc.2.trans ht'.2⟩ hfc
      have htb : t = b := le_antisymm ht.2 (this ▸ hc.2)
      exact h' (htb ▸ hfb.le)
  refine ⟨a, b, hab, ha.1, hb.2, ⟨hmid, fun s hs t ht he => hinj ⟨⟨ha.1.trans hs.1,
    hs.2.trans hb.2⟩, hmid s hs⟩ ⟨⟨ha.1.trans ht.1, ht.2.trans hb.2⟩, hmid t ht⟩ he, ?_⟩, hsub⟩
  exact hfa ▸ hfb ▸ intermediate_value_Icc hab.le hf.continuousOn

/-! ### The shelf loops -/

/-- The boundary of the rectangle of half sides `4` and `2` with centre `(c, 0)` in coordinates
along the sheet. -/
def rectCoords (c : ℝ) : C(Circle, ℝ × ℝ) where
  toFun z := (rectPoint (c - 4) (c + 4) 0 (-2) 2 z 0, rectPoint (c - 4) (c + 4) 0 (-2) 2 z 2)
  continuous_toFun := by
    have h : Continuous fun z : Circle => rectPoint (c - 4) (c + 4) 0 (-2) 2 (z : ℂ) :=
      continuous_rectPoint continuous_const continuous_const continuous_const continuous_const
        continuous_const continuous_subtype_val Circle.coe_ne_zero
    exact ((PiLp.continuous_apply 2 _ 0).comp h).prodMk ((PiLp.continuous_apply 2 _ 2).comp h)

/-- The loop of the shelf over the boundary of that rectangle. -/
def shelfRect (c : ℝ) : C(Circle, E3) :=
  ⟨fun z => pairSheet.point 1 (rectCoords c z),
    pairSheet_isGood.continuous_point' continuous_const (rectCoords c).continuous⟩

/-- The rectangle in coordinates. -/
theorem rect_bounds (c : ℝ) (z : Circle) :
    (rectCoords c z).1 ∈ Icc (c - 4) (c + 4) ∧ (rectCoords c z).2 ∈ Icc (-2 : ℝ) 2 ∧
      ((rectCoords c z).1 = c - 4 ∨ (rectCoords c z).1 = c + 4 ∨
        (rectCoords c z).2 = -2 ∨ (rectCoords c z).2 = 2) := by
  obtain ⟨-, h₀, h₂, h⟩ := rectPoint_mem (x₀ := c - 4) (x₁ := c + 4) (y := 0) (z₀ := -2) (z₁ := 2)
    (Circle.coe_ne_zero z)
  rw [uIcc_of_le (by linarith)] at h₀
  rw [uIcc_of_le (by norm_num)] at h₂
  exact ⟨h₀, h₂, h⟩

/-- In the rectangle the thin domain is met. -/
theorem outerQ_le_one_of_rect {c : ℝ} (hc : c = 3250 ∨ c = 3550) {v : ℝ × ℝ}
    (hy : v.1 ∈ Icc (c - 4) (c + 4)) (hz : v.2 ∈ Icc (-2 : ℝ) 2) : pairSheet.outerQ v ≤ 1 := by
  obtain ⟨hy₁, hy₂⟩ := hy
  refine outerQ_le_one_of_window ?_ (pairLobes_eq_one ?_)
    ⟨by linarith [hz.1], by linarith [hz.2]⟩
  · rcases hc with rfl | rfl <;> constructor <;> linarith
  · rcases hc with rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (by nlinarith)))
    · exact Or.inr (Or.inr (Or.inl (by nlinarith)))

/-- In the rectangle the first two holes are passed. -/
theorem four_le_holeQ_of_rect {c : ℝ} (hc : c = 3250 ∨ c = 3550) {v : ℝ × ℝ}
    (hy : v.1 ∈ Icc (c - 4) (c + 4)) :
    4 ≤ pairSheet.holeQ 0 v ∧ 4 ≤ pairSheet.holeQ 1 v := by
  obtain ⟨hy₁, hy₂⟩ := hy
  constructor <;>
    (refine four_le_holeQ (Or.inl (le_abs.2 (Or.inl ?_)))
     rcases hc with rfl | rfl <;> simp [pairSheet] <;> linarith)

/-- The loops lie in the shelf. -/
theorem shelfRect_mem_shelf {c : ℝ} (hc : c = 3250 ∨ c = 3550) (z : Circle) :
    shelfRect c z ∈ pairSheet.shelf := by
  obtain ⟨hy, hz, hside⟩ := rect_bounds c z
  refine ⟨pairSheet_isGood.across_point _ _, ?_, fun i => ?_⟩
  · exact (SheetData.sheetPlane_point _ _ _).symm ▸ outerQ_le_one_of_rect hc hy hz
  obtain ⟨h₀, h₁⟩ := four_le_holeQ_of_rect hc hy (v := (_, _))
  show 4 ≤ pairSheet.holeQ i (sheetPlane (pairSheet.point 1 _))
  rw [SheetData.sheetPlane_point]
  fin_cases i
  · exact h₀
  · exact h₁
  all_goals
    refine four_le_holeQ ?_
    rcases hside with h | h | h | h <;> rcases hc with rfl | rfl <;>
      simp [pairSheet, h] at hy ⊢ <;> norm_num at hy ⊢

/-- The loops are contractible in the thick sheet. -/
theorem shelfRect_nullhomotopic {c : ℝ} (hc : c = 3250 ∨ c = 3550) :
    ∃ γ : C(Circle, {p : E3 | 1 ≤ pairSheet.colFun p}),
      (∀ z, (γ z : E3) = shelfRect c z) ∧ γ.Nullhomotopic := by
  have hmem : ∀ v : ℝ × ℝ, v.1 ∈ Icc (c - 4) (c + 4) → v.2 ∈ Icc (-2 : ℝ) 2 →
      pairSheet.point 1 v ∈ {p : E3 | 1 ≤ pairSheet.colFun p} := fun v h₁ h₂ => by
    refine pairSheet_isGood.one_le_colFun ?_ ?_ ?_ ?_ <;>
      simp only [pairSheet_isGood.across_point, SheetData.sheetPlane_point]
    · norm_num
    · linarith [outerQ_le_one_of_rect hc h₁ h₂]
    · linarith [(four_le_holeQ_of_rect hc h₁).1]
    · linarith [(four_le_holeQ_of_rect hc h₁).2]
  let v : I → Circle → ℝ × ℝ := fun s z =>
    ((1 - (s : ℝ)) * (rectCoords c z).1 + s * c, (1 - (s : ℝ)) * (rectCoords c z).2)
  have hv : ∀ s z, (v s z).1 ∈ Icc (c - 4) (c + 4) ∧ (v s z).2 ∈ Icc (-2 : ℝ) 2 := fun s z => by
    obtain ⟨hy, hz, -⟩ := rect_bounds c z
    refine ⟨convex_Icc _ _ hy ⟨by linarith, by linarith⟩ (sub_nonneg.2 s.2.2) s.2.1 (by ring), ?_⟩
    simpa [v] using convex_Icc (-2 : ℝ) 2 hz (show (0 : ℝ) ∈ Icc (-2) 2 by norm_num)
      (sub_nonneg.2 s.2.2) s.2.1 (by ring)
  refine ⟨⟨fun z => ⟨shelfRect c z, hmem _ (rect_bounds c z).1 (rect_bounds c z).2.1⟩,
    (shelfRect c).continuous.subtype_mk _⟩, fun z => rfl,
    ⟨⟨_, hmem (c, 0) ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩⟩, ?_⟩⟩
  have hvc : Continuous fun q : I × Circle => v q.1 q.2 := by
    simp only [v]
    generalize rectCoords c = r
    fun_prop
  refine ⟨⟨⟨fun q => ⟨pairSheet.point 1 (v q.1 q.2), hmem _ (hv _ _).1 (hv _ _).2⟩,
    (pairSheet_isGood.continuous_point' continuous_const hvc).subtype_mk _⟩,
    fun z => Subtype.ext ?_, fun z => Subtype.ext ?_⟩⟩
  · simp [v, shelfRect]
  · simp [v]

/-- **A shelf loop slides to a plane of constant `y`** where the sheet ascends. -/
theorem shelfRect_homotopic {X : Set E3} {c Y : ℝ} (hY : Y ≤ c - 4)
    (hmono : MonotoneOn pairX (Icc Y (c + 4)))
    (hX : ∀ p : E3, p 0 ∈ Icc (pairX (c - 4) + 1) (pairX (c + 4) + 1) → p 1 ∈ Icc Y (c + 4) →
      p 2 ∈ Icc (-2 : ℝ) 2 →
      (p 0 = pairX (c - 4) + 1 ∨ p 0 = pairX (c + 4) + 1 ∨ p 2 = -2 ∨ p 2 = 2) →
      (1 ≤ pairSheet.across p ^ 2 ∨ p 1 = Y) → p ∈ X) :
    ∃ (h₀ : ∀ z, shelfRect c z ∈ X)
      (h : rectBoundary (pairX (c - 4) + 1) (pairX (c + 4) + 1) Y (-2) 2 ⊆ X),
      (⟨fun z => ⟨shelfRect c z, h₀ z⟩, (shelfRect c).continuous.subtype_mk _⟩ :
        C(Circle, X)).Homotopic (rectLoopIn h) := by
  have hc : pairX (c - 4) + 1 ≤ pairX (c + 4) + 1 := add_le_add
    (hmono ⟨hY, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)) le_rfl
  set xl := pairX (c - 4) + 1 with hxl
  set xr := pairX (c + 4) + 1 with hxr
  have hp : ∀ z, pairX (rectCoords c z).1 + 1 ∈ Icc xl xr := fun z => by
    obtain ⟨⟨y₁, y₂⟩, -, -⟩ := rect_bounds c z
    exact ⟨add_le_add (hmono ⟨hY, by linarith⟩ ⟨by linarith, y₂⟩ y₁) le_rfl,
      add_le_add (hmono ⟨by linarith, y₂⟩ ⟨by linarith, le_rfl⟩ y₂) le_rfl⟩
  let S : I → Circle → E3 := fun s z => !₂[pairX (rectCoords c z).1 + 1,
    (1 - (s : ℝ)) * (rectCoords c z).1 + s * Y, (rectCoords c z).2]
  let T : I → Circle → E3 := fun s z => !₂[(1 - (s : ℝ)) * (pairX (rectCoords c z).1 + 1) +
      s * (xl + ((rectCoords c z).1 - (c - 4)) / 8 * (xr - xl)), Y, (rectCoords c z).2]
  have hXc : Continuous pairX := pairSheet_isGood.contDiff_X.continuous
  have hSc : Continuous fun q : I × Circle => S q.1 q.2 := by
    simp only [S]
    generalize rectCoords c = r
    fun_prop
  have hTc : Continuous fun q : I × Circle => T q.1 q.2 := by
    simp only [T]
    generalize rectCoords c = r
    fun_prop
  have hS : ∀ s z, S s z ∈ X := fun s z => by
    obtain ⟨⟨y₁, y₂⟩, hz, hside⟩ := rect_bounds c z
    set y := (rectCoords c z).1 with hy
    have hy' : (1 - (s : ℝ)) * y + s * Y ∈ Icc Y y :=
      convex_Icc _ _ ⟨by linarith, le_rfl⟩ ⟨le_rfl, by linarith⟩ (sub_nonneg.2 s.2.2) s.2.1
        (by ring)
    refine hX _ (hp z) ⟨hy'.1, hy'.2.trans y₂⟩ hz ?_ (Or.inl ?_)
    · rcases hside with h | h | h | h
      · exact Or.inl (by simp [S, ← hy, h, hxl])
      · exact Or.inr (Or.inl (by simp [S, ← hy, h, hxr]))
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
    · have h := hmono ⟨hy'.1, hy'.2.trans y₂⟩ ⟨by linarith, y₂⟩ hy'.2
      refine one_le_pow₀ ?_
      show 1 ≤ (pairX y + 1 - pairX ((1 - (s : ℝ)) * y + s * Y)) / 1
      linarith
  have hT : ∀ s z, T s z ∈ X := fun s z => by
    obtain ⟨⟨y₁, y₂⟩, hz, hside⟩ := rect_bounds c z
    have hq : xl + ((rectCoords c z).1 - (c - 4)) / 8 * (xr - xl) ∈ Icc xl xr := by
      constructor <;> nlinarith
    refine hX _ (convex_Icc _ _ (hp z) hq (sub_nonneg.2 s.2.2) s.2.1 (by ring))
      ⟨le_rfl, show Y ≤ c + 4 by linarith⟩ hz ?_ (Or.inr rfl)
    rcases hside with h | h | h | h
    · left
      simp [T, h, ← hxl]
      ring
    · right; left
      simp [T, h, ← hxr]
      ring
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  have hSp : ∀ z, S 0 z = shelfRect c z := fun z => by
    ext i
    fin_cases i <;> simp [S, shelfRect, SheetData.point, pairSheet, add_comm]
  have hTr : ∀ z, T 1 z = rectPoint xl xr Y (-2) 2 z := by
    intro z
    ext i
    fin_cases i <;> simp [T, rectCoords, rectPoint_zero, rectPoint_one, rectPoint_two]
    ring
  have h : rectBoundary (pairX (c - 4) + 1) (pairX (c + 4) + 1) Y (-2) 2 ⊆ X := by
    rintro p ⟨e₁, e₀, e₂, hside⟩
    rw [uIcc_of_le hc] at e₀
    rw [uIcc_of_le (by norm_num)] at e₂
    exact hX p e₀ (e₁ ▸ ⟨le_rfl, by linarith⟩) e₂ hside (Or.inr e₁)
  refine ⟨fun z => hSp z ▸ hS 0 z, h, ?_⟩
  let γ : C(Circle, X) := ⟨fun z => ⟨S 1 z, hS 1 z⟩,
    (hSc.comp (Continuous.prodMk_right (1 : I))).subtype_mk _⟩
  refine ContinuousMap.Homotopic.trans (g := γ)
    ⟨⟨⟨fun q => ⟨S q.1 q.2, hS q.1 q.2⟩, hSc.subtype_mk _⟩, fun z => Subtype.ext (hSp z),
      fun z => rfl⟩⟩
    ⟨⟨⟨fun q => ⟨T q.1 q.2, hT q.1 q.2⟩, hTc.subtype_mk _⟩, fun z => Subtype.ext ?_,
      fun z => Subtype.ext (hTr z)⟩⟩
  show T 0 z = S 1 z
  simp [S, T]

/-- The transition at `1/10` is below `1/50`, and that at `9/10` above `49/50`. -/
theorem smoothTransition_tenth :
    Real.smoothTransition (1/10) ≤ 1/50 ∧ 49/50 ≤ Real.smoothTransition (9/10) := by
  have he : 49 * Real.exp (-10) ≤ Real.exp (-(10/9)) := by
    calc 49 * Real.exp (-10) ≤ Real.exp (80/9) * Real.exp (-10) :=
          mul_le_mul_of_nonneg_right (le_trans (by norm_num)
            (Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 80/9))) (Real.exp_pos _).le
      _ = Real.exp (-(10/9)) := by rw [← Real.exp_add]; norm_num
  have hsum := add_pos (Real.exp_pos (-10)) (Real.exp_pos (-(10/9)))
  constructor <;> norm_num [Real.smoothTransition, expNegInvGlue] <;>
    rw [div_le_div_iff₀ (by linarith) (by linarith)] <;> linarith

/-! ### The group -/

include hLK hregion hKp hlen hnear in
/-- An unmoved point of a box on a placed core is near an edge that is not clear of the box. -/
theorem exists_time_of_unmoved {j : Fin 2} {t : ℝ} {b : Point × Point}
    (hu : Unmoved (L j t)) (hb : L j t ∈ intBox b) :
    ∃ k < (pairCorePolygons j).length,
      ¬Clear b.1 b.2 ((pairCorePolygons j).getD (k % (pairCorePolygons j).length) (0, 0, 0))
        ((pairCorePolygons j).getD ((k + 1) % (pairCorePolygons j).length) (0, 0, 0)) ∧
      ∃ s ∈ Icc (e j k) (e j (k + 1)), K j s = L j t ∧ L j s = L j t := by
  rw [hLK] at hu
  have he : L j t = K j t := (hLK j t).trans (pairPlacement_one_eq_self (hregion j t) hu)
  obtain ⟨k, hk, s, hs, hst⟩ := exists_break_interval (hKp j) (hlen j) t
  refine ⟨k, hk, fun hc => ?_, s, hs, hst.trans he.symm, by rw [hLK, hLK, hst]⟩
  obtain ⟨x, hx, hd⟩ := hnear j k s hs
  exact notMem_intBox_of_clear hc hx hd (by rw [hst, ← he]; exact hb)

include hLK hregion hKp hlen hnear in
/-- Unmoved points of the clear boxes lie in the complement. -/
theorem mem_complementOf_of_clearBox {J : Finset (Fin 2)} {p : E3} (hu : Unmoved p)
    (hb : ∃ b ∈ clearBoxes, p ∈ intBox b) : p ∈ (L.complementOf J : Set E3) := by
  obtain ⟨b, hb, hpb⟩ := hb
  rw [SetLike.mem_coe, Knot.Link.mem_complementOf]
  intro j _ t ht
  obtain ⟨k, hk, hnot, -⟩ := exists_time_of_unmoved hLK hregion hKp hlen hnear (b := b)
    (ht.symm ▸ hu) (ht.symm ▸ hpb)
  exact hnot (clear_clearBoxes j k hk b hb)

/-- A point between two points of a box in every coordinate is in the box. -/
theorem mem_intBox_of_between {b : Point × Point} {x₀ x₁ y₀ y₁ z₀ z₁ : ℝ} {p : E3}
    (h₀ : p 0 ∈ Icc x₀ x₁) (h₁ : p 1 ∈ Icc y₀ y₁) (h₂ : p 2 ∈ Icc z₀ z₁)
    (hl : !₂[x₀, y₀, z₀] ∈ intBox b) (hh : !₂[x₁, y₁, z₁] ∈ intBox b) : p ∈ intBox b := by
  obtain ⟨⟨a₀, -⟩, ⟨a₁, -⟩, a₂, -⟩ := mk_mem_intBox_iff.1 hl
  obtain ⟨⟨-, c₀⟩, ⟨-, c₁⟩, -, c₂⟩ := mk_mem_intBox_iff.1 hh
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;>
    linarith [h₀.1, h₀.2, h₁.1, h₁.2, h₂.1, h₂.2]

/-- Between the path of the moving bore and the bore nothing is moved. -/
theorem unmoved_of_flat {p : E3} (h₁ : p 1 ∈ Icc (3000 : ℝ) 3501) (h₂ : -2 ≤ p 2) : Unmoved p :=
  Or.inr ⟨by linarith [h₁.1], by linarith [h₁.2], by linarith⟩

include hLK hregion hKp hlen hnear in
/-- The boundary of a rectangle between the bores lies in the complement if each of its sides lies
in one of the clear boxes. -/
theorem rectBoundary_subset_complementOf_of_clear {J : Finset (Fin 2)} {x₀ x₁ y z₀ z₁ : ℝ}
    (hx : x₀ ≤ x₁) (hz : z₀ ≤ z₁) (hy : y ∈ Icc (3000 : ℝ) 3501) (hz₀ : -2 ≤ z₀)
    (l r d u : Fin clearBoxes.length)
    (hl : !₂[x₀, y, z₀] ∈ intBox (clearBoxes.get l) ∧ !₂[x₀, y, z₁] ∈ intBox (clearBoxes.get l))
    (hr : !₂[x₁, y, z₀] ∈ intBox (clearBoxes.get r) ∧ !₂[x₁, y, z₁] ∈ intBox (clearBoxes.get r))
    (hd : !₂[x₀, y, z₀] ∈ intBox (clearBoxes.get d) ∧ !₂[x₁, y, z₀] ∈ intBox (clearBoxes.get d))
    (hu : !₂[x₀, y, z₁] ∈ intBox (clearBoxes.get u) ∧ !₂[x₁, y, z₁] ∈ intBox (clearBoxes.get u)) :
    rectBoundary x₀ x₁ y z₀ z₁ ⊆ (L.complementOf J : Set E3) := by
  rintro p ⟨e₁, e₀, e₂, hside⟩
  rw [uIcc_of_le hx] at e₀
  rw [uIcc_of_le hz] at e₂
  have hy' : p 1 ∈ Icc y y := e₁ ▸ ⟨le_rfl, le_rfl⟩
  refine mem_complementOf_of_clearBox hLK hregion hKp hlen hnear
    (unmoved_of_flat (e₁ ▸ hy) (hz₀.trans e₂.1)) ?_
  rcases hside with h | h | h | h
  · exact ⟨_, List.get_mem _ l, mem_intBox_of_between (h ▸ ⟨le_rfl, le_rfl⟩) hy' e₂ hl.1 hl.2⟩
  · exact ⟨_, List.get_mem _ r, mem_intBox_of_between (h ▸ ⟨le_rfl, le_rfl⟩) hy' e₂ hr.1 hr.2⟩
  · exact ⟨_, List.get_mem _ d, mem_intBox_of_between e₀ hy' (h ▸ ⟨le_rfl, le_rfl⟩) hd.1 hd.2⟩
  · exact ⟨_, List.get_mem _ u, mem_intBox_of_between e₀ hy' (h ▸ ⟨le_rfl, le_rfl⟩) hu.1 hu.2⟩

/-- Bounds of the sheet at the ends of the shelf rectangle round the bore of the arch. -/
theorem pairX_archEnds :
    pairX 3546 + 1 ∈ Icc (-49 : ℝ) (-37) ∧ pairX 3554 + 1 ∈ Icc (539 : ℝ) 551 := by
  obtain ⟨ht₁, ht₉⟩ := smoothTransition_tenth
  have h₁ := rise_share (a := (3545 : ℝ)) (b := 3555) (by norm_num) (1/10)
  have h₉ := rise_share (a := (3545 : ℝ)) (b := 3555) (by norm_num) (9/10)
  norm_num at h₁ h₉ ht₁ ht₉
  rw [pairX_arch (by norm_num), pairX_arch (by norm_num), h₁, h₉]
  constructor <;> constructor <;>
    linarith [Real.smoothTransition.nonneg (1/10 : ℝ), Real.smoothTransition.le_one (9/10 : ℝ)]

/-- Bounds of the sheet at the ends of the shelf rectangle round the bore of the band. -/
theorem pairX_bandEnds :
    pairX 3246 + 1 ∈ Icc (334 : ℝ) 369 ∧ pairX 3254 + 1 ∈ Icc (436 : ℝ) 471 := by
  rw [pairX_band (by norm_num) (by norm_num), pairX_band (by norm_num) (by norm_num)]
  have h₁ := (rise_le_of_le (a := (3245 : ℝ)) (b := 3255) (t := 3246) (by norm_num)).2
    (by norm_num)
  have h₂ := (le_rise_of_le (a := (3245 : ℝ)) (b := 3255) (t := 3254) (by norm_num)).2
    (by norm_num)
  constructor <;> constructor <;>
    linarith [rise_mem (3245 : ℝ) 3255 3246, rise_mem (3245 : ℝ) 3255 3254]

include hLK hregion hKp hlen hnear in
/-- **The loop round the second core at the height of the arch shrinks to a point.** -/
theorem killsLoop_archRight {p₀ : L.complementOf Finset.univ} {G : Type*} [Group G]
    (φ : FundamentalGroup (L.complementOf Finset.univ) p₀ →* G)
    (h : rectBoundary 150 (pairX 3554 + 1) 3500 (-2) 2 ⊆
      (L.complementOf Finset.univ : Set E3)) :
    FundamentalGroup.KillsLoop φ (rectLoopIn h) := by
  obtain ⟨-, hxr₁, hxr₂⟩ := pairX_archEnds
  have sub := fun {x₀ x₁ y z₀ z₁ : ℝ} =>
    rectBoundary_subset_complementOf_of_clear hLK hregion hKp hlen hnear (J := Finset.univ)
      (x₀ := x₀) (x₁ := x₁) (y := y) (z₀ := z₀) (z₁ := z₁)
  have hrY : ∀ y ∈ Icc (3270 : ℝ) 3500, rectBoundary 150 (pairX 3554 + 1) y (-2) 2 ⊆
      (L.complementOf Finset.univ : Set E3) := by
    rintro y ⟨hy₁, hy₂⟩
    refine sub (by linarith) (by norm_num) ⟨by linarith, by linarith⟩ le_rfl
      ⟨4, by decide⟩ ⟨5, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ ?_ ?_ ?_ ?_ <;>
      norm_num [clearBoxes, mk_mem_intBox_iff] <;> and_intros <;> linarith
  have hshrink : ∀ l ∈ Icc (150 : ℝ) 390, ∀ r ∈ Icc (500 : ℝ) 552, ∀ d ∈ Icc (-2 : ℝ) (-1),
      ∀ u ∈ Icc (1/2000 : ℝ) 2,
      rectBoundary l r 3270 d u ⊆ (L.complementOf Finset.univ : Set E3) := by
    rintro l ⟨hl₁, hl₂⟩ r ⟨hr₁, hr₂⟩ d ⟨hd₁, hd₂⟩ u ⟨hu₁, hu₂⟩
    refine sub (by linarith) (by linarith) (by norm_num) hd₁
      ⟨6, by decide⟩ ⟨7, by decide⟩ ⟨8, by decide⟩ ⟨9, by decide⟩ ?_ ?_ ?_ ?_ <;>
      norm_num [clearBoxes, mk_mem_intBox_iff] <;> and_intros <;> linarith
  have hU : ∀ y ∈ Icc (3235 : ℝ) 3270,
      rectBoundary 390 500 y (-1) (1/2000) ⊆ (L.complementOf Finset.univ : Set E3) := by
    rintro y ⟨hy₁, hy₂⟩
    refine sub (by norm_num) (by norm_num) ⟨by linarith, by linarith⟩ (by norm_num)
      ⟨10, by decide⟩ ⟨11, by decide⟩ ⟨12, by decide⟩ ⟨13, by decide⟩ ?_ ?_ ?_ ?_ <;>
      norm_num [clearBoxes, mk_mem_intBox_iff] <;> and_intros <;> linarith
  have mix : ∀ {a b s : ℝ}, s ∈ Icc (0 : ℝ) 1 → ∀ {l u : ℝ}, a ∈ Icc l u → b ∈ Icc l u →
      (1 - s) * a + s * b ∈ Icc l u := fun hs _ _ ha hb =>
    convex_Icc _ _ ha hb (sub_nonneg.2 hs.2) hs.1 (by ring)
  have fix' : ∀ s a : ℝ, (1 - s) * a + s * a = a := fun s a => by ring
  have h₁₂ : (3235 : ℝ) ≤ 3270 := by norm_num
  have k₁ : (rectLoopIn h).Homotopic (rectLoopIn (hrY 3270 ⟨le_rfl, by norm_num⟩)) :=
    rectLoopIn_homotopic (fun s hs => by
      simp only [fix']
      exact hrY _ (mix hs ⟨by norm_num, le_rfl⟩ ⟨le_rfl, by norm_num⟩)) _ _
  have k₂ : (rectLoopIn (hrY 3270 ⟨le_rfl, by norm_num⟩)).Homotopic
      (rectLoopIn (hU 3270 ⟨h₁₂, le_rfl⟩)) :=
    rectLoopIn_homotopic (fun s hs => by
      simp only [fix']
      exact hshrink _ (mix hs ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩)
        _ (mix hs ⟨by linarith, by linarith⟩ ⟨le_rfl, by norm_num⟩)
        _ (mix hs ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩)
        _ (mix hs ⟨by norm_num, le_rfl⟩ ⟨le_rfl, by norm_num⟩)) _ _
  have k₃ : (rectLoopIn (hU 3270 ⟨h₁₂, le_rfl⟩)).Homotopic
      (rectLoopIn (hU 3235 ⟨le_rfl, h₁₂⟩)) :=
    rectLoopIn_homotopic (fun s hs => by
      simp only [fix']
      exact hU _ (mix hs ⟨h₁₂, le_rfl⟩ ⟨le_rfl, h₁₂⟩)) _ _
  refine (FundamentalGroup.killsLoop_of_nullhomotopic φ ?_).of_homotopic
    ((k₁.trans k₂).trans k₃).symm
  refine rectLoopIn_nullhomotopic _ fun p h₀ h₁ h₂ => ?_
  rw [uIcc_of_le (by norm_num)] at h₀ h₂
  refine mem_complementOf_of_clearBox hLK hregion hKp hlen hnear
    (unmoved_of_flat (h₁ ▸ by norm_num) (le_trans (by norm_num) h₂.1))
    ⟨_, List.get_mem clearBoxes ⟨14, by decide⟩,
      mem_intBox_of_between h₀ (y₀ := 3235) (y₁ := 3235) (h₁ ▸ ⟨le_rfl, le_rfl⟩) h₂ ?_ ?_⟩ <;>
    norm_num [clearBoxes, mk_mem_intBox_iff]

include hLK hregion hKp hlen hnear in
/-- A shelf loop of the complement, slid to a plane, is killed there. -/
theorem killsLoop_slide {p₀ : L.complementOf Finset.univ} {G : Type*} [Group G]
    {φ : FundamentalGroup (L.complementOf Finset.univ) p₀ →* G}
    (hφ : ∀ γ : C(Circle, L.complementOf Finset.univ), (∀ z, (γ z : E3) ∈ pairSheet.shelf) →
      ∀ γ' : C(Circle, {p : E3 | 1 ≤ pairSheet.colFun p}), (∀ z, (γ' z : E3) = γ z) →
        γ'.Nullhomotopic → FundamentalGroup.KillsLoop φ γ)
    {c Y : ℝ} (hc : c = 3250 ∨ c = 3550) (hY : Y ≤ c - 4) (hY' : Y ∈ Icc (3000 : ℝ) 3501)
    (hmono : MonotoneOn pairX (Icc Y (c + 4))) (l r d u : Fin clearBoxes.length)
    (hl : !₂[pairX (c - 4) + 1, Y, -2] ∈ intBox (clearBoxes.get l) ∧
      !₂[pairX (c - 4) + 1, c + 4, 2] ∈ intBox (clearBoxes.get l))
    (hr : !₂[pairX (c + 4) + 1, Y, -2] ∈ intBox (clearBoxes.get r) ∧
      !₂[pairX (c + 4) + 1, c + 4, 2] ∈ intBox (clearBoxes.get r))
    (hd : !₂[pairX (c - 4) + 1, Y, -2] ∈ intBox (clearBoxes.get d) ∧
      !₂[pairX (c + 4) + 1, c + 4, -2] ∈ intBox (clearBoxes.get d))
    (hu : !₂[pairX (c - 4) + 1, Y, 2] ∈ intBox (clearBoxes.get u) ∧
      !₂[pairX (c + 4) + 1, c + 4, 2] ∈ intBox (clearBoxes.get u)) :
    ∃ h : rectBoundary (pairX (c - 4) + 1) (pairX (c + 4) + 1) Y (-2) 2 ⊆
        (L.complementOf Finset.univ : Set E3),
      FundamentalGroup.KillsLoop φ (rectLoopIn h) := by
  obtain ⟨h₀, h, hhom⟩ := shelfRect_homotopic (X := (L.complementOf Finset.univ : Set E3))
    hY hmono fun p e₀ e₁ e₂ hside hu' => by
      refine mem_complementOf_of_clearBox hLK hregion hKp hlen hnear
        (hu'.elim Or.inl fun e => unmoved_of_flat (e ▸ hY') e₂.1) ?_
      rcases hside with e | e | e | e
      · exact ⟨_, List.get_mem _ l,
          mem_intBox_of_between (e ▸ ⟨le_rfl, le_rfl⟩) e₁ e₂ hl.1 hl.2⟩
      · exact ⟨_, List.get_mem _ r,
          mem_intBox_of_between (e ▸ ⟨le_rfl, le_rfl⟩) e₁ e₂ hr.1 hr.2⟩
      · exact ⟨_, List.get_mem _ d,
          mem_intBox_of_between e₀ e₁ (e ▸ ⟨le_rfl, le_rfl⟩) hd.1 hd.2⟩
      · exact ⟨_, List.get_mem _ u,
          mem_intBox_of_between e₀ e₁ (e ▸ ⟨le_rfl, le_rfl⟩) hu.1 hu.2⟩
  obtain ⟨γ', hγ', hnull⟩ := shelfRect_nullhomotopic hc
  exact ⟨h, (hφ _ (fun z => shelfRect_mem_shelf hc z) γ' hγ' hnull).of_homotopic hhom⟩

include hLK hregion hKp hlen hnear in
/-- Where every other edge is clear of a box, the unmoved points of the placed cores in it lie on
the arc of the remaining edge between the given heights. -/
theorem honly_of_clear {i : Fin 2} {k₀ : ℕ} {a b : ℝ} {B : Point × Point} {J : Finset (Fin 2)}
    (hclear : ∀ j ∈ J, ∀ k < (pairCorePolygons j).length, ¬(j = i ∧ k = k₀) →
      Clear B.1 B.2 ((pairCorePolygons j).getD (k % (pairCorePolygons j).length) (0, 0, 0))
        ((pairCorePolygons j).getD ((k + 1) % (pairCorePolygons j).length) (0, 0, 0)))
    {y₀ y₁ : ℝ} (hab : ∀ t ∈ Icc (e i k₀) (e i (k₀ + 1)), K i t 1 ∈ Icc y₀ y₁ → t ∈ Icc a b)
    {j : Fin 2} (hj : j ∈ J) {t : ℝ} (hu : Unmoved (L j t)) (hy : L j t 1 ∈ Icc y₀ y₁)
    (hB : L j t ∈ intBox B) : ∃ s ∈ Icc a b, L j t = L i s := by
  obtain ⟨k, hk, hnot, s, hs, hKs, hLs⟩ :=
    exists_time_of_unmoved hLK hregion hKp hlen hnear hu hB
  obtain ⟨rfl, rfl⟩ : j = i ∧ k = k₀ := by
    by_contra hne
    exact hnot (hclear j hj k hk hne)
  exact ⟨s, hab s hs (hKs ▸ hy), hLs.symm⟩

end ArchMoved

open ArchMoved in
include hLK hregion hKp hlen hnear in
/-- **The side with the arch moved**: a homomorphism of the group of the two placed cores that
kills the loops of the shelf contractible in the thick sheet is trivial. -/
theorem eq_one_of_shelf_killed_archMoved (hK : ∀ i, Continuous (K i)) (he : ∀ i, StrictMono (e i))
    (harch : InjOn (fun t => K 0 t 1)
      {t ∈ Icc (e 0 41) (e 0 42) | K 0 t 1 ∈ Icc (3499 : ℝ) 3501})
    (hband : InjOn (fun t => K 1 t 1)
      {t ∈ Icc (e 1 78) (e 1 79) | K 1 t 1 ∈ Icc (3242 : ℝ) 3244})
    (T : Knot.Tube L) {G : Type*} [Group G] {p₀ : L.complementOf Finset.univ}
    (φ : FundamentalGroup (L.complementOf Finset.univ) p₀ →* G)
    (hφ : ∀ γ : C(Circle, L.complementOf Finset.univ), (∀ z, (γ z : E3) ∈ pairSheet.shelf) →
      ∀ γ' : C(Circle, {p : E3 | 1 ≤ pairSheet.colFun p}), (∀ z, (γ' z : E3) = γ z) →
        γ'.Nullhomotopic → FundamentalGroup.KillsLoop φ γ) :
    φ = 1 := by
  have hKc : ∀ i, Continuous fun t => K i t 1 := fun i =>
    (PiLp.continuous_apply 2 _ 1).comp (hK i)
  obtain ⟨⟨hxl₁, hxl₂⟩, hxr₁, hxr₂⟩ := pairX_archEnds
  -- the shelf loop round the bore of the arch gives the meridian of the first core
  obtain ⟨hbig, hkill⟩ := killsLoop_slide hLK hregion hKp hlen hnear hφ (c := 3550) (Y := 3500)
    (Or.inr rfl) (by norm_num) (by norm_num) (fun u hu v hv huv => by
      rw [pairX_arch (by linarith [hu.1]), pairX_arch (by linarith [hv.1])]
      linarith [rise_mono (a := (3545 : ℝ)) (b := 3555) (by norm_num) huv])
    ⟨2, by decide⟩ ⟨3, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩
    (by norm_num [clearBoxes, mk_mem_intBox_iff]; and_intros <;> linarith)
    (by norm_num [clearBoxes, mk_mem_intBox_iff]; and_intros <;> linarith)
    (by norm_num [clearBoxes, mk_mem_intBox_iff]; and_intros <;> linarith)
    (by norm_num [clearBoxes, mk_mem_intBox_iff]; and_intros <;> linarith)
  have hl : rectBoundary (pairX 3546 + 1) 150 3500 (-2) 2 ⊆
      (L.complementOf Finset.univ : Set E3) := by
    refine rectBoundary_subset_complementOf_of_clear hLK hregion hKp hlen hnear (by linarith)
      (by norm_num) (by norm_num) le_rfl
      ⟨2, by decide⟩ ⟨4, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ ?_ ?_ ?_ ?_ <;>
      norm_num [clearBoxes, mk_mem_intBox_iff] <;> and_intros <;> linarith
  have hr : rectBoundary 150 (pairX 3554 + 1) 3500 (-2) 2 ⊆
      (L.complementOf Finset.univ : Set E3) := by
    refine rectBoundary_subset_complementOf_of_clear hLK hregion hKp hlen hnear (by linarith)
      (by norm_num) (by norm_num) le_rfl
      ⟨4, by decide⟩ ⟨5, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ ?_ ?_ ?_ ?_ <;>
      norm_num [clearBoxes, mk_mem_intBox_iff] <;> and_intros <;> linarith
  norm_num at hbig hkill
  have hleft := (killsLoop_rectLoopIn_iff_left
    (uIcc_of_le (show pairX 3546 + 1 ≤ pairX 3554 + 1 by linarith) ▸
      ⟨by linarith, by linarith⟩) hbig hl hr
    (killsLoop_archRight hLK hregion hKp hlen hnear φ hr)).1 hkill
  have hmer₀ : FundamentalGroup.KillsLoop φ (T.meridianOf Finset.univ 0) := by
    have htop : 3501 < K 0 (e 0 41) 1 := by
      obtain ⟨x, hx, hxd⟩ := hnear 0 40 (e 0 41) ⟨(he 0).monotone (by norm_num), le_rfl⟩
      obtain ⟨α, β, -, -, hab, -, hd, -⟩ := exists_combination_near hx hxd
      norm_num [pairCorePolygons, abs_le] at hd
      linarith
    have hbot : K 0 (e 0 42) 1 < 3499 := by
      obtain ⟨x, hx, hxd⟩ := hnear 0 42 (e 0 42) ⟨le_rfl, (he 0).monotone (by norm_num)⟩
      obtain ⟨α, β, -, -, hab, -, hd, -⟩ := exists_combination_near hx hxd
      norm_num [pairCorePolygons, abs_le] at hd
      linarith
    obtain ⟨a, b, hab, hla, hbh, hbij, hsub⟩ := exists_bijOn_levels (f := fun t => -K 0 t 1)
      (hKc 0).neg ((he 0).monotone (by norm_num : 41 ≤ 42)) (u := -3501) (v := -3499)
      (by norm_num) (by linarith) (by linarith) fun s hs t ht h => by
        simp only [mem_ofPred_eq, mem_Icc] at hs ht
        exact harch ⟨hs.1, by linarith [hs.2.2], by linarith [hs.2.1]⟩
          ⟨ht.1, by linarith [ht.2.2], by linarith [ht.2.1]⟩ (neg_injective h)
    have harcK : ∀ t ∈ Icc a b, K 0 t 1 ∈ Icc (3499 : ℝ) 3501 ∧ L 0 t = K 0 t ∧
        |200000 * K 0 t 0 - 13| ≤ 20 ∧ |200000 * K 0 t 2 - 17| ≤ 20 := fun t ht => by
      obtain ⟨h₁, h₂⟩ := hbij.mapsTo ht
      obtain ⟨x, hx, hxd⟩ := hnear 0 41 t ⟨hla.trans ht.1, ht.2.trans hbh⟩
      obtain ⟨α, β, -, -, hαβ, e₀, -, e₂⟩ := exists_combination_near hx hxd
      norm_num [pairCorePolygons] at e₀ e₂
      rw [← add_mul, hαβ, one_mul] at e₀ e₂
      refine ⟨⟨by linarith, by linarith⟩, (hLK 0 t).trans
        (pairPlacement_one_of_off_bores (hregion 0 t) ?_ ?_), e₀, e₂⟩
      · exact le_abs.2 (Or.inr (by linarith))
      · exact le_abs.2 (Or.inl (by linarith))
    refine killsLoop_meridianOf_of_box (y₀ := 3499) (y₁ := 3501) (a := a) (b := b)
      ⟨fun t ht => ?_, fun s hs t ht h => ?_, fun v hv => ?_⟩ (fun t ht => ?_)
      (fun j _ t h₀ h₁ h₂ => ?_) T (Finset.mem_univ 0) hab ⟨by norm_num, by norm_num⟩ hl φ hleft
    · show L 0 t 1 ∈ _
      rw [(harcK t ht).2.1]
      exact (harcK t ht).1
    · refine hbij.injOn hs ht ?_
      show -K 0 s 1 = -K 0 t 1
      rw [← (harcK s hs).2.1, ← (harcK t ht).2.1]
      exact congrArg Neg.neg h
    · obtain ⟨t, ht, h⟩ := hbij.surjOn (show -v ∈ Icc (-3501 : ℝ) (-3499) from
        ⟨by linarith [hv.2], by linarith [hv.1]⟩)
      refine ⟨t, ht, ?_⟩
      show L 0 t 1 = v
      rw [(harcK t ht).2.1]
      exact neg_injective h
    · obtain ⟨-, e, e₀, e₂⟩ := harcK t ht
      rw [abs_le] at e₀ e₂
      rw [e]
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · refine honly_of_clear hLK hregion hKp hlen hnear (i := 0) (k₀ := 41) (B := archBox)
        (J := Finset.univ) (y₀ := 3499) (y₁ := 3501)
        (fun j _ k hk hne => clear_archBox j k hk hne)
        (fun t ht h => hsub t ht ⟨neg_le_neg h.2, neg_le_neg h.1⟩) (Finset.mem_univ j)
        (unmoved_of_flat ⟨by linarith [h₁.1], h₁.2⟩ h₂.1) h₁
        (mem_intBox_of_between h₀ h₁ h₂ (mk_mem_intBox_iff.2 ?_) (mk_mem_intBox_iff.2 ?_))
      all_goals norm_num [archBox]
      and_intros <;> linarith
  -- in the complement of the second core alone the loop round the bore of the band is a meridian
  have : PathConnectedSpace (L.complementOf Finset.univ) :=
    isPathConnected_iff_pathConnectedSpace.1 (T.isPathConnected_complementOf _)
  obtain ⟨ψ, hψ⟩ := T.exists_monoidHom_comp_map_inclusionOf
    (Finset.subset_univ ({1} : Finset (Fin 2))) φ fun i _ hi => by
      have h : i = 0 := by
        fin_cases i
        · rfl
        · simp at hi
      exact h ▸ hmer₀
  obtain ⟨⟨hbl₁, hbl₂⟩, hbr₁, hbr₂⟩ := pairX_bandEnds
  obtain ⟨hband', hkillb⟩ := killsLoop_slide hLK hregion hKp hlen hnear hφ (c := 3250) (Y := 3243)
    (Or.inl rfl) (by norm_num) (by norm_num) (fun u hu v hv huv => by
      rw [pairX_band (by linarith [hu.1]) (by linarith [hu.2]),
        pairX_band (by linarith [hv.1]) (by linarith [hv.2])]
      linarith [rise_mono (a := (3245 : ℝ)) (b := 3255) (by norm_num) huv])
    ⟨15, by decide⟩ ⟨16, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩
    (by norm_num [clearBoxes, mk_mem_intBox_iff]; and_intros <;> linarith)
    (by norm_num [clearBoxes, mk_mem_intBox_iff]; and_intros <;> linarith)
    (by norm_num [clearBoxes, mk_mem_intBox_iff]; and_intros <;> linarith)
    (by norm_num [clearBoxes, mk_mem_intBox_iff]; and_intros <;> linarith)
  norm_num at hband' hkillb
  have hb₁ := hband'.trans (L.complementOf_anti (Finset.subset_univ ({1} : Finset (Fin 2))))
  have hψb : FundamentalGroup.KillsLoop ψ (rectLoopIn hb₁) :=
    FundamentalGroup.KillsLoop.of_comp_map (γ := rectLoopIn hband')
      (L.inclusionOf (Finset.subset_univ _)) (hψ.symm ▸ hkillb)
  have htop : 3244 < K 1 (e 1 79) 1 := by
    obtain ⟨x, hx, hxd⟩ := hnear 1 79 (e 1 79) ⟨le_rfl, (he 1).monotone (by norm_num)⟩
    obtain ⟨α, β, -, -, hab, -, hd, -⟩ := exists_combination_near hx hxd
    norm_num [pairCorePolygons, abs_le] at hd
    linarith
  have hbot : K 1 (e 1 78) 1 < 3242 := by
    obtain ⟨x, hx, hxd⟩ := hnear 1 77 (e 1 78) ⟨(he 1).monotone (by norm_num), le_rfl⟩
    obtain ⟨α, β, -, -, hab, -, hd, -⟩ := exists_combination_near hx hxd
    norm_num [pairCorePolygons, abs_le] at hd
    linarith
  obtain ⟨a, b, hab, hla, hbh, hbij, hsub⟩ := exists_bijOn_levels (hKc 1)
    ((he 1).monotone (by norm_num : 78 ≤ 79)) (by norm_num) hbot htop hband
  have harcK : ∀ t ∈ Icc a b, L 1 t = K 1 t ∧
      |200000 * K 1 t 0 - 80800013| ≤ 20 ∧ |200000 * K 1 t 2 - -183| ≤ 20 := fun t ht => by
    obtain ⟨h₁, h₂⟩ := hbij.mapsTo ht
    obtain ⟨x, hx, hxd⟩ := hnear 1 78 t ⟨hla.trans ht.1, ht.2.trans hbh⟩
    obtain ⟨α, β, -, -, hαβ, e₀, -, e₂⟩ := exists_combination_near hx hxd
    norm_num [pairCorePolygons] at e₀ e₂
    refine ⟨(hLK 1 t).trans (pairPlacement_one_of_off_bores (hregion 1 t) ?_ ?_), ?_, ?_⟩
    · exact le_abs.2 (Or.inr (by linarith))
    · exact le_abs.2 (Or.inr (by linarith))
    · convert e₀ using 3
      rw [← add_mul, hαβ, one_mul]
    · convert e₂ using 3
      linear_combination (183 : ℝ) * hαβ
  have hmer₁ : FundamentalGroup.KillsLoop ψ (T.meridianOf {1} 1) := by
    refine killsLoop_meridianOf_of_box (y₀ := 3242) (y₁ := 3244) (a := a) (b := b)
      (hbij.congr fun t ht => ?_) (fun t ht => ?_) (fun j hj t h₀ h₁ h₂ => ?_) T
      (Finset.mem_singleton_self 1) hab ⟨by norm_num, by norm_num⟩ hb₁ ψ hψb
    · show K 1 t 1 = L 1 t 1
      rw [(harcK t ht).1]
    · obtain ⟨e, e₀, e₂⟩ := harcK t ht
      rw [abs_le] at e₀ e₂
      rw [e]
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · refine honly_of_clear hLK hregion hKp hlen hnear (i := 1) (k₀ := 78) (B := bandBox)
        (J := {1}) (y₀ := 3242) (y₁ := 3244) (fun j hj k hk hne => ?_) hsub hj
        (unmoved_of_flat ⟨by linarith [h₁.1], by linarith [h₁.2]⟩ h₂.1) h₁
        (mem_intBox_of_between h₀ h₁ h₂ ?_ ?_)
      · obtain rfl := Finset.mem_singleton.1 hj
        exact clear_bandBox k hk fun h => hne ⟨rfl, h⟩
      all_goals (norm_num [bandBox, mk_mem_intBox_iff]; and_intros <;> linarith)
  ext g
  rw [← hψ, MonoidHom.comp_apply, MonoidHom.one_apply]
  refine T.eq_one_of_forall_meridianOf {1} ψ (fun i hi => ?_) _
  obtain rfl := Finset.mem_singleton.1 hi
  exact hmer₁

end FarFloer.HaydenSundberg

end
