import Canon.FoamCategories.Webster.Proofs.CapLoopWindow

/-!
# A strand on the left of the box of a cap

A black strand next to the box of a cap in a gap, on its left, with the strands
of the box, gives the setting in which a loop under the box is computed: operators on the
diagrams modulo what is killed below the frame, the crossings of the red end of the box next to
the strand, and their relations. A loop under the box is then the loop of the setting.

## Main definitions

* `FloerLinks.Webster.Stendhal.frameSpan`: what the box can leave below a frame, with dots beside
  it.

## Main statements

* `FloerLinks.Webster.Stendhal.isPassSetting_left`: the setting.
* `FloerLinks.Webster.Stendhal.slide_slideBack_sub_mem`: the loop.
-/

noncomputable section

universe u v

namespace FloerLinks.Webster.Stendhal

open Canon Canon.Stendhal

open StendhalAlgebra (e x tau)
open FloerLinks.Webster (StrandOps IsPassSetting middle crossSign mirrorPlace)
open MulOpposite
open KLRAlgebra (nilCyc nilCycUp)

variable {I : Type u} {D : CartanDatum I} {k : Type v} [CommRing k] {P : KLRParameters D k}

section Helpers

variable {ℓ : ℕ} {Λ : Fin ℓ → I → ℕ} {M : I →₀ ℕ} {K : Submodule k (StendhalAlgebra P Λ M)}
  {hK : ∀ y ∈ K, ∀ z, y * z ∈ K}

/-- Products act in the opposite order. -/
theorem rightAct_rightAct (a b : StendhalAlgebra P Λ M) (v : StendhalAlgebra P Λ M ⧸ K) :
    rightAct K hK (op a) (rightAct K hK (op b) v) = rightAct K hK (op (b * a)) v := by
  rw [op_mul, map_mul, Module.End.mul_apply]

/-- Dots that pass an element one by one pass it as polynomials. -/
theorem dotHom_mul_eq {pos pos' : ℕ → ℕ} {n : ℕ} {a : StendhalAlgebra P Λ M}
    (h : ∀ c ≤ n, x P Λ M (pos c) * a = a * x P Λ M (pos' c)) (f : MvPolynomial ℕ k) :
    dotHom pos n f * a = a * dotHom pos' n f := by
  induction f using MvPolynomial.induction_on with
  | C r => rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes, Algebra.commutes]
  | add p q hp hq => rw [map_add, map_add, add_mul, mul_add, hp, hq]
  | mul_X p c hp =>
    rw [map_mul, map_mul, mul_assoc]
    rcases le_or_gt c n with hc | hc
    · rw [dotHom_X _ hc, dotHom_X _ hc, h c hc, ← mul_assoc, hp, mul_assoc]
    · rw [dotHom_X_of_lt _ hc, dotHom_X_of_lt _ hc, zero_mul, mul_zero, mul_zero, mul_zero]

/-- The triples with a red strand in the position `q` and a black one in the position `r`. -/
def redBlackSet (M : I →₀ ℕ) (ℓ q r : ℕ) : Set (Triple M ℓ) :=
  {w | w.1[q]? = some none ∧ IsBlackAt r w}

/-- A crossing away from the two positions keeps these triples. -/
theorem swap_mem_redBlackSet {q r b : ℕ} {w : Triple M ℓ} (h : w ∈ redBlackSet M ℓ q r)
    (h₁ : b ≠ q ∧ b + 1 ≠ q) (h₂ : b ≠ r ∧ b + 1 ≠ r) : w.swap b ∈ redBlackSet M ℓ q r :=
  ⟨by rw [Triple.swap, KLR.swapAt_getElem? _ (Ne.symm h₁.1) (Ne.symm h₁.2), h.1],
    h.2.swap (Ne.symm h₂.1) (Ne.symm h₂.2)⟩

/-- The two signs of a crossing at a pair of positions. -/
def pairSign (P : KLRParameters D k) (Λ : Fin ℓ → I → ℕ) (q : ℕ) : StendhalAlgebra P Λ M :=
  open Classical in ∑ w : Triple M ℓ, (if w.1[q]? = w.1[q + 1]? then (-1 : k) else 1) • e P Λ w

/-- The sign at one triple. -/
theorem e_mul_pairSign (w : Triple M ℓ) (q : ℕ) [Decidable (w.1[q]? = w.1[q + 1]?)] :
    e P Λ w * pairSign P Λ q =
      (if w.1[q]? = w.1[q + 1]? then (-1 : k) else 1) • e P Λ w := by
  classical
  rw [pairSign, Finset.mul_sum, Finset.sum_eq_single w]
  · rw [mul_smul_comm, StendhalAlgebra.e_mul_self]
    congr
  · exact fun u _ hu => by rw [mul_smul_comm, StendhalAlgebra.e_mul_of_ne P Λ (Ne.symm hu),
      smul_zero]
  · simp

/-- The signs commute with the dots. -/
theorem commute_pairSign_x (q b : ℕ) : Commute (pairSign P Λ q) (x P Λ M b) := by
  classical
  exact Commute.sum_left _ _ _ fun w _ =>
    (show Commute (e P Λ w) (x P Λ M b) from (StendhalAlgebra.x_mul_e P Λ b w).symm).smul_left _

/-- Two elements that agree below every triple are equal. -/
theorem eq_of_forall_e_mul {a b : StendhalAlgebra P Λ M}
    (h : ∀ w, e P Λ w * a = e P Λ w * b) : a = b := by
  rw [← one_mul a, ← one_mul b, ← StendhalAlgebra.sum_e P Λ, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun w _ => h w

/-- The signs commute with the crossings away from the pair. -/
theorem commute_pairSign_tau {q b : ℕ} (h : b + 1 < q ∨ q + 1 < b) :
    Commute (pairSign P Λ q) (tau P Λ M b) := by
  classical
  refine eq_of_forall_e_mul fun w => ?_
  rw [← mul_assoc, e_mul_pairSign, smul_mul_assoc, ← mul_assoc, e_mul_tau, mul_assoc,
    e_mul_pairSign, mul_smul_comm]
  congr 2
  simp only [Triple.swap, eq_iff_iff]
  rw [KLR.swapAt_getElem? _ (by omega) (by omega), KLR.swapAt_getElem? _ (by omega) (by omega)]

/-- The signs at two pairs commute. -/
theorem commute_pairSign (q r : ℕ) : Commute (pairSign (M := M) P Λ q) (pairSign P Λ r) := by
  classical
  refine eq_of_forall_e_mul fun w => ?_
  rw [← mul_assoc, ← mul_assoc, e_mul_pairSign, e_mul_pairSign, smul_mul_assoc, smul_mul_assoc,
    e_mul_pairSign, e_mul_pairSign, smul_comm]

end Helpers

variable {l : ℕ} {Λ : Fin (l + 2) → I → ℕ} {j : Fin (l + 1)} {g ν : I →₀ ℕ}
  {R : Set (StendhalAlgebra P (boxLabels Λ j) g)} {w₀ : Triple ν l} {p : ℕ}

variable (R) in
/-- The classes that the box can leave below a frame, with dots in the position `b` beside
them. -/
def frameSpan (h : w₀.IsGap j p) (b : ℕ) :
    Submodule k (StendhalAlgebra P Λ (ν + g) ⧸ frameKilled P Λ R h) :=
  Submodule.span k {v | ∃ r t, v = Submodule.Quotient.mk
    ((frame Λ g h).hom P r * x P Λ (ν + g) b ^ t)}

variable {h : w₀.IsGap j p} {b : ℕ}

/-- The class of the unit is in the span. -/
theorem mk_mem_frameSpan (r : StendhalAlgebra P (boxLabels Λ j) g) :
    (Submodule.Quotient.mk ((frame Λ g h).hom P r) :
      StendhalAlgebra P Λ (ν + g) ⧸ frameKilled P Λ R h) ∈ frameSpan R h b :=
  Submodule.subset_span ⟨r, 0, by rw [pow_zero, mul_one]⟩

/-- The span is stable under the window of the frame and dots beside it. -/
theorem rightAct_mem_frameSpan {a : StendhalAlgebra P Λ (ν + g)}
    (ha : a ∈ windowAlg P Λ (ν + g) p (KLR.size g + 2))
    (hb : Commute a (x P Λ (ν + g) b)) {v} (hv : v ∈ frameSpan R h b) :
    rightAct (frameKilled P Λ R h) (fun _ => mul_mem_frameKilled_right) (op a) v ∈
      frameSpan R h b := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨r, t, rfl⟩ := hv
    obtain ⟨r', hr', hc⟩ := exists_hom_eq (π := frame Λ g h) ha
    refine Submodule.subset_span ⟨r * r', t, ?_⟩
    rw [rightAct_mk, unop_op, mul_assoc, ← (hb.pow_right t).eq, ← mul_assoc, map_mul, ← hr', ← hc,
      ← mul_assoc ((frame Λ g h).hom P r)]
    congr 3
    rw [← Placement.hom_one, ← map_mul, mul_one]
  | zero => rw [map_zero]; exact zero_mem _
  | add v v' _ _ hv hv' => rw [map_add]; exact add_mem hv hv'
  | smul c v _ hv => rw [map_smul]; exact Submodule.smul_mem _ c hv

/-- The span is stable under the dots beside the frame. -/
theorem rightAct_x_mem_frameSpan {v} (hv : v ∈ frameSpan R h b) :
    rightAct (frameKilled P Λ R h) (fun _ => mul_mem_frameKilled_right)
      (op (x P Λ (ν + g) b)) v ∈ frameSpan R h b := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨r, t, rfl⟩ := hv
    exact Submodule.subset_span ⟨r, t + 1, by rw [rightAct_mk, unop_op, pow_succ, mul_assoc]⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add v v' _ _ hv hv' => rw [map_add]; exact add_mem hv hv'
  | smul c v _ hv => rw [map_smul]; exact Submodule.smul_mem _ c hv

/-- A strand of the box that would leave it kills the span. -/
theorem rightAct_exit_eq_zero (hR : HasBlackEdges R) {c : ℕ} (hc : c + 1 < KLR.size g + 2)
    (hb : b ≠ p + c ∧ b ≠ p + c + 1) {A : Set (Triple (ν + g) (l + 2))}
    (hA : ∀ w ∈ A, ∀ z : Triple g 2, insertBox w₀ p z = w →
      IsBlackAt 0 (z.swap c) ∨ IsBlackAt (KLR.size g + 2 - 1) (z.swap c))
    {v} (hv : v ∈ frameSpan R h b) :
    rightAct (frameKilled P Λ R h) (fun _ => mul_mem_frameKilled_right)
      (op (sumIdem P Λ A * tau P Λ (ν + g) (p + c))) v = 0 := by
  classical
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨r, t, rfl⟩ := hv
    rw [rightAct_mk, unop_op, Submodule.Quotient.mk_eq_zero]
    have hx : Commute (x P Λ (ν + g) b ^ t) (sumIdem P Λ A * tau P Λ (ν + g) (p + c)) :=
      Commute.pow_left ((commute_sumIdem_x A b).symm.mul_right
        (StendhalAlgebra.tau_mul_x P Λ hb.1 hb.2).symm) t
    rw [mul_assoc, hx.eq, ← mul_assoc, sumIdem, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
    refine Submodule.sum_mem _ fun w hw => ?_
    refine mul_mem_frameKilled_right ?_ _
    rw [← mul_one r, map_mul, Placement.hom_one, ← Placement.sum_idem, mul_assoc, Finset.sum_mul,
      Finset.mul_sum]
    refine Submodule.sum_mem _ fun z _ => ?_
    rw [idem_frame]
    by_cases hz : insertBox w₀ p z = w
    · rw [hz, ← mul_assoc (e P Λ w), StendhalAlgebra.e_mul_self, ← hz, ← idem_frame (P := P) h,
        ← Placement.hom_e, ← mul_assoc, ← map_mul]
      have hr : r * e P (boxLabels Λ j) z * tau P (boxLabels Λ j) g c ∈ R := by
        rw [mul_assoc, e_mul_tau, ← mul_assoc]
        exact hR _ _ (hA w (Finset.mem_filter.1 hw).2 z hz)
      have hu : (frame Λ g h).hom P (r * e P (boxLabels Λ j) z) * tau P Λ (ν + g) (p + c) =
          (frame Λ g h).hom P (r * e P (boxLabels Λ j) z * tau P (boxLabels Λ j) g c) := by
        obtain ⟨r', hr', hc'⟩ := exists_hom_eq (π := frame Λ g h)
          (tau_mem_windowAlg (P := P) (lam := Λ) (ν := ν + g) (a := p) (n := KLR.size g + 2)
            (b := p + c) (by omega) (by omega))
        conv_rhs => rw [map_mul, (frame Λ g h).hom_tau P hc, show (frame Λ g h).offset = p from rfl,
          ← hc', ← mul_assoc, ← Placement.hom_one, ← map_mul, mul_one]
      rw [hu]
      exact Submodule.mem_sup_left (Submodule.subset_span ⟨1, .inr ⟨_, hr, (mul_one _).symm⟩⟩)
    · rw [← mul_assoc (e P Λ _), StendhalAlgebra.e_mul_of_ne P Λ hz, zero_mul, mul_zero]
      exact zero_mem _
  | zero => rw [map_zero]
  | add v v' _ _ hv hv' => rw [map_add, hv, hv', add_zero]
  | smul c v _ hv => rw [map_smul, hv, smul_zero]

/-- The strands of a box inserted in a gap, by position. -/
theorem insertBox_getElem? (h : w₀.IsGap j p) (z : Triple g 2) {c : ℕ}
    (hc : c < KLR.size g + 2) : (insertBox w₀ p z).1[p + c]? = z.1[c]? := by
  have hp : (w₀.1.take p).length = p := by
    rw [List.length_take, Triple.length_eq]; exact min_eq_left h.1
  rw [insertBox_val, List.append_assoc, List.getElem?_append_right (by omega), hp,
    Nat.add_sub_cancel_left, List.getElem?_append_left (by rw [Triple.length_eq]; exact hc)]

/-- The red strands on the left of the second end of a box. -/
theorem redCount_take_succ_add {ℓ : ℕ} {M : I →₀ ℕ} {w : Triple M ℓ} {c₀ : ℕ}
    (hn : w.1[p]? = some none) (hc : redCount (w.1.take p) = c₀) :
    ∀ {m : ℕ}, (∀ c < m, IsBlackAt (p + 1 + c) w) → redCount (w.1.take (p + 1 + m)) = c₀ + 1
  | 0, _ => by
    obtain ⟨hp, hv⟩ := List.getElem?_eq_some_iff.1 hn
    rw [Nat.add_zero, List.take_succ_eq_append_getElem hp, hv, redCount_append, hc]
    rfl
  | m + 1, hb => by
    obtain ⟨i, hi⟩ := hb m (Nat.lt_succ_self m)
    obtain ⟨hp, hv⟩ := List.getElem?_eq_some_iff.1 hi
    rw [← Nat.add_assoc, List.take_succ_eq_append_getElem hp, hv, redCount_append,
      redCount_take_succ_add hn hc fun c hc' => hb c (Nat.lt_succ_of_lt hc')]
    rfl

/-- A pair of positions splits a triple. -/
theorem _root_.Canon.Stendhal.Triple.exists_split_of_getElem? {ℓ : ℕ} {M : I →₀ ℕ} (w : Triple M ℓ) {q : ℕ}
    {o o' : Option I} (h₀ : w.1[q]? = some o) (h₁ : w.1[q + 1]? = some o') :
    ∃ l₂, w.1 = w.1.take q ++ o :: o' :: l₂ ∧ q = (w.1.take q).length := by
  obtain ⟨hl0, g0⟩ := List.getElem?_eq_some_iff.1 h₀
  obtain ⟨hl1, g1⟩ := List.getElem?_eq_some_iff.1 h₁
  refine ⟨w.1.drop (q + 2), ?_, by rw [List.length_take]; omega⟩
  rw [← g0, ← g1, ← List.drop_eq_getElem_cons hl1, ← List.drop_eq_getElem_cons hl0,
    List.take_append_drop]

/-- Three positions split a triple. -/
theorem _root_.Canon.Stendhal.Triple.exists_split₃_of_getElem? {ℓ : ℕ} {M : I →₀ ℕ} (w : Triple M ℓ) {q : ℕ}
    {o o' o'' : Option I} (h₀ : w.1[q]? = some o) (h₁ : w.1[q + 1]? = some o')
    (h₂ : w.1[q + 2]? = some o'') :
    ∃ l₂, w.1 = w.1.take q ++ o :: o' :: o'' :: l₂ ∧ q = (w.1.take q).length := by
  obtain ⟨l₂, hw, hq⟩ := w.exists_split_of_getElem? h₀ h₁
  rw [hw, List.getElem?_append_right (by omega), ← hq, Nat.add_sub_cancel_left] at h₂
  rcases l₂ with _ | ⟨o₃, l₃⟩
  · simp at h₂
  · simp at h₂
    exact ⟨l₃, by rw [hw, h₂]; simp [← hq], hq⟩

/-- The value of a quotient of a power at a polynomial in the dots. -/
theorem dotHom_eval_divByMonic {ℓ : ℕ} {Λ : Fin ℓ → I → ℕ} {M : I →₀ ℕ} (pos : ℕ → ℕ) {n : ℕ}
    (hn : 1 ≤ n) (r : ℕ) :
    dotHom (P := P) (Λ := Λ) (M := M) pos n
        (((Polynomial.X : Polynomial (MvPolynomial ℕ k)) ^ r /ₘ
          (Polynomial.X - Polynomial.C (MvPolynomial.X 1))).eval (MvPolynomial.X 0)) =
      ∑ c ∈ Finset.range r, x P Λ M (pos 0) ^ c * x P Λ M (pos 1) ^ (r - 1 - c) := by
  rw [FloerLinks.Webster.X_pow_divByMonic_X_sub_C, Polynomial.eval_finsetSum, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp [dotHom_X _ (Nat.zero_le n), dotHom_X _ hn]

section Left

variable (R) (h' : w₀.IsGap j (p + 1))

/-- The positions of a strand on the left of the box in the place `0` and of the strands of the
box in the places `1, …`. -/
def leftPos (p c : ℕ) : ℕ := if c = 0 then p else p + 1 + c

/-- The operators with the strand on the left of the box. -/
def leftOuterOps :
    StrandOps I k (StendhalAlgebra P Λ (ν + g) ⧸ frameKilled P Λ R h') :=
  windowOps _ (fun _ => mul_mem_frameKilled_right) (frameSpan R h' p) (leftPos p) (KLR.size g)
    {p + 1, p + KLR.size g + 2} p j (p + 1)

/-- The operators with the strand between the red ends. -/
def middleOps {q : ℕ} (hq : w₀.IsGap j q) (p : ℕ) :
    StrandOps I k (StendhalAlgebra P Λ (ν + g) ⧸ frameKilled P Λ R hq) :=
  windowOps _ (fun _ => mul_mem_frameKilled_right) ⊤ (fun c => p + 1 + c) (KLR.size g)
    {p, p + KLR.size g + 2} p j (p + 1)

/-- The crossing of the strand with the left red end, inwards. -/
def leftIn : Module.End k (StendhalAlgebra P Λ (ν + g) ⧸ frameKilled P Λ R h') :=
  rightAct _ (fun _ => mul_mem_frameKilled_right)
    (op (tau P Λ (ν + g) p * sumIdem P Λ (redBlackSet (ν + g) (l + 2) p (p + 1))))

/-- The crossing of the strand with the left red end, outwards. -/
def leftOut : Module.End k (StendhalAlgebra P Λ (ν + g) ⧸ frameKilled P Λ R h') :=
  rightAct _ (fun _ => mul_mem_frameKilled_right)
    (op (tau P Λ (ν + g) p * sumIdem P Λ (redBlackSet (ν + g) (l + 2) (p + 1) p)))

variable {R}

/-- The bottom between the red ends, after the strand crosses the left one. -/
theorem reads_swap_left {L : ℕ → I} {w : Triple (ν + g) (l + 2)}
    (hw : Reads (leftPos p) (KLR.size g) {p + 1, p + KLR.size g + 2} p j L w) :
    Reads (fun c => p + 1 + c) (KLR.size g) {p, p + KLR.size g + 2} p j L (w.swap p) ∧
      w.swap p ∈ redBlackSet (ν + g) (l + 2) p (p + 1) := by
  have h0 : w.1[p]? = some (some (L 0)) := by simpa [leftPos] using hw.1 0 (Nat.zero_le _)
  have h1 : w.1[p + 1]? = some none := hw.2.1 _ (by simp)
  obtain ⟨g0, g1⟩ : (KLR.swapAt w.1 p)[p]? = some none ∧
      (KLR.swapAt w.1 p)[p + 1]? = some (some (L 0)) := by
    rcases KLR.swapAt_getElem?_self w.1 p with ⟨e0, e1⟩ | ⟨-, e⟩
    · exact ⟨e0.trans h1, e1.trans h0⟩
    · rw [h1] at e; simp at e
  refine ⟨⟨fun c hc => ?_, fun q hq => ?_, ?_⟩, g0, L 0, g1⟩
  · show (KLR.swapAt w.1 p)[p + 1 + c]? = _
    rcases Nat.eq_zero_or_pos c with rfl | hc'
    · exact g1
    · rw [KLR.swapAt_getElem? _ (by omega) (by omega)]
      simpa [leftPos, Nat.pos_iff_ne_zero.1 hc'] using hw.1 c hc
  · show (KLR.swapAt w.1 p)[q]? = _
    rcases hq with rfl | rfl
    · exact g0
    · rw [KLR.swapAt_getElem? _ (by omega) (by omega), hw.2.1 _ (by simp)]
  · show redCount ((KLR.swapAt w.1 p).take p) = _
    rw [show (KLR.swapAt w.1 p).take p = w.1.take p from List.ext_getElem? fun r => by
      rcases lt_or_ge r p with hr | hr
      · rw [List.getElem?_take_of_lt hr, List.getElem?_take_of_lt hr,
          KLR.swapAt_getElem? _ (by omega) (by omega)]
      · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]]
    exact hw.2.2

/-- The setting of a strand on the left of the box. -/
theorem isPassSetting_left (hR : HasBlackEdges R) :
    IsPassSetting P.Q (leftOuterOps R h') (middleOps R h' p) (leftIn R h') (leftOut R h')
      (Λ j.castSucc) (KLR.size g) := by
  classical
  set n := KLR.size g with hn
  have hwin : ∀ c, 1 ≤ c → c ≤ n →
      x P Λ (ν + g) (leftPos p c) ∈ windowAlg P Λ (ν + g) (p + 1) (n + 2) := fun c hc hc' =>
    x_mem_windowAlg (by simp only [leftPos]; split_ifs <;> omega)
      (by simp only [leftPos]; split_ifs <;> omega)
  have hcomm : ∀ a, 1 ≤ a → ∀ (A : Set (Triple (ν + g) (l + 2))),
      A = redBlackSet (ν + g) (l + 2) p (p + 1) ∨ A = redBlackSet (ν + g) (l + 2) (p + 1) p →
      Commute (tau P Λ (ν + g) (p + 1 + a)) (tau P Λ (ν + g) p * sumIdem P Λ A) := by
    intro a ha A hA
    refine (show Commute (tau P Λ (ν + g) (p + 1 + a)) (tau P Λ (ν + g) p) from
      (StendhalAlgebra.tau_mul_tau P Λ (show p + 1 < p + 1 + a by omega)).symm).mul_right
      (commute_sumIdem_tau fun w hw => ?_).symm
    rcases hA with rfl | rfl <;> exact swap_mem_redBlackSet hw (by omega) (by omega)
  have hout : ∀ c, 1 ≤ c → ∀ (A : Set (Triple (ν + g) (l + 2))),
      x P Λ (ν + g) (p + 1 + c) * (tau P Λ (ν + g) p * sumIdem P Λ A) =
        tau P Λ (ν + g) p * sumIdem P Λ A * x P Λ (ν + g) (p + 1 + c) := fun c hc A =>
    ((show Commute (x P Λ (ν + g) (p + 1 + c)) (tau P Λ (ν + g) p) from
      (StendhalAlgebra.tau_mul_x P Λ (show p + 1 + c ≠ p by omega)
        (show p + 1 + c ≠ p + 1 by omega)).symm).mul_right (commute_sumIdem_x A _).symm).eq
  refine
    { klr₀ := isKLR_windowOps
        { top_le := le_rfl
          pos_eq := fun a ha _ => by simp [leftPos]; omega
          inj := fun c c' _ _ e => by simp only [leftPos] at e; split_ifs at e <;> omega
          notMem := fun c hc => by
            simp only [leftPos, Set.mem_insert_iff, Set.mem_singleton_iff]; split_ifs <;> omega
          le_start := by omega } (fun c hc v hv => ?_) fun a ha ha' v hv => ?_
      klr₁ := isKLR_windowOps
        { top_le := le_rfl
          pos_eq := fun a _ _ => ⟨rfl, rfl⟩
          inj := fun c c' _ _ e => by omega
          notMem := fun c hc => by simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega
          le_start := by omega } (fun _ _ _ _ => trivial) fun _ _ _ _ _ => trivial
      U_mem := ?_
      U_ev := ?_
      D_ev := ?_
      U_T := ?_
      D_T := ?_
      D_U := ?_
      D_T_U := ?_ }
  · rcases Nat.eq_zero_or_pos c with rfl | hc'
    · exact rightAct_x_mem_frameSpan hv
    · exact rightAct_mem_frameSpan (hwin c hc' hc) (StendhalAlgebra.x_mul_x P Λ _ _) hv
  · exact rightAct_mem_frameSpan (tau_mem_windowAlg (by omega) (by omega))
      (StendhalAlgebra.tau_mul_x P Λ (by omega) (by omega)) hv
  · intro L v hv
    refine Submodule.mem_inf.2 ⟨rightAct_mem_readState hv.1 fun w hw => ?_, trivial⟩
    obtain ⟨h1, h2⟩ := reads_swap_left hw
    exact ⟨_, _, h1, by rw [← mul_assoc, e_mul_tau, mul_assoc, e_mul_sumIdem h2]⟩
  · intro f v
    simp only [leftIn, leftOuterOps, middleOps, windowOps_ev, rightAct_rightAct]
    refine congrArg (fun a => rightAct _ _ (op a) v) (dotHom_mul_eq (fun c hc => ?_) f)
    rcases Nat.eq_zero_or_pos c with rfl | hc'
    · simp only [show leftPos p 0 = p from if_pos rfl, Nat.add_zero]
      have hA : ∀ u ∈ redBlackSet (ν + g) (l + 2) p (p + 1),
          (x P Λ (ν + g) p * tau P Λ (ν + g) p) * e P Λ u =
            (tau P Λ (ν + g) p * x P Λ (ν + g) (p + 1)) * e P Λ u := by
        rintro u ⟨hu0, i, hu1⟩
        obtain ⟨l₂, hs, hl⟩ := u.exists_split_of_getElem? hu0 hu1
        have := StendhalAlgebra.x_mul_tau_left P Λ hs hl
        rwa [if_neg (by simp), sub_mul, sub_eq_zero] at this
      rw [← mul_assoc, mul_assoc (tau P Λ (ν + g) p), (commute_sumIdem_x _ _).eq, ← mul_assoc,
        sumIdem, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun u hu => hA u (Finset.mem_filter.1 hu).2
    · rw [show leftPos p c = p + 1 + c from if_neg (by omega)]
      exact hout c hc' _
  · intro f v
    simp only [leftOut, leftOuterOps, middleOps, windowOps_ev, rightAct_rightAct]
    refine congrArg (fun a => rightAct _ _ (op a) v) (dotHom_mul_eq (fun c hc => ?_) f)
    rcases Nat.eq_zero_or_pos c with rfl | hc'
    · simp only [show leftPos p 0 = p from if_pos rfl, Nat.add_zero]
      have hA : ∀ u ∈ redBlackSet (ν + g) (l + 2) (p + 1) p,
          (x P Λ (ν + g) (p + 1) * tau P Λ (ν + g) p) * e P Λ u =
            (tau P Λ (ν + g) p * x P Λ (ν + g) p) * e P Λ u := by
        rintro u ⟨hu1, i, hu0⟩
        obtain ⟨l₂, hs, hl⟩ := u.exists_split_of_getElem? hu0 hu1
        have := StendhalAlgebra.tau_mul_x_left P Λ hs hl
        rw [if_neg (by simp), sub_mul, sub_eq_zero] at this
        exact this.symm
      rw [← mul_assoc, mul_assoc (tau P Λ (ν + g) p), (commute_sumIdem_x _ _).eq, ← mul_assoc,
        sumIdem, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun u hu => hA u (Finset.mem_filter.1 hu).2
    · rw [show leftPos p c = p + 1 + c from if_neg (by omega)]
      exact hout c hc' _
  · intro a ha _ v
    simp only [leftIn, leftOuterOps, middleOps, windowOps, rightAct_rightAct]
    rw [(hcomm a ha _ (.inl rfl)).eq]
  · intro a ha _ v
    simp only [leftOut, leftOuterOps, middleOps, windowOps, rightAct_rightAct]
    rw [(hcomm a ha _ (.inr rfl)).eq]
  · intro L v hv
    simp only [leftIn, leftOut, leftOuterOps, windowOps_ev, rightAct_rightAct]
    refine rightAct_congr hv.1 fun w hw => ?_
    have h0 : w.1[p]? = some (some (L 0)) := by simpa [leftPos] using hw.1 0 (Nat.zero_le _)
    have h1 : w.1[p + 1]? = some none := hw.2.1 _ (by simp)
    obtain ⟨l₂, hs, hl⟩ := w.exists_split_of_getElem? h0 h1
    have hm : redCount (w.1.take p) = (j.castSucc : Fin (l + 2)) := by simpa using hw.2.2
    rw [map_pow, dotHom_X _ (Nat.zero_le _), show leftPos p 0 = p from if_pos rfl,
      show ∀ a b : StendhalAlgebra P Λ (ν + g), e P Λ w * (tau P Λ (ν + g) p * a *
        (tau P Λ (ν + g) p * b)) = tau P Λ (ν + g) p * (e P Λ (w.swap p) * a) *
          (tau P Λ (ν + g) p * b) from fun a b => by
        rw [← mul_assoc, ← mul_assoc (e P Λ w), e_mul_tau, mul_assoc (tau P Λ (ν + g) p)],
      e_mul_sumIdem (reads_swap_left hw).2, mul_assoc, ← mul_assoc (e P Λ (w.swap p)), e_mul_tau,
      Triple.swap_swap, mul_assoc (tau P Λ (ν + g) p) (e P Λ w),
      e_mul_sumIdem (show w ∈ redBlackSet _ _ (p + 1) p from ⟨h1, L 0, h0⟩), ← mul_assoc,
      StendhalAlgebra.tau_sq_black_red P Λ hs hm hl]
    exact ((show Commute (e P Λ w) (x P Λ (ν + g) p) from
      (StendhalAlgebra.x_mul_e P Λ p w).symm).pow_right _).eq.symm
  · intro hn0 L hL v hv
    simp only [leftIn, leftOut, leftOuterOps, middleOps, windowOps, Nat.add_zero,
      AlgHom.comp_apply, rightAct_rightAct]
    have hexit : rightAct _ (fun _ => mul_mem_frameKilled_right) (op (sumIdem P Λ
        {w | Reads (leftPos p) n {p + 1, p + n + 2} p j L w} * tau P Λ (ν + g) (p + 1))) v = 0 := by
      refine rightAct_exit_eq_zero (c := 0) hR (by omega) ⟨by omega, by omega⟩
        (fun w hw z hz => .inl ?_) hv.2
      have h2 := hw.1 1 hn0
      rw [show leftPos p 1 = p + 1 + 1 by simp [leftPos], ← hz,
        insertBox_getElem? h' z (by omega)] at h2
      exact IsBlackAt.swap_pred (b := 0) ⟨L 1, h2⟩
    have hzero : rightAct _ (fun _ => mul_mem_frameKilled_right)
        (op (tau P Λ (ν + g) (p + 1))) v = (0 : StendhalAlgebra P Λ (ν + g) ⧸
          frameKilled P Λ R h') := by
      rw [op_mul, map_mul, Module.End.mul_apply] at hexit
      rwa [show rightAct _ (fun _ => mul_mem_frameKilled_right) (op (sumIdem P Λ
        {w | Reads (leftPos p) n {p + 1, p + n + 2} p j L w})) v = v from hv.1] at hexit
    refine ((rightAct_congr hv.1 (b := tau P Λ (ν + g) (p + 1) *
      (tau P Λ (ν + g) p * tau P Λ (ν + g) (p + 1)) + dotHom (leftPos p) n
        (((Polynomial.X : Polynomial (MvPolynomial ℕ k)) ^ Λ j.castSucc (L 0) /ₘ
          (Polynomial.X - Polynomial.C (MvPolynomial.X 1))).eval (MvPolynomial.X 0)))
      fun w hw => ?_).trans ?_)
    rotate_left
    · rw [op_add, map_add, LinearMap.add_apply, op_mul, map_mul, Module.End.mul_apply, hzero,
        map_zero, zero_add]
      rfl
    · have h0 : w.1[p]? = some (some (L 0)) := by simpa [leftPos] using hw.1 0 (Nat.zero_le _)
      have h1 : w.1[p + 1]? = some none := hw.2.1 _ (by simp)
      have h2 : w.1[p + 2]? = some (some (L 0)) := by
        simpa [leftPos, hL] using hw.1 1 hn0
      obtain ⟨l₂, hs, hl⟩ := w.exists_split₃_of_getElem? h0 h1 h2
      have hm : redCount (w.1.take p) = (j.castSucc : Fin (l + 2)) := by simpa using hw.2.2
      have s1 := Triple.swap_val_append hs hl
      have hl1 : p + 1 = (w.1.take p ++ [none]).length := by simp [← hl]
      have s2 : ((w.swap p).swap (p + 1)).1 = (w.swap p).1 := by
        rw [Triple.swap_val_append (w := w.swap p) (l₁ := w.1.take p ++ [none]) (l₂ := l₂)
          (p := some (L 0)) (q := some (L 0)) (by rw [s1]; simp) hl1, s1]
        simp
      have hfix : (w.swap p).swap (p + 1) = w.swap p := Triple.ext s2
      have hb := StendhalAlgebra.braid_red_middle P Λ hs hm hl
      rw [if_pos rfl, sub_mul, sub_eq_iff_eq_add] at hb
      have hlhs : e P Λ w * (tau P Λ (ν + g) p *
          sumIdem P Λ (redBlackSet (ν + g) (l + 2) p (p + 1)) * tau P Λ (ν + g) (p + 1) *
          (tau P Λ (ν + g) p * sumIdem P Λ (redBlackSet (ν + g) (l + 2) (p + 1) p))) =
          tau P Λ (ν + g) p * tau P Λ (ν + g) (p + 1) * tau P Λ (ν + g) p * e P Λ w := by
        rw [← mul_assoc (e P Λ w), ← mul_assoc (e P Λ w), ← mul_assoc (e P Λ w), e_mul_tau,
          mul_assoc (tau P Λ (ν + g) p), e_mul_sumIdem (reads_swap_left hw).2,
          mul_assoc (tau P Λ (ν + g) p) (e P Λ _), e_mul_tau, hfix]
        simp only [mul_assoc]
        rw [← mul_assoc (e P Λ (w.swap p)), e_mul_tau, Triple.swap_swap, mul_assoc,
          e_mul_sumIdem (show w ∈ redBlackSet _ _ (p + 1) p from ⟨h1, L 0, h0⟩)]
      rw [hlhs, hb, mul_add, e_mul_dotHom, dotHom_eval_divByMonic _ hn0]
      refine (add_comm _ _).trans ?_
      congr 1
      · have hfix' : ((w.swap (p + 1)).swap p).swap (p + 1) = w := by
          refine Triple.ext ?_
          have t1 := Triple.swap_val_append (w := w) (l₁ := w.1.take p ++ [some (L 0)]) (l₂ := l₂)
            (p := none) (q := some (L 0)) (a := p + 1) (by rw [List.append_assoc]; exact hs)
            (by simp [← hl])
          have t2 := Triple.swap_val_append (w := w.swap (p + 1)) (l₁ := w.1.take p)
            (l₂ := none :: l₂) (p := some (L 0)) (q := some (L 0)) (a := p) (by rw [t1]; simp) hl
          rw [Triple.swap_val_append (l₁ := w.1.take p ++ [some (L 0)]) (l₂ := l₂)
            (p := some (L 0)) (q := none) (a := p + 1) (by rw [t2]; simp) (by simp [← hl])]
          conv_rhs => rw [hs]
          simp
        simp only [← mul_assoc, e_mul_tau]
        simp only [mul_assoc, e_mul_tau, hfix']

/-- A loop of a strand on the left of the box is the loop of its setting. -/
theorem slide_slideBack_sub_mem {c : k} {L : ℕ → I}
    (hG : Submodule.Quotient.mk 1 ∈ (leftOuterOps R h').state L)
    (hmid : middle (middleOps R h' p) (leftIn R h') (leftOut R h') (KLR.size g)
        ((middleOps R h' p).ev (MvPolynomial.X (KLR.size g) ^ Λ j.succ (L 0)))
        (Submodule.Quotient.mk 1) = c • Submodule.Quotient.mk 1)
    (hR : HasBlackEdges R) :
    slide P Λ (ν + g) p (KLR.size g + 2) * slideBack P Λ (ν + g) p (KLR.size g + 2) - c • 1 ∈
      frameKilled P Λ R h' := by
  set n := KLR.size g with hn
  set K := frameKilled P Λ R h'
  have hK : ∀ y ∈ K, ∀ z, y * z ∈ K := fun _ => mul_mem_frameKilled_right
  have hset := isPassSetting_left h' hR
  have hdown : ∀ m, nilCyc (middleOps R h' p).T m =
      rightAct K hK (op (slide P Λ (ν + g) (p + 1) m)) := by
    intro m
    induction m with
    | zero => exact (map_one _).symm
    | succ m ih => rw [KLRAlgebra.nilCyc_succ, ih, slide, op_mul, map_mul]; rfl
  have hup : ∀ m, nilCycUp (middleOps R h' p).T m =
      rightAct K hK (op (slideBack P Λ (ν + g) (p + 1) m)) := by
    intro m
    induction m with
    | zero => exact (map_one _).symm
    | succ m ih => rw [KLRAlgebra.nilCycUp_succ, ih, slideBack, op_mul, map_mul]; rfl
  set G : StendhalAlgebra P Λ (ν + g) ⧸ K := Submodule.Quotient.mk 1
  have hU : leftIn R h' G = rightAct K hK (op (tau P Λ (ν + g) p)) G :=
    rightAct_congr hG.1 fun w hw => by
      rw [← mul_assoc, e_mul_tau, mul_assoc, e_mul_sumIdem (reads_swap_left hw).2]
  have hu : nilCyc (middleOps R h' p).T n (leftIn R h' G) ∈
      (middleOps R h' p).state (FloerLinks.Webster.dragLabels L n) :=
    hset.nilCyc_mem le_rfl hG
  have hturn : rightAct K hK (op (tau P Λ (ν + g) (p + 1 + n) * tau P Λ (ν + g) (p + 1 + n)))
      (nilCyc (middleOps R h' p).T n (leftIn R h' G)) =
      (middleOps R h' p).ev (MvPolynomial.X n ^ Λ j.succ (L 0))
        (nilCyc (middleOps R h' p).T n (leftIn R h' G)) := by
    rw [middleOps, windowOps_ev, map_pow, dotHom_X _ le_rfl]
    refine rightAct_congr hu.1 fun w hw => ?_
    have hbl : ∀ c < n, IsBlackAt (p + 1 + c) w := fun c hc => ⟨_, hw.1 c hc.le⟩
    have h0 := hw.1 n le_rfl
    have h1 : w.1[p + 1 + n + 1]? = some none := by
      rw [show p + 1 + n + 1 = p + n + 2 by omega]; exact hw.2.1 _ (.inr rfl)
    obtain ⟨l₂, hs, hl⟩ := w.exists_split_of_getElem? h0 h1
    have hm : redCount (w.1.take (p + 1 + n)) = (j.succ : Fin (l + 2)) := by
      rw [redCount_take_succ_add (hw.2.1 p (by simp)) hw.2.2 hbl, Fin.val_succ]
    rw [← mul_assoc, e_mul_tau, mul_assoc, e_mul_tau, Triple.swap_swap, ← mul_assoc,
      StendhalAlgebra.tau_sq_black_red P Λ hs hm hl, FloerLinks.Webster.dragLabels,
      if_neg (lt_irrefl n), if_pos rfl]
    exact ((show Commute (e P Λ w) (x P Λ (ν + g) (p + 1 + n)) from
      (StendhalAlgebra.x_mul_e P Λ _ w).symm).pow_right _).eq.symm
  have hD : ∀ u ∈ (middleOps R h' p).state L, rightAct K hK (op (tau P Λ (ν + g) p)) u =
      leftOut R h' u := fun u hu => rightAct_congr hu.1 fun w hw => by
    have hp : w.1[p]? = some none := hw.2.1 p (by simp)
    have hb : IsBlackAt (p + 1) w := ⟨_, hw.1 0 (Nat.zero_le _)⟩
    have hlen : p + 1 < w.1.length := by
      obtain ⟨i, hi⟩ := hb; exact (List.getElem?_eq_some_iff.1 hi).1
    rw [← mul_assoc, e_mul_tau, mul_assoc, e_mul_sumIdem]
    refine ⟨?_, hb.swap_pred⟩
    rcases KLR.swapAt_getElem?_self w.1 p with ⟨-, e1⟩ | ⟨-, e⟩
    · exact e1.trans hp
    · rw [List.getElem?_eq_none_iff] at e; omega
  have hback : nilCycUp (middleOps R h' p).T n ((middleOps R h' p).ev
      (MvPolynomial.X n ^ Λ j.succ (L 0)) (nilCyc (middleOps R h' p).T n (leftIn R h' G))) ∈
        (middleOps R h' p).state L := by
    have key : ∀ m ≤ n, ∀ v ∈ (middleOps R h' p).state (FloerLinks.Webster.dragLabels L m),
        nilCycUp (middleOps R h' p).T m v ∈ (middleOps R h' p).state L := by
      intro m hm
      induction m with
      | zero => intro v hv; rw [FloerLinks.Webster.dragLabels_zero] at hv; exact hv
      | succ m ih =>
        intro v hv
        rw [KLRAlgebra.nilCycUp_succ, Module.End.mul_apply]
        refine ih (by omega) _ ?_
        rw [← FloerLinks.Webster.dragLabels_succ' L m]
        exact hset.klr₁.T_mem m (Nat.zero_le _) (by omega) _ _ hv
    exact key n le_rfl _ (hset.klr₁.ev_mem _ _ _ hu)
  have e1 : slide P Λ (ν + g) p (n + 2) = tau P Λ (ν + g) p * slide P Λ (ν + g) (p + 1) n *
      tau P Λ (ν + g) (p + 1 + n) := by
    rw [show n + 2 = 1 + n + 1 by omega, slide, slide_add, slide, slide, one_mul]
    simp only [Nat.add_zero, ← Nat.add_assoc]
  have e2 : slideBack P Λ (ν + g) p (n + 2) = tau P Λ (ν + g) (p + 1 + n) *
      slideBack P Λ (ν + g) (p + 1) n * tau P Λ (ν + g) p := by
    rw [show n + 2 = 1 + n + 1 by omega, slideBack, slideBack_add, slideBack, slideBack, mul_one]
    simp only [Nat.add_zero, ← Nat.add_assoc, mul_assoc]
  have hloop : rightAct K hK (op (slide P Λ (ν + g) p (n + 2) *
      slideBack P Λ (ν + g) p (n + 2))) G = c • G := by
    rw [← hmid, FloerLinks.Webster.middle_apply, ← hD _ hback, hup n, ← hturn, hdown n, hU,
      rightAct_rightAct, rightAct_rightAct, rightAct_rightAct, rightAct_rightAct, e1, e2]
    simp only [mul_assoc]
  rw [← Submodule.Quotient.eq, Submodule.Quotient.mk_smul]
  rw [rightAct_mk, unop_op, one_mul] at hloop
  exact hloop

end Left

end FloerLinks.Webster.Stendhal

end
