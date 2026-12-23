import Canon.FoamCategories.Webster.Proofs.CapLoopSides

/-!
# A strand on the right of the box of a cap

The places of a black strand on the right of a box and of the strands of the box are read from
the right, with the crossings of equal labels negated. This gives the setting of the passage
under the box from the right; the signs of a crossing passed there and back cancel, so its loop
is the loop of the diagrams.

## Main statements

* `FloerLinks.Webster.Stendhal.isPassSetting_right`: the setting.
* `FloerLinks.Webster.Stendhal.slideBack_slide_sub_mem`: the loop.
-/

noncomputable section

universe u v

namespace FloerLinks.Webster

open KLRAlgebra (nilCyc nilCycUp)

variable {I : Type*} {k : Type*} [CommRing k] {N : Type*} [AddCommGroup N] [Module k N]

/-- A sign times itself. -/
theorem crossSign_mul_self (i i' : I) : crossSign k i i' * crossSign k i i' = 1 := by
  rw [crossSign]; split_ifs <;> simp

/-- The sign of a crossing is symmetrical. -/
theorem crossSign_comm (i i' : I) : crossSign k i i' = crossSign k i' i := by
  classical
  rw [crossSign, crossSign]; exact if_congr eq_comm rfl rfl

/-- The signs of crossings passed there and back cancel. -/
theorem nilCycUp_apply_nilCyc_of_sign {O : StrandOps I k N} {T₀ : ℕ → Module.End k N} {n : ℕ}
    (hmem : ∀ a < n, ∀ L, ∀ v ∈ O.state L, O.T a v ∈ O.state (L ∘ Equiv.swap a (a + 1)))
    (hT : ∀ a < n, ∀ L, ∀ v ∈ O.state L, O.T a v = crossSign k (L a) (L (a + 1)) • T₀ a v)
    (L : ℕ → I) : ∀ m ≤ n,
      (∀ u ∈ O.state L, nilCyc T₀ m u ∈ O.state (dragLabels L m)) ∧
      ∀ F : Module.End k N,
        (∀ v ∈ O.state (dragLabels L m), F v ∈ O.state (dragLabels L m)) → ∀ u ∈ O.state L,
          nilCycUp O.T m (F (nilCyc O.T m u)) = nilCycUp T₀ m (F (nilCyc T₀ m u)) := by
  intro m
  induction m with
  | zero => exact fun _ => ⟨fun u hu => by simpa using hu, fun F _ u _ => by simp [nilCycUp]⟩
  | succ m ih =>
    intro hm
    obtain ⟨ih₁, ih₂⟩ := ih (by omega)
    have hinv : ∀ L', ∀ v ∈ O.state L',
        T₀ m v = crossSign k (L' m) (L' (m + 1)) • O.T m v := fun L' v hv => by
      rw [hT m (by omega) L' v hv, smul_smul, crossSign_mul_self, one_smul]
    have hfwd : ∀ v ∈ O.state (dragLabels L m), O.T m v ∈ O.state (dragLabels L (m + 1)) :=
      fun v hv => dragLabels_succ L m ▸ hmem m (by omega) _ v hv
    have hbwd : ∀ v ∈ O.state (dragLabels L (m + 1)), O.T m v ∈ O.state (dragLabels L m) :=
      fun v hv => dragLabels_succ' L m ▸ hmem m (by omega) _ v hv
    refine ⟨fun u hu => ?_, fun F hF u hu => ?_⟩
    · rw [KLRAlgebra.nilCyc_succ, Module.End.mul_apply, hinv _ _ (ih₁ u hu)]
      exact Submodule.smul_mem _ _ (hfwd _ (ih₁ u hu))
    · have hG := ih₂ (O.T m * F * O.T m)
        (fun v hv => hbwd _ (hF _ (hfwd v hv))) u hu
      simp only [KLRAlgebra.nilCyc_succ, KLRAlgebra.nilCycUp_succ, Module.End.mul_apply] at hG ⊢
      rw [hG]
      have hw := ih₁ u hu
      have hFw := hF _ (hfwd _ hw)
      rw [hinv _ _ hw, map_smul, map_smul, hinv _ _ hFw, smul_smul]
      congr 1
      rw [← dragLabels_succ L m]
      simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
      rw [crossSign_comm (dragLabels L m (m + 1)), crossSign_mul_self, one_smul]

end FloerLinks.Webster

namespace FloerLinks.Webster.Stendhal

open Canon Canon.Stendhal

open StendhalAlgebra (e x tau)
open FloerLinks.Webster (StrandOps IsPassSetting middle crossSign mirrorPlace dragLabels)
open MulOpposite
open KLRAlgebra (nilCyc nilCycUp)

variable {I : Type u} {D : CartanDatum I} {k : Type v} [CommRing k] {P : KLRParameters D k}

section Signed

variable {ℓ : ℕ} {Λ : Fin ℓ → I → ℕ} {M : I →₀ ℕ} {K : Submodule k (StendhalAlgebra P Λ M)}
  {hK : ∀ y ∈ K, ∀ z, y * z ∈ K}

variable (P Λ M) in
/-- The crossing of two neighbours in a window, with a sign for equal labels. -/
def signedTau (p a : ℕ) : StendhalAlgebra P Λ M :=
  pairSign P Λ (p + 1 + a) * tau P Λ M (p + 1 + a)

/-- The vertical strands commute with the signs. -/
theorem commute_pairSign_e (q : ℕ) (w : Triple M ℓ) :
    Commute (pairSign P Λ q) (e P Λ w) := by
  classical
  refine Commute.sum_left _ _ _ fun u _ => Commute.smul_left ?_ _
  rcases eq_or_ne u w with rfl | hne
  · exact Commute.refl _
  · show _ * _ = _ * _
    rw [StendhalAlgebra.e_mul_of_ne P Λ hne, StendhalAlgebra.e_mul_of_ne P Λ (Ne.symm hne)]

/-- A crossing with its sign, on given labels. -/
theorem rightAct_signedTau {pos : ℕ → ℕ} {n q₀ c₀ : ℕ} {reds : Set ℕ} {L : ℕ → I} {p a : ℕ}
    (ha : a + 1 ≤ n) (h0 : pos a = p + 1 + a) (h1 : pos (a + 1) = p + 1 + (a + 1))
    {v : StendhalAlgebra P Λ M ⧸ K} (hv : v ∈ readState K hK pos n reds q₀ c₀ L) :
    rightAct K hK (op (signedTau P Λ M p a)) v =
      crossSign k (L a) (L (a + 1)) • rightAct K hK (op (tau P Λ M (p + 1 + a))) v := by
  classical
  rw [← LinearMap.smul_apply, ← map_smul, ← op_smul]
  refine rightAct_congr hv fun w hw => ?_
  have g0 := h0 ▸ hw.1 a (by omega)
  have g1 : w.1[p + 1 + a + 1]? = some (some (L (a + 1))) := by
    rw [Nat.add_assoc, ← h1]; exact hw.1 _ ha
  rw [signedTau, ← mul_assoc, e_mul_pairSign, smul_mul_assoc, mul_smul_comm, crossSign, g0, g1]
  simp

/-- Signed crossings far apart commute. -/
theorem commute_signedTau (p : ℕ) {a b : ℕ} (h : a + 1 < b) :
    Commute (signedTau P Λ M p a) (signedTau P Λ M p b) :=
  ((commute_pairSign _ _).mul_right (commute_pairSign_tau (Or.inr (by omega)))).mul_left
    ((commute_pairSign_tau (Or.inl (by omega))).symm.mul_right
      (StendhalAlgebra.tau_mul_tau P Λ (show p + 1 + a + 1 < p + 1 + b by omega)))

/-- A signed crossing commutes with the dots away from it. -/
theorem commute_signedTau_x (p : ℕ) {a b : ℕ} (h0 : b ≠ p + 1 + a) (h1 : b ≠ p + 1 + a + 1) :
    Commute (signedTau P Λ M p a) (x P Λ M b) :=
  (commute_pairSign_x _ b).mul_left (StendhalAlgebra.tau_mul_x P Λ h0 h1)

end Signed

variable {l : ℕ} {Λ : Fin (l + 2) → I → ℕ} {j : Fin (l + 1)} {g ν : I →₀ ℕ}
  {R : Set (StendhalAlgebra P (boxLabels Λ j) g)} {w₀ : Triple ν l} {p : ℕ}

variable (R) (h : w₀.IsGap j p)

/-- The positions of the strands of the box in the places `0, …, n - 1` and of a strand on the
right of the box in the place `n`. -/
def rightPos (n p c : ℕ) : ℕ := if c < n then p + 1 + c else p + 2 + n

/-- The signed crossings of the strands of the box, as operators. -/
def signedOp (a : ℕ) : Module.End k (StendhalAlgebra P Λ (ν + g) ⧸ frameKilled P Λ R h) :=
  rightAct _ (fun _ => mul_mem_frameKilled_right) (op (signedTau P Λ (ν + g) p a))

/-- The operators with the strand on the right of the box, before the places are reflected. -/
def rightBaseOps : StrandOps I k (StendhalAlgebra P Λ (ν + g) ⧸ frameKilled P Λ R h) :=
  windowOps _ (fun _ => mul_mem_frameKilled_right) (frameSpan R h (p + KLR.size g + 2))
    (rightPos (KLR.size g) p) (KLR.size g) {p, p + KLR.size g + 1} p j (p + 1)

/-- The operators with the strand on the right of the box, read from the right. -/
def rightOuterOps : StrandOps I k (StendhalAlgebra P Λ (ν + g) ⧸ frameKilled P Λ R h) :=
  (rightBaseOps R h).mirror (KLR.size g) (signedOp R h)

/-- The operators with the strand between the red ends, read from the right. -/
def rightMiddleOps : StrandOps I k (StendhalAlgebra P Λ (ν + g) ⧸ frameKilled P Λ R h) :=
  (middleOps R h p).mirror (KLR.size g) (signedOp R h)

/-- The crossing of the strand with the right red end, inwards. -/
def rightIn : Module.End k (StendhalAlgebra P Λ (ν + g) ⧸ frameKilled P Λ R h) :=
  rightAct _ (fun _ => mul_mem_frameKilled_right) (op (tau P Λ (ν + g) (p + KLR.size g + 1) *
    sumIdem P Λ (redBlackSet (ν + g) (l + 2) (p + KLR.size g + 2) (p + KLR.size g + 1))))

/-- The crossing of the strand with the right red end, outwards. -/
def rightOut : Module.End k (StendhalAlgebra P Λ (ν + g) ⧸ frameKilled P Λ R h) :=
  rightAct _ (fun _ => mul_mem_frameKilled_right) (op (tau P Λ (ν + g) (p + KLR.size g + 1) *
    sumIdem P Λ (redBlackSet (ν + g) (l + 2) (p + KLR.size g + 1) (p + KLR.size g + 2))))

variable {R}

/-- The bottom between the red ends, after the strand crosses the right one. -/
theorem reads_swap_right {n : ℕ} {L : ℕ → I} {w : Triple (ν + g) (l + 2)}
    (hw : Reads (rightPos n p) n {p, p + n + 1} p j L w) :
    Reads (fun c => p + 1 + c) n {p, p + n + 2} p j L (w.swap (p + n + 1)) ∧
      w.swap (p + n + 1) ∈ redBlackSet (ν + g) (l + 2) (p + n + 2) (p + n + 1) := by
  have h1 : w.1[p + n + 2]? = some (some (L n)) := by
    have := hw.1 n le_rfl
    rwa [rightPos, if_neg (lt_irrefl n), show p + 2 + n = p + n + 2 by omega] at this
  have h0 : w.1[p + n + 1]? = some none := hw.2.1 _ (by simp)
  obtain ⟨g0, g1⟩ : (KLR.swapAt w.1 (p + n + 1))[p + n + 1]? = some (some (L n)) ∧
      (KLR.swapAt w.1 (p + n + 1))[p + n + 2]? = some none := by
    rcases KLR.swapAt_getElem?_self w.1 (p + n + 1) with ⟨e0, e1⟩ | ⟨-, e⟩
    · exact ⟨e0.trans h1, e1.trans h0⟩
    · rw [h1] at e; simp at e
  refine ⟨⟨fun c hc => ?_, fun q hq => ?_, ?_⟩, g1, L n, g0⟩
  · show (KLR.swapAt w.1 (p + n + 1))[p + 1 + c]? = _
    rcases eq_or_lt_of_le hc with rfl | hc'
    · rw [show p + 1 + c = p + c + 1 by omega]; exact g0
    · rw [KLR.swapAt_getElem? _ (by omega) (by omega)]
      simpa [rightPos, hc'] using hw.1 c hc
  · show (KLR.swapAt w.1 (p + n + 1))[q]? = _
    rcases hq with rfl | rfl
    · rw [KLR.swapAt_getElem? _ (by omega) (by omega), hw.2.1 _ (by simp)]
    · exact g1
  · show redCount ((KLR.swapAt w.1 (p + n + 1)).take p) = _
    rw [show (KLR.swapAt w.1 (p + n + 1)).take p = w.1.take p from List.ext_getElem? fun r => by
      rcases lt_or_ge r p with hr | hr
      · rw [List.getElem?_take_of_lt hr, List.getElem?_take_of_lt hr,
          KLR.swapAt_getElem? _ (by omega) (by omega)]
      · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]]
    exact hw.2.2

/-- A crossing of the box commutes with that of the red end. -/
theorem commute_signedTau_mul_sumIdem {c n : ℕ} (hc : c + 2 ≤ n)
    {A : Set (Triple (ν + g) (l + 2))}
    (hA : A = redBlackSet (ν + g) (l + 2) (p + n + 2) (p + n + 1) ∨
      A = redBlackSet (ν + g) (l + 2) (p + n + 1) (p + n + 2)) :
    Commute (signedTau P Λ (ν + g) p c) (tau P Λ (ν + g) (p + n + 1) * sumIdem P Λ A) := by
  classical
  refine Commute.mul_left ?_ (Commute.mul_right ?_ ?_)
  · refine (commute_pairSign_tau (Or.inr (by omega))).mul_right ?_
    exact Commute.sum_right _ _ _ fun w _ => commute_pairSign_e _ w
  · exact StendhalAlgebra.tau_mul_tau P Λ (show p + 1 + c + 1 < p + n + 1 by omega)
  · refine (commute_sumIdem_tau fun w hw => ?_).symm
    rcases hA with rfl | rfl <;> exact swap_mem_redBlackSet hw (by omega) (by omega)

/-- A dot of the box passes the crossing of the red end. -/
theorem x_mul_tau_mul_sumIdem {c n : ℕ} (hc : c < n) (A : Set (Triple (ν + g) (l + 2))) :
    x P Λ (ν + g) (p + 1 + c) * (tau P Λ (ν + g) (p + n + 1) * sumIdem P Λ A) =
      tau P Λ (ν + g) (p + n + 1) * sumIdem P Λ A * x P Λ (ν + g) (p + 1 + c) :=
  ((show Commute (x P Λ (ν + g) (p + 1 + c)) (tau P Λ (ν + g) (p + n + 1)) from
    (StendhalAlgebra.tau_mul_x P Λ (show p + 1 + c ≠ p + n + 1 by omega)
      (show p + 1 + c ≠ p + n + 1 + 1 by omega)).symm).mul_right
        (commute_sumIdem_x A _).symm).eq

/-- A signed crossing commutes with the dots of the other strands of a window. -/
theorem commute_signedOp_ev {pos : ℕ → ℕ} {n a b : ℕ}
    (hb : b ≤ n → pos b ≠ p + 1 + a ∧ pos b ≠ p + 1 + a + 1) :
    Commute (signedOp R h a) (rightAct _ (fun _ => mul_mem_frameKilled_right)
      (op (dotHom pos n (MvPolynomial.X b)))) := by
  rcases le_or_gt b n with hbn | hbn
  · rw [dotHom_X _ hbn]
    exact ((commute_signedTau_x p (hb hbn).1 (hb hbn).2).op).map (rightAct _ _)
  · rw [dotHom_X_of_lt _ hbn, op_zero, map_zero]
    exact Commute.zero_right _

/-- The relations of the strands with one on the right of the box. -/
theorem isKLR_rightBaseOps : (rightBaseOps R h).IsKLR P.Q 0 (KLR.size g - 1) := by
  refine isKLR_windowOps (lo := 0) (top := KLR.size g - 1)
    { top_le := by omega
      pos_eq := fun a _ ha => by simp only [rightPos]; split_ifs <;> omega
      inj := fun c c' _ _ e => by simp only [rightPos] at e; split_ifs at e <;> omega
      notMem := fun c hc => by
        simp only [rightPos, Set.mem_insert_iff, Set.mem_singleton_iff]; split_ifs <;> omega
      le_start := by omega } (fun c hc v hv => ?_) fun a _ ha' v hv => ?_
  · rcases lt_or_ge c (KLR.size g) with hc' | hc'
    · rw [show rightPos (KLR.size g) p c = p + 1 + c from if_pos hc']
      exact rightAct_mem_frameSpan (x_mem_windowAlg (by omega) (by omega))
        (StendhalAlgebra.x_mul_x P Λ _ _) hv
    · rw [show rightPos (KLR.size g) p c = p + KLR.size g + 2 by
        rw [rightPos, if_neg (by omega)]; omega]
      exact rightAct_x_mem_frameSpan hv
  · exact rightAct_mem_frameSpan (tau_mem_windowAlg (by omega) (by omega))
      (StendhalAlgebra.tau_mul_x P Λ (by omega) (by omega)) hv

/-- The relations of the strands with one on the right of the box, read from the right. -/
theorem isKLR_rightOuterOps
    (hQ : ∀ i i', P.Q i' i = MvPolynomial.rename (Equiv.swap 0 1) (P.Q i i')) :
    (rightOuterOps R h).IsKLR P.Q 1 (KLR.size g) := by
  have hT : ∀ a < KLR.size g - 1, ∀ L, ∀ v ∈ (rightBaseOps R h).state L,
      signedOp R h a v = crossSign k (L a) (L (a + 1)) • (rightBaseOps R h).T a v :=
    fun a ha L v hv => rightAct_signedTau (pos := rightPos (KLR.size g) p) (by omega)
      (if_pos (by omega)) (if_pos (by omega)) hv.1
  have hTc : ∀ a b, a + 1 < b → b < KLR.size g - 1 →
      Commute (signedOp R h a) (signedOp R h b) :=
    fun a b hab _ => ((commute_signedTau p hab).op).map (rightAct _ _)
  have hTd : ∀ a b, a < KLR.size g - 1 → b ≠ a → b ≠ a + 1 →
      Commute (signedOp R h a) ((rightBaseOps R h).ev (MvPolynomial.X b)) := by
    intro a b ha h0 h1
    rw [rightBaseOps, windowOps_ev]
    exact commute_signedOp_ev h fun hb => by simp only [rightPos]; split_ifs <;> omega
  exact (isKLR_rightBaseOps h).mirror hQ (by omega) (by omega) (signedOp R h) hT hTc hTd

/-- The relations of the strands between the red ends, read from the right. -/
theorem isKLR_rightMiddleOps
    (hQ : ∀ i i', P.Q i' i = MvPolynomial.rename (Equiv.swap 0 1) (P.Q i i')) :
    (rightMiddleOps R h).IsKLR P.Q 0 (KLR.size g) := by
  refine (isKLR_windowOps (lo := 0) (top := KLR.size g)
    { top_le := le_rfl
      pos_eq := fun a _ _ => ⟨rfl, rfl⟩
      inj := fun c c' _ _ e => by omega
      notMem := fun c hc => by simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega
      le_start := by omega } (fun _ _ _ _ => ?_) fun _ _ _ _ _ => ?_).mirror hQ
    le_rfl (by omega) (signedOp R h)
    (fun a ha L v hv => rightAct_signedTau ha rfl rfl hv.1)
    (fun a b hab _ => ((commute_signedTau p hab).op).map (rightAct _ _))
    fun a b ha h0 h1 => commute_signedOp_ev h fun _ => by omega
  all_goals exact trivial

/-- The crossing inwards passes the dots. -/
theorem rightIn_ev (f : MvPolynomial ℕ k) (v) :
    rightIn R h ((rightOuterOps R h).ev f v) = (rightMiddleOps R h).ev f (rightIn R h v) := by
  classical
  set n := KLR.size g with hn
  simp only [rightIn, rightOuterOps, rightMiddleOps, rightBaseOps, middleOps, StrandOps.mirror,
    AlgHom.comp_apply, windowOps_ev, rightAct_rightAct]
  refine congrArg (fun a => rightAct _ _ (op a) v) (dotHom_mul_eq (fun c hc => ?_) _)
  rcases eq_or_lt_of_le hc with hcn | hc'
  · subst hcn
    simp only [show rightPos (KLR.size g) p (KLR.size g) = p + KLR.size g + 2 by
      rw [rightPos, if_neg (lt_irrefl _)]; omega,
      show p + 1 + KLR.size g = p + KLR.size g + 1 by omega]
    have hA : ∀ u ∈ redBlackSet (ν + g) (l + 2) (p + KLR.size g + 2) (p + KLR.size g + 1),
        (x P Λ (ν + g) (p + KLR.size g + 2) * tau P Λ (ν + g) (p + KLR.size g + 1)) * e P Λ u =
          (tau P Λ (ν + g) (p + KLR.size g + 1) * x P Λ (ν + g) (p + KLR.size g + 1)) *
            e P Λ u := by
      rintro u ⟨hu1, i, hu0⟩
      obtain ⟨l₂, hs, hl⟩ := u.exists_split_of_getElem? hu0 hu1
      have := StendhalAlgebra.tau_mul_x_left P Λ hs hl
      rw [if_neg (by simp), sub_mul, sub_eq_zero] at this
      exact this.symm
    rw [← mul_assoc, mul_assoc (tau P Λ (ν + g) _), (commute_sumIdem_x _ _).eq, ← mul_assoc,
      sumIdem, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun u hu => hA u (Finset.mem_filter.1 hu).2
  · rw [show rightPos n p c = p + 1 + c from if_pos hc']
    exact x_mul_tau_mul_sumIdem hc' _

/-- The crossing outwards passes the dots. -/
theorem rightOut_ev (f : MvPolynomial ℕ k) (v) :
    rightOut R h ((rightMiddleOps R h).ev f v) = (rightOuterOps R h).ev f (rightOut R h v) := by
  classical
  set n := KLR.size g with hn
  simp only [rightOut, rightOuterOps, rightMiddleOps, rightBaseOps, middleOps, StrandOps.mirror,
    AlgHom.comp_apply, windowOps_ev, rightAct_rightAct]
  refine congrArg (fun a => rightAct _ _ (op a) v) (dotHom_mul_eq (fun c hc => ?_) _)
  rcases eq_or_lt_of_le hc with hcn | hc'
  · subst hcn
    simp only [show rightPos (KLR.size g) p (KLR.size g) = p + KLR.size g + 2 by
      rw [rightPos, if_neg (lt_irrefl _)]; omega,
      show p + 1 + KLR.size g = p + KLR.size g + 1 by omega]
    have hA : ∀ u ∈ redBlackSet (ν + g) (l + 2) (p + KLR.size g + 1) (p + KLR.size g + 2),
        (x P Λ (ν + g) (p + KLR.size g + 1) * tau P Λ (ν + g) (p + KLR.size g + 1)) * e P Λ u =
          (tau P Λ (ν + g) (p + KLR.size g + 1) * x P Λ (ν + g) (p + KLR.size g + 2)) *
            e P Λ u := by
      rintro u ⟨hu0, i, hu1⟩
      obtain ⟨l₂, hs, hl⟩ := u.exists_split_of_getElem? hu0 hu1
      have := StendhalAlgebra.x_mul_tau_left P Λ hs hl
      rwa [if_neg (by simp), sub_mul, sub_eq_zero] at this
    rw [← mul_assoc, mul_assoc (tau P Λ (ν + g) _), (commute_sumIdem_x _ _).eq, ← mul_assoc,
      sumIdem, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun u hu => hA u (Finset.mem_filter.1 hu).2
  · rw [show rightPos n p c = p + 1 + c from if_pos hc']
    exact x_mul_tau_mul_sumIdem hc' _

/-- The strand crosses the red end and comes back. -/
theorem rightOut_rightIn {L : ℕ → I} {v} (hv : v ∈ (rightOuterOps R h).state L) :
    rightOut R h (rightIn R h v) =
      (rightOuterOps R h).ev (MvPolynomial.X 0 ^ Λ j.succ (L 0)) v := by
  classical
  set n := KLR.size g with hn
  simp only [rightIn, rightOut, rightOuterOps, rightBaseOps, StrandOps.mirror,
    AlgHom.comp_apply, windowOps_ev, rightAct_rightAct]
  refine rightAct_congr hv.1 fun w hw => ?_
  have hLn : (L ∘ mirrorPlace n) n = L 0 := by
    rw [Function.comp_apply, FloerLinks.Webster.mirrorPlace_of_le le_rfl, Nat.sub_self]
  have hrn : rightPos n p n = p + n + 2 := by rw [rightPos, if_neg (lt_irrefl n)]; omega
  have h1 : w.1[p + n + 2]? = some (some (L 0)) := by rw [← hrn, hw.1 n le_rfl, hLn]
  have h0 : w.1[p + n + 1]? = some none := hw.2.1 _ (.inr rfl)
  obtain ⟨l₂, hs, hl⟩ := w.exists_split_of_getElem? h0 h1
  have hm : redCount (w.1.take (p + n + 1)) = (j.succ : Fin (l + 2)) := by
    rw [show p + n + 1 = p + 1 + n by omega, redCount_take_succ_add (hw.2.1 p (.inl rfl)) hw.2.2
      fun c hc => ⟨_, (show rightPos n p c = p + 1 + c from if_pos hc) ▸ hw.1 c hc.le⟩,
      Fin.val_succ]
  rw [map_pow, MvPolynomial.rename_X, FloerLinks.Webster.mirrorPlace_of_le (Nat.zero_le _),
    Nat.sub_zero, map_pow, dotHom_X _ le_rfl, hrn,
    show ∀ a b : StendhalAlgebra P Λ (ν + g), e P Λ w * (tau P Λ (ν + g) (p + n + 1) * a *
      (tau P Λ (ν + g) (p + n + 1) * b)) = tau P Λ (ν + g) (p + n + 1) *
        (e P Λ (w.swap (p + n + 1)) * a) * (tau P Λ (ν + g) (p + n + 1) * b) from fun a b => by
      rw [← mul_assoc, ← mul_assoc (e P Λ w), e_mul_tau,
        mul_assoc (tau P Λ (ν + g) (p + n + 1))],
    e_mul_sumIdem (reads_swap_right hw).2, mul_assoc,
    ← mul_assoc (e P Λ (w.swap (p + n + 1))), e_mul_tau,
    Triple.swap_swap, mul_assoc (tau P Λ (ν + g) (p + n + 1)) (e P Λ w),
    e_mul_sumIdem (show w ∈ redBlackSet _ _ (p + n + 1) (p + n + 2) from ⟨h0, L 0, h1⟩),
    ← mul_assoc, StendhalAlgebra.tau_sq_red_black P Λ hs hm hl]
  exact ((show Commute (e P Λ w) (x P Λ (ν + g) (p + n + 2)) from
    (StendhalAlgebra.x_mul_e P Λ (p + n + 2) w).symm).pow_right _).eq.symm

/-- A crossing with the last strand of the box between the two passages of the red end. -/
theorem rightOut_T_rightIn (hR : HasBlackEdges R) (hn0 : 0 < KLR.size g) {L : ℕ → I}
    (hL : L 1 = L 0) {v} (hv : v ∈ (rightOuterOps R h).state L) :
    rightOut R h ((rightMiddleOps R h).T 0 (rightIn R h v)) =
      (rightOuterOps R h).ev (((Polynomial.X : Polynomial (MvPolynomial ℕ k)) ^ Λ j.succ (L 0) /ₘ
        (Polynomial.X - Polynomial.C (MvPolynomial.X 1))).eval (MvPolynomial.X 0)) v := by
  classical
  set n := KLR.size g with hn
  obtain ⟨m, hm'⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hpm : p + 1 + (n - 1 - 0) = p + n := by omega
  simp only [rightIn, rightOut, rightOuterOps, rightMiddleOps, rightBaseOps, StrandOps.mirror,
    signedOp, AlgHom.comp_apply, windowOps_ev, rightAct_rightAct, signedTau, ← hn, hpm]
  have hL0 : (L ∘ mirrorPlace n) n = L 0 := by
    rw [Function.comp_apply, FloerLinks.Webster.mirrorPlace_of_le le_rfl, Nat.sub_self]
  have hL1 : (L ∘ mirrorPlace n) (n - 1) = L 0 := by
    rw [Function.comp_apply, FloerLinks.Webster.mirrorPlace_of_le (by omega),
      show n - (n - 1) = 1 by omega, hL]
  have hr0 : rightPos n p (n - 1) = p + n := by rw [rightPos, if_pos (by omega)]; omega
  have hr1 : rightPos n p n = p + n + 2 := by rw [rightPos, if_neg (lt_irrefl n)]; omega
  have hexit : rightAct _ (fun _ => mul_mem_frameKilled_right) (op (sumIdem P Λ
      {w | Reads (rightPos n p) n {p, p + n + 1} p j (L ∘ mirrorPlace n) w} *
        tau P Λ (ν + g) (p + n))) v = 0 := by
    refine rightAct_exit_eq_zero (c := n) hR (by omega) ⟨by omega, by omega⟩
      (fun w hw z hz => .inr ?_) hv.2
    have h2 := hw.1 (n - 1) (by omega)
    rw [hr0, ← hz, insertBox_getElem? h z (by omega)] at h2
    rw [show n + 2 - 1 = n + 1 by omega]
    exact IsBlackAt.swap_succ ⟨_, h2⟩ (by omega)
  have hzero : rightAct _ (fun _ => mul_mem_frameKilled_right)
      (op (tau P Λ (ν + g) (p + n))) v = (0 : StendhalAlgebra P Λ (ν + g) ⧸
        frameKilled P Λ R h) := by
    rw [op_mul, map_mul, Module.End.mul_apply] at hexit
    rwa [show rightAct _ (fun _ => mul_mem_frameKilled_right) (op (sumIdem P Λ
      {w | Reads (rightPos n p) n {p, p + n + 1} p j (L ∘ mirrorPlace n) w})) v = v
      from hv.1] at hexit
  refine ((rightAct_congr hv.1 (b := -(tau P Λ (ν + g) (p + n) *
    (tau P Λ (ν + g) (p + n + 1) * tau P Λ (ν + g) (p + n))) + dotHom (rightPos n p) n
      (MvPolynomial.rename (mirrorPlace n)
        (((Polynomial.X : Polynomial (MvPolynomial ℕ k)) ^ Λ j.succ (L 0) /ₘ
          (Polynomial.X - Polynomial.C (MvPolynomial.X 1))).eval (MvPolynomial.X 0))))
    fun w hw => ?_).trans ?_)
  rotate_left
  · rw [op_add, map_add, LinearMap.add_apply, op_neg, map_neg, LinearMap.neg_apply, op_mul,
      map_mul, Module.End.mul_apply, hzero, map_zero, neg_zero, zero_add]
  · have h0 : w.1[p + n]? = some (some (L 0)) := by rw [← hr0, hw.1 _ (by omega), hL1]
    have h1 : w.1[p + n + 1]? = some none := hw.2.1 _ (.inr rfl)
    have h2 : w.1[p + n + 2]? = some (some (L 0)) := by rw [← hr1, hw.1 n le_rfl, hL0]
    obtain ⟨l₂, hs, hl⟩ := w.exists_split₃_of_getElem? h0 h1 h2
    have hm : redCount (w.1.take (p + n)) = (j.succ : Fin (l + 2)) := by
      rw [show p + n = p + 1 + m by omega, redCount_take_succ_add (hw.2.1 p (.inl rfl)) hw.2.2
        fun c hc => ⟨_, (show rightPos n p c = p + 1 + c from if_pos (by omega)) ▸
          hw.1 c (by omega)⟩,
        Fin.val_succ]
    have hl1 : p + n + 1 = (w.1.take (p + n) ++ [some (L 0)]).length := by simp [← hl]
    have s1 := Triple.swap_val_append (w := w) (l₁ := w.1.take (p + n) ++ [some (L 0)])
      (l₂ := l₂) (p := none) (q := some (L 0)) (a := p + n + 1)
      (by rw [List.append_assoc]; exact hs) hl1
    simp only [List.append_assoc, List.singleton_append] at s1
    have hfix : (w.swap (p + n + 1)).swap (p + n) = w.swap (p + n + 1) := Triple.ext (by
      rw [Triple.swap_val_append (w := w.swap (p + n + 1)) s1 hl, s1])
    have hsg : e P Λ (w.swap (p + n + 1)) * pairSign P Λ (p + n) =
        -e P Λ (w.swap (p + n + 1)) := by
      rw [e_mul_pairSign, if_pos, neg_one_smul]
      rw [s1, List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
        ← hl]
      simp
    have hb := StendhalAlgebra.braid_red_middle P Λ hs hm hl
    rw [if_pos rfl, sub_mul, sub_eq_iff_eq_add] at hb
    have hlhs : e P Λ w * (tau P Λ (ν + g) (p + n + 1) *
        sumIdem P Λ (redBlackSet (ν + g) (l + 2) (p + n + 2) (p + n + 1)) *
        (pairSign P Λ (p + n) * tau P Λ (ν + g) (p + n)) *
        (tau P Λ (ν + g) (p + n + 1) *
          sumIdem P Λ (redBlackSet (ν + g) (l + 2) (p + n + 1) (p + n + 2)))) =
        -(tau P Λ (ν + g) (p + n + 1) * tau P Λ (ν + g) (p + n) *
          tau P Λ (ν + g) (p + n + 1) * e P Λ w) := by
      rw [← mul_assoc (e P Λ w), ← mul_assoc (e P Λ w), ← mul_assoc (e P Λ w), e_mul_tau,
        mul_assoc (tau P Λ (ν + g) (p + n + 1)), e_mul_sumIdem (reads_swap_right hw).2,
        mul_assoc (tau P Λ (ν + g) (p + n + 1)) (e P Λ _), ← mul_assoc (e P Λ _), hsg,
        neg_mul, e_mul_tau, hfix]
      simp only [mul_assoc, mul_neg, neg_mul]
      rw [← mul_assoc (e P Λ (w.swap (p + n + 1))), e_mul_tau, Triple.swap_swap, mul_assoc,
        e_mul_sumIdem (show w ∈ redBlackSet _ _ (p + n + 1) (p + n + 2) from ⟨h1, L 0, h2⟩)]
    have hfix' : ((w.swap (p + n)).swap (p + n + 1)).swap (p + n) = w := by
      refine Triple.ext ?_
      have t1 : (w.swap (p + n)).1 = _ := Triple.swap_val_append hs hl
      have t2 := Triple.swap_val_append (w := w.swap (p + n))
        (l₁ := w.1.take (p + n) ++ [none]) (l₂ := l₂) (p := some (L 0)) (q := some (L 0))
        (a := p + n + 1) (by rw [t1]; simp) (by simp [← hl])
      rw [Triple.swap_val_append (l₁ := w.1.take (p + n)) (l₂ := some (L 0) :: l₂)
        (p := none) (q := some (L 0)) (a := p + n) (by rw [t2]; simp) hl]
      conv_rhs => rw [hs]
    have heba : e P Λ w * (tau P Λ (ν + g) (p + n) *
        (tau P Λ (ν + g) (p + n + 1) * tau P Λ (ν + g) (p + n))) =
        tau P Λ (ν + g) (p + n) * tau P Λ (ν + g) (p + n + 1) * tau P Λ (ν + g) (p + n) *
          e P Λ w := by
      simp only [← mul_assoc, e_mul_tau]
      simp only [mul_assoc, e_mul_tau, hfix']
    rw [hlhs, mul_add, mul_neg, heba, hb, e_mul_dotHom]
    have hsum : dotHom (P := P) (Λ := Λ) (M := ν + g) (rightPos n p) n
        (MvPolynomial.rename (mirrorPlace n)
          (((Polynomial.X : Polynomial (MvPolynomial ℕ k)) ^ Λ j.succ (L 0) /ₘ
            (Polynomial.X - Polynomial.C (MvPolynomial.X 1))).eval (MvPolynomial.X 0))) =
        ∑ c ∈ Finset.range (Λ j.succ (L 0)), x P Λ (ν + g) (p + n) ^ c *
          x P Λ (ν + g) (p + n + 2) ^ (Λ j.succ (L 0) - 1 - c) := by
      rw [FloerLinks.Webster.X_pow_divByMonic_X_sub_C, Polynomial.eval_finsetSum, map_sum,
        map_sum, ← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun c hc => ?_
      have hc' := Finset.mem_range.1 hc
      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
        map_mul, map_pow, MvPolynomial.rename_X,
        FloerLinks.Webster.mirrorPlace_of_le (Nat.zero_le n),
        FloerLinks.Webster.mirrorPlace_of_le (show 1 ≤ n from hn0), Nat.sub_zero,
        dotHom_X _ le_rfl, dotHom_X _ (show n - 1 ≤ n by omega), hr0, hr1]
      rw [show Λ j.succ (L 0) - 1 - (Λ j.succ (L 0) - 1 - c) = c by omega]
      exact ((show Commute (x P Λ (ν + g) (p + n + 2)) (x P Λ (ν + g) (p + n)) from
        StendhalAlgebra.x_mul_x P Λ _ _).pow_pow _ _).eq
    rw [hsum]
    abel

/-- The setting of a strand on the right of the box. -/
theorem isPassSetting_right (hR : HasBlackEdges R)
    (hQ : ∀ i i', P.Q i' i = MvPolynomial.rename (Equiv.swap 0 1) (P.Q i i')) :
    IsPassSetting P.Q (rightOuterOps R h) (rightMiddleOps R h) (rightIn R h) (rightOut R h)
      (Λ j.succ) (KLR.size g) where
  klr₀ := isKLR_rightOuterOps h hQ
  klr₁ := isKLR_rightMiddleOps h hQ
  U_mem L v hv := by
    refine Submodule.mem_inf.2 ⟨rightAct_mem_readState hv.1 fun w hw => ?_, trivial⟩
    obtain ⟨h1, h2⟩ := reads_swap_right hw
    exact ⟨_, _, h1, by rw [← mul_assoc, e_mul_tau, mul_assoc, e_mul_sumIdem h2]⟩
  U_ev := rightIn_ev h
  D_ev := rightOut_ev h
  U_T a ha ha' v := by
    simp only [rightIn, rightOuterOps, rightMiddleOps, StrandOps.mirror, signedOp,
      rightAct_rightAct]
    rw [(commute_signedTau_mul_sumIdem (c := KLR.size g - 1 - a) (by omega) (.inl rfl)).eq]
  D_T a ha ha' v := by
    simp only [rightOut, rightOuterOps, rightMiddleOps, StrandOps.mirror, signedOp,
      rightAct_rightAct]
    rw [(commute_signedTau_mul_sumIdem (c := KLR.size g - 1 - a) (by omega) (.inr rfl)).eq]
  D_U _ _ hv := rightOut_rightIn h hv
  D_T_U hn0 _ hL _ hv := rightOut_T_rightIn h hR hn0 hL hv

/-- A loop of a strand on the right of the box is the loop of its setting. -/
theorem slideBack_slide_sub_mem {c : k} {L : ℕ → I}
    (hQ : ∀ i i', P.Q i' i = MvPolynomial.rename (Equiv.swap 0 1) (P.Q i i'))
    (hG : Submodule.Quotient.mk 1 ∈ (rightOuterOps R h).state L)
    (hmid : middle (rightMiddleOps R h) (rightIn R h) (rightOut R h) (KLR.size g)
        ((rightMiddleOps R h).ev (MvPolynomial.X (KLR.size g) ^ Λ j.castSucc (L 0)))
        (Submodule.Quotient.mk 1) = c • Submodule.Quotient.mk 1)
    (hR : HasBlackEdges R) :
    slideBack P Λ (ν + g) p (KLR.size g + 2) * slide P Λ (ν + g) p (KLR.size g + 2) - c • 1 ∈
      frameKilled P Λ R h := by
  set n := KLR.size g with hn
  set K := frameKilled P Λ R h
  have hK : ∀ y ∈ K, ∀ z, y * z ∈ K := fun _ => mul_mem_frameKilled_right
  have hset := isPassSetting_right h hR hQ
  set T₀ : ℕ → Module.End k (StendhalAlgebra P Λ (ν + g) ⧸ K) :=
    fun a => rightAct K hK (op (tau P Λ (ν + g) (p + n - a))) with hT₀
  have hsign : ∀ a < n, ∀ L', ∀ v ∈ (rightMiddleOps R h).state L',
      (rightMiddleOps R h).T a v = crossSign k (L' a) (L' (a + 1)) • T₀ a v := by
    intro a ha L' v hv
    show signedOp R h (n - 1 - a) v = _
    refine (rightAct_signedTau (pos := fun c => p + 1 + c) (by omega) rfl rfl
      (show v ∈ readState K hK _ n _ _ _ (L' ∘ mirrorPlace n) from hv.1)).trans ?_
    rw [Function.comp_apply, Function.comp_apply,
      FloerLinks.Webster.mirrorPlace_of_le (by omega),
      FloerLinks.Webster.mirrorPlace_of_le (by omega), show n - (n - 1 - a) = a + 1 by omega,
      show n - (n - 1 - a + 1) = a by omega, FloerLinks.Webster.crossSign_comm, hT₀]
    simp only [show p + 1 + (n - 1 - a) = p + n - a by omega]
  have hmem : ∀ a < n, ∀ L', ∀ v ∈ (rightMiddleOps R h).state L',
      (rightMiddleOps R h).T a v ∈ (rightMiddleOps R h).state (L' ∘ Equiv.swap a (a + 1)) :=
    fun a ha L' v hv => hset.klr₁.T_mem a (Nat.zero_le _) ha L' v hv
  have hdown : ∀ m ≤ n, nilCyc T₀ m =
      rightAct K hK (op (slideBack P Λ (ν + g) (p + n + 1 - m) m)) := by
    intro m
    induction m with
    | zero => exact fun _ => (map_one _).symm
    | succ m ih =>
      intro hm
      rw [KLRAlgebra.nilCyc_succ, ih (by omega), ← map_mul, ← op_mul]
      conv_rhs => rw [show p + n + 1 - (m + 1) = p + n - m by omega, Nat.add_comm m 1,
        slideBack_add, show p + n - m + 1 = p + n + 1 - m by omega]
      simp [slideBack]
  have hup : ∀ m ≤ n, nilCycUp T₀ m =
      rightAct K hK (op (slide P Λ (ν + g) (p + n + 1 - m) m)) := by
    intro m
    induction m with
    | zero => exact fun _ => (map_one _).symm
    | succ m ih =>
      intro hm
      rw [KLRAlgebra.nilCycUp_succ, ih (by omega), ← map_mul, ← op_mul]
      conv_rhs => rw [show p + n + 1 - (m + 1) = p + n - m by omega, Nat.add_comm m 1,
        slide_add, show p + n - m + 1 = p + n + 1 - m by omega]
      simp [slide]
  set G : StendhalAlgebra P Λ (ν + g) ⧸ K := Submodule.Quotient.mk 1
  have hU : rightIn R h G = rightAct K hK (op (tau P Λ (ν + g) (p + n + 1))) G :=
    rightAct_congr hG.1 fun w hw => by
      rw [← mul_assoc, e_mul_tau, mul_assoc, e_mul_sumIdem (reads_swap_right hw).2]
  have hUm : rightIn R h G ∈ (rightMiddleOps R h).state L := hset.U_mem L G hG
  obtain ⟨hcyc, hcancel⟩ :=
    FloerLinks.Webster.nilCycUp_apply_nilCyc_of_sign hmem hsign L n le_rfl
  set F := (rightMiddleOps R h).ev (MvPolynomial.X n ^ Λ j.castSucc (L 0)) with hF
  have hu := hcyc _ hUm
  have hturn : rightAct K hK (op (tau P Λ (ν + g) p * tau P Λ (ν + g) p))
      (nilCyc T₀ n (rightIn R h G)) = F (nilCyc T₀ n (rightIn R h G)) := by
    simp only [hF, rightMiddleOps, middleOps, StrandOps.mirror, AlgHom.comp_apply, windowOps_ev]
    rw [map_pow, MvPolynomial.rename_X, FloerLinks.Webster.mirrorPlace_of_le le_rfl,
      Nat.sub_self, map_pow, dotHom_X _ (Nat.zero_le _)]
    refine rightAct_congr hu.1 fun w hw => ?_
    have h1 : w.1[p + 1]? = some (some (L 0)) := by
      rw [show p + 1 = p + 1 + 0 from rfl, hw.1 0 (Nat.zero_le _), Function.comp_apply,
        FloerLinks.Webster.mirrorPlace_of_le (Nat.zero_le _), Nat.sub_zero, dragLabels,
        if_neg (lt_irrefl n), if_pos rfl]
    have h0 : w.1[p]? = some none := hw.2.1 p (.inl rfl)
    obtain ⟨l₂, hs, hl⟩ := w.exists_split_of_getElem? h0 h1
    have hm : redCount (w.1.take p) = (j.castSucc : Fin (l + 2)) := by simpa using hw.2.2
    rw [← mul_assoc, e_mul_tau, mul_assoc, e_mul_tau, Triple.swap_swap, ← mul_assoc,
      StendhalAlgebra.tau_sq_red_black P Λ hs hm hl]
    exact ((show Commute (e P Λ w) (x P Λ (ν + g) (p + 1 + 0)) from
      (StendhalAlgebra.x_mul_e P Λ _ w).symm).pow_right _).eq.symm
  have hD : ∀ u ∈ (rightMiddleOps R h).state L,
      rightAct K hK (op (tau P Λ (ν + g) (p + n + 1))) u = rightOut R h u := fun u hu =>
    rightAct_congr hu.1 fun w hw => by
      have hp : w.1[p + n + 2]? = some none := hw.2.1 _ (.inr rfl)
      have hb : IsBlackAt (p + n + 1) w := ⟨_, by
        rw [show p + n + 1 = p + 1 + n by omega]; exact hw.1 n le_rfl⟩
      rw [← mul_assoc, e_mul_tau, mul_assoc, e_mul_sumIdem]
      refine ⟨?_, hb.swap_succ ?_⟩
      · rcases KLR.swapAt_getElem?_self w.1 (p + n + 1) with ⟨e0, -⟩ | ⟨-, e⟩
        · exact e0.trans hp
        · rw [hp] at e; simp at e
      · rw [← Triple.length_eq w]; exact (List.getElem?_eq_some_iff.1 hp).1
  have hback : nilCycUp (rightMiddleOps R h).T n (F (nilCyc (rightMiddleOps R h).T n
      (rightIn R h G))) ∈ (rightMiddleOps R h).state L := by
    have key : ∀ m ≤ n, ∀ v ∈ (rightMiddleOps R h).state (dragLabels L m),
        nilCycUp (rightMiddleOps R h).T m v ∈ (rightMiddleOps R h).state L := by
      intro m hm
      induction m with
      | zero => intro v hv; rwa [FloerLinks.Webster.dragLabels_zero] at hv
      | succ m ih =>
        intro v hv
        rw [KLRAlgebra.nilCycUp_succ, Module.End.mul_apply]
        refine ih (by omega) _ ?_
        rw [← FloerLinks.Webster.dragLabels_succ' L m]
        exact hmem m (by omega) _ _ hv
    exact key n le_rfl _ (hset.klr₁.ev_mem _ _ _ (hset.nilCyc_mem le_rfl hG))
  have e1 : slide P Λ (ν + g) p (n + 2) = tau P Λ (ν + g) p * slide P Λ (ν + g) (p + 1) n *
      tau P Λ (ν + g) (p + n + 1) := by
    rw [show n + 2 = 1 + n + 1 by omega, slide, slide_add, slide, slide, one_mul]
    simp only [Nat.add_zero, show p + (1 + n) = p + n + 1 by omega]
  have e2 : slideBack P Λ (ν + g) p (n + 2) = tau P Λ (ν + g) (p + n + 1) *
      slideBack P Λ (ν + g) (p + 1) n * tau P Λ (ν + g) p := by
    rw [show n + 2 = 1 + n + 1 by omega, slideBack, slideBack_add, slideBack, slideBack, mul_one]
    simp only [Nat.add_zero, show p + (1 + n) = p + n + 1 by omega, mul_assoc]
  have hloop : rightAct K hK (op (slideBack P Λ (ν + g) p (n + 2) *
      slide P Λ (ν + g) p (n + 2))) G = c • G := by
    rw [← hmid, FloerLinks.Webster.middle_apply, ← hD _ hback,
      hcancel F (fun v hv => hset.klr₁.ev_mem _ _ v hv) _ hUm, ← hturn, hup n le_rfl,
      hdown n le_rfl, hU, show p + n + 1 - n = p + 1 by omega,
      rightAct_rightAct, rightAct_rightAct, rightAct_rightAct, rightAct_rightAct, e1, e2]
    simp only [mul_assoc]
  rw [← Submodule.Quotient.eq, Submodule.Quotient.mk_smul]
  rw [rightAct_mk, unop_op, one_mul] at hloop
  exact hloop

end FloerLinks.Webster.Stendhal

end
