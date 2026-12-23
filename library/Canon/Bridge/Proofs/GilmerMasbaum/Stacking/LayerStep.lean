/-
Exchanging two neighbouring legs of a layered link.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.Stacking.SlantLegs

/-!
# Exchanging neighbouring legs

In a layered link let a leg of the upper sheet stand just to the right of one of the lower sheet.
Pushing it to the left creates one crossing, whose two smoothings are layered links with the legs
exchanged and with the middle tangle preceded by the identity or by the cap-cup.

## Main results

* `Canon.BHMVPlanar.IsLayering.exists_step`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.BHMVPlanar

open Skein (IsPlanarTangle)

variable {g n n' : ℕ}

/-- The two sheets at a new share, split at the level where it vanishes. -/
lemma lifted_sheets_eq {μ' : ℝ → ℝ} {b₂ : ℝ} (hμ' : ∀ t, b₂ ≤ t → μ' t = 0)
    {Lo Hi Lo' Hi' M O : Set (ℝ × ℝ)} (hHi : ∀ p ∈ Hi, b₂ ≤ p.2) (hHi' : ∀ p ∈ Hi', b₂ ≤ p.2)
    (hO : Hi ∪ Hi' = O) :
    lifted (sheetHeight 1 μ') (Lo ∪ Hi) ∪ lifted (sheetHeight (-1) μ') (Lo' ∪ Hi') ∪
        lifted (fun _ => 1 / 2) M =
      lifted (sheetHeight 1 μ') Lo ∪ lifted (sheetHeight (-1) μ') Lo' ∪
        lifted (fun _ => 1 / 2) (O ∪ M) := by
  have hhalf : ∀ (ε : ℝ) (Z : Set (ℝ × ℝ)), (∀ p ∈ Z, b₂ ≤ p.2) →
      lifted (sheetHeight ε μ') Z = lifted (fun _ => 1 / 2) Z := fun ε Z hZ =>
    lifted_congr fun p hp => sheetHeight_of_eq_zero ε (hμ' _ (hZ p hp))
  rw [lifted_union _ Lo, lifted_union _ Lo', hhalf 1 Hi hHi, hhalf (-1) Hi' hHi', ← hO,
    lifted_union _ (Hi ∪ Hi'), lifted_union _ Hi, union_union_union_comm, union_assoc]

variable {D : PlanarMatching 0 n} {D' : PlanarMatching 0 n'} {y z : Fin (n + n') → ℝ}
  {V : Set (ℝ × ℝ)} {Q : PlanarMatching (n + n') 0} {e : Equiv.Perm (Fin (n + n'))} {b : ℝ}
  {μ : ℝ → ℝ} {T : Set (ℝ × ℝ)} {G : PlanarMatching (n + n') (n + n')} {c : ℕ}
  {L : FramedLink (𝓡 3) (standardHandlebodyUnion [g])} {R : Type*} [CommRing R] {A : Rˣ}

/-- An upper leg just to the right of a lower one is pushed across it; resolving the crossing
gives two links with the legs exchanged and with a smoothing at the foot of the middle tangle. -/
theorem IsLayering.exists_crossed (h : IsLayering D D' y V e z b μ T G c L)
    (hV : IsTop g y Q V)
    {k k' : Fin (n + n')} (hk : (k' : ℕ) = k + 1) {i : Fin n'} {j : Fin n}
    (hi : e (Fin.natAdd n i) = k) (hj : e (Fin.castAdd n' j) = k') (he : IsShuffle e) :
    ∃ (z' : Fin (n + n') → ℝ) (P : ℝ → ℝ) (y₀ κ δ b₂ : ℝ) (μ' : ℝ → ℝ) (Un : Set (ℝ × ℝ))
      (U' : Set (ℝ × ℝ)) (LA LB : FramedLink (𝓡 3) (standardHandlebodyUnion [g])),
      StrictMono z' ∧ (∀ p, z' p ∈ Ioo (0 : ℝ) (3 * g + 6 / 5)) ∧ z' k' = z k ∧
      (∀ p, p ≠ k → p ≠ k' → z' p = z p) ∧ IsSlant P (z' k) (z k) (z k') y₀ κ δ b₂ b ∧
      (ContDiff ℝ ∞ μ' ∧ (∀ t, μ' t ∈ Icc (0 : ℝ) 1) ∧
        (∃ m, -(103 / 100) < m ∧ ∀ t ≤ m, μ' t = 1) ∧ ∀ t, b₂ ≤ t → μ' t = 0) ∧
      IsSheet (fun r => z' ((Equiv.swap k k' * e) (Fin.castAdd n' r))) D Un ∧
      IsSheet (fun r => z' ((Equiv.swap k k' * e) (Fin.natAdd n r))) D' U' ∧
      IsUpright LA (layeredSet (fun r => z' ((Equiv.swap k k' * e) (Fin.castAdd n' r)))
        (fun r => z' ((Equiv.swap k k' * e) (Fin.natAdd n r))) Un U'
        (((passSet P (z k) y₀ κ δ b₂ b ∪ otherLegs z k k' b₂ b) ∪ T) ∪ (middleLegs y ∪ V))
        μ' b₂) ∧
      IsUpright LB (layeredSet (fun r => z' ((Equiv.swap k k' * e) (Fin.castAdd n' r)))
        (fun r => z' ((Equiv.swap k k' * e) (Fin.natAdd n r))) Un U'
        (((turnSet P (z k) y₀ κ δ b₂ b ∪ otherLegs z k k' b₂ b) ∪ T) ∪ (middleLegs y ∪ V))
        μ' b₂) ∧
      SkeinModule.mk (standardHandlebodyOrientation [g]) R A L =
        (A : R) • SkeinModule.mk _ R A LA +
          ((A⁻¹ : Rˣ) : R) • SkeinModule.mk _ R A LB := by
  obtain ⟨U, U', hU, hU', hL⟩ := h.sheets
  obtain ⟨m, hm, hμ1⟩ := h.eq_one
  obtain ⟨hi', hVt, -⟩ := hV
  have htop := h.lt_top
  have hmb : m < b := by
    by_contra hb
    have := hμ1 b (not_lt.1 hb)
    rw [h.eq_zero b le_rfl] at this
    exact zero_ne_one this
  obtain ⟨z', hz'm, hz'W, hz'k, hz'k', hz'o⟩ := exists_exchanged_places h.mono h.range_mem hk
  obtain ⟨y₀, r, κ, δ, ρ, hy₁, hy₂, hr, hδr, hwin, hδ₁, hδ₂, hδz, hρc, hρI, hρ₁, hρ₀, hP, hlin⟩ :=
    exists_slant (z := z) h.mono.injective k (h.range_mem k) hz'k (h.mono (Fin.lt_def.2 (by omega) :
      k < k')) hm
  set P : ℝ → ℝ := fun t => z k' + ρ t * (z' k - z k')
  set b₂ := y₀ - 2 * r with hb₂
  have hP := hP b hmb
  set u : Fin n → ℝ := fun r => z (e (Fin.castAdd n' r)) with hu
  set v : Fin n' → ℝ := fun r => z (e (Fin.natAdd n r)) with hv
  set e' := Equiv.swap k k' * e
  set u' : Fin n → ℝ := fun r => z' (e' (Fin.castAdd n' r)) with hu'
  have hu'j : u' j = z' k := by simp [hu', e', hj]
  have hu'o : ∀ r, r ≠ j → u' r = u r := fun r hr' => by
    have h₁ : e (Fin.castAdd n' r) ≠ k := fun h' => by
      have := congrArg Fin.val (e.injective (h'.trans hi.symm))
      simp at this
      omega
    have h₂ : e (Fin.castAdd n' r) ≠ k' := fun h' =>
      hr' (Fin.castAdd_injective n n' (e.injective (h'.trans hj.symm)))
    simp [hu', e', hu, Equiv.swap_apply_of_ne_of_ne h₁ h₂, hz'o _ h₁ h₂]
  have hv' : (fun r => z' (e' (Fin.natAdd n r))) = v := funext fun r => by
    rcases eq_or_ne r i with rfl | hr'
    · simp [e', hi, hz'k', hv]
    · have h₁ : e (Fin.natAdd n r) ≠ k := fun h' =>
        hr' (Fin.natAdd_injective n' n (e.injective (h'.trans hi.symm)))
      have h₂ : e (Fin.natAdd n r) ≠ k' := fun h' => by
        have := congrArg Fin.val (e.injective (h'.trans hj.symm))
        simp at this
        omega
      simp [e', hv, Equiv.swap_apply_of_ne_of_ne h₁ h₂, hz'o _ h₁ h₂]
  obtain ⟨n₀, rfl⟩ : ∃ n₀, n = n₀ + 1 := ⟨n - 1, by have := j.isLt; omega⟩
  obtain ⟨η, hηc, hηd, hηu⟩ := exists_increasing_through n₀ u u' (h.mono.comp he.1)
    (hz'm.comp (he.swap hk hi hj).1)
  have hηm := strictMono_of_deriv_pos hηd
  have hρlt : ∀ t, ρ t ≠ 0 → t < y₀ + 2 * r := fun t ht => by
    by_contra h'
    exact ht (hρ₀ t (not_lt.1 h'))
  set M := T ∪ (middleLegs y ∪ V) with hMdef
  have hMb : ∀ p ∈ M, b ≤ p.2 := by
    rintro p (hp | hp | hp)
    exacts [(h.middle.level_mem hp).1, by linarith [(abs_le.1 hp.2).1],
      by linarith [(hVt.level_mem hp).1]]
  obtain ⟨L₁, hiso, hL₁⟩ := hL.exists_pushed hρc hρI hηc hηd
    (fun t ht => hμ1 t (by linarith [hρlt t ht])) (fun t ht => by linarith [hρlt t ht])
    (fun p hp => hρ₀ _ (by linarith [hMb p hp])) (by
      rintro p hp -
      obtain ⟨r₁, r₂, h₁, h₂⟩ : ∃ r₁ r₂, u r₁ ≤ p.1 ∧ p.1 ≤ u r₂ := hp.elim (hU.hull p)
        fun ⟨_, r₁, h'⟩ => ⟨r₁, r₁, h'.ge, h'.le⟩
      refine ⟨hp.elim (fun h' => (hU.level_mem h').1) (fun h' => by linarith [h'.1.1]),
        ⟨(h.range_mem _).1.trans_le h₁, h₂.trans_lt (h.range_mem _).2⟩, ?_⟩
      have e₁ := hηm.monotone h₁
      have e₂ := hηm.monotone h₂
      rw [hηu] at e₁ e₂
      exact ⟨(hz'W _).1.trans_le e₁, e₂.trans_lt (hz'W _).2⟩)
  -- the sheets and their legs
  set H₁ := upperLegs P u j b₂ b
  set H₂ := legSegments v b₂ b
  set Lo₁ := (fun p : ℝ × ℝ => (η p.1, p.2)) '' U ∪ legSegments u' (-(103 / 100)) b₂ with hLo₁
  set Lo₂ := U' ∪ legSegments v (-(103 / 100)) b₂ with hLo₂
  have hW₁ : shiftMap ρ η '' (U ∪ legSegments u (-(103 / 100)) b) = Lo₁ ∪ H₁ := by
    have := shiftMap_image (ρ := ρ) (j := j) (lo := -(103 / 100)) (b₂ := b₂) (b := b) hηu hu'o hρ₁
      (fun q hq => (hU.level_mem hq).2) (by linarith) (by linarith)
    rwa [show u j = z k' by simp [hu, hj], hu'j] at this
  have hW₂ : U' ∪ legSegments v (-(103 / 100)) b = Lo₂ ∪ H₂ := by
    rw [legSegments_split v (by linarith : -(103 / 100) ≤ b₂) (by linarith), ← union_assoc]
  rw [hW₁, hW₂] at hL₁
  have hlow : ∀ p, p ∈ Lo₁ ∨ p ∈ Lo₂ → p.2 ≤ b₂ := by
    rintro p ((⟨q, hq, rfl⟩ | hp) | (hp | hp))
    exacts [(hU.level_mem hq).2.trans (by linarith), hp.1.2,
      (hU'.level_mem hp).2.trans (by linarith), hp.1.2]
  have hLoH : (∀ p ∈ Lo₁, b₂ ≤ p.2 → p ∈ H₁) ∧ ∀ p ∈ Lo₂, b₂ ≤ p.2 → p ∈ H₂ := by
    constructor
    · rintro p (⟨q, hq, rfl⟩ | ⟨hp, r₁, hr₁⟩) hb'
      · exact absurd ((hU.level_mem hq).2.trans_lt (by linarith : -(103 / 100) < b₂))
          (not_lt.2 hb')
      · refine ⟨⟨hb', by linarith [hp.2]⟩, ?_⟩
        rcases eq_or_ne r₁ j with rfl | h'
        · exact .inl (by rw [hr₁, hu'j, le_antisymm hp.2 hb', hP.apply_low])
        · exact .inr ⟨r₁, h', hr₁.trans (hu'o r₁ h')⟩
    · rintro p (hp | ⟨hp, hr₁⟩) hb'
      exacts [absurd ((hU'.level_mem hp).2.trans_lt (by linarith : -(103 / 100) < b₂))
        (not_lt.2 hb'), ⟨⟨hb', by linarith [hp.2]⟩, hr₁⟩]
  obtain ⟨hwd, hmeet, hrest⟩ := hP.upperLegs_window (e := e) (i := i) (j := j) hlin
    ⟨by linarith, by linarith⟩ hδz h.mono hz'm hk rfl hz'o hi hj
  set B := windowShadow (z k) y₀ κ δ with hB
  set μ' : ℝ → ℝ := fun t => Real.smoothTransition ((b₂ - t) / r) with hμ'def
  have hμ'0 : ∀ t, b₂ ≤ t → μ' t = 0 := fun t ht => Real.smoothTransition.zero_of_nonpos
    (div_nonpos_iff.2 (.inr ⟨by linarith, hr.le⟩))
  have hμ'ne : ∀ t, μ' t = 0 → b₂ ≤ t := fun t ht => by
    by_contra h'
    exact (Real.smoothTransition.pos_of_pos (div_pos (by linarith) hr)).ne' ht
  have hμ' : ContDiff ℝ ∞ μ' ∧ (∀ t, μ' t ∈ Icc (0 : ℝ) 1) ∧
      (∃ m, -(103 / 100) < m ∧ ∀ t ≤ m, μ' t = 1) ∧ ∀ t, b₂ ≤ t → μ' t = 0 :=
    ⟨Real.smoothTransition.contDiff.comp (by fun_prop),
      fun t => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
      ⟨b₂ - r, by linarith, fun t ht => Real.smoothTransition.one_of_one_le
        (by rw [le_div_iff₀ hr]; linarith)⟩, hμ'0⟩
  obtain ⟨LA, LB, hA, hB', hmk⟩ := IsUpright.exists_resolved_flattened (A := A) (μ' := μ')
    (x₀ := z k) (y₀ := y₀) (κ := κ) (δ := δ) hL₁ hwin
    (fun q h₀ h₁ => by
      obtain ⟨c₁, c₂⟩ := abs_lt.1 h₀
      obtain ⟨c₃, c₄⟩ := abs_lt.1 h₁
      refine mem_planarRegion_of_clear ⟨by linarith, by linarith⟩
        (abs_le.2 ⟨by linarith, by linarith⟩) (.inr (lt_abs.2 (.inr (by linarith)))))
    (fun t ht => ⟨hμ1 t (by linarith [(abs_lt.1 ht).2]),
      hμ'0 t (by linarith [(abs_lt.1 ht).1])⟩) hμ'.1 hμ'.2.1
    (fun t ht => hμ1 t (by
      by_contra h'
      exact ht (hμ'0 t (by linarith [not_le.1 h']))))
    (fun p h₀ h₁ => by
      refine ⟨fun hp => ((hwd p h₀ h₁).1).1 (hp.elim (fun h' => hLoH.1 p h' ?_) id),
        fun hp => .inr (((hwd p h₀ h₁).1).2 hp)⟩
      linarith [(abs_lt.1 h₁).1])
    (fun p h₀ h₁ => by
      refine ⟨fun hp => ((hwd p h₀ h₁).2).1 (hp.elim (fun h' => hLoH.2 p h' ?_) id),
        fun hp => .inr (((hwd p h₀ h₁).2).2 hp)⟩
      linarith [(abs_lt.1 h₁).1])
    (fun p hp => h.eq_zero _ (hMb p hp))
    (fun p hp₁ hp₂ hp => .inr (hmeet p
      (hp₁.elim (fun h' => hLoH.1 p h' (hμ'ne _ hp)) id)
      (hp₂.elim (fun h' => hLoH.2 p h' (hμ'ne _ hp)) id)))
  have hset : ∀ X : Set (ℝ × ℝ),
      lifted (sheetHeight 1 μ') ((Lo₁ ∪ H₁) \ B) ∪
          lifted (sheetHeight (-1) μ') ((Lo₂ ∪ H₂) \ B) ∪ lifted (fun _ => 1 / 2) (M ∪ X) =
        layeredSet u' v ((fun p : ℝ × ℝ => (η p.1, p.2)) '' U) U'
          ((((outsideStrands P (z k) y₀ δ b₂ b ∪ X) ∪ otherLegs z k k' b₂ b) ∪ T) ∪
            (middleLegs y ∪ V)) μ' b₂ := fun X => by
    have hout : ∀ p, p ∈ Lo₁ ∨ p ∈ Lo₂ → p ∉ B := fun p hp hp' => by
      linarith [(abs_lt.1 hp'.2).1, hwin.pos, hlow p hp]
    have h₁ : (Lo₁ ∪ H₁) \ B = Lo₁ ∪ H₁ \ B :=
      union_sdiff_distrib.trans (congrArg (fun S => S ∪ H₁ \ B)
        (sdiff_eq_left.2 (Set.disjoint_left.2 fun p hp => hout p (.inl hp))))
    have h₂ : (Lo₂ ∪ H₂) \ B = Lo₂ ∪ H₂ \ B :=
      union_sdiff_distrib.trans (congrArg (fun S => S ∪ H₂ \ B)
        (sdiff_eq_left.2 (Set.disjoint_left.2 fun p hp => hout p (.inr hp))))
    rw [h₁, h₂,
      lifted_sheets_eq hμ'0 (fun p hp => hp.1.1.1) (fun p hp => hp.1.1.1) hrest, layeredSet]
    congr 2
    ext p
    simp only [hMdef, mem_union]
    tauto
  rw [hset] at hA hB'
  refine ⟨z', P, y₀, κ, δ, b₂, μ', _, U', LA, LB, hz'm, hz'W, hz'k', hz'o, hP, hμ', ?_,
    by rw [hv']; exact hU', by rw [hv']; exact hA, by rw [hv']; exact hB',
    by rw [SkeinModule.mk_eq_mk_of_isIsotopic hiso, hmk]⟩
  have := hU.image hηc.continuous hηm
  rwa [show η ∘ u = u' from funext hηu] at this

/-- **One exchange.** An upper leg just to the right of a lower one is exchanged with it at the
cost of a resolved crossing at the foot of the middle tangle. -/
theorem IsLayering.exists_step (h : IsLayering D D' y V e z b μ T G c L) (hV : IsTop g y Q V)
    {k k' : Fin (n + n')} (hk : (k' : ℕ) = k + 1) {i : Fin n'} {j : Fin n}
    (hi : e (Fin.natAdd n i) = k) (hj : e (Fin.castAdd n' j) = k') (he : IsShuffle e) :
    ∃ (z' : Fin (n + n') → ℝ) (b' : ℝ) (μ' : ℝ → ℝ) (TA TB : Set (ℝ × ℝ))
      (LA LB : FramedLink (𝓡 3) (standardHandlebodyUnion [g])),
      IsLayering D D' y V (Equiv.swap k k' * e) z' b' μ' TA G c LA ∧
      IsLayering D D' y V (Equiv.swap k k' * e) z' b' μ' TB
        ((PlanarMatching.capCup ⟨k, by omega⟩).comp G)
        (c + PlanarMatching.loopCount (PlanarMatching.capCup ⟨k, by omega⟩) G) LB ∧
      SkeinModule.mk (standardHandlebodyOrientation [g]) R A L =
        (A : R) • SkeinModule.mk _ R A LA +
          ((A⁻¹ : Rˣ) : R) • SkeinModule.mk _ R A LB := by
  obtain ⟨z', P, y₀, κ, δ, b₂, μ', Un, U', LA, LB, hz'm, hz'W, hz'k', hz'o, hP, hμ', hUn, hU',
    hA, hB, hmk⟩ := h.exists_crossed (R := R) (A := A) hV hk hi hj he
  have hbb : b₂ < b := by linarith [hP.low, hP.high, hP.pos]
  have htop := h.lt_top
  have hnew : ∀ {X : Set (ℝ × ℝ)} {G' : PlanarMatching (n + n') (n + n')} {c' : ℕ}
      {LL : FramedLink (𝓡 3) (standardHandlebodyUnion [g])},
      IsPlanarTangle z' y b₂ (-(101 / 100)) (X ∪ T) G' c' →
      (∀ q ∈ X, q.1 ∈ Ioo (0 : ℝ) (3 * g + 6 / 5)) →
      IsUpright LL (layeredSet (fun r => z' ((Equiv.swap k k' * e) (Fin.castAdd n' r)))
        (fun r => z' ((Equiv.swap k k' * e) (Fin.natAdd n r))) Un U'
        ((X ∪ T) ∪ (middleLegs y ∪ V)) μ' b₂) →
      IsLayering D D' y V (Equiv.swap k k' * e) z' b₂ μ' (X ∪ T) G' c' LL :=
    fun hT hTm hLL => ⟨hz'm, hz'W, by linarith, hμ'.1, hμ'.2.1, hμ'.2.2.1, hμ'.2.2.2, hT,
      fun q hq => hq.elim (hTm q) (h.middle_mem q), _, _, hUn, hU', hLL⟩
  have hlw : ∀ x ∈ Icc (z' k) (z k'), x ∈ Ioo (0 : ℝ) (3 * g + 6 / 5) := fun x hx =>
    ⟨(hz'W k).1.trans_le hx.1, hx.2.trans_lt (h.range_mem k').2⟩
  have hout : ∀ p, p ∈ outsideStrands P (z k) y₀ δ b₂ b ∨ p ∈ otherLegs z k k' b₂ b →
      p.1 ∈ Ioo (0 : ℝ) (3 * g + 6 / 5) := by
    rintro p (⟨-, -, h' | h'⟩ | ⟨-, p', -, -, h'⟩) <;> rw [h']
    exacts [hlw _ (hP.mem _), h.range_mem k, h.range_mem p']
  refine ⟨z', b₂, μ', _, _, LA, LB, hnew ?_ ?_ hA, hnew ?_ ?_ hB, hmk⟩
  · have := (hP.isPlanarTangle_pass hk h.mono hz'm rfl rfl rfl hz'k' hz'o).stack hbb htop
      h.mono.injective h.middle
    rwa [PlanarMatching.id_comp, PlanarMatching.loopCount_id_left, zero_add, add_zero] at this
  · rintro q ((hq | ⟨hq, hq'⟩) | hq)
    · exact hout q (.inl hq)
    · rcases hq' with h' | h' <;> rw [h'] <;> refine hlw _ ?_
      exacts [hP.arc_mem hq.le (.inl rfl), hP.arc_mem hq.le (.inr rfl)]
    · exact hout q (.inr hq)
  · simpa using (hP.isPlanarTangle_turn hk h.mono hz'm rfl rfl rfl hz'k' hz'o).stack hbb htop
      h.mono.injective h.middle
  · rintro q ((hq | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | hq)
    · exact hout q (.inl hq)
    · obtain ⟨hb₁, -⟩ := hP.turn_bounds (Ioo_subset_Icc_self ht)
      exact hlw _ ⟨hP.l_lt.le.trans hb₁.1, hb₁.2⟩
    · obtain ⟨-, hb₁, -⟩ := hP.turn_bounds (Ioo_subset_Icc_self ht)
      exact hlw _ ⟨hb₁.1, hb₁.2.trans hP.lt_r.le⟩
    · exact hout q (.inr hq)

end Canon.BHMVPlanar

end
