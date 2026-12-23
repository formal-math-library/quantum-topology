/-
One slide under a piecewise linear homeomorphism of bounded complexity.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.PathMoves
import Canon.Diagram.MoveBound.Proofs.Tower.Refinement
import Canon.Diagram.MoveBound.Proofs.Tower.SlideOrder
import Canon.Lemmas.LowDimensionalTopology.Moves.BoundedPL

/-!
# The image of a slide

A slide is made of two triangle moves, and each of them of at most `7 ^ N` moves across triangles
on which a homeomorphism that is piecewise linear within `N` is affine. So with enough vertices
the images of the two polygons are joined by boundedly many slides.

## Main definitions

* `LowDimensionalTopology.Tower.Loops.ofPolygon`: a configuration as a family of polygons.

## Main results

* `LowDimensionalTopology.Tower.moves_slide`: the slide before it is mapped.
* `LowDimensionalTopology.Tower.exists_slides_map`: the slide mapped.
-/

open Set Reidemeister LowDimensionalTopology.Moves

noncomputable section

namespace LowDimensionalTopology.Tower

variable {k m M : ℕ} {E : Type*}

/-- A configuration as a family of polygons. -/
def Loops.ofPolygon [NeZero m] (v : Fin k × ZMod m → E) : Loops k E where
  len _ := m
  len_pos _ := NeZero.pos m
  pt i j := v (i, (j : ZMod m))
  periodic i j := by simp

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {h : E ≃ₜ E} {s : Finset (E →ᵃ[ℝ] ℝ)} {G : ℕ}

private theorem mem_pathSet : ∀ (C : List E) {q : E}, q ∈ pathSet C →
    ∃ r, r + 1 < C.length ∧ q ∈ segment ℝ (C.getD r 0) (C.getD (r + 1) 0)
  | [], q, h => by simp [pathSet] at h
  | [_], q, h => by simp [pathSet] at h
  | w :: w' :: C, q, h => by
    rcases h with h | h
    · exact ⟨0, by simp, by simpa using h⟩
    · obtain ⟨r, hr, hq⟩ := mem_pathSet (w' :: C) h
      exact ⟨r + 1, by simpa using hr, by simpa using hq⟩

/-- A cyclic renumbering of one component does not change the curves. -/
private theorem isReparam_listLoop [NeZero m] (base : Loops k E) (v : Fin k × ZMod m → E)
    (i₀ : Fin k) {L : List E} (hL : L.length = m) (c : ZMod m)
    (hLv : ∀ r : ℕ, r < m → L.getD r 0 = v (i₀, c + r))
    (hother : ∀ i ≠ i₀, base.len i = m ∧ ∀ j, base.pt i j = v (i, (j : ZMod m))) :
    (Loops.ofPolygon v).IsReparam (listLoop base i₀ L) := by
  intro i
  rcases ne_or_eq i i₀ with hi | rfl
  · obtain ⟨hlen, hpt⟩ := hother i hi
    refine ⟨id, continuous_id, strictMono_id, fun t => ?_, fun t => ?_⟩
    · simp [Loops.per, Loops.ofPolygon, listLoop, hi, hlen]
    · simp [Loops.curve, Loops.ofPolygon, listLoop, hi, funext hpt]
  have hm : 1 ≤ m := NeZero.pos m
  refine ⟨fun t => t + c.val, by fun_prop, fun a b hab => by simpa using hab, fun t => ?_,
    fun t => ?_⟩
  · simp [Loops.per, Loops.ofPolygon, listLoop, hL, hm]; ring
  · simp only [id_eq, Loops.curve, Loops.ofPolygon, listLoop, if_true, hL, max_eq_left hm]
    have hpt : ∀ j : ℤ, L.getD (j % (m : ℤ)).toNat 0 = v (i, ((j + c.val : ℤ) : ZMod m)) := by
      intro j
      have h0 := Int.emod_nonneg j (show (m : ℤ) ≠ 0 by omega)
      have h1 := Int.emod_lt_of_pos j (show (0 : ℤ) < m by omega)
      rw [hLv _ (by omega)]
      congr 2
      push_cast
      rw [ZMod.natCast_zmod_val, add_comm c, ← Int.cast_natCast,
        Int.toNat_of_nonneg h0, ZMod.intCast_mod]
    simp only [polyPath, hpt, show (t + (c.val : ℝ)) = t + ((c.val : ℤ) : ℝ) by push_cast; rfl,
      Int.floor_add_intCast, Int.fract_add_intCast]
    rw [show ⌊t⌋ + (c.val : ℤ) + 1 = ⌊t⌋ + 1 + c.val by ring]

/-- A move across a free triangle, or along an edge, with count `7 ^ N`. -/
private theorem moves_step [NeZero M] (hM2 : 2 ≤ M) (hg : CanGlue M G k E)
    (hh : IsAffineOnRegions h s) (P : Loops k E) (i₀ : Fin k) (A B : List E) {a b c f : E}
    (hf : (A ++ [a]).head? = some f)
    (hc : AffineIndependent ℝ ![a, b, c] ∧
        (∀ i ≠ i₀, ∀ t, P.curve i t ∉ convexHull ℝ ({a, b, c} : Set E)) ∧
        (∀ q ∈ convexHull ℝ ({a, b, c} : Set E),
          q ∈ pathSet (A ++ [a]) ∪ pathSet (b :: (B ++ [f])) → q = a ∨ q = b) ∨
      c ∈ openSegment ℝ a b) :
    Moves h s M (2 * G + 1) (7 ^ s.card) (listLoop P i₀ (A ++ a :: b :: B))
      (listLoop P i₀ (A ++ a :: c :: b :: B)) := by
  rcases hc with ⟨hi, ho, hr⟩ | hc
  · exact moves_triangle hM2 hg hh P i₀ A B hf hi ho hr
  · exact (moves_insert_vertex hM2 hg hh P i₀ A B hc).mono (Nat.one_le_pow _ _ (by norm_num))

/-- **A slide has count `2 * 7 ^ N + 2`.** -/
theorem moves_slide [NeZero m] [NeZero M] (hm : 4 ≤ m) (hM2 : 2 ≤ M) (hg : CanGlue M G k E)
    (hh : IsAffineOnRegions h s) {v w : Fin k × ZMod m → E}
    (hs : Slide (cyclicNext (Fin k) m) v w) :
    Moves h s M (2 * G + 1) (2 * 7 ^ s.card + 2) (Loops.ofPolygon v) (Loops.ofPolygon w) := by
  obtain ⟨⟨i₀, a₀⟩, p, rfl, hemb⟩ := hs
  set a : Fin k × ZMod m := (i₀, a₀) with ha
  rcases eq_or_ne p (v a) with rfl | hpx
  · rw [Function.update_eq_self]
    exact Moves.of_isReparam hM2 (hg.mono (by omega)) hh (Follows.refl _ _)
      (fun i => by omega) (by omega)
  set x := v a with hx
  set q₀ := v (i₀, a₀ - 1) with hq₀
  set q₁ := v (i₀, a₀ + 1) with hq₁
  let U : ℝ → Fin k × ZMod m → E := fun τ => Function.update v a ((1 - τ) • x + τ • p)
  have hU : ∀ τ ∈ Icc (0 : ℝ) 1, IsEmbedded (cyclicNext (Fin k) m) (U τ) := hemb
  have hnat : ∀ d : ℕ, 0 < d → d < m → (d : ZMod m) ≠ 0 := fun d h₀ h₁ he =>
    absurd (Nat.le_of_dvd h₀ ((CharP.cast_eq_zero_iff (ZMod m) m d).1 he)) (by omega)
  have hone : (1 : ZMod m) ≠ 0 := by simpa using hnat 1 one_pos (by omega)
  have htwo : (2 : ZMod m) ≠ 0 := by simpa using hnat 2 two_pos (by omega)
  have hm1 : a₀ - 1 ≠ a₀ := by simpa using hone
  have hp1 : a₀ + 1 ≠ a₀ := by simpa using hone
  have hUne : ∀ τ, ∀ e ≠ a, U τ e = v e := fun τ e he => Function.update_of_ne he _ _
  -- edge points of the moving configuration
  have hleft : ∀ τ t : ℝ, edgePoint (cyclicNext (Fin k) m) (U τ) (i₀, a₀ - 1) t =
      (1 - t) • q₀ + t • ((1 - τ) • x + τ • p) := fun τ t => by
    rw [edgePoint, hUne τ _ (by simp [ha, hm1])]
    simp [U, ha, cyclicNext, q₀]
  have hright : ∀ τ t : ℝ, edgePoint (cyclicNext (Fin k) m) (U τ) a t =
      (1 - t) • ((1 - τ) • x + τ • p) + t • q₁ := fun τ t => by
    rw [edgePoint, show cyclicNext (Fin k) m a = (i₀, a₀ + 1) from rfl,
      hUne τ (i₀, a₀ + 1) (by simp [ha, hp1])]
    simp [U, q₁]
  have hother : ∀ τ t : ℝ, ∀ e : Fin k × ZMod m, e ≠ a → cyclicNext (Fin k) m e ≠ a →
      edgePoint (cyclicNext (Fin k) m) (U τ) e t = edgePoint (cyclicNext (Fin k) m) v e t :=
    fun τ t e h₁ h₂ => by rw [edgePoint, edgePoint, hUne τ _ h₁, hUne τ _ h₂]
  -- the two swept triangles as edge points
  have hT₀ : ∀ q ∈ convexHull ℝ ({q₀, x, p} : Set E), ∃ τ ∈ Icc (0 : ℝ) 1, ∃ e : Fin k × ZMod m,
      ∃ t ∈ Ico (0 : ℝ) 1, edgePoint (cyclicNext (Fin k) m) (U τ) e t = q ∧
        (e = a ∧ t = 0 ∨ e = (i₀, a₀ - 1)) ∧ (e = (i₀, a₀ - 1) → t = 0 → q = q₀) := by
    intro q hq
    obtain ⟨u, b, c, hu, hb, hc, hsum, rfl⟩ := exists_weights_of_mem hq
    rcases eq_or_lt_of_le (add_nonneg hb hc) with hz | hz
    · obtain ⟨rfl, rfl⟩ : b = 0 ∧ c = 0 := ⟨by linarith, by linarith⟩
      obtain rfl : u = 1 := by linarith
      exact ⟨0, ⟨le_rfl, zero_le_one⟩, (i₀, a₀ - 1), 0, ⟨le_rfl, zero_lt_one⟩,
        by rw [hleft]; simp, .inr rfl, fun _ _ => by simp⟩
    set τ := c / (b + c) with hτ
    have hτ' : (b + c) * τ = c := by rw [hτ]; field_simp
    have hpt : (b + c) • ((1 - τ) • x + τ • p) = b • x + c • p := by
      rw [smul_add, smul_smul, smul_smul, mul_sub, mul_one, hτ', add_sub_cancel_right]
    have hτI : τ ∈ Icc (0 : ℝ) 1 := ⟨by positivity, by rw [hτ, div_le_one hz]; linarith⟩
    rcases eq_or_lt_of_le hu with rfl | hu0
    · refine ⟨τ, hτI, a, 0, ⟨le_rfl, zero_lt_one⟩, ?_, .inl ⟨rfl, rfl⟩,
        fun he => absurd (congrArg Prod.snd he).symm hm1⟩
      rw [hright]
      simp only [zero_add] at hsum
      rw [hsum, one_smul] at hpt
      simp [hpt]
    · exact ⟨τ, hτI, (i₀, a₀ - 1), b + c, ⟨hz.le, by linarith⟩,
        by rw [hleft, hpt, show 1 - (b + c) = u by linarith, add_assoc], .inr rfl,
        fun _ h0 => absurd h0 hz.ne'⟩
  have hT₁ : ∀ q ∈ convexHull ℝ ({q₁, x, p} : Set E), q = q₁ ∨ ∃ τ ∈ Icc (0 : ℝ) 1,
      ∃ t ∈ Ico (0 : ℝ) 1, edgePoint (cyclicNext (Fin k) m) (U τ) a t = q := by
    intro q hq
    obtain ⟨u, b, c, hu, hb, hc, hsum, rfl⟩ := exists_weights_of_mem hq
    rcases eq_or_lt_of_le (add_nonneg hb hc) with hz | hz
    · obtain ⟨rfl, rfl⟩ : b = 0 ∧ c = 0 := ⟨by linarith, by linarith⟩
      obtain rfl : u = 1 := by linarith
      exact .inl (by simp)
    refine .inr ⟨c / (b + c), ⟨by positivity, by rw [div_le_one hz]; linarith⟩, u,
      ⟨hu, by linarith⟩, ?_⟩
    have hτ' : (b + c) * (c / (b + c)) = c := by field_simp
    rw [hright, show 1 - u = b + c by linarith, smul_add, smul_smul, smul_smul, mul_sub, mul_one,
      hτ', add_sub_cancel_right]
    abel
  -- the other components avoid both triangles
  have hothers : ∀ i ≠ i₀, ∀ t, (Loops.ofPolygon v).curve i t ∉
      convexHull ℝ ({q₀, x, p} : Set E) ∪ convexHull ℝ ({q₁, x, p} : Set E) := by
    intro i hi t hmem
    set e : Fin k × ZMod m := (i, ((⌊t⌋ : ℤ) : ZMod m))
    have hval : ∀ τ, (Loops.ofPolygon v).curve i t =
        edgePoint (cyclicNext (Fin k) m) (U τ) e (Int.fract t) := fun τ => by
      rw [hother τ _ e (fun he => hi (congrArg Prod.fst he))
        (fun he => hi (congrArg Prod.fst he))]
      exact polyCurve_eq_edgePoint v i t
    have hI : Int.fract t ∈ Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩
    rcases hmem with hmem | hmem
    · obtain ⟨τ, hτ, e', u, hu, he, he', -⟩ := hT₀ _ hmem
      have := (hU τ hτ e' e u hu _ hI (he.trans (hval τ))).1
      rcases he' with ⟨rfl, -⟩ | rfl <;> exact hi (congrArg Prod.fst this).symm
    · rcases hT₁ _ hmem with he | ⟨τ, hτ, u, hu, he⟩
      · have h1 : edgePoint (cyclicNext (Fin k) m) (U 0) (i₀, a₀ + 1) 0 = q₁ := by
          rw [edgePoint_zero, hUne 0 _ (by simp [ha, hp1])]
        exact hi (congrArg Prod.fst (hU 0 ⟨le_rfl, zero_le_one⟩ _ e 0 ⟨le_rfl, zero_lt_one⟩ _ hI
          (h1.trans (he.symm.trans (hval 0)))).1).symm
      · exact hi (congrArg Prod.fst (hU τ hτ a e u hu _ hI (he.trans (hval τ))).1).symm
  -- the rest of the component
  set rest : List E := (List.range (m - 3)).map fun j : ℕ => v (i₀, a₀ + 2 + (j : ZMod m))
    with hrest
  set C : List E := q₁ :: (rest ++ [q₀]) with hC
  have hClen : C.length = m - 1 := by simp [hC, hrest]; omega
  have hcast : ((m - 1 : ℕ) : ZMod m) = -1 := by
    rw [Nat.cast_sub (by omega)]; simp
  have hCval : ∀ r : ℕ, r < m - 1 → C.getD r 0 = v (i₀, a₀ + 1 + r) := by
    intro r hr
    rcases Nat.eq_zero_or_pos r with rfl | hr0
    · simp [hC, q₁]
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hr0
    rw [hC, add_comm (1 : ℕ) j, List.getD_cons_succ]
    rcases lt_or_eq_of_le (show j + 1 ≤ m - 2 by omega) with hj | hj
    · rw [List.getD_append _ _ _ _ (by simp [hrest]; omega), hrest,
        List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range]
      congr 2
      push_cast
      ring
    · rw [List.getD_append_right _ _ _ _ (by simp [hrest]; omega)]
      simp only [hrest, List.length_map, List.length_range, show j - (m - 3) = 0 by omega,
        List.getD_cons_zero, q₀]
      congr 2
      rw [show ((j + 1 : ℕ) : ZMod m) = ((m - 1 : ℕ) : ZMod m) - 1 by
        rw [show m - 1 = j + 1 + 1 by omega]; push_cast; ring, hcast]
      ring
  have htail : ∀ q ∈ pathSet C, ∃ r : ℕ, ∃ t ∈ Ico (0 : ℝ) 1, r < m - 1 ∧
      (r = m - 2 → t = 0) ∧ ∀ τ, edgePoint (cyclicNext (Fin k) m) (U τ) (i₀, a₀ + 1 + r) t = q := by
    intro q hq
    obtain ⟨r, hr, hq⟩ := mem_pathSet C hq
    rw [hClen] at hr
    rw [hCval r (by omega), hCval (r + 1) (by omega)] at hq
    have hidx : ∀ r : ℕ, r < m - 1 → (i₀, a₀ + 1 + (r : ZMod m)) ≠ a := fun r hr he =>
      hnat (r + 1) (by omega) (by omega) (by
        have := congrArg Prod.snd he
        simp only [ha] at this
        push_cast
        linear_combination this)
    obtain ⟨u, t, hu, ht, hut, rfl⟩ := hq
    obtain rfl : u = 1 - t := by linarith
    rcases eq_or_lt_of_le (show t ≤ 1 by linarith) with rfl | ht1
    · refine ⟨r + 1, 0, ⟨le_rfl, zero_lt_one⟩, by omega, fun _ => rfl, fun τ => ?_⟩
      rw [edgePoint_zero, hUne τ _ (hidx (r + 1) (by omega))]
      simp
    · refine ⟨r, t, ⟨ht, ht1⟩, by omega, fun he => by omega, fun τ => ?_⟩
      have hn : cyclicNext (Fin k) m (i₀, a₀ + 1 + (r : ZMod m)) =
          (i₀, a₀ + 1 + ((r + 1 : ℕ) : ZMod m)) := by
        simp [cyclicNext]; ring
      rw [hother τ t _ (hidx r (by omega)) (hn ▸ hidx (r + 1) (by omega)), edgePoint, hn]
  have hrne : ∀ r : ℕ, r < m - 1 → (i₀, a₀ + 1 + (r : ZMod m)) ≠ a := fun r hr he =>
    hnat (r + 1) (by omega) (by omega) (by
      have := congrArg Prod.snd he
      simp only [ha] at this
      push_cast
      linear_combination this)
  have htail₀ : ∀ q ∈ pathSet C, q ∈ convexHull ℝ ({q₀, x, p} : Set E) → q = q₀ := by
    intro q hqC hqT
    obtain ⟨r, t, ht, hr, hlast, hval⟩ := htail q hqC
    obtain ⟨τ, hτ, e, u, hu, he, he', hq₀'⟩ := hT₀ q hqT
    obtain ⟨h₁, h₂⟩ := hU τ hτ _ _ t ht u hu ((hval τ).trans he.symm)
    rcases he' with ⟨rfl, -⟩ | rfl
    · exact absurd h₁ (hrne r hr)
    refine hq₀' rfl (h₂ ▸ hlast ?_)
    by_contra hne
    refine hnat (r + 2) (by omega) (by omega) ?_
    have := congrArg Prod.snd h₁
    push_cast
    linear_combination this
  have htail₁ : ∀ q ∈ pathSet C, q ∈ convexHull ℝ ({q₁, x, p} : Set E) → q = q₁ := by
    intro q hqC hqT
    obtain ⟨r, t, ht, hr, -, hval⟩ := htail q hqC
    rcases hT₁ q hqT with he | ⟨τ, hτ, u, hu, he⟩
    · exact he
    · exact absurd (hU τ hτ _ _ t ht u hu ((hval τ).trans he.symm)).1 (hrne r hr)
  -- the sweep
  have hsweep : IsSweep q₀ q₁ x p := by
    refine ⟨hpx.symm, fun τ hτ => ?_, fun τ hτ => ?_, fun τ hτ q h₀ h₁ => ?_⟩
    · have := (hU τ hτ).ne_next (i₀, a₀ - 1)
      rw [hUne τ _ (by simp [ha, hm1])] at this
      simpa [U, ha, cyclicNext, q₀] using this
    · have := (hU τ hτ).ne_next a
      rw [show cyclicNext (Fin k) m a = (i₀, a₀ + 1) from rfl,
        hUne τ (i₀, a₀ + 1) (by simp [ha, hp1])] at this
      simpa [U, q₁] using this.symm
    obtain ⟨u, t, hu, ht, hut, rfl⟩ := h₀
    obtain ⟨u', t', hu', ht', hut', he⟩ := h₁
    rcases eq_or_lt_of_le hu with rfl | hu0
    · simp [show t = 1 by linarith]
    rcases eq_or_lt_of_le hu' with rfl | hu0'
    · rw [← he]; simp [show t' = 1 by linarith]
    exfalso
    obtain rfl : u = 1 - t := by linarith
    have hleft' := hleft τ t
    rw [← he] at hleft'
    rcases eq_or_lt_of_le ht' with rfl | ht0
    · obtain rfl : u' = 1 := by linarith
      have h1 : edgePoint (cyclicNext (Fin k) m) (U τ) (i₀, a₀ + 1) 0 = q₁ := by
        rw [edgePoint_zero, hUne τ _ (by simp [ha, hp1])]
      have := congrArg Prod.snd (hU τ hτ _ _ t ⟨ht, by linarith⟩ 0 ⟨le_rfl, zero_lt_one⟩
        (hleft'.trans ((by simp : (1 : ℝ) • q₁ + (0 : ℝ) • _ = q₁).trans h1.symm))).1
      exact htwo (by linear_combination -this)
    · obtain rfl : u' = 1 - t' := by linarith
      refine hm1 (congrArg Prod.snd (hU τ hτ _ a t ⟨ht, by linarith⟩ (1 - t')
        ⟨hu', by linarith⟩ (hleft'.trans ?_)).1)
      rw [hright, sub_sub_cancel, add_comm]
  -- the two orders
  have hperm₀ : ∀ {T : Set E}, T ⊆ {q₀, x, p} → ∀ {q}, q ∈ convexHull ℝ T →
      q ∈ convexHull ℝ ({q₀, x, p} : Set E) := fun hT _ hq => convexHull_mono hT hq
  have hperm₁ : ∀ {T : Set E}, T ⊆ {q₁, x, p} → ∀ {q}, q ∈ convexHull ℝ T →
      q ∈ convexHull ℝ ({q₁, x, p} : Set E) := fun hT _ hq => convexHull_mono hT hq
  set P := Loops.ofPolygon v with hP
  set L₀ := q₀ :: x :: q₁ :: rest with hL₀
  set L₁ := q₀ :: p :: q₁ :: rest with hL₁
  have hmoves : Moves h s M (2 * G + 1) (7 ^ s.card + 7 ^ s.card) (listLoop P i₀ L₀)
      (listLoop P i₀ L₁) := by
    rcases hsweep.exists_order with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · have s₁ := moves_step hM2 hg hh P i₀ [q₀] rest (a := x) (b := q₁) (c := p) (f := q₀) rfl
        (h₁.imp_left fun hc => ⟨hc.1, fun i hi t hq => hothers i hi t (.inr (hperm₁
          (by simp [insert_subset_iff]) hq)), fun q hq hmem => hmem.elim
          (fun hm' => .inl (hc.2 q (by simpa [pathSet] using hm') hq))
          fun hm' => .inr (htail₁ q hm' (hperm₁ (by simp [insert_subset_iff]) hq))⟩)
      have s₂ := moves_step hM2 hg hh P i₀ [] (q₁ :: rest) (a := q₀) (b := p) (c := x) (f := q₀)
        rfl ?_
      · exact s₁.trans hh s₂.symm
      rcases h₂ with ⟨hi, hseg⟩ | hopen
      · refine .inl ⟨?_, fun i hi' t hq => hothers i hi' t (.inl (hperm₀
          (by simp [insert_subset_iff]) hq)), fun q hq hmem => ?_⟩
        · exact (independent_perm hi).1
        · simp only [List.nil_append, pathSet, empty_union, List.cons_append] at hmem
          rcases hmem with hm' | hm'
          · refine .inr (hseg q (segment_symm ℝ q₁ p ▸ hm') ?_)
            exact convexHull_mono (by simp [insert_subset_iff]) hq
          · exact .inl (htail₀ q hm' (hperm₀ (by simp [insert_subset_iff]) hq))
      · exact .inr (openSegment_symm ℝ p q₀ ▸ hopen)
    · have s₁ := moves_step hM2 hg hh P i₀ [] (q₁ :: rest) (a := q₀) (b := x) (c := p) (f := q₀)
        rfl ?_
      · have s₂ := moves_step hM2 hg hh P i₀ [q₀] rest (a := p) (b := q₁) (c := x) (f := q₀) rfl
          (h₂.imp_left fun hc => ⟨hc.1, fun i hi t hq => hothers i hi t (.inr (hperm₁
            (by simp [insert_subset_iff]) hq)), fun q hq hmem => hmem.elim
            (fun hm' => .inl (hc.2 q (by simpa [pathSet] using hm') hq))
            fun hm' => .inr (htail₁ q hm' (hperm₁ (by simp [insert_subset_iff]) hq))⟩)
        exact s₁.trans hh s₂.symm
      rcases h₁ with ⟨hi, hseg⟩ | hopen
      · refine .inl ⟨?_, fun i hi' t hq => hothers i hi' t (.inl (hperm₀
          (by simp) hq)), fun q hq hmem => ?_⟩
        · exact (independent_perm hi).1
        · simp only [List.nil_append, pathSet, empty_union, List.cons_append] at hmem
          rcases hmem with hm' | hm'
          · refine .inr (hseg q (segment_symm ℝ q₁ x ▸ hm') ?_)
            exact convexHull_mono (by simp [insert_subset_iff]) hq
          · exact .inl (htail₀ q hm' (hperm₀ (by simp) hq))
      · exact .inr (openSegment_symm ℝ x q₀ ▸ hopen)
  -- back to the numbering of the polygons
  have hCL : ∀ (z : E) (w' : Fin k × ZMod m → E), w' a = z → (∀ e ≠ a, w' e = v e) →
      ∀ r : ℕ, r < m → (q₀ :: z :: q₁ :: rest).getD r 0 = w' (i₀, a₀ - 1 + r) := by
    intro z w' hz hw r hr
    match r, hr with
    | 0, _ =>
      simp only [List.getD_cons_zero, Nat.cast_zero, add_zero]
      exact (hw _ (by simp [ha, hm1])).symm
    | 1, _ => simp [← hz, ha]
    | r + 2, hr =>
      have h1 := hCval r (by omega)
      rw [hC] at h1
      rw [show a₀ - 1 + ((r + 2 : ℕ) : ZMod m) = a₀ + 1 + (r : ZMod m) by push_cast; ring,
        hw _ (hrne r (by omega)), ← h1]
      rcases Nat.eq_zero_or_pos r with rfl | hr0
      · simp
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hr0
      rw [add_comm (1 : ℕ) j]
      simp only [List.getD_cons_succ]
      rw [List.getD_append _ _ _ _ (by simp [hrest]; omega)]
  have hlen : ∀ z : E, (q₀ :: z :: q₁ :: rest).length = m := fun z => by
    simp [hrest]; omega
  have r₀ : P.IsReparam (listLoop P i₀ L₀) :=
    isReparam_listLoop P v i₀ (hlen x) (a₀ - 1) (hCL x v rfl fun _ _ => rfl)
      fun i _ => ⟨rfl, fun _ => rfl⟩
  have r₁ : (Loops.ofPolygon (Function.update v a p)).IsReparam (listLoop P i₀ L₁) :=
    isReparam_listLoop P _ i₀ (hlen p) (a₀ - 1)
      (hCL p _ (Function.update_self ..) fun e he => Function.update_of_ne he _ _)
      fun i hi => ⟨rfl, fun j => by
        rw [Function.update_of_ne (by simp [ha, hi])]
        rfl⟩
  have hlen' : ∀ z : E, ∀ i, (listLoop P i₀ (q₀ :: z :: q₁ :: rest)).len i ≤ m + 1 ∧
      m ≤ (listLoop P i₀ (q₀ :: z :: q₁ :: rest)).len i + 1 := fun z i => by
    have hl : (listLoop P i₀ (q₀ :: z :: q₁ :: rest)).len i = m := by
      rcases ne_or_eq i i₀ with hi | rfl
      · simp [listLoop, hi, P, Loops.ofPolygon]
      · rw [listLoop_len P i (by simp), hlen z]
    omega
  have e₀ := Moves.of_isReparam (n := 1) hM2 (hg.mono (show G ≤ 2 * G + 1 by omega)) hh r₀
    (fun i => hlen' x i) le_rfl
  have e₁ := Moves.of_isReparam (n := 1) hM2 (hg.mono (show G ≤ 2 * G + 1 by omega)) hh r₁
    (fun i => hlen' p i) le_rfl
  exact ((e₀.trans hh hmoves).trans hh e₁.symm).mono (by omega)

private theorem add_eight_mul_seven_pow_le (N : ℕ) : (N + 8) * 7 ^ N ≤ 8 * 8 ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [pow_succ, pow_succ]
    calc (N + 1 + 8) * (7 ^ N * 7) = ((N + 9) * 7) * 7 ^ N := by ring
      _ ≤ ((N + 8) * 8) * 7 ^ N := Nat.mul_le_mul_right _ (by omega)
      _ = ((N + 8) * 7 ^ N) * 8 := by ring
      _ ≤ (8 * 8 ^ N) * 8 := Nat.mul_le_mul_right _ ih
      _ = 8 * (8 ^ N * 8) := by ring

/-- **The image of a slide.** Under a homeomorphism that is piecewise linear within `N`, the
images of the two polygons of a slide are polygons on `r * m` vertices for each large enough `r`
and are joined by few slides. -/
theorem exists_slides_map [NeZero m] {N : ℕ}
    {h : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3)}
    {v w : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)} (hm : 4 ≤ m) (hh : IsPLWithin N h)
    (hs : Slide (cyclicNext (Fin k) m) v w) (r : ℕ) [NeZero (r * m)]
    (hr : (k * m + 2) ^ 8 * 8 ^ (N + 2) ≤ r) :
    ∃ (v' w' : Fin k × ZMod (r * m) → EuclideanSpace ℝ (Fin 3)) (S : ℕ)
      (u : Fin (S + 1) → Fin k × ZMod (r * m) → EuclideanSpace ℝ (Fin 3)),
      S ≤ (r * (k * m) + N + 2) ^ 8 ∧ IsImage h v v' ∧ IsImage h w w' ∧ u 0 = v' ∧
      u (Fin.last S) = w' ∧
      ∀ i : Fin S, Slide (cyclicNext (Fin k) (r * m)) (u i.castSucc) (u i.succ) := by
  classical
  have hk : 1 ≤ k := by obtain ⟨⟨i, -⟩, -⟩ := hs; have := i.isLt; omega
  obtain ⟨s', hs', hg⟩ := hh.affine_on_regions
  have hemb : IsEmbedded (cyclicNext (Fin k) m) v := by
    obtain ⟨a, p, -, hemb⟩ := hs
    simpa using hemb 0 ⟨le_rfl, zero_le_one⟩
  set s := s'.image fun f => f.toAffineMap with hs_def
  have hcard : s.card ≤ N := Finset.card_image_le.trans hs'
  have haff : IsAffineOnRegions h s := by
    intro p q hpq t ht
    obtain ⟨g, hg⟩ := hg fun f => decide (0 ≤ f p ∧ 0 ≤ f q)
    have hmem : ∀ u ∈ Icc (0 : ℝ) 1, p + u • (q - p) ∈
        {y | ∀ f ∈ s', if decide (0 ≤ f p ∧ 0 ≤ f q) then 0 ≤ f y else f y ≤ 0} := by
      intro u hu f hf
      have hlin : f (p + u • (q - p)) = (1 - u) * f p + u * f q := by
        rw [show p + u • (q - p) = AffineMap.lineMap p q u by
          rw [AffineMap.lineMap_apply_module]; module]
        show f.toAffineMap (AffineMap.lineMap p q u) = _
        rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module]
        rfl
      by_cases hpos : 0 ≤ f p ∧ 0 ≤ f q
      · simp only [hpos, and_self, decide_true, if_true, hlin]
        exact add_nonneg (mul_nonneg (sub_nonneg.2 hu.2) hpos.1) (mul_nonneg hu.1 hpos.2)
      · simp only [hpos, decide_false, Bool.false_eq_true, if_false, hlin]
        rcases hpq _ (Finset.mem_image_of_mem _ hf) with hP | hP
        · exact absurd hP hpos
        · have h₁ : f p ≤ 0 := hP.1
          have h₂ : f q ≤ 0 := hP.2
          exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hu.2) h₁)
            (mul_nonpos_of_nonneg_of_nonpos hu.1 h₂)
    have h0 := hg (hmem 0 ⟨le_rfl, zero_le_one⟩)
    have h1 := hg (hmem 1 ⟨zero_le_one, le_rfl⟩)
    simp only [zero_smul, add_zero, one_smul, add_sub_cancel] at h0 h1
    rw [hg (hmem t ht), h0, h1, show p + t • (q - p) = AffineMap.lineMap p q t by
      rw [AffineMap.lineMap_apply_module]; module]
    show g.toAffineMap (AffineMap.lineMap p q t) = _
    rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module]
    show (1 - t) • g p + t • g q = _
    module
  have h8 : 1 ≤ 8 ^ N := Nat.one_le_pow _ _ (by norm_num)
  have hkm : 1 ≤ (k * m + 2) ^ 8 := Nat.one_le_pow _ _ (by omega)
  have hr' : 64 * 8 ^ N ≤ r :=
    le_trans (by rw [pow_add]; nlinarith) hr
  have hM : 8 * m * ((N + 8) * 7 ^ N) ≤ r * m := by
    calc 8 * m * ((N + 8) * 7 ^ N) ≤ 8 * m * (8 * 8 ^ N) :=
          Nat.mul_le_mul_left _ (add_eight_mul_seven_pow_le N)
      _ = 64 * 8 ^ N * m := by ring
      _ ≤ r * m := Nat.mul_le_mul_right _ hr'
  have h7 : 1 ≤ 7 ^ N := Nat.one_le_pow _ _ (by norm_num)
  have h7s : 7 ^ s.card ≤ 7 ^ N := Nat.pow_le_pow_right (by norm_num) hcard
  have hsize : (2 * m + (2 * 7 ^ s.card + 2)) * (s.card + 1) + 2 ≤ r * m := by
    refine le_trans ?_ hM
    calc (2 * m + (2 * 7 ^ s.card + 2)) * (s.card + 1) + 2
        ≤ (2 * m + (2 * 7 ^ N + 2)) * (N + 1) + 2 :=
          Nat.add_le_add_right (Nat.mul_le_mul (by omega) (by omega)) 2
      _ ≤ (4 * m * 7 ^ N) * (N + 1) + (4 * m * 7 ^ N) * 7 := by
          have : 2 * m + (2 * 7 ^ N + 2) ≤ 4 * m * 7 ^ N := by nlinarith
          exact Nat.add_le_add (Nat.mul_le_mul_right _ this) (by nlinarith)
      _ ≤ 8 * m * ((N + 8) * 7 ^ N) := by nlinarith [Nat.zero_le (m * 7 ^ N * N)]
  have hM2 : 2 ≤ r * m := le_trans (Nat.le_add_left 2 _) hsize
  have hM3 : 3 ≤ r * m := le_trans (le_trans (by norm_num) (Nat.mul_le_mul
    (show 8 * 1 ≤ 8 * m by omega) (show 1 * 1 ≤ (N + 8) * 7 ^ N from
      Nat.mul_le_mul (by omega) h7))) hM
  set G := (k * (r * m) + 2) ^ 4 with hG
  have hglue : CanGlue (r * m) G k (EuclideanSpace ℝ (Fin 3)) := fun w₀ hlt hw₀ u u' hu hu' =>
    exists_slides_of_isImage hlt (by omega) hw₀ hu hu'
  have hmv := moves_slide hm hM2 hglue haff hs
  have hlen : ∀ z : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3), ∀ i,
      (Loops.ofPolygon z).len i * (s.card + 1) ≤ r * m := fun z i => by
    show m * (s.card + 1) ≤ r * m
    exact le_trans (Nat.mul_le_mul_right _ (by omega)) (le_trans (Nat.le_add_right _ 2) hsize)
  obtain ⟨v', hv'⟩ := (Loops.ofPolygon v).exists_isImageUnder haff (hlen v)
  obtain ⟨w', hw'⟩ := (Loops.ofPolygon w).exists_isImageUnder haff (hlen w)
  obtain ⟨S, u, hS, h0, h1, hu⟩ := (hmv.2.2 ((isEmbedded_iff_simpleFamily v).1 hemb)
    (fun i => by show (m + m + _) * _ + 2 ≤ _; rwa [← two_mul]) v' w' hv' hw').exists_fin
  refine ⟨v', w', S, u, hS.trans ?_, hv', hw', h0, h1, hu⟩
  set X := r * (k * m) + N + 2 with hX
  have hrX : r ≤ X := by
    have : r * 1 ≤ r * (k * m) := Nat.mul_le_mul_left r (by nlinarith)
    omega
  have hn : 2 * 7 ^ s.card + 2 ≤ X := by
    have : 7 ^ N ≤ 8 ^ N := Nat.pow_le_pow_left (by norm_num) N
    omega
  have hG' : G ≤ X ^ 4 := Nat.pow_le_pow_left (by rw [← mul_left_comm r k m]; omega) 4
  have hX8 : 8 ≤ X ^ 3 := le_trans (by norm_num) (Nat.pow_le_pow_left (show 2 ≤ X by omega) 3)
  calc (2 * 7 ^ s.card + 2) * (2 * G + 1) ≤ X * (2 * X ^ 4 + X ^ 4) :=
        Nat.mul_le_mul hn (Nat.add_le_add (by omega) (Nat.one_le_pow _ _ (by omega)))
    _ = X ^ 5 * 3 := by ring
    _ ≤ X ^ 5 * X ^ 3 := Nat.mul_le_mul_left _ (by omega)
    _ = X ^ 8 := by ring

end LowDimensionalTopology.Tower
