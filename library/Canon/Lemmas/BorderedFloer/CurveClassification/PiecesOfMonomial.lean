/-
Glued pieces from a basis in which the handle is block monomial.
-/
import Canon.Lemmas.BorderedFloer.CurveClassification.Monomial
import Canon.Lemmas.BorderedFloer.CurveClassification.Pieces

/-!
# The pieces of a block monomial basis

When the handle carries each step to one step of the opposite side, the steps of the first two
sides are the pieces.  Their strands are the corners of the step; on the two other sides one
takes the images of these corners under the handle, and in this basis the matching becomes the
gluing of a type D structure on the strands.

## Main statements

* `BorderedFloer.CurveClassification.exists_gluedPieces`: the pieces, the structure on their
  strands and the change of basis.
-/

namespace BorderedFloer.CurveClassification

open Matrix

/-- The first two sides, where a handle piece has its `false` end. -/
def IsLowSide (z : Fin 4) : Prop :=
  z.val < 2

instance : DecidablePred IsLowSide := fun z => inferInstanceAs (Decidable (z.val < 2))

/-- A side with the given parity below two is determined by the parity. -/
theorem side_of_sideIdem (k : Fin 4) :
    (if sideIdem k = 0 then (0 : Fin 4) else 1) = (if IsLowSide k then k else k + 2) ∧
      (if sideIdem k = 0 then (2 : Fin 4) else 3) = (if IsLowSide k then k + 2 else k) := by
  fin_cases k <;> decide

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- A basis with block monomial handle gives glued pieces, a type D structure defined by them and
a change to corners of the strands carrying the matching to its matrix. -/
theorem exists_gluedPieces (F : Frame I) (κ : I → ℕ) (hκ : IsLabelling F κ)
    (B : (Matrix I I (ZMod 2))ˣ) (hB : IsSideDiagonal F B.val) (q : I → I)
    (hq : ∀ i j, κ i = κ j → κ (q i) = κ (q j)) (hqq : ∀ i, κ (q (q i)) = κ i)
    (hqs : ∀ i, F.side (q i) = F.side i + 2)
    (hR : ∀ i j, κ j ≠ κ (q i) → gluing F B i j = 0) :
    ∃ (P : GluedPieces) (N : TypeD P.Strand) (A : Matrix (Corner N) I (ZMod 2))
      (A' : Matrix I (Corner N) (ZMod 2)),
      P.IsDefined N ∧ P.ChangesSides ∧ A * A' = 1 ∧ A' * A = 1 ∧
      (∀ p i, p.side ≠ F.side i → A p i = 0) ∧ (∀ p i, p.side ≠ F.side i → A' i p = 0) ∧
      (∀ p i, (A * B.val) p.opp (F.handle i) = (A * B.val) p i) ∧
      cornerMatrix N N N.δ = A * matchingMatrix F * A' := by
  classical
  set R := gluing F B with hRdef
  have hRR : R * R = 1 := gluing_mul_self F B
  have hlow : ∀ z : Fin 4, IsLowSide (z + 2) ↔ ¬ IsLowSide z := by decide
  -- the pieces
  let Sset : Finset ℕ := (Finset.univ.filter fun i : I => IsLowSide (F.side i)).image κ
  have hmem : ∀ i, IsLowSide (F.side i) → κ i ∈ Sset := fun i hi =>
    Finset.mem_image_of_mem κ (by simp [hi])
  have hrep : ∀ h : Sset, ∃ i, IsLowSide (F.side i) ∧ κ i = h.1 := fun h => by
    obtain ⟨i, hi, e⟩ := Finset.mem_image.1 h.2
    exact ⟨i, (Finset.mem_filter.1 hi).2, e⟩
  choose rep hrep1 hrep2 using hrep
  let width : Sset → ℕ := fun h => Fintype.card {i : I // κ i = h.1}
  let enum : ∀ h, Fin (width h) ≃ {i : I // κ i = h.1} := fun h => (Fintype.equivFin _).symm
  have hwidth : ∀ h, 0 < width h := fun h => Fintype.card_pos_iff.2 ⟨⟨rep h, hrep2 h⟩⟩
  let endOf : I → Sset × Bool := fun i =>
    if h : IsLowSide (F.side i) then (⟨κ i, hmem i h⟩, false)
    else (⟨κ (q i), hmem _ (by rw [hqs, hlow]; exact h)⟩, true)
  let endRep : Sset × Bool → I := fun e => if e.2 then q (rep e.1) else rep e.1
  have hendOf : ∀ i j, κ i = κ j → endOf i = endOf j := by
    intro i j h
    have hs := hκ.side_eq i j h
    by_cases hi : IsLowSide (F.side i)
    · simp only [endOf, dif_pos hi, dif_pos (show IsLowSide (F.side j) from hs ▸ hi)]
      simp [h]
    · simp only [endOf, dif_neg hi, dif_neg (show ¬ IsLowSide (F.side j) from hs ▸ hi)]
      simp [hq i j h]
  have hendRep : ∀ i, κ (endRep (endOf i)) = κ i := by
    intro i
    by_cases hi : IsLowSide (F.side i)
    · simp [endRep, endOf, dif_pos hi, hrep2]
    · simp only [endRep, endOf, dif_neg hi, if_true]
      rw [hq _ (q i) (hrep2 _), hqq]
  have hend : ∀ e, endOf (endRep e) = e := by
    rintro ⟨h, b⟩
    cases b
    · simp only [endRep, endOf, Bool.false_eq_true, if_false, dif_pos (hrep1 h)]
      simp [hrep2]
    · have hn : ¬ IsLowSide (F.side (q (rep h))) := by rw [hqs, hlow]; exact not_not.2 (hrep1 h)
      simp only [endRep, endOf, if_true, dif_neg hn]
      simp [hqq, hrep2]
  let arc : Sset × Bool → Sset × Bool := fun e => endOf (F.partner (endRep e))
  have harc : ∀ e, arc (arc e) = e := fun e => by
    have := hκ.partner_eq _ _ (hendRep (F.partner (endRep e)))
    rw [F.partner_partner] at this
    exact (hendOf _ _ this).trans (hend e)
  let idem : Sset → ZMod 2 := fun h => sideIdem (F.side (rep h))
  let endSide : Sset × Bool → Fin 4 := fun e =>
    if idem e.1 = 0 then (if e.2 then 2 else 0) else (if e.2 then 3 else 1)
  have hendSide : ∀ e, endSide e = F.side (endRep e) := by
    rintro ⟨h, b⟩
    obtain ⟨h1, h2⟩ := side_of_sideIdem (F.side (rep h))
    rw [if_pos (hrep1 h)] at h1 h2
    cases b
    · simp only [endSide, endRep, idem, Bool.false_eq_true, if_false]
      exact h1
    · simp only [endSide, endRep, idem, if_true]
      rw [hqs]
      exact h2
  have hsideOf : ∀ i, endSide (endOf i) = F.side i := fun i => by
    rw [hendSide]; exact hκ.side_eq _ _ (hendRep i)
  have hidem : ∀ e, idem e.1 = sideIdem (endSide e) := by
    rintro ⟨h, b⟩
    rw [hendSide]
    cases b
    · rfl
    · exact (sideIdem_add_two _).symm.trans (congrArg sideIdem (hqs (rep h)).symm)
  -- the corners of the strands
  let Str := (h : Sset) × Fin (width h)
  let N₀ : TypeD Str := ⟨fun x => idem x.1, 0, fun x y => by simp, by simp⟩
  let mk : Str → Bool → Corner N₀ := fun x b => ⟨(x, endSide (x.1, b)), hidem (x.1, b)⟩
  let low : Corner N₀ → Prop := fun p => IsLowSide p.side
  let ind : Corner N₀ → I := fun p => (enum p.1.1.1 p.1.1.2).1
  let pEnd : Corner N₀ → Sset × Bool := fun p => (p.1.1.1, decide ¬ IsLowSide p.side)
  have hparity : ∀ (h : Sset) (k : Fin 4), idem h = sideIdem k →
      endSide (h, decide ¬ IsLowSide k) = k := by
    intro h k hk
    obtain ⟨h1, h2⟩ := side_of_sideIdem k
    simp only [endSide, hk]
    by_cases hk2 : IsLowSide k
    · rw [if_pos hk2] at h1
      simp only [hk2, not_true_eq_false, decide_false, Bool.false_eq_true, if_false]
      exact h1
    · rw [if_neg hk2] at h2
      simp only [hk2, not_false_eq_true, decide_true, if_true]
      exact h2
  have hmk : ∀ p : Corner N₀, mk p.1.1 (pEnd p).2 = p := fun p =>
    Subtype.ext (Prod.ext rfl (hparity p.1.1.1 p.1.2 p.2))
  have hendlow : ∀ (h : Sset) (b : Bool), IsLowSide (endSide (h, b)) ↔ b = false := by
    intro h b
    cases b <;> simp only [endSide] <;> split_ifs <;> simp_all [IsLowSide]
  have hind : ∀ p : Corner N₀, κ (ind p) = p.1.1.1.1 := fun p => (enum _ _).2
  have hindlow : ∀ p : Corner N₀, IsLowSide (F.side (ind p)) := fun p => by
    rw [hκ.side_eq _ (rep p.1.1.1) ((hind p).trans (hrep2 _).symm)]
    exact hrep1 _
  let Am : Matrix (Corner N₀) I (ZMod 2) := Matrix.of fun p l =>
    if low p then (if l = ind p then 1 else 0) else R (ind p) l
  let A'm : Matrix I (Corner N₀) (ZMod 2) := Matrix.of fun l p =>
    if low p then (if l = ind p then 1 else 0) else
      if IsLowSide (F.side l) then 0 else R l (ind p)
  have hindinj : ∀ p p' : Corner N₀, p.1.1 = p'.1.1 ∨ ind p ≠ ind p' := by
    intro p p'
    by_cases h : ind p = ind p'
    · left
      have e : p.1.1.1 = p'.1.1.1 := Subtype.ext ((hind p).symm.trans ((congrArg κ h).trans (hind p')))
      obtain ⟨⟨⟨h₁, r₁⟩, k₁⟩, _⟩ := p
      obtain ⟨⟨⟨h₂, r₂⟩, k₂⟩, _⟩ := p'
      simp only at e
      subst e
      have : enum h₁ r₁ = enum h₁ r₂ := Subtype.ext h
      simp [(enum h₁).injective this]
    · exact Or.inr h
  have hsame : ∀ p p' : Corner N₀, p.1.1 = p'.1.1 → (low p ↔ low p') → p = p' := by
    intro p p' h h'
    rw [← hmk p, ← hmk p', h]
    simp only [pEnd]
    congr 1
    simpa [low] using h'
  have hmkind : ∀ i, IsLowSide (F.side i) → ∃ x : Str, ∀ b, ind (mk x b) = i := fun i hi =>
    ⟨⟨⟨κ i, hmem i hi⟩, (enum ⟨κ i, hmem i hi⟩).symm ⟨i, rfl⟩⟩, fun b => by simp [ind, mk]⟩
  have hmklow : ∀ x b, low (mk x b) ↔ b = false := fun x b => hendlow x.1 b
  have hA'A : A'm * Am = 1 := by
    ext l m
    rw [Matrix.mul_apply]
    by_cases hl : IsLowSide (F.side l)
    · obtain ⟨x, hx⟩ := hmkind l hl
      rw [Finset.sum_eq_single (mk x false)]
      · simp [A'm, Am, (hmklow x false).2 rfl, hx, Matrix.one_apply, eq_comm]
      · intro p _ hp
        by_cases hpl : low p
        · have : ind p ≠ l := fun e => by
            rcases hindinj p (mk x false) with h' | h'
            · exact hp (hsame _ _ h' ⟨fun _ => (hmklow x false).2 rfl, fun _ => hpl⟩)
            · exact h' (e.trans (hx false).symm)
          simp [A'm, hpl, Ne.symm this]
        · simp [A'm, hpl, hl]
      · simp
    · have hstep : ∀ p : Corner N₀,
          A'm l p * Am p m = if low p then 0 else R l (ind p) * R (ind p) m := by
        intro p
        by_cases hpl : low p
        · have : l ≠ ind p := fun e => hl (e ▸ hindlow p)
          simp [A'm, hpl, this]
        · simp [A'm, Am, hpl, hl]
      simp only [hstep]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ low, Finset.sum_eq_zero (s :=
          Finset.univ.filter low) (fun p hp => if_pos (Finset.mem_filter.1 hp).2), zero_add]
      have : ∑ p ∈ Finset.univ.filter (fun p => ¬ low p),
          (if low p then 0 else R l (ind p) * R (ind p) m) =
          ∑ i ∈ Finset.univ.filter (fun i => IsLowSide (F.side i)), R l i * R i m := by
        refine Finset.sum_bij (fun p _ => ind p) (fun p _ => by simp [hindlow p]) ?_ ?_ ?_
        · intro p hp p' hp' e
          rcases hindinj p p' with h' | h'
          · exact hsame _ _ h' (by simp [(Finset.mem_filter.1 hp).2, (Finset.mem_filter.1 hp').2])
          · exact absurd e h'
        · intro i hi
          obtain ⟨x, hx⟩ := hmkind i (Finset.mem_filter.1 hi).2
          exact ⟨mk x true, by simp [hmklow], hx true⟩
        · intro p hp
          rw [if_neg (Finset.mem_filter.1 hp).2]
      rw [this, ← congrFun (congrFun hRR l) m, Matrix.mul_apply, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs with hi
      · rfl
      · rw [hRdef, gluing_eq_zero F hB (fun e => hi (by rw [e, hlow]; exact hl)), zero_mul]
  have hAA' : Am * A'm = 1 := by
    ext p p'
    rw [Matrix.mul_apply]
    by_cases hp : low p
    · rw [Finset.sum_eq_single (ind p)]
      · by_cases hp' : low p'
        · rcases hindinj p p' with h | h
          · obtain rfl := hsame p p' h (by simp [hp, hp'])
            simp [Am, A'm, hp]
          · have : p ≠ p' := fun e => h (e ▸ rfl)
            simp [Am, A'm, hp, hp', h, Matrix.one_apply_ne this]
        · have : p ≠ p' := fun e => hp' (e ▸ hp)
          simp [Am, A'm, hp, hp', hindlow p, Matrix.one_apply_ne this]
      · intro l _ hl
        simp [Am, hp, hl]
      · simp
    · by_cases hp' : low p'
      · have hne : p ≠ p' := fun e => hp (e ▸ hp')
        rw [Matrix.one_apply_ne hne, Finset.sum_eq_single (ind p')]
        · have : R (ind p) (ind p') = 0 := gluing_eq_zero F hB fun e => by
            have h1 := hindlow p'
            rw [e, hlow] at h1
            exact h1 (hindlow p)
          simp [Am, A'm, hp, hp', this]
        · intro l _ hl
          simp [A'm, hp', hl]
        · simp
      · have h1 : (1 : Matrix _ _ (ZMod 2)) p p' = (1 : Matrix I I (ZMod 2)) (ind p) (ind p') := by
          rcases hindinj p p' with h | h
          · obtain rfl := hsame p p' h (by simp [hp, hp'])
            simp
          · rw [Matrix.one_apply_ne h, Matrix.one_apply_ne fun e => h (congrArg ind e)]
        rw [h1, ← hRR, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp only [Am, A'm, Matrix.of_apply, if_neg hp, if_neg hp']
        split_ifs with hl
        · rw [hRdef, gluing_eq_zero F hB (i := ind p) (j := l) (fun e => by
            rw [e, hlow] at hl; exact hl (hindlow p)), zero_mul]
          simp
        · rfl
  have hpEnd : ∀ p : Corner N₀, endSide (pEnd p) = p.side := fun p =>
    hparity p.1.1.1 p.1.2 p.2
  have hlab : ∀ (p : Corner N₀) i, Am p i ≠ 0 → endOf i = pEnd p := by
    intro p i h
    by_cases hp : low p
    · have e : i = ind p := by
        by_contra e
        exact h (by simp [Am, hp, e])
      subst e
      have := hind p
      simp only [endOf, dif_pos (hindlow p), pEnd]
      exact Prod.ext (Subtype.ext this) (by simp [show IsLowSide p.side from hp])
    · have hk : κ i = κ (q (ind p)) := by
        by_contra e
        exact h (by simp [Am, hp, hR _ _ e])
      rw [hendOf i (q (rep p.1.1.1)) (hk.trans (hq _ _ ((hind p).trans (hrep2 _).symm)))]
      have e : q (rep p.1.1.1) = endRep (pEnd p) := by
        simp [endRep, pEnd, show ¬ IsLowSide p.side from hp]
      rw [e, hend]
  have hlab' : ∀ (p : Corner N₀) i, A'm i p ≠ 0 → endOf i = pEnd p := by
    intro p i h
    by_cases hp : low p
    · refine hlab p i ?_
      simpa [Am, A'm, hp] using h
    · by_cases hi : IsLowSide (F.side i)
      · exact absurd (by simp [A'm, hp, hi]) h
      · have hk : κ (ind p) = κ (q i) := by
          by_contra e
          exact h (by simp [A'm, hp, hi, hR _ _ e])
        simp only [endOf, dif_neg hi, pEnd]
        exact Prod.ext (Subtype.ext (hk.symm.trans (hind p))) (by simp [show ¬ IsLowSide p.side from hp])
  have hAside : ∀ (p : Corner N₀) i, p.side ≠ F.side i → Am p i = 0 := fun p i h => by
    by_contra e
    exact h (by rw [← hpEnd, ← hlab p i e, hsideOf])
  have hA'side : ∀ (p : Corner N₀) i, p.side ≠ F.side i → A'm i p = 0 := fun p i h => by
    by_contra e
    exact h (by rw [← hpEnd, ← hlab' p i e, hsideOf])
  -- the gluing
  let Pπ : Matrix I I (ZMod 2) := Matrix.of fun i j => if j = F.partner i then 1 else 0
  have hPπ : Pπ * Pπ = 1 := by
    ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single (F.partner i)]
    · simp [Pπ, F.partner_partner, Matrix.one_apply, eq_comm]
    · intro l _ hl; simp [Pπ, hl]
    · simp
  let W : Matrix (Corner N₀) (Corner N₀) (ZMod 2) := Am * Pπ * A'm
  have hWW : W * W = 1 := by
    calc W * W = Am * Pπ * (A'm * Am) * (Pπ * A'm) := by simp only [W, Matrix.mul_assoc]
      _ = Am * (Pπ * Pπ) * A'm := by rw [hA'A, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hPπ, Matrix.mul_one, hAA']
  have hWsum : ∀ p p', W p p' = ∑ i, Am p i * A'm (F.partner i) p' := by
    intro p p'
    simp only [W, Matrix.mul_assoc]
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_apply, Finset.sum_eq_single (F.partner i)]
    · simp [Pπ]
    · intro l _ hl; simp [Pπ, hl]
    · simp
  have hWarc : ∀ p p', W p p' ≠ 0 → pEnd p' = arc (pEnd p) := by
    intro p p' h
    rw [hWsum] at h
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have h1 := hlab p i (left_ne_zero_of_mul hi)
    have h2 := hlab' p' (F.partner i) (right_ne_zero_of_mul hi)
    rw [← h2, ← h1]
    exact hendOf _ _ (hκ.partner_eq _ _ (hendRep i).symm)
  have hmkEnd : ∀ x b, pEnd (mk x b) = (x.1, b) := fun x b => by
    refine Prod.ext rfl ?_
    simp only [pEnd]
    have := hmklow x b
    simp only [low] at this
    cases b <;> simp [this]
  let P : GluedPieces :=
    { Piece := Sset
      idem := idem
      width := width
      width_pos := hwidth
      arc := arc
      arc_arc := harc
      glue := fun e => Matrix.of fun r s =>
        W (mk ⟨e.1, r⟩ e.2) (mk ⟨(arc e).1, s⟩ (arc e).2)
      glue_mul_glue := by
        intro e r s
        have hcast : ∀ (e' : Sset × Bool) (he : e' = e),
            (mk ⟨e'.1, Fin.cast (by rw [he]) s⟩ e'.2 : Corner N₀) = mk ⟨e.1, s⟩ e.2 := by
          rintro _ rfl; rfl
        simp only [Matrix.of_apply]
        rw [Finset.sum_congr rfl fun l _ => by rw [hcast _ (harc e)]]
        trans (W * W) (mk ⟨e.1, r⟩ e.2) (mk ⟨e.1, s⟩ e.2)
        · rw [Matrix.mul_apply]
          symm
          rw [← Finset.sum_subset (Finset.subset_univ
            (Finset.univ.image fun l : Fin (width (arc e).1) => mk ⟨(arc e).1, l⟩ (arc e).2))]
          · rw [Finset.sum_image]
            intro l _ l' _ hll
            have := congrArg (fun p : Corner N₀ => p.1.1) hll
            exact eq_of_heq (Sigma.mk.inj_iff.1 this).2
          · intro p _ hp
            by_contra hne
            have h1 := hWarc _ _ (left_ne_zero_of_mul hne)
            rw [hmkEnd] at h1
            refine hp (Finset.mem_image.2 ?_)
            obtain ⟨⟨⟨h', l⟩, k⟩, hk⟩ := p
            have h2 : h' = (arc e).1 := congrArg Prod.fst h1
            subst h2
            refine ⟨l, Finset.mem_univ _, ?_⟩
            rw [← hmk ⟨(⟨(arc e).1, l⟩, k), hk⟩]
            exact congrArg (mk ⟨(arc e).1, l⟩) (congrArg Prod.snd h1).symm
        · rw [hWW]
          by_cases hrs : r = s
          · subst hrs
            rw [Matrix.one_apply_eq, Matrix.one_apply_eq]
          · rw [Matrix.one_apply_ne hrs, Matrix.one_apply_ne]
            intro h
            exact hrs (eq_of_heq (Sigma.mk.inj_iff.1 (congrArg (fun p : Corner N₀ => p.1.1) h)).2) }
  have hchanges : P.ChangesSides := fun e => by
    show endSide (arc e) ≠ endSide e
    rw [hsideOf, hendSide]
    exact F.side_partner _
  let D : Matrix (Corner N₀) (Corner N₀) (ZMod 2) := Am * matchingMatrix F * A'm
  have hD : ∀ p p', D p p' = if p.side < p'.side then W p p' else 0 := by
    intro p p'
    rw [hWsum]
    simp only [D, Matrix.mul_assoc]
    rw [Matrix.mul_apply]
    have e : ∀ i, Am p i * (matchingMatrix F * A'm) i p' =
        if p.side < p'.side then Am p i * A'm (F.partner i) p' else 0 := by
      intro i
      rw [Matrix.mul_apply, Finset.sum_eq_single (F.partner i)]
      · simp only [matchingMatrix]
        by_cases h1 : p.side = F.side i
        · by_cases h2 : p'.side = F.side (F.partner i)
          · simp only [← h1, ← h2, true_and]
            split_ifs <;> simp
          · simp [hA'side p' _ h2]
        · simp [hAside p i h1]
      · intro l _ hl; simp [matchingMatrix, hl]
      · simp
    simp only [e]
    by_cases h : p.side < p'.side <;> simp [h]
  have hDalg : IsAlgebraValued (N := N₀) (N' := N₀) D := by
    refine ⟨fun p p' h => by rw [hD, if_neg h.not_gt], fun p p' h => ?_⟩
    rw [hD, hD, if_neg (by rw [Corner.side_opp, Corner.side_opp, h]; exact lt_irrefl _),
      if_neg (by rw [h]; exact lt_irrefl _)]
  have hMM : matchingMatrix F * matchingMatrix F = 0 := by
    ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_zero]
    · rfl
    intro l _
    simp only [matchingMatrix]
    split_ifs with h1 h2
    · obtain ⟨rfl, h1⟩ := h1
      obtain ⟨rfl, h2⟩ := h2
      rw [F.partner_partner] at h2
      exact absurd h2 h1.not_gt
    all_goals simp
  let N : TypeD Str :=
    { idem := fun x => idem x.1
      δ := ofCornerMatrix hDalg
      idem_mul_δ_mul_idem := isCompatible_ofCornerMatrix hDalg
      δ_mul_δ := by
        have hc := isCompatible_ofCornerMatrix hDalg
        refine eq_of_cornerMatrix_eq (N := N₀) (N' := N₀) (isCompatible_mul hc hc)
          (fun x y => by simp) ?_
        rw [cornerMatrix_mul hc, cornerMatrix_ofCornerMatrix]
        show D * D = 0
        calc D * D = Am * matchingMatrix F * (A'm * Am) * (matchingMatrix F * A'm) := by
              simp only [D, Matrix.mul_assoc]
          _ = Am * (matchingMatrix F * matchingMatrix F) * A'm := by
              rw [hA'A, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = 0 := by rw [hMM]; simp }
  refine ⟨P, N, Am, A'm, ⟨fun x => rfl, fun x b y b' => ?_⟩, hchanges, hAA', hA'A, hAside, hA'side,
    fun p i => ?_, cornerMatrix_ofCornerMatrix hDalg⟩
  · have : (N.δ x y).1 (P.side (x.1, b)) (P.side (y.1, b')) = D (mk x b) (mk y b') :=
      congrFun (congrFun (cornerMatrix_ofCornerMatrix hDalg) (mk x b)) (mk y b')
    rw [this, hD]
    simp only [GluedPieces.entry]
    by_cases hlt : (mk x b).side < (mk y b').side
    · rw [if_pos hlt]
      by_cases ha : P.arc (x.1, b) = (y.1, b')
      · rw [dif_pos ⟨ha, hlt⟩]
        obtain ⟨h', r'⟩ := y
        obtain ⟨hy1, hy2⟩ := Prod.mk.inj ha
        subst hy1 hy2
        rfl
      · rw [dif_neg fun h => ha h.1]
        by_contra h
        have := hWarc _ _ h
        rw [hmkEnd, hmkEnd] at this
        exact ha this.symm
    · rw [if_neg hlt, dif_neg fun h => hlt h.2]
  · -- the handle
    set Tau := F.handle.permMatrix (ZMod 2) with hTau
    have hlp : ∀ p : Corner N₀, low p → (Am * B.val * Tau) p = (Am * B.val) p.opp := by
      intro p hp
      have hop : ¬ low p.opp := by
        show ¬ IsLowSide (p.opp.side)
        rw [Corner.side_opp, hlow]
        exact not_not.2 hp
      have e1 : Am p.opp = R (ind p) := funext fun l => by
        show (if low p.opp then _ else _) = _
        rw [if_neg hop]
        rfl
      have e2 : Am p = Pi.single (ind p) 1 := funext fun l => by
        show (if low p then _ else _) = _
        rw [if_pos hp]
        simp [Pi.single_apply]
      have h1 : B.val * Tau = R * B.val := by simp [hRdef, gluing, hTau, Matrix.mul_assoc]
      calc (Am * B.val * Tau) p = (B.val * Tau) (ind p) := by
            rw [Matrix.mul_assoc, Matrix.mul_apply_eq_vecMul, e2, Matrix.single_one_vecMul]
            rfl
        _ = (Am * B.val) p.opp := by
            rw [h1, Matrix.mul_apply_eq_vecMul, Matrix.mul_apply_eq_vecMul, e1]
    have happ : ∀ (X : Matrix (Corner N₀) I (ZMod 2)) p' l, (X * Tau) p' l = X p' (F.handle l) := by
      intro X p' l
      simp only [hTau, Equiv.Perm.permMatrix, PEquiv.mul_toMatrix_toPEquiv, Matrix.submatrix_apply, id]
      congr 1
      rw [Equiv.symm_apply_eq, F.handle_handle]
    show (Am * B.val) p.opp (F.handle i) = (Am * B.val) p i
    by_cases hp : low p
    · exact (congrFun (hlp p hp) (F.handle i)).symm.trans
        ((happ _ _ _).trans (by rw [F.handle_handle]))
    · have hop : low p.opp := by
        show IsLowSide (p.opp.side)
        rw [Corner.side_opp, hlow]
        exact hp
      have := congrFun (hlp p.opp hop) i
      rw [happ] at this
      exact this.trans (congrArg (fun r => (Am * B.val) r i) (Corner.opp_opp (N := N₀) p))

end BorderedFloer.CurveClassification
