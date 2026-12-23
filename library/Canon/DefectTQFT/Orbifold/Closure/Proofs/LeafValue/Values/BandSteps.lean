/-
The steps with a coupon as morphisms of pieces.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Values.BandCuts
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Values.Picture

/-!
# Steps with a coupon

A band of one line with a coupon, with no turn or with two, is the coupon, or the coupon turned
right or left, between the other letters in every piece over it, at some levels where nothing
happens.

## Main results

* `FurtherProofs.Orbifold.IsBandStep.exists_plain`, `exists_turnRight`, `exists_turnLeft`: the
  three values.
-/

open CategoryTheory MonoidalCategory Set Autonomous RibbonGraphB RibbonGraphB.Diagram
open DefectTQFT FieldTheoryResults.Orbifold
open DefectTQFT.FrobeniusNetwork (IsPiece stretchLevel stretchLevel_strictMono stretchLevel_left
  stretchLevel_right)
open TangleB.RibbonCat (signedObj)
open FieldTheoryResults.Orbifold.CrossingBand (TurnPart)

universe v u

noncomputable section

namespace FurtherProofs.Orbifold

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  [BraidedCategory V] [Preadditive V] [MonoidalPreadditive V] {θ : 𝟭 V ≅ 𝟭 V}
  {hθ : TensorCat.IsRibbon θ} {A B : Boundary V} {E : Diagram A B} {a b p q : ℝ}
  {W : Finset (ℝ × ℝ)} {L : Set ℝ} {Lc Rc : List (V × Bool)} {T : V} {g : T ⊗ T ⟶ T ⊗ T}
  {bent : Bool × Bool → Bool}

omit [BraidedCategory V] [Preadditive V] [MonoidalPreadditive V] in
/-- **The middle of a band in a piece**, its legs inside the slab. -/
theorem exists_middleBand (hF : IsFrontSlab E a b W) (S : CrossingBand E p q bent) {p' q' : ℝ}
    (ha : a ≤ p) (hb : q ≤ b) (hp : p < p') (hp' : p' < S.below) (hq' : S.above < q')
    (hq : q' < q) (hturn : ∀ k, bent k = true → (E.strand (S.ribbon k) (S.turn k)).2.2 ∈ Ioo p' q')
    {X Y : Boundary V} {P : Diagram X Y} (h : IsPiece P E a b)
    (hann : ∀ r, P.graph.annular r = false) (hdir : ∀ r, P.graph.dir r = true) :
    ∃ S' : CrossingBand P (stretchLevel a b p') (stretchLevel a b q') bent,
      S'.below = stretchLevel a b S.below ∧ S'.above = stretchLevel a b S.above ∧
      (∀ k, S'.colour k = S.colour k) ∧ S'.leftWord = S.leftWord ∧ S'.rightWord = S.rightWord ∧
      Arrow.mk (P.colouring.coupon S'.coupon) = Arrow.mk (E.colouring.coupon S.coupon) := by
  obtain ⟨S₁, hb₁, ha₁, hr₁, hc₁, hl₁, hR₁, hin⟩ := exists_narrowBand S hp hp' hq' hq hturn
  have h00 : ((0 : ℝ), (0 : ℝ)) ∈ unitSquare := by constructor <;> simp
  obtain ⟨S₂, h₁, h₂, h₃, h₄, h₅, h₆⟩ := exists_pieceBand h hann hdir S₁
    (ha.trans_lt hp) (hq.trans_le hb)
    (fun k s hs => Icc_subset_Icc ha hb (hin k s hs))
    (hF.upright S₁.coupon ⟨_, h00, by
      obtain ⟨h₀, h₁⟩ := S₁.plaque_mem _ h00
      rw [hb₁] at h₀
      rw [ha₁] at h₁
      constructor <;> linarith⟩)
  refine ⟨S₂, hb₁ ▸ h₁, ha₁ ▸ h₂, fun k => (h₃ k).trans ?_, h₄.trans ?_, h₅.trans ?_,
    h₆.trans ?_⟩
  · simp [CrossingBand.colour, hr₁]
  · simp [CrossingBand.leftWord, hl₁]
  · simp [CrossingBand.rightWord, hR₁]
  · rw [hc₁]

/-- A value on a band read with other names of the spectators. -/
theorem hasSlabMorphism_blockOp {X Y : Boundary V} {P : Diagram X Y} {W' : Finset (ℝ × ℝ)}
    {z z' : ℝ} {l l' r r' : List (V × Bool)} {x y x' y' : V × Bool}
    {f : signedObj x ⊗ signedObj y ⟶ signedObj x' ⊗ signedObj y'}
    (hl : l = l') (hr : r = r')
    (h : HasSlabMorphism hθ P W' L z z' (l ++ ([x, y] ++ r)) (l ++ ([x', y'] ++ r))
      (blockOp signedObj l (pairOp signedObj f) r)) :
    HasSlabMorphism hθ P W' L z z' (l' ++ ([x, y] ++ r')) (l' ++ ([x', y'] ++ r'))
      (blockOp signedObj l' (pairOp signedObj f) r') := by
  subst hl hr
  exact h

/-- Levels in a slab are in the piece. -/
theorem stretch_image_subset (hab : a < b) (hL : L ⊆ Ioo a b) :
    stretchLevel a b '' L ⊆ Ioo 0 1 := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨(stretchLevel_left (a := a) (b := b)) ▸ stretchLevel_strictMono hab (hL hx).1,
    (stretchLevel_right hab) ▸ stretchLevel_strictMono hab (hL hx).2⟩

/-- **A step without turn is its coupon.** -/
theorem IsBandStep.exists_plain (hF : IsFrontSlab E a b W)
    (h : IsBandStep E W p q (fun _ => false) T Lc Rc g) (ha : a ≤ p) (hb : q ≤ b) :
    ∃ M, IsQuietSet E W p q M ∧ ∀ L, M ⊆ L → L ⊆ Ioo a b → p ∈ insert a L → q ∈ insert b L →
      HasPieceMorphism hθ E a b W L p q (Lc ++ ([(T, true), (T, true)] ++ Rc))
        (Lc ++ ([(T, true), (T, true)] ++ Rc))
        (blockOp signedObj Lc (pairOp signedObj (x := (T, true)) (y := (T, true))
          (x' := (T, true)) (y' := (T, true)) g) Rc) := by
  obtain ⟨S, hW, hcol, hlw, hrw, hg⟩ := h
  have hext : ∀ k : Bool × Bool, if k.1 then
      (S.plainGerm.branch k).bottom ∈ Ioo S.below S.above ∧ q < (S.plainGerm.branch k).top
      else (S.plainGerm.branch k).bottom < p ∧
        (S.plainGerm.branch k).top ∈ Ioo S.below S.above := fun k => by
    have h := S.plain_extent k
    have hs := S.start_mem k
    obtain ⟨t, d⟩ := k
    cases t <;> simp [level] at h hs ⊢ <;> refine ⟨?_, ?_⟩ <;>
      first | exact h.1 | exact h.2 | exact h.1 ▸ hs | exact h.2 ▸ hs
  have hlu := S.lo_lt_below
  have hua := S.above_lt_up
  have hba := S.below_lt_above
  refine exists_quietSet_band S S.plainGerm [(false, false), (false, true)]
    [(true, false), (true, true)] ha hb hW (fun k => ?_) (fun y hy hy' _ => ?_)
    (fun y hy hy' _ => ?_) ?_ ?_ fun p' q' L hp hp' hq' hq hturn hL m₀ m₁ m₂ m₃ => ?_
  · have := hext k
    obtain ⟨t, d⟩ := k
    cases t <;> simp at this <;> constructor <;> linarith [this.1, this.2]
  · refine ⟨⟨hy, by linarith⟩, fun k hk => Branch.crosses_of_mem _ ?_, fun k hk hm => ?_, ?_⟩
    · have := hext k
      obtain ⟨t, d⟩ := k
      cases t <;> simp at hk this
      constructor <;> linarith [this.1, this.2]
    · have := hext k
      obtain ⟨t, d⟩ := k
      cases t <;> cases d <;> simp at hk this <;> linarith [this.1, this.2, hm.1, hm.2]
    · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq,
        List.Pairwise.nil, and_true, false_imp_iff, implies_true]
      exact S.leftOn_opposite (k := (false, false)) (k' := (false, true)) rfl rfl rfl subset_rfl
        rfl subset_rfl ⟨hy, by linarith⟩
  · refine ⟨⟨by linarith, hy'⟩, fun k hk => Branch.crosses_of_mem _ ?_, fun k hk hm => ?_, ?_⟩
    · have := hext k
      obtain ⟨t, d⟩ := k
      cases t <;> simp at hk this
      constructor <;> linarith [this.1, this.2]
    · have := hext k
      obtain ⟨t, d⟩ := k
      cases t <;> cases d <;> simp at hk this <;> linarith [this.1, this.2, hm.1, hm.2]
    · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq,
        List.Pairwise.nil, and_true, false_imp_iff, implies_true]
      exact S.leftOn_opposite (k := (true, false)) (k' := (true, true)) rfl rfl rfl subset_rfl
        rfl subset_rfl ⟨by linarith, hy'⟩
  · rw [← hlw, ← hrw]
    simp [Germ.letter, CrossingBand.plainGerm, CrossingBand.straightBranch_letter, hcol,
      Germ.leftWord, Germ.rightWord, CrossingBand.leftWord, CrossingBand.rightWord]
  · rw [← hlw, ← hrw]
    simp [Germ.letter, CrossingBand.plainGerm, CrossingBand.straightBranch_letter, hcol,
      Germ.leftWord, Germ.rightWord, CrossingBand.leftWord, CrossingBand.rightWord]
  · intro X Y P h hann hdir
    obtain ⟨S', hb', ha', hcol', hl', hr', hc'⟩ :=
      exists_middleBand hF S ha hb hp hp' hq' hq hturn h hann hdir
    exact hasSlabMorphism_blockOp (hl'.trans hlw) (hr'.trans hrw)
      (S'.exists_plain_line (hθ := hθ) (fun k => (hcol' k).trans (hcol k))
        (stretch_window_notMem (by linarith)
          (fun x hx => hW x ⟨by linarith [hx.1], by linarith [hx.2]⟩)) g (hg.trans hc'.symm))

/-- **A step turning up on the right is its coupon turned right.** -/
theorem IsBandStep.exists_turnRight (hF : IsFrontSlab E a b W)
    (h : IsBandStep E W p q (turnBent true) T Lc Rc g) (ha : a ≤ p) (hb : q ≤ b) :
    ∃ M, IsQuietSet E W p q M ∧ ∀ L, M ⊆ L → L ⊆ Ioo a b → p ∈ insert a L → q ∈ insert b L →
      HasPieceMorphism hθ E a b W L p q (Lc ++ ([(T, false), (T, true)] ++ Rc))
        (Lc ++ ([(T, true), (T, false)] ++ Rc))
        (blockOp signedObj Lc (pairOp signedObj (x := (T, false)) (y := (T, true))
          (x' := (T, true)) (y' := (T, false)) (rightTurn θ T g)) Rc) := by
  obtain ⟨S, hW, hcol, hlw, hrw, hg⟩ := h
  have l₀ := S.turnLevel_mem true
  have l₁ := S.turnLevel_mem false
  simp at l₀ l₁
  obtain ⟨l₀, l₂⟩ := l₀
  obtain ⟨l₃, l₄⟩ := l₁
  have l₅ := S.below_lt_above
  have l₆ := S.lo_lt_below
  have l₇ := S.above_lt_up
  have hF₁ := S.straight_extent false
  have hF₂ := S.inner_extent false
  have hF₃ := S.outer_extent false
  have hT₁ := S.straight_extent true
  have hT₂ := S.inner_extent true
  have hT₃ := S.outer_extent true
  simp at hF₁ hF₂ hF₃ hT₁ hT₂ hT₃
  obtain ⟨f₀, f₁, f₁'⟩ := hF₁
  obtain ⟨⟨f₂, f₂'⟩, f₃⟩ := hF₂
  obtain ⟨f₄, f₅⟩ := hF₃
  obtain ⟨⟨t₀, t₀'⟩, t₁⟩ := hT₁
  obtain ⟨t₂, t₃, t₃'⟩ := hT₂
  obtain ⟨t₄, t₅⟩ := hT₃
  refine exists_quietSet_band S S.turnGerm [.outer false, .straight false]
    [.straight true, .outer true] ha hb hW (fun k => ?_) (fun y hy hy' hyt => ?_)
    (fun y hy hy' hyt => ?_) ?_ ?_ fun p' q' L hp hp' hq' hq hturn hL m₀ m₁ m₂ m₃ => ?_
  · rcases k with (r | r | r) <;> cases r <;>
      simp only [CrossingBand.turnGerm_branch] <;> constructor <;> linarith
  · have hy₀ : y < S.turnLevel true := hyt (false, true) rfl
    refine S.isRow_of ⟨hy, by linarith⟩ ?_ ?_
      (by simpa using S.outer_farther false (Or.inl rfl) (z := y) ⟨hy, by linarith⟩
            (ne_of_lt (by linarith)))
    · simp [-one_div]; constructor <;> constructor <;> linarith
    · rintro (r | r | r) <;> cases r <;> simp [-one_div] <;> left <;> linarith
  · have hy₀ : S.turnLevel false < y := hyt (true, false) rfl
    refine S.isRow_of ⟨by linarith, hy'⟩ ?_ ?_
      (by simpa using S.outer_farther true (Or.inl rfl) (z := y) ⟨by linarith, hy'⟩
            (ne_of_gt (by linarith)))
    · simp [-one_div]; constructor <;> constructor <;> linarith
    · rintro (r | r | r) <;> cases r <;> simp [-one_div] <;> right <;> linarith
  · rw [← hlw, ← hrw]
    simp [S.letter_straight, S.letter_outer, hcol]
    rfl
  · rw [← hlw, ← hrw]
    simp [S.letter_straight, S.letter_outer, hcol]
    rfl
  · intro X Y P h hann hdir
    have hab : a < b := by linarith
    obtain ⟨S', hb', ha', hcol', hl', hr', hc'⟩ :=
      exists_middleBand hF S ha hb hp hp' hq' hq hturn h hann hdir
    exact hasSlabMorphism_blockOp (hl'.trans hlw) (hr'.trans hrw)
      (S'.exists_turnRight_line (hθ := hθ) (fun k => (hcol' k).trans (hcol k))
        (stretch_window_notMem hab
          (fun x hx => hW x ⟨by linarith [hx.1], by linarith [hx.2]⟩))
        (stretch_image_subset hab hL) (mem_insert_of_mem _ (mem_image_of_mem _ m₀))
        (hb' ▸ mem_image_of_mem _ m₁) (ha' ▸ mem_image_of_mem _ m₂)
        (mem_insert_of_mem _ (mem_image_of_mem _ m₃)) g (hg.trans hc'.symm))

/-- **A step turning down on the right is its coupon turned left.** -/
theorem IsBandStep.exists_turnLeft (hF : IsFrontSlab E a b W)
    (h : IsBandStep E W p q (turnBent false) T Lc Rc g) (ha : a ≤ p) (hb : q ≤ b) :
    ∃ M, IsQuietSet E W p q M ∧ ∀ L, M ⊆ L → L ⊆ Ioo a b → p ∈ insert a L → q ∈ insert b L →
      HasPieceMorphism hθ E a b W L p q (Lc ++ ([(T, true), (T, false)] ++ Rc))
        (Lc ++ ([(T, false), (T, true)] ++ Rc))
        (blockOp signedObj Lc (pairOp signedObj (x := (T, true)) (y := (T, false))
          (x' := (T, false)) (y' := (T, true)) (leftTurn θ T g)) Rc) := by
  obtain ⟨S, hW, hcol, hlw, hrw, hg⟩ := h
  have l₀ := S.turnLevel_mem false
  have l₁ := S.turnLevel_mem true
  simp at l₀ l₁
  obtain ⟨l₀, l₂⟩ := l₀
  obtain ⟨l₃, l₄⟩ := l₁
  have l₅ := S.below_lt_above
  have l₆ := S.lo_lt_below
  have l₇ := S.above_lt_up
  have hF₁ := S.straight_extent false
  have hF₂ := S.inner_extent false
  have hF₃ := S.outer_extent false
  have hT₁ := S.straight_extent true
  have hT₂ := S.inner_extent true
  have hT₃ := S.outer_extent true
  simp at hF₁ hF₂ hF₃ hT₁ hT₂ hT₃
  obtain ⟨⟨f₀, f₀'⟩, f₁⟩ := hF₁
  obtain ⟨f₂, f₃, f₃'⟩ := hF₂
  obtain ⟨f₄, f₅⟩ := hF₃
  obtain ⟨t₀, t₁, t₁'⟩ := hT₁
  obtain ⟨⟨t₂, t₂'⟩, t₃⟩ := hT₂
  obtain ⟨t₄, t₅⟩ := hT₃
  refine exists_quietSet_band S S.turnGerm [.straight true, .outer true]
    [.outer false, .straight false] ha hb hW (fun k => ?_) (fun y hy hy' hyt => ?_)
    (fun y hy hy' hyt => ?_) ?_ ?_ fun p' q' L hp hp' hq' hq hturn hL m₀ m₁ m₂ m₃ => ?_
  · rcases k with (r | r | r) <;> cases r <;>
      simp only [CrossingBand.turnGerm_branch] <;> constructor <;> linarith
  · have hy₀ : y < S.turnLevel false := hyt (false, false) rfl
    refine S.isRow_of ⟨hy, by linarith⟩ ?_ ?_
      (by simpa using S.outer_farther true (Or.inl rfl) (z := y) ⟨hy, by linarith⟩
            (ne_of_lt (by linarith)))
    · simp [-one_div]; constructor <;> constructor <;> linarith
    · rintro (r | r | r) <;> cases r <;> simp [-one_div] <;> left <;> linarith
  · have hy₀ : S.turnLevel true < y := hyt (true, true) rfl
    refine S.isRow_of ⟨by linarith, hy'⟩ ?_ ?_
      (by simpa using S.outer_farther false (Or.inl rfl) (z := y) ⟨by linarith, hy'⟩
            (ne_of_gt (by linarith)))
    · simp [-one_div]; constructor <;> constructor <;> linarith
    · rintro (r | r | r) <;> cases r <;> simp [-one_div] <;> right <;> linarith
  · rw [← hlw, ← hrw]
    simp [S.letter_straight, S.letter_outer, hcol]
    rfl
  · rw [← hlw, ← hrw]
    simp [S.letter_straight, S.letter_outer, hcol]
    rfl
  · intro X Y P h hann hdir
    have hab : a < b := by linarith
    obtain ⟨S', hb', ha', hcol', hl', hr', hc'⟩ :=
      exists_middleBand hF S ha hb hp hp' hq' hq hturn h hann hdir
    exact hasSlabMorphism_blockOp (hl'.trans hlw) (hr'.trans hrw)
      (S'.exists_turnLeft_line (hθ := hθ) (fun k => (hcol' k).trans (hcol k))
        (stretch_window_notMem hab
          (fun x hx => hW x ⟨by linarith [hx.1], by linarith [hx.2]⟩))
        (stretch_image_subset hab hL) (mem_insert_of_mem _ (mem_image_of_mem _ m₀))
        (hb' ▸ mem_image_of_mem _ m₁) (ha' ▸ mem_image_of_mem _ m₂)
        (mem_insert_of_mem _ (mem_image_of_mem _ m₃)) g (hg.trans hc'.symm))

end FurtherProofs.Orbifold

end
