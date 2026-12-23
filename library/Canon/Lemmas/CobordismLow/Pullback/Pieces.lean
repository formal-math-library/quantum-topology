import Canon.CobordismLow.Framed.TwoCell
import Canon.CobordismLow.Framed.Whiskering
import Canon.Lemmas.CobordismLow.Pullback.Surface
import Canon.Lemmas.CobordismLow.Shear
import Canon.Lemmas.CobordismLow.VerticalSplit

/-!
# Bordisms with pulled back surfaces

The pull-backs of a framed 1-bordism along two functions agree where the values of the functions
are equal or both near the same end of the interval. So composites, framed 2-bordisms and
whiskerings with pulled back surfaces are described by pointwise conditions on functions.

## Main definitions

* `CobordismLow.FramedSurface.SameAt`: a framed surface looks the same at two heights.
* `CobordismLow.SameValue`: values that are equal or near the same end of the interval.
* `CobordismLow.FramedBordism.IsAlong`: pull-backs along functions of the time.

## Main results

* `CobordismLow.FramedBordism.IsAlong.comp`: composites.
* `CobordismLow.FramedBordism.exists_twoBordism`: framed 2-bordisms.
* `CobordismLow.FramedTwoBordism.exists_pieces`: three pieces of a framed 2-bordism.
* `CobordismLow.FramedTwoBordism.isWhiskerLeft_along`,
  `CobordismLow.FramedTwoBordism.isWhiskerRight_along`: whiskerings.
-/

open CategoryTheory Set Filter Topology
open scoped ContDiff

noncomputable section

namespace CobordismLow

namespace FramedSurface

variable {S T P : FramedSurface} {a b s s' : ℝ}

/-- The framed surface `S` has the same points and the same frames at the heights `s` and `s'`. -/
def SameAt (S : FramedSurface) (s s' : ℝ) : Prop :=
  ∀ u, ((s, u) ∈ S.carrier ↔ (s', u) ∈ S.carrier) ∧ S.frame (s, u) = S.frame (s', u)

/-- A framed surface that agrees at two heights with one invariant in height is the same at
both. -/
theorem IsHeightInvariant.sameAt {U : Set SurfaceSpace} (hP : P.IsHeightInvariant)
    (h : AgreeOn U S P) (hs : ∀ u, (s, u) ∈ U) (hs' : ∀ u, (s', u) ∈ U) : S.SameAt s s' := fun u ↦
  ⟨(h _ (hs u)).1.trans ((hP.mem_iff s' (s, u)).trans (h _ (hs' u)).1.symm),
    (h _ (hs u)).2.trans ((hP.frame_eq s' (s, u)).trans (h _ (hs' u)).2.symm)⟩

/-- A framed surface that is invariant in height above some height is the same at the heights
above that as at a fixed one of them. -/
theorem IsHeightInvariant.sameAt_min (hP : P.IsHeightInvariant) (h : AgreeOn (aboveHeight a) S P)
    (hab : a < b) (s : ℝ) : S.SameAt s (min s b) := by
  rcases le_total s b with hs | hs
  · rw [min_eq_left hs]
    exact fun u ↦ ⟨Iff.rfl, rfl⟩
  · rw [min_eq_right hs]
    exact hP.sameAt h (fun _ ↦ hab.trans_le hs) fun _ ↦ hab

/-- A framed surface that is invariant in height below some height is the same at the heights
below that as at a fixed one of them. -/
theorem IsHeightInvariant.sameAt_max (hP : P.IsHeightInvariant) (h : AgreeOn (belowHeight a) S P)
    (hab : b < a) (s : ℝ) : S.SameAt s (max s b) := by
  rcases le_total s b with hs | hs
  · rw [max_eq_right hs]
    exact hP.sameAt h (fun _ ↦ hs.trans_lt hab) fun _ ↦ hab
  · rw [max_eq_left hs]
    exact fun u ↦ ⟨Iff.rfl, rfl⟩

/-- Looking the same at two heights is transitive. -/
theorem SameAt.trans {s'' : ℝ} (h : S.SameAt s s') (h' : S.SameAt s' s'') : S.SameAt s s'' :=
  fun u ↦ ⟨(h u).1.trans (h' u).1, (h u).2.trans (h' u).2⟩

/-- Two framed surfaces agree at some times if they do at these times and at some heights, and at
each other height both are the same as at one of those. -/
theorem agreeOn_of_sameAt {J I : Set ℝ} (h : AgreeOn {q | q.1 ∈ J ∧ q.2.1 ∈ I} S T) {ρ : ℝ → ℝ}
    (hρ : ∀ s, ρ s ∈ J) (hS : ∀ s, S.SameAt s (ρ s)) (hT : ∀ s, T.SameAt s (ρ s)) :
    AgreeOn {q | q.2.1 ∈ I} S T := fun q hq ↦
  have h' := h (ρ q.1, q.2) ⟨hρ _, hq⟩
  ⟨(hS q.1 q.2).1.trans (h'.1.trans (hT q.1 q.2).1.symm),
    (hS q.1 q.2).2.trans (h'.2.trans (hT q.1 q.2).2.symm)⟩

end FramedSurface

open FramedSurface

variable {X Y P Q W : FramedPoints} {M : FramedBordism X Y} {δ ℓ v w z : ℝ} {g g' : ℝ × ℝ → ℝ}

/-- Two values are equal, or both near the same end of the interval. -/
def SameValue (δ ℓ v w : ℝ) : Prop :=
  v = w ∨ (v ≤ δ / 2 ∧ w ≤ δ / 2) ∨ (ℓ - δ / 2 ≤ v ∧ ℓ - δ / 2 ≤ w)

/-- Having the same values up to values near the ends is transitive. -/
theorem SameValue.trans (hδ : 0 < δ) (hℓ : 8 * δ ≤ ℓ) (h : SameValue δ ℓ v w)
    (h' : SameValue δ ℓ w z) : SameValue δ ℓ v z := by
  unfold SameValue at *
  grind

/-- Two functions, the first one continuous, with the same values, up to values near the ends, on
an open set are interchangeable there. -/
theorem sameNear_of_sameValue (hδ : 0 < δ) (hg : Continuous g) {V : Set (ℝ × ℝ)}
    (hV : IsOpen V) (h : ∀ x ∈ V, SameValue δ ℓ (g x) (g' x)) {x : ℝ × ℝ} (hx : x ∈ V) :
    SameNear δ ℓ g g' x := by
  rcases h x hx with h' | h' | h'
  · by_cases h1 : g x < δ
    · exact Or.inr (Or.inl ⟨h1, h' ▸ h1⟩)
    by_cases h2 : ℓ - δ < g x
    · exact Or.inr (Or.inr ⟨h2, h' ▸ h2⟩)
    refine Or.inl ?_
    filter_upwards [hV.mem_nhds hx,
      hg.continuousAt.eventually (lt_mem_nhds (show δ / 2 < g x by linarith)),
      hg.continuousAt.eventually (gt_mem_nhds (show g x < ℓ - δ / 2 by linarith))] with y h3 h4 h5
    rcases h y h3 with h6 | h6 | h6
    · exact h6
    · linarith [h6.1]
    · linarith [h6.1]
  · exact Or.inr (Or.inl ⟨by linarith [h'.1], by linarith [h'.2]⟩)
  · exact Or.inr (Or.inr ⟨by linarith [h'.1], by linarith [h'.2]⟩)

/-- The part of the space over the heights in `J` and the times in `I`. -/
def overSets (J I : Set ℝ) : Set SurfaceSpace := {q | q.1 ∈ J ∧ q.2.1 ∈ I}

namespace FramedBordism

/-- The surface `S` is the pull-back of `M` along the function `F` of the time: it agrees with
every pull-back along a function that has these values. -/
def IsAlong (hM : M.IsCollared δ) (F : ℝ → ℝ) (S : FramedSurface) : Prop :=
  ∀ ⦃g : ℝ × ℝ → ℝ⦄ (h : IsRegular δ M.length g) ⦃J I : Set ℝ⦄, IsOpen J → IsOpen I →
    (∀ s ∈ J, ∀ t ∈ I, SameValue δ M.length (g (s, t)) (F t)) →
      AgreeOn (overSets J I) (M.along hM h) S

variable {hM : M.IsCollared δ} {F F' G : ℝ → ℝ} {S S' : FramedSurface}

/-- The pull-back along a regular function of the time. -/
theorem isAlong_along (h : IsRegular δ M.length g) (hF : ∀ s t, g (s, t) = F t) :
    IsAlong hM F (M.along hM h) := fun _ h' _ _ hJ hI hv ↦
  agreeOn_along hM h' h fun _ hq ↦ sameNear_of_sameValue hM.pos h'.contDiff.continuous
    (hJ.prod hI) (fun x hx ↦ hF x.1 x.2 ▸ hv x.1 hx.1 x.2 hx.2) hq

/-- The 1-bordism itself. -/
theorem isAlong_self (hM : M.IsCollared δ) : IsAlong hM id M.toSurface :=
  along_snd hM ▸ isAlong_along isRegular_snd fun _ _ ↦ rfl

/-- The sheet of the source. -/
theorem isAlong_source (hM : M.IsCollared δ) : IsAlong hM (fun _ ↦ 0) X.sheet :=
  fun _ h _ _ _ _ hv ↦ agreeOn_along_source hM h fun q hq ↦ by
    rcases hv q.1 hq.1 q.2.1 hq.2 with h' | h' | h'
    · exact h'.trans_lt hM.pos
    · exact h'.1.trans_lt (half_lt_self hM.pos)
    · linarith [h'.2, hM.pos, hM.le_length]

/-- The sheet of the target. -/
theorem isAlong_target (hM : M.IsCollared δ) : IsAlong hM (fun _ ↦ M.length) Y.sheet :=
  fun _ h _ _ _ _ hv ↦ agreeOn_along_target hM h fun q hq ↦ by
    rcases hv q.1 hq.1 q.2.1 hq.2 with h' | h' | h'
    · exact (sub_lt_self _ hM.pos).trans_eq h'.symm
    · linarith [h'.2, hM.pos, hM.le_length]
    · exact lt_of_lt_of_le (by linarith [hM.pos]) h'.1

/-- A pull-back agrees with the translate in time of another where the values do, up to values
near the ends. -/
theorem agreeOn_along_translate (hM : M.IsCollared δ) (h : IsRegular δ M.length g)
    (h' : IsRegular δ M.length g') (b : ℝ) {J I : Set ℝ} (hJ : IsOpen J) (hI : IsOpen I)
    (hv : ∀ s ∈ J, ∀ t ∈ I, SameValue δ M.length (g (s, t)) (g' (s, t - b))) :
    AgreeOn (overSets J I) (M.along hM h) ((M.along hM h').translate 0 b) := by
  rw [translate_along]
  refine agreeOn_along hM _ _ fun q hq ↦ sameNear_of_sameValue hM.pos h.contDiff.continuous
    (hJ.prod hI) (fun x hx ↦ ?_) hq
  rw [show x - (0, b) = (x.1, x.2 - b) by ext <;> simp]
  exact hv x.1 hx.1 x.2 hx.2

/-- Translates in time. -/
theorem IsAlong.translate (h : IsAlong hM F S) (b : ℝ) :
    IsAlong hM (fun t ↦ F (t - b)) (S.translate 0 b) := fun _ hg J I hJ hI hv ↦ by
  have h1 := (h (hg.translate 0 (-b)) hJ (hI.preimage (continuous_sub_right (-b)))
    fun s hs t ht ↦ by simpa using hv s hs _ ht).translate 0 b
  rw [← translate_along, translate_translate, add_zero, neg_add_cancel, translate_zero] at h1
  exact h1.mono fun q hq ↦ by simpa [overSets] using hq

/-- Composites: the function of the composite has the values of that of the first factor up to a
little after its length, and the values of that of the second factor from a little before. -/
theorem IsAlong.comp {N : FramedBordism P Q} {N' : FramedBordism Q W}
    (h : IsAlong hM F N.toSurface) (h' : IsAlong hM F' N'.toSurface)
    (hG : ∀ t < N.length + δ / 2, SameValue δ M.length (G t) (F t))
    (hG' : ∀ t, N.length - δ / 2 < t → SameValue δ M.length (G t) (F' (t - N.length))) :
    IsAlong hM G (N.comp N').toSurface := fun _ hg J I hJ hI hv q hq ↦ by
  have htr := fun {a b c : ℝ} ↦ SameValue.trans (v := a) (w := b) (z := c) hM.pos hM.le_length
  rcases le_or_gt q.2.1 N.length with hL | hL
  · have e := h hg hJ (hI.inter (isOpen_Iio (a := N.length + δ / 2)))
      (fun s hs t ht ↦ htr (hv s hs t ht.1) (hG t ht.2)) q
        ⟨hq.1, hq.2, hL.trans_lt (lt_add_of_pos_right _ (half_pos hM.pos))⟩
    have e' := N.agreeOn_comp_of_le N' q hL
    exact ⟨e.1.trans e'.1.symm, e.2.trans e'.2.symm⟩
  · have e := h'.translate N.length hg hJ (hI.inter (isOpen_Ioi (a := N.length - δ / 2)))
      (fun s hs t ht ↦ htr (hv s hs t ht.1) (hG' t ht.2)) q
        ⟨hq.1, hq.2, (sub_lt_self _ (half_pos hM.pos)).trans hL⟩
    have e' := N.agreeOn_comp_of_gt N' q hL
    exact ⟨e.1.trans e'.1.symm, e.2.trans e'.2.symm⟩

/-- A pull-back whose function has the values of a 1-bordism above some height is the same at the
heights above that as at a fixed one of them. -/
theorem IsAlong.sameAt_min {N : FramedBordism P Q} (hN : IsAlong hM F N.toSurface)
    (hg : IsRegular δ M.length g) {a b : ℝ} (hab : a < b)
    (h : ∀ s, a < s → ∀ t, SameValue δ M.length (g (s, t)) (F t)) (s : ℝ) :
    (M.along hM hg).SameAt s (min s b) :=
  N.isHeightInvariant.sameAt_min ((hN hg isOpen_Ioi isOpen_univ fun s hs t _ ↦ h s hs t).mono
    fun _ hq ↦ ⟨hq, trivial⟩) hab s

/-- A pull-back whose function has the values of a 1-bordism below some height is the same at the
heights below that as at a fixed one of them. -/
theorem IsAlong.sameAt_max {N : FramedBordism P Q} (hN : IsAlong hM F N.toSurface)
    (hg : IsRegular δ M.length g) {a b : ℝ} (hab : b < a)
    (h : ∀ s < a, ∀ t, SameValue δ M.length (g (s, t)) (F t)) (s : ℝ) :
    (M.along hM hg).SameAt s (max s b) :=
  N.isHeightInvariant.sameAt_max ((hN hg isOpen_Iio isOpen_univ fun s hs t _ ↦ h s hs t).mono
    fun _ hq ↦ ⟨hq, trivial⟩) hab s

/-- The pull-back along a regular function is a framed 2-bordism if the function has the values of
two 1-bordisms below and above, and those of the sheets of their ends at early and late times. -/
theorem exists_twoBordism {N N' : FramedBordism P Q} {e e' a b R : ℝ}
    (hg : IsRegular δ M.length g) (hN : IsAlong hM F N.toSurface)
    (hN' : IsAlong hM F' N'.toSurface) (hP : IsAlong hM (fun _ ↦ e) P.sheet)
    (hQ : IsAlong hM (fun _ ↦ e') Q.sheet)
    (ha : ∀ s < a, ∀ t, SameValue δ M.length (g (s, t)) (F t))
    (hb : ∀ s, b < s → ∀ t, SameValue δ M.length (g (s, t)) (F' t))
    (hl : ∀ s, ∀ t < δ / 2, SameValue δ M.length (g (s, t)) e)
    (hr : ∀ s t, R < t → SameValue δ M.length (g (s, t)) e') :
    ∃ S : FramedTwoBordism N N', S.toSurface = M.along hM hg :=
  ⟨{  toSurface := M.along hM hg
      isCompact_inter := fun _ hK ↦ isCompact_pull_inter hM _ hK
      exists_bottom := ⟨a, (hN hg isOpen_Iio isOpen_univ fun s hs t _ ↦ ha s hs t).mono
        fun _ hq ↦ ⟨hq, trivial⟩⟩
      exists_top := ⟨b, (hN' hg isOpen_Ioi isOpen_univ fun s hs t _ ↦ hb s hs t).mono
        fun _ hq ↦ ⟨hq, trivial⟩⟩
      exists_left := ⟨δ / 2, half_pos hM.pos, (hP hg isOpen_univ isOpen_Iio
        fun s _ t ht ↦ hl s t ht).mono fun _ hq ↦ ⟨trivial, hq⟩⟩
      exists_right := ⟨R, (hQ hg isOpen_univ isOpen_Ioi fun s _ t ht ↦ hr s t ht).mono
        fun _ hq ↦ ⟨trivial, hq⟩⟩ }, rfl⟩

end FramedBordism

namespace FramedTwoBordism

variable {N N' P₁ P₂ : FramedBordism P Q} {hM : M.IsCollared δ} {F : ℝ → ℝ}

/-- A framed 2-bordism that agrees with framed 1-bordisms between the heights one and two and
between the heights three and four is a composite of three. -/
theorem exists_pieces (B : FramedTwoBordism N N')
    (h₁ : AgreeOn (betweenHeights 1 2) B.toSurface P₁.toSurface)
    (h₂ : AgreeOn (betweenHeights 3 4) B.toSurface P₂.toSurface) :
    ∃ (A₁ : FramedTwoBordism N P₁) (A₂ : FramedTwoBordism P₁ P₂) (A₃ : FramedTwoBordism P₂ N'),
      (FramedTwoCell.mk A₁).vcomp ((FramedTwoCell.mk A₂).vcomp (FramedTwoCell.mk A₃)) =
        FramedTwoCell.mk B ∧
      AgreeOn (belowHeight 2) A₁.toSurface B.toSurface ∧
      AgreeOn (aboveHeight 1) A₁.toSurface P₁.toSurface ∧
      AgreeOn (belowHeight 2) A₂.toSurface P₁.toSurface ∧
      AgreeOn (betweenHeights 1 4) A₂.toSurface B.toSurface ∧
      AgreeOn (aboveHeight 3) A₂.toSurface P₂.toSurface := by
  obtain ⟨A, A₃, hB, hA, hA', -⟩ := B.exists_isVertComp_of_agreeOn (by norm_num) h₂
  obtain ⟨A₁, A₂, hA₁₂, h1, h2, h3, h4⟩ := A.exists_isVertComp_of_agreeOn (P := P₁) (a := 1)
    (b := 2) (by norm_num) ((hA.mono fun q hq ↦ show q.1 < 4 by linarith [hq.2]).trans h₁)
  refine ⟨A₁, A₂, A₃, ?_, h1.trans (hA.mono fun q hq ↦ ?_), h2, h3,
    (h4.mono fun q hq ↦ hq.1).trans (hA.mono fun q hq ↦ hq.2), (h4.mono fun q hq ↦ ?_).trans hA'⟩
  · rw [← FramedTwoCell.vcomp_mk hB, ← FramedTwoCell.vcomp_mk hA₁₂]
    exact (Category.assoc (obj := FramedBordism P Q) _ _ _).symm
  · exact lt_trans (show q.1 < 2 from hq) (by norm_num)
  · exact lt_trans (by norm_num) (show 3 < q.1 from hq)

/-- A piece of a pulled back 2-bordism is the whiskering of a 2-bordism on the left if the values
are those of the 1-bordism at early times and those of the 2-bordism, moved in time, at late
times. It is enough to know this at heights at which both look as at all heights. -/
theorem isWhiskerLeft_along {N₁ : FramedBordism W P} {S : FramedTwoBordism N N'}
    {A : FramedTwoBordism (N₁.comp N) (N₁.comp N')} {J : Set ℝ} {ρ : ℝ → ℝ} (hJ : IsOpen J)
    (hρ : ∀ s, ρ s ∈ J) (hA : ∀ s, A.toSurface.SameAt s (ρ s))
    (hS : ∀ s, S.toSurface.SameAt s (ρ s)) (hg : IsRegular δ M.length g)
    (hg' : IsRegular δ M.length g') (hSg : S.toSurface = M.along hM hg)
    (hAg : AgreeOn (Prod.fst ⁻¹' J) A.toSurface (M.along hM hg'))
    (hN₁ : FramedBordism.IsAlong hM F N₁.toSurface)
    (h₁ : ∀ s ∈ J, ∀ t < N₁.length + δ / 2, SameValue δ M.length (g' (s, t)) (F t))
    (h₂ : ∀ s ∈ J, ∀ t, N₁.length - δ / 2 < t →
      SameValue δ M.length (g' (s, t)) (g (s, t - N₁.length))) : IsWhiskerLeft N₁ S A := by
  refine ⟨δ / 2, half_pos hM.pos, ?_, ?_⟩
  · exact agreeOn_of_sameAt (I := Iio (N₁.length + δ / 2))
      ((hAg.mono fun q hq ↦ hq.1).trans (hN₁ hg' hJ isOpen_Iio h₁)) hρ hA fun s ↦
        N₁.isHeightInvariant.sameAt (.refl univ _) (fun _ ↦ trivial) fun _ ↦ trivial
  · refine agreeOn_of_sameAt (I := Ioi (N₁.length - δ / 2)) ((hAg.mono fun q hq ↦ hq.1).trans ?_)
      hρ hA fun s u ↦ ?_
    · rw [hSg]
      exact FramedBordism.agreeOn_along_translate hM hg' hg _ hJ isOpen_Ioi h₂
    · simpa [mem_translate, frame_translate] using hS s (u.1 - N₁.length, u.2)

/-- A piece of a pulled back 2-bordism is the whiskering on the right of a 2-bordism between
1-bordisms of one length if the values are those of the 2-bordism at early times and those of the
1-bordism, moved in time, at late times. -/
theorem isWhiskerRight_along {N₂ : FramedBordism Q W} {S : FramedTwoBordism N N'} {e : ℝ}
    {A : FramedTwoBordism (N.comp N₂) (N'.comp N₂)} {J : Set ℝ} {ρ : ℝ → ℝ} (hJ : IsOpen J)
    (hρ : ∀ s, ρ s ∈ J) (hA : ∀ s, A.toSurface.SameAt s (ρ s))
    (hS : ∀ s, S.toSurface.SameAt s (ρ s)) (hg : IsRegular δ M.length g)
    (hg' : IsRegular δ M.length g') (hSg : S.toSurface = M.along hM hg)
    (hAg : AgreeOn (Prod.fst ⁻¹' J) A.toSurface (M.along hM hg')) (hL : N'.length = N.length)
    (hN₂ : FramedBordism.IsAlong hM F N₂.toSurface)
    (hQ : FramedBordism.IsAlong hM (fun _ ↦ e) Q.sheet)
    (h₀ : ∀ s t, N.length - δ / 2 < t → SameValue δ M.length (g (s, t)) e)
    (h₁ : ∀ s ∈ J, ∀ t < N.length + δ / 2, SameValue δ M.length (g' (s, t)) (g (s, t)))
    (h₂ : ∀ s ∈ J, ∀ t, N.length - δ / 2 < t →
      SameValue δ M.length (g' (s, t)) (F (t - N.length))) : IsWhiskerRight S N₂ A := by
  refine ⟨fun _ ↦ N.length, 0, δ / 2, half_pos hM.pos, ⟨contDiff_const, fun _ ↦ N.length_nonneg,
    0, fun _ _ ↦ rfl, fun _ _ ↦ hL.symm⟩, contDiff_const, fun _ _ ↦ rfl, ?_, ?_, fun q hq ↦ ?_⟩
  · rw [hSg]
    exact (hQ hg isOpen_univ isOpen_Ioi fun s _ t ht ↦ h₀ s t ht).mono fun q hq ↦ ⟨trivial, hq⟩
  · refine agreeOn_of_sameAt (I := Iio (N.length + δ / 2)) ((hAg.mono fun q hq ↦ hq.1).trans ?_)
      hρ hA hS
    rw [hSg, ← translate_zero (S := M.along hM hg)]
    exact FramedBordism.agreeOn_along_translate hM hg' hg _ hJ isOpen_Iio (by simpa using h₁)
  · have h3 := agreeOn_of_sameAt (I := Ioi (N.length - δ / 2)) ((hAg.mono fun q hq ↦ hq.1).trans
      (hN₂.translate N.length hg' hJ isOpen_Ioi h₂)) hρ hA (fun s ↦
        (N₂.isHeightInvariant.translate _).sameAt (.refl univ _) (fun _ ↦ trivial) fun _ ↦ trivial)
          q hq
    obtain ⟨h4, h5⟩ := N₂.toSurface.frame_unshear_eq_translate (c := fun _ ↦ N.length) (q := q) rfl
    exact ⟨h3.1.trans h4.symm, h3.2.trans (h5.symm.trans (shearFrame_eq_frame _ (.inl rfl)).symm)⟩

end FramedTwoBordism

end CobordismLow
