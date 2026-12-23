/-
Isotopic words stay isotopic when strands of chosen colours are reversed.
-/
import Canon.Other.Proofs.Lemmas.Knot.CodeValue.ClosureSide
import Canon.Other.Proofs.Lemmas.Knot.CodeValue.Recolouring
import Canon.Other.Proofs.Lemmas.Knot.Tangle.ColourLifts
import Canon.Other.Proofs.Lemmas.Knot.Tangle.GridSlices
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SelfWrithe

/-!
# Words with new colours and directions

Isotopic words of slices stay isotopic when their strands get new colours and the strands of chosen
colours are reversed.

## Main results

* `Canon.SlicedTangle.WordIsotopic.redirect`, `Canon.SlicedTangle.PlainIsotopic.redirect`
-/

namespace Canon.SlicedTangle

variable {κ κ' : Type} (g : κ → κ') (σ : κ → Bool)

theorem Generator.src_redirect (x : Generator κ (NoCoupon κ)) :
    (x.redirect g σ).src = x.src.map (redirectEnd g σ) := by
  simpa [Slice.src, Slice.redirect] using Slice.src_redirect g σ ⟨[], x, []⟩

theorem Generator.tgt_redirect (x : Generator κ (NoCoupon κ)) :
    (x.redirect g σ).tgt = x.tgt.map (redirectEnd g σ) := by
  simpa [Slice.tgt, Slice.redirect] using Slice.tgt_redirect g σ ⟨[], x, []⟩

theorem redirectEnd_redirectEnd {κ'' : Type} (g' : κ' → κ'') (σ' : κ' → Bool) (a : TangleEnd κ) :
    redirectEnd g' σ' (redirectEnd g σ a) = redirectEnd (g' ∘ g) (fun k => σ' (g k) ^^ σ k) a := by
  simp [redirectEnd]

theorem Slice.redirect_redirect {κ'' : Type} (g' : κ' → κ'') (σ' : κ' → Bool)
    (x : Slice κ (NoCoupon κ)) :
    (x.redirect g σ).redirect g' σ' = x.redirect (g' ∘ g) fun k => σ' (g k) ^^ σ k := by
  obtain ⟨l, x, r⟩ := x
  cases x with
  | coupon box => exact nomatch box
  | _ => simp [Slice.redirect, Generator.redirect, redirectEnd_redirectEnd]

theorem Move.redirect {w w' : List (Slice κ (NoCoupon κ))} (m : Move w w') :
    Move (w.map (Slice.redirect g σ)) (w'.map (Slice.redirect g σ)) := by
  cases m with
  | interchange x y k =>
    simpa [Slice.redirect, Generator.src_redirect, Generator.tgt_redirect] using
      Move.interchange (x.redirect g σ) (y.redirect g σ) (k.map (redirectEnd g σ))
  | curl a o =>
    simpa [Slice.redirect, Generator.redirect, redirectEnd_flip] using
      Move.curl (redirectEnd g σ a) o
  | crossingPair a b o =>
    simpa [Slice.redirect, Generator.redirect] using
      Move.crossingPair (redirectEnd g σ a) (redirectEnd g σ b) o
  | triangle a b c =>
    simpa [Slice.redirect, Generator.redirect] using
      Move.triangle (redirectEnd g σ a) (redirectEnd g σ b) (redirectEnd g σ c)
  | zigzagLeft a =>
    simpa [Slice.redirect, Generator.redirect, redirectEnd_flip] using
      Move.zigzagLeft (redirectEnd g σ a)
  | zigzagRight a =>
    simpa [Slice.redirect, Generator.redirect, redirectEnd_flip] using
      Move.zigzagRight (redirectEnd g σ a)
  | slideCup x a o =>
    simpa [Slice.redirect, Generator.redirect, redirectEnd_flip] using
      Move.slideCup (redirectEnd g σ x) (redirectEnd g σ a) o
  | slideCap x a o =>
    simpa [Slice.redirect, Generator.redirect, redirectEnd_flip] using
      Move.slideCap (redirectEnd g σ x) (redirectEnd g σ a) o

variable {s t : List (TangleEnd κ)} {w w' : List (Slice κ (NoCoupon κ))}

private theorem locallyEquivalent_redirect
    {R : List (Slice κ (NoCoupon κ)) → List (Slice κ (NoCoupon κ)) → Prop}
    {R' : List (Slice κ' (NoCoupon κ')) → List (Slice κ' (NoCoupon κ')) → Prop}
    (hR : ∀ w w', R w w' → R' (w.map (Slice.redirect g σ)) (w'.map (Slice.redirect g σ)))
    {d d' : SlicedTangle κ (NoCoupon κ) s t} (h : LocallyEquivalent R d d') :
    LocallyEquivalent R' ⟨d.slices.map (Slice.redirect g σ), d.isPath.redirect g σ⟩
      ⟨d'.slices.map (Slice.redirect g σ), d'.isPath.redirect g σ⟩ := by
  induction h with
  | rel x y hxy =>
    obtain ⟨b, a, v, v', l, r, m, hx, hy⟩ := hxy
    exact .rel _ _ ⟨b.map (Slice.redirect g σ), a.map (Slice.redirect g σ), _, _,
      l.map (redirectEnd g σ), r.map (redirectEnd g σ), hR _ _ m,
      by simp [hx, Function.comp_def, Slice.redirect_whisker],
      by simp [hy, Function.comp_def, Slice.redirect_whisker]⟩
  | refl x => exact .refl _
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih ih' => exact ih.trans _ _ _ ih'

/-- Isotopic words stay isotopic with new colours and strands reversed. -/
theorem WordIsotopic.redirect (h : WordIsotopic s t w w') :
    WordIsotopic (s.map (redirectEnd g σ)) (t.map (redirectEnd g σ))
      (w.map (Slice.redirect g σ)) (w'.map (Slice.redirect g σ)) := by
  obtain ⟨hp, hp', e⟩ := h
  refine ⟨hp.redirect g σ, hp'.redirect g σ, locallyEquivalent_redirect g σ (fun v v' m => ?_) e⟩
  obtain m | ⟨_, _, box, _⟩ | ⟨_, _, box, _⟩ := m
  · exact .inl (m.redirect g σ)
  · exact box.elim
  · exact box.elim

/-- Words of one unframed isotopy class stay so with new colours and strands reversed. -/
theorem PlainIsotopic.redirect (h : PlainIsotopic s t w w') :
    PlainIsotopic (s.map (redirectEnd g σ)) (t.map (redirectEnd g σ))
      (w.map (Slice.redirect g σ)) (w'.map (Slice.redirect g σ)) := by
  obtain ⟨hp, hp', e⟩ := h
  refine ⟨hp.redirect g σ, hp'.redirect g σ, locallyEquivalent_redirect g σ (fun v v' m => ?_) e⟩
  cases m with
  | turaev m => exact .turaev (m.redirect g σ)
  | uncurl a o =>
    simpa [Slice.redirect, Generator.redirect, redirectEnd_flip] using
      PlainMove.uncurl (redirectEnd g σ a) o

theorem map_redirect_natSlices : ∀ (L : List (TangleEnd κ)) (v : List (ℕ × Bool)),
    (natSlices L v).map (Slice.redirect g σ) = natSlices (L.map (redirectEnd g σ)) v
  | _, [] => rfl
  | L, (j, o) :: v => by
    rw [natSlices, natSlices, ← List.map_drop]
    split
    · next a b r h =>
      simp only [h, List.map_cons, map_redirect_natSlices]
      simp [Slice.redirect, Generator.redirect]
    · next h =>
      rw [map_redirect_natSlices]
      split
      · next a b r h' =>
        obtain ⟨a', _, h₁, rfl, h₂⟩ := List.map_eq_cons_iff.1 h'
        obtain ⟨b', r', rfl, -, -⟩ := List.map_eq_cons_iff.1 h₂
        exact absurd h₁ (h a' b' r')
      · rfl

theorem map_redirect_rightClosure (L : List (TangleEnd κ)) (w : List (Slice κ (NoCoupon κ))) :
    (rightClosure L w).map (Slice.redirect g σ) =
      rightClosure (L.map (redirectEnd g σ)) (w.map (Slice.redirect g σ)) := by
  have h : (dualEnds L).map (redirectEnd g σ) = dualEnds (L.map (redirectEnd g σ)) := by
    simp [dualEnds, Function.comp_def, redirectEnd_flip]
  simp [rightClosure, map_redirect_cupsWord, map_redirect_capsWord, Slice.redirect_whisker,
    Function.comp_def, h]

section SelfWrithe

variable [DecidableEq κ] [DecidableEq κ'] {g}

/-- New colours that do not identify two of the old ones keep the self-writhes, and so does the
reversal of all strands of a colour. -/
theorem selfWrithe_redirect (hg : Function.Injective g) (k : κ) : ∀ w : List (Slice κ (NoCoupon κ)),
    selfWrithe (g k) (w.map (Slice.redirect g σ)) = selfWrithe k w
  | [] => by simp [selfWrithe, selfWeight]
  | x :: w => by
    rw [List.map_cons, ← List.singleton_append, ← List.singleton_append (l := w),
      selfWrithe_append, selfWrithe_append, selfWrithe_redirect hg k w]
    refine congrArg (· + _) ?_
    obtain ⟨l, y, r⟩ := x
    cases y with
    | coupon box => exact nomatch box
    | crossing a b o =>
      by_cases h : a.1 = b.1
      · have e : ((σ b.1 ^^ a.2) == (σ b.1 ^^ b.2)) = (a.2 == b.2) := by
          cases σ b.1 <;> cases a.2 <;> cases b.2 <;> rfl
        simp [selfWrithe, selfWeight, Slice.selfFactor, Slice.redirect, Generator.redirect,
          colourWeight, crossingIsPositive, hg.eq_iff, redirectEnd, h, e]
      · simp [selfWrithe, selfWeight, Slice.selfFactor, Slice.redirect, Generator.redirect,
          hg.eq_iff, redirectEnd, h]
    | _ => simp [selfWrithe, selfWeight, Slice.selfFactor, Slice.redirect, Generator.redirect]

omit [DecidableEq κ] in
/-- A colour that does not occur has self-writhe zero. -/
theorem selfWrithe_redirect_of_ne {c : κ'} (h : ∀ k, g k ≠ c) : ∀ w : List (Slice κ (NoCoupon κ)),
    selfWrithe c (w.map (Slice.redirect g σ)) = 0
  | [] => by simp [selfWrithe, selfWeight]
  | x :: w => by
    rw [List.map_cons, ← List.singleton_append, selfWrithe_append,
      selfWrithe_redirect_of_ne h w, add_zero]
    obtain ⟨l, y, r⟩ := x
    cases y with
    | coupon box => exact nomatch box
    | _ => simp [selfWrithe, selfWeight, Slice.selfFactor, Slice.redirect, Generator.redirect,
        colourWeight, redirectEnd, h]

end SelfWrithe

/-- A recolouring with a left inverse keeps a word colour-connected. -/
theorem ColourConnected.recolour_of_leftInverse (h : ColourConnected w) {g' : κ' → κ}
    (hg : Function.LeftInverse g' g) : ColourConnected (recolour g w) :=
  fun _ f v hv hrec x hx a ha y hy b hb hab => by
  refine h (g' ∘ f) v hv ?_ x hx a ha y hy b hb (congrArg g' hab)
  have h₁ := congrArg (recolour g') hrec
  rw [recolour, recolour, recolour, recolour, List.map_map, List.map_map] at h₁
  refine ((List.map_congr_left fun z _ => ?_).trans h₁).trans
    ((List.map_congr_left fun z _ => ?_).trans (List.map_id _))
  · simp [← Slice.redirect_false, Slice.redirect_redirect, Function.comp_def]
  · have e : (redirectEnd g' fun _ => false) ∘ (redirectEnd g fun _ => false) = _root_.id :=
      funext fun a => by simp [redirectEnd, hg _]
    obtain ⟨l, z, r⟩ := z
    cases z with
    | coupon box => exact nomatch box
    | _ => simp [← Slice.redirect_false, Slice.redirect, Generator.redirect, redirectEnd, hg _, e]

end Canon.SlicedTangle
