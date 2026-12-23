import Canon.DGGPR.StateSpace.Proofs.Words.NewEnds
import Canon.DGGPR.StateSpace.Proofs.Words.Opened

/-!
# Words read beside one based strand

A natural family is determined by its word beside one based strand `c`: beside a line with `c` in it
the strand is carried to the family, and back.  A closed readable word, cut at a line with the
strand `c`, is so represented by a plain word that is made of the words of its coupons beside `c`
alone, and new names of the other strands pass through the construction.

## Main definitions

* `DGGPR.carryStrand`: a word beside the strand `c`, put beside further strands.
* `DGGPR.readBeside`: a word read beside a line, its coupons beside the strand `c`.
* `DGGPR.openedWord`: the plain word in the place of a closed word cut at a line with `c`.

## Main results

* `DGGPR.isOpened_openedWord`
* `DGGPR.map_openedWord`: it is made in the same way of words with new ends.
-/

open Canon Canon.SlicedTangle Lyubashenko.Bichrome

namespace DGGPR

universe w v

variable {κ : Type w} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {red base : κ → Prop} {R : Exchange Coupon red base} {S T : List (TangleEnd κ)}

/-- The word `u` from `S ++ [c]` to `T ++ [c]` with the strands `M` on the left of `c` and `K` on its
right: the strand `c` is carried across `M`, and back. -/
def carryStrand (S T : List (TangleEnd κ)) (c : TangleEnd κ) (u : List (Slice κ Coupon))
    (M K : List (TangleEnd κ)) : List (Slice κ Coupon) :=
  (braidWord false M [c]).map (Slice.whisker · S K) ++
    (u.map (Slice.whisker · [] (M ++ K)) ++ (passRight c true M).map (Slice.whisker · T K))

/-- **A natural family is determined by its word beside one based strand.** -/
theorem IsFamily.rel_carryStrand {f : List (TangleEnd κ) → List (Slice κ Coupon)}
    (hf : IsFamily R S T f) {c : TangleEnd κ} (hc : base c.1) (M K : List (TangleEnd κ)) :
    R.Rel (S ++ (M ++ c :: K)) (T ++ (M ++ c :: K)) (f (M ++ c :: K))
      (carryStrand S T c (f [c]) M K) := by
  have hM : IsBased base (M ++ c :: K) := ⟨c, by simp, hc⟩
  have hcM : IsBased base (c :: (M ++ K)) := ⟨c, by simp, hc⟩
  have hc' : IsBased base [c] := ⟨c, by simp, hc⟩
  have pp : IsPlain (Coupon := Coupon) red (M ++ c :: K) (c :: (M ++ K))
      ((braidWord false M [c]).map (Slice.whisker · [] K)) := by
    simpa using (isPlain_braidWord (red := red) false M [c]).right K
  have pq : IsPlain (Coupon := Coupon) red (c :: (M ++ K)) (M ++ c :: K)
      ((passRight c true M).map (Slice.whisker · [] K)) := by
    simpa using (isPlain_passRight (red := red) c true M).right K
  have h₀ : WordIsotopic (Coupon := Coupon) (T ++ (M ++ c :: K)) (T ++ (M ++ c :: K))
      ((braidWord false M [c]).map (Slice.whisker · T K) ++
        (passRight c true M).map (Slice.whisker · T K)) [] := by
    simpa using (wordIsotopic_back_passRight (Coupon := Coupon) c true M).whisker T K
  have h₁ := R.isotopic (hM.append_left S |>.append_right _) (hf.plain hM)
    (by simpa using h₀.symm.appendLeft (hf.plain hM).path)
  have h₂ := Exchange.append_right (hf.natural hM hcM pp) (pq.left T)
  have h₃ := Exchange.append_left (pp.left S)
    (Exchange.append_right (hf.append (M ++ K) hc') (pq.left T))
  simp only [map_whisker_map_whisker, List.append_assoc, List.append_nil] at h₁ h₂ h₃
  exact R.trans h₁ (R.trans h₂ h₃)

variable (J : ∀ ⦃s t : List (TangleEnd κ)⦄, Coupon s t → List (TangleEnd κ) → List (Slice κ Coupon))

/-- A word read beside the strands `M`, `c` and `K`, its coupons beside the strand `c`. -/
def readBeside (c : TangleEnd κ) (K : List (TangleEnd κ)) (w : List (Slice κ Coupon))
    (M : List (TangleEnd κ)) : List (Slice κ Coupon) :=
  w.flatMap fun x => (readGen (fun s t box _ => carryStrand s t c (J box [c]) (x.right ++ M) K)
    (x.right ++ (M ++ c :: K)) x.gen).map (Slice.whisker · x.left [])

variable {J}

theorem IsReadable.rel_readBeside {c : TangleEnd κ} (hc : base c.1) (M K : List (TangleEnd κ)) :
    ∀ {w : List (Slice κ Coupon)} {S : List (TangleEnd κ)}, IsPath S w T → IsReadable J R w →
      R.Rel (S ++ (M ++ c :: K)) (T ++ (M ++ c :: K)) (readWord J w (M ++ c :: K))
        (readBeside J c K w M)
  | [], _, h, _ => by
    obtain rfl := h
    exact R.refl (.nil _)
  | ⟨l, g, r⟩ :: w, _, ⟨rfl, h⟩, hw => by
    refine R.append ?_ (IsReadable.rel_readBeside hc M K h fun y hy =>
      hw y (List.mem_cons_of_mem _ hy))
    have hM : IsBased base (r ++ (M ++ c :: K)) := ⟨c, by simp, hc⟩
    have hg := isFamily_readGen (J := J) (R := R) (hw ⟨l, g, r⟩ List.mem_cons_self)
    suffices e : R.Rel (g.src ++ (r ++ (M ++ c :: K))) (g.tgt ++ (r ++ (M ++ c :: K)))
        (readGen J (r ++ (M ++ c :: K)) g)
        (readGen (fun s t box _ => carryStrand s t c (J box [c]) (r ++ M) K)
          (r ++ (M ++ c :: K)) g) from
      Exchange.cast (Exchange.left l e) (by simp [Slice.src]) (by simp [Slice.tgt])
    cases g with
    | coupon box =>
      have := (hw _ List.mem_cons_self _ _ box rfl).rel_carryStrand hc (r ++ M) K
      simpa [readGen, Generator.src, Generator.tgt] using this
    | _ => exact R.refl (hg.plain hM)

variable (J) in
/-- The plain word in the place of the closed word `b ++ a`, cut at the line `M ++ c :: K`. -/
def openedWord (c : TangleEnd κ) (M K : List (TangleEnd κ)) (b a : List (Slice κ Coupon)) :
    List (Slice κ Coupon) :=
  cupsWord (dualEnds (M ++ c :: K)) ++
    (readBeside J c K b (dualEnds (M ++ c :: K) ++ M) ++
      (capsWord (M ++ c :: K)).map (Slice.whisker · [] (M ++ c :: K))) ++
  ((cupsWord (M ++ c :: K)).map (Slice.whisker · [] (M ++ c :: K)) ++
    (readBeside J c K a (dualEnds (M ++ c :: K) ++ M) ++ capsWord (dualEnds (M ++ c :: K))))

/-- **A closed readable word is represented by the plain word made of the words of its coupons beside
one based strand.** -/
theorem isOpened_openedWord {c : TangleEnd κ} (hc : base c.1) {M K : List (TangleEnd κ)}
    {b a : List (Slice κ Coupon)} (hb : IsPath [] b (M ++ c :: K)) (ha : IsPath (M ++ c :: K) a [])
    (hw : IsReadable J R (b ++ a)) : IsOpened J R (b ++ a) (openedWord J c M K b a) := by
  obtain ⟨hwb, hwa⟩ := isReadable_append.1 hw
  have hm : IsBased base (M ++ c :: K) := ⟨c, by simp, hc⟩
  set m := M ++ c :: K with hmdef
  have p₁ : IsPlain (Coupon := Coupon) red [] (dualEnds m ++ m) (cupsWord (dualEnds m)) := by
    simpa using isPlain_cupsWord (Coupon := Coupon) (red := red) (dualEnds m)
  have p₂ : IsPlain (Coupon := Coupon) red (m ++ (dualEnds m ++ m)) m
      ((capsWord m).map (Slice.whisker · [] m)) := by
    simpa using (isPlain_capsWord (red := red) m).right m
  have p₃ : IsPlain (Coupon := Coupon) red m (m ++ (dualEnds m ++ m))
      ((cupsWord m).map (Slice.whisker · [] m)) := by
    simpa using (isPlain_cupsWord (red := red) m).right m
  have p₄ : IsPlain (Coupon := Coupon) red (dualEnds m ++ m) [] (capsWord (dualEnds m)) := by
    simpa using isPlain_capsWord (Coupon := Coupon) (red := red) (dualEnds m)
  have hX := hwb.represents_tgt hb hm
  have hY := hwa.represents_src ha hm
  have eb := hwb.rel_readBeside hc (dualEnds m ++ M) K hb
  have ea := hwa.rel_readBeside hc (dualEnds m ++ M) K ha
  rw [show dualEnds m ++ M ++ c :: K = dualEnds m ++ m by simp [hmdef]] at eb ea
  simp only [List.nil_append, map_whisker_nil] at hX hY eb ea
  exact ⟨b, a, m, _, _, rfl, hb, ha, hm,
    hX.congr (Exchange.append_left p₁ (Exchange.append_right eb p₂)),
    hY.congr (Exchange.append_left p₃ (Exchange.append_right ea p₄)), by simp [openedWord, hmdef]⟩

/-- The coupons of the plain word are those of the words beside the strand. -/
theorem couponsBlue_openedWord {blue : κ → Prop} {c : TangleEnd κ} {b a : List (Slice κ Coupon)}
    (h : ∀ x ∈ b ++ a, ∀ (s t : List (TangleEnd κ)) (box : Coupon s t), x.gen = .coupon box →
      CouponsBlue blue (J box [c])) (M K : List (TangleEnd κ)) :
    CouponsBlue blue (openedWord J c M K b a) := by
  have key : ∀ {w : List (Slice κ Coupon)}, (∀ x ∈ w, ∀ (s t : List (TangleEnd κ))
      (box : Coupon s t), x.gen = .coupon box → CouponsBlue blue (J box [c])) →
      ∀ N, CouponsBlue blue (readBeside J c K w N) := by
    intro w hw N x hx
    obtain ⟨⟨l, g, r⟩, hy, hx⟩ := List.mem_flatMap.1 hx
    refine (couponsBlue_map_whisker (red := blue) _ _).2 ?_ x hx
    cases g with
    | coupon box =>
      exact couponsBlue_append.2 ⟨(couponsBlue_map_whisker _ _).2 (isPlain_braidWord false _ _).blue,
        couponsBlue_append.2 ⟨(couponsBlue_map_whisker _ _).2 (hw _ hy _ _ box rfl),
          (couponsBlue_map_whisker _ _).2 (isPlain_passRight _ _ _).blue⟩⟩
    | _ => exact couponsBlue_of_gen (by simp [readGen])
  simp only [openedWord, couponsBlue_append, couponsBlue_map_whisker, (isPlain_cupsWord _).blue,
    (isPlain_capsWord _).blue, key fun x hx => h x (List.mem_append_left _ hx),
    key fun x hx => h x (List.mem_append_right _ hx), and_self]

section NewEnds

variable (f : TangleEnd κ → TangleEnd κ)
  (g : ∀ {s t : List (TangleEnd κ)}, Coupon s t → Coupon (s.map f) (t.map f))

theorem map_carryStrand (S T : List (TangleEnd κ)) (c : TangleEnd κ) (u : List (Slice κ Coupon))
    (M K : List (TangleEnd κ)) :
    (carryStrand S T c u M K).map (Slice.mapEnds f g) =
      carryStrand (S.map f) (T.map f) (f c) (u.map (Slice.mapEnds f g)) (M.map f) (K.map f) := by
  simp only [carryStrand, List.map_append, map_mapEnds_whisker, map_mapEnds_braidWord,
    map_mapEnds_passRight, List.map_cons, List.map_nil]

variable {f g} {c : TangleEnd κ} {w : List (Slice κ Coupon)}

theorem map_readBeside (hc : f c = c)
    (hw : ∀ x ∈ w, ∀ (s t : List (TangleEnd κ)) (box : Coupon s t), x.gen = .coupon box →
      J (g box) [c] = (J box [c]).map (Slice.mapEnds f g)) (M K : List (TangleEnd κ)) :
    (readBeside J c K w M).map (Slice.mapEnds f g) =
      readBeside J c (K.map f) (w.map (Slice.mapEnds f g)) (M.map f) := by
  rw [readBeside, readBeside, List.map_flatMap, List.flatMap_map]
  refine List.flatMap_congr fun x hx => ?_
  obtain ⟨l, y, r⟩ := x
  rw [map_mapEnds_whisker]
  show _ = List.map (Slice.whisker · (l.map f) []) _
  refine congrArg (List.map (Slice.whisker · (l.map f) [])) ?_
  cases y with
  | coupon box =>
    show (carryStrand _ _ c (J box [c]) (r ++ M) K).map (Slice.mapEnds f g) =
      carryStrand _ _ c (J (g box) [c]) (r.map f ++ M.map f) (K.map f)
    rw [map_carryStrand, hc, hw _ hx _ _ box rfl, List.map_append]
  | _ => simp [readGen, Slice.mapEnds, Generator.mapEnds, hc]

/-- **The plain word of a word with new ends.** -/
theorem map_openedWord (hf : ∀ a, f a.flip = (f a).flip) (hc : f c = c) {b a : List (Slice κ Coupon)}
    (hw : ∀ x ∈ b ++ a, ∀ (s t : List (TangleEnd κ)) (box : Coupon s t), x.gen = .coupon box →
      J (g box) [c] = (J box [c]).map (Slice.mapEnds f g)) (M K : List (TangleEnd κ)) :
    (openedWord J c M K b a).map (Slice.mapEnds f g) =
      openedWord J c (M.map f) (K.map f) (b.map (Slice.mapEnds f g))
        (a.map (Slice.mapEnds f g)) := by
  simp only [openedWord, List.map_append, map_mapEnds_whisker, map_mapEnds_cupsWord f g hf,
    map_mapEnds_capsWord f g hf, dualEnds_map_ends f hf, List.map_cons, List.map_nil, hc,
    map_readBeside hc fun x hx => hw x (List.mem_append_left _ hx),
    map_readBeside hc fun x hx => hw x (List.mem_append_right _ hx)]

end NewEnds

end DGGPR
