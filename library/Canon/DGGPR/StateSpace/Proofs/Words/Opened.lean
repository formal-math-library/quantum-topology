import Canon.DGGPR.StateSpace.Proofs.Words.Reading

/-!
# Plain words in the place of readable words

A readable word between two lines, one of which has a based strand, can be replaced by a plain word,
in one way up to exchange.  So a closed readable word with a based strand becomes a closed plain
word, and isotopic ones become words that may be exchanged.

## Main definitions

* `DGGPR.Represents`: a plain word represents a readable one.
* `DGGPR.IsOpened`: a closed plain word represents a closed readable one.

## Main results

* `DGGPR.exists_represents`, `DGGPR.Represents.unique`.
* `DGGPR.IsOpened.unique_of_equivalent`: **isotopic closed words have exchangeable plain words**.
-/

open Canon Canon.SlicedTangle Lyubashenko.Bichrome

namespace DGGPR

universe w v

variable {κ : Type w} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  (J : ∀ ⦃s t : List (TangleEnd κ)⦄, Coupon s t → List (TangleEnd κ) → List (Slice κ Coupon))
  {red base : κ → Prop} (R : Exchange Coupon red base)

/-- The plain word `X` represents the word `w`: beside every line with a based strand, `w` is read
as `X`. -/
structure Represents (S T : List (TangleEnd κ)) (w X : List (Slice κ Coupon)) : Prop where
  plain : IsPlain red S T X
  rel {M} : IsBased base M →
    R.Rel (S ++ M) (T ++ M) (readWord J w M) (X.map (Slice.whisker · [] M))

variable {J R} {S T U : List (TangleEnd κ)} {w w' X X' : List (Slice κ Coupon)}

theorem Represents.append (h : Represents J R S T w X) (h' : Represents J R T U w' X') :
    Represents J R S U (w ++ w') (X ++ X') where
  plain := h.plain.append h'.plain
  rel hM := by
    rw [readWord_append, List.map_append]
    exact R.append (h.rel hM) (h'.rel hM)

/-- A word without coupons represents itself. -/
theorem represents_of_gen (h : IsPath S w T)
    (hw : ∀ x ∈ w, ∀ s t (box : Coupon s t), x.gen ≠ .coupon box) : Represents J R S T w w where
  plain := .of_gen h hw
  rel {M} _ := by
    rw [readWord_of_gen hw]
    exact R.refl ((IsPlain.of_gen h hw).right M)

/-- **A word has one representative**, beside a based strand. -/
theorem Represents.unique (h : Represents J R S T w X) (h' : Represents J R S T w X')
    (hb : IsBased base (S ++ T)) : R.Rel S T X X' := by
  have hb' := hb
  obtain ⟨c, hc, hcb⟩ := hb'
  rcases List.mem_append.1 hc with hc | hc
  · have hS : IsBased base (dualEnds S ++ S) := IsBased.append_left ⟨c, hc, hcb⟩ _
    exact Exchange.cancel_right hb h.plain h'.plain (R.trans (R.symm (h.rel hS)) (h'.rel hS))
  · have hT : IsBased base (dualEnds T ++ T) := IsBased.append_left ⟨c, hc, hcb⟩ _
    exact Exchange.cancel_right' hb h.plain h'.plain (R.trans (R.symm (h.rel hT)) (h'.rel hT))

/-- Exchangeable plain words represent the same words. -/
theorem Represents.congr (h : Represents J R S T w X) (h' : R.Rel S T X X') :
    Represents J R S T w X' where
  plain := Exchange.plain_right h'
  rel {M} hM := R.trans (h.rel hM) (Exchange.right M h')

/-- A readable word is represented by its reading beside its first line and the dual one, when the
first line has a based strand. -/
theorem IsReadable.represents_src (hp : IsPath S w T) (hw : IsReadable J R w)
    (hb : IsBased base S) :
    Represents J R S T w ((cupsWord S).map (Slice.whisker · [] S) ++
      (readWord J w (dualEnds S ++ S) ++ (capsWord (dualEnds S)).map (Slice.whisker · T []))) := by
  have hf := hw.isFamily hp
  have hS : IsBased base (dualEnds S ++ S) := hb.append_left _
  have p₁ : IsPlain (Coupon := Coupon) red S (S ++ (dualEnds S ++ S))
      ((cupsWord S).map (Slice.whisker · [] S)) := by
    simpa using (isPlain_cupsWord (red := red) S).right S
  have p₂ : IsPlain (Coupon := Coupon) red (dualEnds S ++ S) [] (capsWord (dualEnds S)) := by
    simpa using isPlain_capsWord (Coupon := Coupon) (red := red) (dualEnds S)
  refine ⟨p₁.append ((hf.plain hS).append (by simpa using p₂.left T)), fun {M} hM => ?_⟩
  have pu : IsPlain (Coupon := Coupon) red (dualEnds S ++ (S ++ M)) M
      ((capsWord (dualEnds S)).map (Slice.whisker · [] M)) := by simpa using p₂.right M
  have h₀ := hf.append M hS
  rw [List.append_assoc] at h₀
  have h₁ := R.trans (Exchange.append_right (R.symm h₀) (pu.left T))
    (hf.natural ((hM.append_left S).append_left _) hM pu)
  have p₃ : IsPlain (Coupon := Coupon) red (S ++ M) (S ++ (dualEnds S ++ (S ++ M)))
      ((cupsWord S).map (Slice.whisker · [] (S ++ M))) := by
    simpa using (isPlain_cupsWord (red := red) S).right (S ++ M)
  have h₂ := (((wordIsotopic_cups_caps_right (Coupon := Coupon) S).whisker [] M).appendRight
    (hf.plain hM).path).symm
  have h₃ := Exchange.append_left p₃ h₁
  simp only [List.map_append, map_whisker_map_whisker, List.append_assoc, List.nil_append,
    List.append_nil, List.map_nil] at h₂ h₃ ⊢
  exact R.trans (R.isotopic ((hM.append_left S).append_right _) (hf.plain hM) h₂) (R.symm h₃)

/-- A readable word is represented by its reading beside its last line and the dual one, when the
last line has a based strand. -/
theorem IsReadable.represents_tgt (hp : IsPath S w T) (hw : IsReadable J R w)
    (hb : IsBased base T) :
    Represents J R S T w ((cupsWord (dualEnds T)).map (Slice.whisker · S []) ++
      (readWord J w (dualEnds T ++ T) ++ (capsWord T).map (Slice.whisker · [] T))) := by
  have hf := hw.isFamily hp
  have hT : IsBased base (dualEnds T ++ T) := hb.append_left _
  have p₁ : IsPlain (Coupon := Coupon) red [] (dualEnds T ++ T) (cupsWord (dualEnds T)) := by
    simpa using isPlain_cupsWord (Coupon := Coupon) (red := red) (dualEnds T)
  have p₂ : IsPlain (Coupon := Coupon) red (T ++ (dualEnds T ++ T)) T
      ((capsWord T).map (Slice.whisker · [] T)) := by
    simpa using (isPlain_capsWord (red := red) T).right T
  refine ⟨IsPlain.append (by simpa using p₁.left S) ((hf.plain hT).append p₂), fun {M} hM => ?_⟩
  have pu : IsPlain (Coupon := Coupon) red M (dualEnds T ++ (T ++ M))
      ((cupsWord (dualEnds T)).map (Slice.whisker · [] M)) := by simpa using p₁.right M
  have h₀ := hf.append M hT
  rw [List.append_assoc] at h₀
  have h₁ := R.trans (hf.natural hM ((hM.append_left T).append_left _) pu)
    (Exchange.append_left (pu.left S) h₀)
  have p₃ : IsPlain (Coupon := Coupon) red (T ++ (dualEnds T ++ (T ++ M))) (T ++ M)
      ((capsWord T).map (Slice.whisker · [] (T ++ M))) := by
    simpa using (isPlain_capsWord (red := red) T).right (T ++ M)
  have h₂ := (((wordIsotopic_cups_caps_left (Coupon := Coupon) (dualEnds T)).whisker []
    M).appendLeft (u := S ++ M) (v := readWord J w M) (by simpa using (hf.plain hM).path)).symm
  have h₃ := Exchange.append_right h₁ p₃
  simp only [List.map_append, map_whisker_map_whisker, List.append_assoc, List.nil_append,
    List.append_nil, List.map_nil, dualEnds_dualEnds] at h₂ h₃ ⊢
  exact R.trans (R.isotopic ((hM.append_left S).append_right _) (hf.plain hM) h₂) h₃

/-- **A readable word is represented by a plain word**, beside a based strand. -/
theorem exists_represents (hp : IsPath S w T) (hw : IsReadable J R w) (hb : IsBased base (S ++ T)) :
    ∃ X, Represents J R S T w X := by
  obtain ⟨c, hc, hcb⟩ := hb
  rcases List.mem_append.1 hc with hc | hc
  · exact ⟨_, hw.represents_src hp ⟨c, hc, hcb⟩⟩
  · exact ⟨_, hw.represents_tgt hp ⟨c, hc, hcb⟩⟩

/-- Words that are read alike have the same representatives. -/
theorem Represents.congr_of_equivalent {d d' : SlicedTangle κ Coupon S T} (h : d.Equivalent d')
    (hd : IsReadable J R d.slices) (hX : Represents J R S T d.slices X) :
    Represents J R S T d'.slices X :=
  ⟨hX.plain, fun hM => R.trans (R.symm (rel_readWord_of_equivalent h hM hd)) (hX.rel hM)⟩

/-- Beside a based strand the reading of a word represents it. -/
theorem represents_readWord (hp : IsPath S w T) (hw : IsReadable J R w) {N : List (TangleEnd κ)}
    (hN : IsBased base N) :
    Represents J R (S ++ N) (T ++ N) (w.map (Slice.whisker · [] N)) (readWord J w N) where
  plain := (hw.isFamily hp).plain hN
  rel {M} hM := by
    have h := (hw.isFamily hp).append M hN
    rw [readWord_whisker]
    simpa using h

variable (J R) in
/-- The closed plain word `Z` represents the closed word `w`, cut at a line with a based strand. -/
def IsOpened (w Z : List (Slice κ Coupon)) : Prop :=
  ∃ (b a : List (Slice κ Coupon)) (m : List (TangleEnd κ)) (X Y : List (Slice κ Coupon)),
    w = b ++ a ∧ IsPath [] b m ∧ IsPath m a [] ∧ IsBased base m ∧ Represents J R [] m b X ∧
      Represents J R m [] a Y ∧ Z = X ++ Y

/-- The plain word does not depend on the line of the cut. -/
theorem rel_of_cuts {b c a X X' Y Y' : List (Slice κ Coupon)} {m m' : List (TangleEnd κ)}
    (hc : IsPath m c m') (hw : IsReadable J R c) (hm : IsBased base m) (hm' : IsBased base m')
    (hX : Represents J R [] m b X) (hY : Represents J R m [] (c ++ a) Y)
    (hX' : Represents J R [] m' (b ++ c) X') (hY' : Represents J R m' [] a Y') :
    R.Rel [] [] (X ++ Y) (X' ++ Y') := by
  obtain ⟨U, hU⟩ := exists_represents hc hw (hm.append_right _)
  have h₁ := Exchange.append_left hX.plain (hY.unique (hU.append hY') (hm.append_right _))
  have h₂ := Exchange.append_right ((hX.append hU).unique hX' (hm'.append_left _)) hY'.plain
  rw [List.append_assoc] at h₂
  exact R.trans h₁ h₂

theorem IsOpened.unique {Z Z' : List (Slice κ Coupon)} (hw : IsReadable J R w)
    (h : IsOpened J R w Z) (h' : IsOpened J R w Z') : R.Rel [] [] Z Z' := by
  obtain ⟨b, a, m, X, Y, rfl, hb, ha, hm, hX, hY, rfl⟩ := h
  obtain ⟨b', a', m', X', Y', e, hb', ha', hm', hX', hY', rfl⟩ := h'
  rcases List.append_eq_append_iff.1 e with ⟨c, rfl, rfl⟩ | ⟨c, rfl, rfl⟩
  · obtain ⟨m₀, hb₀, hc⟩ := isPath_append_iff.1 hb'
    obtain rfl := hb.tgt_unique hb₀
    exact rel_of_cuts hc (isReadable_append.1 (isReadable_append.1 hw).2).1 hm hm' hX hY hX' hY'
  · obtain ⟨m₀, hb₀, hc⟩ := isPath_append_iff.1 hb
    obtain rfl := hb'.tgt_unique hb₀
    exact R.symm (rel_of_cuts hc (isReadable_append.1 (isReadable_append.1 hw).1).2 hm' hm hX' hY'
      hX hY)

/-- A closed readable word with a based strand is represented by a closed plain word. -/
theorem exists_isOpened (hp : IsPath [] w []) (hw : IsReadable J R w) {c : κ} (hc : base c)
    (h : Occurs c w) : ∃ Z, IsOpened J R w Z := by
  obtain ⟨x, hx, e, he, rfl⟩ := h
  obtain ⟨b, a, rfl⟩ := List.append_of_mem hx
  obtain ⟨m, hb, hxm, ha⟩ := isPath_append_iff.1 hp
  have hm : IsBased base x.tgt := ⟨e, he, hc⟩
  have hb' : IsPath [] (b ++ [x]) x.tgt := hb.append ⟨hxm, rfl⟩
  have hw' : IsReadable J R ((b ++ [x]) ++ a) := by simpa using hw
  obtain ⟨X, hX⟩ := exists_represents hb' (isReadable_append.1 hw').1 (hm.append_left _)
  obtain ⟨Y, hY⟩ := exists_represents ha (isReadable_append.1 hw').2 (hm.append_right _)
  exact ⟨X ++ Y, b ++ [x], a, x.tgt, X, Y, by simp, hb', ha, hm, hX, hY, rfl⟩

/-- The two sides of a move in a closed word have a common plain word. -/
theorem exists_isOpened_of_step {d d' : SlicedTangle κ Coupon [] []}
    (h : Step IsotopyMove d d') (hd : IsReadable J R d.slices) {c : κ} (hc : base c)
    (ho : Occurs c d.slices) : ∃ Z, IsOpened J R d.slices Z ∧ IsOpened J R d'.slices Z := by
  obtain ⟨b, a, w, w', l, r, hm, hx, hy⟩ := h
  obtain ⟨s, t, hb, hw, hw', ha⟩ := exists_window hm (hx ▸ d.isPath) (hy ▸ d'.isPath)
  have hs : ∀ {S T : List (TangleEnd κ)} {p q : List (Slice κ Coupon)},
      IsPath S p (l ++ (s ++ r)) → IsPath (l ++ (t ++ r)) q T →
      IsReadable J R (p ++ (w.map (Slice.whisker · l r) ++ q)) → ∀ {X},
      Represents J R S T (p ++ (w.map (Slice.whisker · l r) ++ q)) X →
      Represents J R S T (p ++ (w'.map (Slice.whisker · l r) ++ q)) X := fun hp hq hr _ hX =>
    Represents.congr_of_equivalent (d := ⟨_, hp.append ((hw.whisker l r).append hq)⟩)
      (d' := ⟨_, hp.append ((hw'.whisker l r).append hq)⟩)
      (.rel _ _ ⟨_, _, _, _, l, r, hm, rfl, rfl⟩) hr hX
  rw [hx] at hd ho ⊢
  rw [hy]
  -- a cut below or above the move
  have low : ∀ {p q : List (Slice κ Coupon)} {m : List (TangleEnd κ)}, b = p ++ q →
      IsPath [] p m → IsPath m q (l ++ (s ++ r)) → IsBased base m →
      ∃ Z, IsOpened J R (b ++ (w.map (Slice.whisker · l r) ++ a)) Z ∧
        IsOpened J R (b ++ (w'.map (Slice.whisker · l r) ++ a)) Z := by
    rintro p q m rfl hp hq hb
    rw [List.append_assoc] at hd
    obtain ⟨hd₁, hd₂⟩ := isReadable_append.1 hd
    obtain ⟨X, hX⟩ := exists_represents hp hd₁ (hb.append_left _)
    obtain ⟨Y, hY⟩ := exists_represents (hq.append ((hw.whisker l r).append ha)) hd₂
      (hb.append_right _)
    exact ⟨X ++ Y, ⟨p, _, m, X, Y, List.append_assoc _ _ _, hp,
        hq.append ((hw.whisker l r).append ha), hb, hX, hY, rfl⟩,
      ⟨p, _, m, X, Y, List.append_assoc _ _ _, hp, hq.append ((hw'.whisker l r).append ha), hb, hX,
        hs hq ha hd₂ hY, rfl⟩⟩
  have high : ∀ {p q : List (Slice κ Coupon)} {m : List (TangleEnd κ)}, a = p ++ q →
      IsPath (l ++ (t ++ r)) p m → IsPath m q [] → IsBased base m →
      ∃ Z, IsOpened J R (b ++ (w.map (Slice.whisker · l r) ++ a)) Z ∧
        IsOpened J R (b ++ (w'.map (Slice.whisker · l r) ++ a)) Z := by
    rintro p q m rfl hp hq hbm
    have hd' : IsReadable J R ((b ++ (w.map (Slice.whisker · l r) ++ p)) ++ q) := by simpa using hd
    obtain ⟨hd₁, hd₂⟩ := isReadable_append.1 hd'
    obtain ⟨X, hX⟩ := exists_represents (hb.append ((hw.whisker l r).append hp)) hd₁
      (hbm.append_left _)
    obtain ⟨Y, hY⟩ := exists_represents hq hd₂ (hbm.append_right _)
    exact ⟨X ++ Y, ⟨_, q, m, X, Y, by simp, hb.append ((hw.whisker l r).append hp), hq, hbm, hX, hY,
        rfl⟩, ⟨_, q, m, X, Y, by simp, hb.append ((hw'.whisker l r).append hp), hq, hbm,
        hs hb hp hd₁ hX, hY, rfl⟩⟩
  have atS : IsBased base (l ++ (s ++ r)) → _ := low (List.append_nil b).symm hb rfl
  have atT : IsBased base (l ++ (t ++ r)) → _ := high (List.nil_append a).symm rfl ha
  rcases occurs_append.1 ho with ⟨x, hx, e, he, rfl⟩ | ho
  · obtain ⟨p, q, rfl⟩ := List.append_of_mem hx
    obtain ⟨m, hp, hxm, hq⟩ := isPath_append_iff.1 hb
    exact low (p := p ++ [x]) (q := q) (by simp) (hp.append ⟨hxm, rfl⟩) hq ⟨e, he, hc⟩
  rcases occurs_append.1 ho with ⟨x, hx, e, he, rfl⟩ | ⟨x, hx, e, he, rfl⟩
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    simp only [Slice.tgt_whisker, List.mem_append] at he
    rcases he with he | he | he
    · exact atS ⟨e, by simp [he], hc⟩
    · obtain ⟨e', he', ee⟩ := List.mem_map.1
        (coloursFrom_of_isotopyMove hm hw y (List.mem_append_left _ hy) e he)
      rcases List.mem_append.1 he' with h' | h'
      · exact atS ⟨e', by simp [h'], ee ▸ hc⟩
      · exact atT ⟨e', by simp [h'], ee ▸ hc⟩
    · exact atS ⟨e, by simp [he], hc⟩
  · obtain ⟨p, q, rfl⟩ := List.append_of_mem hx
    obtain ⟨m, hp, hxm, hq⟩ := isPath_append_iff.1 ha
    exact high (p := p ++ [x]) (q := q) (by simp) (hp.append ⟨hxm, rfl⟩) hq ⟨e, he, hc⟩

/-- **Isotopic closed words have exchangeable plain words.** -/
theorem IsOpened.unique_of_equivalent {d d' : SlicedTangle κ Coupon [] []} (h : d.Equivalent d')
    (hd : IsReadable J R d.slices) {Z Z' : List (Slice κ Coupon)} (hZ : IsOpened J R d.slices Z)
    (hZ' : IsOpened J R d'.slices Z') : R.Rel [] [] Z Z' := by
  obtain ⟨c, hc, ho⟩ : ∃ c, base c ∧ Occurs c d.slices := by
    obtain ⟨b, a, m, -, -, e, hb, -, ⟨c, hcm, hc⟩, -⟩ := hZ
    rw [e]
    exact ⟨c.1, hc, occurs_append.2 (Or.inl ((mem_or_occurs_of_mem hb hcm).resolve_left
      List.not_mem_nil))⟩
  induction h generalizing Z Z' with
  | refl x => exact hZ.unique hd hZ'
  | symm x y h ih =>
    exact R.symm (ih ((isReadable_iff_of_equivalent h).2 hd) hZ' hZ
      ((occurs_iff_of_equivalent h c).2 ho))
  | trans x y z h _ ih ih' =>
    have hy := (isReadable_iff_of_equivalent h).1 hd
    have hoy := (occurs_iff_of_equivalent h c).1 ho
    obtain ⟨Y, hY⟩ := exists_isOpened y.isPath hy hc hoy
    exact R.trans (ih hd hZ hY ho) (ih' hy hY hZ' hoy)
  | rel x y h =>
    obtain ⟨Y, hY, hY'⟩ := exists_isOpened_of_step h hd hc ho
    exact R.trans (hZ.unique hd hY)
      (hY'.unique ((isReadable_iff_of_equivalent (.rel _ _ h)).1 hd) hZ')

end DGGPR
