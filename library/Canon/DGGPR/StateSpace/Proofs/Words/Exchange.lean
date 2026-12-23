import Canon.Lyubashenko.Proofs.Bichrome.MoveGenerators

/-!
# Words that may be exchanged

A word is plain when its coupons have blue ends.  An exchange relation relates plain words between
the same lines; it is kept by composition and by strands on both sides, and contains isotopy beside
a strand of a given kind.

## Main definitions

* `DGGPR.IsPlain`: plain words between two lines.
* `DGGPR.Exchange`: exchange relations.

## Main results

* `DGGPR.Exchange.cancel_right`, `DGGPR.Exchange.cancel_left`: strands on the sides are cancelled.
-/

open Canon Canon.SlicedTangle Lyubashenko.Bichrome

namespace DGGPR

universe w v

variable {κ : Type w} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- The word `u` leads from the line `S` to the line `T`, and its coupons have blue ends. -/
structure IsPlain (red : κ → Prop) (S T : List (TangleEnd κ)) (u : List (Slice κ Coupon)) :
    Prop where
  /-- The lines of the word. -/
  path : IsPath S u T
  /-- The coupons are blue. -/
  blue : CouponsBlue red u

section Plain

variable {red : κ → Prop} {S T U : List (TangleEnd κ)} {u v : List (Slice κ Coupon)}

theorem IsPlain.nil (S : List (TangleEnd κ)) : IsPlain (Coupon := Coupon) red S S [] :=
  ⟨rfl, fun _ h => absurd h List.not_mem_nil⟩

theorem IsPlain.append (hu : IsPlain red S T u) (hv : IsPlain red T U v) :
    IsPlain red S U (u ++ v) :=
  ⟨hu.path.append hv.path, couponsBlue_append.2 ⟨hu.blue, hv.blue⟩⟩

theorem IsPlain.whisker (hu : IsPlain red S T u) (l r : List (TangleEnd κ)) :
    IsPlain red (l ++ (S ++ r)) (l ++ (T ++ r)) (u.map (Slice.whisker · l r)) :=
  ⟨hu.path.whisker l r, (couponsBlue_map_whisker l r).2 hu.blue⟩

theorem IsPlain.left (hu : IsPlain red S T u) (l : List (TangleEnd κ)) :
    IsPlain red (l ++ S) (l ++ T) (u.map (Slice.whisker · l [])) := by
  simpa using hu.whisker l []

theorem IsPlain.right (hu : IsPlain red S T u) (r : List (TangleEnd κ)) :
    IsPlain red (S ++ r) (T ++ r) (u.map (Slice.whisker · [] r)) := by
  simpa using hu.whisker [] r

/-- A word without coupons is plain. -/
theorem IsPlain.of_gen (h : IsPath S u T)
    (hu : ∀ x ∈ u, ∀ s t (box : Coupon s t), x.gen ≠ .coupon box) : IsPlain red S T u :=
  ⟨h, couponsBlue_of_gen hu⟩

theorem isPlain_cupsWord (S : List (TangleEnd κ)) :
    IsPlain (Coupon := Coupon) red [] (S ++ dualEnds S) (cupsWord S) :=
  .of_gen (isPath_cupsWord S) fun _ hx _ _ _ h => by
    obtain ⟨a, ha⟩ := exists_cup_of_mem_cupsWord hx
    simp [ha] at h

theorem isPlain_capsWord (S : List (TangleEnd κ)) :
    IsPlain (Coupon := Coupon) red (S ++ dualEnds S) [] (capsWord S) :=
  .of_gen (isPath_capsWord S) fun _ hx _ _ _ h => by
    obtain ⟨a, ha⟩ := exists_cap_of_mem_capsWord hx
    simp [ha] at h

theorem isPlain_passRight (x : TangleEnd κ) (o : Bool) (S : List (TangleEnd κ)) :
    IsPlain (Coupon := Coupon) red (x :: S) (S ++ [x]) (passRight x o S) :=
  .of_gen (isPath_passRight x o S) fun _ hy _ _ _ h => by
    obtain ⟨a, b, ha⟩ := gen_ne_coupon_of_mem_passRight x o hy
    simp [ha] at h

theorem isPlain_braidWord (o : Bool) (S T : List (TangleEnd κ)) :
    IsPlain (Coupon := Coupon) red (S ++ T) (T ++ S) (braidWord o S T) := by
  refine ⟨isPath_braidWord o S T, ?_⟩
  induction S with
  | nil => exact fun _ h => absurd h List.not_mem_nil
  | cons a S ih =>
    exact couponsBlue_append.2 ⟨(couponsBlue_map_whisker _ _).2 ih,
      (couponsBlue_map_whisker _ _).2 (isPlain_passRight (red := red) a o T).blue⟩

/-- Isotopy moves keep plain words plain. -/
theorem couponsBlue_iff_of_equivalent {d d' : SlicedTangle κ Coupon S T} (h : d.Equivalent d') :
    CouponsBlue red d.slices ↔ CouponsBlue red d'.slices := by
  induction h with
  | refl x => exact Iff.rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih ih' => exact ih.trans ih'
  | rel x y hxy =>
    obtain ⟨b, a, w, w', l, r, hm, hx, hy⟩ := hxy
    have h := isSeparated_iff_of_move (red := red) hm l r
    rw [isSeparated_iff, isSeparated_iff] at h
    rw [hx, hy, couponsBlue_append, couponsBlue_append, couponsBlue_append, couponsBlue_append, h]

theorem IsPlain.of_isotopic (hu : IsPlain red S T u) (h : WordIsotopic S T u v) :
    IsPlain red S T v := by
  obtain ⟨p, q, e⟩ := h
  exact ⟨q, (couponsBlue_iff_of_equivalent e).1 hu.blue⟩

end Plain

/-- One of the ends of the line has a colour of the given kind. -/
def IsBased (base : κ → Prop) (L : List (TangleEnd κ)) : Prop := ∃ c ∈ L, base c.1

section Based

variable {base : κ → Prop} {L M : List (TangleEnd κ)}

theorem IsBased.append_left (h : IsBased base L) (M : List (TangleEnd κ)) : IsBased base (M ++ L) :=
  h.imp fun _ hc => ⟨List.mem_append_right _ hc.1, hc.2⟩

theorem IsBased.append_right (h : IsBased base L) (M : List (TangleEnd κ)) :
    IsBased base (L ++ M) :=
  h.imp fun _ hc => ⟨List.mem_append_left _ hc.1, hc.2⟩

theorem IsBased.dual (h : IsBased base L) : IsBased base (dualEnds L) := by
  obtain ⟨c, hc, hb⟩ := h
  exact ⟨c.flip, mem_dualEnds.2 (by simpa using hc), hb⟩

end Based

section Zigzag

variable {S T : List (TangleEnd κ)} {u : List (Slice κ Coupon)}

/-- A word on the first of three bundles that a zigzag makes of its first line. -/
theorem wordIsotopic_zigzag_src (hu : IsPath S u T) :
    WordIsotopic S T ((cupsWord S).map (Slice.whisker · [] S) ++
      (u.map (Slice.whisker · [] (dualEnds S ++ S)) ++
        (capsWord (dualEnds S)).map (Slice.whisker · T []))) u := by
  have hc : IsPath (Coupon := Coupon) S ((cupsWord S).map (Slice.whisker · [] S))
      (S ++ (dualEnds S ++ S)) := by
    simpa using (isPath_cupsWord (Coupon := Coupon) S).whisker [] S
  have h₁ := (wordIsotopic_comm hu (isPath_capsWord_dual (Coupon := Coupon) S) []).appendLeft hc
  have h₂ := (wordIsotopic_cups_caps_right (Coupon := Coupon) S).appendRight hu
  simp only [List.nil_append, List.append_nil, map_whisker_nil, List.append_assoc] at h₁ h₂
  exact h₁.trans h₂

/-- A word on the first of three bundles that a zigzag makes of its last line. -/
theorem wordIsotopic_zigzag_tgt (hu : IsPath S u T) :
    WordIsotopic S T ((cupsWord (dualEnds T)).map (Slice.whisker · S []) ++
      (u.map (Slice.whisker · [] (dualEnds T ++ T)) ++
        (capsWord T).map (Slice.whisker · [] T))) u := by
  have hc : IsPath (Coupon := Coupon) (T ++ (dualEnds T ++ T))
      ((capsWord T).map (Slice.whisker · [] T)) T := by
    simpa using (isPath_capsWord (Coupon := Coupon) T).whisker [] T
  have pc : IsPath (Coupon := Coupon) [] (cupsWord (dualEnds T)) (dualEnds T ++ T) := by
    simpa using isPath_cupsWord (Coupon := Coupon) (dualEnds T)
  have h₁ := (wordIsotopic_comm hu pc []).symm.appendRight (u := T)
    (v := (capsWord T).map (Slice.whisker · [] T)) (by simpa using hc)
  have h₂ := (wordIsotopic_cups_caps_left (Coupon := Coupon) (dualEnds T)).appendLeft
    (u := S) (v := u) (by simpa using hu)
  simp only [List.nil_append, List.append_nil, map_whisker_nil, List.append_assoc,
    dualEnds_dualEnds] at h₁ h₂
  exact h₁.trans h₂

/-- A word on the last of three bundles that a zigzag makes of its first line. -/
theorem wordIsotopic_zigzag_last (hu : IsPath S u T) :
    WordIsotopic S T ((cupsWord (dualEnds S)).map (Slice.whisker · S []) ++
      (u.map (Slice.whisker · (S ++ dualEnds S) []) ++
        (capsWord S).map (Slice.whisker · [] T))) u := by
  have hc : IsPath (Coupon := Coupon) S ((cupsWord (dualEnds S)).map (Slice.whisker · S []))
      (S ++ (dualEnds S ++ S)) := by
    simpa using (isPath_cupsWord (Coupon := Coupon) (dualEnds S)).whisker S []
  have h₁ := (wordIsotopic_comm (isPath_capsWord (Coupon := Coupon) S) hu []).symm.appendLeft
    (u := S) (v := (cupsWord (dualEnds S)).map (Slice.whisker · S [])) (by simpa using hc)
  have h₂ := (wordIsotopic_cups_caps_left (Coupon := Coupon) (dualEnds S)).appendRight
    (u := T) (v := u) (by simpa using hu)
  simp only [List.nil_append, List.append_nil, map_whisker_nil, List.append_assoc,
    dualEnds_dualEnds] at h₁ h₂
  exact h₁.trans h₂

end Zigzag

/-- **A relation between plain words** that is kept by composition and by strands on both sides, and
contains isotopy beside a strand whose colour is in `base`. -/
structure Exchange (Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v)
    (red base : κ → Prop) where
  /-- The relation for words between two lines. -/
  Rel : List (TangleEnd κ) → List (TangleEnd κ) → List (Slice κ Coupon) → List (Slice κ Coupon) →
    Prop
  plain_left {S T u v} : Rel S T u v → IsPlain red S T u
  refl {S T u} : IsPlain red S T u → Rel S T u u
  symm {S T u v} : Rel S T u v → Rel S T v u
  trans {S T u v w} : Rel S T u v → Rel S T v w → Rel S T u w
  append {S T U u u' v v'} : Rel S T u u' → Rel T U v v' → Rel S U (u ++ v) (u' ++ v')
  whisker {S T u v} (l r : List (TangleEnd κ)) : Rel S T u v →
    Rel (l ++ (S ++ r)) (l ++ (T ++ r)) (u.map (Slice.whisker · l r))
      (v.map (Slice.whisker · l r))
  isotopic {S T u v} : IsBased base (S ++ T) → IsPlain red S T u → WordIsotopic S T u v →
    Rel S T u v

namespace Exchange

variable {red base : κ → Prop} (R : Exchange Coupon red base) {S T U : List (TangleEnd κ)}
  {u u' v v' : List (Slice κ Coupon)}

variable {R}

theorem plain_right (h : R.Rel S T u v) : IsPlain red S T v := R.plain_left (R.symm h)

theorem left (l : List (TangleEnd κ)) (h : R.Rel S T u v) :
    R.Rel (l ++ S) (l ++ T) (u.map (Slice.whisker · l [])) (v.map (Slice.whisker · l [])) := by
  simpa using R.whisker l [] h

theorem right (r : List (TangleEnd κ)) (h : R.Rel S T u v) :
    R.Rel (S ++ r) (T ++ r) (u.map (Slice.whisker · [] r)) (v.map (Slice.whisker · [] r)) := by
  simpa using R.whisker [] r h

theorem append_left (hw : IsPlain red S T u) (h : R.Rel T U v v') :
    R.Rel S U (u ++ v) (u ++ v') :=
  R.append (R.refl hw) h

theorem append_right (h : R.Rel S T u u') (hv : IsPlain red T U v) :
    R.Rel S U (u ++ v) (u' ++ v) :=
  R.append h (R.refl hv)

theorem cast {S' T' : List (TangleEnd κ)} (h : R.Rel S T u v) (hS : S = S') (hT : T = T') :
    R.Rel S' T' u v :=
  hS ▸ hT ▸ h

/-- An invertible word above two words can be cancelled. -/
theorem cancel_append {p q : List (Slice κ Coupon)} (hS : IsBased base (S ++ T))
    (hu : IsPlain red S T u) (hv : IsPlain red S T v) (hq : IsPlain red U T q)
    (e : WordIsotopic T T (p ++ q) []) (h : R.Rel S U (u ++ p) (v ++ p)) : R.Rel S T u v := by
  have k : ∀ {w : List (Slice κ Coupon)}, IsPlain red S T w → R.Rel S T w (w ++ (p ++ q)) :=
    fun {w} hw => R.isotopic hS hw (by simpa using (e.symm.appendLeft hw.path))
  have h' := append_right h hq
  simp only [List.append_assoc] at h'
  exact R.trans (k hu) (R.trans h' (R.symm (k hv)))

/-- Strands on the right, made of the first line, can be cancelled. -/
theorem cancel_right (hS : IsBased base (S ++ T)) (hu : IsPlain red S T u) (hv : IsPlain red S T v)
    (h : R.Rel (S ++ (dualEnds S ++ S)) (T ++ (dualEnds S ++ S))
      (u.map (Slice.whisker · [] (dualEnds S ++ S)))
      (v.map (Slice.whisker · [] (dualEnds S ++ S)))) :
    R.Rel S T u v := by
  have hc : IsPlain (Coupon := Coupon) red S (S ++ (dualEnds S ++ S))
      ((cupsWord S).map (Slice.whisker · [] S)) := by
    simpa using (isPlain_cupsWord (red := red) S).right S
  have ha : IsPlain (Coupon := Coupon) red (T ++ (dualEnds S ++ S)) T
      ((capsWord (dualEnds S)).map (Slice.whisker · T [])) := by
    simpa using (isPlain_capsWord (red := red) (dualEnds S)).left T
  have k : ∀ {w : List (Slice κ Coupon)}, IsPlain red S T w → R.Rel S T w _ := fun {w} hw =>
    R.isotopic hS hw (wordIsotopic_zigzag_src hw.path).symm
  exact R.trans (k hu) (R.trans (append_left hc (append_right h ha)) (R.symm (k hv)))

/-- Strands on the right, made of the last line, can be cancelled. -/
theorem cancel_right' (hS : IsBased base (S ++ T)) (hu : IsPlain red S T u)
    (hv : IsPlain red S T v)
    (h : R.Rel (S ++ (dualEnds T ++ T)) (T ++ (dualEnds T ++ T))
      (u.map (Slice.whisker · [] (dualEnds T ++ T)))
      (v.map (Slice.whisker · [] (dualEnds T ++ T)))) :
    R.Rel S T u v := by
  have hc : IsPlain (Coupon := Coupon) red S (S ++ (dualEnds T ++ T))
      ((cupsWord (dualEnds T)).map (Slice.whisker · S [])) := by
    simpa using (isPlain_cupsWord (red := red) (dualEnds T)).left S
  have ha : IsPlain (Coupon := Coupon) red (T ++ (dualEnds T ++ T)) T
      ((capsWord T).map (Slice.whisker · [] T)) := by
    simpa using (isPlain_capsWord (red := red) T).right T
  have k : ∀ {w : List (Slice κ Coupon)}, IsPlain red S T w → R.Rel S T w _ := fun {w} hw =>
    R.isotopic hS hw (wordIsotopic_zigzag_tgt hw.path).symm
  exact R.trans (k hu) (R.trans (append_left hc (append_right h ha)) (R.symm (k hv)))

/-- Strands on the left, the duals of the first line, can be cancelled. -/
theorem cancel_left (hS : IsBased base (S ++ T)) (hu : IsPlain red S T u) (hv : IsPlain red S T v)
    (h : R.Rel (dualEnds S ++ S) (dualEnds S ++ T) (u.map (Slice.whisker · (dualEnds S) []))
      (v.map (Slice.whisker · (dualEnds S) []))) :
    R.Rel S T u v := by
  have hc : IsPlain (Coupon := Coupon) red S (S ++ (dualEnds S ++ S))
      ((cupsWord (dualEnds S)).map (Slice.whisker · S [])) := by
    simpa using (isPlain_cupsWord (red := red) (dualEnds S)).left S
  have ha : IsPlain (Coupon := Coupon) red (S ++ (dualEnds S ++ T)) T
      ((capsWord S).map (Slice.whisker · [] T)) := by
    simpa using (isPlain_capsWord (red := red) S).right T
  have k : ∀ {w : List (Slice κ Coupon)}, IsPlain red S T w → R.Rel S T w _ := fun {w} hw =>
    R.isotopic hS hw (wordIsotopic_zigzag_last hw.path).symm
  have h' : R.Rel (S ++ (dualEnds S ++ S)) (S ++ (dualEnds S ++ T))
      (u.map (Slice.whisker · (S ++ dualEnds S) []))
      (v.map (Slice.whisker · (S ++ dualEnds S) [])) := by
    simpa [Function.comp_def, Slice.whisker_whisker] using left S h
  exact R.trans (k hu) (R.trans (append_left hc (append_right h' ha)) (R.symm (k hv)))

end Exchange

end DGGPR
