import Canon.Bridge.Proofs.CGP.SlicedFunctor
import Canon.DGGPR.StateSpace.Proofs.Words.Exchange

/-!
# Fingers from a strand

A coupon on a strand sends out a pair of strands, which links with another strand and closes.  With
such coupons on the strands of some colours, the based ones, every line with a based strand has
words in which the first of them is linked with a strand on the left of the line.

## Main definitions

* `DGGPR.emissionWord`, `DGGPR.fingerWord`: the finger, from the next strand and from a distant one.
* `DGGPR.coactionWord`: the finger from the first based strand of a line.
* `DGGPR.legWord`, `DGGPR.endWord`: words in the place of bichrome coupons.

## Main results

* `DGGPR.exists_coactionWord_eq`: where the finger starts.
* `DGGPR.map_mapColours_legWord`, `DGGPR.map_mapColours_endWord`: the words in other colours.
-/

open Canon Canon.SlicedTangle

namespace DGGPR

universe w w' v v'

section Words

variable {κ : Type w} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v} {F G F' : κ}
  {p : TangleEnd κ}

/-- A coupon on the strand at `p`, linked with the strand at `e`. -/
def emissionWord (h : Coupon [p] [(G, false), (G, true), (F, true), p]) (e : TangleEnd κ) :
    List (Slice κ Coupon) :=
  [⟨[e], .coupon h, []⟩, ⟨[], .crossing e (G, false) true, [(G, true), (F, true), p]⟩,
    ⟨[], .crossing (G, false) e true, [(G, true), (F, true), p]⟩,
    ⟨[e], .cap (G, false), [(F, true), p]⟩]

/-- The coupon on a strand at `p` beyond the strands `L`, linked with the strand at `e`. -/
def fingerWord (h : Coupon [p] [(G, false), (G, true), (F, true), p]) (e : TangleEnd κ)
    (L : List (TangleEnd κ)) : List (Slice κ Coupon) :=
  (braidWord true L [p]).map (Slice.whisker · [e] []) ++
    ((emissionWord h e).map (Slice.whisker · [] L) ++
      (braidWord false [p] L).map (Slice.whisker · [e, (F, true)] []))

/-- The lines of a coupon linked with the next strand. -/
theorem isPath_emissionWord (h : Coupon [p] [(G, false), (G, true), (F, true), p])
    (e : TangleEnd κ) : IsPath [e, p] (emissionWord h e) [e, (F, true), p] :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The lines of a finger. -/
theorem isPath_fingerWord (h : Coupon [p] [(G, false), (G, true), (F, true), p])
    (e : TangleEnd κ) (L : List (TangleEnd κ)) :
    IsPath (e :: (L ++ [p])) (fingerWord h e L) (e :: (F, true) :: (L ++ [p])) := by
  refine IsPath.append (t := e :: p :: L) ?_ (IsPath.append (t := e :: (F, true) :: p :: L) ?_ ?_)
  · simpa using (isPath_braidWord (Coupon := Coupon) true L [p]).whisker [e] []
  · simpa using (isPath_emissionWord h e).whisker [] L
  · simpa using (isPath_braidWord (Coupon := Coupon) false [p] L).whisker [e, (F, true)] []

/-- **A finger passes the words on the strands that it passes.** -/
theorem wordIsotopic_fingerWord (h : Coupon [p] [(G, false), (G, true), (F, true), p])
    (e : TangleEnd κ) {L L' : List (TangleEnd κ)} {u : List (Slice κ Coupon)} (hu : IsPath L u L') :
    WordIsotopic (e :: (L ++ [p])) (e :: (F, true) :: (L' ++ [p]))
      (fingerWord h e L ++ u.map (Slice.whisker · [e, (F, true)] [p]))
      (u.map (Slice.whisker · [e] [p]) ++ fingerWord h e L') := by
  have p₁ : IsPath (e :: (L ++ [p])) ((braidWord (Coupon := Coupon) true L [p]).map
      (Slice.whisker · [e] [])) (e :: p :: L) := by
    simpa using (isPath_braidWord (Coupon := Coupon) true L [p]).whisker [e] []
  have p₂ : IsPath (e :: p :: L) ((emissionWord h e).map (Slice.whisker · [] L))
      (e :: (F, true) :: p :: L) := by
    simpa using (isPath_emissionWord h e).whisker [] L
  have p₂' : IsPath (e :: p :: L') ((emissionWord h e).map (Slice.whisker · [] L'))
      (e :: (F, true) :: p :: L') := by
    simpa using (isPath_emissionWord h e).whisker [] L'
  have p₃ : IsPath (e :: (F, true) :: p :: L') ((braidWord (Coupon := Coupon) false [p] L').map
      (Slice.whisker · [e, (F, true)] [])) (e :: (F, true) :: (L' ++ [p])) := by
    simpa using (isPath_braidWord (Coupon := Coupon) false [p] L').whisker [e, (F, true)] []
  have h₁ := ((wordIsotopic_braidWord_natural_right false [p] hu).symm.whisker [e, (F, true)]
    []).appendLeft (u := e :: (L ++ [p])) (v := (braidWord true L [p]).map
      (Slice.whisker · [e] []) ++ (emissionWord h e).map (Slice.whisker · [] L))
        (by simpa using p₁.append p₂)
  have h₂ := ((wordIsotopic_comm (isPath_emissionWord h e) hu []).appendLeft
    (u := e :: (L ++ [p])) (v := (braidWord true L [p]).map (Slice.whisker · [e] []))
      (by simpa using p₁)).appendRight (by simpa using p₃)
  have h₃ := ((wordIsotopic_braidWord_natural_left true [p] hu).symm.whisker [e] []).appendRight
    (u := e :: (F, true) :: (L' ++ [p])) (v := (emissionWord h e).map (Slice.whisker · [] L') ++
      (braidWord false [p] L').map (Slice.whisker · [e, (F, true)] []))
      (by simpa using p₂'.append p₃)
  simp only [fingerWord, List.map_append, map_whisker_map_whisker, List.append_nil, List.nil_append,
    List.append_assoc, List.cons_append] at h₁ h₂ h₃ ⊢
  exact h₁.trans (h₂.trans h₃)

/-- The coupon linked with a strand is plain when its ends are blue. -/
theorem isPlain_emissionWord {red : κ → Prop}
    (h : Coupon [p] [(G, false), (G, true), (F, true), p]) (hp : ¬ red p.1) (hG : ¬ red G)
    (hF : ¬ red F) (e : TangleEnd κ) : IsPlain red [e, p] [e, (F, true), p] (emissionWord h e) := by
  refine ⟨isPath_emissionWord h e, ?_⟩
  rintro x hx s t box hb a ha
  simp only [emissionWord, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · cases hb
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl <;> assumption
  all_goals cases hb

/-- The finger is plain when its coupon is blue. -/
theorem isPlain_fingerWord {red : κ → Prop}
    (h : Coupon [p] [(G, false), (G, true), (F, true), p]) (hp : ¬ red p.1) (hG : ¬ red G)
    (hF : ¬ red F) (e : TangleEnd κ) (L : List (TangleEnd κ)) :
    IsPlain red (e :: (L ++ [p])) (e :: (F, true) :: (L ++ [p])) (fingerWord h e L) := by
  refine IsPlain.append (T := e :: p :: L) ?_ (IsPlain.append (T := e :: (F, true) :: p :: L) ?_ ?_)
  · simpa using (isPlain_braidWord (Coupon := Coupon) (red := red) true L [p]).left [e]
  · simpa using (isPlain_emissionWord h hp hG hF e).right L
  · simpa using (isPlain_braidWord (Coupon := Coupon) (red := red) false [p] L).left [e, (F, true)]

variable {base : κ → Prop}
  (h : ∀ p : TangleEnd κ, base p.1 → Coupon [p] [(G, false), (G, true), (F, true), p])

open Classical in
/-- The finger from the first based strand of the line `M`, beyond the strands `L` and those before
it. -/
noncomputable def coactionWordFrom (e : TangleEnd κ) :
    List (TangleEnd κ) → List (TangleEnd κ) → List (Slice κ Coupon)
  | _, [] => []
  | L, p :: M =>
    if hp : base p.1 then (fingerWord (h p hp) e L).map (Slice.whisker · [] M)
    else coactionWordFrom e (L ++ [p]) M

/-- **The word in the place of the coaction** on the strand at `e`, beside the line `M`: the finger
from the first based strand of `M`. -/
noncomputable def coactionWord (e : TangleEnd κ) (M : List (TangleEnd κ)) : List (Slice κ Coupon) :=
  coactionWordFrom h e [] M

/-- The word in the place of a coupon that joins the strand at `e` with one that comes back. -/
noncomputable def legWord (e : TangleEnd κ) (M : List (TangleEnd κ)) : List (Slice κ Coupon) :=
  (coactionWord h e M).map (Slice.whisker · [e.flip] []) ++ [⟨[], .cap e.flip, (F, true) :: M⟩]

/-- The word in the place of a coupon above which a strand `x` leaves and comes back: two minima, a
leg and a coupon `ev`. -/
noncomputable def endWord (ev : Coupon [(F', true), (F, true)] []) (x : κ)
    (M : List (TangleEnd κ)) : List (Slice κ Coupon) :=
  ⟨[(F', true)], .cup (x, true), M⟩ ::
    ⟨[(F', true), (x, true)], .cup (x, false), (x, false) :: M⟩ ::
    ((legWord h (x, false) ((x, true) :: (x, false) :: M)).map (Slice.whisker · [(F', true)] []) ++
      [⟨[], .coupon ev, (x, true) :: (x, false) :: M⟩])

/-- The finger starts at a based strand, beyond the strands `L` and those before it. -/
theorem exists_coactionWordFrom_eq (e : TangleEnd κ) : ∀ {M : List (TangleEnd κ)} (L),
    IsBased base M → ∃ (A B : List (TangleEnd κ)) (p : TangleEnd κ) (hp : base p.1),
      M = A ++ p :: B ∧
        coactionWordFrom h e L M = (fingerWord (h p hp) e (L ++ A)).map (Slice.whisker · [] B)
  | [], _, hM => by simp [IsBased] at hM
  | p :: M, L, hM => by
    by_cases hp : base p.1
    · exact ⟨[], M, p, hp, rfl, by simp [coactionWordFrom, hp]⟩
    · have hM' : IsBased base M := by
        obtain ⟨c, hc, hb⟩ := hM
        rcases List.mem_cons.1 hc with rfl | hc
        exacts [absurd hb hp, ⟨c, hc, hb⟩]
      obtain ⟨A, B, q, hq, rfl, e'⟩ := exists_coactionWordFrom_eq e (L ++ [p]) hM'
      exact ⟨p :: A, B, q, hq, rfl, by simp [coactionWordFrom, hp, e']⟩

/-- **The finger starts at a based strand.** -/
theorem exists_coactionWord_eq (e : TangleEnd κ) {M : List (TangleEnd κ)} (hM : IsBased base M) :
    ∃ (A B : List (TangleEnd κ)) (p : TangleEnd κ) (hp : base p.1),
      M = A ++ p :: B ∧
        coactionWord h e M = (fingerWord (h p hp) e A).map (Slice.whisker · [] B) :=
  exists_coactionWordFrom_eq h e [] hM

variable {red : κ → Prop} {M : List (TangleEnd κ)}

/-- The finger from a based strand is plain. -/
theorem isPlain_coactionWord (hM : IsBased base M) (hb : ∀ x, base x → ¬ red x) (hG : ¬ red G)
    (hF : ¬ red F) (e : TangleEnd κ) :
    IsPlain red (e :: M) (e :: (F, true) :: M) (coactionWord h e M) := by
  obtain ⟨A, B, p, hp, rfl, he⟩ := exists_coactionWord_eq h e hM
  rw [he]
  simpa using (isPlain_fingerWord (h p hp) (hb _ hp) hG hF e A).right B

/-- The word of a leg is plain. -/
theorem isPlain_legWord (hM : IsBased base M) (hb : ∀ x, base x → ¬ red x) (hG : ¬ red G)
    (hF : ¬ red F) (e : TangleEnd κ) :
    IsPlain red (e.flip :: e :: M) ((F, true) :: M) (legWord h e M) := by
  refine IsPlain.append (T := e.flip :: e :: (F, true) :: M) ?_ (.of_gen ?_ (by simp))
  · simpa using (isPlain_coactionWord h hM hb hG hF e).left [e.flip]
  · exact ⟨by simp [Slice.src, Generator.src], by simp [IsPath, Slice.tgt, Generator.tgt]⟩

/-- The word of a coupon above which a strand leaves and comes back is plain. -/
theorem isPlain_endWord (hM : IsBased base M) (hb : ∀ x, base x → ¬ red x) (hG : ¬ red G)
    (hF : ¬ red F) (hF' : ¬ red F') (ev : Coupon [(F', true), (F, true)] []) (x : κ) :
    IsPlain red ((F', true) :: M) ((x, true) :: (x, false) :: M) (endWord h ev x M) := by
  have h₁ : IsPlain (Coupon := Coupon) red ((F', true) :: M)
      ((F', true) :: (x, true) :: (x, false) :: (x, true) :: (x, false) :: M)
      [⟨[(F', true)], .cup (x, true), M⟩,
        ⟨[(F', true), (x, true)], .cup (x, false), (x, false) :: M⟩] :=
    .of_gen ⟨rfl, rfl, rfl⟩ (by simp)
  have h₂ : IsPlain (Coupon := Coupon) red ((F', true) :: (F, true) :: (x, true) :: (x, false) :: M)
      ((x, true) :: (x, false) :: M) [⟨[], .coupon ev, (x, true) :: (x, false) :: M⟩] := by
    refine ⟨⟨rfl, rfl⟩, ?_⟩
    rintro y hy s t box hbox a ha
    obtain rfl := List.mem_singleton.1 hy
    cases hbox
    simp only [List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> assumption
  have hM' : IsBased base ((x, true) :: (x, false) :: M) := hM.append_left [(x, true), (x, false)]
  have h₃ := (isPlain_legWord h hM' hb hG hF (x, false)).left [(F', true)]
  exact h₁.append (h₃.append h₂)

end Words

section Colours

variable {κ : Type w} {κ' : Type w'} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {Coupon' : List (TangleEnd κ') → List (TangleEnd κ') → Type v'} (f : κ → κ')
  (g : ∀ {s t : List (TangleEnd κ)}, Coupon s t →
    Coupon' (s.map (Prod.map f _root_.id)) (t.map (Prod.map f _root_.id)))

/-- Crossing bundles in other colours. -/
theorem map_mapColours_braidWord (o : Bool) (t : List (TangleEnd κ)) : ∀ s : List (TangleEnd κ),
    (braidWord o s t).map (Slice.mapColours f g) =
      braidWord o (s.map (Prod.map f _root_.id)) (t.map (Prod.map f _root_.id))
  | [] => rfl
  | a :: s => by
    simp [braidWord, map_mapColours_whisker f g, map_mapColours_passRight f g,
      map_mapColours_braidWord o t s]

variable {F G F' : κ} {p : TangleEnd κ}

/-- A finger in other colours. -/
theorem map_mapColours_fingerWord (h : Coupon [p] [(G, false), (G, true), (F, true), p])
    (e : TangleEnd κ) (L : List (TangleEnd κ)) :
    (fingerWord h e L).map (Slice.mapColours f g) =
      fingerWord (Coupon := Coupon') (p := Prod.map f _root_.id p) (G := f G) (F := f F) (g h)
        (Prod.map f _root_.id e) (L.map (Prod.map f _root_.id)) := by
  have he : (emissionWord h e).map (Slice.mapColours f g) =
      emissionWord (Coupon := Coupon') (p := Prod.map f _root_.id p) (G := f G) (F := f F) (g h)
        (Prod.map f _root_.id e) := rfl
  simp [fingerWord, map_mapColours_whisker f g, map_mapColours_braidWord f g, he]

variable {base : κ → Prop} {base' : κ' → Prop}
  {h : ∀ p : TangleEnd κ, base p.1 → Coupon [p] [(G, false), (G, true), (F, true), p]}
  {h' : ∀ p : TangleEnd κ', base' p.1 → Coupon' [p] [(f G, false), (f G, true), (f F, true), p]}

/-- The finger from the first based strand beyond some strands, in other colours. -/
theorem map_mapColours_coactionWordFrom (hh : ∀ (p : TangleEnd κ) (hp : base p.1)
    (hp' : base' (f p.1)), g (h p hp) = h' (Prod.map f _root_.id p) hp') (e : TangleEnd κ) :
    ∀ {M : List (TangleEnd κ)} (L : List (TangleEnd κ)), (∀ a ∈ M, base' (f a.1) ↔ base a.1) →
      (coactionWordFrom h e L M).map (Slice.mapColours f g) =
        coactionWordFrom h' (Prod.map f _root_.id e) (L.map (Prod.map f _root_.id))
          (M.map (Prod.map f _root_.id))
  | [], _, _ => rfl
  | p :: M, L, hM => by
    have hp := hM p List.mem_cons_self
    by_cases hb : base p.1
    · have hb' : base' (Prod.map f _root_.id p).1 := hp.2 hb
      rw [coactionWordFrom, dif_pos hb, List.map_cons, coactionWordFrom, dif_pos hb',
        map_mapColours_whisker f g, map_mapColours_fingerWord f g, hh p hb hb']
      rfl
    · have hb' : ¬ base' (Prod.map f _root_.id p).1 := fun h => hb (hp.1 h)
      rw [coactionWordFrom, dif_neg hb, List.map_cons, coactionWordFrom, dif_neg hb',
        map_mapColours_coactionWordFrom hh e (L ++ [p]) fun a ha =>
          hM a (List.mem_cons_of_mem p ha), List.map_append, List.map_cons, List.map_nil]

/-- The word in the place of the coaction in other colours. -/
theorem map_mapColours_coactionWord (hh : ∀ (p : TangleEnd κ) (hp : base p.1)
    (hp' : base' (f p.1)), g (h p hp) = h' (Prod.map f _root_.id p) hp') (e : TangleEnd κ)
    {M : List (TangleEnd κ)} (hM : ∀ a ∈ M, base' (f a.1) ↔ base a.1) :
    (coactionWord h e M).map (Slice.mapColours f g) =
      coactionWord h' (Prod.map f _root_.id e) (M.map (Prod.map f _root_.id)) :=
  map_mapColours_coactionWordFrom f g hh e [] hM

variable (h) in
/-- The word of a leg with its colours changed. -/
theorem map_mapColours_legWord_eq (e : TangleEnd κ) (M : List (TangleEnd κ)) :
    (legWord h e M).map (Slice.mapColours f g) =
      ((coactionWord h e M).map (Slice.mapColours f g)).map
        (Slice.whisker · [TangleEnd.flip (Prod.map f _root_.id e)] []) ++
          [⟨[], .cap (TangleEnd.flip (Prod.map f _root_.id e)),
            (f F, true) :: M.map (Prod.map f _root_.id)⟩] := by
  rw [legWord, List.map_append, map_mapColours_whisker f g]
  rfl

variable (h) in
/-- The word of a coupon above which a strand leaves and comes back, with its colours changed. -/
theorem map_mapColours_endWord_eq (ev : Coupon [(F', true), (F, true)] []) (x : κ)
    (M : List (TangleEnd κ)) :
    (endWord h ev x M).map (Slice.mapColours f g) =
      ⟨[(f F', true)], .cup (f x, true), M.map (Prod.map f _root_.id)⟩ ::
        ⟨[(f F', true), (f x, true)], .cup (f x, false),
          (f x, false) :: M.map (Prod.map f _root_.id)⟩ ::
        (((legWord h (x, false) ((x, true) :: (x, false) :: M)).map (Slice.mapColours f g)).map
            (Slice.whisker · [(f F', true)] []) ++
          [⟨[], .coupon (s := [(f F', true), (f F, true)]) (t := []) (g ev),
            (f x, true) :: (f x, false) :: M.map (Prod.map f _root_.id)⟩]) := by
  rw [endWord, List.map_cons, List.map_cons, List.map_append, map_mapColours_whisker f g]
  rfl

/-- The word of a leg in other colours. -/
theorem map_mapColours_legWord (hh : ∀ (p : TangleEnd κ) (hp : base p.1)
    (hp' : base' (f p.1)), g (h p hp) = h' (Prod.map f _root_.id p) hp') (e : TangleEnd κ)
    {M : List (TangleEnd κ)} (hM : ∀ a ∈ M, base' (f a.1) ↔ base a.1) :
    (legWord h e M).map (Slice.mapColours f g) =
      legWord h' (Prod.map f _root_.id e) (M.map (Prod.map f _root_.id)) := by
  rw [map_mapColours_legWord_eq, map_mapColours_coactionWord f g hh e hM]
  rfl

/-- The word of a coupon above which a strand leaves and comes back, in other colours. -/
theorem map_mapColours_endWord (hh : ∀ (p : TangleEnd κ) (hp : base p.1)
    (hp' : base' (f p.1)), g (h p hp) = h' (Prod.map f _root_.id p) hp')
    (ev : Coupon [(F', true), (F, true)] []) (x : κ) (hx : base' (f x) ↔ base x)
    {M : List (TangleEnd κ)} (hM : ∀ a ∈ M, base' (f a.1) ↔ base a.1) :
    (endWord h ev x M).map (Slice.mapColours f g) =
      endWord (F' := f F') h' (g ev) (f x) (M.map (Prod.map f _root_.id)) := by
  have e := map_mapColours_legWord f g hh (x, false) (M := (x, true) :: (x, false) :: M)
    (by simpa [hx] using hM)
  rw [map_mapColours_endWord_eq, e]
  rfl

end Colours

end DGGPR
