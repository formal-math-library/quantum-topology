/-
Gluing a fixed second cell respects the relations between first cells.
-/
import Canon.Lemmas.ChainFactorization.Cellular.ClosedGlueSurface
import Canon.Lemmas.ChainFactorization.Cellular.GlueLeftExponent
import Canon.Lemmas.ChainFactorization.Cellular.GlueRightMap
import Canon.Lemmas.ChainFactorization.Cellular.OpenChains
import Canon.Lemmas.ChainFactorization.Cellular.PermSurface

/-!
# Gluing respects the relations between first cells

A relation between first cells away from the annuli is the same relation in every term of the
composite; exchanging an annulus with its neighbour changes only the exponent of taking the annuli
out; and a disc with one slot on an annulus, away from its first slot, lands on a component with
room in every term, where it gives zero.

* `ChainFactorization.chainClass_unit_inner`: a unit at an inner slot gives zero.
* `ChainFactorization.CellList.respects_glueSum_left`: gluing respects the
  relations between first cells.
-/

universe w u

namespace ChainFactorization

open CellList

variable {K : Type w} [CommRing K] {L : Type u} {d : ℤ} {α β γ : OpenClosedBoundary L}

section Sums

variable {M Y Z : Type*} [AddCommGroup M] [Module K M]

/-- Two signed sums whose terms are proportional and whose exponents differ by a sign. -/
theorem signedSum_transfer {f g : Y → M} {ts : List (ℤ × Y)} {n n' c k : ℤ}
    (h : (n.negOnePow : ℤ) * k = c * (n'.negOnePow : ℤ))
    (hts : ∀ t ∈ ts, f t.2 = (k : K) • g t.2) :
    ((n.negOnePow : ℤ) : K) • signedSum K f ts =
      (c : K) • ((n'.negOnePow : ℤ) : K) • signedSum K g ts := by
  have e : signedSum K f ts = (k : K) • signedSum K g ts := by
    induction ts with
    | nil => simp
    | cons t ts ih =>
      rw [signedSum_cons, signedSum_cons, smul_add,
        ih fun u hu => hts u (List.mem_cons_of_mem _ hu),
        hts t List.mem_cons_self, smul_comm]
  rw [e, smul_smul, smul_smul, ← Int.cast_mul, ← Int.cast_mul, h]

/-- A signed sum of vanishing terms vanishes. -/
theorem signedSum_eq_zero {f : Y → M} {ts : List (ℤ × Y)} (h : ∀ t ∈ ts, f t.2 = 0) :
    signedSum K f ts = 0 := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    rw [signedSum_cons, h t List.mem_cons_self, smul_zero, zero_add,
      ih fun u hu => h u (List.mem_cons_of_mem _ hu)]

/-- A signed sum over terms mapped with their exponents kept. -/
theorem signedSum_map_snd (f : Y → M) (φ : Z → Y) (ts : List (ℤ × Z)) :
    signedSum K f (ts.map fun t => (t.1, φ t.2)) = signedSum K (f ∘ φ) ts := by
  simp [signedSum, List.map_map, Function.comp_def]

end Sums

/-- A disc with one slot at a slot of a disc with four slots or more gives zero. -/
theorem chainClass_unit_disc (pre post : CellList α β) {a b : ℕ} {la lb : Option L}
    (p q : List (ℕ × Option L)) (h : 4 ≤ (p ++ (a, la) :: q).length) :
    chainClass K d (pre ++ .disc [(b, lb)] :: .edge a b :: .disc (p ++ (a, la) :: q) :: post :
      CellList α β) = 0 := by
  induction p generalizing q with
  | nil =>
    by_cases hl : CellList.IsNodal
        (pre ++ .disc [(b, lb)] :: .edge a b :: .disc ((a, la) :: q) :: post : CellList α β)
    · refine (chainClass_eq_of_relation K d hl
        (have ht := hl.unit_labels (v := []) (a := a) (la := la) (lb := lb) (b := b) (w := q)
          (x := .disc ((a, la) :: q)) (by simp) (by simp) (by simp) rfl
          (by rintro e; simp at e; simp [e] at h)
         .unitAtDisc pre post a b la lb q (by simpa using h) ht.1 (by simpa using ht.2))).trans ?_
      rw [Int.cast_zero]
      exact zero_smul K (A := SurfaceChains K d α β) _
    · exact chainClass_eq_zero hl
  | cons z p ih =>
    by_cases hl : CellList.IsNodal
        (pre ++ .disc [(b, lb)] :: .edge a b :: .disc (z :: p ++ (a, la) :: q) :: post :
          CellList α β)
    · have hrel := CellRelation.rotate (d := d)
        (pre ++ [.disc [(b, lb)], .edge a b] : CellList α β) post z (p ++ (a, la) :: q)
      simp only [List.append_assoc, List.cons_append, List.nil_append] at hrel hl ⊢
      refine (chainClass_eq_of_relation K d hl hrel).trans ?_
      rw [ih (q ++ [z]) (by simp at h ⊢; omega)]
      exact smul_zero (M := K) (A := SurfaceChains K d α β) _
    · exact chainClass_eq_zero hl

/-- **A disc with one slot at an inner slot** of a component with room gives zero. -/
theorem chainClass_unit_inner {g₁ g₂ : CellList α β} {a b : ℕ} {lb : Option L}
    (h : HasInnerSlot g₁ a) :
    chainClass K d (g₁ ++ .disc [(b, lb)] :: .edge a b :: g₂ : CellList α β) = 0 := by
  obtain ⟨y, hy, hst, h4, hay⟩ := h
  obtain ⟨P, Q, rfl⟩ := List.append_of_mem hy
  have hmove := chainClass_block_swap (K := K) (d := d) P [y]
    (Q ++ [.disc [(b, lb)], .edge a b]) g₂
  simp only [List.append_assoc, List.cons_append, List.nil_append] at hmove ⊢
  rw [hmove]
  suffices hzero : chainClass K d
      (P ++ (Q ++ .disc [(b, lb)] :: .edge a b :: y :: g₂) : CellList α β) = 0 by
    rw [hzero]
    exact smul_zero (M := K) (A := SurfaceChains K d α β) _
  rw [← List.append_assoc]
  obtain ⟨p, la, q, hw, -⟩ := exists_split hay
  cases y <;> simp only [CellItem.word, List.tail_nil, List.map_nil, List.not_mem_nil] at hay hw
  case disc w =>
    cases w with
    | nil => simp at hay
    | cons z w =>
      rw [List.tail_cons] at hw
      subst hw
      exact chainClass_unit_disc (P ++ Q) g₂ (z :: p) q (h4 _ rfl)
  case annulus c w =>
    cases w with
    | nil => simp at hay
    | cons z w =>
      rw [List.tail_cons] at hw
      subst hw
      by_cases hl : CellList.IsNodal
          ((P ++ Q) ++ .disc [(b, lb)] :: .edge a b :: .annulus c (z :: (p ++ (a, la) :: q)) :: g₂ :
            CellList α β)
      · refine (chainClass_eq_of_relation K d hl
          (have ht := hl.unit_labels (a := a) (la := la) (lb := lb) (b := b) (v := z :: p) (w := q)
            (x := .annulus c (z :: (p ++ (a, la) :: q))) (by simp) (by simp) (by simp) rfl (by simp)
           .unitAtAnnulus (P ++ Q) g₂ a b la lb c (z :: p) q (by simp) ht.1
            (by simpa [List.getLast?_append_of_ne_nil] using ht.2))).trans ?_
        rw [Int.cast_zero]
        exact zero_smul K (A := SurfaceChains K d α β) _
      · exact chainClass_eq_zero hl

namespace CellList

variable {r : CellList β γ}

/-- An item other than an annulus stays in a composite, in its degree. -/
theorem exists_glueLeftItem_of_ne (hr : r.IsNodal)
    {x : CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen) (Fin β.numOpen)}
    (hx : x.annulusIndex = none) :
    ∃ y, glueLeftItem (γ := γ) (inSlot r) x = some y ∧ y.degree d = x.degree d := by
  cases x with
  | openOut o b =>
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (hr.isSome_inSlot o)
    exact ⟨.edge (2 * a + 1) (2 * b), by simp [glueLeftItem, ha], by
      simp [CellItem.degree, CellItem.cellDim, CellItem.detCount]⟩
  | annulus c w => simp [CellItem.annulusIndex] at hx
  | disc w => exact ⟨_, rfl, by simp [CellItem.degree, CellItem.cellDim, CellItem.detCount]⟩
  | _ => exact ⟨_, rfl, rfl⟩

/-- Forgetting the glued boundary commutes with renaming. -/
theorem lowerItem_mapSlots (f : ℕ → ℕ) (y : PairItem α β γ) :
    lowerItem (y.mapSlots f) = (lowerItem y).map (CellItem.mapSlots f) := by
  cases y with
  | annulus c w => cases c <;> rfl
  | closedIn c a => cases c <;> rfl
  | openIn c a => cases c <;> rfl
  | openOut c a => cases c <;> rfl
  | _ => rfl

/-- The ends in a state with nothing left to glue are odd after forgetting the glued boundary. -/
theorem IsRightState.mapEnds_eq {g : List (PairItem α β γ)} {cs : List (Fin β.numClosed)}
    (hg : IsRightState r cs g) {f : ℕ → ℕ} (hf : ∀ a, f (2 * a + 1) = 2 * a + 1) :
    (g.filterMap lowerItem).map (CellItem.mapEnds f) = g.filterMap lowerItem := by
  refine (List.map_congr_left fun z hz => ?_).trans (List.map_id _)
  obtain ⟨y, hy, hyz⟩ := List.mem_filterMap.1 hz
  have hfix : ∀ a ∈ y.ends, f a = a := fun a ha => by
    obtain ⟨k, rfl⟩ := hg.ends_odd y hy a ha
    exact hf k
  cases y with
  | annulus c w => cases c <;> simp [lowerItem] at hyz; subst hyz; rfl
  | closedIn c a =>
    cases c <;> simp [lowerItem] at hyz; subst hyz
    simp [CellItem.mapEnds, hfix a (by simp [CellItem.ends])]
  | openIn c a =>
    cases c <;> simp [lowerItem] at hyz; subst hyz
    simp [CellItem.mapEnds, hfix a (by simp [CellItem.ends])]
  | openOut c a =>
    cases c <;> simp [lowerItem] at hyz; subst hyz
    simp [CellItem.mapEnds, hfix a (by simp [CellItem.ends])]
  | edge a b =>
    simp [lowerItem] at hyz; subst hyz
    simp [CellItem.mapEnds, hfix a (by simp [CellItem.ends]), hfix b (by simp [CellItem.ends])]
  | freeDisc l => simp [lowerItem] at hyz; subst hyz; rfl
  | disc w => simp [lowerItem] at hyz; subst hyz; rfl

/-- Inner slots stay after forgetting the glued boundary. -/
theorem IsRightState.hasInnerSlot {g : List (PairItem α β γ)} {cs : List (Fin β.numClosed)}
    (hg : IsRightState r cs g) {a : ℕ} (h : HasInnerSlot g a) :
    HasInnerSlot (g.filterMap lowerItem) a := by
  obtain ⟨y, hy, hst, h4, hay⟩ := h
  cases y with
  | annulus c w =>
    cases c with
    | inr c => exact absurd rfl (hg.annulusIndex_ne _ hy c)
    | inl c => exact ⟨_, List.mem_filterMap.2 ⟨_, hy, rfl⟩, rfl, by simp, hay⟩
  | disc w =>
    exact ⟨_, List.mem_filterMap.2 ⟨_, hy, rfl⟩, hst, fun v hv => by
      cases hv
      exact h4 w rfl, hay⟩
  | _ => simp [CellItem.word] at hay

variable (K d) in
/-- The composite as a chain, the two sides apart. -/
theorem glueSum_eq {l : CellList α β} (hl : l.IsNodal) (hr : r.IsNodal) :
    glueSum K d l r =
      (((leftExponent d (List.finRange β.numClosed) l).negOnePow : ℤ) : K) •
        signedSum K (fun g => chainClass K d
            (g.filterMap lowerItem ++ l.filterMap (glueLeftItem (inSlot r)) : CellList α γ))
          (glueRight d r (pairWord l) (List.finRange β.numClosed)) := by
  rw [glueSum, glueTerms_eq d hl hr]
  simp only [add_comm _ (leftExponent d (List.finRange β.numClosed) l)]
  exact signedSum_map_add (chainClass K d) _
    (fun g : List (PairItem α β γ) =>
      (g.filterMap lowerItem ++ l.filterMap (glueLeftItem (inSlot r)) : CellList α γ)) _

variable (d) in
/-- The terms of a composite, from the terms on the side of the second cell. -/
theorem mem_glueTerms {l : CellList α β} (hl : l.IsNodal) (hr : r.IsNodal)
    {t : ℤ × List (PairItem α β γ)}
    (ht : t ∈ glueRight d r (pairWord l) (List.finRange β.numClosed)) :
    (t.1 + leftExponent d (List.finRange β.numClosed) l,
      t.2.filterMap lowerItem ++ l.filterMap (glueLeftItem (inSlot r))) ∈ glueTerms d l r := by
  rw [glueTerms_eq d hl hr]
  exact List.mem_map.2 ⟨t, ht, rfl⟩

variable (K d) in
/-- A relation away from the annuli is the same relation in every term. -/
theorem glueSum_eq_smul_of_local (hr : r.IsNodal)
    {l l' : CellList α β} {c : ℤ} (hl : l.IsNodal) (hl' : l'.IsNodal)
    (hV : ∀ i, annulusWord l' i = annulusWord l i)
    (hE : leftExponent d (List.finRange β.numClosed) l' =
      leftExponent d (List.finRange β.numClosed) l)
    (hrel : ∀ g : List (PairItem α β γ), IsRightState r [] g →
      CellRelation d (g.filterMap lowerItem ++ l.filterMap (glueLeftItem (inSlot r)) : CellList α γ)
        c (g.filterMap lowerItem ++ l'.filterMap (glueLeftItem (inSlot r)))) :
    glueSum K d l r = (c : K) • glueSum K d l' r := by
  rw [glueSum_eq K d hl hr, glueSum_eq K d hl' hr, hE,
    show pairWord l' = pairWord l from funext fun i => by rw [pairWord, pairWord, hV]]
  refine signedSum_transfer (k := c) (by ring) fun t ht => ?_
  refine chainClass_eq_of_relation K d ?_ (hrel t.2 (isRightState_of_mem_glueRight hr
    (fun i z hz => even_of_mem_pairWord hz) (List.nodup_finRange _) ht))
  exact isNodal_glueTerms hl hr d (mem_glueTerms d hl hr ht)

variable (K d) in
/-- **Gluing respects the relations between first cells.** -/
theorem respects_glueSum_left (hr : r.IsNodal) :
    RespectsRelations K d fun l : CellList α β => glueSum K d l r := by
  intro l c l' hl h
  suffices e : glueSum K d l r = (c : K) • glueSum K d l' r by
    refine ⟨fun _ _ => e, fun hl' => ?_⟩
    obtain rfl : c = 0 := by_contra fun hc => hl' ⟨h.isNodal hl hc, h.degree_eq hc⟩
    simp only
    rw [e, Int.cast_zero]
    exact zero_smul K (A := SurfaceChains K d α γ) _
  have hl' : c ≠ 0 → l'.IsNodal := h.isNodal hl
  have hterm : ∀ t ∈ glueRight d r (pairWord l) (List.finRange β.numClosed),
      CellList.IsNodal
        (t.2.filterMap lowerItem ++ l.filterMap (glueLeftItem (inSlot r)) : CellList α γ) :=
    fun t ht => isNodal_glueTerms hl hr d (mem_glueTerms d hl hr ht)
  have hzero : (∀ t ∈ glueRight d r (pairWord l) (List.finRange β.numClosed),
      chainClass K d (t.2.filterMap lowerItem ++ l.filterMap (glueLeftItem (inSlot r)) :
        CellList α γ) = 0) → glueSum K d l r = ((0 : ℤ) : K) • glueSum K d l' r := fun h0 => by
    rw [glueSum_eq K d hl hr, signedSum_eq_zero h0, Int.cast_zero]
    exact (smul_zero (M := K) (A := SurfaceChains K d α γ) _).trans
      (zero_smul K (A := SurfaceChains K d α γ) _).symm
  have hsign : ∀ n : ℤ, (n.negOnePow : ℤ) ≠ 0 := fun n => Units.ne_zero _
  cases h with
  | rename l f =>
    have hl' := hl' one_ne_zero
    obtain ⟨τ, hτ, hfix⟩ := exists_perm_extending (f := (2 * ·))
      (fun a b h => by simpa using h) f
    have hodd : ∀ a, τ (2 * a + 1) = 2 * a + 1 := fun a => hfix _ fun b => by omega
    have hV : pairWord (l.map (CellItem.mapSlots f) : CellList α β) =
        fun i => (pairWord l i).map (Prod.map τ id) := funext fun i => by
      rw [pairWord, pairWord, annulusWord, annulusWord, List.find?_map,
        show ((fun x => x.annulusIndex == some i) ∘ CellItem.mapSlots f) =
          fun x : CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen)
            (Fin β.numOpen) => x.annulusIndex == some i from
          funext fun x => by cases x <;> rfl]
      cases l.find? fun x => x.annulusIndex == some i with
      | none => rfl
      | some x => simp [CellItem.word_mapSlots, Prod.map, Function.comp_def, hτ]
    have hE := leftExponent_map d (CellItem.mapSlots f) (fun x => by cases x <;> rfl)
      (fun x => by simp) (fun x => by simp [CellItem.word_mapSlots])
      (List.finRange β.numClosed) l
    rw [glueSum_eq K d hl hr, glueSum_eq K d hl' hr, hE, hV,
      glueRight_map d τ (pairList_nil_mapSlots hodd).symm, signedSum_map_snd]
    refine signedSum_transfer (k := 1) (by ring) fun t ht => ?_
    refine (chainClass_eq_of_relation K d (hterm t ht) (.rename _ τ)).trans ?_
    congr 2
    rw [List.map_append, List.map_filterMap, List.map_filterMap, List.filterMap_map,
      List.filterMap_map]
    congr 1
    · exact List.filterMap_congr fun y _ => (lowerItem_mapSlots _ y).symm
    · exact List.filterMap_congr fun x _ => (glueLeftItem_mapSlots _ hτ hodd x).symm
  | exchange pre post x y =>
    have hl' := hl' (hsign _)
    have hn := hl.annulus_perm.nodup_iff.2 (List.nodup_finRange _)
    have hV := fun i => (annulusWord_swap hn i).symm
    by_cases hxy : x.annulusIndex = none ∧ y.annulusIndex = none
    · refine glueSum_eq_smul_of_local K d hr hl hl' hV ?_ fun g _ => ?_
      · simpa using leftExponent_replace d (X := [y, x]) (X' := [x, y])
          (by simp [hxy.1, hxy.2]) (by simp [hxy.1, hxy.2]) (by simp [degree]; ring)
          (List.finRange β.numClosed) pre post
      · obtain ⟨x', hx, hxd⟩ := exists_glueLeftItem_of_ne (d := d) hr hxy.1
        obtain ⟨y', hy, hyd⟩ := exists_glueLeftItem_of_ne (d := d) hr hxy.2
        simp only [List.filterMap_append, List.filterMap_cons, hx, hy, ← List.append_assoc,
          ← hxd, ← hyd]
        exact .exchange _ _ _ _
    · have hO : (pre ++ x :: y :: post).filterMap (glueLeftItem (γ := γ) (inSlot r)) =
          (pre ++ y :: x :: post).filterMap (glueLeftItem (γ := γ) (inSlot r)) := by
        have h0 : glueLeftItem (γ := γ) (inSlot r) x = none ∨
            glueLeftItem (γ := γ) (inSlot r) y = none := by
          rcases not_and_or.1 hxy with h | h
          · refine .inl ?_
            cases x <;> simp [CellItem.annulusIndex] at h
            rfl
          · refine .inr ?_
            cases y <;> simp [CellItem.annulusIndex] at h
            rfl
        rcases h0 with h | h <;>
          cases glueLeftItem (γ := γ) (inSlot r) (x) <;>
          cases glueLeftItem (γ := γ) (inSlot r) (y) <;>
          simp_all [List.filterMap_cons]
      have hE : Even (leftExponent d (List.finRange β.numClosed) (pre ++ x :: y :: post) +
          leftExponent d (List.finRange β.numClosed) (pre ++ y :: x :: post) +
            x.degree d * y.degree d) := by
        rcases not_and_or.1 hxy with h | h
        · obtain ⟨i, v, rfl⟩ : ∃ i v, x = .annulus i v := by
            cases x <;> simp [CellItem.annulusIndex] at h
            exact ⟨_, _, rfl⟩
          exact leftExponent_swap d (hl.annulus_ne_nil i v (by simp))
            (fun c w e => hl.annulus_ne_nil c w (by simp [e])) _ (List.mem_finRange i) pre post hn
        · obtain ⟨i, v, rfl⟩ : ∃ i v, y = .annulus i v := by
            cases y <;> simp [CellItem.annulusIndex] at h
            exact ⟨_, _, rfl⟩
          have := leftExponent_swap d (y := x) (hl.annulus_ne_nil i v (by simp))
            (fun c w e => hl.annulus_ne_nil c w (by simp [e])) _ (List.mem_finRange i) pre post
            ((List.Perm.filterMap _ ((List.Perm.swap _ _ _).append_left _)).nodup_iff.1 hn)
          rwa [add_comm (leftExponent d _ (pre ++ x :: .annulus i v :: post)), mul_comm]
      rw [glueSum_eq K d hl hr, glueSum_eq K d hl' hr, hO,
        show pairWord (pre ++ y :: x :: post) = pairWord (pre ++ x :: y :: post) from
          funext fun i => by rw [pairWord, pairWord, hV]]
      refine signedSum_transfer (k := 1) ?_ fun t _ => ?_
      · rw [mul_one, ← Units.val_mul, ← Int.negOnePow_add]
        congr 1
        rw [Int.negOnePow_eq_iff]
        obtain ⟨k, hk⟩ := hE
        exact ⟨k - x.degree d * y.degree d -
          leftExponent d (List.finRange β.numClosed) (pre ++ y :: x :: post), by
            linear_combination hk⟩
      · rw [Int.cast_one]
        exact (one_smul K (α := SurfaceChains K d α γ) _).symm
  | rotate pre post a t =>
    refine glueSum_eq_smul_of_local K d hr hl (hl' (hsign _))
      (fun i => annulusWord_congr (by simp [CellItem.annulusIndex]) i) ?_ fun g _ => ?_
    · simpa using leftExponent_replace d (X := [.disc (t ++ [a])]) (X' := [.disc (a :: t)])
        (by simp [CellItem.annulusIndex]) (by simp [CellItem.annulusIndex])
        (by simp [degree, CellItem.degree, CellItem.cellDim, CellItem.detCount])
        (List.finRange β.numClosed) pre post
    · simp only [List.filterMap_append, List.filterMap_cons, glueLeftItem, ← List.append_assoc,
        List.map_append, List.map_cons, List.map_nil]
      have := CellRelation.rotate (d := d)
        (g.filterMap lowerItem ++ pre.filterMap (glueLeftItem (inSlot r)) : CellList α γ)
        (post.filterMap (glueLeftItem (inSlot r))) (Prod.map (2 * ·) id a)
        (t.map (Prod.map (2 * ·) id))
      simpa [CellItem.rotationSign] using this
  | reverse pre post a b =>
    refine glueSum_eq_smul_of_local K d hr hl (hl' (hsign _))
      (fun i => annulusWord_congr (by simp [CellItem.annulusIndex]) i) ?_ fun g _ => ?_
    · simpa using leftExponent_replace d (X := [.edge b a]) (X' := [.edge a b])
        (by simp [CellItem.annulusIndex]) (by simp [CellItem.annulusIndex])
        (by simp [degree, CellItem.degree, CellItem.cellDim, CellItem.detCount])
        (List.finRange β.numClosed) pre post
    · simp only [List.filterMap_append, List.filterMap_cons, glueLeftItem, ← List.append_assoc]
      exact .reverse _ _ _ _
  | absorbBivalent pre post a b y la lb hy =>
    have hmap : ∀ x : CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen)
        (Fin β.numOpen), (x.mapEnds fun z => if z = b then y else z).annulusIndex =
          x.annulusIndex := fun x => by cases x <;> rfl
    refine glueSum_eq_smul_of_local K d hr hl (hl' one_ne_zero)
      (fun i => annulusWord_congr ?_ i) ?_ fun g hg => ?_
    · rw [List.filter_map,
        show ((fun x => x.annulusIndex.isSome) ∘ CellItem.mapEnds fun z => if z = b then y else z) =
          fun x : CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen)
            (Fin β.numOpen) => x.annulusIndex.isSome from funext fun x => by simp [hmap]]
      simp only [List.filter_append, List.filter_cons, CellItem.annulusIndex, Option.isSome_none,
        Bool.false_eq_true, ↓reduceIte]
      refine (List.map_congr_left fun x hx => ?_).trans (List.map_id _)
      obtain h | h := List.mem_append.1 hx <;>
      · have := (List.mem_filter.1 h).2
        cases x <;> simp at this
        rfl
    · rw [leftExponent_map d _ hmap (fun x => CellItem.degree_mapEnds d _ x)
        (fun x => by rw [CellItem.word_mapEnds])]
      simpa using leftExponent_replace d (X := [])
        (X' := [.disc [(a, la), (b, lb)], .edge y a]) (by simp)
        (by simp [CellItem.annulusIndex])
        (by simp [degree, CellItem.degree, CellItem.cellDim, CellItem.detCount])
        (List.finRange β.numClosed) pre post
    · simp only [List.filterMap_append, List.filterMap_cons, glueLeftItem, ← List.append_assoc,
        List.map_cons, List.map_nil, Prod.map_apply, id_eq, List.filterMap_map]
      convert CellRelation.absorbBivalent (d := d) _ _ (2 * a) (2 * b) (2 * y) la lb (by omega)
        using 1
      rw [List.map_append, List.map_append,
        hg.mapEnds_eq (f := fun x => if x = 2 * b then 2 * y else x) fun z => if_neg (by omega),
        List.map_filterMap, List.map_filterMap, List.append_assoc, List.append_assoc]
      congr 2 <;>
      · refine List.filterMap_congr fun x _ => ?_
        exact glueLeftItem_mapEnds _ (f := fun x => if x = b then y else x)
          (g := fun x => if x = 2 * b then 2 * y else x)
          (fun a => by split <;> split <;> omega) (fun a => if_neg (by omega)) x
  | absorbUnit pre post a b la lb q q' hla hlast =>
    refine glueSum_eq_smul_of_local K d hr hl (hl' one_ne_zero)
      (fun i => annulusWord_congr (by simp [CellItem.annulusIndex]) i) ?_ fun g _ => ?_
    · simpa using leftExponent_replace d (X := [.disc [q, q']])
        (X' := [.disc [(b, lb)], .edge a b, .disc [(a, la), q, q']])
        (by simp [CellItem.annulusIndex]) (by simp [CellItem.annulusIndex])
        (by simp [degree, CellItem.degree, CellItem.cellDim, CellItem.detCount])
        (List.finRange β.numClosed) pre post
    · simp only [List.filterMap_append, List.filterMap_cons, glueLeftItem, ← List.append_assoc,
        List.map_cons, List.map_nil]
      exact .absorbUnit _ _ _ _ _ _ _ _ hla (by simpa using hlast)
  | absorbUnitPair pre post a b m lb hlb =>
    refine glueSum_eq_smul_of_local K d hr hl (hl' one_ne_zero)
      (fun i => annulusWord_congr (by simp [CellItem.annulusIndex]) i) ?_ fun g _ => ?_
    · simpa using leftExponent_replace d (X := [.freeDisc m])
        (X' := [.disc [(b, lb)], .edge a b, .disc [(a, some m)]])
        (by simp [CellItem.annulusIndex]) (by simp [CellItem.annulusIndex])
        (by simp [degree, CellItem.degree, CellItem.cellDim, CellItem.detCount])
        (List.finRange β.numClosed) pre post
    · simp only [List.filterMap_append, List.filterMap_cons, glueLeftItem, ← List.append_assoc,
        List.map_cons, List.map_nil]
      exact .absorbUnitPair _ _ _ _ _ _ hlb
  | unitAtDisc pre post a b la lb w hw hla hlast =>
    refine hzero fun t ht => ?_
    have hrel := CellRelation.unitAtDisc (d := d)
      (t.2.filterMap lowerItem ++ pre.filterMap (glueLeftItem (inSlot r)) : CellList α γ)
      (post.filterMap (glueLeftItem (inSlot r))) (2 * a) (2 * b) la lb
      (w.map (Prod.map (2 * ·) id)) (by simpa using hw) hla (by simpa using hlast)
    have hsf := hterm t ht
    simp only [List.filterMap_append, List.filterMap_cons, glueLeftItem, List.map_cons,
      List.map_nil, Prod.map_apply, id_eq, ← List.append_assoc] at hsf hrel ⊢
    refine (chainClass_eq_of_relation K d hsf hrel).trans ?_
    rw [Int.cast_zero]
    exact zero_smul K (A := SurfaceChains K d α γ) _
  | unitAtAnnulus pre post a b la lb c v w hv hla hlast =>
    refine hzero fun t ht => ?_
    have hn := hl.annulus_perm.nodup_iff.2 (List.nodup_finRange _)
    have hword : annulusWord
        (pre ++ .disc [(b, lb)] :: .edge a b :: .annulus c (v ++ (a, la) :: w) :: post :
          CellList α β) c = v ++ (a, la) :: w := by
      have hpre : ∀ x ∈ pre, x.annulusIndex ≠ some c := fun x hx he => by
        simp only [List.filterMap_append, List.filterMap_cons, CellItem.annulusIndex,
          List.nodup_append] at hn
        exact hn.2.2 c (List.mem_filterMap.2 ⟨x, hx, he⟩) c List.mem_cons_self rfl
      rw [annulusWord, List.find?_append, List.find?_eq_none.2 fun x hx => by
        simpa using hpre x hx]
      simp [CellItem.annulusIndex, CellItem.word]
    have hinner := hasInnerSlot_of_mem_glueRight hr (fun i z hz => even_of_mem_pairWord hz)
      (List.nodup_finRange _) (List.mem_finRange c) (a := 2 * a) (by
        obtain ⟨z, v, rfl⟩ := List.exists_cons_of_ne_nil hv
        rw [pairWord, hword]
        simp) ht
    simp only [List.filterMap_append, List.filterMap_cons, glueLeftItem, List.map_cons,
      List.map_nil, Prod.map_apply, id_eq, ← List.append_assoc]
    refine chainClass_unit_inner ?_
    obtain ⟨z, hz, hz'⟩ := (isRightState_of_mem_glueRight hr
      (fun i z hz => even_of_mem_pairWord hz) (List.nodup_finRange _) ht).hasInnerSlot hinner
    exact ⟨z, List.mem_append_left _ hz, hz'⟩

end CellList

end ChainFactorization
