/-
Cancellation inside one cube, and functionals on a part of it, checked on codes.
-/
import Canon.Knot.BallSurface.Proofs.Khovanov.CircleCancellation
import Canon.Knot.BallSurface.Proofs.Khovanov.FunctionalCode

/-!
# Parts of the cube on codes

A part is given by the masks of its resolved crossings and of those with the `1`-smoothing.  A
cancellation step is checked on numbers, and so is a functional modulo two on the last part, so a
class of a diagram with many crossings needs a functional on a part with few.

## Main results

* `FarFloer.HaydenSundberg.isPartBoundary_of_cancelStep`.
* `FarFloer.HaydenSundberg.not_isPartBoundary_of_partFunctional`.
-/

noncomputable section

open Canon Canon.LinkHomology Function
open Canon.LinkHomology.KhovanovGenerator (differentialCoeff edgeCoeff)

namespace FarFloer.HaydenSundberg

/-- The crossings of a mask. -/
def maskSet (n m : ℕ) : Finset (Fin n) := Finset.univ.filter fun i => m.testBit i

/-- The state `B` resolves the crossings of `mS` as `mE` does. -/
def inPartCode (mS mE B : ℕ) : Bool := Nat.beq (Nat.land (Nat.xor B mE) mS) 0

/-- The terms of a chain with the opposite signs. -/
def negTerms (L : List (Code × ℤ)) : List (Code × ℤ) := L.map fun u => (u.1, -1 * u.2)

/-- The cancellation at `a`, `b` and the circle through slot `i` of `a`: the masks fit, `U` is in
the part, and `V` less the differential of `U` is zero where the circle carries `x` and equals
`V'` on the smaller part. -/
def cancelStep (E n f mS mE a b i : ℕ) (U V V' : List (Code × ℤ)) : Bool :=
  let mS' := mS ||| 2 ^ a ||| 2 ^ b
  let c := circleMask E n (mE ||| 2 ^ a) (4 * a + i)
  decide (mS < 2 ^ n) && decide (mE < 2 ^ n) && !mS.testBit a && !mE.testBit a &&
    !mS.testBit b && !mE.testBit b && !c.testBit (4 * a + (i + 2) % 4) &&
    (List.range (4 * n)).all (fun s => !c.testBit s || mS'.testBit (s / 4)) &&
    U.all (fun t => inPartCode mS mE t.1.1) &&
    (differentialTerms E n f U).any fun L =>
      sumsToZero ((V ++ negTerms L).filter fun t =>
        inPartCode mS' (mE ||| 2 ^ a) t.1.1 && !t.1.2.testBit (4 * a + i)) &&
      sumsToZero ((V ++ negTerms L ++ negTerms V').filter fun t =>
        inPartCode mS' (mE ||| 2 ^ b) t.1.1)

/-- The generators of the part whose differential meets the groups, as a trie: `as` lists the
crossings that are not resolved. -/
def partTrie (E n f : ℕ) (as : List ℕ) : List (ℕ × List ℕ) → Option StateTrie
  | [] => some .empty
  | G :: Gs =>
    if isValidGroup E n f G then
      (partTrie E n f as Gs).bind (groupTrie E n f G as)
    else none

variable {R : Type*} [CommRing R]

theorem mem_maskSet {n m : ℕ} {i : Fin n} : i ∈ maskSet n m ↔ m.testBit i = true := by
  simp [maskSet]

theorem maskSet_or_two_pow {n m : ℕ} (i : Fin n) :
    maskSet n (m ||| 2 ^ (i : ℕ)) = insert i (maskSet n m) := by
  ext j
  simp [mem_maskSet, Nat.testBit_two_pow, Fin.val_inj, eq_comm (a := i), or_comm]

theorem inPartCode_iff {n mS mE m : ℕ} {B : Finset (Fin n)} (hS : mS < 2 ^ n)
    (hB : IsStateMask B m) :
    inPartCode mS mE m = true ↔ InPart (maskSet n mS) (maskSet n mE) B := by
  show Nat.beq ((m ^^^ mE) &&& mS) 0 = true ↔ _
  rw [Nat.beq_eq]
  constructor
  · intro h c hc
    have := congrArg (Nat.testBit · c) h
    simp only [Nat.testBit_and, Nat.testBit_xor, mem_maskSet.1 hc, Bool.and_true,
      Nat.zero_testBit, hB.testBit_eq c] at this
    rw [mem_maskSet]
    revert this
    cases mE.testBit c <;> simp
  · intro h
    refine Nat.eq_of_testBit_eq fun i => ?_
    rw [Nat.zero_testBit, Nat.testBit_and, Nat.testBit_xor]
    by_cases hs : mS.testBit i = true
    swap
    · simp [hs]
    have hi : i < n := by
      by_contra hn
      rw [Nat.testBit_lt_two_pow (hS.trans_le (Nat.pow_le_pow_right two_pos (not_lt.1 hn)))] at hs
      exact Bool.false_ne_true hs
    have := h ⟨i, hi⟩ (mem_maskSet.2 hs)
    rw [mem_maskSet] at this
    simp only [hB.testBit_eq ⟨i, hi⟩]
    revert this
    cases mE.testBit i <;> simp +contextual

theorem coefficientOf_filter {P : Code × ℤ → Bool} {Q : Code → Bool}
    (hPQ : ∀ t, P t = Q t.1) (L : List (Code × ℤ)) {k : Code} (hk : Q k = true) :
    coefficientOf (L.filter P) k = coefficientOf L k := by
  simp only [coefficientOf, List.filter_filter]
  refine congrArg List.sum (congrArg _ (List.filter_congr fun t _ => ?_))
  by_cases e : t.1 = k <;> simp [e, hPQ, hk]

theorem codeChain_eq_zero_of_filter {D : UnorientedDiagram} {P : Code × ℤ → Bool}
    {Q : Code → Bool} (hPQ : ∀ t, P t = Q t.1) {L : List (Code × ℤ)}
    (h : sumsToZero (L.filter P) = true) {g : KhovanovGenerator D}
    (hg : Q (generatorCode g) = true) : codeChain R D L g = 0 := by
  have := congrFun (codeChain_eq_zero (R := R) (D := D) h) g
  simpa [codeChain, coefficientOf_filter hPQ L hg] using this

theorem codeChain_negTerms (D : UnorientedDiagram) (L : List (Code × ℤ)) :
    codeChain R D (negTerms L) = -codeChain R D L :=
  funext fun g => by
    rw [negTerms, Pi.neg_apply, codeChain, codeChain, coefficientOf_map_scale, Int.cast_mul,
      Int.cast_neg, Int.cast_one, neg_one_mul]

variable {D : LinkDiagram}

/-- **One cancellation on codes.** -/
theorem isPartBoundary_of_cancelStep {E mS mE mT mF : ℕ}
    (hE : ReadsEdges D.toUnorientedDiagram E)
    (hD : D.IsPlanar) (a b : Fin D.numCrossings) (i : Fin 4) (hab : a ≠ b) (hi : i = 0 ∨ i = 2)
    {U V V' : List (Code × ℤ)} (hT : mS ||| 2 ^ (a : ℕ) ||| 2 ^ (b : ℕ) = mT)
    (hF : mE ||| 2 ^ (b : ℕ) = mF)
    (h : cancelStep E D.numCrossings D.numFreeCircles mS mE a b i U V V' = true)
    (hz : IsPartBoundary R D.toUnorientedDiagram (maskSet _ mS) (maskSet _ mE)
      (codeChain R D.toUnorientedDiagram V)) :
    IsPartBoundary R D.toUnorientedDiagram (maskSet _ mT) (maskSet _ mF)
      (codeChain R D.toUnorientedDiagram V') := by
  classical
  subst hT hF
  set mS' := mS ||| 2 ^ (a : ℕ) ||| 2 ^ (b : ℕ) with hmS'
  simp only [cancelStep, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.all_eq_true,
    Option.any_eq_true, List.mem_range, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hS, hEn⟩, haS⟩, haE⟩, hbS⟩, hbE⟩, happ⟩, hres⟩, hU⟩, L, hL, hx, hlow⟩ :=
    h
  have hpow : ∀ c : Fin D.numCrossings, 2 ^ (c : ℕ) < 2 ^ D.numCrossings := fun c =>
    Nat.pow_lt_pow_right one_lt_two c.2
  have hS' : mS' < 2 ^ D.numCrossings := Nat.or_lt_two_pow (Nat.or_lt_two_pow hS (hpow a)) (hpow b)
  have hsetS : maskSet D.numCrossings mS' = insert a (insert b (maskSet D.numCrossings mS)) := by
    rw [hmS', maskSet_or_two_pow, maskSet_or_two_pow, Finset.insert_comm]
  have hA : IsStateMask (insert a (maskSet D.numCrossings mE)) (mE ||| 2 ^ (a : ℕ)) :=
    ⟨Nat.or_lt_two_pow hEn (hpow a), fun j => by
      rw [← maskSet_or_two_pow]; simp [mem_maskSet]⟩
  set p : Fin D.numCrossings × Fin 4 := (a, i)
  set q : Fin D.numCrossings × Fin 4 := (a, i + 2)
  have hcirc : ∀ x,
      (circleMask E D.numCrossings (mE ||| 2 ^ (a : ℕ)) (slotIndex p)).testBit (slotIndex x) =
      decide (D.circleThrough (insert a (maskSet D.numCrossings mE)) x =
        D.circleThrough (insert a (maskSet D.numCrossings mE)) p) :=
    fun x => isCircleMask_circleMask hE hA (.inl p) (.inl x)
  have C : CutsCircle (D := D.toUnorientedDiagram) (maskSet D.numCrossings mS)
      (maskSet D.numCrossings mE) a b p q := by
    refine ⟨by simp [mem_maskSet, haS, haE], by simp [mem_maskSet, hbS, hbE], hab, ?_,
      fun x hx' => ?_, fun hq => ?_⟩
    · rcases hi with rfl | rfl
      exacts [.inl ⟨rfl, rfl⟩, .inr ⟨rfl, rfl⟩]
    · have h1 := hcirc x
      rw [decide_eq_true hx'] at h1
      have h2 := (hres _ (slotIndex_lt x)).resolve_left fun h' => by
        rw [show 4 * (a : ℕ) + i = slotIndex p from rfl, h1] at h'
        exact Bool.noConfusion h'
      rw [← hsetS, mem_maskSet]
      rwa [show slotIndex x / 4 = (x.1 : ℕ) from by
        show (4 * (x.1 : ℕ) + x.2) / 4 = _; omega] at h2
    · have h1 := hcirc q
      rw [decide_eq_true hq] at h1
      have e : 4 * (a : ℕ) + ((i : ℕ) + 2) % 4 = slotIndex q := rfl
      rw [e, show 4 * (a : ℕ) + i = slotIndex p from rfl, h1] at happ
      exact Bool.noConfusion happ
  have hdu : khovanovDifferential R D (codeChain R D.toUnorientedDiagram U) =
      codeChain R D.toUnorientedDiagram L := khovanovDifferential_codeChain hE hL
  have hstate := fun g : KhovanovGenerator D.toUnorientedDiagram => generatorCode_state g
  have key := C.isPartBoundary_sub hD hz (u := codeChain R D.toUnorientedDiagram U)
    (fun g hg => ?_) (fun g hg hag hbg hgx => ?_)
  · rw [← hsetS, ← maskSet_or_two_pow] at key
    refine key.congr fun g hg => ?_
    have h0 := codeChain_eq_zero_of_filter (R := R) (D := D.toUnorientedDiagram)
      (P := fun t => inPartCode mS' (mE ||| 2 ^ (b : ℕ)) t.1.1)
      (Q := fun k => inPartCode mS' (mE ||| 2 ^ (b : ℕ)) k.1) (fun _ => rfl) hlow (g := g)
      ((inPartCode_iff hS' (hstate g)).2 hg)
    rw [codeChain_append, codeChain_append, codeChain_negTerms, codeChain_negTerms] at h0
    show codeChain R _ V g - khovanovDifferential R D (codeChain R _ U) g = _
    rw [hdu]
    simp only [Pi.add_apply, Pi.neg_apply] at h0
    linear_combination h0
  · have hempty : U.filter (fun t => t.1 = generatorCode g) = [] :=
      List.filter_eq_nil_iff.2 fun t ht e => hg <| (inPartCode_iff hS (hstate g)).1 <| by
        rw [← (of_decide_eq_true e : t.1 = generatorCode g)]
        exact hU t ht
    simp [codeChain, coefficientOf, hempty]
  · have hbit : (generatorCode g).2.testBit (4 * (a : ℕ) + i) = false := by
      have h' := (generatorCode_label g).testBit_eq (.inl p)
      rw [show g.label (D.circleOf g.state (.inl p)) = .x from hgx] at h'
      exact h'.trans (by simp)
    have hpart : InPart (maskSet D.numCrossings mS')
        (maskSet D.numCrossings (mE ||| 2 ^ (a : ℕ))) g.state := by
      rw [hsetS, maskSet_or_two_pow]
      intro e he
      rcases Finset.mem_insert.1 he with rfl | he
      · simp [hag]
      rcases Finset.mem_insert.1 he with rfl | he
      · simp [hbg, C.notMem_b.2, hab.symm]
      · have hne : e ≠ a := fun e' => C.notMem_a.1 (e' ▸ he)
        simp [hg e he, hne]
    have h0 := codeChain_eq_zero_of_filter (R := R) (D := D.toUnorientedDiagram)
      (P := fun t =>
        inPartCode mS' (mE ||| 2 ^ (a : ℕ)) t.1.1 && !t.1.2.testBit (4 * (a : ℕ) + i))
      (Q := fun k => inPartCode mS' (mE ||| 2 ^ (a : ℕ)) k.1 && !k.2.testBit (4 * (a : ℕ) + i))
      (fun _ => rfl) hx (g := g)
      (by simp [hbit, (inPartCode_iff hS' (hstate g)).2 hpart])
    rw [codeChain_append, codeChain_negTerms] at h0
    show _ = khovanovDifferential R D (codeChain R _ U) g
    rw [hdu]
    simp only [Pi.add_apply, Pi.neg_apply] at h0
    linear_combination h0

theorem partTrie_count {E mS mE : ℕ} (hE : ReadsEdges D.toUnorientedDiagram E)
    (h₂ : (2 : R) = 0)
    (hS : mS < 2 ^ D.numCrossings) :
    ∀ (F : List (ℕ × List ℕ)) (t : StateTrie),
      F.all (fun G => inPartCode mS mE G.1) = true →
      partTrie E D.numCrossings D.numFreeCircles
        ((List.range D.numCrossings).filter fun c => !mS.testBit c) F = some t →
      ∃ gs : List (KhovanovGenerator D.toUnorientedDiagram),
        gs.map generatorCode = F.flatMap groupCodes ∧
        ∀ g₁, InPart (maskSet _ mS) (maskSet _ mE) g₁.state →
          ((t.count D.numCrossings (generatorCode g₁).1 (generatorCode g₁).2 : ℕ) : R) =
            (gs.map fun g => differentialCoeff (0 : R) 0 g₁ g).sum
  | [], t, _, h => by
    obtain rfl : StateTrie.empty = t := Option.some.inj h
    exact ⟨[], rfl, fun g₁ _ => by simp [StateTrie.count]⟩
  | (m, os) :: Gs, t, hFP, h => by
    classical
    rw [partTrie] at h
    split at h
    swap
    · simp at h
    next hv =>
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨t₂, ht₂, ht₁⟩ := h
    rw [List.all_cons, Bool.and_eq_true] at hFP
    obtain ⟨B, hB, gs, hgs, hcodes⟩ := exists_generators_of_isValidGroup hE hv
    obtain ⟨gs', hcodes', hsum⟩ := partTrie_count hE h₂ hS Gs t₂ hFP.2 ht₂
    refine ⟨gs ++ gs', by rw [List.map_append, hcodes, hcodes', List.flatMap_cons],
      fun g₁ hg₁ => ?_⟩
    rw [List.map_append, List.sum_append]
    have hos : os = gs.map fun g => (generatorCode g).2 := by
      have := congrArg (List.map Prod.snd) hcodes
      simpa [groupCodes, comp_def] using this.symm
    rw [groupTrie_count hE h₂ g₁ B hB gs hgs _ t₂ t
      (fun c hc => List.mem_range.1 (List.mem_of_mem_filter hc)) (hos ▸ ht₁), hsum g₁ hg₁,
      add_comm]
    congr 1
    -- a crossing of the part changes no state of it
    set as := List.range D.numCrossings with has
    let term : KhovanovGenerator D.toUnorientedDiagram → ℕ → R := fun g c =>
      if hc : c < D.numCrossings then
        (if ⟨c, hc⟩ ∉ g₁.state ∧ g.state = insert ⟨c, hc⟩ g₁.state then
          (-1) ^ (g₁.state.filter fun b => (⟨c, hc⟩ : Fin D.numCrossings) < b).card *
            edgeCoeff (0 : R) 0 ⟨c, hc⟩ g₁ g else 0) else 0
    have hzero : ∀ g ∈ gs, ∀ c, mS.testBit c = true → term g c = 0 := fun g hg c hc => by
      simp only [term]
      split_ifs with hc' H <;> try rfl
      have hmem : (⟨c, hc'⟩ : Fin D.numCrossings) ∈ maskSet _ mS := mem_maskSet.2 hc
      have h1 := ((inPartCode_iff hS hB).1 hFP.1) _ hmem
      rw [← hgs g hg, H.2] at h1
      exact absurd ((hg₁ _ hmem).2 (h1.1 (Finset.mem_insert_self _ _))) H.1
    have key : ∀ g ∈ gs, differentialCoeff (0 : R) 0 g₁ g =
        ((as.filter fun c => !mS.testBit c).map (term g)).sum := fun g hg => by
      rw [differentialCoeff, Finset.sum_fin_eq_sum_range, ← List.toFinset_range,
        List.sum_toFinset _ List.nodup_range, ← has]
      change (as.map (term g)).sum = _
      clear * - hzero hg
      induction as with
      | nil => simp
      | cons c cs ih =>
        rw [List.map_cons, List.sum_cons, ih, List.filter_cons]
        cases hc : mS.testBit c
        · simp
        · simp [hzero g hg c hc]
    rw [List.map_congr_left key]
    generalize as.filter (fun c => !mS.testBit c) = cs
    clear * - cs
    induction gs with
    | nil =>
      refine List.sum_eq_zero fun z hz => ?_
      obtain ⟨c, -, rfl⟩ := List.mem_map.1 hz
      split_ifs <;> simp
    | cons g gs ih =>
      rw [List.map_cons, List.sum_cons, ← ih, ← List.sum_map_add]
      refine congrArg _ (List.map_congr_left fun c _ => ?_)
      by_cases hc : c < D.numCrossings <;> simp [term, hc]

/-- **No boundary in a part, from a functional modulo two.** -/
theorem not_isPartBoundary_of_partFunctional {E mS mE : ℕ}
    (hE : ReadsEdges D.toUnorientedDiagram E) (φ : R →+* ZMod 2) {F : List (ℕ × List ℕ)}
    {V : List (Code × ℤ)} (hS : mS < 2 ^ D.numCrossings)
    (hFP : F.all (fun G => inPartCode mS mE G.1) = true)
    (hF : (partTrie E D.numCrossings D.numFreeCircles
      ((List.range D.numCrossings).filter fun c => !mS.testBit c) F).any StateTrie.allEven = true)
    (hV : parityPairing [F] V % 2 = 1) :
    ¬ IsPartBoundary R D.toUnorientedDiagram (maskSet _ mS) (maskSet _ mE)
      (codeChain R D.toUnorientedDiagram V) := by
  classical
  rintro ⟨u, hu, hd⟩
  obtain ⟨t, ht, heven⟩ := (Option.any_eq_true _ _).1 hF
  obtain ⟨gs, hcodes, hsum⟩ := partTrie_count (R := ZMod 2) hE rfl hS F t hFP ht
  have hcast : ∀ g, φ (codeChain R D.toUnorientedDiagram V g) =
      ((coefficientOf V (generatorCode g) : ℤ) : ZMod 2) := fun g => map_intCast φ _
  have hpair : (gs.map fun g => φ (codeChain R D.toUnorientedDiagram V g)).sum =
      ((parityPairing [F] V : ℤ) : ZMod 2) := by
    simp only [hcast]
    rw [show (fun g => ((coefficientOf V (generatorCode g) : ℤ) : ZMod 2)) =
      (fun k => ((coefficientOf V k : ℤ) : ZMod 2)) ∘ generatorCode from rfl, ← List.map_map,
      hcodes]
    simp only [parityPairing, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      List.flatMap_def, List.map_flatten, List.sum_flatten, Int.cast_list_sum, List.map_map,
      groupCodes, comp_def, coefficientOf]
    refine congrArg List.sum (List.map_congr_left fun G _ => congrArg List.sum
      (List.map_congr_left fun o _ => ?_))
    rw [List.filter_congr fun v _ => show decide (v.1 = (G.1, o)) =
      (Nat.beq v.1.1 G.1 && Nat.beq v.1.2 o) by
        rw [Bool.eq_iff_iff]; simp [Prod.ext_iff, ← Nat.beq_eq]]
  have hzero : (gs.map fun g => φ (codeChain R D.toUnorientedDiagram V g)).sum = 0 := by
    have e : ∀ g ∈ gs, φ (codeChain R D.toUnorientedDiagram V g) =
        ∑ g₁, differentialCoeff (0 : ZMod 2) 0 g₁ g * φ (u g₁) := fun g hg => by
      have hmem : generatorCode g ∈ F.flatMap groupCodes := hcodes ▸ List.mem_map_of_mem hg
      simp only [List.mem_flatMap, groupCodes, List.mem_map] at hmem
      obtain ⟨G, hG, o, -, hGo⟩ := hmem
      rw [← hd g ((inPartCode_iff hS (generatorCode_state g)).1 (by
        rw [← hGo]; exact List.all_eq_true.1 hFP G hG)), bracketDifferential_apply]
      simp only [map_sum, map_mul, map_differentialCoeff]
    rw [List.map_congr_left e,
      show ∀ (s : Finset (KhovanovGenerator D.toUnorientedDiagram))
        (G : KhovanovGenerator D.toUnorientedDiagram →
          KhovanovGenerator D.toUnorientedDiagram → ZMod 2)
        (l : List (KhovanovGenerator D.toUnorientedDiagram)),
        (l.map fun g => ∑ g₁ ∈ s, G g g₁).sum =
          ∑ g₁ ∈ s, (l.map fun g => G g g₁).sum from
      fun s G l => by induction l <;> simp [*, Finset.sum_add_distrib]]
    refine Finset.sum_eq_zero fun g₁ _ => ?_
    rw [List.sum_map_mul_right]
    by_cases hg₁ : InPart (maskSet _ mS) (maskSet _ mE) g₁.state
    · rw [← hsum g₁ hg₁]
      obtain ⟨k, hk⟩ := StateTrie.even_count_of_allEven heven D.numCrossings
        (generatorCode g₁).1 (generatorCode g₁).2
      rw [hk, Nat.cast_add, ← two_mul, show (2 : ZMod 2) = 0 from rfl, zero_mul, zero_mul]
    · rw [hu g₁ hg₁, map_zero, mul_zero]
  rw [hpair, ← ZMod.intCast_mod, show ((2 : ℕ) : ℤ) = 2 from rfl, hV] at hzero
  exact one_ne_zero hzero

end FarFloer.HaydenSundberg

end
