import Canon.Bridge.Proofs.Diagram.SlicedBeads

/-!
# The bottom tangle diagram of a sliced word and its universal invariant

A word of a bottom tangle, with the directions of its components, is a bottom tangle diagram of
slices. Its universal invariant is the sum, over a summand of the element of each crossing, of
the tensors of the products of the beads along the components.

## Main definitions

* `Diagram.Sliced.keySum`: a sum over a summand at each crossing among given pieces.
* `Diagram.Sliced.IsBottomTangle.toDiagram`: the bottom tangle diagram of a word.

## Main results

* `Diagram.Sliced.exists_strands_addWord`: the segments and the words of the pieces at the top of
  a word of slices.
* `Diagram.Sliced.IsBottomTangle.readFrom_decorate_toDiagram`: the decorated diagram as a sum.
* `Diagram.Sliced.IsBottomTangle.universalInvariant_toDiagram`: the universal invariant as a sum.
-/

noncomputable section

namespace Diagram

namespace Sliced

open Canon Canon.BeadCalculus Canon.SlicedTangle Canon.SlicedTangle.StrandTrace
open scoped TensorProduct

section KeySum

variable {ι H M M' : Type*} [AddCommMonoid M] [AddCommMonoid M'] (S : Bool → Finset ι)
  (x y : Bool → ι → H)

/-- The sum of `F` over the choices of a summand `x o e ⊗ y o e` at each crossing among the
pieces, `o` telling whether it is a `crossPos`. -/
def keySum : List Piece → ((ℕ × ℕ → H × H) → M) → (ℕ × ℕ → H × H) → M
  | [], F, φ => F φ
  | P :: l, F, φ =>
    match P.kind with
    | Elementary.crossPos =>
      ∑ e ∈ S true, keySum l F (Function.update φ P.key (x true e, y true e))
    | Elementary.crossNeg =>
      ∑ e ∈ S false, keySum l F (Function.update φ P.key (x false e, y false e))
    | _ => keySum l F φ

/-- Additive maps pass through the sum. -/
theorem map_keySum (g : M →+ M') (F : (ℕ × ℕ → H × H) → M) :
    ∀ (l : List Piece) (φ : ℕ × ℕ → H × H),
      g (keySum S x y l F φ) = keySum S x y l (fun φ' => g (F φ')) φ
  | [], _ => rfl
  | P :: l, φ => by
    obtain ⟨j, s, e, r⟩ := P
    cases e <;> simp [keySum, map_sum, map_keySum g F l]

end KeySum

variable {T : List (List Elementary)} {m : ℕ}

/-- The line ends split at a point given with its direction. -/
theorem exists_lineEnds_eq_cons {κ : Type*} {s t : List (TangleEnd κ)}
    (p : StrandTrace s t) {l r : List (TangleEnd κ)} {a : TangleEnd κ}
    (ht : t = l ++ ([a] ++ r)) :
    ∃ (i : Fin p.numPieces) (A B : List (Fin p.numPieces × Bool)),
      lineEnds p = A ++ (i, a.2) :: B ∧ A.length = l.length := by
  subst ht
  obtain ⟨i, hi⟩ := lineEnds_eq_cons l r a p
  exact ⟨i, _, _, hi, by simp [length_lineEnds]⟩

/-- Along the slices of a chain of pieces the numbered pieces keep segments, and their formal
words stay the products of the beads along these, summed over the summands at the crossings. -/
theorem exists_strands_addWord.{u₁, u₂, u₃} (hT : IsBottomTangle T m) {bp : List (ℕ × ℕ)}
    {s : List (TangleEnd Unit)} :
    ∀ (l : List Piece) {L L' : List (ℕ × ℕ)}, IsPieceChain L l L' → (∀ P ∈ l, P.Mem T) →
      (l.map Piece.key).Nodup →
      ∀ {t u : List (TangleEnd Unit)} {w : List (Slice Unit (NoCoupon Unit))},
        t = L.map (pointDir T m) → w = toSlices (pointDir T m) l → ∀ (h : IsPath t w u)
          (p : StrandTrace s t) (σ : Fin p.numPieces → Strand),
          Strands T m (lineEnds p ++ lineBottom p) (L ++ bp) σ →
          ∃ σ' : Fin (StrandTrace.addWord w h p).numPieces → Strand,
            Strands T m (lineEnds (StrandTrace.addWord w h p) ++
              lineBottom (StrandTrace.addWord w h p)) (L' ++ bp) σ' ∧
            ∀ {k : Type u₁} {H : Type u₂} {ι : Type u₃} [CommRing k] [Ring H] [Algebra k H]
              (D : BeadData k H) (S : Bool → Finset ι)
              (x y : Bool → ι → H) (φ : ℕ × ℕ → H × H) (f : Fin p.numPieces → TensorAlgebra k H),
              (∀ φ', (∀ c, c ∉ l.map Piece.key → φ' c = φ c) → D.Agree T φ' σ f) →
              labelSum D.leg D.cup D.cap S x y w h p f =
                keySum S x y l (fun φ' => PiTensorProduct.tprod k fun i =>
                  D.word T φ' (σ' i).seg) φ := by
  intro l
  induction l with
  | nil =>
    intro L L' hL _ _ t u w _ hw h p σ hs
    obtain rfl : L = L' := hL
    obtain rfl : w = [] := hw
    obtain rfl : t = u := h
    refine ⟨σ, hs, fun {k H ι} _ _ _ D S x y φ f hf => ?_⟩
    exact congrArg (PiTensorProduct.tprod k) (funext (hf φ fun c _ => rfl))
  | cons P l ih =>
    intro L L' hL hmem hnd t u w ht hw h p σ hs
    obtain ⟨rfl, hL⟩ := hL
    have hP := hmem P List.mem_cons_self
    have hmem' : ∀ Q ∈ l, Q.Mem T := fun Q hQ => hmem Q (List.mem_cons_of_mem _ hQ)
    rw [List.map_cons, List.nodup_cons] at hnd
    have hpath := P.isPath_slices (hT.oriented hP)
    have hcross : ∀ o : Bool, P.kind = (if o then Elementary.crossPos else Elementary.crossNeg) →
        P.slices (pointDir T m) = [⟨P.leftPoints.map (pointDir T m),
          .crossing (pointDir T m (P.lowerPoint 0)) (pointDir T m (P.lowerPoint 1)) o,
          P.rightPoints.map (pointDir T m)⟩] := fun o ho => by
      cases o <;> simp [Piece.slices, Piece.gen, ho]
    rcases hk : P.kind with _ | _ | _ | _ | _
    case id =>
      have hnone : P.slices (pointDir T m) = [] := by simp [Piece.slices, Piece.gen, hk]
      rw [hnone] at hpath
      have hba : P.below.map (pointDir T m) = P.above.map (pointDir T m) := hpath
      obtain ⟨i, A, B, hE, hA⟩ := exists_lineEnds_eq_cons p
        (l := P.leftPoints.map (pointDir T m)) (a := pointDir T m (P.lowerPoint 0))
        (r := P.rightPoints.map (pointDir T m))
        (ht.trans (by simp [Piece.below, hk, Elementary.ends]))
      obtain ⟨σ₁, hs₁, hf₁⟩ := strands_id hT hP hk (i := i) (A := A) (B := B ++ lineBottom p)
        (E := lineEnds p ++ lineBottom p) (by rw [hE, List.append_assoc]; rfl)
        (by simpa using hA) hs
      obtain ⟨σ', hs', hf'⟩ := ih hL hmem' hnd.2 (ht.trans hba)
        (by rw [hw]; simp [toSlices, hnone]) h p σ₁ hs₁
      refine ⟨σ', hs', fun {k H ι} _ _ _ D S x y φ f hf => ?_⟩
      rw [keySum]
      simp only [hk]
      exact hf' D S x y φ f fun φ' hφ' => hf₁ D φ' f (hf φ' fun c hc => hφ' c fun hc' =>
        hc (List.mem_cons_of_mem _ hc'))
    case max =>
      have hone : P.slices (pointDir T m) = [⟨P.leftPoints.map (pointDir T m),
          .cap (pointDir T m (P.lowerPoint 0)), P.rightPoints.map (pointDir T m)⟩] := by
        simp [Piece.slices, Piece.gen, hk]
      rw [hone] at hpath
      obtain rfl : w = ⟨P.leftPoints.map (pointDir T m), .cap (pointDir T m (P.lowerPoint 0)),
          P.rightPoints.map (pointDir T m)⟩ :: toSlices (pointDir T m) l :=
        hw.trans (by simp [toSlices, hone])
      obtain ⟨h₁, h₂⟩ := h
      cases h₁
      obtain ⟨σ₁, hs₁, hf₁⟩ := strands_cap hT hP hk p hs
      obtain ⟨σ', hs', hf'⟩ := ih hL hmem' hnd.2 hpath.2 rfl h₂ (StrandTrace.addCap _ _ _ p) σ₁ hs₁
      refine ⟨σ', hs', fun {k H ι} _ _ _ D S x y φ f hf => ?_⟩
      rw [keySum]
      simp only [hk]
      exact hf' D S x y φ _ fun φ' hφ' => hf₁ D φ' f (hf φ' fun c hc => hφ' c fun hc' =>
        hc (List.mem_cons_of_mem _ hc'))
    case min =>
      have hone : P.slices (pointDir T m) = [⟨P.leftPoints.map (pointDir T m),
          .cup (pointDir T m (P.upperPoint 0)), P.rightPoints.map (pointDir T m)⟩] := by
        simp [Piece.slices, Piece.gen, hk]
      rw [hone] at hpath
      obtain rfl : w = ⟨P.leftPoints.map (pointDir T m), .cup (pointDir T m (P.upperPoint 0)),
          P.rightPoints.map (pointDir T m)⟩ :: toSlices (pointDir T m) l :=
        hw.trans (by simp [toSlices, hone])
      obtain ⟨h₁, h₂⟩ := h
      cases h₁
      obtain ⟨σ₁, hs₁, hf₁⟩ := strands_cup hT hP hk p hs
      obtain ⟨σ', hs', hf'⟩ := ih hL hmem' hnd.2 hpath.2 rfl h₂ (StrandTrace.addCup _ _ _ p) σ₁ hs₁
      refine ⟨σ', hs', fun {k H ι} _ _ _ D S x y φ f hf => ?_⟩
      rw [keySum]
      simp only [hk]
      exact hf' D S x y φ _ fun φ' hφ' => hf₁ D φ' f (hf φ' fun c hc => hφ' c fun hc' =>
        hc (List.mem_cons_of_mem _ hc'))
    all_goals
      obtain ⟨o, hko⟩ : ∃ o : Bool,
          P.kind = if o then Elementary.crossPos else Elementary.crossNeg :=
        ⟨P.kind == Elementary.crossPos, by rw [hk]; rfl⟩
      have hone := hcross o hko
      rw [hone] at hpath
      obtain rfl : w = ⟨P.leftPoints.map (pointDir T m),
          .crossing (pointDir T m (P.lowerPoint 0)) (pointDir T m (P.lowerPoint 1)) o,
          P.rightPoints.map (pointDir T m)⟩ :: toSlices (pointDir T m) l :=
        hw.trans (by simp [toSlices, hone])
      obtain ⟨h₁, h₂⟩ := h
      cases h₁
      obtain ⟨σ₁, hs₁, hf₁⟩ := strands_crossing hT hP o hko p hs
      obtain ⟨σ', hs', hf'⟩ := ih hL hmem' hnd.2 hpath.2 rfl h₂ (StrandTrace.addCrossing _ _ _ _ p)
        σ₁ hs₁
      refine ⟨σ', hs', fun {k H ι} _ _ _ D S x y φ f hf => ?_⟩
      rw [keySum]
      simp only [hk]
      cases o <;> first
        | exact absurd (hk.symm.trans hko) (by decide)
        | skip
      refine Finset.sum_congr rfl fun e _ => hf' D S x y _ _ fun φ' hφ' => ?_
      have hkey := (hφ' P.key hnd.1).trans (Function.update_self _ _ _)
      have := hf₁ D φ' f (hf φ' fun c hc => by
        rw [hφ' c fun hc' => hc (List.mem_cons_of_mem _ hc'), Function.update_of_ne]
        exact fun hc' => hc (hc' ▸ List.mem_cons_self))
      rw [hkey] at this
      exact this

/-- The ends of a bottom line of `n` arcs. -/
theorem flatten_replicate_arc (n : ℕ) :
    (List.replicate n [((), false), ((), true)]).flatten =
      (List.range (2 * n)).map fun q => ((), decide (q % 2 = 1)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ', List.flatten_concat, ih, show 2 * (n + 1) = 2 * n + 1 + 1 by omega,
      List.range_succ, List.range_succ]
    simp [Nat.mul_mod_right, Nat.add_mod]

namespace IsBottomTangle

variable (hT : IsBottomTangle T m)

include hT

/-- The directions at the bottom line. -/
theorem pointDir_bottom :
    (linePoints T.length (2 * m)).map (pointDir T m) =
      (List.replicate m [((), false), ((), true)]).flatten := by
  rw [flatten_replicate_arc, linePoints, List.map_map]
  refine List.map_congr_left fun q hq => ?_
  rw [List.mem_range] at hq
  obtain ⟨h₁, h₂⟩ := hT.lineUp_bottom (j := q / 2) (by omega)
  rcases Nat.mod_two_eq_zero_or_one q with hq2 | hq2
  · rw [show 2 * (q / 2) = q by omega] at h₁
    simp [pointDir, h₁, hq2]
  · rw [show 2 * (q / 2) + 1 = q by omega] at h₂
    simp [pointDir, h₂, hq2]

/-- The slices of the word lead from the bottom line of `m` arcs to the empty line. -/
theorem isPath_slices :
    IsPath ((List.replicate m [((), false), ((), true)]).flatten)
      (toSlices (pointDir T m) (wordPieces 0 T)) [] := by
  have h := isPath_toSlices (isPieceChain_wordPieces T 0 (2 * m) 0 hT.1) fun P hP =>
    hT.oriented (mem_of_mem_wordPieces hP)
  simpa [linePoints, hT.pointDir_bottom.symm] using h

/-- The sliced diagram of a word. -/
def sliced :
    SlicedTangle Unit (NoCoupon Unit) ((List.replicate m [((), false), ((), true)]).flatten) [] :=
  ⟨toSlices (pointDir T m) (wordPieces 0 T), hT.isPath_slices⟩

/-- The numbered pieces at the top of the diagram are the components: the piece at the right end
point of a component has the entrances of the component as its segment. -/
theorem exists_strands_sliced.{u₁, u₂, u₃} :
    ∃ σ : Fin hT.sliced.strandTrace.numPieces → Strand,
      Strands T m (lineEnds hT.sliced.strandTrace ++ lineBottom hT.sliced.strandTrace)
        (linePoints T.length (2 * m)) σ ∧
      ∀ {k : Type u₁} {H : Type u₂} {ι : Type u₃} [CommRing k] [Ring H] [Algebra k H]
        (D : BeadData k H) (cr : Bool → H ⊗[k] H) (S : Bool → Finset ι)
        (x y : Bool → ι → H)
        (_ : ∀ o, cr o = ∑ e ∈ S o, x o e ⊗ₜ[k] y o e) (φ : ℕ × ℕ → H × H),
        decorate D.leg cr D.cup D.cap hT.sliced = keySum S x y (wordPieces 0 T)
          (fun φ' => PiTensorProduct.tprod k fun i => D.word T φ' (σ i).seg) φ := by
  set s := (List.replicate m [((), false), ((), true)]).flatten with hs
  have hlen : s.length = 2 * m := by simp [hs, Nat.mul_comm]
  have hdir : ∀ j : Fin s.length, s.get j = pointDir T m (T.length, j.1) := fun j => by
    simp [List.get_eq_getElem, hs, ← hT.pointDir_bottom, linePoints]
  let σ₀ : Fin (StrandTrace.initial s).numPieces → Strand := fun j =>
    ⟨pointEnt T m (T.length, j.1), pointEnt T m (T.length, j.1), []⟩
  have h₀ : Strands T m (lineEnds (StrandTrace.initial s) ++ lineBottom (StrandTrace.initial s))
      (linePoints T.length (2 * m) ++ linePoints T.length (2 * m)) σ₀ := by
    refine ⟨?_, fun e => ?_, ?_, fun i => rfl⟩
    · rw [List.length_append, length_lineEnds, lineBottom, List.length_ofFn]
      exact (two_mul _).symm
    · obtain ⟨i, b⟩ := e
      by_cases hb : b = (s.get i).2
      · exact List.mem_append_left _ (List.mem_ofFn.2 ⟨i, by subst hb; rfl⟩)
      · exact List.mem_append_right _ (List.mem_ofFn.2 ⟨i, by
          rw [Bool.eq_not_of_ne hb]; rfl⟩)
    · refine (forall₂_append_iff_and (by simp [length_lineEnds, linePoints, hlen])).2 ⟨?_, ?_⟩ <;>
        refine List.forall₂_iff_get.2 ⟨by simp [length_lineEnds, lineBottom, linePoints, hlen],
          fun i h₁ h₂ => ?_⟩ <;>
        simp [lineEnds, lineBottom, linePoints, Strand.endAt, σ₀, StrandTrace.initial,
          StrandTrace.top, StrandTrace.bottom]
  obtain ⟨σ, hσ, hf⟩ := exists_strands_addWord.{u₁, u₂, u₃} hT (wordPieces 0 T)
    (isPieceChain_wordPieces T 0 (2 * m) 0 hT.1) (fun P hP => mem_of_mem_wordPieces hP)
    (nodup_key_wordPieces T 0) (t := s) (by rw [Nat.zero_add]; exact hT.pointDir_bottom.symm)
    (rfl : hT.sliced.slices = _) hT.sliced.isPath (StrandTrace.initial s) σ₀
    (by rw [Nat.zero_add]; exact h₀)
  refine ⟨σ, hσ, fun {k H ι} _ _ _ D cr S x y hxy φ => ?_⟩
  exact (addWord_elementary D.leg cr D.cup D.cap S x y hxy _ _ _ _).trans
    (hf D S x y φ _ fun φ' _ i => by simp [σ₀, BeadData.word])

/-- The piece at the right end point of a component. -/
theorem strand_bottom {σ : Fin hT.sliced.strandTrace.numPieces → Strand}
    (hσ : Strands T m (lineEnds hT.sliced.strandTrace ++ lineBottom hT.sliced.strandTrace)
      (linePoints T.length (2 * m)) σ) (i : Fin m)
    (h₀ : 2 * i.1 < ((List.replicate m [((), false), ((), true)]).flatten).length)
    (h₁ : 2 * i.1 + 1 < ((List.replicate m [((), false), ((), true)]).flatten).length) :
    hT.sliced.strandTrace.bottom ⟨2 * i.1, h₀⟩ = hT.sliced.strandTrace.bottom ⟨2 * i.1 + 1, h₁⟩ ∧
      (σ (hT.sliced.strandTrace.bottom ⟨2 * i.1 + 1, h₁⟩)).start =
        (T.length - 1, false, 2 * i.1 + 1) ∧
      (σ (hT.sliced.strandTrace.bottom ⟨2 * i.1 + 1, h₁⟩)).seg =
        orbit T (T.length - 1, false, 2 * i.1 + 1) := by
  have hline : lineEnds hT.sliced.strandTrace = [] := List.eq_nil_of_length_eq_zero (length_lineEnds hT.sliced.strandTrace)
  have hends := hσ.ends
  rw [hline, List.nil_append, List.forall₂_iff_get] at hends
  have hget : ∀ (q : ℕ) (hq : q < ((List.replicate m [((), false), ((), true)]).flatten).length),
      (σ ((hT.sliced.strandTrace).bottom ⟨q, hq⟩)).endAt (decide (q % 2 = 0)) =
        (if q % 2 = 0 then (T.length, true, q) else (T.length - 1, false, q)) := by
    intro q hq
    have hq' : q < 2 * m := by simpa [Nat.mul_comm] using hq
    have := hends.2 q (by simpa [lineBottom] using hq) (by simpa [linePoints] using hq')
    simp only [lineBottom, List.get_eq_getElem, List.getElem_ofFn, linePoints, List.getElem_map,
      List.getElem_range] at this
    have hd : ((List.replicate m [((), false), ((), true)]).flatten)[q] =
        ((), decide (q % 2 = 1)) := by simp [flatten_replicate_arc]
    have hu : lineUp T m T.length q = decide (q % 2 = 1) := by
      have := List.getElem_of_eq hT.pointDir_bottom.symm hq
      rw [hd] at this
      simpa [linePoints, pointDir] using this.symm
    rw [hd] at this
    rcases Nat.mod_two_eq_zero_or_one q with h | h <;>
      simpa [pointEnt, hu, h] using this
  have e1 : (σ ((hT.sliced.strandTrace).bottom ⟨2 * i.1 + 1, h₁⟩)).start = (T.length - 1, false, 2 * i.1 + 1) := by
    have := hget (2 * i.1 + 1) h₁
    simpa [Strand.endAt, Nat.add_mod] using this
  -- the piece stops at an even bottom point
  set c := (hT.sliced.strandTrace).bottom ⟨2 * i.1 + 1, h₁⟩ with hc
  have hstop : (c, true) ∈ lineBottom hT.sliced.strandTrace := by
    simpa [hline] using hσ.mem (c, true)
  obtain ⟨j, hj⟩ := List.mem_ofFn.1 hstop
  obtain ⟨hj₁, hj₂⟩ := Prod.mk.inj hj
  have hjev : j.1 % 2 = 0 := by
    have hj₂' : (!(((List.replicate m [((), false), ((), true)]).flatten).get j).2) = true := hj₂
    simpa [List.get_eq_getElem, flatten_replicate_arc] using hj₂'
  have hjs := hget j.1 j.2
  rw [show (hT.sliced.strandTrace).bottom ⟨j.1, j.2⟩ = c from hj₁, if_pos hjev] at hjs
  have hstop' : (σ c).stop = (T.length, true, j.1) := by
    simpa [Strand.endAt, hjev] using hjs
  have hseg := hσ.segs c
  rw [e1, hstop'] at hseg
  obtain ⟨hseg', he⟩ := hT.eq_orbit_of_isSegment i.2 hseg le_rfl
  have hji : j = ⟨2 * i.1, h₀⟩ := Fin.ext (by simpa using he)
  refine ⟨?_, e1, hseg'⟩
  rw [← hji]
  exact hj₁

/-- The right end points give all the pieces, once each. -/
theorem bijective_bottom :
    Function.Bijective fun i : Fin m =>
      hT.sliced.strandTrace.bottom ⟨2 * i.1 + 1, by have := i.2; simp; omega⟩ := by
  obtain ⟨σ, hσ, -⟩ := hT.exists_strands_sliced.{0, 0, 0}
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun i j hij => ?_, ?_⟩
  · have hi := (hT.strand_bottom hσ i (by have := i.2; simp; omega)
      (by have := i.2; simp; omega)).2.1
    have hj := (hT.strand_bottom hσ j (by have := j.2; simp; omega)
      (by have := j.2; simp; omega)).2.1
    simp only at hij
    rw [hij, hj] at hi
    exact Fin.ext (by simpa using hi.symm)
  · have := hσ.length
    simp [length_lineEnds, lineBottom, StrandTrace.numPieces] at this ⊢
    omega

/-- The bottom tangle diagram of a word. -/
def toDiagram : BottomTangleDiagram m where
  diagram := hT.sliced
  bijective_component := hT.bijective_bottom
  component_pair i := by
    obtain ⟨σ, hσ, -⟩ := hT.exists_strands_sliced.{0, 0, 0}
    exact (hT.strand_bottom hσ i _ _).1

/-- The value read from the decorated diagram of a word, in any algebra: the sum, over a summand
at each crossing, of the tensors of the products of the beads along the components. -/
theorem readFrom_decorate_toDiagram {k H ι : Type*} [CommRing k] [Ring H] [Algebra k H]
    (D : BeadData k H) (cr : Bool → H ⊗[k] H) (S : Bool → Finset ι) (x y : Bool → ι → H)
    (hxy : ∀ o, cr o = ∑ e ∈ S o, x o e ⊗ₜ[k] y o e) (φ : ℕ × ℕ → H × H) :
    PiTensorProduct.reindex k (fun _ => H) (Equiv.ofBijective _ hT.toDiagram.bijective_component).symm
      (PiTensorProduct.map (fun _ => readFrom 0)
        (decorate D.leg cr D.cup D.cap hT.toDiagram.diagram)) =
      keySum S x y (wordPieces 0 T) (fun φ' => PiTensorProduct.tprod k fun i : Fin m =>
        readFrom 0 (D.word T φ' (orbit T (T.length - 1, false, 2 * i.1 + 1)))) φ := by
  obtain ⟨σ, hσ, hf⟩ := hT.exists_strands_sliced
  rw [show decorate D.leg cr D.cup D.cap hT.toDiagram.diagram = _ from hf D cr S x y hxy φ]
  show ((PiTensorProduct.reindex k _ _).toLinearMap.comp
    (PiTensorProduct.map fun _ => readFrom 0)).toAddMonoidHom _ = _
  refine (map_keySum S x y _ _ _ _).trans ?_
  refine congrArg (keySum S x y _ · φ) (funext fun φ' => ?_)
  refine ((congrArg (PiTensorProduct.reindex k (fun _ => H) _)
    (PiTensorProduct.map_tprod (fun _ => readFrom 0) _)).trans
      (PiTensorProduct.reindex_tprod _ _)).trans ?_
  exact congrArg (PiTensorProduct.tprod k) (funext fun i =>
    congrArg (fun l => readFrom 0 (D.word T φ' l)) (hT.strand_bottom hσ i
      (by have := i.2; simp; omega) _).2.2)

/-- The universal invariant of the diagram of a word is the sum, over a summand at each crossing,
of the tensors of the products of the beads along the components. -/
theorem universalInvariant_toDiagram {k H ι : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]
    {R : H ⊗[k] H} {v : H} (hv : IsRibbonElement R v) (S : Bool → Finset ι) (x y : Bool → ι → H)
    (hxy : ∀ o, crossingElement hv o = ∑ e ∈ S o, x o e ⊗ₜ[k] y o e) (φ : ℕ × ℕ → H × H) :
    Canon.universalInvariant hv hT.toDiagram = keySum S x y (wordPieces 0 T)
      (fun φ' => PiTensorProduct.tprod k fun i : Fin m =>
        readFrom 0 (beadWord hv T φ' (orbit T (T.length - 1, false, 2 * i.1 + 1)))) φ :=
  hT.readFrom_decorate_toDiagram (BeadData.ofRibbon hv) (crossingElement hv) S x y hxy φ

end IsBottomTangle

end Sliced

end Diagram

end
