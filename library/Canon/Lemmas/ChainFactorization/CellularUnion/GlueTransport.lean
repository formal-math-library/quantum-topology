import Canon.Lemmas.ChainFactorization.Cellular.GlueRightMap
import Canon.Lemmas.ChainFactorization.CellularUnion.Transport

/-!
# Gluing inside a larger list of items

A pair of cells may sit, with slots and boundaries renamed injectively, inside a larger list whose
other items are out of the way.  Gluing one closed boundary of the pair then has the same terms,
the items in front adding their degree times the number of inserted markers to the exponent.

## Main statements

* `ChainFactorization.insertAfter_transport`: insertions commute with injective renamings.
* `ChainFactorization.CellList.insertAnnulus_transport`: gluing inside a larger list.
-/

universe u

namespace ChainFactorization

open CellItem

variable {L : Type u} {W CI OI OO W' CI' OI' OO' : Type}

namespace CellItem

/-- Changes of words commute with transports. -/
theorem modifyWord_transport (f : ℕ → ℕ) (fW : W → W') (fCI : CI → CI') (fOI : OI → OI')
    (fOO : OO → OO') {u : List (ℕ × Option L) → List (ℕ × Option L)}
    {u' : List (ℕ × Option L) → List (ℕ × Option L)} (x : CellItem L W CI OI OO)
    (h : u' (x.word.map (Prod.map f id)) = (u x.word).map (Prod.map f id)) :
    (x.transport f fW fCI fOI fOO).modifyWord u' =
      (x.modifyWord u).transport f fW fCI fOI fOO := by
  cases x <;> simp [transport, modifyWord] <;> exact h

/-- A transport keeps stability. -/
theorem isStable_transport (f : ℕ → ℕ) (fW : W → W') (fCI : CI → CI') (fOI : OI → OI')
    (fOO : OO → OO') (x : CellItem L W CI OI OO) :
    (x.transport f fW fCI fOI fOO).isStable = x.isStable := by
  cases x <;> simp [transport, isStable]

end CellItem

/-- Membership in renamed slots. -/
theorem mem_map_fst_prodMap {f : ℕ → ℕ} (hf : Function.Injective f) {x : ℕ}
    (w : List (ℕ × Option L)) :
    f x ∈ (w.map (Prod.map f id)).map Prod.fst ↔ x ∈ w.map Prod.fst := by
  rw [List.map_map, show Prod.fst ∘ Prod.map f id = f ∘ (Prod.fst : ℕ × Option L → ℕ) from rfl,
    ← List.map_map]
  exact List.mem_map_of_injective hf

/-- **An insertion commutes with an injective renaming** of slots and boundaries. -/
theorem insertAfter_transport (d : ℤ) {f : ℕ → ℕ} (hf : Function.Injective f) (fW : W → W')
    (fCI : CI → CI') (fOI : OI → OI') (fOO : OO → OO') (x : ℕ) (B : List (ℕ × Option L))
    (g : List (CellItem L W CI OI OO)) :
    insertAfter d (f x) (B.map (Prod.map f id)) (g.map (transport f fW fCI fOI fOO)) =
      ((insertAfter d x B g).1, (insertAfter d x B g).2.map (transport f fW fCI fOI fOO)) := by
  induction g with
  | nil => rfl
  | cons y g ih =>
    by_cases hy : x ∈ y.word.map Prod.fst
    · obtain ⟨p, l, q, hw, hp⟩ := exists_split hy
      rw [List.map_cons, insertAfter_cons_split d B g hw hp,
        insertAfter_cons_split d _ _ (a := p.map (Prod.map f id)) (c := q.map (Prod.map f id))
          (l := l) (by rw [word_transport, hw]; simp) fun h => hp ((mem_map_fst_prodMap hf p).1 h)]
      refine Prod.ext (by simp) ?_
      rw [List.map_cons]
      exact congrArg (· :: _) (modifyWord_transport f fW fCI fOI fOO y (by simp))
    · rw [List.map_cons, insertAfter_cons_of_notMem d B g hy,
        insertAfter_cons_of_notMem d _ _ (by rwa [word_transport, mem_map_fst_prodMap hf]), ih,
        degree_transport]
      simp

/-- Insertions of a family of blocks inside a larger list, renamed injectively. -/
theorem foldr_insertAfter_transport (d : ℤ) {f : ℕ → ℕ} (hf : Function.Injective f) (fW : W → W')
    (fCI : CI → CI') (fOI : OI → OI') (fOO : OO → OO') {g : List (CellItem L W CI OI OO)}
    {X Y : List (CellItem L W' CI' OI' OO')} (hX : ∀ y ∈ X, ∀ a, f a ∉ y.word.map Prod.fst)
    (blocks : List (ℕ × List (ℕ × Option L)))
    (h : ∀ b ∈ blocks, b.2 = [] ∨ ∃ y ∈ g, b.1 ∈ y.word.map Prod.fst) :
    (blocks.map (Prod.map f (List.map (Prod.map f id)))).foldr
        (fun b acc => let r := insertAfter d b.1 b.2 acc.2; (acc.1 + r.1, r.2))
        (0, X ++ (g.map (transport f fW fCI fOI fOO) ++ Y)) =
      ((blocks.foldr (fun b acc => let r := insertAfter d b.1 b.2 acc.2; (acc.1 + r.1, r.2))
          (0, g)).1 + ((blocks.flatMap Prod.snd).length : ℤ) * itemsDegree d X,
        X ++ ((blocks.foldr (fun b acc => let r := insertAfter d b.1 b.2 acc.2; (acc.1 + r.1, r.2))
          (0, g)).2.map (transport f fW fCI fOI fOO) ++ Y)) ∧
      ∀ a, (∃ y ∈ g, a ∈ y.word.map Prod.fst) →
        ∃ y ∈ (blocks.foldr (fun b acc => let r := insertAfter d b.1 b.2 acc.2; (acc.1 + r.1, r.2))
          (0, g)).2, a ∈ y.word.map Prod.fst := by
  induction blocks with
  | nil => simp
  | cons b blocks ih =>
    obtain ⟨e₁, hkeep⟩ := ih fun c hc => h c (List.mem_cons_of_mem _ hc)
    simp only [List.map_cons, List.foldr_cons, e₁, Prod.map_fst, Prod.map_snd]
    refine ⟨?_, fun a ha => mem_slots_insertAfter d _ (hkeep a ha)⟩
    rcases h b List.mem_cons_self with hb | hb
    · simp [hb, insertAfter_nil]
    · rw [insertAfter_append_right d _ fun y hy => hX y hy b.1,
        insertAfter_append_left d _ (by
          obtain ⟨y, hy, hby⟩ := hkeep _ hb
          exact ⟨_, List.mem_map_of_mem hy,
            by rwa [word_transport, mem_map_fst_prodMap hf]⟩),
        insertAfter_transport d hf]
      refine Prod.ext ?_ rfl
      simp only [List.length_map, List.flatMap_cons, List.length_append]
      push_cast
      ring

namespace CellList

variable {α β γ α' β' γ' : OpenClosedBoundary L}

/-- **Gluing a closed boundary inside a larger list.**  The pair `g₀` sits in `g₀'` along `f`, the
items `X` and `Y` beside the state `g` are out of the way. -/
theorem insertAnnulus_transport (d : ℤ) {f : ℕ → ℕ} (hf : Function.Injective f)
    (fW : Fin γ.numClosed ⊕ Fin β.numClosed → Fin γ'.numClosed ⊕ Fin β'.numClosed)
    (fCI : Fin α.numClosed ⊕ Fin β.numClosed → Fin α'.numClosed ⊕ Fin β'.numClosed)
    (fOI : Fin α.numOpen ⊕ Fin β.numOpen → Fin α'.numOpen ⊕ Fin β'.numOpen)
    (fOO : Fin γ.numOpen ⊕ Fin β.numOpen → Fin γ'.numOpen ⊕ Fin β'.numOpen)
    (hCI : Function.Injective fCI) {g₀ : List (PairItem α β γ)}
    {g₀' : List (PairItem α' β' γ')} {c : Fin β.numClosed} {c' : Fin β'.numClosed}
    (hc : fCI (.inr c) = .inr c')
    (hlookup : (g₀'.filterMap CellItem.closedInIndex).lookup (.inr c') =
      ((g₀.filterMap CellItem.closedInIndex).lookup (.inr c)).map f)
    (hcorners : ∀ s, (g₀.filterMap CellItem.closedInIndex).lookup (.inr c) = some s →
      circleCorners g₀' (f s) = (circleCorners g₀ s).map f)
    (hroom : ∀ x, (g₀'.any fun y => y.isStable && y.word.any fun z => z.1 = f x) =
      g₀.any fun y => y.isStable && y.word.any fun z => z.1 = x)
    (w : List (ℕ × Option L)) {g : List (PairItem α β γ)} (hhost : HostsCorners g₀ g c)
    {X Y : List (PairItem α' β' γ')}
    (hXY : ∀ y ∈ X ++ Y, y.closedInIndex.map Prod.fst ≠ some (.inr c') ∧
      ∀ a, f a ∉ y.word.map Prod.fst) :
    insertAnnulus d g₀' c' (w.map (Prod.map f id))
        (X ++ (g.map (transport f fW fCI fOI fOO) ++ Y)) =
      (insertAnnulus d g₀ c w g).map fun t =>
        (t.1 + ((w.length - 1 : ℕ) : ℤ) * itemsDegree d X,
          X ++ (t.2.map (transport f fW fCI fOI fOO) ++ Y)) := by
  unfold insertAnnulus
  cases hl : (g₀.filterMap CellItem.closedInIndex).lookup (.inr c) with
  | none => simp [hlookup, hl]
  | some s =>
    cases w with
    | nil => simp [hlookup, hl]
    | cons first rest =>
      simp only [hlookup, hl, Option.map_some, List.map_cons, hcorners s hl, List.map_map,
        Function.comp_def, hroom, distributions_map]
      refine List.map_congr_left fun pieces hp => ?_
      obtain ⟨hfit, hflat⟩ := mem_distributions.1 hp
      set corners := circleCorners g₀ s
      rw [show (corners.map f).zip (pieces.map (List.map (Prod.map f id))) =
        (corners.zip pieces).map (Prod.map f (List.map (Prod.map f id))) from List.zip_map ..]
      have hblocks : ∀ b ∈ corners.zip pieces,
          b.2 = [] ∨ ∃ y ∈ g, b.1 ∈ y.word.map Prod.fst := by
        rintro ⟨x, B⟩ hb
        by_cases hx : (g₀.any fun y => y.isStable && y.word.any fun z => z.1 = x) = true
        · exact .inr (hhost s hl x (List.of_mem_zip hb).1 hx)
        · refine .inl (List.forall₂_zip hfit (a := g₀.any fun y => y.isStable &&
            y.word.any fun z => z.1 = x) ?_ (by simpa using hx))
          rw [List.zip_map_left]
          exact List.mem_map.2 ⟨(x, B), hb, rfl⟩
      have hlen : (corners.zip pieces).flatMap Prod.snd = rest := by
        rw [List.flatMap_def, List.map_snd_zip (by
          rw [length_of_mem_distributions hp]; simp), hflat]
      rw [(foldr_insertAfter_transport d hf fW fCI fOI fOO
        (fun y hy => (hXY y (List.mem_append_left _ hy)).2) _ hblocks).1, hlen,
        cornerLabels_map]
      simp only [Prod.map_fst, Prod.map_snd, id_eq]
      refine Prod.ext (by simp) ?_
      set G := ((corners.zip pieces).foldr
        (fun b acc => let r := insertAfter d b.1 b.2 acc.2; (acc.1 + r.1, r.2)) (0, g)).2
      simp only [List.filter_append, List.map_append]
      have hlook : ∀ a, ((cornerLabels first.2 (corners.zip pieces)).map (Prod.map f id)).lookup
          (f a) = (cornerLabels first.2 (corners.zip pieces)).lookup a := fun a => by
        rw [lookup_map_of_beq (fun a b => by
          rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; exact hf.eq_iff) id]
        simp
      have haway : ∀ Z : List (PairItem α' β' γ'),
          (∀ y ∈ Z, y.closedInIndex.map Prod.fst ≠ some (.inr c') ∧
            ∀ a, f a ∉ y.word.map Prod.fst) →
          (Z.filter fun x => (x.closedInIndex.map Prod.fst) != some (Sum.inr c')).map
            (CellItem.modifyWord (List.map fun z =>
              match ((cornerLabels first.2 (corners.zip pieces)).map (Prod.map f id)).lookup
                z.1 with
              | some l => (if z.1 = f s then f first.1 else z.1, l)
              | none => z)) = Z := fun Z hZ => by
        rw [List.filter_eq_self.2 fun y hy => (bne_some_inr _ _).2 (hZ y hy).1]
        refine (List.map_congr_left fun y hy => ?_).trans (List.map_id _)
        rw [CellItem.modifyWord_eq_const, (List.map_congr_left fun z hz => ?_).trans
          (List.map_id y.word)]
        · cases y <;> rfl
        · rw [List.lookup_eq_none_iff.2]
          · rfl
          · intro q hq
            obtain ⟨p, -, rfl⟩ := List.mem_map.1 hq
            have hne : z.1 ≠ f p.1 := fun e => (hZ y hy).2 p.1 (e ▸ List.mem_map_of_mem hz)
            simpa using hne
      refine congrArg₂ (· ++ ·) (haway X fun y hy => hXY y (List.mem_append_left _ hy))
        (congrArg₂ (· ++ ·) ?_ (haway Y fun y hy => hXY y (List.mem_append_right _ hy)))
      rw [List.filter_map, List.map_map]
      rw [List.filter_congr (q := fun x => (x.closedInIndex.map Prod.fst) != some (Sum.inr c))]
      · refine List.map_congr_left fun y _ => ?_
        refine modifyWord_transport f fW fCI fOI fOO y ?_
        rw [List.map_map, List.map_map]
        refine List.map_congr_left fun z _ => ?_
        simp only [Function.comp_apply, Prod.map_fst, hlook]
        cases (cornerLabels first.2 (corners.zip pieces)).lookup z.1 with
        | none => rfl
        | some l => by_cases hzs : z.1 = s <;> simp [hzs, hf.eq_iff]
      · intro y _
        simp only [Function.comp_apply, closedInIndex_transport, Option.map_map]
        rw [Bool.eq_iff_iff, bne_some_inr, bne_some_inr, ← hc]
        cases y.closedInIndex with
        | none => simp
        | some p => simp [hCI.eq_iff]

end CellList

end ChainFactorization
