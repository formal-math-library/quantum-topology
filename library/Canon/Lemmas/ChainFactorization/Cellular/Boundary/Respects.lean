/-
The boundary of a cell respects the relations between cells.
-/
import Canon.Lemmas.ChainFactorization.Cellular.Boundary.Surface
import Canon.Lemmas.ChainFactorization.Cellular.Boundary.UnitAnnulus
import Canon.Lemmas.ChainFactorization.Cellular.Boundary.UnitDisc

/-!
# The boundary respects the relations

A relation changes a few neighbouring items.  In a term of the boundary that splits another item it
is the same relation; the terms that split the changed items agree by the lemmas on turned discs
and on units.

## Main results

* `ChainFactorization.CellList.respects_boundarySum`
-/

universe w u

namespace ChainFactorization

open CellList CellItem

variable {K : Type w} [CommRing K] {L : Type u} {d : ℤ} {α β : OpenClosedBoundary L}

/-- The zero scalar kills every chain. -/
theorem chains_zero_smul (x : SurfaceChains K d α β) : (0 : K) • x = 0 :=
  zero_smul K (A := SurfaceChains K d α β) x

/-- A signed sum of multiples of chains by one scalar. -/
theorem signedSum_smul_chains {Y : Type*} (k : K) (g : Y → SurfaceChains K d α β)
    (ts : List (ℤ × Y)) : signedSum K (fun y => k • g y) ts = k • signedSum K g ts :=
  (map_signedSum (LinearMap.lsmul K (SurfaceChains K d α β) k) g ts).symm

/-- A disc with at most three slots does not split. -/
theorem splitTerms_disc_eq_nil {W CI OI OO : Type} {w : List (ℕ × Option L)} (h : w.length ≤ 3) :
    (disc w : CellItem L W CI OI OO).splitTerms d = [] := by
  simp only [splitTerms, List.filterMap_eq_nil_iff]
  rintro ⟨P, B, R⟩ hc
  obtain rfl := eq_of_mem_cuts hc
  simp only [List.length_append] at h
  refine if_neg fun h' => ?_
  obtain ⟨-, h₂, h₃⟩ := h'
  simp only at h₂ h₃
  omega

/-- An edge does not split. -/
theorem splitTerms_edge {W CI OI OO : Type} (a b : ℕ) :
    (edge a b : CellItem L W CI OI OO).splitTerms d = [] :=
  rfl

/-- Moving up by two keeps the degree of a list. -/
theorem degree_map_shift (A : CellList α β) :
    CellList.degree (A.map (mapSlots (· + 2)) : CellList α β) d = A.degree d := by
  rw [CellList.degree, CellList.degree, List.map_map]
  exact congrArg List.sum (List.map_congr_left fun x _ => degree_mapSlots d x _)

/-- The boundary of three blocks of items. -/
theorem boundarySum_append₃ (pre X post : CellList α β) :
    boundarySum K d (pre ++ (X ++ post)) =
      signedSum K (fun t => chainClass K d
          (t ++ (X.map (mapSlots (· + 2)) ++ post.map (mapSlots (· + 2)))))
        (splitList d (pre.map (mapSlots (· + 2)))) +
      sign K (pre.degree d) •
        (signedSum K (fun t => chainClass K d
            (pre.map (mapSlots (· + 2)) ++ (t ++ post.map (mapSlots (· + 2)))))
          (splitList d (X.map (mapSlots (· + 2)))) +
        sign K (X.degree d) • signedSum K (fun t => chainClass K d
            (pre.map (mapSlots (· + 2)) ++ (X.map (mapSlots (· + 2)) ++ t)))
          (splitList d (post.map (mapSlots (· + 2))))) := by
  rw [boundarySum, boundaryTerms, List.map_append, List.map_append, signedSum_splitList_append,
    signedSum_splitList_append]
  rw [show ((pre.map (mapSlots (· + 2))).map (CellItem.degree d)).sum = pre.degree d from
      degree_map_shift pre,
    show ((X.map (mapSlots (· + 2))).map (CellItem.degree d)).sum = X.degree d from
      degree_map_shift X]

/-- A local change of a cell: it is enough to compare the terms that split the changed block. -/
theorem boundarySum_congr_middle {pre post X Y : CellList α β} {c : ℤ}
    (hl : CellList.IsNodal (pre ++ (X ++ post))) (hdeg : c ≠ 0 → Y.degree d = X.degree d)
    (hrel : ∀ A C : CellList α β, CellList.IsNodal (A ++ (X.map (mapSlots (· + 2)) ++ C)) →
      chainClass K d (A ++ (X.map (mapSlots (· + 2)) ++ C)) =
        (c : K) • chainClass K d (A ++ (Y.map (mapSlots (· + 2)) ++ C)))
    (hmid : signedSum K (fun t => chainClass K d
        (pre.map (mapSlots (· + 2)) ++ (t ++ post.map (mapSlots (· + 2)))))
          (splitList d (X.map (mapSlots (· + 2)))) =
      (c : K) • signedSum K (fun t => chainClass K d
        (pre.map (mapSlots (· + 2)) ++ (t ++ post.map (mapSlots (· + 2)))))
          (splitList d (Y.map (mapSlots (· + 2))))) :
    boundarySum K d (pre ++ (X ++ post)) = (c : K) • boundarySum K d (pre ++ (Y ++ post)) := by
  have hsurf : ∀ t ∈ boundaryTerms d (pre ++ (X ++ post)), t.2.IsNodal := fun t ht =>
    (isNodal_boundaryTerms d hl ht).1
  simp only [boundaryTerms, List.map_append, splitList_append, List.mem_append, List.mem_map]
    at hsurf
  rw [boundarySum_append₃, boundarySum_append₃]
  rw [signedSum_congr (g := fun t => (c : K) • chainClass K d
      (t ++ (Y.map (mapSlots (· + 2)) ++ post.map (mapSlots (· + 2)))))
      (fun t ht => hrel t.2 _ (hsurf _ (.inl ⟨t, ht, rfl⟩))),
    signedSum_congr (ts := splitList d (post.map (mapSlots (· + 2))))
      (g := fun t => (c : K) • chainClass K d
        (pre.map (mapSlots (· + 2)) ++ (Y.map (mapSlots (· + 2)) ++ t)))
      (fun t ht => hrel _ t.2 (hsurf _ (.inr (.inr ⟨_, ⟨t, ht, rfl⟩, rfl⟩)))),
    signedSum_smul_chains, signedSum_smul_chains, hmid]
  rcases eq_or_ne c 0 with rfl | hc
  · simp only [Int.cast_zero, chains_zero_smul, chains_smul_zero, add_zero]
  · simp only [chains_smul_add, chains_smul_smul, hdeg hc]
    ring_nf

/-- Renaming the slots keeps the boundary. -/
theorem boundarySum_map_mapSlots (f : Equiv.Perm ℕ) (l : CellList α β) :
    boundarySum K d (l.map (mapSlots f) : CellList α β) = boundarySum K d l := by
  let g : Equiv.Perm ℕ :=
    { toFun := fun n => if n < 2 then n else f (n - 2) + 2
      invFun := fun n => if n < 2 then n else f.symm (n - 2) + 2
      left_inv := fun n => by
        by_cases h : n < 2
        · simp [h]
        · simp [h, show ¬ f (n - 2) + 2 < 2 by omega]
          omega
      right_inv := fun n => by
        by_cases h : n < 2
        · simp [h]
        · simp [h, show ¬ f.symm (n - 2) + 2 < 2 by omega]
          omega }
  have hg : (l.map (mapSlots f)).map (mapSlots (· + 2)) =
      (l.map (mapSlots (· + 2))).map (mapSlots g) := by
    rw [List.map_map, List.map_map]
    refine List.map_congr_left fun x _ => ?_
    simp only [Function.comp_apply, mapSlots_mapSlots]
    exact congrArg (mapSlots · x) (funext fun n => by simp [g])
  rw [boundarySum, boundarySum, boundaryTerms, boundaryTerms, hg,
    splitList_mapSlots d (g := g) (by simp [g]) (by simp [g])]
  simp [signedSum, Function.comp_def, chainClass_map_mapSlots]

/-- Exchanging two items, the terms that split one of them. -/
theorem signedSum_splitList_exchange (A C : CellList α β)
    (x y : CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen) (Fin β.numOpen)) :
    signedSum K (fun t => chainClass K d (A ++ (t ++ C))) (splitList d [x, y]) =
      sign K (x.degree d * y.degree d) •
        signedSum K (fun t => chainClass K d (A ++ (t ++ C))) (splitList d [y, x]) := by
  have hswap : ∀ (z w : CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen)
      (Fin β.numOpen)), signedSum K (fun t => chainClass K d (A ++ (t ++ [w] ++ C)))
        (z.splitTerms d) = sign K (z.degree d * w.degree d + w.degree d) •
          signedSum K (fun t => chainClass K d (A ++ ([w] ++ t ++ C))) (z.splitTerms d) := by
    intro z w
    rw [← signedSum_smul_chains]
    refine signedSum_congr fun t ht => ?_
    rw [List.append_assoc, List.append_assoc, chainClass_block_swap]
    congr 1
    refine sign_congr ?_
    simp only [CellList.degree, degree_splitTerms ht, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil]
    push_cast
    generalize ((z.degree d : ℤ) : ZMod 2) = p, ((w.degree d : ℤ) : ZMod 2) = q
    revert p q
    decide
  have hswap' : ∀ (z w : CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen)
      (Fin β.numOpen)), signedSum K (fun t => chainClass K d (A ++ ([z] ++ t ++ C)))
        (w.splitTerms d) = sign K (z.degree d * w.degree d + z.degree d) •
          signedSum K (fun t => chainClass K d (A ++ (t ++ [z] ++ C))) (w.splitTerms d) := by
    intro z w
    rw [← signedSum_smul_chains]
    refine signedSum_congr fun t ht => ?_
    rw [List.append_assoc, List.append_assoc, chainClass_block_swap]
    congr 1
    refine sign_congr ?_
    simp only [CellList.degree, degree_splitTerms ht, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil]
    push_cast
    generalize ((z.degree d : ℤ) : ZMod 2) = p, ((w.degree d : ℤ) : ZMod 2) = q
    revert p q
    decide
  rw [show ([x, y] : CellList α β) = [x] ++ [y] from rfl,
    show ([y, x] : CellList α β) = [y] ++ [x] from rfl,
    signedSum_splitList_append, signedSum_splitList_append]
  simp only [splitList_singleton, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero]
  rw [hswap x y, hswap' x y, chains_smul_add, chains_smul_smul, chains_smul_smul, add_comm]
  simp only [← sign_add]
  refine congrArg₂ (· + ·) ?_ ?_
  · congr 1
    refine sign_congr ?_
    push_cast
    generalize ((x.degree d : ℤ) : ZMod 2) = p, ((y.degree d : ℤ) : ZMod 2) = q
    revert p q
    decide
  · rfl

/-- A unit in front of the item that is split does not change the exponent. -/
theorem signedSum_splitList_unit (A C : CellList α β) (a b : ℕ) (lb : Option L)
    (x : CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen) (Fin β.numOpen)) :
    signedSum K (fun t => chainClass K d (A ++ (t ++ C)))
        (splitList d [disc [(b, lb)], edge a b, x]) =
      signedSum K (fun t => chainClass K d (A ++ disc [(b, lb)] :: edge a b :: (t ++ C)))
        (x.splitTerms d) := by
  rw [show ([disc [(b, lb)], edge a b, x] : CellList α β) = [disc [(b, lb)], edge a b] ++ [x]
    from rfl, signedSum_splitList_append, splitList_singleton,
    show splitList d ([disc [(b, lb)], edge a b] : CellList α β) = [] by
      simp [splitList, splitTerms_disc_eq_nil, splitTerms_edge],
    signedSum_nil, zero_add,
    show (([disc [(b, lb)], edge a b] : CellList α β).map (CellItem.degree d)).sum = 0 by
      simp [CellItem.degree, cellDim, detCount]]
  simp [sign]

/-- A unit and the component at it, moved up by two, and the terms that split that component. -/
theorem isNodal_unit_context {pre post : CellList α β} {a b : ℕ} {lb : Option L}
    {x : CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen) (Fin β.numOpen)}
    (hl : CellList.IsNodal (pre ++ ([disc [(b, lb)], edge a b, x] ++ post))) :
    CellList.IsNodal (pre.map (mapSlots (· + 2)) ++ disc [(b + 2, lb)] :: edge (a + 2) (b + 2) ::
        x.mapSlots (· + 2) :: post.map (mapSlots (· + 2))) ∧
      ∀ t ∈ (x.mapSlots (· + 2)).splitTerms d, CellList.IsNodal (pre.map (mapSlots (· + 2)) ++
        disc [(b + 2, lb)] :: edge (a + 2) (b + 2) :: (t.2 ++ post.map (mapSlots (· + 2)))) := by
  refine ⟨by simpa [mapSlots] using hl.map_shift, fun t ht => ?_⟩
  have hs : ((pre.map (mapSlots (· + 2))).map (CellItem.degree d)).sum = pre.degree d :=
    degree_map_shift pre
  have hmem : (pre.degree d + t.1, pre.map (mapSlots (· + 2)) ++ disc [(b + 2, lb)] ::
      edge (a + 2) (b + 2) :: (t.2 ++ post.map (mapSlots (· + 2)))) ∈
        boundaryTerms d (pre ++ ([disc [(b, lb)], edge a b, x] ++ post)) := by
    simp only [boundaryTerms, List.map_append, splitList_append, List.mem_append, List.mem_map]
    refine .inr (.inl ⟨(t.1, disc [(b + 2, lb)] :: edge (a + 2) (b + 2) :: (t.2 ++
      post.map (mapSlots (· + 2)))), ⟨(t.1, disc [(b + 2, lb)] :: edge (a + 2) (b + 2) ::
        t.2), ?_, rfl⟩, by rw [hs]⟩)
    simp [mapSlots, splitList, splitTerms_disc_eq_nil, splitTerms_edge, CellItem.degree, cellDim,
      detCount]
    exact ht
  exact (isNodal_boundaryTerms d hl hmem).1

/-- Absorbing a disc with two slots. -/
theorem boundarySum_absorbBivalent {pre post : CellList α β} {a b y : ℕ} {la lb : Option L}
    (h : y ≠ b) (hl : CellList.IsNodal (pre ++ disc [(a, la), (b, lb)] :: edge y a :: post)) :
    boundarySum K d (pre ++ disc [(a, la), (b, lb)] :: edge y a :: post) =
      boundarySum K d ((pre ++ post).map (mapEnds fun v => if v = b then y else v) :
        CellList α β) := by
  set g := fun v : ℕ => if v = b + 2 then y + 2 else v with hg
  have hsurf : ∀ t ∈ boundaryTerms d (pre ++ disc [(a, la), (b, lb)] :: edge y a :: post),
      t.2.IsNodal := fun t ht => (isNodal_boundaryTerms d hl ht).1
  rw [show pre ++ disc [(a, la), (b, lb)] :: edge y a :: post =
    pre ++ ([disc [(a, la), (b, lb)], edge y a] ++ post) from rfl] at hl hsurf ⊢
  simp only [boundaryTerms, List.map_append, splitList_append, List.mem_append, List.mem_map]
    at hsurf
  have hcomm : ((pre ++ post).map (mapEnds fun v => if v = b then y else v)).map
      (mapSlots (· + 2)) = (pre.map (mapSlots (· + 2)) ++ post.map (mapSlots (· + 2))).map
        (mapEnds g) := by
    rw [← List.map_append, List.map_map, List.map_map]
    refine List.map_congr_left fun x _ => ?_
    cases x <;> simp [mapEnds, mapSlots, hg] <;> (try constructor) <;> split_ifs <;> omega
  have hX : ([disc [(a, la), (b, lb)], edge y a] : CellList α β).map (mapSlots (· + 2)) =
      [disc [(a + 2, la), (b + 2, lb)], edge (y + 2) (a + 2)] := rfl
  rw [boundarySum_append₃, hX]
  rw [boundarySum, boundaryTerms, hcomm, splitList_mapEnds d (f := g) (by simp [hg])
    (by simp [hg]), show ∀ ts : List (ℤ × CellList α β), signedSum K (chainClass K d)
      (ts.map (Prod.map id (List.map (mapEnds g)))) =
        signedSum K (fun t => chainClass K d (t.map (mapEnds g))) ts from fun ts => by
      simp [signedSum, Function.comp_def], signedSum_splitList_append]
  have hrel : ∀ A C : CellList α β, CellList.IsNodal
      (A ++ ([disc [(a + 2, la), (b + 2, lb)], edge (y + 2) (a + 2)] ++ C)) →
      chainClass K d (A ++ ([disc [(a + 2, la), (b + 2, lb)], edge (y + 2) (a + 2)] ++ C)) =
        chainClass K d ((A ++ C).map (mapEnds g)) := fun A C hs => by
    have e := chainClass_eq_of_relation K d hs
      (CellRelation.absorbBivalent A C (a + 2) (b + 2) (y + 2) la lb (by omega))
    rwa [Int.cast_one, chains_one_smul] at e
  rw [hX] at hsurf
  rw [signedSum_congr (g := fun t => chainClass K d ((t ++ post.map (mapSlots (· + 2))).map
      (mapEnds g))) (fun t ht => hrel t.2 _ (hsurf _ (.inl ⟨t, ht, rfl⟩))),
    signedSum_congr (ts := splitList d (post.map (mapSlots (· + 2))))
      (g := fun t => chainClass K d ((pre.map (mapSlots (· + 2)) ++ t).map (mapEnds g)))
      (fun t ht => hrel _ t.2 (hsurf _ (.inr (.inr ⟨_, ⟨t, ht, rfl⟩, rfl⟩)))),
    show splitList d ([disc [(a + 2, la), (b + 2, lb)], edge (y + 2) (a + 2)] : CellList α β) = []
      by simp [splitList, splitTerms_disc_eq_nil, splitTerms_edge],
    show CellList.degree ([disc [(a, la), (b, lb)], edge y a] : CellList α β) d = 0 by
      simp [CellList.degree, CellItem.degree, cellDim, detCount],
    show ((pre.map (mapSlots (· + 2))).map (CellItem.degree d)).sum = pre.degree d from
      degree_map_shift pre]
  simp [sign, chains_one_smul]

variable (K d) in
/-- **The boundary of cells respects the relations.** -/
theorem CellList.respects_boundarySum :
    RespectsRelations K d (boundarySum K d : CellList α β → SurfaceChains K d α β) := by
  intro l c l' hl h
  suffices key : boundarySum K d l = (c : K) • boundarySum K d l' by
    refine ⟨fun _ _ => key, fun hn => ?_⟩
    obtain rfl : c = 0 := by_contra fun hc => hn ⟨h.isNodal hl hc, h.degree_eq hc⟩
    rw [key, Int.cast_zero, chains_zero_smul]
  have hfix : ∀ A : CellList α β, (A.map (mapSlots (· + 2))).map
      (mapSlots (Equiv.swap 0 1)) = A.map (mapSlots (· + 2)) := fun A =>
    map_mapSlots_shift (fun n => swap_new_slots.2.2 _ (by omega)) A
  cases h with
  | rename f => rw [boundarySum_map_mapSlots, Int.cast_one, chains_one_smul]
  | exchange pre post x y =>
    refine boundarySum_congr_middle (X := [x, y]) (Y := [y, x]) hl
      (fun _ => by simp [CellList.degree, add_comm]) (fun A C _ => ?_) ?_
    · simpa [degree_mapSlots] using
        chainClass_exchange (K := K) (d := d) A C (x.mapSlots (· + 2)) (y.mapSlots (· + 2))
    · simpa [degree_mapSlots] using signedSum_splitList_exchange (K := K) (d := d)
        (pre.map (mapSlots (· + 2))) (post.map (mapSlots (· + 2))) (x.mapSlots (· + 2))
        (y.mapSlots (· + 2))
  | rotate pre post q t =>
    refine boundarySum_congr_middle (X := [disc (q :: t)]) (Y := [disc (t ++ [q])]) hl
      (fun _ => by simp [CellList.degree, CellItem.degree, cellDim, detCount]) (fun A C _ => ?_) ?_
    · simpa [mapSlots, rotationSign] using
        chainClass_rotate (K := K) (d := d) A C (Prod.map (· + 2) id q)
          (t.map (Prod.map (· + 2) id))
    · simpa [mapSlots, rotationSign, splitList_singleton, List.append_assoc] using
        signedSum_splitTerms_rotate (K := K) (d := d) (hfix pre) (hfix post)
          (Prod.map (· + 2) id q) (t.map (Prod.map (· + 2) id))
          (by simp only [List.mem_cons, List.mem_map]; rintro z (rfl | ⟨z', -, rfl⟩) <;> simp)
  | reverse pre post a b =>
    refine boundarySum_congr_middle (X := [edge a b]) (Y := [edge b a]) hl
      (fun _ => by simp [CellList.degree, CellItem.degree, cellDim, detCount]) (fun A C _ => ?_) ?_
    · simpa [mapSlots] using chainClass_reverse (K := K) (d := d) A C (a + 2) (b + 2)
    · simp [mapSlots, splitList, splitTerms_edge, chains_smul_zero]
  | absorbBivalent pre post a b y la lb hy =>
    rw [Int.cast_one, chains_one_smul]
    exact boundarySum_absorbBivalent hy hl
  | absorbUnit pre post a b la lb q r hla hlast =>
    refine boundarySum_congr_middle (X := [disc [(b, lb)], edge a b, disc [(a, la), q, r]])
      (Y := [disc [q, r]]) hl
      (fun _ => by simp [CellList.degree, CellItem.degree, cellDim, detCount]) (fun A C hs => ?_) ?_
    · exact chainClass_eq_of_relation K d hs
        (CellRelation.absorbUnit A C (a + 2) (b + 2) la lb (q.1 + 2, q.2) (r.1 + 2, r.2) hla
          hlast)
    · simp [mapSlots, splitList, splitTerms_disc_eq_nil, splitTerms_edge,
        chains_smul_zero]
  | absorbUnitPair pre post a b v lb hlb =>
    refine boundarySum_congr_middle (X := [disc [(b, lb)], edge a b, disc [(a, some v)]])
      (Y := [freeDisc v]) hl
      (fun _ => by simp [CellList.degree, CellItem.degree, cellDim, detCount]) (fun A C hs => ?_) ?_
    · exact chainClass_eq_of_relation K d hs
        (CellRelation.absorbUnitPair A C (a + 2) (b + 2) v lb hlb)
    · simp [mapSlots, splitList, splitTerms_disc_eq_nil, splitTerms_edge,
        splitTerms_eq_nil d (freeDisc v) rfl, chains_smul_zero]
  | unitAtDisc pre post a b la lb w hw hla hlast =>
    refine boundarySum_congr_middle (X := [disc [(b, lb)], edge a b, disc ((a, la) :: w)])
      (Y := []) hl (fun hc => absurd rfl hc) (fun A C hs => ?_) ?_
    · exact chainClass_eq_of_relation K d hs
        (CellRelation.unitAtDisc A C (a + 2) (b + 2) la lb (w.map (Prod.map (· + 2) id))
          (by simpa using hw) hla (by simpa using hlast))
    · obtain ⟨hS, hT⟩ := isNodal_unit_context (d := d) (pre := pre) (post := post) hl
      rw [Int.cast_zero, chains_zero_smul]
      exact (signedSum_splitList_unit _ _ _ _ _ _).trans (signedSum_splitTerms_unitAtDisc
        (by simpa using hw)
        (by simp only [List.mem_map]; rintro z ⟨z', -, rfl⟩; simp) hS hT)
  | unitAtAnnulus pre post a b la lb c v w hv hla hlast =>
    refine boundarySum_congr_middle
      (X := [disc [(b, lb)], edge a b, annulus c (v ++ (a, la) :: w)]) (Y := []) hl
      (fun hc => absurd rfl hc) (fun A C hs => ?_) ?_
    · have e := chainClass_unit_annulus (K := K) (d := d) A C (a := a + 2) (b := b + 2) (la := la)
        (lb := lb) (c := c) (v := v.map (Prod.map (· + 2) id))
        (u := w.map (Prod.map (· + 2) id)) (by simpa using hv)
      simpa [mapSlots, chains_zero_smul] using e
    · obtain ⟨hS, hT⟩ := isNodal_unit_context (d := d) (pre := pre) (post := post) hl
      rw [Int.cast_zero, chains_zero_smul]
      refine (signedSum_splitList_unit _ _ _ _ _ _).trans ?_
      simp only [mapSlots, List.map_append, List.map_cons, Prod.map_apply, id_eq] at hS hT ⊢
      exact signedSum_splitTerms_unitAtAnnulus (by simpa using hv)
        (by simp only [← List.map_append, List.mem_map]; rintro z ⟨z', -, rfl⟩; simp) hS hT

end ChainFactorization
