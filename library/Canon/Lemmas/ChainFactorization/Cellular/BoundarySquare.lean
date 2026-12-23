/-
The square of the boundary of a cell.
-/
import Canon.Lemmas.ChainFactorization.Cellular.Boundary.ChainRules
import Canon.Lemmas.ChainFactorization.Cellular.Boundary.Surface
import Canon.Lemmas.ChainFactorization.Cellular.BoundarySquare.Wrap
import Canon.Lemmas.ChainFactorization.Cellular.OpenLeibniz
import Canon.Lemmas.ChainFactorization.CellularUnion.Boundary
import Canon.Lemmas.ChainFactorization.CellularUnion.Coherence

/-!
# The boundary of a boundary

A term of the boundary of the boundary of a cell splits either two items, in two orders that
cancel as the degree drops by one at the first of them, or one item twice; the latter terms cancel
by the two squares of degenerations of discs and annuli.

## Main results

* `ChainFactorization.CellItem.list_square`: splitting twice gives `0` in any function of items
  with the symmetries of chains of cells.
* `ChainFactorization.CellList.signedSum_boundarySum_boundaryTerms`: `∂² = 0` on cells.
-/

universe u v w

namespace ChainFactorization

namespace CellItem

open CellList (splitList)

variable {L : Type u} {W CI OI OO : Type} {K : Type v} [CommRing K] {M : Type w} [AddCommGroup M]
  [Module K M] {d : ℤ} {G : List (CellItem L W CI OI OO) → M}

/-- Renaming twice is renaming by the composite. -/
theorem mapSlots_mapSlots (f g : ℕ → ℕ) (x : CellItem L W CI OI OO) :
    (x.mapSlots g).mapSlots f = x.mapSlots (f ∘ g) := by
  cases x <;> simp [mapSlots, Prod.map_map]

/-- The renaming that makes room for two new slots and keeps the slots `0` and `1`. -/
def keepTwo (n : ℕ) : ℕ := if n < 2 then n else n + 2

/-- On old slots it is the shift by two. -/
theorem keepTwo_comp_shift : keepTwo ∘ (· + 2) = ((· + 2) : ℕ → ℕ) ∘ (· + 2) :=
  funext fun n => by simp [keepTwo]

/-- Splitting an item commutes with a renaming that keeps the new slots. -/
theorem splitTerms_mapSlots (d : ℤ) {g : ℕ → ℕ} (h0 : g 0 = 0) (h1 : g 1 = 1)
    (x : CellItem L W CI OI OO) :
    (x.mapSlots g).splitTerms d = (x.splitTerms d).map (Prod.map id (List.map (mapSlots g))) := by
  have nat := fun w => CellList.splitTerms_natural (L := L) (W := W) (CI := CI) (OI := OI)
    (OO := OO) d h0 h1 (fun y => some (y.mapSlots g)) (fun _ => rfl) (fun _ _ => rfl) w
  cases x with
  | disc w =>
    have h := (nat w).1
    rwa [List.filterMap_eq_map'] at h
  | annulus c w =>
    have h := (nat w).2 c c fun _ => rfl
    rwa [List.filterMap_eq_map'] at h
  | _ => rfl

/-- Splitting a list commutes with a renaming that keeps the new slots. -/
theorem splitList_mapSlots (d : ℤ) {g : ℕ → ℕ} (h0 : g 0 = 0) (h1 : g 1 = 1)
    (l : List (CellItem L W CI OI OO)) :
    splitList d (l.map (mapSlots g)) =
      (splitList d l).map (Prod.map id (List.map (mapSlots g))) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp [splitList, ih, splitTerms_mapSlots d h0 h1, List.map_map, Function.comp_def,
      show (x.mapSlots g).degree d = x.degree d from CellList.degree_rename d g x]

/-- Items with old slots before and after leave the symmetries. -/
theorem IsLocalInvariant.context (hG : IsLocalInvariant (K := K) d G)
    (A B : List (CellItem L W CI OI OO)) :
    IsLocalInvariant (K := K) d fun z => G (A.map (mapSlots (· + 2) ∘ mapSlots (· + 2)) ++
      (z ++ B.map (mapSlots (· + 2) ∘ mapSlots (· + 2)))) where
  rename f hf l := by
    have h : ∀ C : List (CellItem L W CI OI OO),
        (C.map (mapSlots (· + 2) ∘ mapSlots (· + 2))).map (mapSlots f) =
          C.map (mapSlots (· + 2) ∘ mapSlots (· + 2)) := fun C => by
      rw [List.map_map]
      refine List.map_congr_left fun x _ => ?_
      simp only [Function.comp_apply, mapSlots_mapSlots]
      exact congrArg (mapSlots · x) (funext fun n => hf _ (Nat.le_add_left 4 n))
    have := hG.rename f hf (A.map (mapSlots (· + 2) ∘ mapSlots (· + 2)) ++
      (l ++ B.map (mapSlots (· + 2) ∘ mapSlots (· + 2))))
    rwa [List.map_append, List.map_append, h, h] at this
  exchange A' x y B' := by
    simpa [List.append_assoc] using hG.exchange (A.map (mapSlots (· + 2) ∘ mapSlots (· + 2)) ++ A')
      x y (B' ++ B.map (mapSlots (· + 2) ∘ mapSlots (· + 2)))
  rotate A' h t B' := by
    simpa [List.append_assoc] using hG.rotate (A.map (mapSlots (· + 2) ∘ mapSlots (· + 2)) ++ A')
      h t (B' ++ B.map (mapSlots (· + 2) ∘ mapSlots (· + 2)))
  reverse A' a b B' := by
    simpa [List.append_assoc] using hG.reverse (A.map (mapSlots (· + 2) ∘ mapSlots (· + 2)) ++ A')
      a b (B' ++ B.map (mapSlots (· + 2) ∘ mapSlots (· + 2)))

open Classical in
/-- The terms of a disc as a sum over cuts. -/
theorem signedSum_splitTerms_disc (g : List (CellItem L W CI OI OO) → M)
    (u : List (ℕ × Option L)) :
    signedSum K g ((disc u : CellItem L W CI OI OO).splitTerms d) =
      cutSum (fun P B R => if CutCond (2 ≤ ·) P B R then
        sign K (cutExponent d P B R) • g (cutItems disc 0 1 P B R) else 0) u := by
  exact (signedSum_filterMap_cuts (K := K) g (fun P B R => P ≠ [] ∧ 2 ≤ B.length ∧
    2 ≤ P.length + R.length) (fun P B R => ((P.length : ℤ) + B.length * (R.length + 1) +
      d * B.length, [disc (splitWord P B R).1, disc (splitWord P B R).2, edge 0 1])) u).trans
        (cutSum_congr fun _ _ _ _ => if_congr Iff.rfl rfl rfl)

open Classical in
/-- The terms of an annulus as two sums over cuts. -/
theorem signedSum_splitTerms_annulus (g : List (CellItem L W CI OI OO) → M) (i : W)
    (u : List (ℕ × Option L)) :
    signedSum K g ((annulus i u : CellItem L W CI OI OO).splitTerms d) =
      cutSum (fun P B R => if CutCond (fun _ => True) P B R then
        sign K (cutExponent 0 P B R) • g (cutItems (annulus i) 0 1 P B R) else 0) u +
      cutSum (fun P N R => if WrapCond P N R then
        sign K (wrapExponent P N R) • g (wrapItems i 0 1 P N R) else 0) u := by
  rw [show (annulus i u : CellItem L W CI OI OO).splitTerms d = _ ++ _ from rfl, signedSum_append,
    signedSum_filterMap_cuts (K := K) g (fun P B _ => P ≠ [] ∧ 2 ≤ B.length)
      (fun P B R => ((P.length : ℤ) + B.length * (R.length + 1),
        [annulus i (splitWord P B R).1, disc (splitWord P B R).2, edge 0 1])),
    signedSum_filterMap_cuts (K := K) g (fun P _ R => P ≠ [] ∧ 2 ≤ P.length + R.length)
      (fun P N R => ((P.length : ℤ) * (N.length + R.length + 1) + R.length,
        [annulus i ((0, lastBrane P) :: N), disc (R ++ P ++ [(1, lastBrane (P ++ N))]),
          edge 0 1]))]
  refine congrArg₂ (· + ·) (cutSum_congr fun P B R _ => if_congr (by simp [CutCond]) ?_ rfl)
    (cutSum_congr fun _ _ _ _ => if_congr Iff.rfl rfl rfl)
  simp [cutExponent, cutItems, splitWord]

/-- Splitting the terms of a first split: what stayed, or the new disc. -/
theorem signedSum_splitList_pair (x : CellItem L W CI OI OO) (C : List (ℕ × Option L)) :
    signedSum K G (splitList d [x, disc C, edge 2 3]) =
      signedSum K (fun z => G (z ++ [disc C, edge 2 3])) (x.splitTerms d) +
        sign K (x.degree d) •
          signedSum K (fun z => G (x :: z ++ [edge 2 3])) ((disc C).splitTerms d) := by
  simp only [splitList, signedSum, splitTerms, sign, List.map_append, List.map_nil, List.map_map,
    List.append_nil, List.sum_append, List.smul_sum, Function.comp_def, Int.negOnePow_add,
    Units.val_mul, Int.cast_mul, mul_smul, List.cons_append]

section Square

open Classical

variable (hG : IsLocalInvariant (K := K) d G)
include hG

/-- Splitting one item twice gives `0`. -/
theorem item_square (x : CellItem L W CI OI OO) :
    signedSum K (fun z => signedSum K G (splitList d (z.map (mapSlots (· + 2)))))
      ((x.mapSlots (· + 2)).splitTerms d) = 0 := by
  let sh : ℕ × Option L → ℕ × Option L := Prod.map (· + 2) id
  have old : ∀ u : List (ℕ × Option L), ∀ z ∈ (u.map sh).map sh, 4 ≤ z.1 := fun u z hz => by
    simp only [List.mem_map] at hz
    obtain ⟨_, ⟨a, -, rfl⟩, rfl⟩ := hz
    exact Nat.le_add_left 4 a.1
  have hmap : ∀ P : List (ℕ × Option L), P.map sh = [] ↔ P = [] := fun P => List.map_eq_nil_iff
  cases x with
  | disc u =>
    have key := plain_square hG (mk := disc) (ε := d) (κ := (2 ≤ ·)) (fun _ _ => rfl)
      (fun v hv => sign_degree_disc d (by omega)) (fun hij h => le_trans h hij) (old u)
    rw [mapSlots_disc, signedSum_splitTerms_disc]
    refine Eq.trans ?_ key
    rw [cutSum_map _ sh (u.map sh)]
    refine cutSum_congr fun P B R _ => if_congr (by simp [CutCond, hmap]) ?_ rfl
    rw [show cutExponent d (P.map sh) (B.map sh) (R.map sh) = cutExponent d P B R by
      simp [cutExponent]]
    congr 1
    simp only [cutItems, List.map_cons, List.map_nil, mapSlots_disc, mapSlots_edge,
      List.map_append, Prod.map_apply, id_eq, sh, CellList.lastBrane_map]
    rw [signedSum_splitList_pair, signedSum_splitTerms_disc, signedSum_splitTerms_disc]
    simp only [plainAgain, childAgain, CellList.lastBrane_map]
  | annulus i u =>
    have key₁ := plain_square hG (mk := annulus i) (ε := 0) (κ := fun _ => True)
      (fun _ _ => rfl) (fun v _ => sign_congr (by rw [cast_degree_annulus]; push_cast; ring))
      (fun _ h => h) (old u)
    have key₂ := wrap_square hG i (old u)
    rw [show (annulus i u : CellItem L W CI OI OO).mapSlots (· + 2) = annulus i (u.map sh) from rfl,
      signedSum_splitTerms_annulus]
    refine Eq.trans ?_ ((congrArg₂ (· + ·) key₁ key₂).trans (add_zero 0))
    simp only [cutSum_map _ sh (u.map sh), ← add_assoc, ← cutSum_add]
    refine cutSum_congr fun P B R _ => ?_
    rw [← ite_add_zero, ← smul_add]
    refine congrArg₂ (· + ·) (if_congr (by simp [CutCond, hmap]) ?_ rfl)
      (if_congr (by simp [WrapCond, hmap]) ?_ rfl)
    · rw [show cutExponent 0 (P.map sh) (B.map sh) (R.map sh) = cutExponent 0 P B R by
        simp [cutExponent]]
      congr 1
      simp only [cutItems, List.map_cons, List.map_nil, mapSlots_disc, mapSlots_edge,
        show ∀ (f : ℕ → ℕ) w, (annulus i w : CellItem L W CI OI OO).mapSlots f =
          annulus i (w.map (Prod.map f id)) from fun _ _ => rfl,
        List.map_append, Prod.map_apply, id_eq, sh, CellList.lastBrane_map]
      rw [signedSum_splitList_pair, signedSum_splitTerms_annulus, signedSum_splitTerms_disc]
      simp only [plainAgain, wrapAgain, childAgain, CellList.lastBrane_map]
      exact (add_right_comm _ _ _)
    · rw [show wrapExponent (P.map sh) (B.map sh) (R.map sh) = wrapExponent P B R by
        simp [wrapExponent]]
      congr 1
      simp only [wrapItems, List.map_cons, List.map_nil, mapSlots_disc, mapSlots_edge,
        show ∀ (f : ℕ → ℕ) w, (annulus i w : CellItem L W CI OI OO).mapSlots f =
          annulus i (w.map (Prod.map f id)) from fun _ _ => rfl,
        List.map_append, Prod.map_apply, id_eq, sh, CellList.lastBrane_map]
      rw [signedSum_splitList_pair, signedSum_splitTerms_annulus, signedSum_splitTerms_disc]
      simp only [blockAgain, wrapAgain, childAgain, ← List.map_append, CellList.lastBrane_map]
  | _ => simp [mapSlots, splitTerms]

end Square

/-- Two signed sums commute. -/
theorem signedSum_comm {Y Z : Type*} (F : Y → Z → M) (ys : List (ℤ × Y)) (zs : List (ℤ × Z)) :
    signedSum K (fun y => signedSum K (F y) zs) ys =
      signedSum K (fun z => signedSum K (fun y => F y z) ys) zs := by
  induction ys with
  | nil => simp [signedSum]
  | cons y ys ih =>
    simp only [signedSum_cons, ih]
    clear ih
    induction zs with
    | nil => simp
    | cons z zs ih =>
      simp only [signedSum_cons, smul_add, smul_comm ((y.1.negOnePow : ℤ) : K), ← ih]
      abel

/-- A signed sum depends on the values at its terms alone. -/
theorem signedSum_congr {Y : Type*} {f g : Y → M} {ts : List (ℤ × Y)}
    (h : ∀ t ∈ ts, f t.2 = g t.2) : signedSum K f ts = signedSum K g ts := by
  simp only [signedSum]
  exact congrArg List.sum (List.map_congr_left fun t ht => by rw [h t ht])

/-- A signed sum is linear in the function. -/
theorem signedSum_add_smul {Y : Type*} (f g : Y → M) (c : K) (ts : List (ℤ × Y)) :
    signedSum K (fun y => f y + c • g y) ts = signedSum K f ts + c • signedSum K g ts := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [signedSum_cons, ih, smul_add, smul_comm c]
    abel

/-- Splitting twice gives `0` in all. -/
theorem list_square (hG : IsLocalInvariant (K := K) d G) (l : List (CellItem L W CI OI OO)) :
    signedSum K (fun z => signedSum K G (splitList d (z.map (mapSlots (· + 2)))))
      (splitList d (l.map (mapSlots (· + 2)))) = 0 := by
  induction l generalizing G with
  | nil => simp [splitList]
  | cons x l ih =>
    let X := x.mapSlots (· + 2)
    let S := l.map (mapSlots (· + 2))
    have hsnd : ∀ (g : List (CellItem L W CI OI OO) → M)
        (φ : List (CellItem L W CI OI OO) → List (CellItem L W CI OI OO))
        (ts : List (ℤ × List (CellItem L W CI OI OO))),
        signedSum K g (ts.map (Prod.map id φ)) = signedSum K (fun q => g (φ q)) ts :=
      fun g φ ts => by simp [signedSum, Function.comp_def]
    have hX : (X.mapSlots (· + 2)).splitTerms d =
        (X.splitTerms d).map (Prod.map id (List.map (mapSlots keepTwo))) := by
      rw [← splitTerms_mapSlots d (g := keepTwo) rfl rfl, mapSlots_mapSlots, mapSlots_mapSlots,
        keepTwo_comp_shift]
    have hT : splitList d (S.map (mapSlots (· + 2))) =
        (splitList d S).map (Prod.map id (List.map (mapSlots keepTwo))) := by
      rw [← splitList_mapSlots d (g := keepTwo) rfl rfl, List.map_map, List.map_map]
      refine congrArg _ (List.map_congr_left fun y _ => ?_)
      simp only [Function.comp_apply, mapSlots_mapSlots, keepTwo_comp_shift]
    have hrename : ∀ s q : List (CellItem L W CI OI OO),
        G (s.map (mapSlots keepTwo) ++ q.map (mapSlots (· + 2))) =
          G (s.map (mapSlots (· + 2)) ++ q.map (mapSlots keepTwo)) := fun s q => by
      obtain ⟨s0, s1, s2, s3, s4⟩ := swapPairs_apply
      rw [← hG.rename swapPairs s4 (s.map (mapSlots keepTwo) ++ q.map (mapSlots (· + 2)))]
      have e : ∀ n, swapPairs (keepTwo n) = n + 2 ∧ swapPairs (n + 2) = keepTwo n := fun n => by
        rcases n with _ | _ | n
        · exact ⟨s0, s2⟩
        · exact ⟨s1, s3⟩
        · rw [show keepTwo (n + 2) = n + 2 + 2 from if_neg (by omega)]
          exact ⟨s4 _ (by omega), s4 _ (by omega)⟩
      simp only [List.map_append, List.map_map, Function.comp_def, mapSlots_mapSlots, e]
    -- the terms that split the two items `x` and one of `l`, in either order
    let SS := signedSum K (fun s => signedSum K
      (fun q => G (s.map (mapSlots (· + 2)) ++ q.map (mapSlots keepTwo))) (splitList d S))
      (X.splitTerms d)
    have hfirst : signedSum K (fun z => signedSum K G (splitList d ((z ++ S).map
        (mapSlots (· + 2))))) (X.splitTerms d) = sign K (X.degree d + 1) • SS := by
      have hI := item_square (hG.context [] l) x
      simp only [List.map_nil, List.nil_append] at hI
      rw [← zero_add (sign K (X.degree d + 1) • SS), ← hI, ← signedSum_add_smul]
      refine signedSum_congr fun s hs => ?_
      rw [sign_congr (K := K) (a := X.degree d + 1) (b := (s.2.map (degree d)).sum)
          (by rw [degree_splitTerms hs, Int.cast_add, Int.cast_sub, ZModModule.sub_eq_add]),
        List.map_append, CellList.splitList_append, signedSum_append,
        hT, List.map_map, show ((s.2.map (mapSlots (· + 2))).map (degree d)).sum =
          (s.2.map (degree d)).sum by
          rw [List.map_map, List.map_congr_left fun y _ => CellList.degree_rename d (· + 2) y]]
      refine congrArg₂ (· + ·) ?_ ?_
      · simp [signedSum, Function.comp_def]
      · simp only [signedSum, sign, List.smul_sum, List.map_map, Function.comp_def, Prod.map_fst,
          Prod.map_snd, id_eq, Int.negOnePow_add, Units.val_mul, Int.cast_mul, mul_smul]
    have hsecond : signedSum K (fun z => signedSum K G (splitList d ((X :: z).map
        (mapSlots (· + 2))))) (splitList d S) = SS := by
      have h0 := ih (hG.context [x] [])
      simp only [List.map_cons, List.map_nil, List.append_nil, List.singleton_append,
        Function.comp_apply] at h0
      simp only [SS, signedSum_comm (K := K) (fun s q : List (CellItem L W CI OI OO) =>
        G (s.map (mapSlots (· + 2)) ++ q.map (mapSlots keepTwo)))]
      rw [← add_zero (signedSum K (fun q : List (CellItem L W CI OI OO) => signedSum K (fun s =>
          G (s.map (mapSlots (· + 2)) ++ q.map (mapSlots keepTwo))) (X.splitTerms d))
          (splitList d S)),
        ← smul_zero (sign K (X.degree d)), ← h0, ← signedSum_add_smul]
      refine signedSum_congr fun q _ => ?_
      rw [List.map_cons, splitList, signedSum_append,
        signedSum_map_add G _ (X.mapSlots (· + 2) :: ·), hX, List.map_map,
        show (X.mapSlots (· + 2)).degree d = X.degree d from
          CellList.degree_rename d _ X]
      refine congrArg₂ (· + ·) ?_ rfl
      simp only [signedSum, List.map_map, Function.comp_def, Prod.map_fst, Prod.map_snd, id_eq,
        hrename]
    rw [List.map_cons, splitList, signedSum_append, signedSum_map_add _ (X.degree d) (X :: ·)]
    rw [show ((X.splitTerms d).map fun t => (t.1, t.2 ++ S)) =
        (X.splitTerms d).map (Prod.map id (· ++ S)) from rfl, hsnd]
    simp only [Function.comp_def]
    rw [hfirst, hsecond]
    exact sign_smul_add_eq_zero (by push_cast; rfl)

end CellItem

namespace CellList

open CellItem

variable {K : Type w} [CommRing K] {L : Type u} {d : ℤ} {α β : OpenClosedBoundary L}

/-- Chains of cells have the symmetries of the relations. -/
theorem isLocalInvariant_chainClass :
    CellItem.IsLocalInvariant (K := K) d fun l : CellList α β => chainClass K d l where
  rename f _ l := chainClass_map_mapSlots f l
  exchange A x y B := chainClass_exchange A B x y
  rotate A h t B := chainClass_rotate A B h t
  reverse A a b B := chainClass_reverse A B a b

/-- **`∂² = 0`**: the boundaries of the terms of the boundary of a cell cancel. -/
theorem signedSum_boundarySum_boundaryTerms (K : Type w) [CommRing K] {L : Type u} (d : ℤ)
    {α β : OpenClosedBoundary L} (l : CellList α β) :
    signedSum K (boundarySum K d) (l.boundaryTerms d) = 0 :=
  list_square isLocalInvariant_chainClass l

end CellList

end ChainFactorization
