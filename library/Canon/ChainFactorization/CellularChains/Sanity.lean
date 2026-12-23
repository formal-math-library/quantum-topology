/-
Tests for the chains of cells in all degrees.
-/
import Canon.ChainFactorization.CellularChains
import Canon.Lemmas.ChainFactorization.Cellular.Boundary.Respects
import Canon.Lemmas.ChainFactorization.Cellular.BoundarySquare
import Canon.Lemmas.ChainFactorization.Cellular.RelationSurface
import Canon.Lemmas.ChainFactorization.ConstantTheory.PointCount
import Canon.Lemmas.ChainFactorization.OpenPresentation.Invariance

/-!
# Tests for the chains of open–closed surfaces

* the empty surface has a nonzero chain, while a list that is no surface has chain `0`;
* the chains of the pairing and of the cap are homogeneous of degree `d`;
* for odd `d` twice the annulus without marked points between two free boundaries of the same
  brane is `0`, the twist by `det^d` being seen;
* the composite of an annulus with a cap and the boundary of the triangle, as chains;
* the boundary of the annulus with two open boundaries is not zero;
* the boundary lowers the degree by one and squares to zero, as a map of chains;
* the disc with four boundaries is a nonzero chain of degree one over `ℚ`, so the signs of
  rotation and exchange are consistent.
-/

namespace ChainFactorization.CellularChainsTests

open CellList CellItem

/-- One closed boundary. -/
abbrev circle : OpenClosedBoundary Bool := ⟨1, 0, Fin.elim0, Fin.elim0⟩

/-- No boundary. -/
abbrev nothing : OpenClosedBoundary Bool := ⟨0, 0, Fin.elim0, Fin.elim0⟩

/-- Two open boundaries from `true` to itself. -/
abbrev pair : OpenClosedBoundary Bool := ⟨0, 2, fun _ => true, fun _ => true⟩

/-- One open boundary from `true` to itself. -/
abbrev loop : OpenClosedBoundary Bool := ⟨0, 1, fun _ => true, fun _ => true⟩

/-- Three open boundaries from `true` to itself. -/
abbrev three : OpenClosedBoundary Bool := ⟨0, 3, fun _ => true, fun _ => true⟩

/-- The annulus without marked points, both of whose boundaries carry `true`. -/
abbrev freeAnnulus : CellList nothing nothing :=
  [.disc [(0, some true), (1, some true)], .edge 0 1]

/-- The disc bounded by an incoming closed boundary. -/
abbrev cap : CellList circle nothing := [.disc [(0, none)], .closedIn 0 0]

/-- The pairing. -/
abbrev pairing : CellList pair nothing :=
  [.disc [(0, some true), (1, some true)], .openIn 0 0, .openIn 1 1]

/-- The empty list is a surface between empty boundaries. -/
theorem isNodal_empty : IsNodal ([] : CellList nothing nothing) :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by simp, by simp, by simp,
    by simp, by simp, by simp, by simp [slots], by simp [closedInSlots]⟩

open Classical in
/-- The value `1` on the empty surface and `0` on all others respects the relations. -/
theorem respectsRelations_isEmpty (K : Type) [CommRing K] (d : ℤ) :
    RespectsRelations K d fun l : CellList nothing nothing => if l = [] then (1 : K) else 0 := by
  intro l c l' hs h
  have key : (l = [] ↔ l' = []) ∧ (l = [] → c = 1) ∨ l ≠ [] ∧ c = 0 := by
    cases h with
    | rename l f => exact .inl ⟨by simp, fun _ => rfl⟩
    | exchange pre post x y => exact .inl ⟨by simp, by simp⟩
    | rotate pre post a t => exact .inl ⟨by simp, by simp⟩
    | reverse pre post a b => exact .inl ⟨by simp, by simp⟩
    | absorbBivalent pre post a b y la lb hy =>
      refine .inl ⟨⟨by simp, fun he => absurd ?_ hy⟩, by simp⟩
      obtain ⟨rfl, rfl⟩ : pre = [] ∧ post = [] := by simpa using he
      have h' : [y, a].Perm [a, b] := by simpa [slots, word, ends] using hs.ends_perm
      exact (List.singleton_perm_singleton.1
        ((List.perm_cons a).1 ((List.Perm.swap y a []).trans h')))
    | absorbUnit pre post a b la lb q r hla hlast => exact .inl ⟨by simp, by simp⟩
    | absorbUnitPair pre post a b x lb hlb => exact .inl ⟨by simp, by simp⟩
    | unitAtDisc pre post a b la lb w hw hla hlw => exact .inr ⟨by simp, rfl⟩
    | unitAtAnnulus pre post a b la lb c v w hv hla hlast => exact .inr ⟨by simp, rfl⟩
  rcases key with ⟨he, h1⟩ | ⟨hne, h0⟩
  · by_cases hl : l = []
    · subst hl
      obtain rfl := he.1 rfl
      exact ⟨fun _ _ => by simp [h1 rfl], fun hn => absurd ⟨hs, rfl⟩ hn⟩
    · exact ⟨fun _ _ => by simp [hl, mt he.2 hl], fun _ => by simp [hl]⟩
  · exact ⟨fun _ _ => by simp [hne, h0], fun _ => by simp [hne]⟩

/-- The chain of the empty surface is not zero: the relations do not kill all chains. -/
theorem chainClass_empty_ne_zero (d : ℤ) :
    chainClass ℚ d ([] : CellList nothing nothing) ≠ 0 := fun h => by
  have h' := liftChains_chainClass (respectsRelations_isEmpty ℚ d) isNodal_empty
  rw [h, map_zero] at h'
  simp at h'

/-- A list that is no surface has chain `0`. -/
theorem chainClass_bareSlot (d : ℤ) :
    chainClass ℚ d ([.disc [(0, some true)]] : CellList nothing nothing) = 0 := by
  have h : ¬ IsNodal ([.disc [(0, some true)]] : CellList nothing nothing) := fun h => by
    simpa [slots, word, ends] using h.ends_perm
  exact chainClass_eq_zero h

/-- The chains of the pairing and of the cap have degree `d`. -/
theorem chainClass_mem_degree (K : Type) [CommRing K] (d : ℤ) :
    chainClass K d pairing ∈ chainsOfDegree K d pair nothing d ∧
      chainClass K d cap ∈ chainsOfDegree K d circle nothing d := by
  have hp : CellList.degree pairing d = d := by
    simp [CellList.degree, CellItem.degree, cellDim, detCount]
  have hc : CellList.degree cap d = d := by
    simp [CellList.degree, CellItem.degree, cellDim, detCount]
  have h₁ := chainClass_mem (K := K) (d := d) pairing
  have h₂ := chainClass_mem (K := K) (d := d) cap
  rw [hp] at h₁
  rw [hc] at h₂
  exact ⟨h₁, h₂⟩

/-- Distinct degrees are independent: a chain of two degrees is `0`. -/
theorem chainsOfDegree_disjoint (K : Type) [CommRing K] (d : ℤ) {m n : ℤ} (h : m ≠ n)
    {x : SurfaceChains K d circle nothing} (hm : x ∈ chainsOfDegree K d circle nothing m)
    (hn : x ∈ chainsOfDegree K d circle nothing n) : x = 0 := by
  obtain ⟨u, rfl⟩ := hm
  obtain ⟨v, hv⟩ := hn
  have := congrArg (DirectSum.component K ℤ (fun k => CellGroup K d circle nothing k) m) hv
  rw [DirectSum.component.lof_self, DirectSum.component.of, dif_neg (Ne.symm h)] at this
  rw [← this, map_zero]

/-- With `d` odd, the exchange of its two boundaries reverses the sign of the annulus without
marked points: twice its chain is `0`. -/
theorem freeAnnulus_two_smul (K : Type) [CommRing K] (d : ℤ) (hd : Odd d) :
    (2 : K) • cellClass K d 0 freeAnnulus = 0 := by
  have hdeg : CellList.degree freeAnnulus d = 0 := by
    simp [CellList.degree, CellItem.degree, cellDim, detCount]
  have hsurf : IsNodal freeAnnulus := by
    refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by simp, by simp,
      ?_, by simp, by simp, by simp, ?_, by simp [closedInSlots, closedInIndex]⟩
    · intro a b h
      obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 1 := by simpa using h
      exact ⟨rfl, rfl⟩
    · intro a ha h
      simp [slots, word] at ha
      rcases ha with rfl | rfl <;> exact absurd h (by decide)
  let turned : CellList nothing nothing :=
    [.disc [(1, some true), (0, some true)], .edge 0 1]
  let back : CellList nothing nothing := [.disc [(0, some true), (1, some true)], .edge 1 0]
  have rel : ∀ {l l' : CellList nothing nothing} {c : ℤ}, IsNodal l → CellList.degree l d = 0 →
      CellRelation d l c l' → cellClass K d 0 l = (c : K) • cellClass K d 0 l' :=
    fun hl hl' h => cellClass_eq_of_relation ⟨hl, hl'⟩ h
  have h1 : cellClass K d 0 freeAnnulus = cellClass K d 0 turned := by
    refine (rel hsurf hdeg (.rotate [] [.edge 0 1] (0, some true) [(1, some true)])).trans ?_
    simp [rotationSign, turned]
  have hturned : IsNodal turned := by
    refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by simp [turned],
      by simp [turned], ?_, by simp [turned], by simp [turned], by simp [turned], ?_,
      by simp [turned, closedInSlots, closedInIndex]⟩
    · intro a b h
      obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 1 := by simpa [turned] using h
      exact ⟨rfl, rfl⟩
    · intro a ha h
      simp [turned, slots, word] at ha
      rcases ha with rfl | rfl <;> exact absurd h (by decide)
  have hdeg' : CellList.degree turned d = 0 := by
    simp [turned, CellList.degree, CellItem.degree, cellDim, detCount]
  have h2 : cellClass K d 0 turned = cellClass K d 0 back := by
    refine (rel hturned hdeg' (.rename turned (Equiv.swap 0 1))).trans ?_
    simp [turned, back, mapSlots]
  have hback : IsNodal back := by
    refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by simp [back],
      by simp [back], ?_, by simp [back], by simp [back], by simp [back], ?_,
      by simp [back, closedInSlots, closedInIndex]⟩
    · intro a b h
      obtain ⟨rfl, rfl⟩ : a = 1 ∧ b = 0 := by simpa [back] using h
      exact ⟨rfl, rfl⟩
    · intro a ha h
      simp [back, slots, word] at ha
      rcases ha with rfl | rfl <;> exact absurd h (by decide)
  have hdeg'' : CellList.degree back d = 0 := by
    simp [back, CellList.degree, CellItem.degree, cellDim, detCount]
  have h3 : cellClass K d 0 back = -cellClass K d 0 freeAnnulus := by
    refine (rel hback hdeg'' (.reverse [.disc [(0, some true), (1, some true)]] [] 1 0)).trans ?_
    simp [Int.negOnePow_odd d hd]
  rw [two_smul]
  nth_rewrite 1 [h1, h2, h3]
  exact neg_add_cancel _

/-- An annulus with one open boundary glued into a cap is the disc; the triangle has no boundary. -/
theorem glueSum_cap_boundarySum_triangle (K : Type) [CommRing K] :
    glueSum K 1 ([.annulus 0 [(0, some true)], .openIn 0 0] : CellList loop circle) cap =
        chainClass K 1 ([.disc [(0, some true)], .openIn 0 0] : CellList loop nothing) ∧
      boundarySum K 1 ([.disc [(0, some true), (1, some true), (2, some true)],
        .openIn 0 0, .openIn 1 1, .openIn 2 2] : CellList three nothing) = 0 := by
  refine ⟨?_, ?_⟩
  · rw [glueSum, show glueTerms 1 ([.annulus 0 [(0, some true)], .openIn 0 0] :
      CellList loop circle) cap = [(0, [.disc [(0, some true)], .openIn 0 0])] from rfl]
    simp [signedSum]
  · rw [boundarySum, show boundaryTerms 1 (
      [.disc [(0, some true), (1, some true), (2, some true)],
      .openIn 0 0, .openIn 1 1, .openIn 2 2] : CellList three nothing) = [] from rfl]
    simp [signedSum]

/-- Two open boundaries, from `false` to `true` and back. -/
abbrev loops : OpenClosedBoundary Bool := ⟨0, 2, ![false, true], ![true, false]⟩

/-- Whether an item is an annulus whose first corner carries `true`. -/
def startsTrue {W CI OI OO : Type} : CellItem Bool W CI OI OO → Bool
  | .annulus _ ((_, some true) :: _) => true
  | _ => false

theorem startsTrue_mapSlots {W CI OI OO : Type} (f : ℕ → ℕ) (x : CellItem Bool W CI OI OO) :
    startsTrue (x.mapSlots f) = startsTrue x := by
  rcases x with _ | _ | ⟨c, _ | ⟨⟨a, _ | b⟩, w⟩⟩ | _ | _ | _ | _ <;>
    simp [startsTrue, mapSlots]
  cases b <;> rfl

theorem startsTrue_mapEnds {W CI OI OO : Type} (f : ℕ → ℕ) (x : CellItem Bool W CI OI OO) :
    startsTrue (x.mapEnds f) = startsTrue x := by
  cases x <;> rfl

open Classical in
/-- `1` on cells of dimension `0` with an annulus starting on the brane `true`. -/
noncomputable def startValue (K : Type) [CommRing K] (l : CellList loops circle) : K :=
  if l.degree 0 = 0 ∧ l.any startsTrue then 1 else 0

theorem respectsRelations_startValue (K : Type) [CommRing K] :
    RespectsRelations K 0 (startValue K) := by
  intro l c l' hs h
  by_cases hd : l.degree 0 = 0
  swap
  · exact ⟨fun _ e => by simp [startValue, hd, e], fun _ => by simp [startValue, hd]⟩
  -- a relation between cells of dimension zero has coefficient one
  obtain ⟨h₁, h₂⟩ := respectsRelations_pointWeight (K := ℤ) l c l' hs h
  have hn : l'.IsNodal ∧ l'.degree 0 = l.degree 0 := by
    by_contra hn
    simpa [pointWeight, hd] using h₂ hn
  have hc : c = 1 := by simpa [pointWeight, hd, hn.2, eq_comm] using h₁ hn.1 hn.2
  refine ⟨fun _ _ => ?_, fun hn' => absurd hn hn'⟩
  have hany : l'.any startsTrue = l.any startsTrue := by
    cases h with
    | rename l f => simp [Function.comp_def, startsTrue_mapSlots]
    | exchange pre post x y => simp [Bool.or_left_comm]
    | absorbBivalent pre post a b y la lb hy =>
      simp only [List.any_map, Function.comp_def, startsTrue_mapEnds]
      simp only [List.any_append, List.any_cons]
      rfl
    | unitAtAnnulus => exact absurd hc zero_ne_one
    | _ => simp [startsTrue]
  simp [startValue, hn.2, hany, hc]

/-- The boundary of the annulus with two open boundaries between the branes is not zero, whatever
the coefficients. -/
theorem boundarySum_annulusTwo_ne_zero (K : Type) [CommRing K] [Nontrivial K] :
    boundarySum K 0 ([.annulus 0 [(0, some true), (1, some false)], .openIn 0 0,
      .openIn 1 1] : CellList loops circle) ≠ 0 := by
  classical
  intro h
  have hb : boundaryTerms 0 ([.annulus 0 [(0, some true), (1, some false)], .openIn 0 0,
      .openIn 1 1] : CellList loops circle) =
      [(3, [.annulus 0 [(0, some true)], .disc [(3, some false), (2, some true), (1, some true)],
          .edge 0 1, .openIn 0 2, .openIn 1 3]),
       (2, [.annulus 0 [(0, some false)], .disc [(2, some true), (3, some false), (1, some false)],
          .edge 0 1, .openIn 0 2, .openIn 1 3])] := rfl
  have hv : ∀ l : CellList loops circle,
      liftChains (startValue K) (respectsRelations_startValue K) (chainClass K 0 l) =
        if l.IsNodal then startValue K l else 0 := fun l => by
    by_cases hl : l.IsNodal
    · rw [if_pos hl, liftChains_chainClass _ hl]
    · rw [if_neg hl, chainClass_eq_zero hl, map_zero]
  have hsurf : IsNodal ([.annulus 0 [(0, some true)],
      .disc [(3, some false), (2, some true), (1, some true)], .edge 0 1, .openIn 0 2,
      .openIn 1 3] : CellList loops circle) := by
    refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by simp, by simp,
      ?_, ?_, by simp, by simp, ?_, by simp [closedInSlots, closedInIndex]⟩
    · intro a b h
      obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 1 := by simpa using h
      exact ⟨rfl, rfl⟩
    · intro o a h
      have : o = 0 ∧ a = 2 ∨ o = 1 ∧ a = 3 := by simpa using h
      rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩
    · intro a ha h
      simp [slots, word] at ha
      rcases ha with rfl | rfl | rfl | rfl <;> exact absurd h (by decide)
  have h' := congrArg (liftChains (startValue K) (respectsRelations_startValue K)) h
  rw [boundarySum, hb, map_zero] at h'
  simp [signedSum, hv, hsurf, startValue, startsTrue, CellList.degree, CellItem.degree,
    cellDim, Int.negOnePow_def] at h'

/-- Four open boundaries between the branes `0, 1, 2, 3` in cyclic order. -/
abbrev fourBranes : OpenClosedBoundary (Fin 4) :=
  ⟨0, 4, ![3, 0, 1, 2], ![0, 1, 2, 3]⟩

/-- No boundary. -/
abbrev noBranes : OpenClosedBoundary (Fin 4) := ⟨0, 0, Fin.elim0, Fin.elim0⟩

/-- The sign of a disc with the four branes, from the brane after its first slot. -/
def squareSign {W CI OI OO : Type} : CellItem (Fin 4) W CI OI OO → ℚ
  | .disc [(_, some a), (_, some b), (_, some c), (_, some e)] =>
    if b = a + 1 ∧ c = a + 2 ∧ e = a + 3 then (-1) ^ (a : ℕ) else 0
  | _ => 0

theorem squareSign_mapSlots {W CI OI OO : Type} (f : ℕ → ℕ) (x : CellItem (Fin 4) W CI OI OO) :
    squareSign (x.mapSlots f) = squareSign x := by
  rcases x with _ | w | _ | _ | _ | _ | _ <;> try rfl
  rcases w with _ | ⟨⟨i, _ | a⟩, _ | ⟨⟨j, _ | b⟩, _ | ⟨⟨k, _ | c⟩, _ | ⟨⟨m, _ | e⟩, _ | q⟩⟩⟩⟩ <;>
    rfl

theorem squareSign_mapEnds {W CI OI OO : Type} (f : ℕ → ℕ) (x : CellItem (Fin 4) W CI OI OO) :
    squareSign (x.mapEnds f) = squareSign x := by
  rcases x with _ | _ | _ | _ | _ | _ | _ <;> rfl

theorem squareSign_of_length {W CI OI OO : Type} {w : List (ℕ × Option (Fin 4))}
    (h : w.length ≠ 4) : squareSign (.disc w : CellItem (Fin 4) W CI OI OO) = 0 := by
  rcases w with _ | ⟨⟨i, _ | a⟩, _ | ⟨⟨j, _ | b⟩, _ | ⟨⟨k, _ | c⟩, _ | ⟨⟨m, _ | e⟩, _ | q⟩⟩⟩⟩ <;>
    first | rfl | simp at h

theorem squareSign_eq_zero_of_degree {W CI OI OO : Type} {x : CellItem (Fin 4) W CI OI OO}
    (h : x.degree 0 = 0) : squareSign x = 0 := by
  rcases x with _ | w | _ | _ | _ | _ | _ <;> try rfl
  refine squareSign_of_length fun hw => ?_
  simp [CellItem.degree, cellDim, hw] at h

theorem squareSign_rotate {W CI OI OO : Type} (h : ℕ × Option (Fin 4))
    (t : List (ℕ × Option (Fin 4))) (ht : (h :: t).length = 4) :
    squareSign (.disc (h :: t) : CellItem (Fin 4) W CI OI OO) =
      -squareSign (.disc (t ++ [h]) : CellItem (Fin 4) W CI OI OO) := by
  rcases t with _ | ⟨⟨j, b⟩, _ | ⟨⟨k, c⟩, _ | ⟨⟨m, e⟩, _ | q⟩⟩⟩ <;> simp at ht
  obtain ⟨i, a⟩ := h
  rcases a with _ | a <;> rcases b with _ | b <;> rcases c with _ | c <;> rcases e with _ | e <;>
    try simp [squareSign]
  revert a b c e
  decide

/-- The signed number of squares in cells of degree one. -/
def squareValue (l : CellList fourBranes noBranes) : ℚ :=
  if l.degree 0 = 1 then (l.map squareSign).sum else 0

theorem respectsRelations_squareValue : RespectsRelations ℚ 0 squareValue := by
  intro l c l' hs h
  have hdeg : ∀ x ∈ l, 0 ≤ CellItem.degree 0 x := fun x hx => by
    rcases x with _ | w | ⟨e, w⟩ | _ | _ | _ | _ <;> try simp [CellItem.degree, cellDim]
    exact e.elim0
  have hsplit : ∀ p q : CellList fourBranes noBranes, ∀ x, l = p ++ x :: q → l.degree 0 = 1 →
      1 ≤ CellItem.degree 0 x → CellItem.degree 0 x = 1 ∧
        (p.map squareSign).sum = 0 ∧ (q.map squareSign).sum = 0 := by
    rintro p q x rfl h1 hx
    have hp : ∀ y ∈ p.map (CellItem.degree 0), (0 : ℤ) ≤ y := fun y hy => by
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
      exact hdeg z (by simp [hz])
    have hq : ∀ y ∈ q.map (CellItem.degree 0), (0 : ℤ) ≤ y := fun y hy => by
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
      exact hdeg z (by simp [hz])
    simp only [CellList.degree, List.map_append, List.map_cons, List.sum_append,
      List.sum_cons] at h1
    have := List.sum_nonneg hp
    have := List.sum_nonneg hq
    refine ⟨by omega, List.sum_eq_zero fun y hy => ?_, List.sum_eq_zero fun y hy => ?_⟩
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
      refine squareSign_eq_zero_of_degree ?_
      have := List.single_le_sum hp _ (List.mem_map_of_mem hz)
      have := hdeg z (by simp [hz])
      omega
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
      refine squareSign_eq_zero_of_degree ?_
      have := List.single_le_sum hq _ (List.mem_map_of_mem hz)
      have := hdeg z (by simp [hz])
      omega
  have keep : c ≠ 0 → squareValue l = (c : ℚ) * squareValue l' := by
    intro hc
    have hd := h.degree_eq hc
    simp only [squareValue, hd]
    by_cases h1 : l.degree 0 = 1
    swap
    · simp [h1]
    rw [if_pos h1, if_pos h1]
    cases h with
    | rename l f => simp [Function.comp_def, squareSign_mapSlots]
    | exchange pre post x y =>
      have hxy : x.degree 0 * y.degree 0 = 0 := by
        by_contra hne
        obtain ⟨hx, hy⟩ := mul_ne_zero_iff.1 hne
        have hx' := hdeg x (by simp)
        have hy' := hdeg y (by simp)
        obtain ⟨-, -, h2⟩ := hsplit pre (y :: post) x rfl h1 (by omega)
        have hp : ∀ z ∈ pre.map (CellItem.degree 0), (0 : ℤ) ≤ z := fun z hz => by
          obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hz
          exact hdeg u (by simp [hu])
        have hq : ∀ z ∈ post.map (CellItem.degree 0), (0 : ℤ) ≤ z := fun z hz => by
          obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hz
          exact hdeg u (by simp [hu])
        have := List.sum_nonneg hp
        have := List.sum_nonneg hq
        simp only [CellList.degree, List.map_append, List.map_cons, List.sum_append,
          List.sum_cons] at h1
        omega
      simp [hxy]
      ring
    | rotate pre post a t =>
      by_cases h4 : (a :: t).length = 4
      · obtain ⟨-, hp, hq⟩ := hsplit pre post (.disc (a :: t)) rfl h1 (by
          simp [CellItem.degree, cellDim] at h4 ⊢; omega)
        simp [hp, hq, squareSign_rotate a t h4, rotationSign, show t.length = 3 by simpa using h4]
      · have hle : (a :: t).length ≤ 3 := by
          by_contra hgt
          obtain ⟨h5, -, -⟩ := hsplit pre post (.disc (a :: t)) rfl h1 (by
            simp [CellItem.degree, cellDim] at hgt ⊢; omega)
          simp [CellItem.degree, cellDim] at h5 hgt h4
          omega
        have e : ((a :: t).length - 3 : ℕ) = 0 := by omega
        simp only [rotationSign, e, List.map_append, List.map_cons, List.sum_append,
          List.sum_cons, squareSign_of_length h4,
          squareSign_of_length (w := t ++ [a]) (by simpa using h4)]
        simp
    | reverse pre post a b => simp [squareSign]
    | absorbBivalent pre post a b y la lb hy =>
      simp [squareSign_mapEnds, squareSign_of_length, Function.comp_def]
      simp [squareSign]
    | absorbUnit pre post a b la lb q r hla hlast => simp [squareSign]
    | absorbUnitPair pre post a b x lb hlb => simp [squareSign]
    | unitAtDisc => exact absurd rfl hc
    | unitAtAnnulus => exact absurd rfl hc
  by_cases hc : c = 0
  · have h0 : squareValue l = 0 := by
      cases h with
      | rename => exact absurd hc one_ne_zero
      | exchange => exact absurd hc (Units.ne_zero _)
      | rotate => exact absurd hc (by rw [rotationSign]; exact Units.ne_zero _)
      | reverse => exact absurd hc (Units.ne_zero _)
      | absorbBivalent => exact absurd hc one_ne_zero
      | absorbUnit => exact absurd hc one_ne_zero
      | absorbUnitPair => exact absurd hc one_ne_zero
      | unitAtAnnulus pre post a b la lb e => exact e.elim0
      | unitAtDisc pre post a b la lb w hw hla hlw =>
        by_cases h1 : CellList.degree (pre ++ CellItem.disc [(b, lb)] :: CellItem.edge a b ::
          CellItem.disc ((a, la) :: w) :: post : CellList fourBranes noBranes) 0 = 1
        swap
        · rw [squareValue, if_neg h1]
        obtain ⟨h5, hp, hq⟩ := hsplit (pre ++ [.disc [(b, lb)], .edge a b]) post
          (.disc ((a, la) :: w)) (by simp) h1 (by simp [CellItem.degree, cellDim]; omega)
        obtain ⟨p, v, -, rfl, rfl, hlast⟩ := hs.unit_branes rfl (a := a) (b := b) (lb := lb)
          (la := la) (w := w) (by simp) (by simp) (by simp)
        have hv : v.length = 3 := by simp [CellItem.degree, cellDim] at h5 hw; omega
        rcases v with _ | ⟨⟨j, x⟩, _ | ⟨⟨k, y⟩, _ | ⟨⟨m, z⟩, _ | q⟩⟩⟩ <;> simp at hv
        simp at hlast hp
        subst hlast
        simp [squareValue, squareSign] at hp ⊢
        intro _
        simp [hp, hq]
    subst hc
    exact ⟨fun _ _ => by simp [h0], fun _ => h0⟩
  · exact ⟨fun _ _ => by rw [keep hc]; rfl, fun hn => absurd ⟨h.isNodal hs hc, h.degree_eq hc⟩ hn⟩

/-- The square with incoming boundaries, `D(λ₀, …, λ₃)` of the source. -/
abbrev squareDisc : CellList fourBranes noBranes :=
  [.disc [(0, some 0), (1, some 1), (2, some 2), (3, some 3)],
    .openIn 0 0, .openIn 1 1, .openIn 2 2, .openIn 3 3]

/-- The square is a surface. -/
theorem isNodal_squareDisc : IsNodal squareDisc := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by simp, by simp,
    by simp, ?_, by simp, by simp, ?_, by simp [closedInSlots, closedInIndex]⟩
  · intro o a h
    have : o = 0 ∧ a = 0 ∨ o = 1 ∧ a = 1 ∨ o = 2 ∧ a = 2 ∨ o = 3 ∧ a = 3 := by simpa using h
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩
  · intro a ha h
    simp [slots, word] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> exact absurd h (by decide)

/-- The square is a nonzero chain of degree one over `ℚ`. -/
theorem chainClass_squareDisc_ne_zero :
    chainClass ℚ 0 squareDisc ≠ 0 ∧
      chainClass ℚ 0 squareDisc ∈ chainsOfDegree ℚ 0 fourBranes noBranes 1 := by
  have hs := isNodal_squareDisc
  have hd : CellList.degree squareDisc 0 = 1 := by
    simp [CellList.degree, CellItem.degree, cellDim]
  refine ⟨fun h => ?_, hd ▸ chainClass_mem _⟩
  have h' := congrArg (liftChains squareValue respectsRelations_squareValue) h
  rw [liftChains_chainClass _ hs, map_zero, squareValue, if_pos hd] at h'
  simp [squareSign] at h'

universe u' w'

variable (K : Type w') [CommRing K] {B : Type u'} (d : ℤ) {α β : OpenClosedBoundary B}

/-- The boundary of a cell has one degree less. -/
theorem boundarySum_mem_degree {l : CellList α β} (hl : l.IsNodal) :
    boundarySum K d l ∈ chainsOfDegree K d α β (l.degree d - 1) :=
  signedSum_mem_chainsOfDegree fun _ ht => (isNodal_boundaryTerms d hl ht).2

/-- The boundary squares to zero: the map that it induces on chains kills the boundary of every
cell, so the signs of the two ways of degenerating twice cancel. -/
theorem boundary_boundarySum {l : CellList α β} (hl : l.IsNodal) :
    liftChains (boundarySum K d) (respects_boundarySum K d) (boundarySum K d l) = 0 := by
  have h := signedSum_boundarySum_boundaryTerms K d l
  rw [boundarySum, map_signedSum]
  refine Eq.trans (signedSum_congr fun t ht => ?_) h
  exact liftChains_chainClass _ (isNodal_boundaryTerms d hl ht).1

end ChainFactorization.CellularChainsTests
