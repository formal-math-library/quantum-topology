import Canon.Lemmas.LatticeConjectures.Skein.CellSpace.CentreCharts
import Canon.Lemmas.Surface.TypeGenus

/-!
# Cellulations are the plaquette curves whose three-cells are balls

A cone over a closed surface is a ball exactly when the surface is a sphere.  For plaquette curves
with connected links the three-cells of the glued space are the cones over their links, and the
count of vertices, edges, two-cells and pieces that defines a cellulation says that all of these
links are spheres.

## Main results

* `Checks.CellulationBalls.isCellulation_of_forall_genus_eq_zero`: links of genus zero suffice.
* `Checks.CellulationBalls.isCellulation_iff_forall_nonempty_sphere`: the two conditions agree.
-/

namespace Checks.CellulationBalls

open CombinatorialMapB Function LatticeConjectures LatticeConjectures.PlaquetteCurves
  LatticeConjectures.SimplexGluing Metric Surface

section Flags

variable {Φ : Type*} {c : Fin 3 → Φ → Φ} {ε : Φ → Bool}

/-- Connected flags whose changes are involutions reversing a sign glue their triangles to a closed
oriented surface, whose genus is counted by flags and classes of corners. -/
theorem exists_isOfType_space (hinv : ∀ i, Involutive (c i)) (hε : ∀ i f, ε (c i f) = !ε f)
    [Finite Φ] [Nonempty Φ] (hconn : ∀ f g, changeSetoid c Set.univ f g) :
    ∃ g, IsOfType (Space c) g 0 0 ∧
      4 * g + 2 * Nat.card (Σ i : Fin 3, Quotient (changeSetoid c {j | j ≠ i})) =
        Nat.card Φ + 4 := by
  classical
  have : Fintype Φ := Fintype.ofFinite Φ
  have : Fact (SideLeTwo (FlagSurface.side hε)) := ⟨FlagSurface.sideLeTwo_side hinv hε⟩
  have hsurj := FlagSurface.exists_side_eq hε
  have hclosed := FlagSurface.exists_ne_side_eq hinv hε
  obtain ⟨f₀⟩ := (inferInstance : Nonempty Φ)
  have := FlagSurface.connectedSpace_side hinv hε f₀ (fun f => hconn f f₀)
  obtain ⟨g, hg, hcount⟩ := FlagSurface.exists_isOfType_side hinv hε hconn
  obtain ⟨K, _, _, _, o, W, T, U, lam, -, -, -, hK, -, hside, -⟩ :=
    IdealRealization.exists_closedTriangulation (side := FlagSurface.side hε) hsurj
      (fun f k hb => by
        obtain ⟨⟨g, l⟩, hne, hgl⟩ := hclosed (f, k)
        exact hne (hb (g, l) hgl))
      hg
  obtain ⟨side', _, _, _, e, _⟩ := T
  obtain rfl : side' = FlagSurface.side hε := hside
  exact ⟨g, hK.of_homeomorph ((FlagSurface.spaceHomeomorph hinv hε).trans e).symm, hcount⟩

/-- When every class of flags under three changes glues a surface of genus zero, twice the classes
of corners are the flags and four times the classes. -/
theorem sum_two_mul_card_corners_eq {ι Ψ : Type*} [Finite Ψ] {c : ι → Ψ → Ψ} {ε : Ψ → Bool}
    (e : Fin 3 → ι) {S : Set ι} (he : e '' Set.univ = S) (hinv : ∀ i, Involutive (c (e i)))
    (hε : ∀ i f, ε (c (e i) f) = !ε f)
    (h : ∀ (K : Quotient (changeSetoid c S)) (g : ℕ), IsOfType
      (Space (classChange c S K e fun i => he ▸ ⟨i, trivial, rfl⟩)) g 0 0 → g = 0) :
    2 * ∑ i, Nat.card (Quotient (changeSetoid c (e '' {j | j ≠ i}))) =
      Nat.card Ψ + 4 * Nat.card (Quotient (changeSetoid c S)) := by
  classical
  have := Fintype.ofFinite (Quotient (changeSetoid c S))
  simp only [card_quotient_eq_sum c S e fun i => he ▸ ⟨i, trivial, rfl⟩]
  rw [Finset.sum_comm, Finset.mul_sum,
    ← Nat.card_congr (Equiv.sigmaFiberEquiv (Quotient.mk (changeSetoid c S))), Nat.card_sigma,
    Nat.card_eq_fintype_card, ← Finset.card_univ, mul_comm 4, ← smul_eq_mul (a := Finset.card _),
    ← Finset.sum_const, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun K _ => ?_
  obtain ⟨f₀, hf₀⟩ := Quotient.exists_rep K
  have : Nonempty (ClassFlag c S K) := ⟨⟨f₀, hf₀⟩⟩
  obtain ⟨g, hg, hcount⟩ := exists_isOfType_space (ε := fun f : ClassFlag c S K => ε f.1)
    (fun i f => Subtype.ext (hinv i f.1)) (fun i f => hε i f.1)
    (FlagSurface.changeSetoid_classChange_univ e he K)
  rw [h K g hg, mul_zero, zero_add] at hcount
  rw [← Nat.card_sigma]
  exact hcount

end Flags

universe u

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] {Γ : CombinatorialMapB D V E F}
  {P : Type*} (L : PlaquetteCurves Γ P)

/-- The flags at one edge of a three-cell are four. -/
theorem four_mul_card_edges_le :
    4 * Nat.card (Quotient (changeSetoid L.change {0, 2})) ≤ Nat.card L.Flag := by
  let Q := Quotient (changeSetoid L.change {0, 2})
  let n : Bool → L.Flag → L.Flag := fun b f => bif b then L.change 2 f else f
  let m : Bool → L.Flag → L.Flag := fun b f => bif b then L.change 0 f else f
  have hn : ∀ b f, (n b f).1.1.1 = f.1.1.1 := fun b f => by
    cases b
    · rfl
    · exact L.otherCell_dart f
  have h0 : ∀ b f, Quotient.mk (changeSetoid L.change {0, 2}) (m b f) = Quotient.mk _ f :=
    fun b f => by
      cases b
      · rfl
      · exact (Quotient.sound (changeSetoid_change L.change (S := {0, 2}) (Or.inl rfl) f)).symm
  have h2 : ∀ b f, Quotient.mk (changeSetoid L.change {0, 2}) (n b f) = Quotient.mk _ f :=
    fun b f => by
      cases b
      · rfl
      · exact (Quotient.sound (changeSetoid_change L.change (S := {0, 2}) (Or.inr rfl) f)).symm
  have hinj : Injective fun k : Q × Bool × Bool => m k.2.1 (n k.2.2 k.1.out) := by
    rintro ⟨q, a, b⟩ ⟨q', a', b'⟩ h
    simp only at h
    obtain rfl : q = q' := by
      rw [← q.out_eq, ← q'.out_eq, ← h2 b, ← h0 a, h, h0, h2]
    have hb : n b q.out = n b' q.out → b = b' := fun e => by
      cases b <;> cases b'
      · rfl
      · exact absurd e.symm (L.change_ne 2 q.out)
      · exact absurd e (L.change_ne 2 q.out)
      · rfl
    have hd : ∀ b b', L.change 0 (n b q.out) ≠ n b' q.out := fun b b' e => by
      have := congrArg (fun f : L.Flag => f.1.1.1) e
      simp only [hn] at this
      exact Γ.flip_ne _ ((L.dart_otherEnd _).symm.trans this |>.trans (hn b _).symm)
    cases a <;> cases a'
    · exact congrArg (fun b => (q, false, b)) (hb h)
    · exact absurd h.symm (hd b' b)
    · exact absurd h (hd b b')
    · exact congrArg (fun b => (q, true, b)) (hb ((L.involutive_change 0).injective h))
  have h := Nat.card_le_card_of_injective _ hinj
  rw [Nat.card_prod, Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool,
    mul_comm] at h
  exact h

/-- From a middle of an edge the changes of vertex and edge lead to the next one on the curve. -/
theorem changeSetoid_next_middle {x : Γ.SidePoint L.mid L.corner} (hx : x.2.1 = false) {k : ℕ}
    (hk : ∀ j, j < k → (L.next^[j + 1] x).2.1 = true) (hend : (L.next^[k + 1] x).2.1 = false)
    (s : Bool) : ∃ b, changeSetoid L.change {0, 1} ((⟨x, hx⟩, b) : L.Flag)
      (⟨L.next^[k + 1] x, hend⟩, s) := by
  refine ⟨not^[k + 2] s, ?_⟩
  have h1 := changeSetoid_change L.change (S := {0, 1}) (i := 1) (Or.inr rfl)
    (⟨x, hx⟩, not^[k + 2] s)
  have h0 := changeSetoid_change L.change (S := {0, 1}) (i := 0) (Or.inl rfl)
    (L.change 1 (⟨x, hx⟩, not^[k + 2] s))
  refine (changeSetoid L.change {0, 1}).trans h1 ?_
  convert h0 using 1
  rw [show L.change 1 = L.otherEdge from rfl, show L.change 0 = L.otherEnd from rfl,
    L.otherEdge_eq _ hk hend, L.otherEnd_eq]
  refine Prod.ext (Subtype.ext (iterate_succ_apply' _ _ _)) ?_
  have hnot : ∀ (m : ℕ) (b : Bool), not^[m] (not^[m] b) = b := fun m b => by
    induction m with
    | zero => rfl
    | succ m ih => rw [iterate_succ_apply, iterate_succ_apply', Bool.not_not, ih]
  exact ((iterate_succ_apply' not (k + 1) _).symm.trans (hnot (k + 2) s)).symm

/-- The changes of vertex and edge lead from a flag at the start of a curve to each middle of an
edge on it. -/
theorem exists_changeSetoid_start (p : P) (n : ℕ) :
    ∀ (h : (L.next^[n] (L.start p)).2.1 = false) (s : Bool), ∃ b,
      changeSetoid L.change {0, 1} ((⟨L.start p, L.start_mid p⟩, b) : L.Flag)
        (⟨L.next^[n] (L.start p), h⟩, s) := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro h s
    obtain rfl | hn := Nat.eq_zero_or_pos n
    · exact ⟨s, (changeSetoid L.change {0, 1}).refl _⟩
    let Q : ℕ → Prop := fun m => (L.next^[m] (L.start p)).2.1 = false
    have hm : Q (Nat.findGreatest Q (n - 1)) :=
      Nat.findGreatest_spec (P := Q) (Nat.zero_le _) (L.start_mid p)
    have hle : Nat.findGreatest Q (n - 1) ≤ n - 1 := Nat.findGreatest_le _
    have hgr : ∀ k, Nat.findGreatest Q (n - 1) < k → k ≤ n - 1 → ¬ Q k := fun k hk hk' =>
      Nat.findGreatest_is_greatest hk hk'
    generalize Nat.findGreatest Q (n - 1) = m at hm hle hgr
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 + m := ⟨n - 1 - m, by omega⟩
    have hit : ∀ j, L.next^[j + m] (L.start p) = L.next^[j] (L.next^[m] (L.start p)) := fun j =>
      iterate_add_apply _ _ _ _
    have hend : (L.next^[k + 1] (L.next^[m] (L.start p))).2.1 = false := hit (k + 1) ▸ h
    obtain ⟨b, hb⟩ := changeSetoid_next_middle L hm (k := k) (fun j hj => by
      rw [← hit, ← Bool.not_eq_false]
      exact hgr (j + 1 + m) (by omega) (by omega)) hend s
    obtain ⟨b', hb'⟩ := ih m (by omega) hm b
    refine ⟨b', (changeSetoid L.change {0, 1}).trans hb' ?_⟩
    rwa [show (⟨L.next^[k + 1 + m] (L.start p), h⟩, s) = ((⟨_, hend⟩, s) : L.Flag) from
      Prod.ext (Subtype.ext (hit (k + 1))) rfl]

/-- The two sides of the curves are all classes of flags under the changes of vertex and edge. -/
theorem card_curveSides_le [Finite P] :
    Nat.card (Quotient (changeSetoid L.change {0, 1})) ≤ 2 * Nat.card P := by
  have hs : Surjective fun k : P × Bool => Quotient.mk (changeSetoid L.change {0, 1})
      (⟨L.start k.1, L.start_mid k.1⟩, k.2) := by
    intro q
    obtain ⟨⟨⟨x, hx⟩, s⟩, rfl⟩ := Quotient.exists_rep q
    obtain ⟨p, ⟨n, hn | hn⟩, -⟩ := L.cover x
    · subst hn
      obtain ⟨b, hb⟩ := exists_changeSetoid_start L p n hx s
      exact ⟨(p, b), Quotient.sound hb⟩
    · have hj : L.next^[n + 1] (L.start p) = joinPoint x := by
        rw [iterate_succ_apply', show L.next^[n] (L.start p) = L.chord x from hn,
          PlaquetteCurves.next, L.chord_chord]
      obtain ⟨b, hb⟩ := exists_changeSetoid_start L p (n + 1)
        (by rw [hj, joinPoint_side]; exact hx) (!s)
      refine ⟨(p, b), Quotient.sound ((changeSetoid L.change {0, 1}).trans hb ?_)⟩
      have h0 := changeSetoid_change L.change (S := {0, 1}) (i := 0) (Or.inl rfl)
        (⟨x, hx⟩, s)
      refine (changeSetoid L.change {0, 1}).symm ?_
      convert h0 using 1
      rw [show L.change 0 = L.otherEnd from rfl, L.otherEnd_eq]
      exact Prod.ext (Subtype.ext hj) rfl
  have h := Nat.card_le_card_of_surjective _ hs
  rwa [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, mul_comm] at h

/-- Gaps in one piece at a vertex are in one piece of the cut surface. -/
theorem mk_eq_of_vertexPiece_eq {a b : L.Gap} (h : L.vertexPiece a = L.vertexPiece b) :
    Quot.mk L.AreAdjacent a = Quot.mk L.AreAdjacent b := by
  have h' : Relation.EqvGen _ a b := Quotient.exact h
  clear h
  induction h' with
  | rel a b h =>
    obtain h | ⟨-, rfl⟩ := h
    · exact (sup_sameCycle_iff L a b).1
        ((le_sup_left : Equiv.Perm.SameCycle.setoid (cutTurn L) ≤ _) h)
    · exact Quot.sound (Or.inl rfl)
  | refl a => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih ih' => exact ih.trans ih'

/-- There are at most as many pieces of the cut surface as three-cells. -/
theorem card_pieces_le (hmid : ∀ e, ∃ top, L.mid e top ≠ 0) :
    Nat.card (Quot L.AreAdjacent) ≤ Nat.card (Quotient (changeSetoid L.change {i | i ≠ 3})) := by
  let φ : L.Flag → Quot L.AreAdjacent := fun f => Quot.mk _ (L.sidedGap (f.1.1, f.2))
  have hφ : ∀ i ∈ ({i | i ≠ 3} : Set (Fin 4)), ∀ f, φ (L.change i f) = φ f := by
    intro i hi f
    fin_cases i
    · have h : L.sidedGap ((L.otherEnd f).1.1, (L.otherEnd f).2) =
          L.joinGap (L.sidedGap (f.1.1, f.2)) := by
        rw [L.otherEnd_eq]
        obtain ⟨⟨x, hx⟩, s⟩ := f
        cases s
        · simp [sidedGap, joinGap_gapBefore, hx]
        · simp [sidedGap, joinGap_gapAfter, hx]
      refine (congrArg (Quot.mk L.AreAdjacent) h).trans (Eq.symm ?_)
      exact Quot.sound (Or.inl rfl)
    · exact mk_eq_of_vertexPiece_eq L (L.flagPiece_otherEdge f)
    · exact mk_eq_of_vertexPiece_eq L (L.flagPiece_otherCell f)
    · exact absurd rfl hi
  exact card_le_classes L.change _ φ hφ fun q => by
    obtain ⟨g, rfl⟩ := Quot.exists_rep q
    obtain ⟨f, hf⟩ := L.flagPiece_surjective hmid (L.vertexPiece g)
    exact ⟨f, mk_eq_of_vertexPiece_eq L hf⟩

/-- Plaquette curves with connected links are a cellulation if the links of the centres of the
three-cells have genus zero. -/
theorem isCellulation_of_forall_genus_eq_zero (h : ∀ d, L.HasPassage d)
    (hK : ∀ K g, IsOfType (Link L.change K) g 0 0 → g = 0) : L.IsCellulation := by
  classical
  have : Finite V := Finite.of_surjective Γ.vert Γ.vert_surjective
  have := Fintype.ofSurjective Γ.edge Γ.edge_surjective
  have : Finite P := Finite.of_injective L.start fun p q hpq => by
    obtain ⟨r, -, hr⟩ := L.cover (L.start p)
    rw [hr p ⟨0, Or.inl rfl⟩, hr q ⟨0, Or.inl hpq.symm⟩]
  have hlink := L.hasConnectedLinks h
  have hmid := L.mid_ne_zero_of_hasPassage h
  refine ⟨h, ?_⟩
  obtain ⟨h12, h02, h01, huniv⟩ := image_castSucc_ne
  have hsum := sum_two_mul_card_corners_eq (c := L.change) (ε := L.flagSign) Fin.castSucc huniv
    (fun i => L.involutive_change _) (fun i => L.flagSign_change _) hK
  rw [Fin.sum_univ_three, h12, h02, h01] at hsum
  have hV := (bijective_classPiece hlink hmid).2
  have hE := four_mul_card_edges_le L
  have hE' := card_le_four_mul_classes L.change 0 2 (L.involutive_change 0)
    (L.involutive_change 2) L.change_zero_two
  have hP := card_curveSides_le L
  have hP' := L.card_le_curveSides
  have hC := card_pieces_le L hmid
  obtain ⟨e, he, -⟩ := exists_piece_map hlink hmid
  have hC' := Nat.card_le_card_of_surjective e he
  have h3 := card_darts_eq_three_mul (Γ := Γ) L.trivalent
  have h2 := card_darts_eq_two_mul_edges Γ
  omega

/-- **The Euler count says that the three-cells are balls.**  Plaquette curves with connected links
are a cellulation exactly when the link of the centre of every three-cell, over which the cell is a
cone, is a sphere. -/
theorem isCellulation_iff_forall_nonempty_sphere (h : ∀ d, L.HasPassage d) :
    L.IsCellulation ↔
      ∀ K, Nonempty (Link L.change K ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  classical
  have : Finite V := Finite.of_surjective Γ.vert Γ.vert_surjective
  have := Fintype.ofSurjective Γ.edge Γ.edge_surjective
  refine ⟨fun hL K => nonempty_homeomorph_link_sphere (L.hasConnectedLinks h)
    (L.mid_ne_zero_of_hasPassage h) hL.2 K, fun hK =>
      isCellulation_of_forall_genus_eq_zero L h fun K g hg => ?_⟩
  obtain ⟨e⟩ := hK K
  exact hg.genus_unique (isOfType_of_homeomorph_standard
    (e.trans (Homeomorph.setCongr standard_zero_eq_sphere.symm)))

end Checks.CellulationBalls
