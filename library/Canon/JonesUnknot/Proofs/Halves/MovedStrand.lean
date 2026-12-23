/-
The two discs of a diagram in which a strand has been laid along the other side of one of them.
-/
import Canon.JonesUnknot.Proofs.Halves.Passed

/-!
# A strand on the other side of a disc

A strand that crosses one half of the arcs on the rim of a disc is taken off and laid along the
other side of the disc.  Then the new diagram is made up of the disc with the new strand and the
rest of the old diagram.

## Main definitions and results

* `RefinedNotions.JonesUnknot.Disc.strandPlace`: the places of the darts of a disc with a strand.
* `RefinedNotions.JonesUnknot.Disc.AreHalves.exists_isCrossedAt`: the strand seen from the other disc.
* `RefinedNotions.JonesUnknot.Disc.AreHalves.moveStrand`: the two discs of the new diagram.
-/

open Diagram

namespace RefinedNotions.JonesUnknot.Disc

variable {X B : Disc} {b : Bool} {p : ℕ} {P P' : PD} {φ ψ u : ℕ → P.Dart}

/-- The places of the darts of a disc with a strand along its rim, when those of the disc are given
by `φ` and the new crossings have their first darts at `u 0`, `u 1`, …. -/
def strandPlace (X : Disc) (φ u : ℕ → P.Dart) (d : ℕ) : P.Dart :=
  if d < 4 * X.size then φ d else
    ((u ((d - 4 * X.size) / 4)).1, (u ((d - 4 * X.size) / 4)).2 + ((d - 4 * X.size) % 4 : ℕ))

/-- The darts of the disc stay where they are. -/
theorem strandPlace_of_lt {d : ℕ} (hd : d < 4 * X.size) : X.strandPlace φ u d = φ d := if_pos hd

/-- The darts of a new crossing follow its first one. -/
theorem strandPlace_add {j i : ℕ} (hi : i < 4) :
    X.strandPlace φ u (4 * (X.size + j) + i) = ((u j).1, (u j).2 + i) := by
  have h1 : (4 * (X.size + j) + i - 4 * X.size) / 4 = j := by lia
  have h2 : (4 * (X.size + j) + i - 4 * X.size) % 4 = i := by lia
  rw [strandPlace, if_neg (by lia), h1, h2]

theorem strandPlace_four_mul (j : ℕ) : X.strandPlace φ u (4 * (X.size + j)) = u j := by
  simpa using strandPlace_add (X := X) (φ := φ) (u := u) (j := j) four_pos

/-- The darts of the two discs of a diagram lie at different crossings. -/
theorem AreHalves.fst_ne {A : Disc} (h : A.AreHalves B P φ ψ) {d d' : ℕ} (hd : d < 4 * A.size)
    (hd' : d' < 4 * B.size) : (φ d).1 ≠ (ψ d').1 := by
  rw [h.left.fst_eq hd, h.right.fst_eq hd']
  exact h.ne _ (by lia) _ (by lia)

/-- An arc that leaves one of the two discs of a diagram enters the other one. -/
theorem AreHalves.exists_edge {A : Disc} (h : A.AreHalves B P φ ψ) {d : ℕ} (hd : d ∈ A.rim) :
    ∃ d' < 4 * B.size, P.edge (φ d) = ψ d' := by
  have h1 : P.edge (φ d) ∈ B.rim.map ψ := by
    rw [h.rim, List.mem_reverse]
    exact List.mem_map_of_mem (List.mem_map_of_mem hd)
  obtain ⟨d', hd', e⟩ := List.mem_map.1 h1
  exact ⟨d', h.right.rim_lt d' hd', e.symm⟩

/-- A disc with a strand along its rim is placed in a diagram when the disc is, and the crossings of
the strand follow each other. -/
theorem IsPlaced.passed (h : X.IsPlaced P φ) (hp : p < X.rim.length)
    (hX : ∀ j ≤ p, ∀ c < X.size, (φ (4 * c)).1 ≠ (u j).1) (hu : ∀ j ≤ p, ∀ i < j, (u i).1 ≠ (u j).1)
    (ho : ∀ j ≤ p, P.isOver ((u j).1, (u j).2 + 1) = b)
    (h0 : ∀ j ≤ p, ∀ d, X.rim[j]? = some d → P.edge (φ d) = u j)
    (h3 : ∀ j < p, P.edge ((u j).1, (u j).2 + 3) = ((u (j + 1)).1, (u (j + 1)).2 + 1)) :
    (X.passed b (p + 1)).IsPlaced P (X.strandPlace φ u) := by
  refine (isPlaced_passed_iff h.toIsWellFormed hp).2
    ⟨h.congr fun d hd => strandPlace_of_lt hd, fun j hj => ⟨fun c hc => ?_, fun i hi => ?_, ?_,
      fun d hd => ?_, fun i hi => ?_⟩⟩
  · rw [strandPlace_four_mul]
    rcases lt_or_ge c X.size with h1 | h1
    · rw [strandPlace_of_lt (by lia)]
      exact hX j hj c h1
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h1
      rw [strandPlace_four_mul]
      exact hu j hj i (by omega)
  · rw [strandPlace_add hi, strandPlace_four_mul]
  · rw [strandPlace_add (by norm_num), Nat.cast_one]
    exact ho j hj
  · rw [strandPlace_four_mul,
      strandPlace_of_lt (h.rim_lt d (List.mem_of_getElem? hd))]
    exact h0 j hj d hd
  · subst hi
    rw [strandPlace_add (by norm_num), strandPlace_add (by norm_num)]
    exact_mod_cast h3 i (by omega)

/-- The arcs that leave a disc with a strand along its rim lead to the rim of the rest of the
diagram: first those under the strand, then its beginning, the other arcs and its end. -/
theorem AreHalves.map_rim_rotate (hh : (X.passed b (p + 1)).AreHalves B P φ ψ)
    (hp : p < X.rim.length) : (B.rotate (B.rim.length - 1)).rim.map ψ =
      ((List.range (p + 1)).map fun i => P.edge (φ (4 * (X.size + i) + 2))).reverse ++
        (P.edge (φ (4 * (X.size + p) + 3)) :: ((X.rim.drop (p + 1)).map (fun d => P.edge (φ d)) ++
          [P.edge (φ (4 * X.size + 1))])).reverse := by
  have key : ∀ (x : P.Dart) l, (x :: l).reverse.rotate ((x :: l).reverse.length - 1) =
      x :: l.reverse := fun x l => by simpa using List.rotate_append_length_eq l.reverse [x]
  have h1 := hh.rim
  rw [rim_passed hp, List.map_cons, List.map_cons] at h1
  change (B.rim.rotate _).map ψ = _
  rw [List.map_rotate, ← List.length_map (as := B.rim) ψ, h1, key, List.range_succ]
  simp [Function.comp_def]

/-- **A strand between two discs.**  A strand along the rim of the disc `X` crosses arcs on the rim
of the rest `B` of the diagram.  There the first of them is the last one on the rim of `X`. -/
theorem AreHalves.exists_isCrossedAt (hh : (X.passed b (p + 1)).AreHalves B P φ ψ)
    (hX : X.IsWellFormed) (hp : p < X.rim.length) : ∃ χ : ℕ → P.Dart,
      (∀ d < 4 * B.size, χ d = ψ d) ∧
      (∀ i, ∀ k < 4, χ (4 * (B.size + i) + k) = φ (4 * (X.size + (p - i)) + (k + 2) % 4)) ∧
      ∀ i ≤ p, (B.rotate (B.rim.length - 1)).IsCrossedAt b P χ i := by
  have hc := fun i => ((isPlaced_passed_iff hX hp).1 hh.left).2 (p - i) (Nat.sub_le p i)
  have hsize := X.size_passed b (p + 1)
  have hlt : ∀ d < 4 * B.size, B.strandPlace ψ (fun i => φ (4 * (X.size + (p - i)) + 2)) d = ψ d :=
    fun d hd => strandPlace_of_lt hd
  have hadd : ∀ i, ∀ k < 4, B.strandPlace ψ (fun i => φ (4 * (X.size + (p - i)) + 2))
      (4 * (B.size + i) + k) = φ (4 * (X.size + (p - i)) + (k + 2) % 4) := fun i k hk => by
    refine (strandPlace_add hk).trans ?_
    rw [(hc i).turn 2 (by norm_num), (hc i).turn _ (Nat.mod_lt _ four_pos)]
    refine Prod.ext rfl ((add_assoc _ _ _).trans (congrArg _ ?_))
    interval_cases k <;> rfl
  have h4 : ∀ i, B.strandPlace ψ (fun i => φ (4 * (X.size + (p - i)) + 2)) (4 * (B.size + i)) =
    φ (4 * (X.size + (p - i)) + 2) := fun i => hadd i 0 four_pos
  refine ⟨_, hlt, hadd, fun i hi => ⟨fun c hc' => ?_, fun k hk => (strandPlace_add hk).trans ?_, ?_,
    fun d hd => ?_, fun j hj => ?_⟩⟩
  · change _ ≠ Prod.fst (B.strandPlace _ _ (4 * (B.size + i)))
    rw [h4, (hc i).turn 2 (by norm_num)]
    rcases lt_or_ge c B.size with h1 | h1
    · rw [hlt _ (by lia)]
      exact (hh.fst_ne (by omega) (by omega)).symm
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h1
      have hlt : j < i := (Nat.add_lt_add_iff_left (k := B.size)).1 hc'
      rw [h4, (hc j).turn 2 (by norm_num)]
      exact ((hc j).ne (X.size + (p - i)) (by lia)).symm
  · exact congrArg (fun d : P.Dart => (d.1, d.2 + (k : ZMod 4))) (h4 i).symm
  · change P.isOver (B.strandPlace _ _ (4 * (B.size + i) + 1)) = b
    rw [hadd i 1 (by norm_num), ← (hc i).isOver, (hc i).turn 1 (by norm_num),
      (hc i).turn _ (by norm_num)]
    have e : ∀ s : ZMod 4, s + ((1 + 2) % 4 : ℕ) = s + (1 : ℕ) + 1 + 1 := by decide
    rw [e, P.isOver_rot, P.isOver_rot, Bool.not_not]
  · change _ = B.strandPlace _ _ (4 * (B.size + i))
    have h1 := congrArg (·[i]?) (hh.map_rim_rotate hp)
    simp only [List.getElem?_map, hd, Option.map_some] at h1
    rw [List.getElem?_append_left (by simpa using hi), List.getElem?_reverse (by simpa using hi),
      List.length_map, List.length_range, List.getElem?_map, List.getElem?_range (by lia),
      Option.map_some, Option.some_inj, Nat.add_sub_cancel] at h1
    rw [h4, hlt _ ((hh.right.rotate _).rim_lt d (List.mem_of_getElem? hd)), h1, P.edge_edge]
  · subst hj
    change P.edge (B.strandPlace _ _ (4 * (B.size + j) + 3)) =
      B.strandPlace _ _ (4 * (B.size + (j + 1)) + 1)
    rw [hadd j 3 (by norm_num), hadd _ 1 (by norm_num)]
    rw [← P.edge_edge (φ (4 * (X.size + (p - (j + 1))) + _))]
    exact congrArg P.edge ((hc j).edge_one (p - (j + 1)) (by lia)).symm

/-- The arcs that leave a disc with a strand across one half of the arcs on its rim: the arcs of the
other half, those under the strand, and the two ends of the strand. -/
theorem mem_rim_passed {r : ℕ → ℕ} (hr : X.rim = (List.range (2 * (p + 1))).map r) :
    (∀ j ≤ p, r (p + 1 + j) ∈ (X.passed b (p + 1)).rim) ∧
      (∀ i ≤ p, 4 * (X.size + i) + 2 ∈ (X.passed b (p + 1)).rim) ∧
        4 * (X.size + p) + 3 ∈ (X.passed b (p + 1)).rim ∧
          4 * X.size + 1 ∈ (X.passed b (p + 1)).rim := by
  have hl : X.rim.length = 2 * (p + 1) := by rw [hr, List.length_map, List.length_range]
  rw [rim_passed (by omega)]
  refine ⟨fun j hj => ?_, fun i hi => ?_, by simp, by simp⟩
  · refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ ?_))
    rw [hr, List.mem_drop_iff_getElem]
    exact ⟨j, by simp; omega, by simp⟩
  · rcases Nat.lt_or_eq_of_le hi with h | rfl
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _
        (List.mem_cons_of_mem _ (List.mem_map.2 ⟨i, List.mem_range.2 h, rfl⟩))))
    · exact List.mem_cons_self

/-- **A strand laid along the other side of a disc.**  The old diagram is made up of the disc `X`,
with a strand across one half of the arcs on its rim, and the disc `B`.  If the strand crosses the
other half in the new diagram, then this is made up of `X` with the new strand and `B`. -/
theorem AreHalves.moveStrand (hh : (X.passed b (p + 1)).AreHalves B P φ ψ)
    {r : ℕ → ℕ} (hr : X.rim = (List.range (2 * (p + 1))).map r)
    (hn : P'.numCrossings = P.numCrossings) {θ : P.Dart → P'.Dart} {u : ℕ → P'.Dart}
    (hX : X.IsPlaced P' (θ ∘ φ)) (hB : B.IsPlaced P' (θ ∘ ψ))
    (hXB : ∀ c < X.size, ∀ c' < B.size, (θ (φ (4 * c))).1 ≠ (θ (ψ (4 * c'))).1)
    (hXu : ∀ j ≤ p, ∀ c < X.size, (θ (φ (4 * c))).1 ≠ (u j).1)
    (hBu : ∀ j ≤ p, ∀ c < B.size, (u j).1 ≠ (θ (ψ (4 * c))).1)
    (hu : ∀ j ≤ p, ∀ i < j, (u i).1 ≠ (u j).1)
    (ho : ∀ j ≤ p, P'.isOver ((u j).1, (u j).2 + 1) = b)
    (hold : ∀ i ≤ p, P'.edge (θ (φ (r i))) = θ (P.edge (φ (4 * (X.size + i) + 2))))
    (h0 : ∀ j ≤ p, P'.edge (θ (φ (r (p + 1 + j)))) = u j)
    (h2 : ∀ j ≤ p, P'.edge ((u j).1, (u j).2 + 2) = θ (P.edge (φ (r (p + 1 + j)))))
    (h3 : ∀ j < p, P'.edge ((u j).1, (u j).2 + 3) = ((u (j + 1)).1, (u (j + 1)).2 + 1))
    (hfirst : P'.edge ((u 0).1, (u 0).2 + 1) = θ (P.edge (φ (4 * (X.size + p) + 3))))
    (hlast : P'.edge ((u p).1, (u p).2 + 3) = θ (P.edge (φ (4 * X.size + 1)))) :
    (((X.rotate (p + 1)).passed b (p + 1)).rotate (p + 2)).AreHalves B P'
      (X.strandPlace (θ ∘ φ) u) (θ ∘ ψ) := by
  have hl : X.rim.length = 2 * (p + 1) := by rw [hr, List.length_map, List.length_range]
  have htake : (List.range (2 * (p + 1))).map r =
      (List.range (p + 1)).map r ++ (List.range (p + 1)).map fun j => r (p + 1 + j) := by
    rw [two_mul, List.range_add, List.map_append, List.map_map]
    rfl
  have hdrop : X.rim.drop (p + 1) = (List.range (p + 1)).map fun j => r (p + 1 + j) := by
    rw [hr, htake, List.drop_left' (by simp)]
  have hrot : (X.rotate (p + 1)).rim = (List.range (p + 1)).map (fun j => r (p + 1 + j)) ++
      (List.range (p + 1)).map r := by
    have := List.rotate_append_length_eq ((List.range (p + 1)).map r)
      ((List.range (p + 1)).map fun j => r (p + 1 + j))
    rwa [← htake, ← hr, List.length_map, List.length_range] at this
  have hrA := rim_passed (X := X) (b := b) (p := p) (by lia)
  refine ⟨(IsPlaced.passed (X := X.rotate (p + 1)) (hX.rotate _) (by
    rw [length_rim_rotate]; omega) hXu hu ho (fun j hj d hd => ?_) h3).rotate _, hB,
      fun c hc c' hc' => ?_, ?_, ?_⟩
  · rw [hrot, List.getElem?_append_left (by simpa [Nat.lt_succ_iff] using hj), List.getElem?_map,
      List.getElem?_range (Nat.lt_succ_of_le hj), Option.map_some, Option.some.injEq] at hd
    rw [← hd]
    exact h0 j hj
  · have hc : c < X.size + (p + 1) := hc.trans_eq ((X.rotate (p + 1)).size_passed b (p + 1))
    rcases lt_or_ge c X.size with h1 | h1
    · rw [strandPlace_of_lt (by lia)]
      exact hXB c h1 c' hc'
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h1
      rw [strandPlace_four_mul]
      exact hBu i (by lia) c' hc'
  · have hlt : ∀ i < 2 * (p + 1), r i < 4 * X.size := fun i hi => hX.rim_lt _ (by
      rw [hr]
      exact List.mem_map_of_mem (List.mem_range.2 hi))
    have hrim' : (((X.rotate (p + 1)).passed b (p + 1)).rotate (p + 2)).rim = r p ::
        (4 * X.size + 1) :: ((List.range p).map (fun i => 4 * (X.size + i) + 2) ++
          (4 * (X.size + p) + 2) :: (4 * (X.size + p) + 3) :: (List.range p).map r) := by
      have h1 := rim_passed (X := X.rotate (p + 1)) (b := b) (p := p) (by
        rw [length_rim_rotate]; omega)
      rw [hrot, List.drop_left' (by simp), List.range_succ, List.map_append,
        show (X.rotate (p + 1)).size = X.size from rfl] at h1
      have h2 := List.rotate_append_length_eq ((4 * (X.size + p) + 2) :: (4 * (X.size + p) + 3) ::
        (List.range p).map r) (r p :: (4 * X.size + 1) :: (List.range p).map fun i =>
          4 * (X.size + i) + 2)
      simp only [List.length_cons, List.length_map, List.length_range] at h2
      refine (congrArg (List.rotate · (p + 2)) h1).trans (Eq.trans ?_ (h2.trans ?_))
      · simp
      · simp
    have F1 : ∀ i ≤ p, P'.edge (X.strandPlace (θ ∘ φ) u (r i)) =
        θ (P.edge (φ (4 * (X.size + i) + 2))) := fun i hi => by
      rw [strandPlace_of_lt (hlt i (by lia))]
      exact hold i hi
    have F2 : P'.edge (X.strandPlace (θ ∘ φ) u (4 * X.size + 1)) =
        θ (P.edge (φ (4 * (X.size + p) + 3))) :=
      (congrArg P'.edge (strandPlace_add (j := 0) (by norm_num))).trans (by exact_mod_cast hfirst)
    have F3 : ∀ i ≤ p, P'.edge (X.strandPlace (θ ∘ φ) u (4 * (X.size + i) + 2)) =
        θ (P.edge (φ (r (p + 1 + i)))) := fun i hi => by
      rw [strandPlace_add (by norm_num)]
      exact_mod_cast h2 i hi
    have F4 : P'.edge (X.strandPlace (θ ∘ φ) u (4 * (X.size + p) + 3)) =
        θ (P.edge (φ (4 * X.size + 1))) := by
      rw [strandPlace_add (by norm_num)]
      exact_mod_cast hlast
    have e : ((((X.rotate (p + 1)).passed b (p + 1)).rotate (p + 2)).rim.map
        (X.strandPlace (θ ∘ φ) u)).map P'.edge =
          (((X.passed b (p + 1)).rim.map φ).map P.edge).map θ := by
      rw [hrim', hrA, hdrop, List.range_succ]
      simp only [List.map_cons, List.map_append, List.map_map, List.map_nil, List.append_assoc,
        List.cons_append, List.nil_append]
      rw [F1 p le_rfl, F2, F3 p le_rfl, F4]
      refine congrArg (_ :: _ :: ·) (congrArg₂ (· ++ _ :: _ :: ·) ?_ ?_)
      · exact List.map_congr_left fun i hi => F3 i (List.mem_range.1 hi).le
      · exact List.map_congr_left fun i hi => F1 i (List.mem_range.1 hi).le
    have h1 := congrArg (List.map θ) hh.rim
    rw [List.map_map, List.map_reverse, ← e] at h1
    exact h1
  · rw [hn, hh.card]
    congr 1
    exact (X.size_passed b (p + 1)).trans ((X.rotate (p + 1)).size_passed b (p + 1)).symm

end RefinedNotions.JonesUnknot.Disc
