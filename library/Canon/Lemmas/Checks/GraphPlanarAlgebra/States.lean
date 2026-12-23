/-
The graph planar algebra as a sum over states.
-/
import Canon.Lemmas.Checks.GraphPlanarAlgebra.Regions

/-!
# The graph planar algebra as a sum over states

Jones and Penneys define the action of a tangle on loops by a sum over its states, each weighted by
the product, over the extrema of the strings, of the square root of the weight of the vertex inside
over that of the vertex outside.  `BipartiteMultigraph.planarAlgebra` adds one slice after the
other.  Both are the same.

## Main definitions

* `Checks.GraphStates.State.bend`: the factor of an extremum.
* `Checks.GraphStates.State.loop`: the loop around a disc.

## Main results

* `Checks.GraphStates.act_eq_sum`: the action of a tangle on functions is the sum over its states.
* `Checks.GraphStates.act_single`: the action of a tangle on loops, as the source has it.
-/

open ShadedPlanar BipartiteMultigraph Checks.GraphEdges

namespace Checks.GraphStates

universe u

variable {V : Type u} {ι : Type} {X : ι → Colour} {Y : Colour} {T : Picture X Y}
  {G : BipartiteMultigraph V}

/-! ### States and sequences of rows -/

/-- The edge which a dart runs through. -/
def edgeOf (d : G.Dart) : Edge G :=
  ⟨if G.side d.src then d.rev else d, by
    split_ifs with h
    · exact (side_dst d).trans (by simp [h])
    · simpa using h⟩

/-- The edge which a dart runs through is the dart or the opposite one. -/
theorem edgeOf_eq (d : G.Dart) : (edgeOf d).1 = if G.side d.src then d.rev else d :=
  rfl

/-- A dart and the opposite one run through the same edge. -/
theorem edgeOf_rev (d : G.Dart) : edgeOf d.rev = edgeOf d := by
  have h : G.side d.rev.src = !G.side d.src := side_dst d
  refine Subtype.ext ?_
  rw [edgeOf_eq, edgeOf_eq, h, Dart.rev_rev]
  cases G.side d.src <;> rfl

variable [Fintype V]

/-- **Every sequence of rows which fit the slices between them is that of a state.** -/
theorem exists_row_eq {l : G.Row} (hl : IsRow G Y.1 (2 * Y.2) l)
    {ρ : Fin (T.word.length + 1) → G.Row} (hρ : ρ ∈ rows X T.word l) :
    ∃ σ : State T G, σ.row = ρ := by
  have h1 : ∀ t, IsRow G Y.1 (strands T t) (ρ t) := isRow_of_mem_rows T.valid hl hρ
  obtain ⟨-, h2⟩ := mem_rows.1 hρ
  have h3 : ∀ a : Point T, ∃ d, (ρ a.1).2[(a.2 : ℕ)]? = some d := fun a =>
    ⟨_, List.getElem?_eq_getElem (by rw [(h1 a.1).2.1]; exact a.2.2)⟩
  choose d hd using h3
  have h4 : ∀ a : Point T, G.side (d a).src = shade Y.1 a.2 := fun a => by
    rw [((h1 a.1).dart_eq (hd a)).1, (h1 a.1).side_vertexAt a.2.2.le]
  have h5 : ∀ k, shade Y.1 (k + 1) = !shade Y.1 k := fun k => by simp [shade, Nat.bodd_succ]
  refine ⟨⟨Quot.lift (fun a => vertexAt (ρ a.1) a.2) ?_, Quot.lift (fun a => edgeOf (d a)) ?_,
    ?_, fun t k a ha hs => ?_, fun t k a ha hs => ?_⟩, funext fun t => Prod.ext rfl ?_⟩
  · rintro ⟨_, k⟩ ⟨_, k'⟩ ⟨t, rfl, rfl, h | h⟩
    · dsimp only at h ⊢
      rw [h.2, (h2 t).vertexAt_left h.1]
    · dsimp only at h ⊢
      obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le h.1
      rw [hj, (h2 t).vertexAt_right,
        show (k' : ℕ) = (T.word.get t).pos + (T.word.get t).out X + j by omega]
  · rintro ⟨u, k⟩ ⟨u', k'⟩ ⟨t, ⟨rfl, rfl, h | h⟩ | ⟨rfl, h', h⟩⟩
    · dsimp only at h
      have h6 := hd ⟨t.castSucc, k⟩
      dsimp only at h6
      rw [(h2 t).getElem?_left h.1, ← h.2] at h6
      exact congrArg edgeOf (Option.some_injective _ (h6.symm.trans (hd ⟨t.succ, k'⟩)))
    · dsimp only at h
      obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le h.1
      have h6 := hd ⟨t.castSucc, k⟩
      dsimp only at h6
      rw [hj, (h2 t).getElem?_right,
        ← show (k' : ℕ) = (T.word.get t).pos + (T.word.get t).out X + j by omega] at h6
      exact congrArg edgeOf (Option.some_injective _ (h6.symm.trans (hd ⟨t.succ, k'⟩)))
    · dsimp only at h' h
      have h6 : ∃ e, (ρ u').2[(k : ℕ)]? = some e ∧ (ρ u').2[(k : ℕ) + 1]? = some e.rev := by
        have h7 := h2 t
        obtain ⟨hg, rfl⟩ | ⟨hg, rfl⟩ := h
        · exact (hg ▸ h7).getElem?_min
        · exact (hg ▸ h7).getElem?_max
      obtain ⟨e, h7, h8⟩ := h6
      rw [Option.some_injective _ ((hd ⟨u', k⟩).symm.trans h7),
        Option.some_injective _ ((hd ⟨u', k'⟩).symm.trans ((congrArg _ h').trans h8)), edgeOf_rev]
  · rintro ⟨t, k⟩
    exact (h1 t).side_vertexAt (Nat.lt_succ_iff.1 k.2)
  · show (edgeOf (d ⟨t, k⟩)).1.src = vertexAt (ρ t) a
    rw [edgeOf_eq, h4]
    obtain ⟨h6, h7⟩ := (h1 t).dart_eq (hd ⟨t, k⟩)
    obtain rfl | rfl := ha
    · simp at hs
      simp [hs, h6]
    · simp [h5] at hs
      simp [hs, ← h7, Dart.src_rev]
  · show (edgeOf (d ⟨t, k⟩)).1.dst = vertexAt (ρ t) a
    rw [edgeOf_eq, h4]
    obtain ⟨h6, h7⟩ := (h1 t).dart_eq (hd ⟨t, k⟩)
    obtain rfl | rfl := ha
    · simp at hs
      simp [hs, ← h6, Dart.rev]
    · simp [h5] at hs
      simp [hs, ← h7]
  · refine List.ext_getElem (List.length_ofFn.trans (h1 t).2.1.symm) fun k hk hk' => ?_
    have h6 := hd ⟨t, ⟨k, lt_of_lt_of_eq hk List.length_ofFn⟩⟩
    dsimp only at h6
    rw [List.getElem?_eq_getElem hk'] at h6
    refine (List.getElem_ofFn _).trans (Eq.trans ?_ (Option.some_injective _ h6).symm)
    show (if shade Y.1 k then (edgeOf (d _)).1.rev else (edgeOf (d _)).1) = _
    rw [edgeOf_eq, h4]
    cases shade Y.1 k
    · rfl
    · exact Dart.rev_rev _

omit [Fintype V] in
/-- The rows determine the state. -/
theorem row_injective : Function.Injective (State.row : State T G → Fin _ → G.Row) := by
  intro σ σ' h
  have h1 : ∀ t, σ.row t = σ'.row t := fun t => congrFun h t
  refine State.ext (funext (Quot.ind fun a => ?_)) (funext (Quot.ind fun a => Subtype.ext ?_))
  · rw [← σ.vertexAt_row, ← σ'.vertexAt_row, h1]
  · have h2 : σ.dart a = σ'.dart a :=
      congrFun (List.ofFn_injective (congrArg Prod.snd (h1 a.1))) a.2
    unfold State.dart at h2
    split_ifs at h2
    · exact (Dart.rev_rev _).symm.trans ((congrArg Dart.rev h2).trans (Dart.rev_rev _))
    · exact h2

/-- A tangle has finitely many states in a finite graph. -/
noncomputable instance : Fintype (State T G) := by
  have : Finite (Edge G) := Subtype.finite
  have : Finite (Region T) := Quot.finite _
  have : Finite (Strand T) := Quot.finite _
  exact @Fintype.ofFinite _ (Finite.of_injective (fun σ => (σ.vertex, σ.edge)) fun σ σ' h =>
    State.ext (congrArg Prod.fst h) (congrArg Prod.snd h))

open Classical in
/-- The recursion over the slices is a sum over states. -/
theorem stateSum_eq_sum (lam : V → ℝ) (x : ∀ i, G.Loop (X i) → ℂ) {l : G.Row}
    (hl : G.IsLoop Y l) :
    stateSum lam x T.word l = ∑ σ : State T G with σ.row (Fin.last _) = l,
      ∏ t, factor lam x (σ.row t.castSucc) (σ.row t.succ) (T.word.get t) := by
  rw [stateSum, foldl_sliceStep_eq_sum lam x T.valid _ hl]
  refine (Finset.sum_bij (fun σ _ => σ.row) (fun σ hσ => ?_) (fun σ _ σ' _ h => row_injective h)
    (fun ρ hρ => ?_) fun σ _ => ?_).symm
  · exact mem_rows.2 ⟨(Finset.mem_filter.1 hσ).2, σ.isBelow_row⟩
  · obtain ⟨σ, rfl⟩ := exists_row_eq hl hρ
    exact ⟨σ, Finset.mem_filter.2 ⟨Finset.mem_univ _, (mem_rows.1 hρ).1⟩, rfl⟩
  · have h1 : (σ.row 0).2 = [] := List.eq_nil_of_length_eq_zero List.length_ofFn
    rw [if_pos (by rw [h1]; rfl), mul_one]

/-! ### The formula -/

variable (T) in
/-- The region with `p` strands on its left in the row `t`. -/
def regionAt (t : Fin (T.word.length + 1)) (p : ℕ) : Region T :=
  Quot.mk _ ⟨t, Fin.ofNat _ p⟩

namespace State

/-- The factor of a slice: the square root of the weight of the vertex inside over that outside for
an extremum, one for a disc. -/
noncomputable def bend (lam : V → ℝ) (σ : State T G) (t : Fin T.word.length) : ℝ :=
  match T.word.get t with
  | Slice.min p =>
    √(lam (σ.vertex (regionAt T t.succ (p + 1))) / lam (σ.vertex (regionAt T t.succ p)))
  | Slice.max p =>
    √(lam (σ.vertex (regionAt T t.castSucc (p + 1))) / lam (σ.vertex (regionAt T t.castSucc p)))
  | Slice.disc _ _ => 1

omit [Fintype V] in
/-- Every disc is in a slice. -/
theorem exists_disc (T : Picture X Y) (i : ι) : ∃ q : Fin T.word.length × ℕ,
    T.word.get q.1 = Slice.disc q.2 i := by
  obtain ⟨g, hg, h⟩ := List.mem_filterMap.1 (T.mem i)
  obtain ⟨t, rfl⟩ := List.get_of_mem hg
  cases hg : T.word.get t with
  | min p => rw [hg] at h; cases h
  | max p => rw [hg] at h; cases h
  | disc p j => rw [hg] at h; cases h; exact ⟨⟨t, p⟩, hg⟩

/-- The loop around a disc. -/
noncomputable def loop (σ : State T G) (i : ι) : G.Loop (X i) :=
  ⟨_, σ.isLoop_disc (exists_disc T i).choose_spec⟩

end State

omit [Fintype V] in
/-- The vertex of a region in a row. -/
theorem vertex_regionAt (σ : State T G) {t} {p : ℕ} (h : p ≤ strands T t) :
    σ.vertex (regionAt T t p) = vertexAt (σ.row t) p := by
  have h1 : ((Fin.ofNat (strands T t + 1) p : Fin _) : ℕ) = p :=
    Nat.mod_eq_of_lt (Nat.lt_succ_iff.2 h)
  rw [regionAt, ← σ.vertexAt_row, h1]

omit [Fintype V] in
/-- Every disc is in one slice only. -/
theorem disc_unique {t t' : Fin T.word.length} {p p' : ℕ} {i : ι}
    (h : T.word.get t = Slice.disc p i) (h' : T.word.get t' = Slice.disc p' i) : t = t' := by
  have h1 := List.pairwise_iff_get.1 (List.pairwise_filterMap.1 T.nodup)
  rcases lt_trichotomy t t' with h2 | h2 | h2
  · exact absurd rfl (h1 t t' h2 i (by rw [h]; rfl) i (by rw [h']; rfl))
  · exact h2
  · exact absurd rfl (h1 t' t h2 i (by rw [h']; rfl) i (by rw [h]; rfl))

omit [Fintype V] in
/-- The factor of a slice is that of its extremum or the value of the argument of its disc. -/
theorem factor_eq (lam : V → ℝ) (x : ∀ i, G.Loop (X i) → ℂ) (σ : State T G)
    (t : Fin T.word.length) :
    factor lam x (σ.row t.castSucc) (σ.row t.succ) (T.word.get t) =
      σ.bend lam t * match T.word.get t with
        | Slice.disc p i => extend (x i) (vertexAt (σ.row t.succ) p,
            ((σ.row t.succ).2.drop p).take (2 * (X i).2))
        | _ => 1 := by
  have h1 := State.pos_le t
  have h2 := strands_succ t
  unfold State.bend
  cases hg : T.word.get t with
  | min p =>
    rw [hg] at h1 h2
    simp only [Slice.pos, Slice.inp, Slice.out] at h1 h2
    dsimp only
    rw [mul_one, vertex_regionAt σ (by omega), vertex_regionAt σ (by omega)]
    rfl
  | max p =>
    rw [hg] at h1 h2
    simp only [Slice.pos, Slice.inp, Slice.out] at h1 h2
    dsimp only
    rw [mul_one, vertex_regionAt σ (by omega), vertex_regionAt σ (by omega)]
    rfl
  | disc p i =>
    dsimp only
    rw [Complex.ofReal_one, one_mul]
    rfl

open Classical in
/-- **The graph planar algebra is a sum over states**: the value at a loop is the sum, over the
states with this loop at the output disc, of the factors of the extrema times the values of the
arguments at the loops around the input discs. -/
theorem act_eq_sum (lam : V → ℝ) (hlam : IsSpinVector lam) [Fintype ι]
    (x : ∀ i, G.Loop (X i) → ℂ) (l : G.Loop Y) :
    (G.planarAlgebra lam hlam).act T x l =
      ∑ σ : State T G with σ.row (Fin.last _) = l.1,
        (∏ t, (σ.bend lam t : ℂ)) * ∏ i, x i (σ.loop i) := by
  refine (stateSum_eq_sum lam x l.2).trans (Finset.sum_congr rfl fun σ _ => ?_)
  rw [Finset.prod_congr rfl fun t _ => factor_eq lam x σ t, Finset.prod_mul_distrib]
  refine congrArg _ (Fintype.prod_of_injective (fun i => (State.exists_disc T i).choose.1) ?_ _ _
    ?_ fun i => ?_).symm
  · intro i j h
    have h1 := (State.exists_disc T i).choose_spec
    have h2 := (State.exists_disc T j).choose_spec
    dsimp only at h
    rw [← h, h1] at h2
    exact (Slice.disc_inj.1 h2).2
  · intro t ht
    cases hg : T.word.get t with
    | min p => rfl
    | max p => rfl
    | disc p i => exact absurd ⟨i, disc_unique (State.exists_disc T i).choose_spec hg⟩ ht
  · rw [(State.exists_disc T i).choose_spec]
    show x i (σ.loop i) = extend (x i) (σ.loop i).1
    rw [extend, dif_pos (σ.loop i).2]
    rfl

open Classical in
/-- **The action of a tangle on loops** is the sum, over the states which agree with the given
loops, of the products of the factors of the extrema. -/
theorem act_single (lam : V → ℝ) (hlam : IsSpinVector lam) [Fintype ι] (ℓ : ∀ i, G.Loop (X i))
    (l : G.Loop Y) :
    (G.planarAlgebra lam hlam).act T (fun i => Pi.single (ℓ i) 1) l =
      ∑ σ : State T G with σ.row (Fin.last _) = l.1 ∧ ∀ i, σ.loop i = ℓ i,
        ∏ t, (σ.bend lam t : ℂ) := by
  rw [act_eq_sum, ← Finset.filter_filter]
  refine Eq.trans (Finset.sum_congr rfl fun σ _ => ?_) (Finset.sum_filter _ _).symm
  simp only [Pi.single_apply, Finset.prod_boole, Finset.mem_univ, true_imp_iff, mul_boole]

end Checks.GraphStates
