/-
The 2-cocycle state sum of oriented link diagrams and the Reidemeister moves.
-/
import Canon.Lemmas.Quandle.SignedCocycle
import Canon.Lemmas.Diagram.OrientedMoves

/-!
# The 2-cocycle state sum of a diagram and the Reidemeister moves

An oriented colouring of a diagram code gives an element of the quandle to each dart, equal along
arcs and along overcrossing strands, and moved at each crossing by the overcrossing colour.  With
the signs of the orientation it is a colouring by the signed elements of
`Canon.Lemmas.Quandle.SignedCocycle`.  For each `g` the colourings whose weights multiply to `g`
are counted; these numbers are the coefficients of the state sum in the group ring, and the
relabellings and the oriented Reidemeister moves keep them.

## Main results

* `Diagram.PD.cocycleWeight_eq`: the weight of a crossing read from any of its darts;
* `Diagram.PD.cocycleCount_eq_of_isOrientedMove`: one oriented move keeps the numbers;
* `Diagram.PD.cocycleCount_eq_of_orientedReidemeisterEquivalent`: so does a sequence of moves.
-/

open Function Quandles Quandle Goeritz

namespace Diagram

namespace PD

variable {X : Type*} [Quandle X] {G : Type*} [CommGroup G]

/-- The colours of the darts with the signs of the orientation. -/
def signedColour (D : PD) (o : D.Orientation) (θ : D.Dart → X) (d : D.Dart) : Signed X :=
  ⟨θ d, o.out d⟩

/-- The weight of a crossing for a colouring of the darts. -/
def cocycleWeight (φ : X → X → G) (D : PD) (o : D.Orientation) (θ : D.Dart → X)
    (c : D.Crossing) : G :=
  Signed.crossingWeight φ (D.isOver (c, 0)) (D.signedColour o θ (c, 0))
    (D.signedColour o θ (c, 1)) (D.signedColour o θ (c, 2))

/-- The number of oriented colourings whose weights multiply to `g`: the components without
crossings are coloured freely. -/
noncomputable def cocycleCount (φ : X → X → G) (D : PD) (o : D.Orientation) (g : G) : ℕ :=
  Nat.card {θ : D.Dart → X // (∀ d, θ (D.edge d) = θ d) ∧
    (∀ d, D.QuandleRule Signed.flipSign (D.signedColour o θ) d) ∧
      ∏ c, D.cocycleWeight φ o θ c = g} * Nat.card X ^ D.loops

variable {φ : X → X → G}

/-- The signed colours of a colouring are exchanged by the change of sign along a pairing which
reverses the orientation. -/
theorem signedColour_pair {D : PD} {o : D.Orientation} {e : D.Dart → D.Dart}
    (he : ∀ d, o.out (e d) = !o.out d) {θ : D.Dart → X} (hθ : ∀ d, θ (e d) = θ d) (d : D.Dart) :
    D.signedColour o θ (e d) = Signed.flipSign.inv (D.signedColour o θ d) :=
  Signed.ext (hθ d) (he d)

/-- A colouring passes straight through a crossing exactly if its signed colours do. -/
theorem signedColour_straight_iff (D : PD) (o : D.Orientation) (θ : D.Dart → X) (c : D.Crossing)
    (i : ZMod 4) :
    D.signedColour o θ (c, i + 2) = Signed.flipSign.inv (D.signedColour o θ (c, i)) ↔
      θ (c, i) = θ (c, i + 2) :=
  ⟨fun h => (congrArg Signed.colour h).symm, fun h => Signed.ext h.symm (o.out_opp (c, i))⟩

/-- The weight of a crossing can be read from any of its darts. -/
theorem cocycleWeight_eq (D : PD) (o : D.Orientation) (θ : D.Dart → X) (c : D.Crossing)
    (h : ∀ i, D.QuandleRule Signed.flipSign (D.signedColour o θ) (c, i)) (k : ZMod 4) :
    D.cocycleWeight φ o θ c = Signed.crossingWeight φ (D.isOver (c, k))
      (D.signedColour o θ (c, k)) (D.signedColour o θ (c, k + 1))
      (D.signedColour o θ (c, k + 2)) := by
  have step : ∀ k : ZMod 4, Signed.crossingWeight φ (D.isOver (c, k + 1))
      (D.signedColour o θ (c, k + 1)) (D.signedColour o θ (c, k + 1 + 1))
        (D.signedColour o θ (c, k + 1 + 2)) = Signed.crossingWeight φ (D.isOver (c, k))
      (D.signedColour o θ (c, k)) (D.signedColour o θ (c, k + 1))
        (D.signedColour o θ (c, k + 2)) := fun k => by
    rw [D.isOver_rot, (by decide : ∀ k : ZMod 4, k + 1 + 1 = k + 2) k, (dartLabel_add_add k).1]
    exact Signed.crossingWeight_step ((D.forall_quandleRule_iff_crossingRule _ _ c k).1 h)
  have s0 := step 0
  have s1 := step 1
  have s2 := step 2
  rcases (by decide : ∀ k : ZMod 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) k with rfl | rfl | rfl | rfl
  · rfl
  · exact s0.symm
  · exact (s1.trans s0).symm
  · exact ((s2.trans s1).trans s0).symm

/-- The weight of a crossing depends on the colours at this crossing. -/
theorem cocycleWeight_congr (D : PD) (o : D.Orientation) {θ θ' : D.Dart → X} {c : D.Crossing}
    (h : ∀ i, θ (c, i) = θ' (c, i)) : D.cocycleWeight φ o θ c = D.cocycleWeight φ o θ' c := by
  unfold cocycleWeight signedColour
  rw [h, h, h]

/-- The rule at a dart depends on the colours at its crossing. -/
theorem quandleRule_signedColour_congr (D : PD) (o : D.Orientation) {θ θ' : D.Dart → X}
    {d : D.Dart} (h : ∀ i, θ (d.1, i) = θ' (d.1, i)) :
    D.QuandleRule Signed.flipSign (D.signedColour o θ) d ↔
      D.QuandleRule Signed.flipSign (D.signedColour o θ') d := by
  have e : ∀ e : D.Dart, e.1 = d.1 → D.signedColour o θ e = D.signedColour o θ' e := by
    rintro ⟨c, i⟩ rfl
    exact Signed.ext (h i) rfl
  unfold QuandleRule
  rw [e d rfl, e (D.opp d) rfl, e (D.rot d) rfl]

/-! ### Relabellings -/

/-- Relabelling, for an arbitrary pairing `e` of the darts in the place of the arcs. -/
theorem card_cocycle_relabel {D D' : PD} {o : D.Orientation} {o' : D'.Orientation}
    {e : D.Dart → D.Dart} (f : D.Crossing ≃ D'.Crossing) (r : D.Crossing → ZMod 4)
    (hedge : ∀ x i, D'.edge (f x, i + r x) = (f (e (x, i)).1, (e (x, i)).2 + r (e (x, i)).1))
    (hover : ∀ x i, D'.isOver (f x, i + r x) = D.isOver (x, i))
    (hdir : ∀ x i, o'.out (f x, i + r x) = o.out (x, i)) (g : G) :
    Nat.card {θ : D.Dart → X // (∀ d, θ (e d) = θ d) ∧
      (∀ d, D.QuandleRule Signed.flipSign (D.signedColour o θ) d) ∧
        ∏ c, D.cocycleWeight φ o θ c = g} =
      Nat.card {θ : D'.Dart → X // (∀ d, θ (D'.edge d) = θ d) ∧
        (∀ d, D'.QuandleRule Signed.flipSign (D'.signedColour o' θ) d) ∧
          ∏ c, D'.cocycleWeight φ o' θ c = g} := by
  let j : D.Dart ≃ D'.Dart :=
    { toFun := fun d => (f d.1, d.2 + r d.1)
      invFun := fun d => (f.symm d.1, d.2 - r (f.symm d.1))
      left_inv := fun d => by simp
      right_inv := fun d => by simp }
  refine Nat.card_congr (Equiv.subtypeEquiv (Equiv.arrowCongr j (Equiv.refl X)) fun θ => ?_)
  have hk : ∀ d, (Equiv.arrowCongr j (Equiv.refl X)) θ (j d) = θ d := fun d => by
    simp [Equiv.arrowCongr]
  generalize (Equiv.arrowCongr j (Equiv.refl X)) θ = θ' at hk ⊢
  have hje : ∀ d : D.Dart, D'.edge (j d) = j (e d) := fun d => hedge d.1 d.2
  have hs : ∀ d, D'.signedColour o' θ' (j d) = D.signedColour o θ d := fun d =>
    Signed.ext (hk d) (hdir d.1 d.2)
  have hr : ∀ d, D'.QuandleRule Signed.flipSign (D'.signedColour o' θ') (j d) ↔
      D.QuandleRule Signed.flipSign (D.signedColour o θ) d := fun d => by
    have h1 : D'.opp (j d) = j (D.opp d) := Prod.ext rfl (add_right_comm d.2 (r d.1) 2)
    have h2 : D'.rot (j d) = j (D.rot d) := Prod.ext rfl (add_right_comm d.2 (r d.1) 1)
    unfold QuandleRule
    rw [show D'.isOver (j d) = D.isOver d from hover d.1 d.2, h1, h2, hs, hs, hs]
  refine and_congr ?_ ?_
  · rw [← j.forall_congr_right (q := fun d => θ' (D'.edge d) = θ' d)]
    exact forall_congr' fun d => by rw [hje, hk, hk]
  rw [← j.forall_congr_right
    (q := fun d => D'.QuandleRule Signed.flipSign (D'.signedColour o' θ') d)]
  rw [forall_congr' hr]
  refine and_congr_right fun hrule => ?_
  rw [← Fintype.prod_equiv f (D.cocycleWeight φ o θ) (D'.cocycleWeight φ o' θ') fun x => ?_]
  have hr' : ∀ i, D'.QuandleRule Signed.flipSign (D'.signedColour o' θ') (f x, i) := fun i => by
    have := (hr (x, i - r x)).2 (hrule _)
    rwa [show j (x, i - r x) = (f x, i) from Prod.ext rfl (sub_add_cancel i (r x))] at this
  rw [D'.cocycleWeight_eq o' θ' (f x) hr' (0 + r x), add_right_comm 0 (r x) 1,
    add_right_comm 0 (r x) 2]
  show _ = Signed.crossingWeight φ _ (D'.signedColour o' θ' (j (x, 0)))
    (D'.signedColour o' θ' (j (x, 0 + 1))) (D'.signedColour o' θ' (j (x, 0 + 2)))
  rw [hs, hs, hs, hover, zero_add, zero_add]
  rfl

/-- A relabelling which carries the directions keeps the numbers. -/
theorem cocycleCount_eq_of_isoCarrying {E E' : Σ D : PD, D.Orientation}
    (h : IsoCarrying E.1 E'.1 E.2.out E'.2.out) (g : G) :
    E.1.cocycleCount φ E.2 g = E'.1.cocycleCount φ E'.2 g := by
  obtain ⟨hl, f, r, h1, h2, h3⟩ := h
  rw [cocycleCount, cocycleCount, hl, card_cocycle_relabel f r h1 h2 h3]

/-! ### Erasing crossings -/

/-- **Erasing crossings.**  The colourings of a diagram with crossings erased are those of the
bigger diagram that pass straight through the erased crossings. -/
theorem cocycleCount_eq_of_erases [Nonempty X] {D' D : PD} {o' : D'.Orientation}
    {o : D.Orientation} {cs : List D'.Crossing} {f : D.Crossing → D'.Crossing}
    {r : D.Crossing → ZMod 4} (hcs : cs.Nodup) (h : D'.ErasesVia cs D f r)
    (hdir : ∀ x i, o'.out (f x, i + r x) = o.out (x, i)) (g : G) :
    D.cocycleCount φ o g =
      Nat.card {θ : D'.Dart → X // (∀ d, θ (D'.edge d) = θ d) ∧
        (∀ c ∈ cs, ∀ i, θ (c, i) = θ (c, i + 2)) ∧
          (∀ d, d.1 ∉ cs → D'.QuandleRule Signed.flipSign (D'.signedColour o' θ) d) ∧
            ∏ c ∈ Finset.univ.filter (fun c => c ∉ cs), D'.cocycleWeight φ o' θ c = g} *
        Nat.card X ^ D'.loops := by
  classical
  obtain ⟨z⟩ := ‹Nonempty X›
  let _ : Zero X := ⟨z⟩
  rw [D'.card_straightened hcs (fun θ : D'.Dart → X =>
    (∀ d, d.1 ∉ cs → D'.QuandleRule Signed.flipSign (D'.signedColour o' θ) d) ∧
      ∏ c ∈ Finset.univ.filter (fun c => c ∉ cs), D'.cocycleWeight φ o' θ c = g)
    (fun θ θ' hθ => and_congr
      (forall_congr' fun d => imp_congr_right fun hd =>
        D'.quandleRule_signedColour_congr o' fun i => hθ (d.1, i) hd)
      (by rw [Finset.prod_congr rfl fun c hc => D'.cocycleWeight_congr o' fun i =>
        hθ (c, i) (Finset.mem_filter.1 hc).2]))]
  obtain ⟨hloops, hf, hrange, hedge, hover⟩ := h
  rw [cocycleCount, hloops, pow_add]
  have hnotmem : ∀ x, f x ∉ cs := fun x hx => (hrange (f x)).1 hx x rfl
  have hex : ∀ b, b ∉ cs → ∃ x, f x = b := fun b hb => by
    by_contra hne
    exact hb ((hrange b).2 fun x hx => hne ⟨x, hx⟩)
  let j : D.Dart → D'.Dart := fun d => (f d.1, d.2 + r d.1)
  have hj_edge : ∀ d, D'.straightened cs (j d) = j (D.edge d) := fun d => hedge d.1 d.2
  have hj_opp : ∀ d, D'.opp (j d) = j (D.opp d) := fun d =>
    Prod.ext rfl (add_right_comm d.2 (r d.1) 2)
  have hj_rot : ∀ d, D'.rot (j d) = j (D.rot d) := fun d =>
    Prod.ext rfl (add_right_comm d.2 (r d.1) 1)
  have hs : ∀ (θ : D'.Dart → X) d,
      D'.signedColour o' θ (j d) = D.signedColour o (θ ∘ j) d := fun θ d =>
    Signed.ext rfl (hdir d.1 d.2)
  have hrule : ∀ (θ : D'.Dart → X) (d : D.Dart),
      D'.QuandleRule Signed.flipSign (D'.signedColour o' θ) (j d) ↔
        D.QuandleRule Signed.flipSign (D.signedColour o (θ ∘ j)) d := fun θ d => by
    unfold QuandleRule
    rw [show D'.isOver (j d) = D.isOver d from hover d.1 d.2, hj_opp, hj_rot, hs, hs, hs]
  have hsurj : ∀ d' : D'.Dart, d'.1 ∉ cs → ∃ d, j d = d' := fun d' hd' => by
    obtain ⟨x, hx⟩ := hex d'.1 hd'
    exact ⟨(x, d'.2 - r x), Prod.ext hx (sub_add_cancel d'.2 (r x))⟩
  have hjinj : Injective j := fun d d' e => by
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    have := hf e1
    exact Prod.ext this (by rw [this] at e2; exact add_right_cancel e2)
  have hrules : ∀ θ : D'.Dart → X,
      (∀ d, d.1 ∉ cs → D'.QuandleRule Signed.flipSign (D'.signedColour o' θ) d) ↔
        ∀ d, D.QuandleRule Signed.flipSign (D.signedColour o (θ ∘ j)) d := fun θ => by
    refine ⟨fun hθ d => (hrule θ d).1 (hθ _ (hnotmem d.1)), fun hθ d' hd' => ?_⟩
    obtain ⟨d, rfl⟩ := hsurj d' hd'
    exact (hrule θ d).2 (hθ d)
  have himage : Finset.univ.filter (fun c => c ∉ cs) = Finset.univ.image f := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨hex b, by rintro ⟨x, rfl⟩; exact hnotmem x⟩
  have hweight : ∀ θ : D'.Dart → X,
      (∀ d, D.QuandleRule Signed.flipSign (D.signedColour o (θ ∘ j)) d) →
        ∏ c ∈ Finset.univ.filter (fun c => c ∉ cs), D'.cocycleWeight φ o' θ c =
          ∏ x, D.cocycleWeight φ o (θ ∘ j) x := fun θ hθ => by
    rw [himage, Finset.prod_image fun x _ y _ e => hf e]
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [D'.cocycleWeight_eq o' θ (f x) (fun i => (hrules θ).2 hθ (f x, i) (hnotmem x)) (0 + r x),
      add_right_comm 0 (r x) 1, add_right_comm 0 (r x) 2]
    show Signed.crossingWeight φ _ (D'.signedColour o' θ (j (x, 0)))
      (D'.signedColour o' θ (j (x, 0 + 1))) (D'.signedColour o' θ (j (x, 0 + 2))) = _
    rw [hs, hs, hs, hover, zero_add, zero_add]
    rfl
  have e2 : Nat.card {θ : D.Dart → X // (∀ d, θ (D.edge d) = θ d) ∧
        (∀ d, D.QuandleRule Signed.flipSign (D.signedColour o θ) d) ∧
          ∏ c, D.cocycleWeight φ o θ c = g} =
      Nat.card {θ : D'.Dart → X // (∀ d, θ (D'.straightened cs d) = θ d) ∧
        (∀ c ∈ cs, ∀ i, θ (c, i) = 0) ∧
          (∀ d, d.1 ∉ cs → D'.QuandleRule Signed.flipSign (D'.signedColour o' θ) d) ∧
            ∏ c ∈ Finset.univ.filter (fun c => c ∉ cs), D'.cocycleWeight φ o' θ c = g} := by
    refine Nat.card_congr
      { toFun := fun θ => ⟨extend j θ.1 fun _ => 0, fun d' => ?_, fun c hc i => ?_, ?_⟩
        invFun := fun θ => ⟨θ.1 ∘ j, fun d => ?_, (hrules θ.1).1 θ.2.2.2.1,
          (hweight θ.1 ((hrules θ.1).1 θ.2.2.2.1)).symm.trans θ.2.2.2.2⟩
        left_inv := fun θ => Subtype.ext (funext fun d => ?_)
        right_inv := fun θ => Subtype.ext (funext fun d' => ?_) }
    · by_cases hd' : d'.1 ∈ cs
      · have hn : ∀ e : D'.Dart, e.1 ∈ cs → ¬∃ d, j d = e := fun e he ⟨d, hd⟩ =>
          hnotmem d.1 (by rw [← hd] at he; exact he)
        rw [extend_apply' _ _ _ (hn d' hd'), extend_apply' _ _ _ (hn _ ?_)]
        rw [show D'.straightened cs d' = (d'.1, d'.2 + 2) from D'.straightened_of_mem hd' d'.2]
        exact hd'
      · obtain ⟨d, rfl⟩ := hsurj d' hd'
        rw [hj_edge, hjinj.extend_apply, hjinj.extend_apply, θ.2.1]
    · exact extend_apply' _ _ _ fun ⟨d, hd⟩ =>
        hnotmem d.1 (by rw [show f d.1 = c from congrArg Prod.fst hd]; exact hc)
    · have e : extend j θ.1 (fun _ => 0) ∘ j = θ.1 := funext fun d => hjinj.extend_apply _ _ _
      have hr := (hrules _).2 (by rw [e]; exact θ.2.2.1)
      exact ⟨hr, by rw [hweight _ ((hrules _).1 hr), e]; exact θ.2.2.2⟩
    · show θ.1 (j (D.edge d)) = θ.1 (j d)
      rw [← hj_edge, θ.2.1]
    · show extend j θ.1 (fun _ => 0) (j d) = θ.1 d
      exact hjinj.extend_apply _ _ _
    · show extend j (θ.1 ∘ j) (fun _ => 0) d' = θ.1 d'
      by_cases hd' : d'.1 ∈ cs
      · rw [extend_apply' _ _ _ fun ⟨d, hd⟩ => hnotmem d.1 (by rw [← hd] at hd'; exact hd')]
        exact (θ.2.2.1 d'.1 hd' d'.2).symm
      · obtain ⟨d, rfl⟩ := hsurj d' hd'
        exact hjinj.extend_apply _ _ _
  rw [e2]
  ring

/-! ### The first move -/

/-- Adding an oriented curl keeps the numbers. -/
theorem cocycleCount_eq_of_addsOrientedCurl [Nonempty X] (hd : ∀ x, φ x x = 1)
    {ccw firstOver : Bool} {E E' : Σ D : PD, D.Orientation}
    (h : AddsOrientedCurl ccw firstOver E E') (g : G) :
    E.1.cocycleCount φ E.2 g = E'.1.cocycleCount φ E'.2 g := by
  obtain ⟨D, o⟩ := E
  obtain ⟨D', o'⟩ := E'
  obtain ⟨⟨c, k⟩, hloop, -, -, f, r, h, hdir⟩ := h
  dsimp only at hloop h hdir ⊢
  rw [cocycleCount_eq_of_erases (List.nodup_singleton _) h hdir, cocycleCount]
  congr 1
  refine Nat.card_congr (Equiv.subtypeEquivRight fun θ => and_congr_right fun hθ => ?_)
  have h1 : D'.signedColour o' θ (c, k + 1) =
      Signed.flipSign.inv (D'.signedColour o' θ (c, k)) := by
    have := signedColour_pair o'.out_edge hθ (c, k)
    rwa [hloop] at this
  have hcross : (∀ i, D'.QuandleRule Signed.flipSign (D'.signedColour o' θ) (c, i)) ↔
      ∀ i, θ (c, i) = θ (c, i + 2) := by
    simp only [← D'.signedColour_straight_iff o']
    rw [D'.forall_quandleRule_iff_crossingRule _ _ c k, D'.forall_straight_iff _ _ c k, h1,
      QuandleCrossingRule]
    cases D'.isOver (c, k) with
    | true =>
      rw [if_pos rfl]
      refine and_congr_right fun h2 => ?_
      rw [h2, Quandle.fix]
    | false =>
      rw [if_neg (by decide), Signed.flipSign.inv_act_self]
      exact and_comm
  have hone : (∀ i, D'.QuandleRule Signed.flipSign (D'.signedColour o' θ) (c, i)) →
      ∏ x ∈ Finset.univ.filter (fun x => x ∉ [c]), D'.cocycleWeight φ o' θ x =
        ∏ x, D'.cocycleWeight φ o' θ x := fun hr => by
    refine Finset.prod_subset (Finset.filter_subset _ _) fun x _ hx => ?_
    obtain rfl : x = c := by simpa using hx
    rw [D'.cocycleWeight_eq o' θ x hr k]
    exact Signed.crossingWeight_curl hd ((D'.forall_quandleRule_iff_crossingRule _ _ x k).1 hr) h1
  constructor
  · rintro ⟨hs, hr, hg⟩
    have hc := hcross.2 (hs c List.mem_cons_self)
    refine ⟨fun d => ?_, (hone hc).symm.trans hg⟩
    by_cases hd' : d.1 = c
    · obtain ⟨c', i⟩ := d
      cases hd'
      exact hc i
    · exact hr d (by simpa using hd')
  · rintro ⟨hr, hg⟩
    refine ⟨fun c' hc' => ?_, fun d _ => hr d, (hone fun i => hr _).trans hg⟩
    obtain rfl : c' = c := List.mem_singleton.1 hc'
    exact hcross.1 fun i => hr _

/-! ### The second move -/

/-- The colourings at a face with two sides correspond to those that pass straight through its
two crossings, and the weights of the two crossings cancel. -/
theorem card_cocycle_bigon (D : PD) (o : D.Orientation) {A B : D.Crossing} (hAB : A ≠ B)
    {k l : ZMod 4} (he : D.edge (A, k) = (B, l)) (hA : D.isOver (A, k) = false)
    (hB : D.isOver (B, l) = false)
    (hov : D.edge (B, l + 1) = (A, k + 3) ∨ D.edge (A, k + 1) = (B, l + 3)) (g : G) :
    Nat.card {θ : D.Dart → X // (∀ d, θ (D.edge d) = θ d) ∧
      (∀ d, D.QuandleRule Signed.flipSign (D.signedColour o θ) d) ∧
        ∏ c, D.cocycleWeight φ o θ c = g} =
      Nat.card {θ : D.Dart → X // (∀ d, θ (D.edge d) = θ d) ∧
        (∀ c ∈ [A, B], ∀ i, θ (c, i) = θ (c, i + 2)) ∧
          (∀ d, d.1 ∉ [A, B] → D.QuandleRule Signed.flipSign (D.signedColour o θ) d) ∧
            ∏ c ∈ Finset.univ.filter (fun c => c ∉ [A, B]), D.cocycleWeight φ o θ c = g} := by
  classical
  set ρ : GoodInvolution (Signed X) := Signed.flipSign with hρ
  have he' : D.edge (B, l) = (A, k) := by rw [← he, D.edge_edge]
  have hne : ((A, k) : D.Dart) ≠ (B, l) := fun e => hAB (congrArg Prod.fst e)
  let upd : (D.Dart → X) → X → D.Dart → X := fun θ x => update (update θ (A, k) x) (B, l) x
  have uA : ∀ θ x, upd θ x (A, k) = x := fun θ x => by
    simp only [upd, update_of_ne hne, update_self]
  have uB : ∀ θ x, upd θ x (B, l) = x := fun θ x => update_self _ _ _
  have uo : ∀ θ x d, d ≠ (A, k) → d ≠ (B, l) → upd θ x d = θ d := fun θ x d hda hdb => by
    simp only [upd, update_of_ne hdb, update_of_ne hda]
  have uj : ∀ (θ : D.Dart → X) x (j : ZMod 4), j ≠ 0 →
      D.signedColour o (upd θ x) (A, k + j) = D.signedColour o θ (A, k + j) ∧
        D.signedColour o (upd θ x) (B, l + j) = D.signedColour o θ (B, l + j) := fun θ x j hj =>
    ⟨Signed.ext (uo θ x _ (fun e => hj (by simpa using congrArg Prod.snd e))
      (fun e => hAB (congrArg Prod.fst e))) rfl,
     Signed.ext (uo θ x _ (fun e => hAB (congrArg Prod.fst e).symm)
      (fun e => hj (by simpa using congrArg Prod.snd e))) rfl⟩
  have uout : ∀ θ x (c : D.Crossing), c ∉ [A, B] → ∀ i, upd θ x (c, i) = θ (c, i) :=
    fun θ x c hc i => uo θ x _ (fun e => hc (by simp [show c = A from congrArg Prod.fst e]))
      (fun e => hc (by simp [show c = B from congrArg Prod.fst e]))
  have uprod : ∀ θ x, ∏ c ∈ Finset.univ.filter (fun c => c ∉ [A, B]),
      D.cocycleWeight φ o (upd θ x) c =
        ∏ c ∈ Finset.univ.filter (fun c => c ∉ [A, B]), D.cocycleWeight φ o θ c := fun θ x =>
    Finset.prod_congr rfl fun c hc =>
      D.cocycleWeight_congr o (uout θ x c (Finset.mem_filter.1 hc).2)
  have uedge : ∀ θ x, (∀ d, θ (D.edge d) = θ d) → ∀ d, upd θ x (D.edge d) = upd θ x d :=
    fun θ x hθ d => by
      by_cases hda : d = (A, k)
      · rw [hda, he, uA, uB]
      by_cases hdb : d = (B, l)
      · rw [hdb, he', uA, uB]
      rw [uo θ x d hda hdb, uo θ x _ (fun e => hdb (by rw [← he, ← e, D.edge_edge]))
        (fun e => hda (by rw [← he', ← e, D.edge_edge])), hθ]
  have uBA : ∀ θ, (∀ d, θ (D.edge d) = θ d) → D.signedColour o θ (B, l) =
      ρ.inv (D.signedColour o θ (A, k)) := fun θ hθ => by
    rw [← he, hρ, signedColour_pair o.out_edge hθ]
  have hover : ∀ θ, (∀ d, θ (D.edge d) = θ d) →
      D.signedColour o θ (A, k + 3) = ρ.inv (D.signedColour o θ (A, k + 1)) →
      D.signedColour o θ (B, l + 3) = ρ.inv (D.signedColour o θ (B, l + 1)) →
      D.signedColour o θ (A, k + 1) = D.signedColour o θ (B, l + 1) := fun θ hθ h1 h2 => by
    rcases hov with h | h
    · have := signedColour_pair o.out_edge hθ (B, l + 1)
      rw [h, h1] at this
      exact ρ.inv_injective this
    · have := signedColour_pair o.out_edge hθ (A, k + 1)
      rw [h, h2] at this
      exact (ρ.inv_injective this).symm
  have hsplit : ∀ θ : D.Dart → X, (∀ d, θ (D.edge d) = θ d) →
      (∀ d, D.QuandleRule ρ (D.signedColour o θ) d) →
        ∏ c, D.cocycleWeight φ o θ c =
          ∏ c ∈ Finset.univ.filter (fun c => c ∉ [A, B]), D.cocycleWeight φ o θ c := by
    intro θ hθ hr
    have hz : Finset.univ.filter (fun c => ¬c ∉ [A, B]) = {A, B} := by
      ext c
      simp [or_iff_not_imp_left]
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun c => c ∉ [A, B]), hz,
      Finset.prod_pair hAB]
    obtain ⟨a1, -⟩ := (D.forall_quandleRule_iff ρ _ hA).1 fun i => hr (A, i)
    obtain ⟨b1, -⟩ := (D.forall_quandleRule_iff ρ _ hB).1 fun i => hr (B, i)
    rw [D.cocycleWeight_eq o θ A (fun i => hr _) k, D.cocycleWeight_eq o θ B (fun i => hr _) l,
      hA, hB, Signed.crossingWeight, Signed.crossingWeight, if_neg (by decide),
      if_neg (by decide), uBA θ hθ, ← hover θ hθ a1 b1, hρ, Signed.weight_inv_left,
      mul_inv_cancel, mul_one]
  have h20 : (2 : ZMod 4) ≠ 0 := by decide
  have h10 : (1 : ZMod 4) ≠ 0 := by decide
  have h30 : (3 : ZMod 4) ≠ 0 := by decide
  have mA : A ∈ [A, B] := List.mem_cons_self
  have mB : B ∈ [A, B] := List.mem_cons_of_mem _ List.mem_cons_self
  let back : (D.Dart → X) → X := fun θ =>
    (D.signedColour o θ (A, k + 1) ◃⁻¹ ρ.inv (D.signedColour o θ (A, k + 2))).colour
  have out2 : o.out (A, k) = !o.out (A, k + 2) := by
    rw [show o.out (A, k + 2) = !o.out (A, k) from o.out_opp (A, k), Bool.not_not]
  have uS : ∀ θ, D.signedColour o (upd θ (θ (A, k + 2))) (A, k) =
      ρ.inv (D.signedColour o θ (A, k + 2)) := fun θ => Signed.ext (uA _ _) out2
  have uK : ∀ θ, D.signedColour o (upd θ (back θ)) (A, k) =
      D.signedColour o θ (A, k + 1) ◃⁻¹ ρ.inv (D.signedColour o θ (A, k + 2)) := fun θ =>
    Signed.ext (uA _ _) out2
  have hrest : ∀ θ x (d : D.Dart), d.1 ∉ [A, B] →
      (D.QuandleRule ρ (D.signedColour o (upd θ x)) d ↔
        D.QuandleRule ρ (D.signedColour o θ) d) :=
    fun θ x d hd => D.quandleRule_signedColour_congr o (uout θ x d.1 hd)
  have hto : ∀ θ, (∀ d, θ (D.edge d) = θ d) → (∀ d, D.QuandleRule ρ (D.signedColour o θ) d) →
      ∀ c ∈ [A, B], ∀ i, upd θ (θ (A, k + 2)) (c, i) = upd θ (θ (A, k + 2)) (c, i + 2) := by
    intro θ hθ hr
    obtain ⟨a1, a2⟩ := (D.forall_quandleRule_iff ρ _ hA).1 fun i => hr (A, i)
    obtain ⟨b1, b2⟩ := (D.forall_quandleRule_iff ρ _ hB).1 fun i => hr (B, i)
    intro c hc i
    rw [← D.signedColour_straight_iff o]
    revert i
    rcases List.mem_cons.1 hc with rfl | hc
    · rw [D.forall_straight_iff _ _ c k, uS, (uj _ _ 2 h20).1, (uj _ _ 1 h10).1,
        (uj _ _ 3 h30).1, ← hρ, ρ.inv_inv]
      exact ⟨rfl, a1⟩
    · obtain rfl : c = B := List.mem_singleton.1 hc
      rw [D.forall_straight_iff _ _ c l, ← hρ, uBA _ (uedge _ _ hθ), uS, (uj _ _ 2 h20).2,
        (uj _ _ 1 h10).2, (uj _ _ 3 h30).2, ρ.inv_inv]
      refine ⟨?_, b1⟩
      rw [b2, uBA θ hθ, ← hover θ hθ a1 b1, a2, ρ.act_inv, ρ.inv_inv]
  have hfrom : ∀ θ, (∀ d, θ (D.edge d) = θ d) →
      (∀ c ∈ [A, B], ∀ i, θ (c, i) = θ (c, i + 2)) →
        (∀ d, d.1 ∉ [A, B] → D.QuandleRule ρ (D.signedColour o θ) d) →
          ∀ d, D.QuandleRule ρ (D.signedColour o (upd θ (back θ))) d := by
    intro θ hθ hs hr d
    obtain ⟨a1, a2⟩ := (D.forall_straight_iff ρ (D.signedColour o θ) A k).1
      fun i => (D.signedColour_straight_iff o θ A i).2 (hs A mA i)
    obtain ⟨b1, b2⟩ := (D.forall_straight_iff ρ (D.signedColour o θ) B l).1
      fun i => (D.signedColour_straight_iff o θ B i).2 (hs B mB i)
    by_cases hd : d.1 ∈ [A, B]
    · obtain ⟨c, i⟩ := d
      rcases List.mem_cons.1 hd with rfl | hd
      · refine (D.forall_quandleRule_iff ρ _ hA).2 ?_ i
        rw [uK, (uj _ _ 2 h20).1, (uj _ _ 1 h10).1, (uj _ _ 3 h30).1, Rack.act_invAct_eq,
          ρ.inv_inv]
        exact ⟨a2, rfl⟩
      · obtain rfl : c = B := List.mem_singleton.1 hd
        refine (D.forall_quandleRule_iff ρ _ hB).2 ?_ i
        rw [uBA _ (uedge _ _ hθ), uK, (uj _ _ 2 h20).2, (uj _ _ 1 h10).2, (uj _ _ 3 h30).2,
          ← hover θ hθ a2 b2, ρ.act_inv, ρ.inv_inv, Rack.act_invAct_eq]
        refine ⟨?_, ?_⟩
        · rw [b2, hover θ hθ a2 b2]
        · rw [b1, uBA θ hθ, a1, ρ.inv_inv]
    · exact (hrest _ _ d hd).2 (hr d hd)
  refine Nat.card_congr
    { toFun := fun θ => ⟨upd θ.1 (θ.1 (A, k + 2)), uedge _ _ θ.2.1, hto _ θ.2.1 θ.2.2.1,
        fun d hd => (hrest _ _ d hd).2 (θ.2.2.1 d),
        (uprod _ _).trans ((hsplit _ θ.2.1 θ.2.2.1).symm.trans θ.2.2.2)⟩
      invFun := fun θ => ⟨upd θ.1 (back θ.1), uedge _ _ θ.2.1,
        hfrom _ θ.2.1 θ.2.2.1 θ.2.2.2.1,
        ((hsplit _ (uedge _ _ θ.2.1) (hfrom _ θ.2.1 θ.2.2.1 θ.2.2.2.1)).trans
          (uprod _ _)).trans θ.2.2.2.2⟩
      left_inv := ?_
      right_inv := ?_ }
  · rintro ⟨θ, hθ, hr, -⟩
    obtain ⟨-, a2⟩ := (D.forall_quandleRule_iff ρ _ hA).1 fun i => hr (A, i)
    have hb : back (upd θ (θ (A, k + 2))) = θ (A, k) := by
      show Signed.colour (D.signedColour o (upd θ (θ (A, k + 2))) (A, k + 1) ◃⁻¹
        ρ.inv (D.signedColour o (upd θ (θ (A, k + 2))) (A, k + 2))) = _
      rw [(uj _ _ 1 h10).1, (uj _ _ 2 h20).1, a2, ρ.inv_inv, Rack.invAct_act_eq]
      rfl
    apply Subtype.ext
    funext d
    show upd (upd θ (θ (A, k + 2))) (back (upd θ (θ (A, k + 2)))) d = θ d
    rw [hb]
    by_cases hda : d = (A, k)
    · rw [hda, uA]
    by_cases hdb : d = (B, l)
    · rw [hdb, uB, ← he, hθ]
    rw [uo _ _ d hda hdb, uo _ _ d hda hdb]
  · rintro ⟨θ, hθ, hs, -⟩
    apply Subtype.ext
    funext d
    show upd (upd θ (back θ)) (upd θ (back θ) (A, k + 2)) d = θ d
    rw [show upd θ (back θ) (A, k + 2) = θ (A, k + 2) from
      congrArg Signed.colour (uj θ (back θ) 2 h20).1, ← hs A mA k]
    by_cases hda : d = (A, k)
    · rw [hda, uA]
    by_cases hdb : d = (B, l)
    · rw [hdb, uB, ← he, hθ]
    rw [uo _ _ d hda hdb, uo _ _ d hda hdb]

/-- Pushing one strand over another keeps the numbers. -/
theorem cocycleCount_eq_of_addsOrientedBigon [Nonempty X] {parallel firstPositive : Bool}
    {E E' : Σ D : PD, D.Orientation} (h : AddsOrientedBigon parallel firstPositive E E') (g : G) :
    E.1.cocycleCount φ E.2 g = E'.1.cocycleCount φ E'.2 g := by
  obtain ⟨D, o⟩ := E
  obtain ⟨D', o'⟩ := E'
  obtain ⟨⟨A, ka⟩, ⟨B, kb⟩, hAB, h1, h2, hoa, hob, -, -, f, r, h, hdir⟩ := h
  dsimp only at h1 h2 hoa hob h hdir hAB ⊢
  change D'.edge (A, ka + 1) = (B, kb) at h1
  change D'.edge (B, kb + 1) = (A, ka) at h2
  rw [cocycleCount_eq_of_erases (by simpa using hAB) h hdir, cocycleCount]
  congr 1
  obtain ⟨-, -, -, -, -, e13⟩ := dartLabel_add_add ka
  exact (D'.card_cocycle_bigon o' hAB h1 (by rw [D'.isOver_rot, hoa]; rfl) hob
    (Or.inl (by rw [e13]; exact h2)) g).symm

/-! ### The third move -/

section FlipDarts

variable {D : PD} {o : D.Orientation} {a b c : D.Dart}

/-- The flip keeps the signs of the colours at the darts. -/
theorem quandleFlip_positive (hτ : Injective (triDart D a b c)) {e : D.Dart → D.Dart}
    (he : ∀ d, e (e d) = d) (h1 : e (D.rot a) = b) (h2 : e (D.rot b) = c)
    (h3 : e (D.rot c) = a) (hout : ∀ d, o.out (e d) = !o.out d) (θ : D.Dart → X) (d : D.Dart) :
    (quandleFlip Signed.flipSign D a b c (D.signedColour o θ) d).positive = o.out d := by
  by_cases hd : d ∈ Set.range (triDart D a b c)
  swap
  · rw [quandleFlip_of_notMem _ _ hd]
    rfl
  obtain ⟨⟨j, m⟩, rfl⟩ := hd
  have hop : ∀ (j : Fin 3) (m : ZMod 4),
      o.out (triDart D a b c (j, m + 2)) = !o.out (triDart D a b c (j, m)) := fun j m => by
    rw [show triDart D a b c (j, m + 2) = D.opp (triDart D a b c (j, m)) from
      Prod.ext rfl (add_assoc _ _ _).symm, o.out_opp]
  have hsd : ∀ j : Fin 3,
      o.out (triDart D a b c (j + 1, 0)) = !o.out (triDart D a b c (j, 1)) := fun j => by
    rw [← hout, pair_triDart he h1 h2 h3 (j, 1) (Or.inr rfl)]
    rfl
  have z3 : ∀ j : Fin 3,
      o.out (triDart D a b c (j - 1, 3)) = o.out (triDart D a b c (j, 0)) := fun j => by
    have x := hsd (j - 1)
    rw [(by decide : ∀ j : Fin 3, j - 1 + 1 = j) j] at x
    rw [x, ← hop (j - 1) 1]
    rfl
  have o2 : ∀ j : Fin 3,
      o.out (triDart D a b c (j + 1, 2)) = o.out (triDart D a b c (j, 1)) := fun j => by
    rw [(by decide : (2 : ZMod 4) = 0 + 2), hop, hsd, Bool.not_not]
  rw [quandleFlip_triDart _ hτ]
  rcases (by decide : ∀ m : ZMod 4, m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) m with rfl | rfl | rfl | rfl
  · rw [quandleFlipModel_zero]
    exact z3 j
  · rw [quandleFlipModel_one]
    exact o2 j
  · rw [quandleFlipModel_two]
    have : o.out (triDart D a b c (j, 2)) = !o.out (triDart D a b c (j, 0)) := hop j 0
    rw [this, ← z3 j]
    split_ifs <;> rfl
  · rw [quandleFlipModel_three]
    split_ifs <;> rfl

/-- The flip keeps the product of the weights. -/
theorem prod_cocycleWeight_flip
    (hc : ∀ x y z, φ x z * φ (z ◃ x) (z ◃ y) = φ x y * φ (y ◃ x) z)
    (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1) (hac : a.1 ≠ c.1)
    (hov : ¬(D.isOver a = D.isOver b ∧ D.isOver b = D.isOver c)) {θ θ' : D.Dart → X}
    (hside : ∀ j : Fin 3, D.signedColour o θ (triDart D a b c (j + 1, 0)) =
      Signed.flipSign.inv (D.signedColour o θ (triDart D a b c (j, 1))))
    (hflip : D.signedColour o θ' = quandleFlip Signed.flipSign D a b c (D.signedColour o θ))
    (hθ : ∀ d, D.QuandleRule Signed.flipSign (D.signedColour o θ) d)
    (hθ' : ∀ d, D.QuandleRule Signed.flipSign (D.signedColour o θ') d) :
    ∏ x, D.cocycleWeight φ o θ' x = ∏ x, D.cocycleWeight φ o θ x := by
  classical
  have hτ := triDart_injective hab hbc hac
  set s : Finset D.Crossing := {a.1, b.1, c.1} with hs
  have htri : ∀ (j : Fin 3), ![a.1, b.1, c.1] j ∈ s := fun j => by fin_cases j <;> simp [hs]
  rw [← Finset.prod_mul_prod_compl s, ← Finset.prod_mul_prod_compl s (D.cocycleWeight φ o θ)]
  refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun x hx => D.cocycleWeight_congr o
    fun i => ?_)
  swap
  · have := congrArg Signed.colour (congrFun hflip (x, i))
    rw [quandleFlip_of_notMem] at this
    · exact this
    rintro ⟨q, hq⟩
    exact Finset.mem_compl.1 hx (by rw [show x = _ from (congrArg Prod.fst hq).symm]; exact htri q.1)
  rw [hs, Finset.prod_insert (by simp [hab, hac]), Finset.prod_pair hbc,
    Finset.prod_insert (by simp [hab, hac]), Finset.prod_pair hbc, ← mul_assoc, ← mul_assoc]
  let ov : Fin 3 → Bool := fun j => D.isOver (triDart D a b c (j, 0))
  let v : Fin 3 × ZMod 4 → Signed X := D.signedColour o θ ∘ triDart D a b c
  have w : ∀ (η : D.Dart → X), (∀ d, D.QuandleRule Signed.flipSign (D.signedColour o η) d) →
      ∀ j : Fin 3, D.cocycleWeight φ o η (![a.1, b.1, c.1] j) = Signed.crossingWeight φ (ov j)
        (D.signedColour o η (triDart D a b c (j, 0))) (D.signedColour o η (triDart D a b c (j, 1)))
        (D.signedColour o η (triDart D a b c (j, 2))) := fun η hη j => by
    rw [D.cocycleWeight_eq o η _ (fun i => hη _) (![a.2, b.2, c.2] j + 0), add_zero]
    show _ = Signed.crossingWeight φ (D.isOver (![a.1, b.1, c.1] j, ![a.2, b.2, c.2] j + 0))
      (D.signedColour o η (![a.1, b.1, c.1] j, ![a.2, b.2, c.2] j + 0)) _ _
    rw [add_zero]
    rfl
  have w' : ∀ j : Fin 3, D.cocycleWeight φ o θ' (![a.1, b.1, c.1] j) =
      Signed.crossingWeight φ (ov j) (v (j - 1, 3)) (v (j + 1, 2))
        (if ov j then Signed.flipSign.inv (v (j - 1, 3))
          else Signed.flipSign.inv (v (j + 1, 2) ◃ v (j - 1, 3))) := fun j => by
    rw [w θ' hθ' j, hflip, quandleFlip_triDart _ hτ, quandleFlip_triDart _ hτ,
      quandleFlip_triDart _ hτ, quandleFlipModel_zero, quandleFlipModel_one, quandleFlipModel_two]
  have hk : ∀ j, QuandleCrossingRule Signed.flipSign (ov j) (v (j, 0)) (v (j, 1)) (v (j, 2))
      (v (j, 3)) := fun j =>
    (forall_quandleRule_triDart_iff _ D a b c _ j).1 fun m => hθ _
  have hv : ∀ j, v (j + 1, 0) = Signed.flipSign.inv (v (j, 1)) := hside
  have ho : ¬(ov 0 = ov 1 ∧ ov 1 = ov 2) := by
    show ¬(D.isOver (triDart D a b c (0, 0)) = D.isOver (triDart D a b c (1, 0)) ∧
      D.isOver (triDart D a b c (1, 0)) = D.isOver (triDart D a b c (2, 0)))
    rw [triDart_zero, triDart_one, triDart_two]
    exact hov
  have k0 := hk 0
  have k1 := hk 1
  have k2 := hk 2
  rw [show v (0, 0) = Signed.flipSign.inv (v (2, 1)) from hv 2] at k0
  rw [show v (1, 0) = Signed.flipSign.inv (v (0, 1)) from hv 0] at k1
  rw [show v (2, 0) = Signed.flipSign.inv (v (1, 1)) from hv 1] at k2
  have key := Signed.crossingWeight_flip hc ho k0 k1 k2
  refine Eq.trans (congrArg₂ (· * ·) (congrArg₂ (· * ·) (w' 0) (w' 1)) (w' 2)) (key.symm.trans ?_)
  refine (congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_).symm
  · rw [← hv 2]; exact w θ hθ 0
  · rw [← hv 0]; exact w θ hθ 1
  · rw [← hv 1]; exact w θ hθ 2

/-- The flipped colouring, with its properties. -/
theorem exists_cocycle_flip (hτ : Injective (triDart D a b c)) {e : D.Dart → D.Dart}
    (he : ∀ d, e (e d) = d) (h1 : e (D.rot a) = b) (h2 : e (D.rot b) = c) (h3 : e (D.rot c) = a)
    (hov : ¬(D.isOver a = D.isOver b ∧ D.isOver b = D.isOver c))
    (hout : ∀ d, o.out (e d) = !o.out d) {θ : D.Dart → X} (hθ : ∀ d, θ (e d) = θ d)
    (hr : ∀ d, D.QuandleRule Signed.flipSign (D.signedColour o θ) d) :
    let θ' : D.Dart → X := fun d =>
      (quandleFlip Signed.flipSign D a b c (D.signedColour o θ) d).colour
    D.signedColour o θ' = quandleFlip Signed.flipSign D a b c (D.signedColour o θ) ∧
      (∀ d, θ' (D.trianglePerm a b c (e ((D.trianglePerm a b c).symm d))) = θ' d) ∧
        ∀ d, D.QuandleRule Signed.flipSign (D.signedColour o θ') d := by
  intro θ'
  have hκ := signedColour_pair hout hθ
  have hflip : D.signedColour o θ' = quandleFlip Signed.flipSign D a b c (D.signedColour o θ) :=
    funext fun d =>
      Signed.ext rfl (quandleFlip_positive hτ he h1 h2 h3 hout θ d).symm
  refine ⟨hflip, fun d => ?_, ?_⟩
  · exact (congrArg Signed.colour (quandleFlip_pair Signed.flipSign hτ he h1 h2 h3 hκ d)).trans rfl
  · rw [hflip]
    exact quandleRule_quandleFlip _ hτ hov (quandle_triDart_side _ he h1 h2 h3 hκ) hr

/-- **The third move, for functions on the darts**, with an arbitrary pairing `e` in the place of
the arcs. -/
theorem card_cocycle_flip (hc : ∀ x y z, φ x z * φ (z ◃ x) (z ◃ y) = φ x y * φ (y ◃ x) z)
    (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1) (hac : a.1 ≠ c.1) {e : D.Dart → D.Dart}
    (he : ∀ d, e (e d) = d) (h1 : e (D.rot a) = b) (h2 : e (D.rot b) = c) (h3 : e (D.rot c) = a)
    (hov : ¬(D.isOver a = D.isOver b ∧ D.isOver b = D.isOver c))
    (hout : ∀ d, o.out (e d) = !o.out d)
    (hout' : ∀ d, o.out (D.trianglePerm a b c (e ((D.trianglePerm a b c).symm d))) = !o.out d)
    (g : G) :
    Nat.card {θ : D.Dart → X // (∀ d, θ (e d) = θ d) ∧
      (∀ d, D.QuandleRule Signed.flipSign (D.signedColour o θ) d) ∧
        ∏ x, D.cocycleWeight φ o θ x = g} =
      Nat.card {θ : D.Dart → X //
        (∀ d, θ (D.trianglePerm a b c (e ((D.trianglePerm a b c).symm d))) = θ d) ∧
          (∀ d, D.QuandleRule Signed.flipSign (D.signedColour o θ) d) ∧
            ∏ x, D.cocycleWeight φ o θ x = g} := by
  have hτ := triDart_injective hab hbc hac
  have hτ' := triDart_opp_injective hτ
  set e' : D.Dart → D.Dart :=
    fun d => D.trianglePerm a b c (e ((D.trianglePerm a b c).symm d)) with hedef
  have he' : ∀ d, e' (e' d) = d := fun d => by
    simp only [hedef, Equiv.symm_apply_apply, he, Equiv.apply_symm_apply]
  have hr : ∀ j : Fin 3, e' (triDart D a b c (j, 3)) = triDart D a b c (j + 1, 2) := by
    intro j
    have hin : (triSwap (j, 3)).2 = 0 ∨ (triSwap (j, 3)).2 = 1 := by
      revert j; decide
    simp only [hedef]
    rw [trianglePerm_symm_apply hτ, trianglePerm_triDart hτ, pair_triDart he h1 h2 h3 _ hin,
      trianglePerm_triDart hτ, triSwap_triEdge_triSwap]
  have e3 : ∀ d : D.Dart, D.rot (D.opp d) = (d.1, d.2 + 3) := fun d =>
    Prod.ext rfl ((by decide : ∀ i : ZMod 4, i + 2 + 1 = i + 3) d.2)
  have hov' : ¬ (D.isOver (D.opp a) = D.isOver (D.opp b) ∧
      D.isOver (D.opp b) = D.isOver (D.opp c)) := by
    rw [isOver_opp_eq, isOver_opp_eq, isOver_opp_eq]
    exact hov
  have h1' : e' (D.rot (D.opp a)) = D.opp b := by rw [e3]; exact hr 0
  have h2' : e' (D.rot (D.opp b)) = D.opp c := by rw [e3]; exact hr 1
  have h3' : e' (D.rot (D.opp c)) = D.opp a := by rw [e3]; exact hr 2
  have hback : ∀ d, D.trianglePerm (D.opp a) (D.opp b) (D.opp c)
      (e' ((D.trianglePerm (D.opp a) (D.opp b) (D.opp c)).symm d)) = e d := by
    intro d
    have hsymm : (D.trianglePerm (D.opp a) (D.opp b) (D.opp c)).symm d =
        D.trianglePerm a b c d := by
      rw [Equiv.symm_apply_eq, trianglePerm_opp hτ, trianglePerm_trianglePerm hτ]
    rw [hsymm, hedef]
    dsimp only
    rw [Equiv.symm_apply_apply, trianglePerm_opp hτ, trianglePerm_trianglePerm hτ]
  let F : (D.Dart → X) → D.Dart → X := fun θ d =>
    (quandleFlip Signed.flipSign D a b c (D.signedColour o θ) d).colour
  let F' : (D.Dart → X) → D.Dart → X := fun θ d =>
    (quandleFlip Signed.flipSign D (D.opp a) (D.opp b) (D.opp c) (D.signedColour o θ) d).colour
  have p : ∀ θ, (∀ d, θ (e d) = θ d) →
      (∀ d, D.QuandleRule Signed.flipSign (D.signedColour o θ) d) →
      D.signedColour o (F θ) = quandleFlip Signed.flipSign D a b c (D.signedColour o θ) ∧
        (∀ d, F θ (e' d) = F θ d) ∧
          ∀ d, D.QuandleRule Signed.flipSign (D.signedColour o (F θ)) d :=
    fun θ hθ hr => exists_cocycle_flip hτ he h1 h2 h3 hov hout hθ hr
  have p' : ∀ θ, (∀ d, θ (e' d) = θ d) →
      (∀ d, D.QuandleRule Signed.flipSign (D.signedColour o θ) d) →
      D.signedColour o (F' θ) = quandleFlip Signed.flipSign D (D.opp a) (D.opp b) (D.opp c)
          (D.signedColour o θ) ∧
        (∀ d, F' θ (e d) = F' θ d) ∧
          ∀ d, D.QuandleRule Signed.flipSign (D.signedColour o (F' θ)) d := fun θ hθ hr => by
    obtain ⟨q1, q2, q3⟩ := exists_cocycle_flip hτ' he' h1' h2' h3' hov' hout' hθ hr
    exact ⟨q1, fun d => by rw [← hback d]; exact q2 d, q3⟩
  let E : {θ : D.Dart → X // (∀ d, θ (e d) = θ d) ∧
      ∀ d, D.QuandleRule Signed.flipSign (D.signedColour o θ) d} ≃
    {θ : D.Dart → X // (∀ d, θ (e' d) = θ d) ∧
      ∀ d, D.QuandleRule Signed.flipSign (D.signedColour o θ) d} :=
    { toFun := fun θ => ⟨F θ.1, (p θ.1 θ.2.1 θ.2.2).2⟩
      invFun := fun θ => ⟨F' θ.1, (p' θ.1 θ.2.1 θ.2.2).2⟩
      left_inv := fun θ => Subtype.ext (funext fun d => by
        have h := quandleFlip_opp_quandleFlip Signed.flipSign hτ
          (quandle_triDart_side _ he h1 h2 h3 (signedColour_pair hout θ.2.1)) θ.2.2
        show (quandleFlip _ D _ _ _ (D.signedColour o (F θ.1)) d).colour = θ.1 d
        rw [(p θ.1 θ.2.1 θ.2.2).1, h]
        rfl)
      right_inv := fun θ => Subtype.ext (funext fun d => by
        have h := quandleFlip_opp_quandleFlip Signed.flipSign hτ'
          (quandle_triDart_side _ he' h1' h2' h3' (signedColour_pair hout' θ.2.1)) θ.2.2
        rw [D.opp_opp, D.opp_opp, D.opp_opp] at h
        show (quandleFlip _ D _ _ _ (D.signedColour o (F' θ.1)) d).colour = θ.1 d
        rw [(p' θ.1 θ.2.1 θ.2.2).1, h]
        rfl) }
  have hw : ∀ θ, ∏ x, D.cocycleWeight φ o (E θ).1 x = ∏ x, D.cocycleWeight φ o θ.1 x := fun θ =>
    prod_cocycleWeight_flip hc hab hbc hac hov
      (quandle_triDart_side _ he h1 h2 h3 (signedColour_pair hout θ.2.1))
      (p θ.1 θ.2.1 θ.2.2).1 θ.2.2 (p θ.1 θ.2.1 θ.2.2).2.2
  simp only [← and_assoc]
  rw [← Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter _ _),
    ← Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter _ _)]
  refine Nat.card_congr (E.subtypeEquiv fun θ => ?_)
  show _ ↔ ∏ x, D.cocycleWeight φ o (E θ).1 x = g
  rw [hw θ]

end FlipDarts

/-- Moving a strand across a crossing keeps the numbers. -/
theorem cocycleCount_eq_of_flipsOrientedTriangle
    (hc : ∀ x y z, φ x z * φ (z ◃ x) (z ◃ y) = φ x y * φ (y ◃ x) z)
    {tm tb mb : Bool} {E E' : Σ D : PD, D.Orientation}
    (h : FlipsOrientedTriangle tm tb mb E E') (g : G) :
    E.1.cocycleCount φ E.2 g = E'.1.cocycleCount φ E'.2 g := by
  obtain ⟨D, o⟩ := E
  obtain ⟨D', o'⟩ := E'
  obtain ⟨a, b, c, hab, hbc, hac, h1, h2, h3, hoa, hoc, -, -, -, hl, f, r, k1, k2, k3⟩ := h
  dsimp only at hab hbc hac h1 h2 h3 hoa hoc hl k1 k2 k3 ⊢
  have hov : ¬(D.isOver a = D.isOver b ∧ D.isOver b = D.isOver c) := fun e =>
    Bool.noConfusion ((hoa.symm.trans (e.1.trans e.2)).trans hoc)
  have hout' : ∀ d, o.out (D.flipEdge a b c d) = !o.out d := fun d => by
    obtain ⟨x, i⟩ := d
    rw [← k3, ← k1, o'.out_edge, k3]
  rw [cocycleCount, cocycleCount, hl,
    card_cocycle_flip hc hab hbc hac D.edge_edge h1 h2 h3 hov o.out_edge hout',
    card_cocycle_relabel (e := fun d => D.trianglePerm a b c
      (D.edge ((D.trianglePerm a b c).symm d))) f r k1 k2 k3]

/-- **One oriented Reidemeister move keeps the numbers.** -/
theorem cocycleCount_eq_of_isOrientedMove [Nonempty X] (hd : ∀ x, φ x x = 1)
    (hc : ∀ x y z, φ x z * φ (z ◃ x) (z ◃ y) = φ x y * φ (y ◃ x) z)
    {τ : Bool × Bool ⊕ Bool × Bool ⊕ Bool × Bool × Bool} {E E' : Σ D : PD, D.Orientation}
    (h : IsOrientedMove τ E E') (g : G) :
    E.1.cocycleCount φ E.2 g = E'.1.cocycleCount φ E'.2 g := by
  rcases τ with ⟨ccw, firstOver⟩ | ⟨parallel, firstPositive⟩ | ⟨tm, tb, mb⟩
  · exact cocycleCount_eq_of_addsOrientedCurl hd h g
  · exact cocycleCount_eq_of_addsOrientedBigon h.addsOrientedBigon g
  · exact cocycleCount_eq_of_flipsOrientedTriangle hc h g

/-- Oriented Reidemeister moves keep the numbers, for a quandle with an element. -/
theorem cocycleCount_eq_of_orientedReidemeisterEquivalent [Nonempty X] (hd : ∀ x, φ x x = 1)
    (hc : ∀ x y z, φ x z * φ (z ◃ x) (z ◃ y) = φ x y * φ (y ◃ x) z)
    {S : Set (Bool × Bool ⊕ Bool × Bool ⊕ Bool × Bool × Bool)} {E E' : Σ D : PD, D.Orientation}
    (h : OrientedReidemeisterEquivalent S E E') (g : G) :
    E.1.cocycleCount φ E.2 g = E'.1.cocycleCount φ E'.2 g := by
  induction h with
  | refl => rfl
  | tail _ hstep ih =>
    refine ih.trans ?_
    rcases hstep with hiso | ⟨τ, -, ⟨hm, -⟩ | ⟨hm, -⟩⟩
    · exact cocycleCount_eq_of_isoCarrying hiso g
    · exact cocycleCount_eq_of_isOrientedMove hd hc hm g
    · exact (cocycleCount_eq_of_isOrientedMove hd hc hm g).symm

end PD

end Diagram
