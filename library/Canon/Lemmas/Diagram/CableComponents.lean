/-
The link components of a blackboard cable with arbitrary numbers of copies.
-/
import Canon.Diagram.Cable
import Canon.Lemmas.Diagram.Component
import Canon.Lemmas.Diagram.Orientable

/-!
# The components of a blackboard cable

The cable of a diagram in which the component `i` is drawn `m i` times has `∑ i, m i` components.
With an orientation of the diagram the parallel copies of a component are numbered from one
side, and this number does not change along an arc of the cable or across one of its crossings;
conversely two darts of the cable with the same component and number lie on one component.

## Main results

* `Diagram.PD.numComponents_cable`: the cable with multiplicities `m` has `∑ i, m i` components.
-/

namespace Diagram

namespace PD

variable (D : PD) (m : D.Component → ℕ)

/-- The position, counted counterclockwise on the side `y.2` of the grid, of the copy of the strand
through the dart `y` of a triple. -/
def cableCopyPos (y : (D.Crossing × ℕ × ℕ) × ZMod 4) : ℕ :=
  if y.2 = 0 then y.1.2.2
  else if y.2 = 1 then y.1.2.1
  else if y.2 = 2 then D.strandMult m (y.1.1, 0) - 1 - y.1.2.2
  else D.strandMult m (y.1.1, 1) - 1 - y.1.2.1

/-- The number of crossings of the grid between the dart `y` of a triple and the side `y.2`. -/
def cableSideDepth (y : (D.Crossing × ℕ × ℕ) × ZMod 4) : ℕ :=
  if y.2 = 0 then y.1.2.1
  else if y.2 = 1 then D.strandMult m (y.1.1, 0) - 1 - y.1.2.2
  else if y.2 = 2 then D.strandMult m (y.1.1, 1) - 1 - y.1.2.1
  else y.1.2.2

/-- The number of a position on the side of a dart, counted from the same side of the oriented
strand. -/
def cableCopyIndex (o : D.Orientation) (d : D.Dart) (p : ℕ) : ℕ :=
  if o.out d then p else D.strandMult m d - 1 - p

variable {D m}

/-- The position of a copy is below the multiplicity of its strand. -/
theorem cableCopyPos_lt {y : (D.Crossing × ℕ × ℕ) × ZMod 4} (hy : D.CableValid m y.1) :
    D.cableCopyPos m y < D.strandMult m (y.1.1, y.2) := by
  obtain ⟨⟨c, a, b⟩, i⟩ := y
  obtain ⟨ha, hb⟩ := hy
  have e2 := D.strandMult_two m c
  have e3 := D.strandMult_three m c
  have hi : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
  dsimp only at ha hb ⊢
  rcases hi i with rfl | rfl | rfl | rfl <;> simp (decide := true) [cableCopyPos] <;> omega

/-- The copy entering at position `p` has position `p`. -/
theorem cableCopyPos_cableEntry {d : D.Dart} {p : ℕ} (hp : p < D.strandMult m d) :
    D.cableCopyPos m (D.cableEntry m d p) = p := by
  obtain ⟨c, i⟩ := d
  have e2 := D.strandMult_two m c
  have e3 := D.strandMult_three m c
  have hi : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
  rcases hi i with rfl | rfl | rfl | rfl <;> simp (decide := true) [cableCopyPos, cableEntry] <;> omega

/-- Seen from the opposite dart the positions of the copies are reversed. -/
theorem cableCopyPos_opp {y : (D.Crossing × ℕ × ℕ) × ZMod 4} (hy : D.CableValid m y.1) :
    D.cableCopyPos m (y.1, y.2 + 2) = D.strandMult m (y.1.1, y.2) - 1 - D.cableCopyPos m y := by
  obtain ⟨⟨c, a, b⟩, i⟩ := y
  obtain ⟨ha, hb⟩ := hy
  have e2 := D.strandMult_two m c
  have e3 := D.strandMult_three m c
  have hi : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
  dsimp only at ha hb ⊢
  rcases hi i with rfl | rfl | rfl | rfl <;>
    simp (decide := true) [cableCopyPos] <;> omega

/-- A dart inside the grid of a crossing and the dart opposite to it on the next crossing of the
grid have opposite positions. -/
theorem cableCopyPos_cableEdge {y : (D.Crossing × ℕ × ℕ) × ZMod 4} (hy : D.CableValid m y.1) :
    ((D.cableEdge m y).1.1, (D.cableEdge m y).2) = D.opp (y.1.1, y.2) ∧
        D.cableCopyPos m (D.cableEdge m y) = D.strandMult m (y.1.1, y.2) - 1 - D.cableCopyPos m y ∧
        D.cableSideDepth m ((D.cableEdge m y).1, y.2) < D.cableSideDepth m y ∨
      D.cableEdge m y = D.cableExit m (y.1.1, y.2) (D.cableCopyPos m y) := by
  obtain ⟨⟨c, a, b⟩, i⟩ := y
  obtain ⟨ha, hb⟩ := hy
  have e2 := D.strandMult_two m c
  have e3 := D.strandMult_three m c
  have hi : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
  dsimp only at ha hb ⊢
  rcases hi i with rfl | rfl | rfl | rfl <;>
    simp (decide := true) only [cableEdge, ↓reduceIte] <;> split_ifs with h
  all_goals first
    | (left; refine ⟨rfl, ?_, ?_⟩ <;> simp (decide := true) [cableCopyPos, cableSideDepth] <;> omega)
    | (right; simp (decide := true) [cableCopyPos])

/-- Whatever is constant across the crossings kept in the cable and from one of them to the next
along the strands is constant on the kept darts of each component. -/
theorem eq_of_componentOf_eq_of_inCable {β : Sort*} (G : D.Dart → β)
    (hopp : ∀ d, D.InCable m d.1 → G (D.opp d) = G d)
    (hnext : ∀ d, D.InCable m d.1 → G (D.nextInCable m d) = G d) {d d' : D.Dart}
    (hd : D.InCable m d.1) (hd' : D.InCable m d'.1)
    (h : D.componentOf d = D.componentOf d') : G d' = G d := by
  have key : ∀ (n : ℕ) (x : D.Dart), D.InCable m x.1 →
      (D.InCable m (D.strandStep^[n] x).1 → G (D.strandStep^[n] x) = G x) ∧
      (D.InCable m (D.edge (D.strandStep^[n] x)).1 →
        G (D.edge (D.strandStep^[n] x)) = G x) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro x hx
    obtain ⟨t, -, hmin, hkept, e⟩ := D.nextInCable_spec m x hx
    have hG : G (D.opp (D.nextInCable m x)) = G x :=
      (hopp _ (D.inCable_nextInCable m x hx)).trans (hnext x hx)
    rcases lt_trichotomy n t with hn | rfl | hn
    · refine ⟨fun hk => ?_, fun hk => absurd hk (hmin n hn)⟩
      rcases n with _ | n
      · rfl
      · rw [Function.iterate_succ_apply', strandStep, opp_fst] at hk
        exact absurd hk (hmin n (by omega))
    · refine ⟨fun hk => ?_, fun _ => e ▸ hnext x hx⟩
      rcases n with _ | n
      · rfl
      · rw [Function.iterate_succ_apply', strandStep, opp_fst] at hk
        exact absurd hk (hmin n (by omega))
    · obtain ⟨r, rfl⟩ : ∃ r, n = r + (t + 1) := ⟨n - (t + 1), by omega⟩
      have hstep : D.strandStep^[r + (t + 1)] x = D.strandStep^[r] (D.opp (D.nextInCable m x)) := by
        rw [Function.iterate_add_apply, Function.iterate_succ_apply', e]
        rfl
      have hy : D.InCable m (D.opp (D.nextInCable m x)).1 := D.inCable_nextInCable m x hx
      obtain ⟨h1, h2⟩ := ih r (by omega) _ hy
      rw [hstep]
      exact ⟨fun hk => (h1 hk).trans hG, fun hk => (h2 hk).trans hG⟩
  have hσ : ⇑(D.oppPerm * D.edgePerm) = D.strandStep := rfl
  rcases (D.componentOf_eq_iff_sameCycle d d').1 h with hc | hc <;>
    obtain ⟨n, -, hn⟩ := hc.exists_pow_eq' <;>
    rw [Equiv.Perm.coe_pow, hσ] at hn
  · exact hn ▸ (key n d hd).1 (hn.symm ▸ hd')
  · have hn' : D.edge (D.strandStep^[n] d) = d' := by rw [hn]; exact D.edge_edge d'
    exact hn' ▸ (key n d hd).2 (hn'.symm ▸ hd')

variable (D m)

open scoped Classical in
/-- **The components of a cable.**  The cable in which the component `i` is replaced by `m i`
parallel copies has `∑ i, m i` components. -/
theorem numComponents_cable : (D.cable m).numComponentsB = ∑ i, m i := by
  obtain ⟨o⟩ := D.nonempty_orientation
  let tr : (D.cable m).Dart → (D.Crossing × ℕ × ℕ) × ZMod 4 :=
    fun x => (D.cableTriple m x.1, x.2)
  have hval : ∀ x, D.CableValid m (tr x).1 := fun x => D.cableTriple_valid m x.1
  have hedge : ∀ x, tr ((D.cable m).edge x) = D.cableEdge m (tr x) := fun x =>
    Prod.ext (D.cableTriple_cableLabel m _ _ (D.cableEdge_valid m (tr x) (hval x))) rfl
  have htr : Function.Injective tr := fun x y h =>
    Prod.ext (D.cableTriple_injective m (congrArg Prod.fst h))
      (congrArg (fun z : (D.Crossing × ℕ × ℕ) × ZMod 4 => z.2) h)
  let base : (D.cable m).Dart → D.Dart := fun x => ((tr x).1.1, (tr x).2)
  let f : (D.cable m).Dart → D.Component × ℕ := fun x =>
    (D.componentOf (base x), D.cableCopyIndex m o (base x) (D.cableCopyPos m (tr x)))
  have hflip : ∀ (d : D.Dart) (p : ℕ), p < D.strandMult m d →
      D.cableCopyIndex m o (D.opp d) (D.strandMult m d - 1 - p) = D.cableCopyIndex m o d p := by
    intro d p hp
    simp only [cableCopyIndex, o.out_opp, D.strandMult_opp]
    cases o.out d <;> simp <;> omega
  have hfopp : ∀ x, f ((D.cable m).opp x) = f x := fun x => by
    refine Prod.ext (D.componentOf_opp (base x)) ?_
    show D.cableCopyIndex m o (D.opp (base x)) (D.cableCopyPos m ((tr x).1, (tr x).2 + 2)) = _
    rw [cableCopyPos_opp (hval x)]
    exact hflip _ _ (cableCopyPos_lt (hval x))
  have hfedge : ∀ x, f ((D.cable m).edge x) = f x := fun x => by
    have hp := cableCopyPos_lt (hval x)
    rcases cableCopyPos_cableEdge (hval x) with ⟨h1, h2, -⟩ | h1
    · rw [← hedge x] at h1 h2
      have h1' : base ((D.cable m).edge x) = D.opp (base x) := h1
      simp only [f, h1', h2, D.componentOf_opp]
      exact Prod.ext rfl (hflip _ _ hp)
    · rw [← hedge x] at h1
      have hk : D.InCable m (base x).1 := (hval x).inCable
      have hb : base ((D.cable m).edge x) = D.nextInCable m (base x) := by
        show ((tr _).1.1, (tr _).2) = _
        rw [h1, cableExit, cableEntry_fst, cableEntry_snd]
      simp only [f, hb, h1, cableExit]
      change D.cableCopyPos m (tr x) < D.strandMult m (base x) at hp
      rw [cableCopyPos_cableEntry (p := D.strandMult m (base x) - 1 - D.cableCopyPos m (tr x))
        (by rw [D.strandMult_nextInCable]; simp only [base] at hp ⊢; omega)]
      obtain ⟨t, -, -, -, e⟩ := D.nextInCable_spec m (base x) hk
      refine Prod.ext ?_ ?_
      · show D.componentOf (D.nextInCable m (base x)) = _
        rw [e, componentOf_edge, componentOf_iterate_strandStep]
      · show D.cableCopyIndex m o (D.nextInCable m (base x)) _ = _
        simp only [cableCopyIndex, D.strandMult_nextInCable]
        rw [e, o.out_edge, out_iterate_strandStep]
        cases o.out (base x) <;> simp only [base] at hp ⊢ <;> simp <;> omega
  let T : Finset (Σ _ : D.Component, ℕ) :=
    (Finset.univ.filter fun i => ∃ d, D.componentOf d = i ∧ D.InCable m d.1).sigma
      fun i => Finset.range (m i)
  have hfT : ∀ x, (⟨(f x).1, (f x).2⟩ : Σ _ : D.Component, ℕ) ∈ T := fun x => by
    refine Finset.mem_sigma.2 ⟨Finset.mem_filter.2
      ⟨Finset.mem_univ _, base x, rfl, (hval x).inCable⟩, Finset.mem_range.2 ?_⟩
    have : D.cableCopyPos m (tr x) < D.strandMult m (base x) := cableCopyPos_lt (hval x)
    show D.cableCopyIndex m o (base x) _ < D.strandMult m (base x)
    unfold cableCopyIndex
    split_ifs <;> omega
  let φ : Quotient (D.cable m).componentSetoid → T :=
    Quotient.lift (fun x => ⟨⟨(f x).1, (f x).2⟩, hfT x⟩) fun x y h => by
      have := (D.cable m).eq_of_componentOf_eq f hfedge hfopp
        (((D.cable m).componentOf_eq_iff_rel x y).2 h)
      simp only [this]
  -- the dart of the cable at the index `j` on the side of a kept dart `d`
  have hentry : ∀ d, D.InCable m d.1 → ∀ j < D.strandMult m d,
      ∃ x, base x = d ∧ D.cableCopyIndex m o (base x) (D.cableCopyPos m (tr x)) = j := by
    intro d hd j hj
    have hp : (if o.out d then j else D.strandMult m d - 1 - j) < D.strandMult m d := by
      split_ifs <;> omega
    obtain ⟨x, hx⟩ := D.exists_cableTriple_eq m (D.cableEntry_valid m d _ hd hp)
    have ht : tr (x, d.2) = D.cableEntry m d (if o.out d then j else D.strandMult m d - 1 - j) :=
      Prod.ext hx (D.cableEntry_snd m d _).symm
    have hb : base (x, d.2) = d := by
      show ((D.cableTriple m x).1, d.2) = d
      rw [hx, cableEntry_fst]
    refine ⟨(x, d.2), hb, ?_⟩
    rw [hb, ht, cableCopyPos_cableEntry hp, cableCopyIndex]
    split_ifs <;> omega
  -- a dart of a grid lies on the component of the dart at the same position on the side
  have hrep : ∀ (n : ℕ) (x e : (D.cable m).Dart), D.cableSideDepth m (tr x) ≤ n →
      tr e = D.cableEntry m (base x) (D.cableCopyPos m (tr x)) →
      (D.cable m).componentOf e = (D.cable m).componentOf x := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro x e hn he
    rcases cableCopyPos_cableEdge (hval x) with ⟨h1, h2, h3⟩ | h1
    · rw [← hedge x] at h1 h2 h3
      let x' := (D.cable m).opp ((D.cable m).edge x)
      have hc : ((tr ((D.cable m).edge x)).1.1, (tr ((D.cable m).edge x)).2) =
          ((tr x).1.1, (tr x).2 + 2) := h1
      have hx2 : (tr x').2 = (tr x).2 := by
        show (tr ((D.cable m).edge x)).2 + 2 = _
        rw [(Prod.ext_iff.1 hc).2, add_assoc, show (2 + 2 : ZMod 4) = 0 from rfl, add_zero]
      have hb : base x' = base x := Prod.ext (Prod.ext_iff.1 hc).1 hx2
      have hpos : D.cableCopyPos m (tr x') = D.cableCopyPos m (tr x) := by
        show D.cableCopyPos m ((tr ((D.cable m).edge x)).1, (tr ((D.cable m).edge x)).2 + 2) = _
        rw [cableCopyPos_opp (hval _), h2, hc]
        have h4 := cableCopyPos_lt (hval x)
        have h5 := D.strandMult_opp m ((tr x).1.1, (tr x).2)
        simp only [opp] at h5
        omega
      have hlt : D.cableSideDepth m (tr x') < D.cableSideDepth m (tr x) := by
        rw [show tr x' = ((tr ((D.cable m).edge x)).1, (tr x).2) from Prod.ext rfl hx2]
        exact h3
      rw [ih _ (lt_of_lt_of_le hlt hn) x' e le_rfl (by rw [hb, hpos, he])]
      show (D.cable m).componentOf ((D.cable m).opp _) = _
      rw [componentOf_opp, componentOf_edge]
    · rw [← hedge x] at h1
      have hk : D.InCable m (base x).1 := (hval x).inCable
      have h4 := D.cableEdge_cableExit m (base x) _ hk (cableCopyPos_lt (hval x))
      rw [← h1, ← hedge, (D.cable m).edge_edge, ← he] at h4
      rw [htr h4]
  have hbij : Function.Bijective φ := by
    refine ⟨?_, ?_⟩
    · refine fun a b => Quotient.inductionOn₂ a b fun x y h => Quotient.sound ?_
      refine ((D.cable m).componentOf_eq_iff_rel x y).1 ?_
      have hf1 : (f x).1 = (f y).1 := congrArg (fun z : T => z.1.1) h
      have hf2 : (f x).2 = (f y).2 := congrArg (fun z : T => z.1.2) h
      let G : D.Dart → Prop := fun d => ∀ z, base z = d → (f z).2 = (f x).2 →
        (D.cable m).componentOf z = (D.cable m).componentOf x
      have hopp' : ∀ d, G d → G (D.opp d) := fun d hG z hz hz2 => by
        rw [← (D.cable m).componentOf_opp z]
        refine hG _ ?_ ((congrArg Prod.snd (hfopp z)).trans hz2)
        show D.opp (base z) = d
        rw [hz, opp_opp]
      have hnext' : ∀ d, D.InCable m d.1 → G d → G (D.nextInCable m d) := fun d hd hG z hz hz2 => by
        have hp := cableCopyPos_lt (hval z)
        have hk := D.inCable_nextInCable m d hd
        obtain ⟨e, he⟩ : ∃ e, tr e = D.cableEntry m (base z) (D.cableCopyPos m (tr z)) := by
          obtain ⟨e, he⟩ := D.exists_cableTriple_eq m
            (D.cableEntry_valid m (base z) _ (hval z).inCable hp)
          exact ⟨(e, (base z).2), Prod.ext he (D.cableEntry_snd m (base z) _).symm⟩
        have hez := hrep _ z e le_rfl he
        have hbe : base e = base z := by
          show ((tr e).1.1, (tr e).2) = _
          rw [he, cableEntry_fst, cableEntry_snd]
        have hee : tr ((D.cable m).edge e) = D.cableExit m (base z) (D.cableCopyPos m (tr z)) := by
          rw [hedge, he, cableEdge_cableEntry _ _ _ _ (hval z).inCable hp]
        have hbb : base ((D.cable m).edge e) = d := by
          show ((tr _).1.1, (tr _).2) = d
          rw [hee, cableExit, cableEntry_fst, cableEntry_snd, hz, D.nextInCable_nextInCable m d hd]
        have hfe : (f ((D.cable m).edge e)).2 = (f x).2 := by
          rw [congrArg Prod.snd (hfedge e)]
          show D.cableCopyIndex m o (base e) (D.cableCopyPos m (tr e)) = _
          rw [hbe, he, cableCopyPos_cableEntry hp]
          exact hz2
        rw [← hez, ← (D.cable m).componentOf_edge e]
        exact hG _ hbb hfe
      have hGx : G (base x) := fun z hz hz2 => by
        have hpz := cableCopyPos_lt (hval z)
        have hpx := cableCopyPos_lt (hval x)
        have hpos : D.cableCopyPos m (tr z) = D.cableCopyPos m (tr x) := by
          change D.cableCopyPos m (tr z) < D.strandMult m (base z) at hpz
          change D.cableCopyPos m (tr x) < D.strandMult m (base x) at hpx
          simp only [f, cableCopyIndex, hz] at hz2
          rw [hz] at hpz
          split_ifs at hz2 <;> omega
        obtain ⟨e, he⟩ := D.exists_cableTriple_eq m
          (D.cableEntry_valid m (base x) _ (hval x).inCable hpx)
        have he' : tr (e, (base x).2) = D.cableEntry m (base x) (D.cableCopyPos m (tr x)) :=
          Prod.ext he (D.cableEntry_snd m (base x) _).symm
        exact (hrep _ z _ le_rfl (by rw [hz, hpos, he'])).symm.trans (hrep _ x _ le_rfl he')
      have hGy : G (base y) := by
        rw [eq_of_componentOf_eq_of_inCable G (fun d _ => propext ⟨fun h => by
              simpa only [opp_opp] using hopp' _ h, hopp' d⟩)
          (fun d hd => propext ⟨fun h => by
              simpa only [D.nextInCable_nextInCable m d hd] using
                hnext' _ (D.inCable_nextInCable m d hd) h, hnext' d hd⟩)
          (hval x).inCable (hval y).inCable hf1]
        exact hGx
      exact (hGy y rfl hf2.symm).symm
    · rintro ⟨⟨i, j⟩, hij⟩
      obtain ⟨hi, hj⟩ := Finset.mem_sigma.1 hij
      obtain ⟨-, d, rfl, hd⟩ := Finset.mem_filter.1 hi
      obtain ⟨x, hx1, hx2⟩ := hentry d hd j (Finset.mem_range.1 hj)
      refine ⟨Quotient.mk _ x, Subtype.ext ?_⟩
      show (⟨(f x).1, (f x).2⟩ : Σ _ : D.Component, ℕ) = ⟨_, j⟩
      simp only [f]
      rw [hx2, hx1]
  have hq : Fintype.card (Quotient (D.cable m).componentSetoid) = T.card :=
    (Fintype.card_of_bijective hbij).trans (Fintype.card_coe T)
  have hl : (D.cable m).loops =
      ∑ i ∈ Finset.univ.filter (fun i => ¬∃ d, D.componentOf d = i ∧ D.InCable m d.1), m i := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => if_congr ?_ rfl rfl
    simp
  rw [← (D.cable m).card_component]
  show Fintype.card (Quotient (D.cable m).componentSetoid ⊕ Fin (D.cable m).loops) = _
  rw [Fintype.card_sum, Fintype.card_fin, hq, hl, Finset.card_sigma]
  simp only [Finset.card_range]
  exact Finset.sum_filter_add_sum_filter_not _ _ _

end PD

end Diagram
