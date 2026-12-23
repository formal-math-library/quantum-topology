/-
Forms of the bent words of diagrams, level by level from the bottom.
-/
import Canon.FiniteTypeFoundations.FiniteType.Proofs.DeltaClasses.DeltaBend
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.DeltaCuts

/-!
# Forms of diagrams

The levels of a diagram below a cut, on nested cups for its bottom line, have a form whose names
are points: two points bear one name when strands below the cut join them.  At the top cut the
names are the components, and the form of a diagram lists the components at the two boundary
lines, the circles and the weights of the crossings.

## Main results

* `FiniteTypeFoundations.QTangleDecomposition.exists_hasForm`.
-/

open Kontsevich Diagram TangleB
open Autonomous.WordCat (Slab IsPath Gen)

noncomputable section

namespace FiniteTypeFoundations

theorem map_range_add {α : Type*} (f : ℕ → α) (i b : ℕ) :
    (List.range (i + b)).map f = (List.range i).map f ++ (List.range b).map fun q => f (i + q) := by
  simp [List.range_add, List.map_map, Function.comp_def]

theorem map_range_two {α : Type*} (f : ℕ → α) (i b : ℕ) :
    (List.range (i + 2 + b)).map f =
      (List.range i).map f ++ f i :: f (i + 1) :: (List.range b).map fun q => f (i + 2 + q) := by
  rw [map_range_add, map_range_add]
  simp [List.range_succ]

namespace DeltaTangle

theorem bendEnds_map {κ ι : Type*} (g : κ → ι) (ns : List (κ × Bool)) :
    bendEnds (ns.map (Prod.map g id)) = (bendEnds ns).map (Prod.map g id) := by
  simp [bendEnds, List.map_reverse]

end DeltaTangle

namespace QTangleDecomposition

open DeltaTangle (HasForm formNames bendEnds dirWeight)

variable {X : Type} (D : QTangleDecomposition X)

/-- The named ends at a cut and at the bent bottom line. -/
def levelEnds {κ : Type*} (r : ℕ × ℕ → κ) (j : ℕ) : List (κ × Bool) :=
  D.cutEnds r j ++ bendEnds (D.cutEnds r D.levels.length)

/-- The levels below a cut, on nested cups for the bottom line. -/
def levelTangle (j : ℕ) : DeltaTangle :=
  DeltaTangle.push ((D.slabsBelow j).map (Slab.addRight (bendSigns (D.cutSigns D.levels.length))))
    (DeltaTangle.mk (nestSlabs (D.cutSigns D.levels.length)) (isPath_nestSlabs _))

theorem map_levelEnds {κ ι : Type*} (r : ℕ × ℕ → κ) (g : κ → ι) (j : ℕ) :
    (D.levelEnds r j).map (Prod.map g id) = D.levelEnds (g ∘ r) j := by
  rw [levelEnds, List.map_append, ← DeltaTangle.bendEnds_map, map_cutEnds, map_cutEnds, levelEnds]

theorem top_levelTangle {j : ℕ} (hj : j ≤ D.levels.length) :
    (D.levelTangle j).top = D.cutSigns j ++ bendSigns (D.cutSigns D.levels.length) :=
  DeltaTangle.top_push ((D.isPath_slabsBelow hj).addRight _)

theorem levelTangle_eq {j : ℕ} (hj : j < D.levels.length) :
    D.levelTangle j = DeltaTangle.push
      ((levelSlab D.levels[j]).toList.map
        (Slab.addRight (bendSigns (D.cutSigns D.levels.length)))) (D.levelTangle (j + 1)) := by
  rw [levelTangle, levelTangle, D.slabsBelow_eq hj, List.map_append]
  have h := isPath_levelSlab D.levels[j]
  rw [← D.cutSigns_bottom hj, ← D.cutSigns_top hj] at h
  exact (DeltaTangle.push_push ((D.isPath_slabsBelow (j := j + 1) hj).addRight _)
    (h.addRight _)).symm

/-- A level with one slab puts it, between more strands, on the levels below. -/
theorem levelTangle_slab {j : ℕ} (hj : j < D.levels.length) {S : Slab RibbonCat.sig}
    (e : levelSlab D.levels[j] = some S) :
    D.levelTangle j = DeltaTangle.push
        [⟨S.left, S.gen, S.right ++ bendSigns (D.cutSigns D.levels.length)⟩]
        (D.levelTangle (j + 1)) ∧
      (D.levelTangle (j + 1)).top =
        S.left ++ (S.gen.dom ++ (S.right ++ bendSigns (D.cutSigns D.levels.length))) := by
  have h := isPath_levelSlab D.levels[j]
  rw [e] at h
  refine ⟨by rw [D.levelTangle_eq hj, e]; rfl, ?_⟩
  rw [D.top_levelTangle hj, D.cutSigns_bottom hj, show boundarySigns D.levels[j].bottom = _ from h.1]
  simp [Slab.src, List.append_assoc]

/-- The first end of a minimum. -/
def cupFirst : Level.Shape → ℕ
  | .cup _ i => i
  | _ => 0

open Classical in
/-- The names one cut higher: carried through the level, changed by `g`, and a new one at a
minimum. -/
def stepNames (l : Level.Shape) (j : ℕ) (g : ℕ × ℕ → ℕ × ℕ) (rep : ℕ × ℕ → ℕ × ℕ)
    (s : ℕ × ℕ) : ℕ × ℕ :=
  if s.1 = j then (if l.IsCupEnd s.2 then (j, cupFirst l) else g (rep (j + 1, l.thru s.2)))
  else g (rep s)

theorem cutEnds_stepNames_of_ne {l : Level.Shape} {j k : ℕ} (h : k ≠ j)
    (g rep : ℕ × ℕ → ℕ × ℕ) :
    D.cutEnds (stepNames l j g rep) k = (D.cutEnds rep k).map (Prod.map g id) := by
  rw [map_cutEnds]
  exact List.map_congr_left fun p _ => by simp [stepNames, h]

/-- The names of the points on and below the cut `j`: `rep` is a name, joined along the strands
below, and `Λ` is the weight of the crossings below. -/
structure IsNaming (j : ℕ) (rep : ℕ × ℕ → ℕ × ℕ) (C : List (ℕ × ℕ))
    (Λ : ((ℕ × ℕ) → (ℕ × ℕ) → ℤ) → ℤ) : Prop where
  /-- The levels below have the form of the names. -/
  form : HasForm (D.levelTangle j) (D.levelEnds rep j) C Λ
  /-- A name is a point below that bears itself. -/
  fixed : ∀ a ∈ formNames (D.levelEnds rep j) C,
    rep a = a ∧ a ∈ QTangle.points D.top D.levels ∧ j ≤ a.1
  /-- A point below bears a name. -/
  mem : ∀ s ∈ QTangle.points D.top D.levels, j ≤ s.1 → rep s ∈ formNames (D.levelEnds rep j) C
  /-- A point is on the component of its name. -/
  comp : ∀ s ∈ QTangle.points D.top D.levels, j ≤ s.1 → D.compAt (rep s) = D.compAt s
  /-- The names are kept along the strands below. -/
  joins : ∀ (k : ℕ) (hk : k < D.levels.length), j ≤ k → ∀ e : Bool × ℕ,
    e.2 < simpleEnds D.levels[k].shape.row e.1 →
      rep (QTangle.exitPoint k (simpleThrough D.levels[k].shape.row e)) =
        rep (QTangle.exitPoint k e)
  /-- The form is the weight of the crossings below. -/
  weight : ∀ H : Option X → Option X → ℤ, (∀ a b, H a b = H b a) →
    Λ (fun a b => H (D.compAt a) (D.compAt b)) = D.weightBelow H j

/-- At the bottom line every point is its own name. -/
theorem exists_naming_bottom : ∃ rep C Λ, D.IsNaming D.levels.length rep C Λ := by
  let L := D.levels.length
  have hn : ((D.cutEnds id L).map Prod.fst).Nodup := by
    simp [cutEnds, List.map_map, Function.comp_def]
    exact List.nodup_range.map fun p q e => by simpa using e
  refine ⟨id, [], fun _ => 0, ?_, ?_, ?_, fun _ _ _ => rfl, fun k hk hk' => by omega, ?_⟩
  · have h := DeltaTangle.hasForm_nested _ hn
    have e : D.levelTangle L = DeltaTangle.mk (nestSlabs ((D.cutEnds id L).map Prod.snd))
        (isPath_nestSlabs _) := by
      rw [levelTangle, slabsBelow_length, List.map_nil, DeltaTangle.push_nil]
      simp only [map_snd_cutEnds]
      rfl
    rw [e]
    exact h
  · intro a ha
    simp [formNames, levelEnds, cutEnds, bendEnds, List.map_reverse] at ha
    obtain ⟨p, hp, rfl⟩ := ha
    exact ⟨rfl, QTangle.mem_points.2 ⟨le_rfl, by simpa using hp⟩, le_rfl⟩
  · rintro ⟨k, p⟩ hs hk
    obtain rfl : k = L := le_antisymm (QTangle.mem_points.1 hs).1 hk
    simp [formNames, levelEnds, cutEnds, bendEnds, List.map_reverse]
    exact ⟨by simpa [L] using (QTangle.mem_points.1 hs).2, rfl⟩
  · intro H _
    exact (Finset.sum_eq_zero fun k _ => by simp [k.2]).symm

section Step

variable {D} {j : ℕ} (hj : j < D.levels.length) {rep : ℕ × ℕ → ℕ × ℕ} {C : List (ℕ × ℕ)}
  {Λ : ((ℕ × ℕ) → (ℕ × ℕ) → ℤ) → ℤ}

include hj

/-- The new ends that go through a level. -/
theorem stepNames_end {p : ℕ} (hp : p < D.levels[j].shape.above.length)
    (hne : ¬D.levels[j].shape.IsCupEnd p) (g : ℕ × ℕ → ℕ × ℕ) :
    (stepNames D.levels[j].shape j g rep (j, p), !D.isUp (j, p)) =
      Prod.map g id (rep (j + 1, D.levels[j].shape.thru p),
        !D.isUp (j + 1, D.levels[j].shape.thru p)) := by
  simp [stepNames, hne, isUp_thru hj hp hne]

/-- One step of the naming. -/
theorem IsNaming.step (h : D.IsNaming (j + 1) rep C Λ) {g : ℕ × ℕ → ℕ × ℕ}
    {C' : List (ℕ × ℕ)} {Λ' : ((ℕ × ℕ) → (ℕ × ℕ) → ℤ) → ℤ}
    (hgc : ∀ a, D.compAt (g a) = D.compAt a)
    (hg : ∀ a ∈ formNames (D.levelEnds rep (j + 1)) C,
      g a ∈ formNames (D.levelEnds rep (j + 1)) C ∧ g (g a) = g a)
    (hcap : ∀ q < D.levels[j].shape.below.length, D.levels[j].shape.IsCapEnd q →
      ∀ e, simpleThrough D.levels[j].shape.row (false, q) = e →
        e.1 = false ∧ g (rep (j + 1, e.2)) = g (rep (j + 1, q)))
    (hform : HasForm (D.levelTangle j)
      (D.levelEnds (stepNames D.levels[j].shape j g rep) j) C' Λ')
    (hnames : ∀ a, a ∈ formNames (D.levelEnds (stepNames D.levels[j].shape j g rep) j) C' ↔
      (∃ b ∈ formNames (D.levelEnds rep (j + 1)) C, g b = a) ∨
        (D.levels[j].shape.IsCupEnd (cupFirst D.levels[j].shape) ∧
          a = (j, cupFirst D.levels[j].shape)))
    (hweight : ∀ H : Option X → Option X → ℤ, (∀ a b, H a b = H b a) →
      Λ' (fun a b => H (D.compAt a) (D.compAt b)) =
        Λ (fun a b => H (D.compAt a) (D.compAt b)) +
          D.crossingWeight H j D.levels[j].shape) :
    D.IsNaming j (stepNames D.levels[j].shape j g rep) C' Λ' := by
  let l := D.levels[j].shape
  have hlow : ∀ q < l.below.length,
      rep (j + 1, q) ∈ formNames (D.levelEnds rep (j + 1)) C := fun q hq =>
    h.mem _ ((mem_cut_below hj).2 hq) le_rfl
  refine ⟨hform, fun a ha => ?_, fun s hs hk => ?_, fun s hs hk => ?_, ?_, fun H hH => ?_⟩
  · rcases (hnames a).1 ha with ⟨b, hb, rfl⟩ | ⟨hc, rfl⟩
    · obtain ⟨h1, h2, h3⟩ := h.fixed _ (hg b hb).1
      refine ⟨?_, h2, by omega⟩
      rw [stepNames, if_neg (by omega), h1, (hg b hb).2]
    · refine ⟨by simp [stepNames, hc], (mem_cut_above hj).2 ?_, le_rfl⟩
      revert hc
      induction hsh : D.levels[j].shape using Level.Shape.kind_cases with
      | @cup t i hi =>
        intro _
        have := (Level.Shape.width_cup t i hi).1
        simp [cupFirst]
        omega
      | crossing | cap | move => simp [Level.Shape.IsCupEnd]
  · obtain ⟨k, p⟩ := s
    rw [hnames]
    rcases eq_or_lt_of_le (show j ≤ k from hk) with rfl | hlt
    · have hp := (mem_cut_above hj).1 hs
      by_cases hc : l.IsCupEnd p
      · refine Or.inr ⟨?_, by simp [stepNames, l] at hc ⊢; simp [hc]⟩
        revert hc
        simp only [l]
        induction D.levels[j].shape using Level.Shape.kind_cases <;>
          simp [Level.Shape.IsCupEnd, cupFirst]
      · exact Or.inl ⟨_, hlow _ (Level.Shape.simpleThrough_row hp hc).2.1,
          by simp [stepNames, l] at hc ⊢; simp [hc]⟩
    · exact Or.inl ⟨_, h.mem _ hs hlt, by simp [stepNames, hlt.ne']⟩
  · obtain ⟨k, p⟩ := s
    rcases eq_or_lt_of_le (show j ≤ k from hk) with rfl | hlt
    · have hp := (mem_cut_above hj).1 hs
      rw [stepNames, if_pos rfl]
      split_ifs with hc
      · revert hc hp
        have hcomp := fun e he => D.compAt_exitPoint hj (e := e) he
        revert hcomp
        induction hsh : D.levels[j].shape using Level.Shape.kind_cases with
        | @cup t i hi =>
          rintro hcomp hp (rfl | rfl)
          · rfl
          · have h2 := hcomp (true, i + 1) (by rw [Level.Shape.simpleEnds_row.1]; exact hp)
            rw [(Level.Shape.simpleThrough_row_cup t i).2] at h2
            exact h2
        | crossing | cap | move => simp [Level.Shape.IsCupEnd]
      · rw [hgc, h.comp _ ((mem_cut_below hj).2
          (Level.Shape.simpleThrough_row hp hc).2.1) le_rfl, compAt_thru hj hp hc]
    · rw [stepNames, if_neg hlt.ne', hgc, h.comp _ hs hlt]
  · intro k hk hjk e he
    rcases eq_or_lt_of_le hjk with rfl | hlt
    · -- the strands of the level itself
      have main : ∀ p < l.above.length, ¬l.IsCupEnd p →
          stepNames l j g rep (j + 1, l.thru p) = stepNames l j g rep (j, p) := fun p _ hc => by
        simp [stepNames, hc]
      obtain ⟨_ | _, p⟩ := e
      · rw [Level.Shape.simpleEnds_row.2] at he
        by_cases hc : l.IsCapEnd p
        · obtain ⟨q, hq⟩ : ∃ q, simpleThrough l.row (false, p) = q := ⟨_, rfl⟩
          obtain ⟨h1, h2⟩ := hcap p he hc q hq
          rw [hq]
          obtain ⟨_, q⟩ := q
          subst h1
          simpa [QTangle.exitPoint, stepNames] using h2
        · obtain ⟨q, hq, hcq, rfl⟩ := Level.Shape.exists_thru_eq he hc
          have e1 := (Level.Shape.simpleThrough_row hq hcq).1
          have e2 := simpleThrough_simpleThrough_of_lt (s := l.row) (x := (true, q))
            (by rw [Level.Shape.simpleEnds_row.1]; exact hq)
          rw [e1] at e2
          rw [e2]
          exact (main q hq hcq).symm
      · rw [Level.Shape.simpleEnds_row.1] at he
        by_cases hc : l.IsCupEnd p
        · revert hc he
          simp only [l]
          induction D.levels[j].shape using Level.Shape.kind_cases with
          | @cup t i hi =>
            intro he hc
            have hi' : (Level.Shape.cup t i (hi := hi)).IsCupEnd i := Or.inl rfl
            have hi1 : (Level.Shape.cup t i (hi := hi)).IsCupEnd (i + 1) := Or.inr rfl
            rcases hc with rfl | rfl
            · rw [(Level.Shape.simpleThrough_row_cup t p).1]
              simp [QTangle.exitPoint, stepNames, hi', hi1]
            · rw [(Level.Shape.simpleThrough_row_cup t i).2]
              simp [QTangle.exitPoint, stepNames, hi', hi1]
          | crossing | cap | move => simp [Level.Shape.IsCupEnd]
        · rw [(Level.Shape.simpleThrough_row he hc).1]
          exact main p he hc
    · have hne : ∀ e : Bool × ℕ, (QTangle.exitPoint k e).1 ≠ j := fun e => by
        simp only [QTangle.exitPoint]
        split_ifs <;> omega
      rw [stepNames, if_neg (hne _), stepNames, if_neg (hne _), h.joins k hk hlt e he]
  · rw [hweight H hH, h.weight H hH, D.weightBelow_succ H hj]

/-- The naming one level higher. -/
theorem IsNaming.exists_step (h : D.IsNaming (j + 1) rep C Λ) :
    ∃ rep' C' Λ', D.IsNaming j rep' C' Λ' := by
  classical
  have hb := cutEnds_below hj rep
  have hR : ∀ g, D.cutEnds (stepNames D.levels[j].shape j g rep) D.levels.length =
      (D.cutEnds rep D.levels.length).map (Prod.map g id) := fun g =>
    D.cutEnds_stepNames_of_ne (by omega) g rep
  obtain ⟨htop, hbot, -, hdcap, hdcup⟩ :=
    Level.Shape.dirs_of_orientedRow D.levels[j].oriented
  have hsig : (boundarySigns D.levels[j].top).length = D.levels[j].shape.above.length := by
    rw [boundarySigns, List.length_map, htop]
  have hsig' : (boundarySigns D.levels[j].bottom).length = D.levels[j].shape.below.length := by
    rw [boundarySigns, List.length_map, hbot]
  induction hsh : D.levels[j].shape using Level.Shape.kind_cases with
  | @move rev t i A B Cw hi =>
    obtain ⟨e1, e2⟩ := Level.Shape.width_move rev t i A B Cw hi
    have hends : D.levelEnds (stepNames D.levels[j].shape j id rep) j =
        D.levelEnds rep (j + 1) := by
      rw [levelEnds, levelEnds, cutEnds_above hj, hb, hR]
      simp only [Prod.map_id, List.map_id]
      congr 1
      rw [show D.levels[j].shape.above.length = D.levels[j].shape.below.length by
        rw [hsh]; omega]
      refine List.map_congr_left fun p hp => ?_
      have hp' : p < D.levels[j].shape.above.length := by
        have := List.mem_range.1 hp
        rw [hsh] at this ⊢
        omega
      rw [stepNames_end hj hp' (by rw [hsh]; exact id)]
      simp [hsh, Level.Shape.thru]
    have hT : D.levelTangle j = D.levelTangle (j + 1) := by
      rw [D.levelTangle_eq hj, show levelSlab D.levels[j] = none by simp [levelSlab, hsh]]
      exact DeltaTangle.push_nil _
    refine ⟨_, C, Λ, h.step hj (g := id) (fun _ => rfl) (fun a ha => ⟨ha, rfl⟩)
      (fun q _ hq => by simp [hsh, Level.Shape.IsCapEnd] at hq)
      (by rw [hT, hends]; exact h.form)
      (fun a => by rw [hends]; simp [hsh, Level.Shape.IsCupEnd])
      fun H hH => by simp [crossingWeight, hsh]⟩
  | @crossing pos t i hi =>
    obtain ⟨e1, e2⟩ := Level.Shape.width_crossing pos t i hi
    have hi' : i < t.length := hi
    obtain ⟨b, hbl⟩ : ∃ b, t.length + 1 = i + 2 + b := ⟨t.length - 1 - i, by omega⟩
    have ha' : D.levels[j].shape.above.length = i + 2 + b := by rw [hsh]; omega
    have hb' : D.levels[j].shape.below.length = i + 2 + b := by rw [hsh]; omega
    let f : ℕ → (ℕ × ℕ) × Bool := fun p => (rep (j + 1, p), !D.isUp (j + 1, p))
    let pre := (List.range i).map f
    let post := ((List.range b).map fun q => f (i + 2 + q)) ++
      bendEnds (D.cutEnds rep D.levels.length)
    have hold : D.levelEnds rep (j + 1) = pre ++ f i :: f (i + 1) :: post := by
      rw [levelEnds, hb, hb', map_range_two]
      simp [pre, post, f, List.append_assoc]
    have hf : ∀ p < i + 2 + b, (stepNames D.levels[j].shape j id rep (j, p), !D.isUp (j, p)) =
        f (D.levels[j].shape.thru p) := fun p hp => by
      rw [stepNames_end hj (ha' ▸ hp) (by rw [hsh]; exact id), Prod.map_id, id]
    have hnew : D.levelEnds (stepNames D.levels[j].shape j id rep) j =
        pre ++ f (i + 1) :: f i :: post := by
      have h1 : ((List.range i).map fun p =>
          (stepNames D.levels[j].shape j id rep (j, p), !D.isUp (j, p))) = pre :=
        List.map_congr_left fun p hp => by
          have := List.mem_range.1 hp
          rw [hf p (by omega), hsh, Level.Shape.thru, if_neg (by omega), if_neg (by omega)]
      have h2 : ((List.range b).map fun q => (stepNames D.levels[j].shape j id rep (j, i + 2 + q),
          !D.isUp (j, i + 2 + q))) = (List.range b).map fun q => f (i + 2 + q) :=
        List.map_congr_left fun q hq => by
          have := List.mem_range.1 hq
          rw [hf (i + 2 + q) (by omega), hsh, Level.Shape.thru, if_neg (by omega),
            if_neg (by omega)]
      rw [levelEnds, cutEnds_above hj, hR, ha', map_range_two, hf i (by omega),
        hf (i + 1) (by omega), h1, h2]
      simp [pre, post, hsh, Level.Shape.thru, List.append_assoc]
    obtain ⟨S, hS, hSl, s, s', hSg⟩ : ∃ S, levelSlab D.levels[j] = some S ∧ S.left.length = i ∧
        ∃ s s', S.gen = .box (pos, s, s') := by
      refine ⟨⟨(boundarySigns D.levels[j].top).take i,
        .box (pos, (boundarySigns D.levels[j].bottom).getD i true,
          (boundarySigns D.levels[j].bottom).getD (i + 1) true),
        (boundarySigns D.levels[j].top).drop (i + 2)⟩,
        by simp [levelSlab, hsh, boundarySigns], ?_, _, _, rfl⟩
      rw [List.length_take, hsig]
      omega
    obtain ⟨hT, htopS⟩ := D.levelTangle_slab hj hS
    rw [hSg] at hT htopS
    have hTc : D.levelTangle j = DeltaTangle.cross i pos (D.levelTangle (j + 1)) := by
      rw [hT, DeltaTangle.cross_eq (by simpa [Gen.dom] using htopS) hSl]
    have hform := h.form.cross (i := i) (by rw [hold]; simp [pre]) pos
    have hpre : pre.length = i := by simp [pre]
    have hswap : ∀ u v : (ℕ × ℕ) × Bool,
        swapAt i (pre ++ u :: v :: post) = pre ++ v :: u :: post := fun u v => by
      rw [← hpre]
      exact swapAt_append ..
    have hsign : ∀ (H : (ℕ × ℕ) → (ℕ × ℕ) → ℤ) (u v : (ℕ × ℕ) × Bool),
        signAt (dirWeight H) i pos (pre ++ u :: v :: post) =
          (if pos then 1 else -1) * dirWeight H u v := fun H u v => by
      rw [← hpre]
      exact signAt_append ..
    rw [hold, hswap, ← hTc, ← hnew] at hform
    refine ⟨_, C, _, h.step hj (g := id) (fun _ => rfl) (fun a ha => ⟨ha, rfl⟩)
      (fun q _ hq => by simp [hsh, Level.Shape.IsCapEnd] at hq) hform (fun a => ?_) fun H hH => ?_⟩
    · rw [hnew, hold]
      simp [hsh, Level.Shape.IsCupEnd, formNames]
      tauto
    · have c0 : D.compAt (rep (j + 1, i)) = D.compAt (j, i + 1) := by
        rw [h.comp _ ((mem_cut_below hj).2 (by omega)) le_rfl]
        have := compAt_thru hj (p := i + 1) (by omega) (by rw [hsh]; exact id)
        simpa [hsh, Level.Shape.thru] using this
      have c1 : D.compAt (rep (j + 1, i + 1)) = D.compAt (j, i) := by
        rw [h.comp _ ((mem_cut_below hj).2 (by omega)) le_rfl]
        have := compAt_thru hj (p := i) (by omega) (by rw [hsh]; exact id)
        simpa [hsh, Level.Shape.thru] using this
      have u0 : D.isUp (j + 1, i) = D.isUp (j, i + 1) := by
        have := isUp_thru hj (p := i + 1) (by omega) (by rw [hsh]; exact id)
        simpa [hsh, Level.Shape.thru] using this
      have u1 : D.isUp (j + 1, i + 1) = D.isUp (j, i) := by
        have := isUp_thru hj (p := i) (by omega) (by rw [hsh]; exact id)
        simpa [hsh, Level.Shape.thru] using this
      rw [hsign]
      simp [f, crossingWeight, hsh, dirWeight, c0, c1, u0, u1]
  | @cup t i hi =>
    obtain ⟨e1, e2⟩ := Level.Shape.width_cup t i hi
    have hi' : i < t.length := hi
    obtain ⟨b, hbl⟩ : ∃ b, t.length + 1 = i + 2 + b := ⟨t.length - 1 - i, by omega⟩
    have ha' : D.levels[j].shape.above.length = i + 2 + b := by rw [hsh]; omega
    have hb' : D.levels[j].shape.below.length = i + b := by rw [hsh]; omega
    let f : ℕ → (ℕ × ℕ) × Bool := fun p => (rep (j + 1, p), !D.isUp (j + 1, p))
    let pre := (List.range i).map f
    let post := ((List.range b).map fun q => f (i + q)) ++
      bendEnds (D.cutEnds rep D.levels.length)
    have hold : D.levelEnds rep (j + 1) = pre ++ post := by
      rw [levelEnds, hb, hb', map_range_add]
      simp [pre, post, f, List.append_assoc]
    have hf : ∀ p < i + 2 + b, p ≠ i → p ≠ i + 1 →
        (stepNames D.levels[j].shape j id rep (j, p), !D.isUp (j, p)) =
          f (D.levels[j].shape.thru p) := fun p hp h0 h1 => by
      rw [stepNames_end hj (ha' ▸ hp) (by rw [hsh]; exact fun h => h.elim h0 h1), Prod.map_id, id]
    have hdir : D.isUp (j, i + 1) = !D.isUp (j, i) := by
      simp only [QTangleDecomposition.isUp, QTangle.isUp, QTangle.getD_dirs_top D.joins hj]
      exact hdcup t i hi hsh
    have hnew : D.levelEnds (stepNames D.levels[j].shape j id rep) j =
        pre ++ ((j, i), !D.isUp (j, i)) :: ((j, i), !!D.isUp (j, i)) :: post := by
      have h1 : ((List.range i).map fun p =>
          (stepNames D.levels[j].shape j id rep (j, p), !D.isUp (j, p))) = pre :=
        List.map_congr_left fun p hp => by
          have := List.mem_range.1 hp
          rw [hf p (by omega) (by omega) (by omega), hsh, Level.Shape.thru, if_pos (by omega)]
      have h2 : ((List.range b).map fun q => (stepNames D.levels[j].shape j id rep (j, i + 2 + q),
          !D.isUp (j, i + 2 + q))) = (List.range b).map fun q => f (i + q) :=
        List.map_congr_left fun q hq => by
          have := List.mem_range.1 hq
          rw [hf (i + 2 + q) (by omega) (by omega) (by omega), hsh, Level.Shape.thru,
            if_neg (by omega), show i + 2 + q - 2 = i + q by omega]
      rw [levelEnds, cutEnds_above hj, hR, ha', map_range_two, h1, h2]
      simp [pre, post, stepNames, hsh, Level.Shape.IsCupEnd, cupFirst, hdir, List.append_assoc]
    have hup : (boundarySigns D.levels[j].top).getD i true = !D.isUp (j, i) := by
      rw [boundarySigns, show (true : Bool) = !false from rfl, List.getD_map]
      simp [QTangleDecomposition.isUp, QTangle.isUp, -List.getD_eq_getElem?_getD,
        QTangle.getD_dirs_top D.joins hj]
    obtain ⟨S, hS, hSl, hSg⟩ : ∃ S, levelSlab D.levels[j] = some S ∧ S.left.length = i ∧
        S.gen = .cup (!D.isUp (j, i)) := by
      rw [← hup]
      have hlen := hbot.trans hb'
      simp [levelSlab, hsh, boundarySigns]
      omega
    obtain ⟨hT, htopS⟩ := D.levelTangle_slab hj hS
    rw [hSg] at hT htopS
    have hTc : D.levelTangle j =
        DeltaTangle.cup i (!D.isUp (j, i)) (D.levelTangle (j + 1)) := by
      rw [hT, DeltaTangle.cup_eq (by simpa [Gen.dom] using htopS) hSl]
    have hfresh : (j, i) ∉ formNames (D.levelEnds rep (j + 1)) C := fun hm => by
      have := (h.fixed _ hm).2.2
      omega
    have hform := h.form.cup (l := pre) (r := post) hold (a := (j, i)) hfresh (!D.isUp (j, i))
    rw [show pre.length = i by simp [pre], ← hTc, ← hnew] at hform
    refine ⟨_, C, Λ, h.step hj (g := id) (fun _ => rfl) (fun a ha => ⟨ha, rfl⟩)
      (fun q _ hq => by simp [hsh, Level.Shape.IsCapEnd] at hq) hform (fun a => ?_)
      fun H hH => by simp [crossingWeight, hsh]⟩
    rw [hnew, hold]
    simp [hsh, Level.Shape.IsCupEnd, cupFirst, formNames]
    tauto
  | @cap t i hi =>
    obtain ⟨e1, e2⟩ := Level.Shape.width_cap t i hi
    have hi' : i < t.length := hi
    obtain ⟨b, hbl⟩ : ∃ b, t.length + 1 = i + 2 + b := ⟨t.length - 1 - i, by omega⟩
    have ha' : D.levels[j].shape.above.length = i + b := by rw [hsh]; omega
    have hb' : D.levels[j].shape.below.length = i + 2 + b := by rw [hsh]; omega
    let f : ℕ → (ℕ × ℕ) × Bool := fun p => (rep (j + 1, p), !D.isUp (j + 1, p))
    let pre := (List.range i).map f
    let post := ((List.range b).map fun q => f (i + 2 + q)) ++
      bendEnds (D.cutEnds rep D.levels.length)
    have hdir : D.isUp (j + 1, i + 1) = !D.isUp (j + 1, i) := by
      simp only [QTangleDecomposition.isUp, QTangle.isUp, QTangle.getD_dirs_bottom hj]
      exact hdcap t i hi hsh
    let a0 := rep (j + 1, i)
    let b0 := rep (j + 1, i + 1)
    let e0 := !D.isUp (j + 1, i)
    have hold : D.levelEnds rep (j + 1) = pre ++ (a0, e0) :: (b0, !e0) :: post := by
      rw [levelEnds, hb, hb', map_range_two]
      simp [pre, post, f, a0, b0, e0, hdir, List.append_assoc]
    have hnew : ∀ g, D.levelEnds (stepNames D.levels[j].shape j g rep) j =
        (pre ++ post).map (Prod.map g id) := fun g => by
      have hf : ∀ p < i + b, (stepNames D.levels[j].shape j g rep (j, p), !D.isUp (j, p)) =
          Prod.map g id (f (D.levels[j].shape.thru p)) := fun p hp =>
        stepNames_end hj (ha' ▸ hp) (by rw [hsh]; exact id) g
      have h1 : ((List.range i).map fun p =>
          (stepNames D.levels[j].shape j g rep (j, p), !D.isUp (j, p))) =
          (List.range i).map fun p => Prod.map g id (f p) :=
        List.map_congr_left fun p hp => by
          have := List.mem_range.1 hp
          rw [hf p (by omega), hsh, Level.Shape.thru, if_pos (by omega)]
      have h2 : ((List.range b).map fun q => (stepNames D.levels[j].shape j g rep (j, i + q),
          !D.isUp (j, i + q))) = (List.range b).map fun q => Prod.map g id (f (i + 2 + q)) :=
        List.map_congr_left fun q hq => by
          have := List.mem_range.1 hq
          rw [hf (i + q) (by omega), hsh, Level.Shape.thru, if_neg (by omega),
            show i + q + 2 = i + 2 + q by omega]
      rw [levelEnds, cutEnds_above hj, hR, ha', map_range_add, h1, h2]
      simp [pre, post, DeltaTangle.bendEnds_map, List.map_map, Function.comp_def,
        List.append_assoc]
    obtain ⟨S, hS, hSl, s, hSg⟩ : ∃ S, levelSlab D.levels[j] = some S ∧ S.left.length = i ∧
        ∃ s, S.gen = .cap s := by
      have hlen := htop.trans ha'
      simp [levelSlab, hsh]
      omega
    obtain ⟨hT, htopS⟩ := D.levelTangle_slab hj hS
    rw [hSg] at hT htopS
    have hTc : D.levelTangle j = DeltaTangle.cap i (D.levelTangle (j + 1)) := by
      rw [hT, DeltaTangle.cap_eq (by simpa [Gen.dom] using htopS) hSl]
    have hcomp : D.compAt a0 = D.compAt b0 := by
      have h1 := D.compAt_exitPoint hj (e := (false, i))
        (by rw [Level.Shape.simpleEnds_row.2]; omega)
      rw [show simpleThrough D.levels[j].shape.row (false, i) = (false, i + 1) by
        rw [hsh]; exact (Level.Shape.simpleThrough_row_cap t i).1] at h1
      rw [h.comp _ ((mem_cut_below hj).2 (by omega)) le_rfl,
        h.comp _ ((mem_cut_below hj).2 (by omega)) le_rfl]
      exact h1.symm
    have hcapg : ∀ g : ℕ × ℕ → ℕ × ℕ, g a0 = g b0 →
        ∀ q < D.levels[j].shape.below.length, D.levels[j].shape.IsCapEnd q →
          ∀ e, simpleThrough D.levels[j].shape.row (false, q) = e →
            e.1 = false ∧ g (rep (j + 1, e.2)) = g (rep (j + 1, q)) := by
      intro g hg q _ hq e he
      rw [hsh] at hq he
      rcases hq with rfl | rfl
      · rw [(Level.Shape.simpleThrough_row_cap t q).1] at he
        subst he
        exact ⟨rfl, hg.symm⟩
      · rw [(Level.Shape.simpleThrough_row_cap t i).2] at he
        subst he
        exact ⟨rfl, hg⟩
    have hpre : pre.length = i := by simp [pre]
    by_cases hab : a0 = b0
    · have hform := h.form.close (l := pre) (r := post) (a := a0) (e := e0)
        (by rw [hold, hab])
      rw [hpre, ← hTc] at hform
      have hnew' := hnew id
      rw [Prod.map_id, List.map_id] at hnew'
      rw [← hnew'] at hform
      refine ⟨_, C ++ [a0], Λ, h.step hj (g := id) (fun _ => rfl) (fun a ha => ⟨ha, rfl⟩)
        (hcapg id hab) hform (fun a => ?_) fun H hH => by simp [crossingWeight, hsh]⟩
      rw [hnew', hold, ← hab]
      simp [hsh, Level.Shape.IsCupEnd, formNames]
      tauto
    · obtain ⟨g, hgab, hgg, hgo, hga, hform⟩ :=
        h.form.join (l := pre) (r := post) (e := e0) hold hab
      rw [hpre, ← hTc, ← hnew g] at hform
      have hgc : ∀ a, D.compAt (g a) = D.compAt a := fun a => by
        rcases hgo a with e | rfl | rfl
        · rw [e]
        · rcases hga with e | e <;> rw [e]
          exact hcomp.symm
        · rw [← hgab]
          rcases hga with e | e <;> rw [e]
          exact hcomp
      have ha0 : a0 ∈ formNames (D.levelEnds rep (j + 1)) C := Or.inl (by rw [hold]; simp)
      have hb0 : b0 ∈ formNames (D.levelEnds rep (j + 1)) C := Or.inl (by rw [hold]; simp)
      refine ⟨_, C.map g, _, h.step hj (g := g) hgc (fun a ha => ⟨?_, hgg a⟩) (hcapg g hgab)
        hform (fun a => ?_) fun H hH => ?_⟩
      · rcases hgo a with e | rfl | rfl
        · rwa [e]
        · rcases hga with e | e <;> rw [e] <;> assumption
        · rw [← hgab]
          rcases hga with e | e <;> rw [e] <;> assumption
      · rw [hnew g]
        have hmid : ∀ z e, (z, e) ∈ D.levelEnds rep (j + 1) → g z ∈ ((pre ++ post).map
            (Prod.map g id)).map Prod.fst := by
          intro z e hz
          have hin : ∀ q ∈ pre ++ post, g q.1 ∈ ((pre ++ post).map
              (Prod.map g id)).map Prod.fst := fun q hq =>
            List.mem_map.2 ⟨_, List.mem_map.2 ⟨q, hq, rfl⟩, rfl⟩
          have hga' : g a0 ∈ ((pre ++ post).map (Prod.map g id)).map Prod.fst := by
            have hm := h.form.mem_not (a := a0) (e := e0) (by rw [hold]; simp)
            rw [hold] at hm
            refine hin (a0, !e0) ?_
            simp [hab] at hm ⊢
            exact hm
          rw [hold] at hz
          rcases List.mem_append.1 hz with hz | hz
          · exact hin _ (List.mem_append_left _ hz)
          rcases List.mem_cons.1 hz with hz | hz
          · cases hz; exact hga'
          rcases List.mem_cons.1 hz with hz | hz
          · cases hz; exact hgab ▸ hga'
          · exact hin _ (List.mem_append_right _ hz)
        constructor
        · rintro (hm | hm)
          · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hm
            obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
            refine Or.inl ⟨q'.1, Or.inl (List.mem_map.2 ⟨q', ?_, rfl⟩), rfl⟩
            rw [hold]
            simp at hq' ⊢
            tauto
          · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hm
            exact Or.inl ⟨c, Or.inr hc, rfl⟩
        · rintro (⟨c, hc | hc, rfl⟩ | ⟨hc, -⟩)
          · obtain ⟨⟨z, e⟩, hz, rfl⟩ := List.mem_map.1 hc
            exact Or.inl (hmid z e hz)
          · exact Or.inr (List.mem_map.2 ⟨c, hc, rfl⟩)
          · simp [hsh, Level.Shape.IsCupEnd] at hc
      · simp [crossingWeight, hsh, hgc]

end Step

theorem exists_naming {j : ℕ} (hj : j ≤ D.levels.length) :
    ∃ rep C Λ, D.IsNaming j rep C Λ := by
  induction hn : D.levels.length - j generalizing j with
  | zero =>
    obtain rfl : j = D.levels.length := by omega
    exact D.exists_naming_bottom
  | succ n ih =>
    obtain ⟨rep, C, Λ, h⟩ := ih (j := j + 1) (by omega) (by omega)
    exact h.exists_step (by omega)

/-- **The form of a diagram.**  The names are the components, the circles are the closed
components, and the form is the weight of the crossings. -/
theorem exists_hasForm :
    ∃ (C : List (Option X)) (Λ : (Option X → Option X → ℤ) → ℤ),
      HasForm (D.levelTangle 0) (D.levelEnds D.compAt 0) C Λ ∧
      (∀ o, o ∈ C ↔ ∃ x, D.closed x = true ∧ o = some x) ∧
      ∀ H : Option X → Option X → ℤ, (∀ a b, H a b = H b a) → Λ H = D.weightBelow H 0 := by
  obtain ⟨rep, C, Λ, h⟩ := D.exists_naming (Nat.zero_le _)
  have hsame : ∀ {s t x}, s ∈ D.walk x → t ∈ D.walk x → rep s = rep t :=
    fun hs ht => D.eq_of_mem_walk rep (fun k hk e he => h.joins k hk (Nat.zero_le _) e he) hs ht
  have hinj : Set.InjOn D.compAt (formNames (D.levelEnds rep 0) C) := by
    intro a ha b hb e
    obtain ⟨h1, h2, -⟩ := h.fixed a ha
    obtain ⟨g1, -, -⟩ := h.fixed b hb
    obtain ⟨x, hx, hxm⟩ := D.exists_compAt h2
    rw [hx] at e
    rw [← h1, ← g1]
    exact hsame hxm (D.compAt_eq_some_iff.1 e.symm)
  have hline : ∀ {k p}, (k, p) ∈ QTangle.points D.top D.levels → k = 0 ∨ k = D.levels.length →
      rep (k, p) ∈ (D.levelEnds rep 0).map Prod.fst := by
    intro k p hp hk
    have hp' := (QTangle.mem_points.1 hp).2
    rw [levelEnds, List.map_append, List.mem_append]
    rcases hk with rfl | rfl
    · exact Or.inl (by simp [cutEnds]; exact ⟨p, by simpa using hp', rfl⟩)
    · exact Or.inr (by simp [cutEnds, bendEnds, List.map_reverse]; exact ⟨p, by simpa using hp', rfl⟩)
  have hform := h.form.map hinj
  rw [D.map_levelEnds] at hform
  refine ⟨C.map D.compAt, _, ?_, fun o => ?_, fun H hH => h.weight H hH⟩
  · rw [show D.levelEnds D.compAt 0 = D.levelEnds (D.compAt ∘ rep) 0 from ?_]
    · exact hform
    · unfold levelEnds cutEnds
      congr 1
      · refine List.map_congr_left fun p hp => ?_
        rw [Function.comp_apply, h.comp _ (QTangle.mem_points.2
          ⟨Nat.zero_le _, List.mem_range.1 hp⟩) (Nat.zero_le _)]
      · congr 1
        refine List.map_congr_left fun p hp => ?_
        rw [Function.comp_apply, h.comp _ (QTangle.mem_points.2
          ⟨le_rfl, List.mem_range.1 hp⟩) (Nat.zero_le _)]
  · rw [List.mem_map]
    constructor
    · rintro ⟨c, hc, rfl⟩
      obtain ⟨h1, h2, -⟩ := h.fixed c (Or.inr hc)
      obtain ⟨x, hx, hxm⟩ := D.exists_compAt h2
      refine ⟨x, ?_, hx⟩
      by_contra hcl
      obtain ⟨⟨k, p⟩, hs, hk⟩ := D.exists_boundary_of_not_closed (Bool.not_eq_true _ ▸ hcl)
      have hm := hline ((D.walk_nodup x).2 _ hs) hk
      rw [hsame hs hxm, h1] at hm
      obtain ⟨⟨z, e⟩, hz, rfl⟩ := List.mem_map.1 hm
      exact h.form.not_mem_circles hz hc
    · rintro ⟨x, hx, rfl⟩
      have hs := List.head_mem (D.walk_ne_nil x)
      have hp := (D.walk_nodup x).2 _ hs
      have hc := h.comp _ hp (Nat.zero_le _)
      rw [D.compAt_eq_some_iff.2 hs] at hc
      rcases h.mem _ hp (Nat.zero_le _) with hm | hm
      · exfalso
        obtain ⟨q, hq, hqe⟩ := List.mem_map.1 hm
        have hq' : ∃ k p, (k = 0 ∨ k = D.levels.length) ∧
            (k, p) ∈ QTangle.points D.top D.levels ∧ q.1 = rep (k, p) := by
          rw [levelEnds, List.mem_append] at hq
          rcases hq with hq | hq <;> simp [cutEnds, bendEnds] at hq <;>
            obtain ⟨p, hp, rfl⟩ := hq
          · exact ⟨0, p, Or.inl rfl, QTangle.mem_points.2 ⟨Nat.zero_le _, by simpa using hp⟩, rfl⟩
          · exact ⟨_, p, Or.inr rfl, QTangle.mem_points.2 ⟨le_rfl, by simpa using hp⟩, rfl⟩
        obtain ⟨k, p, hk, hkp, e⟩ := hq'
        have := h.comp _ hkp (Nat.zero_le _)
        rw [← e, hqe, hc] at this
        have hb := D.not_boundary_of_closed hx (D.compAt_eq_some_iff.1 this.symm)
        exact hk.elim hb.1 hb.2
      · exact ⟨_, hm, hc⟩

end QTangleDecomposition

end FiniteTypeFoundations

end
