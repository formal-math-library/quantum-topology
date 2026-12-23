/-
The parts of a link diagram, and the regions on their sides.
-/
import Canon.BarNatan.LinkCode
import Canon.Lemmas.BarNatan.RegionTree

/-!
# The sides of the parts of a link diagram

A link diagram without ends consists of parts: the connected groups of crossings and the closed
curves without crossings.  The regions and the parts form a tree, with an edge for every face of a
part.  So the parts can be put into the plane one after another, each into a region that is there
already, and only one face of the new part lies in such a region.

## Main definitions and results

* `AdditionalLemmas.Part`, `AdditionalLemmas.Side`: the parts of a record and their sides, one of them the
  outside of the whole diagram.
* `AdditionalLemmas.exists_attached`: if not all parts are there, another one borders a region that is
  there.
* `AdditionalLemmas.IsAttached.region_eq`: it borders only one such region.
-/

open BarNatan OrientedTangleDiagram

noncomputable section

namespace AdditionalLemmas

variable (X : OrientedTangleDiagram [])

/-- The arcs of a link diagram outside small disks around its crossings, with the regions. -/
abbrev arcCode : PlanarArcCode (Fin X.numCrossings) (fun _ => 4) 0 :=
  ⟨X.arcs, X.regions, ⟨(X.region, X.base, X.sides), X.isRegions⟩⟩

/-- The parts of a link diagram: the connected groups of crossings and the closed curves without
crossings. -/
abbrev Part : Type := (arcCode X).Piece ⊕ Fin X.arcs.loops

/-- The sides of the parts of a link diagram: the right of every dart and the left (`true`) and the
right (`false`) of every closed curve without crossings; `none` is the outside of the diagram. -/
abbrev Side : Type := Option (X.toCode.1.Dart ⊕ Fin X.arcs.loops × Bool)

variable {X}

/-- The marked point of a dart. -/
abbrev point (d : X.toCode.1.Dart) : ArcEnd (Fin X.numCrossings) (fun _ => 4) 0 :=
  Sum.inr ⟨d.1, d.2⟩

/-- The region on a side. -/
def region : Side X → Fin X.regions
  | none => X.base none
  | some (Sum.inl d) => X.region (point d)
  | some (Sum.inr (l, true)) => X.left l
  | some (Sum.inr (l, false)) => Sym2.Mem.other (X.left_mem l)

/-- The part to which a side other than the outside belongs. -/
def part : X.toCode.1.Dart ⊕ Fin X.arcs.loops × Bool → Part X
  | Sum.inl d => Sum.inl ((arcCode X).pieceOf (point d))
  | Sum.inr (l, _) => Sum.inr l

/-- The side is the outside or one of a part in the set `S`. -/
def IsSideOf (S : Set (Part X)) (σ : Side X) : Prop := ∀ a ∈ σ, part a ∈ S

theorem isSideOf_none (S : Set (Part X)) : IsSideOf S none := fun _ h => nomatch h

theorem isSideOf_some {S : Set (Part X)} {a : X.toCode.1.Dart ⊕ Fin X.arcs.loops × Bool} :
    IsSideOf S (some a) ↔ part a ∈ S :=
  ⟨fun h => h a rfl, fun h b hb => by cases hb; exact h⟩

theorem IsSideOf.mono {S T : Set (Part X)} (h : S ⊆ T) {σ : Side X} (hσ : IsSideOf S σ) :
    IsSideOf T σ := fun a ha => h (hσ a ha)

theorem mk_left_other (l : Fin X.arcs.loops) :
    s(region (some (Sum.inr (l, true))), region (some (Sum.inr (l, false)))) = X.sides l :=
  Sym2.other_spec (X.left_mem l)

/-- Every part has a side. -/
theorem exists_part_eq (j : Part X) : ∃ a, part a = j := by
  rcases j with P | l
  · obtain ⟨x, rfl⟩ := (arcCode X).pieceOf_surjective P
    rcases x with q | ⟨c, p⟩
    · exact q.elim0
    · exact ⟨Sum.inl (c, p), rfl⟩
  · exact ⟨Sum.inr (l, true), rfl⟩

/-- **If not all parts are there, another one borders a region that is there.** -/
theorem exists_attached {S : Set (Part X)} (hS : S ≠ Set.univ) :
    ∃ a τ, part a ∉ S ∧ IsSideOf S τ ∧ region (some a) = region τ := by
  classical
  by_contra! hno
  -- the regions that are there
  let f : Fin X.regions → Bool := fun r => decide (∃ τ, IsSideOf S τ ∧ region τ = r)
  have hf : ∀ a, f (region (some a)) = decide (part a ∈ S) := fun a => by
    refine decide_eq_decide.2 ⟨fun ⟨τ, hτ, h⟩ => ?_, fun h => ⟨_, isSideOf_some.2 h, rfl⟩⟩
    by_contra ha
    exact hno a τ ha hτ h.symm
  have hpair : ∀ x, f (X.region (X.arcs.pair x)) = f (X.region x) := by
    intro x
    have key : ∀ y, f (X.region y) = decide (Sum.inl ((arcCode X).pieceOf y) ∈ S) := fun y => by
      rcases y with q | ⟨c, p⟩
      · exact q.elim0
      · exact hf (Sum.inl (c, p))
    rw [key, key]
    exact congrArg (fun P => decide (Sum.inl P ∈ S)) ((arcCode X).pieceOf_pair x)
  have hsides : ∀ l, ((X.sides l).map f).IsDiag := fun l => by
    rw [← mk_left_other, Sym2.map_mk, Sym2.mk_isDiag_iff, hf, hf]
    rfl
  have hconst := X.isRegions.2.2.2.1 f hpair hsides
  obtain ⟨j, hj⟩ := (Set.ne_univ_iff_exists_notMem S).1 hS
  obtain ⟨a, rfl⟩ := exists_part_eq j
  have h1 : f (X.base none) = true := decide_eq_true ⟨none, isSideOf_none S, rfl⟩
  have h2 := (hconst (region (some a)) (X.base none)).trans h1
  rw [hf] at h2
  exact hj (of_decide_eq_true h2)

/-- The parts in the set `S` are joined to the outside by regions: a function on the regions that is
the same on all sides of each of them has its value at the outside on all their sides. -/
def IsAttached (S : Set (Part X)) : Prop :=
  ∀ h : Fin X.regions → ℚ, (∀ a b, part a = part b → part a ∈ S →
    h (region (some a)) = h (region (some b))) →
    ∀ τ, IsSideOf S τ → h (region τ) = h (region (X := X) none)

/-- Nothing has to be joined if there is no part. -/
theorem isAttached_empty : IsAttached (X := X) ∅ := fun h _ τ hτ => by
  rcases τ with _ | a
  · rfl
  · exact absurd (isSideOf_some.1 hτ) (Set.notMem_empty _)

/-- A part that borders a region that is there is joined to the outside. -/
theorem IsAttached.insert {S : Set (Part X)} (hS : IsAttached S)
    {a : X.toCode.1.Dart ⊕ Fin X.arcs.loops × Bool} {τ : Side X} (hτ : IsSideOf S τ)
    (h : region (some a) = region τ) : IsAttached (insert (part a) S) := by
  intro f hf σ hσ
  have hfS : ∀ τ, IsSideOf S τ → f (region τ) = f (region (X := X) none) :=
    hS f fun b c hbc hb => hf b c hbc (Set.mem_insert_of_mem _ hb)
  rcases σ with _ | b
  · rfl
  · rcases isSideOf_some.1 hσ with hb | hb
    · exact (hf b a hb (Set.mem_insert_iff.2 (.inl hb))).trans ((congrArg f h).trans (hfS τ hτ))
    · exact hfS _ (isSideOf_some.2 hb)

/-- Two sides of one part with different regions are separated by a function on the regions that is
the same on all sides of each other part. -/
theorem exists_separating {a b : X.toCode.1.Dart ⊕ Fin X.arcs.loops × Bool}
    (hab : part a = part b) (hne : region (some a) ≠ region (some b)) :
    ∃ h : Fin X.regions → ℚ, h (region (some a)) ≠ h (region (some b)) ∧
      ∀ c e, part c = part e → part c ≠ part a → h (region (some c)) = h (region (some e)) := by
  classical
  -- a function on the regions and the pieces with given differences
  have key : ∀ (u : (arcCode X).Face → ℚ) (v : Fin X.arcs.loops → ℚ),
      ∃ (h : Fin X.regions → ℚ) (g : (arcCode X).Piece → ℚ),
        (∀ d : X.toCode.1.Dart, h (region (some (Sum.inl d))) =
          g ((arcCode X).pieceOf (point d)) + u ⟦point d⟧) ∧
        ∀ l, v l = 0 ↔ h (region (some (Sum.inr (l, true)))) =
          h (region (some (Sum.inr (l, false)))) := by
    intro u v
    obtain ⟨p, hp⟩ := (arcCode X).coboundary_surjective (u, v)
    refine ⟨p.1, p.2, fun d => ?_, fun l => ?_⟩
    · have h1 := (arcCode X).coboundary_apply_mk p (point d)
      rw [hp] at h1
      exact (sub_eq_iff_eq_add'.1 h1.symm)
    · have h1 := (arcCode X).coboundary_apply_snd p l
      rw [hp] at h1
      have h2 : s(((arcCode X).sidePair l).1, ((arcCode X).sidePair l).2) =
          s(region (some (Sum.inr (l, true))), region (some (Sum.inr (l, false)))) :=
        ((arcCode X).mk_sidePair l).trans (mk_left_other l).symm
      change v l = _ at h1
      rw [h1, sub_eq_zero]
      rcases Sym2.eq_iff.1 h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h3, h4]
      exact eq_comm
  have hloop : ∀ {h : Fin X.regions → ℚ} (l : Fin X.arcs.loops), h (region (some (Sum.inr
      (l, true)))) = h (region (some (Sum.inr (l, false)))) → ∀ s t,
        h (region (some (Sum.inr (l, s)))) = h (region (some (Sum.inr (l, t)))) := by
    rintro h l e (_ | _) (_ | _)
    exacts [rfl, e.symm, e, rfl]
  rcases a with d | ⟨l, s⟩ <;> rcases b with d' | ⟨l', s'⟩
  · -- two darts on different faces of one piece
    have hface : (⟦point d'⟧ : (arcCode X).Face) ≠ ⟦point d⟧ := fun h =>
      hne ((arcCode X).region_eq_of_sameCycle (Quotient.exact h)).symm
    obtain ⟨h, g, h1, h2⟩ := key (Pi.single ⟦point d⟧ 1) 0
    refine ⟨h, ?_, fun c e hce hc => ?_⟩
    · rw [h1, h1, Pi.single_eq_same, Pi.single_eq_of_ne hface,
        show (arcCode X).pieceOf (point d) = (arcCode X).pieceOf (point d') from
          Sum.inl_injective hab]
      simp
    · rcases c with c | ⟨l, s⟩ <;> rcases e with e | ⟨l', s'⟩
      · have h3 : ∀ c' : X.toCode.1.Dart, part (Sum.inl c') ≠ part (Sum.inl d) →
            (⟦point c'⟧ : (arcCode X).Face) ≠ ⟦point d⟧ := fun c' hc' h' => hc'
          (congrArg Sum.inl ((arcCode X).pieceOf_eq_of_sameCycle (Quotient.exact h')))
        rw [h1, h1, Pi.single_eq_of_ne (h3 c hc), Pi.single_eq_of_ne (h3 e (hce ▸ hc)),
          show (arcCode X).pieceOf (point c) = (arcCode X).pieceOf (point e) from
            Sum.inl_injective hce]
      · exact nomatch hce
      · exact nomatch hce
      · obtain rfl : l = l' := Sum.inr_injective hce
        exact hloop l ((h2 l).1 rfl) s s'
  · exact nomatch hab
  · exact nomatch hab
  · -- the two sides of one closed curve
    obtain rfl : l = l' := Sum.inr_injective hab
    obtain ⟨h, g, h1, h2⟩ := key 0 (Pi.single l 1)
    have h3 : h (region (some (Sum.inr (l, true)))) ≠ h (region (some (Sum.inr (l, false)))) :=
      fun h' => by simpa using (h2 l).2 h'
    refine ⟨h, ?_, fun c e hce hc => ?_⟩
    · rcases s with _ | _ <;> rcases s' with _ | _
      exacts [absurd rfl hne, h3.symm, h3, absurd rfl hne]
    · rcases c with c | ⟨m, s₁⟩ <;> rcases e with e | ⟨m', s₂⟩
      · rw [h1, h1, show (arcCode X).pieceOf (point c) = (arcCode X).pieceOf (point e) from
          Sum.inl_injective hce]
        rfl
      · exact nomatch hce
      · exact nomatch hce
      · obtain rfl : m = m' := Sum.inr_injective hce
        exact hloop m ((h2 m).1 (Pi.single_eq_of_ne (fun h' => hc (congrArg Sum.inr h')) _)) s₁ s₂

/-- **A new part borders only one region that is there.** -/
theorem IsAttached.region_eq {S : Set (Part X)} (hS : IsAttached S)
    {a b : X.toCode.1.Dart ⊕ Fin X.arcs.loops × Bool} (hab : part a = part b) (ha : part a ∉ S)
    {τ τ' : Side X} (hτ : IsSideOf S τ) (hτ' : IsSideOf S τ') (h : region (some a) = region τ)
    (h' : region (some b) = region τ') : region (some a) = region (some b) := by
  by_contra hne
  obtain ⟨f, hf, hf'⟩ := exists_separating hab hne
  have h1 := hS f fun c e hce hc => hf' c e hce fun h => ha (h ▸ hc)
  exact hf (by rw [h, h', h1 τ hτ, h1 τ' hτ'])

end AdditionalLemmas

end
