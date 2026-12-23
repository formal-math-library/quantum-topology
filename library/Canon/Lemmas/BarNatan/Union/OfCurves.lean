/-
Records side by side, from their curves.
-/
import Canon.Lemmas.BarNatan.Assembly.Record
import Canon.Lemmas.BarNatan.RecordUnion

/-!
# Records side by side, from their curves

A record is the union of two records as soon as its curves, cut at the crossings, are those of the
two records, with the same ends and directions and with the regions on their sides.

## Main definitions and results

* `BarNatan.OrientedTangleDiagram.Union.strand`: the curves of the first record, in the union.
* `BarNatan.OrientedTangleDiagram.exists_union_of_strand`: a union from the curves.
-/

namespace BarNatan.OrientedTangleDiagram

open Set

variable {X Y Z : OrientedTangleDiagram []}

theorem crossingPoint_injective {n m : ℕ} {f : Fin n → Fin m} (hf : Function.Injective f) :
    Function.Injective (crossingPoint f) :=
  Sum.map_injective.2 ⟨Function.injective_id, fun _ _ h => Sigma.ext (hf (congrArg Sigma.fst h))
    (Sigma.mk.inj h).2⟩

/-- The curves of the first record, in a union. -/
noncomputable def Union.strand (u : Union X Y Z) : X.Strand → Z.Strand :=
  Curves.lift (fun x => Curves.thru (crossingPoint (u.crossing ∘ Sum.inl) x))
    (fun l => Curves.closed (u.loop (.inl l))) fun x =>
      (congrArg Curves.thru (u.pair_left x).symm).trans (Curves.thru_apply _)

/-- The curves of a union are those of the two records. -/
theorem Union.bijective_strand (u : Union X Y Z) :
    Function.Bijective (Sum.elim u.strand u.swap.strand) := by
  let g : ArcEnd (Fin Z.numCrossings) (fun _ => 4) 0 → X.Strand ⊕ Y.Strand := Sum.elim
    (fun q => q.elim0) fun y => (u.crossing.symm y.1).map (fun c => Curves.thru (Sum.inr ⟨c, y.2⟩))
      fun c => Curves.thru (Sum.inr ⟨c, y.2⟩)
  have hl : ∀ x, g (crossingPoint (u.crossing ∘ Sum.inl) x) = .inl (Curves.thru x) := by
    rintro (q | ⟨c, p⟩)
    · exact q.elim0
    · exact congrArg (Sum.map _ _) (u.crossing.symm_apply_apply (.inl c))
  have hr : ∀ x, g (crossingPoint (u.crossing ∘ Sum.inr) x) = .inr (Curves.thru x) := by
    rintro (q | ⟨c, p⟩)
    · exact q.elim0
    · exact congrArg (Sum.map _ _) (u.crossing.symm_apply_apply (.inr c))
  let k : Z.Strand → X.Strand ⊕ Y.Strand := Curves.lift g
    (fun l => (u.loop.symm l).map Curves.closed Curves.closed) (by
      rintro (q | ⟨c, p⟩)
      · exact q.elim0
      · obtain ⟨c | c, rfl⟩ := u.crossing.surjective c
        · refine (congrArg g (u.pair_left (Sum.inr ⟨c, p⟩))).trans ((hl _).trans ?_)
          exact (congrArg Sum.inl (Curves.thru_apply _)).trans (hl (Sum.inr ⟨c, p⟩)).symm
        · refine (congrArg g (u.pair_right (Sum.inr ⟨c, p⟩))).trans ((hr _).trans ?_)
          exact (congrArg Sum.inr (Curves.thru_apply _)).trans (hr (Sum.inr ⟨c, p⟩)).symm)
  refine ⟨Function.LeftInverse.injective (g := k) ?_, fun c => ?_⟩
  · rintro (c | c) <;> rcases c.exists_rep with ⟨x, rfl⟩ | ⟨l, rfl⟩
    · exact hl x
    · exact congrArg (Sum.map _ _) (u.loop.symm_apply_apply (.inl l))
    · exact hr x
    · exact congrArg (Sum.map _ _) (u.loop.symm_apply_apply (.inr l))
  · rcases c.exists_rep with ⟨q | ⟨c, p⟩, rfl⟩ | ⟨l, rfl⟩
    · exact q.elim0
    · obtain ⟨c | c, rfl⟩ := u.crossing.surjective c
      exacts [⟨.inl (Curves.thru (Sum.inr ⟨c, p⟩)), rfl⟩,
        ⟨.inr (Curves.thru (Sum.inr ⟨c, p⟩)), rfl⟩]
    · obtain ⟨l | l, rfl⟩ := u.loop.surjective l
      exacts [⟨.inl (Curves.closed l), rfl⟩, ⟨.inr (Curves.closed l), rfl⟩]

/-- A map of curves that keeps ends, directions and the regions on the sides keeps the arcs, the
regions at the ends, and the closed curves with their sides. -/
private theorem exists_loops {e : Fin X.numCrossings → Fin Z.numCrossings}
    (he : Function.Injective e) {f : X.Strand → Z.Strand}
    (hx : ∀ x, f (Curves.thru x) = Curves.thru (crossingPoint e x))
    (hl : ∀ l, ∃ l', f (Curves.closed l) = Curves.closed l')
    (ht : ∀ x, Z.start (crossingPoint e x) = X.start x) {g : Fin X.regions → Fin Z.regions}
    (hr : ∀ c, Z.rightLeft (f c) = (X.rightLeft c).map g g) :
    (∀ x, Z.arcs.pair (crossingPoint e x) = crossingPoint e (X.arcs.pair x)) ∧
      (∀ x, Z.region (crossingPoint e x) = g (X.region x)) ∧
      ∃ π : Fin X.arcs.loops → Fin Z.arcs.loops, (∀ l, f (Curves.closed l) = Curves.closed (π l)) ∧
        (∀ l, Z.sides (π l) = (X.sides l).map g) ∧ ∀ l, Z.left (π l) = g (X.left l) := by
  refine ⟨fun x => (Curves.map_pair hx Z.arcs.pair_pair (crossingPoint_injective he)
    X.arcs.pair_ne x).symm, fun x => ?_, ?_⟩
  · rw [Z.region_eq_rightLeft, X.region_eq_rightLeft, ht, ← hx, hr]
    split <;> rfl
  · choose π hπ using hl
    have h : ∀ l, Z.sides (π l) = (X.sides l).map g ∧ Z.left (π l) = g (X.left l) := fun l => by
      obtain ⟨h1, h2⟩ := (X.rightLeft_closed_eq_iff l _ _).1 rfl
      obtain ⟨h3, h4⟩ := (Z.rightLeft_closed_eq_iff (π l) _ _).1
        ((congrArg Z.rightLeft (hπ l).symm).trans (hr _))
      exact ⟨h3.trans ((Sym2.map_mk _ _ _).symm.trans (congrArg _ h1.symm)),
        h4.trans (congrArg g h2.symm)⟩
    exact ⟨π, hπ, fun l => (h l).1, fun l => (h l).2⟩

/-- **A union from the curves.**  The curves of `Z` are those of `X` and those of `Y`, with the same
ends and directions, and with the regions on their sides. -/
theorem exists_union_of_strand
    (e : Fin X.numCrossings ⊕ Fin Y.numCrossings ≃ Fin Z.numCrossings) {f : X.Strand → Z.Strand}
    {f' : Y.Strand → Z.Strand} (hf : Function.Bijective (Sum.elim f f'))
    (hx : ∀ x, f (Curves.thru x) = Curves.thru (crossingPoint (e ∘ Sum.inl) x))
    (hx' : ∀ x, f' (Curves.thru x) = Curves.thru (crossingPoint (e ∘ Sum.inr) x))
    (ho : ∀ c, Z.oddOver (e (.inl c)) = X.oddOver c)
    (ho' : ∀ c, Z.oddOver (e (.inr c)) = Y.oddOver c)
    (ht : ∀ x, Z.start (crossingPoint (e ∘ Sum.inl) x) = X.start x)
    (ht' : ∀ x, Z.start (crossingPoint (e ∘ Sum.inr) x) = Y.start x)
    {g : Fin X.regions → Fin Z.regions} {g' : Fin Y.regions → Fin Z.regions}
    (hg : Function.Injective g) (hg' : Function.Injective g')
    (hgg : ∀ a b, g a = g' b ↔ a = X.base none ∧ b = Y.base none)
    (hc : ∀ c, (∃ a, g a = c) ∨ ∃ b, g' b = c) (hb : Z.base none = g (X.base none))
    (hr : ∀ c, Z.rightLeft (f c) = (X.rightLeft c).map g g)
    (hr' : ∀ c, Z.rightLeft (f' c) = (Y.rightLeft c).map g' g') :
    ∃ u : Union X Y Z, u.crossing = e ∧ u.regionRight = g' ∧ (∀ c, u.strand c = f c) ∧
      ∀ c, u.swap.strand c = f' c := by
  -- a closed curve stays closed, as the ends in the union are those of the two records
  have hcl : ∀ c : X.Strand ⊕ Y.Strand, (∀ x, c ≠ .inl (Curves.thru x)) →
      (∀ x, c ≠ .inr (Curves.thru x)) → ∃ l, Sum.elim f f' c = Curves.closed l := by
    intro c h1 h2
    rcases (Sum.elim f f' c).exists_rep with ⟨q | ⟨z, p⟩, hz⟩ | ⟨l, hl⟩
    · exact q.elim0
    · obtain ⟨z | z, rfl⟩ := e.surjective z
      · exact (h1 (Sum.inr ⟨z, p⟩) (hf.1 (hz.symm.trans (hx (Sum.inr ⟨z, p⟩)).symm))).elim
      · exact (h2 (Sum.inr ⟨z, p⟩) (hf.1 (hz.symm.trans (hx' (Sum.inr ⟨z, p⟩)).symm))).elim
    · exact ⟨l, hl.symm⟩
  obtain ⟨h1, h2, π, h3, h4, h5⟩ := exists_loops (e.injective.comp Sum.inl_injective) hx
    (fun l => hcl (.inl (Curves.closed l))
      (fun x h => Curves.closed_ne_thru l x (Sum.inl_injective h)) fun x h => nomatch h) ht hr
  obtain ⟨h1', h2', π', h3', h4', h5'⟩ := exists_loops (e.injective.comp Sum.inr_injective) hx'
    (fun l => hcl (.inr (Curves.closed l)) (fun x h => nomatch h)
      fun x h => Curves.closed_ne_thru l x (Sum.inr_injective h)) ht' hr'
  have hπ : Function.Bijective (Sum.elim π π') := by
    have key : ∀ l, Sum.elim f f' (Sum.map Curves.closed Curves.closed l) =
        Curves.closed (Sum.elim π π' l) := by
      rintro (l | l)
      exacts [h3 l, h3' l]
    refine ⟨fun l l' h => ?_, fun l => ?_⟩
    · exact Sum.map_injective.2 ⟨Curves.closed_injective, Curves.closed_injective⟩
        (hf.1 ((key l).trans ((congrArg Curves.closed h).trans (key l').symm)))
    · obtain ⟨c | c, h⟩ := hf.2 (Curves.closed l)
      · rcases c.exists_rep with ⟨x, rfl⟩ | ⟨l', rfl⟩
        · exact absurd (h.symm.trans (hx x)) (Curves.closed_ne_thru _ _)
        · exact ⟨.inl l', Curves.closed_injective ((h3 l').symm.trans h)⟩
      · rcases c.exists_rep with ⟨x, rfl⟩ | ⟨l', rfl⟩
        · exact absurd (h.symm.trans (hx' x)) (Curves.closed_ne_thru _ _)
        · exact ⟨.inr l', Curves.closed_injective ((h3' l').symm.trans h)⟩
  refine ⟨⟨e, Equiv.ofBijective _ hπ, g, g', hg, hg', hgg, hc, hb, h1, h1', ho, ho', ht, ht', h2,
    h2', h4, h4', h5, h5'⟩, rfl, rfl, fun c => ?_, fun c => ?_⟩
  · rcases c.exists_rep with ⟨x, rfl⟩ | ⟨l, rfl⟩
    exacts [(hx x).symm, (h3 l).symm]
  · rcases c.exists_rep with ⟨x, rfl⟩ | ⟨l, rfl⟩
    exacts [(hx' x).symm, (h3' l).symm]

end BarNatan.OrientedTangleDiagram
