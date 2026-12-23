import Canon.Lemmas.BarNatan.PlanarCrossingless
import Canon.Lemmas.BarNatan.PlanarMapComp
import Canon.Lemmas.BarNatan.PlanarMapLabel
import Canon.Lemmas.BarNatan.ThroughClass

/-!
# The curves of a smoothing from a labelling

Smoothings `O i` are placed into the holes of an arc diagram `D`.  A function on the marked points
of `D` that takes the same value at the two ends of every arc of `D` and of every `O i` is constant
along the curves made of these arcs.  If it takes each value at no more than two points of the outer
circle, it determines the arcs of the result (`BarNatan.ArcDiagram.smoothing_pair_eq_of_label`).

A second function, a rank, finds the closed curves: if an arc leads from every marked point of a
hole outside a set `S` to a point of smaller rank, then every closed curve passes through `S`
(`BarNatan.ArcDiagram.exists_mem_of_rank`).
-/

namespace BarNatan

namespace ArcDiagram

variable {k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ} (D : ArcDiagram ι ks k)
  (O : ∀ i, Smoothing (ks i))

omit [Fintype ι] [DecidableEq ι] in
/-- A function that is constant along the arcs is constant along the curves. -/
theorem apply_seamEnd_eq {L : Type*} (f : ArcEnd ι ks k → L) (h₁ : ∀ x, f (D.pair x) = f x)
    (h₂ : ∀ i p, f (Sum.inr ⟨i, (O i).pair p⟩) = f (Sum.inr ⟨i, p⟩))
    {z z' : SubstEnd ι ks k (fun _ => Fin 0) (fun _ i => i.elim0)}
    (h : (curveSetoid (substArc_involutive D fun i => (O i).toArcDiagram)
      substSeam_involutive).r z z') : f (seamEnd z) = f (seamEnd z') :=
  apply_eq_of_curveSetoid _ _ (fun z => f (seamEnd z))
    (fun z => by
      rcases z with x | ⟨i, p | y⟩
      · exact h₁ x
      · exact h₂ i p
      · exact y.1.elim0)
    (fun z => by
      rcases z with (q | ⟨i, p⟩) | ⟨i, p | y⟩
      · rfl
      · rfl
      · rfl
      · exact y.1.elim0) h

/-- **The arcs of a smoothing from a labelling.** -/
theorem smoothing_pair_eq_of_label (hD : D.IsDrawable) {L : Type*} (f : ArcEnd ι ks k → L)
    (h₁ : ∀ x, f (D.pair x) = f x)
    (h₂ : ∀ i p, f (Sum.inr ⟨i, (O i).pair p⟩) = f (Sum.inr ⟨i, p⟩)) (P : Fin k → Fin k)
    (hP : ∀ q q', f (Sum.inl q') = f (Sum.inl q) → q' = q ∨ q' = P q) (q : Fin k) :
    (D.smoothing O).pair q = P q :=
  (hP q _ (by
    rw [hD.smoothing_pair O q]
    exact (D.apply_seamEnd_eq O f h₁ h₂ (D.curveSetoid_smoothingPair O q)).symm)).resolve_left
    ((D.smoothing O).pair_ne q)

omit [Fintype ι] [DecidableEq ι] in
/-- A seam point lies on the curve through its marked point. -/
theorem mk_inl_seamEnd (z : SubstEnd ι ks k (fun _ => Fin 0) (fun _ i => i.elim0)) :
    (Quotient.mk (curveSetoid (substArc_involutive D fun i => (O i).toArcDiagram)
      substSeam_involutive) (Sum.inl (seamEnd z))) = Quotient.mk _ z := by
  rcases z with x | ⟨i, p | y⟩
  · rfl
  · exact Quotient.sound (curveSetoid_seam (substArc_involutive D fun i => (O i).toArcDiagram)
      substSeam_involutive (Sum.inr ⟨i, Sum.inl p⟩))
  · exact y.1.elim0

omit [Fintype ι] [DecidableEq ι] in
/-- **Closed curves from a rank.**  If an arc leads from every marked point of a hole outside `S`
to a point of smaller rank, then every closed curve passes through a point of `S`. -/
theorem exists_mem_of_rank (S : Set (ArcEnd ι ks k)) (r : ArcEnd ι ks k → ℕ)
    (hr : ∀ i p, Sum.inr ⟨i, p⟩ ∈ S ∨ r (D.pair (Sum.inr ⟨i, p⟩)) < r (Sum.inr ⟨i, p⟩) ∨
      r (Sum.inr ⟨i, (O i).pair p⟩) < r (Sum.inr ⟨i, p⟩))
    (γ : D.SubstLoop fun i => (O i).toArcDiagram) : ∃ x ∈ S, Quotient.mk _ (Sum.inl x) = γ.1 := by
  have key : ∀ n, ∀ x, r x = n → Quotient.mk _ (Sum.inl x) = γ.1 →
      ∃ x ∈ S, Quotient.mk _ (Sum.inl x) = γ.1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rintro (q | ⟨i, p⟩) rfl hx
      · exact absurd rfl (γ.2 _ hx)
      rcases hr i p with h | h | h
      · exact ⟨_, h, hx⟩
      · exact ih _ h _ rfl ((Quotient.sound (curveSetoid_arc (substArc_involutive D fun i =>
          (O i).toArcDiagram) substSeam_involutive (Sum.inl (Sum.inr ⟨i, p⟩)))).trans hx)
      · exact ih _ h _ rfl ((D.mk_inl_seamEnd O (Sum.inr ⟨i, Sum.inl ((O i).pair p)⟩)).trans
          ((Quotient.sound (curveSetoid_arc (substArc_involutive D fun i => (O i).toArcDiagram)
            substSeam_involutive (Sum.inr ⟨i, Sum.inl p⟩))).trans
              ((D.mk_inl_seamEnd O (Sum.inr ⟨i, Sum.inl p⟩)).symm.trans hx)))
  obtain ⟨z, hz⟩ := Quotient.exists_rep γ.1
  exact key _ (seamEnd z) rfl ((D.mk_inl_seamEnd O z).trans hz)

omit [Fintype ι] [DecidableEq ι] in
/-- If a labelling takes a value at `x₀` that it takes at no point of the outer circle, the curve
through `x₀` is closed. -/
theorem exists_substLoop_of_label {L : Type*} (f : ArcEnd ι ks k → L)
    (h₁ : ∀ x, f (D.pair x) = f x)
    (h₂ : ∀ i p, f (Sum.inr ⟨i, (O i).pair p⟩) = f (Sum.inr ⟨i, p⟩)) {x₀ : ArcEnd ι ks k}
    (h₀ : ∀ q, f (Sum.inl q) ≠ f x₀) :
    ∃ γ : D.SubstLoop fun i => (O i).toArcDiagram, Quotient.mk _ (Sum.inl x₀) = γ.1 :=
  ⟨⟨_, fun z hz hz' => by
    obtain ⟨q, rfl⟩ := exists_eq_inl_inl_of_substSeam_eq hz'
    exact h₀ q (D.apply_seamEnd_eq O f h₁ h₂ (Quotient.exact hz))⟩, rfl⟩

variable {O} {O' : ∀ i, Smoothing (ks i)} (C : ∀ i, Cobordism (O i) (O' i))

/-- A dart that lies on a component of a cobordism in a hole with the end `p'` of an arc to the
outer circle lies on a component with the other end of this arc. -/
theorem mapGlue_of_pair_eq_inl {i : ι} {p p' : Fin (ks i)} {q : Fin k}
    (hC : (C i).rel.r (Sum.inl p) (Sum.inl p')) (hq : D.pair (Sum.inr ⟨i, p'⟩) = Sum.inl q) :
    (D.mapGlue C).r (D.seamVertex O O' (Sum.inl (Sum.inr ⟨i, p⟩))) (D.outPort O O' (Sum.inl q)) :=
  (D.mapGlue C).trans (Relation.EqvGen.rel _ _ (Or.inl ⟨i, Sum.inl p, Sum.inl p', rfl, rfl, hC⟩))
    (Relation.EqvGen.rel _ _ (Or.inr (Or.inl ⟨Sum.inr ⟨i, p'⟩, rfl, by rw [hq]; rfl⟩)))

/-- **Loops of the bottom that are joined to the outer circle.** -/
theorem map_rel_botLoop (γ : D.SubstLoop fun i => (O i).toArcDiagram) {i : ι} {p p' : Fin (ks i)}
    {q : Fin k} (hγ : Quotient.mk _ (Sum.inl (Sum.inr ⟨i, p⟩)) = γ.1)
    (hC : (C i).rel.r (Sum.inl p) (Sum.inl p')) (hq : D.pair (Sum.inr ⟨i, p'⟩) = Sum.inl q) :
    (D.map C).rel.r (Sum.inr (Sum.inl (Sum.inr (Sum.inr γ)))) (Sum.inl q) :=
  (D.mapGlue C).trans (Relation.EqvGen.rel _ _ (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
    Or.inl ⟨γ, _, hγ, rfl, rfl⟩)) (D.mapGlue_of_pair_eq_inl C hC hq)

/-- **Loops of the top that are joined to the outer circle.** -/
theorem map_rel_topLoop (γ : D.SubstLoop fun i => (O' i).toArcDiagram) {i : ι} {p p' : Fin (ks i)}
    {q : Fin k} (hγ : Quotient.mk _ (Sum.inl (Sum.inr ⟨i, p⟩)) = γ.1)
    (hC : (C i).rel.r (Sum.inl p) (Sum.inl p')) (hq : D.pair (Sum.inr ⟨i, p'⟩) = Sum.inl q) :
    (D.map C).rel.r (Sum.inr (Sum.inr (Sum.inr (Sum.inr γ)))) (Sum.inl q) :=
  (D.mapGlue C).trans (Relation.EqvGen.rel _ _ (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
    Or.inr <| Or.inl ⟨γ, _, hγ, rfl, rfl⟩)) (D.mapGlue_of_pair_eq_inl C hC hq)

end ArcDiagram

end BarNatan
