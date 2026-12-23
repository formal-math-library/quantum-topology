/-
Colourings of the components of composite link diagrams.
-/
import Canon.BarNatan.MovieCode
import Canon.Lemmas.BarNatan.ThroughClass

/-!
# Colours of the components of a composite diagram

A colouring of the components of a composite link diagram, given on its darts and closed curves,
is spread to all marked points of the arc diagram and of the pieces.  Curves that are followed
outside the hole `0` of the arc diagram are the same for all pieces in that hole.

## Main definitions and results

* `BarNatan.ArcDiagram.IsColour`: a colouring of all marked points of a composite diagram, with
  `BarNatan.ArcDiagram.exists_isColour`.
* `BarNatan.ArcDiagram.outSeam`: the seams away from the hole `0`.
* `BarNatan.TangleDiagram.apply_follow`: a colour is kept along strands.
-/

namespace BarNatan

/-- A function that is unchanged along the arcs and straight through the crossings of a tangle
diagram is unchanged along its strands. -/
theorem TangleDiagram.apply_follow {k : ℕ} {β : Type*} (T : TangleDiagram k)
    (h : ArcEnd (Fin T.numCrossings) (fun _ => 4) k → β) (hp : ∀ x, h (T.arcs.pair x) = h x)
    (ho : ∀ c p, h (Sum.inr ⟨c, p + 2⟩) = h (Sum.inr ⟨c, p⟩)) (n : ℕ)
    (x : ArcEnd (Fin T.numCrossings) (fun _ => 4) k) : h (T.follow n x) = h x := by
  rw [TangleDiagram.follow]
  induction n with
  | zero => exact hp x
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    refine Eq.trans ?_ ih
    generalize (Sum.elim Sum.inl fun y => T.arcs.pair (Sum.inr ⟨y.1, y.2 + 2⟩))^[n]
      (T.arcs.pair x) = w
    rcases w with q | ⟨c, p⟩
    · rfl
    · exact (hp _).trans (ho c p)

/-- A colour is the same at the two ends of a strand that leaves the disk. -/
theorem TangleDiagram.LeadsTo.apply_eq {k : ℕ} {β : Type*} {T : TangleDiagram k}
    {x : ArcEnd (Fin T.numCrossings) (fun _ => 4) k} {q : Fin k} (hx : T.LeadsTo x q)
    {h : ArcEnd (Fin T.numCrossings) (fun _ => 4) k → β} (hp : ∀ x, h (T.arcs.pair x) = h x)
    (ho : ∀ c p, h (Sum.inr ⟨c, p + 2⟩) = h (Sum.inr ⟨c, p⟩)) :
    h (Sum.inl q) = h x :=
  (congrArg h hx.symm).trans (T.apply_follow h hp ho _ x)

namespace ArcDiagram

section Colour

variable {d : ℕ} {ks : Fin d → ℕ} (D : ArcDiagram (Fin d) ks 0) (P : ∀ i, TangleDiagram (ks i))
  (ν : Fin (Fintype.card (D.SubstLoop fun i => (P i).arcs)) ≃ D.SubstLoop fun i => (P i).arcs)

/-- The colours `u` of all marked points of `D` and of the pieces spread the colours `point` of
the darts and `loop` of the closed curves of the composite diagram. -/
structure IsColour (point : ArcEnd (Fin (∑ i, (P i).numCrossings)) (fun _ => 4) 0 → Bool)
    (loop : Fin (D.subst fun i => (P i).arcs).loops → Bool)
    (u : SubstEnd (Fin d) ks 0 (fun i => Fin (P i).numCrossings) (fun _ _ => 4) → Bool) :
    Prop where
  /-- The two ends of an arc have one colour. -/
  arc : ∀ z, u (substArc D (fun i => (P i).arcs) z) = u z
  /-- The two sides of a seam have one colour. -/
  seam : ∀ z, u (substSeam z) = u z
  /-- A dart has its colour in the composite diagram. -/
  dart : ∀ y : Fin (∑ i, (P i).numCrossings) × ZMod 4,
    u (dartPoint P y) = point (Sum.inr ⟨y.1, y.2⟩)
  /-- Opposite darts have one colour. -/
  opp : ∀ i c p, u (Sum.inr ⟨i, Sum.inr ⟨c, p + 2⟩⟩) = u (Sum.inr ⟨i, Sum.inr ⟨c, p⟩⟩)
  /-- A closed curve through the seams has its colour in the composite diagram. -/
  closed : ∀ q z, Quotient.mk _ z = (ν q).1 →
    u z = loop (Fin.natAdd (D.loops + ∑ i, (P i).arcs.loops) q)

/-- Every colouring of the components of the composite diagram spreads to the marked points. -/
theorem exists_isColour (point : ArcEnd (Fin (∑ i, (P i).numCrossings)) (fun _ => 4) 0 → Bool)
    (loop : Fin (D.subst fun i => (P i).arcs).loops → Bool)
    (hpair : ∀ x, point (((D.subst fun i => (P i).arcs).reindex finSigmaFinEquiv).pair x) = point x)
    (hopp : ∀ c p, point (Sum.inr ⟨c, p + 2⟩) = point (Sum.inr ⟨c, p⟩)) :
    ∃ u, D.IsColour P ν point loop u := by
  classical
  let ha := substArc_involutive D fun i => (P i).arcs
  let hb := substSeam_involutive (ι := Fin d) (ks := ks) (k := 0)
    (κ := fun i => Fin (P i).numCrossings) (ls := fun _ _ => 4)
  let z' : SubstEnd (Fin d) ks 0 (fun i => Fin (P i).numCrossings) (fun _ _ => 4) → Bool
    | Sum.inr ⟨i, Sum.inr ⟨c, p⟩⟩ => point (Sum.inr ⟨finSigmaFinEquiv ⟨i, c⟩, p⟩)
    | _ => false
  let m : Quotient (curveSetoid ha hb) → Bool := fun c =>
    if h : ∀ x, Quotient.mk (curveSetoid ha hb) x = c → substSeam x ≠ x then
      loop (Fin.natAdd (D.loops + ∑ i, (P i).arcs.loops) (ν.symm ⟨c, h⟩)) else false
  have hz' : ∀ e, substSeam e = e →
      z' (through (substArc D fun i => (P i).arcs) substSeam e) = z' e := by
    rintro ((q | ⟨i, p⟩) | ⟨i, (p | ⟨c, p⟩)⟩) he
    · exact q.elim0
    · exact absurd he (by simp [substSeam])
    · exact absurd he (by simp [substSeam])
    have key : ∀ w : SubstEnd (Fin d) ks 0 (fun i => Fin (P i).numCrossings) (fun _ _ => 4),
        substSeam w = w → ∀ x, z' w = point
          (reindexEnd finSigmaFinEquiv (substProj x w)) := by
      rintro ((q | ⟨i, p⟩) | ⟨i, (p | ⟨c, p⟩)⟩) hw x
      · exact q.elim0
      · exact absurd hw (by simp [substSeam])
      · exact absurd hw (by simp [substSeam])
      · exact congrArg point (congrArg Sum.inr (Sigma.ext rfl (heq_of_eq rfl)))
    refine (key _ (b_through ha hb he) (Sum.inr ⟨⟨i, c⟩, p⟩)).trans ?_
    refine Eq.trans (congrArg point ?_) (hpair (Sum.inr ⟨finSigmaFinEquiv ⟨i, c⟩, p⟩))
    show _ = reindexEnd finSigmaFinEquiv ((D.subst fun i => (P i).arcs).pair
      (reindexEndSymm finSigmaFinEquiv
        (reindexEnd finSigmaFinEquiv (Sum.inr ⟨⟨i, c⟩, p⟩ :
          ArcEnd (Σ i, Fin (P i).numCrossings) (fun _ => 4) 0))))
    rw [reindexEndSymm_reindexEnd]
    rfl
  obtain ⟨u, hua, hub, hue, huc⟩ := exists_curve_extension ha hb z' hz' m
  have hdart : ∀ i c p, u (Sum.inr ⟨i, Sum.inr ⟨c, p⟩⟩) =
      point (Sum.inr ⟨finSigmaFinEquiv ⟨i, c⟩, p⟩) := fun i c p => hue _ rfl
  refine ⟨u, hua, hub, fun y => ?_, fun i c p => ?_, fun q z hz => ?_⟩
  · refine (hdart _ _ _).trans (congrArg point ?_)
    simp
  · rw [hdart, hdart, hopp]
  · have hfree : ∀ x, (curveSetoid ha hb).r x z → substSeam x ≠ x := fun x hx =>
      (ν q).2 x ((Quotient.sound hx).trans hz)
    refine (huc z hfree).trans ?_
    simp only [m]
    rw [dif_pos (fun x hx => (ν q).2 x (hx.trans hz))]
    refine congrArg (fun t => loop (Fin.natAdd _ t)) ?_
    exact ν.injective ((ν.apply_symm_apply _).trans (Subtype.ext hz))

end Colour

section Outside

variable {d : ℕ} {ks : Fin (d + 1) → ℕ} {k : ℕ} {κ : Fin (d + 1) → Type}
  {ls : ∀ i, κ i → ℕ}

/-- Whether a marked point is one at the boundary of the hole `0`, on either side. -/
def atActive : SubstEnd (Fin (d + 1)) ks k κ ls → Bool
  | Sum.inl (Sum.inl _) => false
  | Sum.inl (Sum.inr ⟨i, _⟩) => i == 0
  | Sum.inr ⟨i, Sum.inl _⟩ => i == 0
  | Sum.inr ⟨_, Sum.inr _⟩ => false

theorem atActive_substSeam (z : SubstEnd (Fin (d + 1)) ks k κ ls) :
    atActive (substSeam z) = atActive z := by
  rcases z with (q | ⟨i, p⟩) | ⟨i, (p | y)⟩ <;> rfl

/-- The seam along the boundaries of the holes other than the hole `0`: a curve followed along it
stops at the hole `0`. -/
def outSeam (z : SubstEnd (Fin (d + 1)) ks k κ ls) : SubstEnd (Fin (d + 1)) ks k κ ls :=
  if atActive z then z else substSeam z

theorem outSeam_involutive :
    Function.Involutive (outSeam : SubstEnd (Fin (d + 1)) ks k κ ls → _) := by
  intro z
  unfold outSeam
  by_cases h : atActive z
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg (by rwa [atActive_substSeam]), substSeam_involutive]

theorem outSeam_eq_or (z : SubstEnd (Fin (d + 1)) ks k κ ls) :
    outSeam z = z ∨ outSeam z = substSeam z := by
  unfold outSeam
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

end Outside

end ArcDiagram

end BarNatan
