/-
The product cobordism of a tangle diagram in one state, through its free circles and darts.
-/
import Canon.Bridge.Proofs.BarNatan.PlanarSurface
import Canon.Lemmas.BarNatan.CubeCob
import Canon.Lemmas.BarNatan.GradedCube
import Canon.Lemmas.BarNatan.PlanarAssoc
import Canon.Lemmas.BarNatan.PlanarMapComp

/-!
# Product cobordisms of pieces

Between two equal states the cobordism of a cube joins each loop to the same loop: a free circle
to itself, a loop through a dart to the loop through that dart.  The statements keep the two
states apart, as they occur in composites.

## Main results

* `BarNatan.TangleDiagram.eq_of_rel_cubeCob`: what is constant along cylinders and curtains is
  constant on components;
* `BarNatan.TangleDiagram.rel_cubeCob_dart`: the two loops through a dart.
-/

namespace BarNatan.TangleDiagram

open ArcDiagram CategoryTheory

variable {k : ℕ} (P : TangleDiagram k) {u u' : P.State}

theorem cubeCob_self_of_planar (u : P.State) : P.cubeCob u u = Cobordism.id (P.smoothing u) :=
  P.cubeCob_self (fun _ => P.planar.smoothing_pair _) u

theorem cubeDelta_eq_homMk (h : u = u') :
    cubeDelta (fun v => Cob3l.of (P.smoothing v)) u u' = Cob3l.homMk (P.cubeCob u u') := by
  subst h
  rw [cubeDelta_self, cubeCob_self_of_planar, Cob3l.homMk_id]

theorem closed_cubeCob_of_eq (h : u = u') : (P.cubeCob u u').closed = 0 := by
  subst h
  rw [cubeCob_self_of_planar]
  rfl

theorem degree_cubeCob_of_eq (h : u = u') : (P.cubeCob u u').degree = 0 := by
  subst h
  simp [degree_cubeCob]

/-- A loop of a smoothing is a free circle or passes through a dart. -/
theorem loop_cases (u : P.State) (l : (P.smoothing u).Loop) :
    (∃ j, l = Sum.inl j) ∨ ∃ δ, l = Sum.inr (Sum.inr δ) ∧
      ∃ c p, Quotient.mk _ (Sum.inl (Sum.inr ⟨c, p⟩)) = δ.1 := by
  rcases l with j | ⟨_, l⟩ | ⟨γ, hγ⟩
  · exact .inl ⟨j, rfl⟩
  · exact Fin.elim0 l
  · induction γ using Quotient.ind with
    | _ z =>
      refine .inr ⟨_, rfl, ?_⟩
      rcases z with (q | ⟨c, p⟩) | ⟨c, p | y⟩
      · exact absurd rfl (hγ (Sum.inl (Sum.inl q)) rfl)
      · exact ⟨c, p, rfl⟩
      · exact ⟨c, p, Quotient.sound ((curveSetoid_iff_eqvGen _ _ _ _).2 (.rel _ _ (.inr rfl)))⟩
      · exact y.1.elim0

/-- A function of the ports of the product that agrees along curtains and cylinders is constant
on components. -/
theorem eq_of_rel_cubeCob {β : Type*} (h : u = u')
    (F : Port (P.smoothing u) (P.smoothing u') → β)
    (hp : ∀ q, F (Sum.inl q) = F (Sum.inl ((P.smoothing u).pair q)))
    (hfree : ∀ j : Fin P.arcs.loops,
      F (Sum.inr (Sum.inl (Sum.inl j))) = F (Sum.inr (Sum.inr (Sum.inl j))))
    (hdart : ∀ c p (δ : P.arcs.SubstLoop fun c => (crossingSmoothing (P.oddOver c) (u
        c)).toArcDiagram)
      (δ' : P.arcs.SubstLoop fun c => (crossingSmoothing (P.oddOver c) (u' c)).toArcDiagram),
      Quotient.mk _ (Sum.inl (Sum.inr ⟨c, p⟩)) = δ.1 →
      Quotient.mk _ (Sum.inl (Sum.inr ⟨c, p⟩)) = δ'.1 →
      F (Sum.inr (Sum.inl (Sum.inr (Sum.inr δ)))) = F (Sum.inr (Sum.inr (Sum.inr (Sum.inr δ')))))
    {x y : Port (P.smoothing u) (P.smoothing u')} (hxy : (P.cubeCob u u').rel.r x y) :
    F x = F y := by
  subst h
  rw [cubeCob_self_of_planar] at hxy
  have key : ∀ z, F z = F (Cobordism.idLabel (P.smoothing u) z) := by
    rintro (q | l | l)
    · rcases min_choice q ((P.smoothing u).pair q) with h | h
      · exact congrArg (fun i => F (Sum.inl i)) h.symm
      · exact (hp q).trans (congrArg (fun i => F (Sum.inl i)) h.symm)
    · rfl
    · rcases P.loop_cases u l with ⟨j, rfl⟩ | ⟨δ, rfl, c, p, hδ⟩
      · exact (hfree j).symm
      · exact (hdart c p δ δ hδ hδ).symm
  exact (key x).trans ((congrArg F hxy).trans (key y).symm)

theorem rel_cubeCob_free (h : u = u') (j : Fin P.arcs.loops) :
    (P.cubeCob u u').rel.r (Sum.inr (Sum.inl (Sum.inl j))) (Sum.inr (Sum.inr (Sum.inl j))) := by
  subst h
  rw [cubeCob_self_of_planar]
  rfl

/-- Every loop lies on the component of another port. -/
theorem exists_rel_cubeCob_ne (h : u = u') (l : (P.smoothing u).Loop ⊕ (P.smoothing u').Loop) :
    ∃ y, y ≠ Sum.inr l ∧ (P.cubeCob u u').rel.r (Sum.inr l) y := by
  subst h
  rw [cubeCob_self_of_planar]
  rcases l with l | l
  · exact ⟨Sum.inr (Sum.inr l), by simp, rfl⟩
  · exact ⟨Sum.inr (Sum.inl l), by simp, rfl⟩

/-- The curve through a dart either reaches one end in both states, or is a loop in both, on one
component. -/
theorem rel_cubeCob_dart (h : u = u') (c : Fin P.numCrossings) (p : Fin 4) :
    (∃ δ δ', Quotient.mk _ (Sum.inl (Sum.inr ⟨c, p⟩)) = δ.1 ∧
      Quotient.mk _ (Sum.inl (Sum.inr ⟨c, p⟩)) = δ'.1 ∧
      (P.cubeCob u u').rel.r (Sum.inr (Sum.inl (Sum.inr (Sum.inr δ))))
        (Sum.inr (Sum.inr (Sum.inr (Sum.inr δ'))))) ∨
    ∃ q, (P.arcs.smoothingCurve fun c => crossingSmoothing (P.oddOver c) (u c)).r
        (Sum.inl (Sum.inr ⟨c, p⟩)) (Sum.inl (Sum.inl q)) ∧
      (P.arcs.smoothingCurve fun c => crossingSmoothing (P.oddOver c) (u' c)).r
        (Sum.inl (Sum.inr ⟨c, p⟩)) (Sum.inl (Sum.inl q)) := by
  subst h
  rcases he : P.arcs.smoothingEndOf (fun c => crossingSmoothing (P.oddOver c) (u c))
      (Sum.inl (Sum.inr ⟨c, p⟩)) with q | δ
  · exact .inr ⟨q, smoothingCurve_of_smoothingEndOf_eq_inl _ _ he,
      smoothingCurve_of_smoothingEndOf_eq_inl _ _ he⟩
  · refine .inl ⟨δ, δ, (smoothingEndOf_eq_inr_iff _ _).1 he, (smoothingEndOf_eq_inr_iff _ _).1 he,
      ?_⟩
    rw [cubeCob_self_of_planar]
    rfl

/-- The two ends of an arc of a smoothing lie on one curve. -/
theorem smoothingCurve_pair (u : P.State) (q : Fin k) :
    (P.arcs.smoothingCurve fun c => crossingSmoothing (P.oddOver c) (u c)).r
      (Sum.inl (Sum.inl q)) (Sum.inl (Sum.inl ((P.smoothing u).pair q))) :=
  P.planar.smoothing_pair (fun c => crossingSmoothing (P.oddOver c) (u c)) q ▸
    curveSetoid_smoothingPair P.arcs _ q

end BarNatan.TangleDiagram
