import Canon.BarNatan.Bracket
import Canon.Lemmas.BarNatan.BracketCube
import Mathlib.CategoryTheory.EqToHom

/-!
# The cube of a tangle diagram through the states of the diagram with odd strands over

The two smoothings of a crossing do not depend on which strand is over, only their order does:
the `0`-smoothing of a crossing whose even strand is over is the `1`-smoothing of the crossing
whose odd strand is over (`BarNatan.crossingSmoothing_eq_true`), and the same holds for the
cobordisms between the smoothings (`BarNatan.crossingCob_eq_true`).  Hence the smoothings of a
tangle diagram and the cobordisms between them are those built from its arcs and from crossings
whose odd strands are over, in the states `BarNatan.TangleDiagram.overState`
(`BarNatan.TangleDiagram.sigma_cubeCob`, `BarNatan.TangleDiagram.cubeEdgeMap_comp_eqToHom`).
This reduces the cubes of the diagrams that differ in the heights of their strands, as in the
third Reidemeister move, to one cube of cobordisms.
-/

open CategoryTheory

namespace BarNatan

variable {k : ℕ}

/-- The smoothings of a crossing are those of the crossing whose odd strand is over, in the
same order if its own odd strand is over and in the other order otherwise. -/
theorem crossingSmoothing_eq_true (ov b : Bool) :
    crossingSmoothing ov b = crossingSmoothing true (b == ov) := by
  cases ov <;> cases b
  all_goals first
    | rfl
    | (unfold crossingSmoothing; congr 1; funext p; revert p; decide)

/-- Cobordisms between smoothings of a crossing given by equal tables and equal labellings are
equal, as cobordisms with their ends. -/
private theorem sigma_ofLabel_congr {p q p' q' : Fin 4 → Fin 4}
    (hp₁ : ∀ i, p (p i) = i) (hp₂ : ∀ i, p i ≠ i) (hp₃ : IsCrossingless p)
    (hq₁ : ∀ i, q (q i) = i) (hq₂ : ∀ i, q i ≠ i) (hq₃ : IsCrossingless q)
    (hp₁' : ∀ i, p' (p' i) = i) (hp₂' : ∀ i, p' i ≠ i) (hp₃' : IsCrossingless p')
    (hq₁' : ∀ i, q' (q' i) = i) (hq₂' : ∀ i, q' i ≠ i) (hq₃' : IsCrossingless q')
    (e₁ : p = p') (e₂ : q = q') (f f' : Fin 4 ⊕ Fin 0 ⊕ Fin 0 → Fin 4) (e₃ : f = f')
    (h₁ : ∀ i, f (Sum.inl i) = f (Sum.inl (p i))) (h₂ : ∀ i, f (Sum.inl i) = f (Sum.inl (q i)))
    (h₁' : ∀ i, f' (Sum.inl i) = f' (Sum.inl (p' i)))
    (h₂' : ∀ i, f' (Sum.inl i) = f' (Sum.inl (q' i))) :
    (⟨⟨p, hp₁, hp₂, hp₃, Fin 0⟩, ⟨q, hq₁, hq₂, hq₃, Fin 0⟩, Cobordism.ofLabel f h₁ h₂⟩ :
      Σ P Q : Smoothing 4, Cobordism P Q) =
    ⟨⟨p', hp₁', hp₂', hp₃', Fin 0⟩, ⟨q', hq₁', hq₂', hq₃', Fin 0⟩,
      Cobordism.ofLabel f' h₁' h₂'⟩ := by
  subst e₁ e₂ e₃
  rfl

/-- The cobordisms between the smoothings of a crossing, with their ends, are those of the
crossing whose odd strand is over. -/
theorem crossingCob_eq_true (ov b b' : Bool) :
    (⟨crossingSmoothing ov b, crossingSmoothing ov b', crossingCob ov b b'⟩ :
      Σ P Q : Smoothing 4, Cobordism P Q) =
    ⟨crossingSmoothing true (b == ov), crossingSmoothing true (b' == ov),
      crossingCob true (b == ov) (b' == ov)⟩ := by
  cases ov <;> cases b <;> cases b'
  all_goals first
    | rfl
    | exact sigma_ofLabel_congr _ _ _ _ _ _ _ _ _ _ _ _ (funext (by decide)) (funext (by decide))
        _ _ (funext fun x => by
          rcases x with p | l | l
          · revert p
            decide
          · exact l.elim0
          · exact l.elim0) _ _ _ _

/-- Planar composition respects equalities of cobordisms with their ends. -/
theorem ArcDiagram.sigma_map_congr {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ}
    (D : ArcDiagram ι ks k) {O₁ O₁' O₂ O₂' : ∀ i, Smoothing (ks i)}
    {C₁ : ∀ i, Cobordism (O₁ i) (O₁' i)} {C₂ : ∀ i, Cobordism (O₂ i) (O₂' i)}
    (h : ∀ i, (⟨O₁ i, O₁' i, C₁ i⟩ : Σ P Q : Smoothing (ks i), Cobordism P Q) =
      ⟨O₂ i, O₂' i, C₂ i⟩) :
    (⟨D.smoothing O₁, D.smoothing O₁', D.map C₁⟩ : Σ P Q : Smoothing k, Cobordism P Q) =
      ⟨D.smoothing O₂, D.smoothing O₂', D.map C₂⟩ := by
  obtain rfl : O₁ = O₂ := funext fun i => congrArg Sigma.fst (h i)
  obtain rfl : O₁' = O₂' := funext fun i => congrArg (fun x => x.2.1) (h i)
  obtain rfl : C₁ = C₂ := funext fun i => by simpa using h i
  rfl

/-- Composition with the morphisms of `Cob3l` given by equalities of smoothings, for two
cobordisms that are equal as cobordisms with their ends. -/
theorem Cob3l.homMk_comp_eqToHom {P Q P' Q' : Smoothing k} {C : Cobordism P Q}
    {C' : Cobordism P' Q'}
    (h : (⟨P, Q, C⟩ : Σ P Q : Smoothing k, Cobordism P Q) = ⟨P', Q', C'⟩) (hP : P = P')
    (hQ : Q = Q') :
    Cob3l.homMk C ≫ eqToHom (congrArg Cob3l.of hQ) =
      eqToHom (congrArg Cob3l.of hP) ≫ Cob3l.homMk C' := by
  subst hP hQ
  obtain rfl : C = C' := by simpa using h
  simp

namespace TangleDiagram

/-- The state of the tangle diagram with all odd strands over that gives the same smoothing as
the state `s` of `T`: the crossings whose even strand is over change their smoothing. -/
def overState (T : TangleDiagram k) (s : T.State) : T.State := fun c => s c == T.oddOver c

/-- The cobordism between two smoothings of a tangle diagram, with its ends, is built from the
arcs of the diagram and from crossings whose odd strands are over. -/
theorem sigma_cubeCob (T : TangleDiagram k) (s s' : T.State) :
    (⟨T.smoothing s, T.smoothing s', T.cubeCob s s'⟩ : Σ P Q : Smoothing k, Cobordism P Q) =
    ⟨T.arcs.smoothing fun c => crossingSmoothing true (T.overState s c),
      T.arcs.smoothing fun c => crossingSmoothing true (T.overState s' c),
      T.arcs.map fun c => crossingCob true (T.overState s c) (T.overState s' c)⟩ :=
  T.arcs.sigma_map_congr fun c => crossingCob_eq_true (T.oddOver c) (s c) (s' c)

/-- A smoothing of a tangle diagram is built from the arcs of the diagram and from crossings
whose odd strands are over. -/
theorem smoothing_eq_overState (T : TangleDiagram k) (s : T.State) :
    T.smoothing s = T.arcs.smoothing fun c => crossingSmoothing true (T.overState s c) :=
  congrArg Sigma.fst (T.sigma_cubeCob s s)

/-- The morphisms between the smoothings of a tangle diagram are, up to the equalities
`BarNatan.TangleDiagram.smoothing_eq_overState`, those built from the arcs of the diagram and
from crossings whose odd strands are over. -/
theorem cubeEdgeMap_comp_eqToHom (T : TangleDiagram k) (s s' : T.State) :
    T.cubeEdgeMap s s' ≫ eqToHom (congrArg Cob3l.of (T.smoothing_eq_overState s')) =
      eqToHom (congrArg Cob3l.of (T.smoothing_eq_overState s)) ≫
        Cob3l.homMk
          (T.arcs.map fun c => crossingCob true (T.overState s c) (T.overState s' c)) :=
  Cob3l.homMk_comp_eqToHom (T.sigma_cubeCob s s') (T.smoothing_eq_overState s)
    (T.smoothing_eq_overState s')

end TangleDiagram

end BarNatan
