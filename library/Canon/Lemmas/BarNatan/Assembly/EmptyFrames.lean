/-
Movies of the empty diagram that present the same cobordism as the movie without steps.
-/
import Canon.BarNatan.TangleIsotopy

/-!
# Movies of the empty diagram

A movie that begins and ends with the empty diagram presents a closed surface.  If it presents the
same cobordism as the movie without steps, then this surface is empty, and so are its frames.

## Main results

* `BarNatan.TangleMovie.isEmpty_of_areIsotopic_nil`: the frame before the last step is empty.
-/

open Diagram
open scoped Manifold ContDiff

namespace Knot

variable {X : Σ P : PD, P.Orientation} (F : Frame X)

/-- A frame without components shows the empty code. -/
theorem Frame.code_eq_zero (h : F.n = 0) : X.1.numCrossings = 0 ∧ X.1.loops = 0 := by
  have h0 : IsEmpty (Fin F.n) := by rw [h]; infer_instance
  exact ⟨not_not.1 fun hc => h0.elim (F.comp (⟨0, Nat.pos_of_ne_zero hc⟩, 0)),
    not_not.1 fun hl => h0.elim (F.loop ⟨0, Nat.pos_of_ne_zero hl⟩).1⟩

/-- A frame of the empty code has no components. -/
theorem Frame.n_eq_zero (hc : X.1.numCrossings = 0) (hl : X.1.loops = 0) : F.n = 0 := by
  by_contra h
  refine absurd (F.loop.symm ⟨⟨0, Nat.pos_of_ne_zero h⟩, fun θ hθ => ?_⟩).2 (by omega)
  obtain ⟨c, -⟩ := F.isMarking.2.2.2.2.1.2.2 hθ
  exact absurd c.2 (by omega)

/-- Two cobordisms of which the second one begins at a link with a component make up a surface with
a point. -/
theorem LinkCobordism.nonempty_carrier_stack {n₀ n₁ n₂ : ℕ}
    {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
    {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
    {L₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₂}
    (S : LinkCobordism L₀ L₁) (E : LinkCobordism L₁ L₂) (h : n₁ ≠ 0) :
    (S.stack E).carrier.Nonempty := by
  obtain ⟨ε, hε, hbot⟩ := E.bottom'
  refine ⟨(L₁ ⟨0, Nat.pos_of_ne_zero h⟩ 0, 1 / 2), Or.inr ⟨le_rfl, ?_⟩⟩
  have h1 : (2 * (1 / 2) - 1 : ℝ) = 0 := by norm_num
  simp only [h1]
  exact ((hbot 0 hε).1 _).2 (Set.mem_iUnion.2 ⟨_, 0, rfl⟩)

end Knot

namespace BarNatan

/-- The movie without steps presents no surface over the empty diagram. -/
theorem Movie.carrier_eq_empty {X : OrientedTangleDiagram []} (hX : X.numCrossings = 0)
    (hl : X.arcs.loops = 0) {F₀ : Knot.Frame X.toCode} : ∀ {Y : OrientedTangleDiagram []}
      (M : Movie X Y) (_ : @Quiver.Path.length _ (tangleMovieQuiver []) _ _ M.toTangle = 0) {J}
      {F₁ : Knot.Frame Y.toCode} {S : Knot.LinkCobordism F₀.link F₁.link}
      (_ : M.toKnot.Represents F₀ J F₁ S), S.carrier = ∅
  | _, @Quiver.Path.nil _ movieQuiver _, _, J, F₁, S, h => by
    obtain ⟨-, rfl, ψ, -, -, -, hψ, -⟩ := (Knot.Movie.represents_nil _ _ _ _).1 h
    refine Set.image_eq_empty.1 (hψ.trans (Set.eq_empty_of_forall_notMem fun p hp => ?_))
    obtain ⟨i, -⟩ := Set.mem_iUnion.1 hp
    exact (Fin.cast (F₀.n_eq_zero hX hl) i).elim0
  | _, @Quiver.Path.cons _ movieQuiver _ _ _ _ _, h, _, _, _, _ => nomatch h

/-- A movie whose surface is empty has an empty frame before its last step. -/
theorem Movie.isEmpty_of_carrier_eq_empty {X : OrientedTangleDiagram []} (hX : X.numCrossings = 0)
    (hl : X.arcs.loops = 0) {F₀ : Knot.Frame X.toCode} : ∀ {Z : OrientedTangleDiagram []}
      (M : Movie X Z) {Y : OrientedTangleDiagram []} {m : TangleMovie X Y} {t : TangleStep Y Z}
      (_ : m.snoc t = M.toTangle) {J} {F₁ : Knot.Frame Z.toCode}
      {S : Knot.LinkCobordism F₀.link F₁.link} (_ : M.toKnot.Represents F₀ J F₁ S)
      (_ : S.carrier = ∅), Y.numCrossings = 0 ∧ Y.arcs.loops = 0
  | _, @Quiver.Path.nil _ movieQuiver _, _, _, _, hm, _, _, _, _, _ => nomatch hm
  | _, @Quiver.Path.cons _ movieQuiver _ _ _ (@Quiver.Path.nil _ movieQuiver _) σ, _, _, _, hm, _,
      _, _, _, _ => by
    obtain ⟨rfl, -⟩ := Quiver.Path.cons.inj hm
    exact ⟨hX, hl⟩
  | _, @Quiver.Path.cons _ movieQuiver _ _ _ (@Quiver.Path.cons _ movieQuiver _ _ _ M σ') σ, _, _,
      _, hm, _, _, S, h, hS => by
    obtain ⟨rfl, -⟩ := Quiver.Path.cons.inj hm
    obtain ⟨_, G, S₁, E, -, -, -, ψ, -, -, -, hψ, -⟩ :=
      (Knot.Movie.represents_snoc_snoc _ _ _ _ _ _ _).1 h
    refine G.code_eq_zero (not_not.1 fun hG => ?_)
    obtain ⟨p, hp⟩ := S₁.nonempty_carrier_stack E hG
    rw [← hψ, hS, Set.image_empty] at hp
    exact hp

/-- **A closed surface that is not empty.**  If a movie that begins and ends with the empty diagram
presents the same cobordism as the movie without steps, then its last step begins with the empty
diagram, too. -/
theorem TangleMovie.isEmpty_of_areIsotopic_nil {X Y : OrientedTangleDiagram []}
    (hX : X.numCrossings = 0) (hl : X.arcs.loops = 0) {m : TangleMovie X Y} {t : TangleStep Y X}
    (h : (m.snoc t).AreIsotopic (nil X)) : Y.numCrossings = 0 ∧ Y.arcs.loops = 0 := by
  generalize hm : m.snoc t = M at h
  generalize hn : nil X = N at h
  cases h with
  | @mk _ _ M M' F₀ F₁ S S' J J' h h' hS =>
    obtain ⟨ψ, -, -, -, hψ, -⟩ := hS
    exact M.isEmpty_of_carrier_eq_empty hX hl hm h (Set.image_eq_empty.1
      (hψ.trans (M'.carrier_eq_empty hX hl (hn ▸ rfl) h')))

end BarNatan
