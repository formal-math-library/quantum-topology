/-
The state of a movie of surfaces from the presentations of one knot to those of another.
-/
import Canon.KnotFloer.TorsionCobordism.Proofs.CobordismLevel
import Canon.Lemmas.Grid.Torsion.LevelInvariance
import Canon.Lemmas.Grid.Torsion.MovieBirthStep
import Canon.Lemmas.Grid.Torsion.MovieSaddle
import Canon.Lemmas.Grid.Torsion.PartitionMovieState

/-!
# The state along a connected movie between knots

Along a connected movie of plane diagrams from a diagram of a knot to that of another every level
has, for the clusters of its components, the state of a movie of surfaces over a fixed
presentation of the first knot.

## Main results

* `KnotFloer.exists_levelMovieState_of_cobordismMovie`: the state at the top, with the number of
  deaths and the power.
-/

open scoped Manifold
open Function Finset MonomialGenerators
open Grid Grid.Diagram

namespace KnotFloer

/-- **The state at the top of a connected movie.** -/
theorem exists_levelMovieState_of_cobordismMovie (M : Diagram.PlaneMovie) (hM : M.IsConnected)
    {D₀ D₁ : Diagram.PlaneDiagram 1} (h0 : M.level 0 = ⟨1, D₀⟩)
    (hN : M.level (Fin.last M.length) = ⟨1, D₁⟩)
    {k₀ k₁ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hD₀ : D₀.IsDiagramOf k₀) (hD₁ : D₁.IsDiagramOf k₁) {n₀ : ℕ} {G₀ : Grid.Diagram n₀}
    {c₀ : Fin n₀} (h₀ : G₀.PresentsAt ![c₀] k₀.toSphere)
    {g : Module.End (ZMod 2) (G₀.collapsedHomology ![c₀])}
    (hg : IsInduced G₀ ![c₀] G₀ ![c₀] (G₀.oneXOp univ) g) :
    ∃ d k : ℕ, d ≤ Nat.card {i // ∃ a, ∀ b, ¬ (M.step i).Rel a b} ∧ (k : ℤ) = d - M.euler ∧
      ∀ (n : ℕ) (G : Grid.Diagram n) (start : Fin 1 → Fin n),
        G.PresentsAt start k₁.toSphere → ∀ e : G.Component ≃ Fin 1,
          ∃ cl : Fin 1 → Option (Fin 0),
            LevelMovieState (G₀.collapsedVar ![c₀]) g G (fun c => e (G.comp c)) start cl d k := by
  refine (exists_of_cobordismMovie M hM h0 hN hD₀ hD₁
    (Q := fun _ _ G lab m cl d k =>
      PartitionMovieState (G₀.collapsedVar ![c₀]) g G lab m cl d k)
    ?base ?birth ?death ?mergeClusters ?mergeWithin ?split).elim ?top
  case top =>
    rintro d ⟨k, hd, hk, cl, h⟩
    exact ⟨d, k, hd, hk, fun n G start hG e => (h n G start hG e).exists_levelMovieState⟩
  case base =>
    intro n G start hG e
    obtain ⟨e₀, he₀⟩ := h₀.exists_labelling
    have hm := lMoveEquiv_of_presentsAt k₀.toSphere G₀ G ![c₀] start h₀ hG
      (fun a => e₀ (G₀.comp a)) (fun a => e (G.comp a)) (fun _ => Subsingleton.elim _ _) he₀
      (fun _ => Subsingleton.elim _ _) fun _ => Subsingleton.elim _ _
    have hs : LevelMovieState (G₀.collapsedVar ![c₀]) g G₀ (fun a => e₀ (G₀.comp a)) ![c₀]
        (fun _ => none : Fin 1 → Option (Fin 0)) 0 0 := levelMovieState_base _ hg
    exact ((levelEquiv_of_lMoveEquiv hm e₀ (fun _ => rfl) e (fun _ => rfl) he₀
      fun _ => Subsingleton.elim (α := Fin 1) _ _).levelMovieState e₀ (fun _ => rfl) hs).partitionMovieState _
  case birth =>
    intro n n' l G G' lab lab' j₀ hb e he e' he' m hm m' hm' cl c d k hc hQ
    exact hQ.birth j₀ hc fun c hc hs => hb.levelMovieState_birth e he e' he' hm hm' (hc none) hs
  case death =>
    intro n n' l G G' lab lab' j₀ hb e he e' he' m hm m' hm' cl i d k hi hQ
    exact hQ.death j₀ hi fun c _ hs => hb.levelMovieState_death e he e' he' hm hm' hs
  case mergeClusters =>
    intro n n' l G G' lab lab' π hb hπ e he e' he' m hm m' hm' cl cl' p q d k hpq hπpq hne hcl hQ
    exact hQ.mergeClusters hπ hpq hπpq hne hcl fun c p r x c' hpr hπpr hr hne hc hs =>
      hb.levelMovieState_mergeClusters e he e' he' hm hm' hpr hπpr hr hne hc hs
  case mergeWithin =>
    intro n n' l G G' lab lab' π hb hπ e he e' he' m hm m' hm' cl' d k hQ
    exact PartitionMovieState.mergeWithin hπ hQ fun c hs =>
      hb.levelMovieState_mergeWithin e he e' he' hm hm' hs
  case split =>
    intro n n' l G G' lab lab' π hb hπ e he e' he' m hm m' hm' cl d k hQ
    exact hQ.split hπ fun c hs => hb.levelMovieState_split e he e' he' hm hm' hs

end KnotFloer
