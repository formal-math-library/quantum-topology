/-
The first piece of the hierarchy of a knot.
-/
import Canon.Bridge.Proofs.Sutured.Hierarchy.TautStart
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Recursion.Demotion
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Start.Exterior
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Start.FirstPiece

/-!
# Where the hierarchy of a knot starts

The exterior of a knot cut along a Seifert surface of least genus, with the suture not to be
filled, is a taut piece from which the induction along the hierarchy starts.

## Main results

* `Canon.Sutured.exists_taut_piece_of_seifertSurface`
* `Canon.Sutured.IsSurfaceExterior.eventually_exists_taut_unfilled`
-/

noncomputable section

open Set Metric Function Filter Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

/-- The exterior of a knot cut along a surface of least genus is, for every small width, a taut
piece with connected edge, one suture and nothing to fill. -/
theorem IsSurfaceExterior.eventually_exists_taut_unfilled {K : Knot} {F : SeifertSurface K.1}
    {τ : Circle × ℂ → EuclideanSpace ℝ (Fin 3)} {E : Piece SphereThree} {φ : SphereThree → ℂ}
    (hX : IsSurfaceExterior F τ E φ) {h : ℕ} (hh : K.1.HasSeifertGenus h) (hF : F.HasGenus h) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ P₀ : Piece SphereThree,
      E.IsAdmissibleWidth φ ε ∧ P₀.height = E.cutHeight φ ε ∧
      (∀ x ∈ P₀.edge, (0 < P₀.sign x ↔ 0 < E.cutSign φ x) ∧
        (P₀.sign x = 0 ↔ E.cutSign φ x = 0)) ∧
      (∃ w₀ : ℂ, 1 < ‖w₀‖ ∧ ‖w₀‖ < 2 ∧
        P₀.sutures = range fun z => toSphereThree (τ (z, w₀))) ∧
      P₀.IsTaut ∧ IsConnected P₀.edge ∧ P₀.sutures.Nonempty ∧ P₀.filled = ∅ := by
  filter_upwards [hX.eventually_exists_firstPiece] with ε hε
  obtain ⟨P₁, hadm, hheight, hsign, hfill, ⟨w, hw1, hw2, hsut⟩, hE, hb⟩ := hε
  have hne : P₁.sutures.Nonempty := hsut ▸ ⟨_, 1, rfl⟩
  let P₀ : Piece SphereThree :=
    { P₁ with
      filled := ∅
      filled_subset := empty_subset _
      filled_components := fun x hx => hx.elim }
  have hd : IsDemotion P₁ P₀ :=
    ⟨rfl, rfl, empty_subset _, fun hle => (hle (hfill.symm.subset hne.some_mem)).elim⟩
  exact ⟨P₀, hadm, hheight, hsign, ⟨w, hw1, hw2, hsut⟩,
    hd.isTaut (hX.isTaut_of_cut hh hF hadm hheight hsign hsut hb), hE, hne, rfl⟩

/-- A Seifert surface of least genus gives a taut piece from which the hierarchy starts. -/
theorem exists_taut_piece_of_seifertSurface {K : Knot} (F : SeifertSurface K.1) {h : ℕ}
    (hh : K.1.HasSeifertGenus h) (hF : F.HasGenus h) :
    ∃ (τ : Circle × ℂ → EuclideanSpace ℝ (Fin 3)) (E : Piece SphereThree) (φ : SphereThree → ℂ)
      (ε : ℝ) (P₀ : Piece SphereThree),
      IsSurfaceExterior F τ E φ ∧ E.IsAdmissibleWidth φ ε ∧ P₀.height = E.cutHeight φ ε ∧
        P₀.IsTaut ∧ IsConnected P₀.edge ∧ P₀.sutures.Nonempty ∧ P₀.filled = ∅ := by
  obtain ⟨τ, E, φ, hX⟩ := exists_isSurfaceExterior F
  obtain ⟨ε, P₀, hadm, hheight, -, -, hrest⟩ := (hX.eventually_exists_taut_unfilled hh hF).exists
  exact ⟨τ, E, φ, ε, P₀, hX, hadm, hheight, hrest⟩

end Canon.Sutured
