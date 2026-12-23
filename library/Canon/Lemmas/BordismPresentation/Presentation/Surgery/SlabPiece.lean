/-
The elementary pieces of Morse functions with one critical point.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Surgery.UpperDisc

/-!
# Pieces of slabs

A piece on a class is the piece of a Morse function with one critical point on a representative
when it has the index of that point and its circle is, above the critical value, the small circle
of an up disc; for index two the same is asked of the opposite function and the incoming end.
This file fixes the notion and proves that it is carried along maps and that in the class of a
diffeomorphism the two ends are homotopic along it.

## Main definitions

* `BordismPresentation.Surgery.IsSlabPiece W f p P`: the piece `P` is that of `f` at `p`.

## Main results

* `BordismPresentation.Surgery.IsUpperCircle.comp`: upper circles along maps.
* `BordismPresentation.Surgery.exists_homotopy_ends_of_mk_eq_ofDiffeo`: the ends of a bordism in
  the class of a diffeomorphism.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric CategoryTheory BordismB

noncomputable section

namespace BordismPresentation.Surgery

section Circles

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {W : Type*} [TopologicalSpace W] [ChartedSpace H W] {f : W → ℝ} {p : W} {σ : C(Circle, W)}

/-- Adding a constant keeps upper circles. -/
theorem IsUpperCircle.add_const (h : IsUpperCircle I f p σ) (s : ℝ) :
    IsUpperCircle I (fun x => f x + s) p σ := by
  obtain ⟨δ, hδ, hev⟩ := h
  exact ⟨δ, hδ.add_const s, hev.mono fun r ⟨a, ha, ha'⟩ =>
    ⟨a, ha, ha'.mono fun x (hx : f p < f x) => by
      show f p + s < f x + s
      linarith⟩⟩

/-- A continuous map, differentiable at the point, carries upper circles of the function pulled
back to upper circles. -/
theorem IsUpperCircle.comp {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {V : Type*} [TopologicalSpace V]
    [ChartedSpace H' V] {F : V → ℝ} (j : C(W, V)) (h : IsUpperCircle I (F ∘ j) p σ)
    (hj : MDifferentiableAt I J j p) : IsUpperCircle J F (j p) (j.comp σ) := by
  obtain ⟨δ, hδ, hev⟩ := h
  refine ⟨j ∘ δ, hδ.comp hj (Eventually.of_forall fun _ => j.continuous.continuousAt),
    hev.mono fun r ⟨a, ha, ha'⟩ => ⟨j.comp a, fun u => congrArg j (ha u), ?_⟩⟩
  exact ha'.map j fun x hx => hx

end Circles

variable {L M : ClosedOrientedManifold 2}

/-- The piece `P` on the class `x` is the piece of the function `f` at `p` on the representative
`W`: its index is that of `p`, its outgoing circle is an upper circle of `f` and its incoming one
an upper circle of `-f`. -/
structure IsSlabPiece {x : L ⟶ M} (W : BordismB L M) (f : W.carrier → ℝ) (p : W.carrier)
    (P : Piece x) : Prop where
  /-- The bordism represents the class. -/
  eq_mk : x = Hom.mk W
  /-- The index of the piece is that of the point. -/
  hasIndexAt : HasIndexAt (𝓡∂ (2 + 1)) f p P.index (3 - P.index)
  /-- The circle of a piece of index two. -/
  inCircle : ∀ γ ∈ P.inCircle, IsUpperCircle (𝓡∂ (2 + 1)) (fun x => -f x) p (W.inEnd.comp γ)
  /-- The circle of a piece of index one. -/
  outCircle : ∀ γ ∈ P.outCircle, IsUpperCircle (𝓡∂ (2 + 1)) f p (W.outEnd.comp γ)

/-- The piece is also the piece of the function shifted by a constant. -/
theorem IsSlabPiece.add_const {x : L ⟶ M} {W : BordismB L M} {f : W.carrier → ℝ} {p : W.carrier}
    {P : Piece x} (h : IsSlabPiece W f p P) (s : ℝ) :
    IsSlabPiece W (fun y => f y + s) p P where
  eq_mk := h.eq_mk
  hasIndexAt := ⟨h.hasIndexAt.1.imp fun _ hδ => hδ.add_const s,
    h.hasIndexAt.2.imp fun _ hδ => by
      simpa only [neg_add] using hδ.add_const (-s)⟩
  inCircle γ hγ := by
    simpa only [neg_add] using (h.inCircle γ hγ).add_const (-s)
  outCircle γ hγ := (h.outCircle γ hγ).add_const s

open scoped unitInterval in
/-- In a bordism in the class of a diffeomorphism `g` the incoming end is homotopic to the
outgoing end after `g`. -/
theorem exists_homotopy_ends_of_mk_eq_ofDiffeo {m : ℕ} {L M : ClosedOrientedManifold m}
    {W : BordismB L M} (g : L.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ M.carrier)
    (hg : L.orientation.Preserves M.orientation g)
    (h : (Hom.mk W : L ⟶ M) = Hom.ofDiffeo g hg) :
    W.inEnd.Homotopic (W.outEnd.comp (g.toHomeomorph : C(L.carrier, M.carrier))) := by
  obtain ⟨ψ, -, ⟨ε, hε, hin⟩, ε', hε', hout⟩ := Hom.mk_eq_mk_iff.1 h
  have h0 : (Manifold.halfLineMk 0).1 0 = 0 := Manifold.halfLineCoord_mk_of_nonneg le_rfl
  have hp : ∀ t : I, (projIcc (0 : ℝ) 1 zero_le_one t) = t := fun t => projIcc_of_mem _ t.2
  let K : C(I × L.carrier, W.carrier) :=
    ⟨fun q => ψ.symm ((cylinderDiffeomorph L).symm (q.1, q.2)),
      ψ.symm.continuous.comp (cylinderDiffeomorph L).symm.continuous⟩
  have hi : ∀ x, ψ (W.inEnd x) = (cylinderDiffeomorph L).symm ((0 : I), x) := fun x => by
    refine (hin (Manifold.halfLineMk 0, x) (by rw [h0]; exact hε)).trans ?_
    show cylinderInCollar L.carrier (Manifold.halfLineMk 0, x) = ((0 : I), x)
    simp only [cylinderInCollar, collarProfile,
      show Manifold.halfLineCoord (Manifold.halfLineMk 0) = 0 from h0, zero_div]
    exact Prod.ext (hp 0) rfl
  have ho : ∀ x, ψ (W.outEnd (g x)) = (cylinderDiffeomorph L).symm ((1 : I), x) := fun x => by
    refine (hout (Manifold.halfLineMk 0, g x) (by rw [h0]; exact hε')).trans ?_
    show cylinderOutCollar L.carrier (Manifold.halfLineMk 0, g.symm (g x)) = ((1 : I), x)
    simp only [cylinderOutCollar, collarProfile,
      show Manifold.halfLineCoord (Manifold.halfLineMk 0) = 0 from h0, zero_div, sub_zero,
      g.symm_apply_apply]
    exact Prod.ext (hp 1) rfl
  exact ⟨⟨K, fun x => ψ.symm_apply_apply (W.inEnd x) ▸ congrArg ψ.symm (hi x).symm,
    fun x => ψ.symm_apply_apply (W.outEnd (g x)) ▸ congrArg ψ.symm (ho x).symm⟩⟩

end BordismPresentation.Surgery
