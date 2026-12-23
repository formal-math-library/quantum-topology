/-
The points of bounded loops in the lattice ambient varieties.
-/
import Canon.LanglandsStatement.Satake.LatticeAmbient
import Canon.Lemmas.AlgebraicGeometry.Grassmannian.SpanPoint

/-!
# Loops of bounded level and their points

A loop of level `N` gives in each representation a lattice between `tᴺ Λ₀` and `t⁻ᴺ Λ₀`, so a
point of the ambient variety of level `N`.

## Main definitions

* `MatrixRealisation.IsBounded`, `MatrixRealisation.loopPoint`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace LanglandsStatement.MatrixRealisation

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)

section Loop

variable {K : Type u} [Field K] [Algebra k K]

/-- A loop `g` has level `N` when `tᴺ Λ₀ ⊆ ρ(g) Λ₀ ⊆ t⁻ᴺ Λ₀` in every representation: the
entries of the matrices of `g` and of its inverse have no term of degree below `-N`.

See more: zhu-intro-affine-grassmannians p.8 -/
def IsBounded (N : ℕ) (g : LoopGroup k H K) : Prop :=
  ∀ (j : Fin ρ.count) (a b : Fin (ρ.size j)) (n : ℤ), n < -N →
    (g.val.ofConv (ρ.coeff j a b)).coeff n = 0 ∧
      (g.val.ofConv (HopfAlgebra.antipode k (ρ.coeff j a b))).coeff n = 0

/-- The image in `t⁻ᴺ Λ₀ / tᴺ Λ₀` of the lattice `ρ(g) Λ₀`: the span of the images of the
vectors `tⁱ ρ(g) e_b`. -/
def window (N : ℕ) (g : LoopGroup k H K) (j : Fin ρ.count) : Submodule K (ρ.Slots j N → K) :=
  Submodule.span K (Set.range fun bi : Fin (ρ.size j) × ℕ => fun p : ρ.Slots j N =>
    (ρ.matrix g j p.down.1 bi.1).coeff ((p.down.2.1 : ℤ) - N - bi.2))

theorem finrank_window_lt (N : ℕ) (g : LoopGroup k H K) (j : Fin ρ.count) :
    Module.finrank K (ρ.window N g j) < Fintype.card (ρ.Slots j N) + 1 := by
  refine Nat.lt_succ_of_le ((Submodule.finrank_le _).trans ?_)
  simp

/-- The point of a subspace in the disjoint union of the Grassmannians: that of any frame of it,
all frames giving the same point. -/
def subspacePoint {ι : Type u} [Fintype ι] (W : Submodule K (ι → K))
    (h : Module.finrank K W < Fintype.card ι + 1) :
    Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K))) ⟶ latticeFactor k ι :=
  Over.homMk
    (Grassmannian.chartPoint (k := k) (Grassmannian.exists_frame W).choose
        (Grassmannian.exists_frame W).choose_spec.choose
        (Grassmannian.exists_frame W).choose_spec.choose_spec.1 ≫
      Sigma.ι (fun d : Fin (Fintype.card ι + 1) => (grassmannianScheme k ι d).left) ⟨_, h⟩)
    (by
      dsimp only [latticeFactor, grassmannianScheme, Over.mk_left, Over.mk_hom]
      erw [Category.assoc, Sigma.ι_desc]
      exact Grassmannian.point_toBase (k := k) (A := K) _ _ _ _)

/-- The point in the ambient of level `N` of a loop of level `N`: its lattices in the
representations, as subspaces of `t⁻ᴺ Λ₀ / tᴺ Λ₀`.

See more: zhu-intro-affine-grassmannians p.8
Convention: for a loop that is not of level `N` the images of the lattices in the windows are taken, a default that is not used. -/
def loopPoint (N : ℕ) (g : LoopGroup k H K) :
    Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K))) ⟶ ρ.latticeAmbient N k :=
  Pi.lift fun j => subspacePoint (ρ.window N g j) (ρ.finrank_window_lt N g j)

end Loop

end LanglandsStatement.MatrixRealisation

end
