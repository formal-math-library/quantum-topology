import Canon.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

universe u

noncomputable section

namespace FundamentalGroup.Concat.FurtherChecks

open FundamentalGroup.Concat

variable {X : Type u} [TopologicalSpace X] {x : X}

/-- Every element of `π₁(X, x)` (`FundamentalGroup.Concat X x`, module
`Canon.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup`) is the class `mk f` of a loop `f`
at `x`: the class map `mk : Path x x → Concat X x` is surjective.

Original citation: Hatcher, Algebraic Topology, p. 26.
See more: Møller, The fundamental group and covering spaces, arXiv:1106.5650, Definition 1.4;
Lackenby, Topology and Groups, Definition / Theorem III.3; Perrone, Notes on Category Theory,
arXiv:1912.10642.
Catalogue: ht-def-fundamental-group. -/
theorem mk_surjective : Function.Surjective (mk : Path x x → Concat X x) := by
  intro p
  induction p using MulOpposite.rec' with | h p =>
  induction p using Path.Homotopic.Quotient.ind with | mk f =>
  exact ⟨f, rfl⟩

/-- Two loops at `x` have the same class in `π₁(X, x)` (`FundamentalGroup.Concat X x`, module
`Canon.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup`) exactly when they are
path-homotopic.

Original citation: Hatcher, Algebraic Topology, p. 26.
See more: Møller, The fundamental group and covering spaces, arXiv:1106.5650, Definition 1.4;
Lackenby, Topology and Groups, Definition / Theorem III.3; Perrone, Notes on Category Theory,
arXiv:1912.10642.
Catalogue: ht-def-fundamental-group. -/
theorem mk_eq_mk_iff_homotopic (f g : Path x x) : mk f = mk g ↔ f.Homotopic g := by
  rw [← Path.Homotopic.Quotient.eq]
  exact MulOpposite.op_inj

/-- The fibre of the class map `mk : Path x x → Concat X x` of `π₁(X, x)` (module
`Canon.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup`) through the class of a loop `f`
is exactly the path-homotopy class of `f`.

Original citation: Hatcher, Algebraic Topology, p. 26.
See more: Møller, The fundamental group and covering spaces, arXiv:1106.5650, Definition 1.4;
Lackenby, Topology and Groups, Definition / Theorem III.3; Perrone, Notes on Category Theory,
arXiv:1912.10642.
Catalogue: ht-def-fundamental-group. -/
theorem mk_preimage_mk (f : Path x x) :
    mk ⁻¹' {mk f} = {g : Path x x | g.Homotopic f} := by
  ext g
  exact mk_eq_mk_iff_homotopic g f

/-- `π₁(X, x)` (`FundamentalGroup.Concat X x`, module
`Canon.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup`) is in bijection with the set
`Path.Homotopic.Quotient x x` of path-homotopy classes of loops at `x`, by a bijection that sends
the class `mk f` of a loop to the path-homotopy class of `f`.

Original citation: Hatcher, Algebraic Topology, p. 26.
See more: Møller, The fundamental group and covering spaces, arXiv:1106.5650, Definition 1.4;
Lackenby, Topology and Groups, Definition / Theorem III.3; Perrone, Notes on Category Theory,
arXiv:1912.10642.
Catalogue: ht-def-fundamental-group. -/
theorem exists_equiv_quotient :
    ∃ e : Concat X x ≃ Path.Homotopic.Quotient x x,
      ∀ f : Path x x, e (mk f) = Path.Homotopic.Quotient.mk f :=
  ⟨MulOpposite.opEquiv.symm, fun _ => rfl⟩

end FundamentalGroup.Concat.FurtherChecks

end
