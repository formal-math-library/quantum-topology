import Canon.Algebra.Vertex.FreeBoson.Basic

namespace FreeBoson

/-- The Kosterlitz–Thouless radius `R = (1/2)√2` of the compactified boson, in the normalisation
where the momenta are `(n/R + mR/2, n/R - mR/2)` and `R ∼ 2/R` (self-dual radius `√2`). Its dual
radius is `2√2`. This is the source's representative: the second candidate multicritical point of
the gaussian line, not the self-dual point `√2`.
See more: Dijkgraaf thesis, §6.1.1, p. 94, prose.
Catalogue: qt-con-kosterlitz-thouless-point-of-the-c-1-compactified-boson. -/
noncomputable def kosterlitzThoulessRadius : ℝ := Real.sqrt 2 / 2

/-- The Kosterlitz–Thouless point: the gaussian model (the boson compactified on a circle) of
radius `R = (1/2)√2`, as a point of the moduli space `c1ModuliSpace` of known `c = 1` theories.
It lies on the gaussian half-line, at the representative `max R (2/R) = 2√2`. It is the second
candidate multicritical point of the gaussian line, associated with the Kosterlitz–Thouless
transition.
See more: Dijkgraaf, thesis, §6.1.1, p. 94.
Catalogue: qt-con-kosterlitz-thouless-point-of-the-c-1-compactified-boson. -/
noncomputable def kosterlitzThoulessPoint : c1ModuliSpace :=
  ⟨gaussianPoint kosterlitzThoulessRadius,
    Set.mem_union_left _ (Set.mem_union_left _
      ⟨_, by unfold kosterlitzThoulessRadius; positivity, rfl⟩)⟩

/-- The momentum lattice `Γ_R = {(n/R + mR/2, n/R - mR/2)}` of the compactified boson at the
Kosterlitz–Thouless radius `R = (1/2)√2`, i.e. the charges `(p, p̄) = (n√2 + m√2/4, n√2 - m√2/4)`
of its vertex operators. It contains the electric marginal charges `±(√2, √2)` and the magnetic
marginal charges `±(√2, -√2)`.
See more: Dijkgraaf thesis, §6.1.1, p. 94, prose.
Catalogue: qt-con-kosterlitz-thouless-point-of-the-c-1-compactified-boson. -/
noncomputable def kosterlitzThoulessLattice : AddSubgroup (ℝ × ℝ) :=
  momentumLattice kosterlitzThoulessRadius

end FreeBoson
