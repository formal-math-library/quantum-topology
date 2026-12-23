import Canon.Lemmas.KLR.Basic

/-!
# Khovanov–Lauda–Rouquier algebras as graded algebras

The instances that make `KLRAlgebra Q ν` a `ℤ`-graded algebra, for a homogeneous matrix `Q`
and in particular for the matrix of a simple graph.
-/

universe u v

namespace KLRAlgebra

variable {I : Type u} {k : Type v} [CommRing k]

/-- The matrix of a simple graph is homogeneous for the form of the graph. -/
theorem isHomogeneous_graph (G : SimpleGraph I) :
    IsHomogeneous (graphForm G) (graphDatum (k := k) G) := by
  classical
  intro i j hij m hm
  rw [MvPolynomial.mem_support_iff] at hm
  unfold graphDatum at hm
  unfold graphForm
  simp only [if_neg hij, if_neg hij.symm, if_true] at hm ⊢
  by_cases h : G.Adj i j
  · simp only [if_pos h, if_pos h.symm, MvPolynomial.coeff_add, MvPolynomial.coeff_X] at hm ⊢
    by_cases h0 : Finsupp.single 0 1 = m
    · subst h0; simp
    · by_cases h1 : Finsupp.single 1 1 = m
      · subst h1; simp
      · simp [h0, h1] at hm
  · have h' : ¬ G.Adj j i := fun h2 => h h2.symm
    simp only [if_neg h, if_neg h', MvPolynomial.coeff_one] at hm ⊢
    by_cases h0 : 0 = m
    · subst h0; simp
    · simp [h0] at hm

instance instFactIsHomogeneousGraph (G : SimpleGraph I) :
    Fact (IsHomogeneous (graphForm G) (graphDatum (k := k) G)) :=
  ⟨isHomogeneous_graph G⟩

/-- For a homogeneous matrix `Q`, the degrees `deg 1_i = 0`, `deg x_{a,i} = i_a · i_a`,
`deg τ_{a,i} = -(i_a · i_{a+1})` make `R(ν)` a `ℤ`-graded algebra. -/
noncomputable instance instGradedAlgebra (c : I → I → ℤ) (Q : I → I → MvPolynomial (Fin 2) k)
    (ν : Multiset I) [h : Fact (IsHomogeneous c Q)] : GradedAlgebra (grading c Q ν) :=
  gradedAlgebra h.out

end KLRAlgebra
