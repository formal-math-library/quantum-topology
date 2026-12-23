import Canon.Lemmas.DerivedGeometry.SupportConditions.DoubledSpec
import Canon.Lemmas.DerivedGeometry.SupportConditions.NaturalConditions

/-!
# Two points of the line and charts at a doubled point

The algebra `ℚ[t, ε]` with `dε = t² - t` is the intersection of the line with zero at two points:
each gives a map of `H₀` to `ℚ`, and at each some functional on the classes of degree two is not
zero.  In the prestack with two identity points an edge from one to the other and the identity
of the latter are the sides of a triangle.

## Main definitions

* `DerivedGeometry.DG.twoPointAlgebra` and its evaluations `twoPointEval`.
-/

universe u

open CategoryTheory Simplicial Opposite CommDGAlgCat DerivedGeometry.DGModule Polynomial

noncomputable section

namespace DerivedGeometry

namespace DG

/-- The algebra `ℚ[t, ε]` over `ℚ[t]` with `|ε| = 1` and `dε = t² - t`. -/
def twoPointAlgebra : {R : CommDGAlgCat.{0} (Polynomial ℚ) // IsSemifree R} :=
  ⟨CommDGAlgCat.adjoinOdd (algebraMap (Polynomial ℚ) (zeroCycles (groundAlgebra (Polynomial ℚ)))
      (X * X - X)),
    IsSemifree.adjoinOdd (isSemifree_groundAlgebra _) _⟩

/-- The value of a cycle of degree zero at a point of the line. -/
def twoPointCycleEval (a : ℚ) : zeroCycles twoPointAlgebra.1 →+* ℚ where
  toFun x := Polynomial.eval a
    (show Polynomial ℚ from
      (show CommDGAlgCat.OddExtension (groundAlgebra (Polynomial ℚ)) from x.1).fst)
  map_one' := Polynomial.eval_one
  map_mul' _ _ := Polynomial.eval_mul
  map_zero' := Polynomial.eval_zero
  map_add' _ _ := Polynomial.eval_add

/-- Evaluation of `H₀` at a root of `t² - t`. -/
def twoPointEval (a : ℚ) (ha : a * a - a = 0) : zeroHomology twoPointAlgebra.1 →+* ℚ :=
  Ideal.Quotient.lift (zeroBoundaries twoPointAlgebra.1) (twoPointCycleEval a) fun x hx => by
    obtain ⟨(y : CommDGAlgCat.OddExtension (groundAlgebra (Polynomial ℚ))), -, hy⟩ := hx
    let s : Polynomial ℚ := CommDGAlgCat.degreeSign (groundAlgebra (Polynomial ℚ)) y.snd
    have h : (0 : Polynomial ℚ) + s * (X * X - X) =
        (show CommDGAlgCat.OddExtension (groundAlgebra (Polynomial ℚ)) from x.1).fst :=
      congrArg CommDGAlgCat.OddExtension.fst hy
    exact (congrArg (Polynomial.eval a) h).symm.trans (by simp [ha])

theorem twoPointEval_algebraMap (a : ℚ) (ha : a * a - a = 0) (p : Polynomial ℚ) :
    twoPointEval a ha (algebraMap (Polynomial ℚ) (zeroHomology twoPointAlgebra.1) p) =
      p.eval a := by
  rw [← (toZeroHomology twoPointAlgebra.1).commutes]
  show Polynomial.eval a (p • (1 : Polynomial ℚ)) = p.eval a
  rw [smul_eq_mul, mul_one]

/-- At either point some functional on the classes of degree two is not zero. -/
theorem exists_functional_twoPointAlgebra (a : ℚ) (ha : a * a - a = 0) :
    ∃ (A : DegreeTwoClass twoPointAlgebra.1 →+ ℚ) (ξ : DegreeTwoClass twoPointAlgebra.1),
      (∀ r η, A (r • η) = twoPointEval a ha r * A η) ∧ A ξ ≠ 0 := by
  obtain ⟨l, hl⟩ := exists_linearMap_parameterClass
    (FreeGenerators.nonempty_of_isSemifree twoPointAlgebra.2).some parameterDerivative
    (CommDGAlgCat.oddGenerator_mem _) (c := X * X - X) ((CommDGAlgCat.d_oddGenerator _).trans
      ((CommDGAlgCat.toAdjoinOdd _).hom.toAlgHom.commutes (X * X - X)))
  refine ⟨(twoPointEval a ha).toAddMonoidHom.comp l.toAddMonoidHom,
    baseClass twoPointAlgebra parameterDerivative, fun r η => ?_, ?_⟩
  · show twoPointEval a ha (l (r • η)) = _
    rw [map_smul, smul_eq_mul, map_mul]
    rfl
  · show twoPointEval a ha (l (baseClass twoPointAlgebra parameterDerivative)) ≠ 0
    rw [show l (baseClass twoPointAlgebra parameterDerivative) = _ from hl, map_neg,
      twoPointEval_algebraMap]
    show -(Polynomial.derivative (X * X - X : Polynomial ℚ)).eval a ≠ 0
    rw [show (Polynomial.derivative (X * X - X : Polynomial ℚ)).eval a = a + a - 1 by simp,
      neg_ne_zero]
    intro h
    have : a = 1 / 2 := by linarith
    subst this
    norm_num at ha

end DG

namespace Prestack

variable {k : Type u} [CommRing k] (R : {R : CommDGAlgCat.{u} k // IsSemifree R})

/-- The edge of the identity of the algebra is that of the identity of either point. -/
theorem algebraEdge_id_doubledPoint (b : Bool) :
    (algebraEdge (R := R) (S := R) (𝟙 R.1)).edge =
      (dgPoints.algebra (doubledSpec R)).app _ (SSet.Edge.id (doubledPoint R b)).edge := by
  rw [SSet.Edge.id_edge, SSet.σ_naturality_apply (dgPoints.algebra (doubledSpec R))]
  have hid : algebraMapHom (R := R) (S := R) (𝟙 R.1) = 𝟙 (show (semifreeAlgebras k).Obj from R) :=
    Subtype.ext (NatTrans.ext (funext fun _ => CommDGAlgCat.tensorMap_id))
  rw [algebraEdge, hid]
  let R' : (semifreeAlgebras k).Obj := R
  exact (congrArg SSet.Edge.edge ((congrArg
    (fun e : SSet.Edge (nerveEquiv.symm R') (nerveEquiv.symm R') =>
      e.map (CoherentNerve.ofNerve (semifreeAlgebras k).Obj))
    (nerve.edgeMk_id R')).trans (SSet.Edge.map_id _ _))).trans (SSet.Edge.id_edge _)

/-- An identity edge between the two affines and the identity of the second are the sides of a
triangle whose long side is that edge. -/
theorem exists_triangle_doubledVertex :
    ∃ e : SSet.Edge (doubledVertex R false) (doubledVertex R true),
      (algebraEdge (R := R) (S := R) (𝟙 R.1)).edge =
          (smoothPoints.algebra (doubledSpec R)).app _ e.edge ∧
        ∃ τ : (dgPoints (doubledSpec R) : SSet.{u + 1}) _⦋2⦌,
          (dgPoints (doubledSpec R) : SSet.{u + 1}).δ 2 τ = e.edge.1 ∧
            (dgPoints (doubledSpec R) : SSet.{u + 1}).δ 0 τ =
              (SSet.Edge.id (doubledPoint R true)).edge ∧
              (dgPoints (doubledSpec R) : SSet.{u + 1}).δ 1 τ = e.edge.1 := by
  obtain ⟨e, he⟩ := exists_edge_doubledVertex R false true
  refine ⟨e, he, (dgPoints (doubledSpec R) : SSet.{u + 1}).σ 1 e.edge.1, ?_, ?_, ?_⟩
  · exact SSet.δ_comp_σ_succ_apply (i := (1 : Fin 2)) e.edge.1
  · refine Eq.trans ?_ (SSet.Edge.id_edge _).symm
    refine (SSet.δ_comp_σ_of_le_apply (n := 0) (i := 0) (j := 0) le_rfl e.edge.1).trans ?_
    exact congrArg _ (congrArg Subtype.val e.tgt_eq)
  · exact SSet.δ_comp_σ_self_apply (i := (1 : Fin 2)) e.edge.1

end Prestack

end DerivedGeometry

end
