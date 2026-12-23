import Canon.LanglandsStatement.ExponentialCrystal.Witnesses.TensorPullbacks

/-!
# The addition law of the exponential crystal

Over a ring containing `ℚ`, the pullback of the exponential crystal along a sum of functions is the
tensor product of its pullbacks along the functions.

## Main results

* `LanglandsStatement.isTensorOf_pullback_add`
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory SSet
open DerivedGeometry CommDGAlgCat InfinityCat

namespace LanglandsStatement

variable {k : Type u} [CommRing k]

section Points

variable {G G' : CommAlgCat.{u} k ⥤ Type u}

/-- The element at a dg point of the de Rham prestack of a functor. -/
def pointElement
    (y : (Prestack.dgPoints (ClassicalPrestack.ofFunctor G).deRham : SSet.{u + 1}) _⦋0⦌) :
    G.Elements :=
  (y.1.1.1.1 : ComposableArrows (ClassicalPrestack.ofFunctor G).obj 0).obj 0

/-- Dg points with the same algebra and the same element are equal. -/
theorem eq_of_pointElement_eq
    {y y' : (Prestack.dgPoints (ClassicalPrestack.ofFunctor G).deRham : SSet.{u + 1}) _⦋0⦌}
    (h₁ : y.1.2 = y'.1.2) (h₂ : pointElement y = pointElement y') : y = y' :=
  Subtype.ext (Prod.ext (Subtype.ext (Prod.ext (ComposableArrows.ext₀ h₂)
    (y.2.trans ((congrArg ((toAnimated k).app _) h₁).trans y'.2.symm)))) h₁)

/-- The element at a point of the line over a semifree algebra. -/
theorem pointElement_linePoints (p : (semifreeClasses k).Elements) :
    pointElement ((linePoints k).app (op ⦋0⦌) (nerveEquiv.symm p)) =
      (⟨(reducedSemifreePiZero k).obj p.1, p.2⟩ : (forget (CommAlgCat.{u} k)).Elements) :=
  rfl

/-- The element at the image of a dg point under a map of functors. -/
theorem pointElement_dgPointsMap (f : G ⟶ G')
    (z : (Prestack.dgPoints (ClassicalPrestack.ofFunctor G).deRham : SSet.{u + 1}) _⦋0⦌) :
    pointElement ((Prestack.dgPointsMap (ClassicalPrestack.deRhamMap
      (ClassicalPrestack.ofFunctorMap f))).app _ z) =
        (CategoryOfElements.map f).obj (pointElement z) :=
  rfl

end Points

/-- Sums of elements of equal algebras. -/
theorem elements_add {P Q : CommAlgCat.{u} k} {a b : P} {x y : Q}
    (ha : (⟨P, a⟩ : (forget (CommAlgCat.{u} k)).Elements) = ⟨Q, x⟩)
    (hb : (⟨P, b⟩ : (forget (CommAlgCat.{u} k)).Elements) = ⟨Q, y⟩) :
    (⟨P, (a + b : P)⟩ : (forget (CommAlgCat.{u} k)).Elements) = ⟨Q, (x + y : Q)⟩ := by
  cases ha
  cases hb
  rfl

/-- The point of the sum of two lifts. -/
theorem linePoints_sum {G : CommAlgCat.{u} k ⥤ Type u}
    (f g h : G ⟶ forget (CommAlgCat.{u} k))
    (hfg : ∀ (A : CommAlgCat.{u} k) (x : G.obj A), h.app A x = (f.app A x + g.app A x : A))
    (z : (Prestack.dgPoints (ClassicalPrestack.ofFunctor G).deRham : SSet.{u + 1}) _⦋0⦌)
    (X : PlanePoint k)
    (h₁ : (linePoints k).app (op ⦋0⦌) (nerveEquiv.symm X.left.toClasses) =
      (Prestack.dgPointsMap (ClassicalPrestack.deRhamMap
        (ClassicalPrestack.ofFunctorMap f))).app _ z)
    (h₂ : (linePoints k).app (op ⦋0⦌) (nerveEquiv.symm X.right.toClasses) =
      (Prestack.dgPointsMap (ClassicalPrestack.deRhamMap
        (ClassicalPrestack.ofFunctorMap g))).app _ z) :
    (linePoints k).app (op ⦋0⦌) (nerveEquiv.symm X.sum.toClasses) =
      (Prestack.dgPointsMap (ClassicalPrestack.deRhamMap
        (ClassicalPrestack.ofFunctorMap h))).app _ z := by
  let x := pointElement z
  let P : CommAlgCat.{u} k := (reducedSemifreePiZero k).obj X.alg
  let q := ((CommAlgCat.toReduction k).app ((RanContractible.semifreePiZero k).obj X.alg)).hom
  let r (a : zeroCycles X.alg.1) : P := q (RanContractible.cycleClass X.alg a)
  have e₁ : (⟨P, r X.fst⟩ : (forget (CommAlgCat.{u} k)).Elements) = ⟨x.1, f.app _ x.2⟩ :=
    (pointElement_linePoints X.left.toClasses).symm.trans
      ((congrArg (pointElement (G := forget (CommAlgCat.{u} k))) h₁).trans
        (pointElement_dgPointsMap f z))
  have e₂ : (⟨P, r X.snd⟩ : (forget (CommAlgCat.{u} k)).Elements) = ⟨x.1, g.app _ x.2⟩ :=
    (pointElement_linePoints X.right.toClasses).symm.trans
      ((congrArg (pointElement (G := forget (CommAlgCat.{u} k))) h₂).trans
        (pointElement_dgPointsMap g z))
  have e₃ : (⟨P, r (X.fst + X.snd)⟩ : (forget (CommAlgCat.{u} k)).Elements) =
      ⟨x.1, h.app _ x.2⟩ := by
    rw [hfg]
    refine Eq.trans ?_ (elements_add e₁ e₂)
    exact congrArg (fun a : P => (⟨P, a⟩ : (forget (CommAlgCat.{u} k)).Elements))
      ((congrArg q (map_add _ _ _)).trans (map_add q _ _))
  have hA (p : (semifreeClasses k).Elements) :
      ((linePoints k).app (op ⦋0⦌) (nerveEquiv.symm p)).1.2 =
        (CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋0⦌) (nerveEquiv.symm p.1) := rfl
  have hz (f : G ⟶ forget (CommAlgCat.{u} k)) : ((Prestack.dgPointsMap (ClassicalPrestack.deRhamMap
        (ClassicalPrestack.ofFunctorMap f))).app _ z).1.2 = z.1.2 := rfl
  refine eq_of_pointElement_eq (G := forget (CommAlgCat.{u} k)) ?_
    ((pointElement_linePoints X.sum.toClasses).trans (e₃.trans (pointElement_dgPointsMap h z).symm))
  exact (hA X.sum.toClasses).trans ((hA X.left.toClasses).symm.trans
    ((congrArg (fun y => y.1.2) h₁).trans ((hz f).trans (hz h).symm)))

/-- **The exponential crystal takes the sum of two functions to the tensor product.** -/
theorem isTensorOf_pullback_add [Algebra ℚ k] {G : CommAlgCat.{u} k ⥤ Type u}
    (f g h : G ⟶ forget (CommAlgCat.{u} k))
    (hfg : ∀ (A : CommAlgCat.{u} k) (x : G.obj A), h.app A x = (f.app A x + g.app A x : A)) :
    IsTensorOf (Prestack.qcohProj (ClassicalPrestack.ofFunctor G).deRham)
      ![((Prestack.underlyingPullback (ClassicalPrestack.deRhamMap
          (ClassicalPrestack.ofFunctorMap f))).app _ (exponentialCrystal k)).1,
        ((Prestack.underlyingPullback (ClassicalPrestack.deRhamMap
          (ClassicalPrestack.ofFunctorMap g))).app _ (exponentialCrystal k)).1]
      ((Prestack.underlyingPullback (ClassicalPrestack.deRhamMap
        (ClassicalPrestack.ofFunctorMap h))).app _ (exponentialCrystal k)).1 :=
  isTensorOf_pullback_exponentialCrystal _ _ _ fun z X h₁ h₂ => linePoints_sum f g h hfg z X h₁ h₂

end LanglandsStatement
