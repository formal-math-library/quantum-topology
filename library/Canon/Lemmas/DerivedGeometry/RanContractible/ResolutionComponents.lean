import Canon.DerivedGeometry.DG.Comparison
import Canon.Lemmas.DerivedGeometry.AnimatedDG.MappingInvariance
import Canon.Lemmas.DerivedGeometry.AnimatedDG.AlgebraPresheaves
import Canon.Lemmas.DerivedGeometry.DGModule.FacelessForms
import Canon.Lemmas.DerivedGeometry.RanContractible.Resolution

/-!
# The components of the points of a resolution

If a semifree dg algebra `X` maps onto an algebra `B` in degree zero with acyclic kernel, then the
components of the space of points of `X` at a polynomial algebra are the points of `B`: two points
with one image in `B` are joined by a lift of a constant edge, and the two ends of an edge have
one image as the closed forms on the interval are constants plus boundaries.

## Main definitions and results

* `DerivedGeometry.RanContractible.pointEval`: evaluation on the point.
* `DerivedGeometry.RanContractible.pointsValue`: the image in `B` of a point of `X`.
* `DerivedGeometry.RanContractible.bijective_componentsValue`: components are the points of `B`.
-/

universe u

open CategoryTheory Opposite Simplicial MvPolynomial DirectSum

noncomputable section

namespace DerivedGeometry.RanContractible

variable {k : Type u} [CommRing k]

/-- Evaluation on the point: an element of `X ⊗ Ω(Δ⁰)` is a constant. -/
def pointEval (X : CommDGAlgCat.{u} k) :
    ((tensorForms X).obj (op ⦋0⦌)).obj.carrier ≃ₐ[k] X.obj.carrier :=
  (AlgEquiv.ofBijective (constants X (op ⦋0⦌)).hom.toAlgHom
    (DGModule.constIncl_zero_bijective (R := X))).symm

theorem pointEval_constants (X : CommDGAlgCat.{u} k) (x : X.obj.carrier) :
    pointEval X ((constants X (op ⦋0⦌)).hom.toAlgHom x) = x :=
  (AlgEquiv.ofBijective _ (DGModule.constIncl_zero_bijective (R := X))).symm_apply_apply x

theorem constants_pointEval (X : CommDGAlgCat.{u} k)
    (w : ((tensorForms X).obj (op ⦋0⦌)).obj.carrier) :
    (constants X (op ⦋0⦌)).hom.toAlgHom (pointEval X w) = w :=
  (AlgEquiv.ofBijective _ (DGModule.constIncl_zero_bijective (R := X))).apply_symm_apply w

/-- Evaluation on the point is natural. -/
theorem pointEval_map {X Y : CommDGAlgCat.{u} k} (f : X ⟶ Y)
    (w : ((tensorForms X).obj (op ⦋0⦌)).obj.carrier) :
    pointEval Y (((tensorFormsHom f).app (op ⦋0⦌)).hom.toAlgHom w) =
      f.hom.toAlgHom (pointEval X w) := by
  conv_lhs => rw [← constants_pointEval X w]
  refine (congrArg (pointEval Y) ?_).trans (pointEval_constants Y _)
  exact congrArg (fun g : X ⟶ (tensorForms Y).obj (op ⦋0⦌) => g.hom.toAlgHom (pointEval X w))
    (constants_tensorFormsHom f (op ⦋0⦌))

section Values

variable {B : CommAlgCat.{u} k} {X : CommDGAlgCat.{u} k}
  (q : X ⟶ (CommDGAlgCat.ofAlgebraFunctor k).obj B)

/-- The image in `B` of a point of `X`. -/
def pointsValue (a : PolynomialAlgebraCat k) (g : (pointsSpace X a) _⦋0⦌) : a.Ring →ₐ[k] B :=
  (q.hom.toAlgHom.comp (pointEval X).toAlgHom).comp
    ((CommDGAlgCat.zeroCycles ((tensorForms X).obj (op ⦋0⦌))).val.comp g)

theorem pointsValue_apply (a : PolynomialAlgebraCat k) (g : (pointsSpace X a) _⦋0⦌) (r : a.Ring) :
    pointsValue q a g r = q.hom.toAlgHom (pointEval X
      (show CommDGAlgCat.zeroCycles ((tensorForms X).obj (op ⦋0⦌)) from
        (show a.Ring →ₐ[k] CommDGAlgCat.zeroCycles ((tensorForms X).obj (op ⦋0⦌)) from g) r).1) :=
  rfl

/-- A cycle of `B ⊗ Ω(Δ¹)` takes one value at the two ends. -/
theorem pointEval_face_eq [Algebra ℚ k]
    (x : ((tensorForms (CommDGAlgCat.ofAlgebra k B)).obj (op ⦋1⦌)).obj.carrier)
    (hx : ((tensorForms (CommDGAlgCat.ofAlgebra k B)).obj (op ⦋1⦌)).obj.d x = 0) :
    pointEval (CommDGAlgCat.ofAlgebra k B)
        (((tensorForms (CommDGAlgCat.ofAlgebra k B)).map (SimplexCategory.δ 1).op).hom.toAlgHom x) =
      pointEval (CommDGAlgCat.ofAlgebra k B)
        (((tensorForms (CommDGAlgCat.ofAlgebra k B)).map
          (SimplexCategory.δ 0).op).hom.toAlgHom x) := by
  let T := CommDGAlgCat.ofAlgebra k B
  obtain ⟨a, y, -, -, -, e⟩ := PolynomialForm.tensor_exists_constant_add_boundary
    (p := CommDGAlgCat.degreeSign T) (dS := T.obj.d)
    CommDGAlgCat.degreeSign_degreeSign CommDGAlgCat.degreeSign_d T.obj.d_d (0 : Fin 2) ⊤
    (fun _ _ => trivial) (fun _ _ => trivial) (x := formsCoefficients T 1 x) trivial
    (by rw [← formsCoefficients_d, hx, map_zero])
  obtain ⟨y, rfl⟩ := (formsCoefficients T 1).surjective y
  have hxy : x = (constants T (op ⦋1⦌)).hom.toAlgHom a +
      ((tensorForms T).obj (op ⦋1⦌)).obj.d y := by
    apply (formsCoefficients T 1).injective
    rw [map_add, formsCoefficients_d]
    exact e
  have hd : ∀ w, ((tensorForms T).obj (op ⦋0⦌)).obj.d w = 0 := fun w => by
    rw [← constants_pointEval T w, ← DGAlgCat.Hom.map_d]
    exact map_zero _
  have key : ∀ j : Fin 2, pointEval T
      (((tensorForms T).map (SimplexCategory.δ j).op).hom.toAlgHom x) = a := fun j => by
    rw [hxy, map_add, DGAlgCat.Hom.map_d, hd, add_zero]
    refine (congrArg (pointEval T) ?_).trans (pointEval_constants T a)
    exact congrArg (fun g : T ⟶ (tensorForms T).obj (op ⦋0⦌) => g.hom.toAlgHom a)
      (constants_map (R := T) (SimplexCategory.δ j).op)
  exact (key 1).trans (key 0).symm

/-- The ends of an edge of points have one image in `B`. -/
theorem pointsValue_edge [Algebra ℚ k] (a : PolynomialAlgebraCat k)
    (σ : (pointsSpace X a) _⦋1⦌) :
    pointsValue q a ((pointsSpace X a).δ 1 σ) = pointsValue q a ((pointsSpace X a).δ 0 σ) := by
  refine AlgHom.ext fun r => ?_
  let z := (show a.Ring →ₐ[k] CommDGAlgCat.zeroCycles ((tensorForms X).obj (op ⦋1⦌)) from σ) r
  let x := ((tensorFormsHom q).app (op ⦋1⦌)).hom.toAlgHom z.1
  have hx : ((tensorForms (CommDGAlgCat.ofAlgebra k B)).obj (op ⦋1⦌)).obj.d x = 0 :=
    ((((tensorFormsHom q).app (op ⦋1⦌)).hom.map_d z.1).symm.trans (congrArg _ z.2.2)).trans
      (map_zero _)
  have key : ∀ j : Fin 2, pointsValue q a ((pointsSpace X a).δ j σ) r =
      pointEval (CommDGAlgCat.ofAlgebra k B)
        (((tensorForms (CommDGAlgCat.ofAlgebra k B)).map
          (SimplexCategory.δ j).op).hom.toAlgHom x) := fun j => by
    refine (pointEval_map q _).symm.trans (congrArg (pointEval _) ?_)
    exact congrArg (fun g : (tensorForms X).obj (op ⦋1⦌) ⟶
        (tensorForms (CommDGAlgCat.ofAlgebra k B)).obj (op ⦋0⦌) => g.hom.toAlgHom z.1)
      ((tensorFormsHom q).naturality (SimplexCategory.δ j).op)
  rw [key 1, key 0, pointEval_face_eq x hx]

/-- The image in `B` is natural in the algebra. -/
theorem pointsValue_postcomp {C : CommAlgCat.{u} k} {Y : CommDGAlgCat.{u} k}
    (q' : Y ⟶ (CommDGAlgCat.ofAlgebraFunctor k).obj C) (f : X ⟶ Y) (h : B ⟶ C)
    (hf : f ≫ q' = q ≫ (CommDGAlgCat.ofAlgebraFunctor k).map h) (a : PolynomialAlgebraCat k)
    (g : (pointsSpace X a) _⦋0⦌) :
    pointsValue q' a ((CommDGAlgCat.degreeZeroCycles.map
        ((tensorFormsHom f).app (op ⦋0⦌))).hom.comp g) =
      h.hom.comp (pointsValue q a g) := by
  refine AlgHom.ext fun r => ?_
  refine (congrArg q'.hom.toAlgHom (pointEval_map f _)).trans ?_
  exact congrArg (fun p : X ⟶ (CommDGAlgCat.ofAlgebraFunctor k).obj C => p.hom.toAlgHom
    (pointEval X ((show a.Ring →ₐ[k] CommDGAlgCat.zeroCycles ((tensorForms X).obj (op ⦋0⦌))
      from g) r).1)) hf

variable [Algebra ℚ k]

/-- The image in `B` of a component of the space of points of `X`. -/
def componentsValue (a : PolynomialAlgebraCat k) :
    SSet.π₀ (pointsSpace X a) → (a.Ring →ₐ[k] B) :=
  SSet.π₀.lift (pointsValue q a) fun _ _ e =>
    (congrArg (pointsValue q a) e.src_eq.symm).trans
      ((pointsValue_edge q a e.edge).trans (congrArg (pointsValue q a) e.tgt_eq))

@[simp]
theorem componentsValue_mk (a : PolynomialAlgebraCat k) (g : (pointsSpace X a) _⦋0⦌) :
    componentsValue q a (SSet.π₀.mk g) = pointsValue q a g :=
  rfl

/-- **The components of the points of a resolution are the points of the algebra.** -/
theorem bijective_componentsValue (hX : IsSemifree X)
    (hsurj : Function.Surjective q.hom.toAlgHom)
    (hker : ∀ c, q.hom.toAlgHom c = 0 → X.obj.d c = 0 →
      ∃ b, q.hom.toAlgHom b = 0 ∧ X.obj.d b = c) (a : PolynomialAlgebraCat k) :
    Function.Bijective (componentsValue q a) := by
  constructor
  · intro c c' h
    induction c using SSet.π₀.rec with | mk g => ?_
    induction c' using SSet.π₀.rec with | mk g' => ?_
    simp only [componentsValue_mk] at h
    let toHom : (pointsSpace X a) _⦋0⦌ → ((polynomialDGAlgebra k a.arity).1 ⟶
        (tensorForms X).obj (op ⦋0⦌)) := fun g => CommDGAlgCat.ofZeroCyclesHom g
    have hq : toHom g ≫ (tensorFormsHom q).app _ = toHom g' ≫ (tensorFormsHom q).app _ :=
      ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun r =>
        (pointEval _).injective ((pointEval_map q _).trans
          ((AlgHom.congr_fun h r).trans (pointEval_map q _).symm))))
    let t : (polynomialDGAlgebra k a.arity).1 ⟶
        (tensorForms ((CommDGAlgCat.ofAlgebraFunctor k).obj B)).obj (op ⦋1⦌) :=
      (toHom g ≫ (tensorFormsHom q).app _) ≫
        (tensorForms _).map (SimplexCategory.σ 0).op
    obtain ⟨l, -, hl⟩ := exists_sphere_lift q hsurj hker
      (polynomialDGAlgebra k a.arity).2 (n := 0) t ![toHom g', toHom g]
      (fun _ _ _ => trivial) (fun j => by
        have e : (tensorForms ((CommDGAlgCat.ofAlgebraFunctor k).obj B)).map
            (SimplexCategory.σ 0).op ≫ (tensorForms _).map (SimplexCategory.δ j).op = 𝟙 _ := by
          rw [← CategoryTheory.Functor.map_comp, ← op_comp,
            Subsingleton.elim (SimplexCategory.δ j ≫ SimplexCategory.σ 0) (𝟙 _), op_id,
            CategoryTheory.Functor.map_id]
        refine Eq.trans ?_ ((Category.assoc _ _ _).trans (by rw [e, Category.comp_id])).symm
        match j with
        | 0 => exact hq.symm
        | 1 => rfl)
    let σ : (pointsSpace X a) _⦋1⦌ :=
      (show a.Ring →ₐ[k] ((tensorForms X).obj (op ⦋1⦌)).obj.carrier from
          l.hom.toAlgHom).codRestrict _
        fun r => CommDGAlgCat.mem_zeroCycles_of_hom l r
    have hσ : ∀ (j : Fin 2) (g₀ : (pointsSpace X a) _⦋0⦌),
        l ≫ (tensorForms X).map (SimplexCategory.δ j).op = toHom g₀ →
        (pointsSpace X a).δ j σ = g₀ := fun j g₀ e =>
      AlgHom.ext fun r => Subtype.ext (congrArg
        (fun f : (polynomialDGAlgebra k a.arity).1 ⟶ (tensorForms X).obj (op ⦋0⦌) =>
          f.hom.toAlgHom r) e)
    exact SSet.π₀.sound (SSet.Edge.mk σ (hσ 1 g (hl 1)) (hσ 0 g' (hl 0)))
  · intro h
    obtain ⟨G⟩ := FreeGenerators.nonempty_of_isSemifree hX
    choose y hy using fun i : Fin a.arity => hsurj (h (MvPolynomial.X i))
    let y₀ : Fin a.arity → CommDGAlgCat.zeroCycles X := fun i =>
      ⟨decompose X.obj.deg (y i) 0, Submodule.coe_mem _,
        G.eq_zero_of_neg (by decide : ((0 : ℤ) - 1) < 0) (X.obj.d_mem (Submodule.coe_mem _))⟩
    let g₀ : a.Ring →ₐ[k] CommDGAlgCat.zeroCycles X := MvPolynomial.aeval y₀
    let g : (pointsSpace X a) _⦋0⦌ :=
      (CommDGAlgCat.zeroCyclesMap (constants X (op ⦋0⦌))).comp g₀
    refine ⟨SSet.π₀.mk g, (componentsValue_mk q a g).trans ?_⟩
    refine MvPolynomial.algHom_ext fun i => ?_
    refine (congrArg q.hom.toAlgHom (pointEval_constants X _)).trans ?_
    show q.hom.toAlgHom (g₀ (MvPolynomial.X i)).1 = h (MvPolynomial.X i)
    rw [show g₀ (MvPolynomial.X i) = y₀ i from MvPolynomial.aeval_X _ i]
    show q.hom.toAlgHom (decompose X.obj.deg (y i) 0 : X.obj.carrier) = _
    rw [CommDGAlgCat.map_decompose, hy]
    exact decompose_of_mem_same ((CommDGAlgCat.ofAlgebraFunctor k).obj B).obj.deg
      (CommDGAlgCat.mem_degreeZeroDeg_zero (k := k) (A := B) _)

/-- The image in `B` is natural in the polynomial algebra. -/
theorem componentsValue_precomp {a b : (PolynomialAlgebraCat k)ᵒᵖ} (f : a ⟶ b)
    (c : SSet.π₀ (pointsSpace X a.unop)) :
    componentsValue q b.unop (SSet.mapπ₀ ((cyclePoints X).map f).hom c) =
      (componentsValue q a.unop c).comp f.unop := by
  induction c using SSet.π₀.rec with | mk g => rfl

end Values

end DerivedGeometry.RanContractible

end
