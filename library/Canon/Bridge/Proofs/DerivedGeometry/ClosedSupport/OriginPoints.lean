import Canon.Bridge.Proofs.DerivedGeometry.ClosedSupport.OriginClosedImmersion
import Canon.Lemmas.DerivedGeometry.ClosedSupport.Points
import Canon.Lemmas.DerivedGeometry.DeRhamLine.FinitePointSections
import Canon.Lemmas.DerivedGeometry.DeRhamLine.ReductionClass
import Canon.Lemmas.DerivedGeometry.EtaleLift.AnimatedLift

/-!
# The dg points of the de Rham line from the identity point

The image of the identity point in the de Rham prestack of the line is joined to every dg point:
over any map out of `k[x]` that sends `x` to a lift of its value at the point.  So the point is
joined to the origin over evaluation at zero, and to a point of an open complement of the origin
over a map under which `x` becomes invertible in homology.

## Main results

* `DerivedGeometry.Prestack.exists_edge_of_classicalPiZero`: the edges.
* `DerivedGeometry.Prestack.exists_edge_complement`: points of a complement of the origin.
* `DerivedGeometry.Prestack.exists_edge_origin`: points of the origin.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace InfinityCat

/-- Edges with equal images lift to a pullback. -/
theorem exists_edge_snd_of_isPullback {P X Y Z : SSet.{u}} {p₁ : P ⟶ X} {p₂ : P ⟶ Y} {f : X ⟶ Z}
    {g : Y ⟶ Z} (h : IsPullback p₁ p₂ f g) {p p' : P _⦋0⦌}
    (e : Edge (p₁.app _ p) (p₁.app _ p')) (e' : Edge (p₂.app _ p) (p₂.app _ p'))
    (w : f.app _ e.edge = g.app _ e'.edge) : ∃ E : Edge p p', p₂.app _ E.edge = e'.edge := by
  obtain ⟨E, hE₁, hE₂⟩ := Limits.Types.exists_of_isPullback
    (h.map ((CategoryTheory.evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋1⦌))) e.edge e'.edge w
  refine ⟨Edge.mk E ?_ ?_, hE₂⟩
  · refine Limits.Types.ext_of_isPullback
      (h.map ((CategoryTheory.evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋0⦌))) ?_ ?_
    · exact (δ_naturality_apply p₁ 1 E).trans ((congrArg (X.δ 1) hE₁).trans e.src_eq)
    · exact (δ_naturality_apply p₂ 1 E).trans ((congrArg (Y.δ 1) hE₂).trans e'.src_eq)
  · refine Limits.Types.ext_of_isPullback
      (h.map ((CategoryTheory.evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋0⦌))) ?_ ?_
    · exact (δ_naturality_apply p₁ 0 E).trans ((congrArg (X.δ 0) hE₁).trans e.tgt_eq)
    · exact (δ_naturality_apply p₂ 0 E).trans ((congrArg (Y.δ 0) hE₂).trans e'.tgt_eq)

end InfinityCat

namespace DerivedGeometry.Prestack

open DeRhamLine (linePrestack)

open animatedAlgebras CommDGAlgCat

/-- A classical point over reduced components, as a map to the components of the reduced points. -/
def reducedValue {k : Type u} [CommRing k] {A B : (animatedAlgebras k) _⦋0⦌}
    (c : (classicalPoints (Spec A).obj).left _⦋0⦌)
    (hz : (classicalPointsAlgebra (Spec A).obj).app _ c = (reducedPiZero k).app _ B) :
    nerveEquiv ((piZero k).app _ A) ⟶ nerveEquiv ((piZero k).app _ ((reducedPoints k).app _ B)) :=
  Spec.classicalPiZero c hz

variable {k : Type u} [Field k] [CharZero k]

/-- The components of the animated algebra of a semifree algebra. -/
abbrev componentsOf (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) : CommAlgCat.{u} k :=
  nerveEquiv ((piZero k).app _ ((toAnimated k).app _ (algebraVertex R)))

/-- The component of a cycle of degree zero. -/
abbrev componentClass (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) :
    zeroCycles R.1 →ₐ[k] componentsOf R :=
  piZeroClass (algebraVertex R) (0 : Fin 1)

/-- A polynomial as a cycle of degree zero. -/
def polynomialCycleHom : MvPolynomial (Fin 1) k →ₐ[k] zeroCycles (polynomialDGAlgebra k 1).1 :=
  (AlgHom.id k _).codRestrict _ fun p => ⟨mem_degreeZeroDeg_zero p, rfl⟩

variable (k) in
/-- The component of the coordinate. -/
def coordinateClass : componentsOf (polynomialDGAlgebra k 1) :=
  componentClass (polynomialDGAlgebra k 1) (polynomialCycleHom (MvPolynomial.X 0))

omit [CharZero k] in
/-- Every component of the polynomials is that of a polynomial. -/
theorem exists_componentClass_eq (x : componentsOf (polynomialDGAlgebra k 1)) :
    ∃ p, componentClass (polynomialDGAlgebra k 1) (polynomialCycleHom p) = x := by
  obtain ⟨a, rfl⟩ := surjective_piZeroClass (algebraVertex (polynomialDGAlgebra k 1)) 0 x
  exact ⟨a.1, congrArg _ (Subtype.ext rfl)⟩

omit [CharZero k] in
/-- Maps out of the components of the polynomials are determined at the coordinate. -/
theorem componentsOf_hom_ext {T : CommAlgCat.{u} k}
    {φ ψ : componentsOf (polynomialDGAlgebra k 1) ⟶ T}
    (h : φ.hom (coordinateClass k) = ψ.hom (coordinateClass k)) : φ = ψ := by
  refine CommAlgCat.hom_ext (AlgHom.ext fun x => ?_)
  obtain ⟨p, rfl⟩ := exists_componentClass_eq x
  exact AlgHom.congr_fun (MvPolynomial.algHom_ext
    (f := φ.hom.comp ((componentClass _).comp polynomialCycleHom))
    (g := ψ.hom.comp ((componentClass _).comp polynomialCycleHom)) fun i => by
      obtain rfl : i = 0 := Subsingleton.elim _ _
      exact h) p

omit [CharZero k] in
/-- The algebra of the classical point under a dg point. -/
theorem classicalPointsAlgebra_dgClassicalPoint {Y : Prestack k}
    (b : (dgPoints (deRham Y) : SSet.{u + 1}) _⦋0⦌)
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (hb : (dgPoints.algebra (deRham Y)).app _ b = algebraVertex R) :
    (classicalPointsAlgebra Y.obj).app _ ((ClosedSupport.dgClassicalPoint Y).app _ b) =
      (reducedPiZero k).app _ ((toAnimated k).app _ (algebraVertex R)) := by
  rw [← hb, ← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply,
    (ClosedSupport.isPullback_dgClassicalPoint Y).w]

/-- The value at a dg point of the de Rham line, as a map of components. -/
abbrev pointValue₀ (b : (dgPoints (deRham (linePrestack k)) : SSet.{u + 1}) _⦋0⦌)
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (hb : (dgPoints.algebra (deRham (linePrestack k))).app _ b = algebraVertex R) :
    componentsOf (polynomialDGAlgebra k 1) ⟶
      nerveEquiv ((piZero k).app _ ((reducedPoints k).app _
        ((toAnimated k).app _ (algebraVertex R)))) :=
  reducedValue ((ClosedSupport.dgClassicalPoint (linePrestack k)).app _ b)
    (classicalPointsAlgebra_dgClassicalPoint b hb)

/-- The image of the identity point in the de Rham line. -/
abbrev lineImagePoint (q : linePrestack k ⟶ deRham (linePrestack k)) :
    (dgPoints (deRham (linePrestack k)) : SSet.{u + 1}) _⦋0⦌ :=
  (dgPointsMap q).app _ (Spec.dgIdentityPoint (algebraVertex (polynomialDGAlgebra k 1)))

omit [CharZero k] in
/-- The natural map to the de Rham prestack takes the identity point to a point with the reduction
as map of components. -/
theorem classicalPiZero_toDeRham {A : (animatedAlgebras k) _⦋0⦌}
    {θ : animatedAlgebras k ⊗ Δ[1] ⟶ animatedAlgebras k} (hθ : IsReductionTransformation k θ)
    {q : Spec A ⟶ deRham (Spec A)} {H : (Spec A).points ⊗ Δ[1] ⟶ (Spec A).points}
    (hH : H ≫ (Spec A).proj = (Spec A).proj ▷ Δ[1] ≫ θ) (hH₀ : ι₀ ≫ H = 𝟙 _)
    (hH₁ : ι₁ ≫ H =
      Hom.points q ≫ (fibreProduct (Spec A).proj (reducedPoints k)).ι ≫ fst _ _)
    {c : (classicalPoints (Spec A).obj).left _⦋0⦌}
    (hp₀ : c.1.1 = ((fibreProduct (Spec A).proj (reducedPoints k)).ι ≫ fst _ _).app _
      ((Hom.points q).app _ (Spec.identityPoint A)))
    (hz : (classicalPointsAlgebra (Spec A).obj).app _ c = (reducedPiZero k).app _ A) :
    Spec.classicalPiZero c hz = reductionClass hθ A := by
  obtain ⟨⟨p, z⟩, hc⟩ := c
  subst hp₀
  let he : Edge (Spec.identityPoint A) (((fibreProduct (Spec A).proj (reducedPoints k)).ι ≫
      fst _ _).app _ ((Hom.points q).app _ (Spec.identityPoint A))) :=
    MapEdge.component H hH₀ hH₁ (Spec.identityPoint A)
  have hhe : (Spec A).proj.app _ he.edge = (MapEdge.component θ hθ.1 hθ.2.1 A).edge := by
    change (Spec A).proj.app _ (SSet.yonedaEquiv (lift (SSet.const _) (𝟙 Δ[1]) ≫ H)) = _
    rw [← SSet.yonedaEquiv_comp, Category.assoc, hH, lift_whiskerRight_assoc, SSet.const_comp,
      Spec.proj_identityPoint]
    rfl
  refine (Spec.pointPiZero_of_edge (Spec.proj_identityPoint A) _ he
    (MapEdge.component θ hθ.1 hθ.2.1 A) hhe).trans ?_
  rw [Spec.pointPiZero_identityPoint, Category.id_comp]
  rfl

omit [CharZero k] in
/-- The classical point under the image of the identity point is joined over a map of algebras to
each classical point with the map of components of the reduced map. -/
theorem exists_classicalEdge_toDeRham {A B : (animatedAlgebras k) _⦋0⦌}
    {θ : animatedAlgebras k ⊗ Δ[1] ⟶ animatedAlgebras k} (hθ : IsReductionTransformation k θ)
    {q : Spec A ⟶ deRham (Spec A)} {H : (Spec A).points ⊗ Δ[1] ⟶ (Spec A).points}
    (hH : H ≫ (Spec A).proj = (Spec A).proj ▷ Δ[1] ≫ θ) (hH₀ : ι₀ ≫ H = 𝟙 _)
    (hH₁ : ι₁ ≫ H =
      Hom.points q ≫ (fibreProduct (Spec A).proj (reducedPoints k)).ι ≫ fst _ _)
    {c c' : (classicalPoints (Spec A).obj).left _⦋0⦌}
    (hp₀ : c.1.1 = ((fibreProduct (Spec A).proj (reducedPoints k)).ι ≫ fst _ _).app _
      ((Hom.points q).app _ (Spec.identityPoint A)))
    (hz : (classicalPointsAlgebra (Spec A).obj).app _ c = (reducedPiZero k).app _ A)
    (hz' : (classicalPointsAlgebra (Spec A).obj).app _ c' = (reducedPiZero k).app _ B)
    (E : Edge A B)
    (h : nerve.homEquiv (E.map (piZero k)) ≫ reductionClass hθ B = reducedValue c' hz') :
    ∃ e : Edge c c', (classicalPointsAlgebra (Spec A).obj).app _ e.edge =
      (E.map (reducedPiZero k)).edge := by
  obtain ⟨v, hv, hA, uA, huA, hvuA⟩ := exists_isStronglyInitial_classicalPoints_spec A
  refine Spec.exists_edge_of_classicalPiZero_comp hv hA
    (isIso_classicalPiZero_of_edge v hA uA huA hvuA hA) hz hz' (E.map (reducedPiZero k)) ?_
  have hf : Spec.discretePiZero (E.map (reducedPiZero k)) =
      nerve.homEquiv ((E.map (reducedPoints k)).map (piZero k)) :=
    congrArg nerve.homEquiv (SSet.Edge.ext rfl)
  rw [classicalPiZero_toDeRham hθ hH hH₀ hH₁ hp₀ hz, hf,
    show Spec.classicalPiZero c' hz' = reducedValue c' hz' from rfl, ← h]
  exact (reductionClass_naturality hθ E).symm

omit [CharZero k] in
/-- A map out of the components of the polynomials that agrees at the coordinate with the reduced
map of `g` is that map. -/
theorem homEquiv_comp_reductionClass_eq {θ : animatedAlgebras k ⊗ Δ[1] ⟶ animatedAlgebras k}
    (hθ : IsReductionTransformation k θ) {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (g : (polynomialDGAlgebra k 1).1 ⟶ R.1)
    {ψ : componentsOf (polynomialDGAlgebra k 1) ⟶
      nerveEquiv ((piZero k).app _ ((reducedPoints k).app _
        ((toAnimated k).app _ (algebraVertex R))))}
    (h : ψ.hom (coordinateClass k) = (reductionClass hθ _).hom
      (componentClass R (zeroCyclesMap g (polynomialCycleHom (MvPolynomial.X 0))))) :
    nerve.homEquiv (((algebraEdge g).map (toAnimated k)).map (piZero k)) ≫ reductionClass hθ _ =
      ψ := by
  refine componentsOf_hom_ext (Eq.trans ?_ h.symm)
  rw [CommAlgCat.comp_apply]
  exact congrArg (reductionClass hθ _).hom
    (homEquiv_piZeroClass_algebraEdge g (polynomialCycleHom (MvPolynomial.X 0)))

omit [CharZero k] in
/-- An edge of classical points over the reduced components of a map of dg algebras lifts to an
edge of dg points over the map. -/
theorem exists_dgPointsEdge {Y : Prestack k} {p p' : (dgPoints (deRham Y) : SSet.{u + 1}) _⦋0⦌}
    {P Q : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (hp : (dgPoints.algebra (deRham Y)).app _ p = algebraVertex P)
    (hp' : (dgPoints.algebra (deRham Y)).app _ p' = algebraVertex Q)
    (E : Edge (algebraVertex P) (algebraVertex Q))
    (ec : Edge ((ClosedSupport.dgClassicalPoint Y).app _ p)
      ((ClosedSupport.dgClassicalPoint Y).app _ p'))
    (w : (classicalPointsAlgebra Y.obj).app _ ec.edge =
      ((E.map (toAnimated k)).map (reducedPiZero k)).edge) :
    ∃ e : Edge p p', (dgPoints.algebra (deRham Y)).app _ e.edge = E.edge :=
  InfinityCat.exists_edge_snd_of_isPullback (ClosedSupport.isPullback_dgClassicalPoint Y) ec
    (E.ofEq hp.symm hp'.symm) (w.trans (by simp [Edge.map, Edge.ofEq]; rfl))

omit [CharZero k] in
/-- **Edges from the image of the identity point.**  For the natural map `q` there is a natural
transformation to the reduced components such that the image of the identity point is joined to a
dg point over every map of algebras that agrees with the value of the point at the coordinate. -/
theorem exists_edge_of_classicalPiZero {q : linePrestack k ⟶ deRham (linePrestack k)}
    (hq : IsToDeRham q) :
    ∃ (θ : animatedAlgebras k ⊗ Δ[1] ⟶ animatedAlgebras k)
      (hθ : IsReductionTransformation k θ),
      ∀ (b : (dgPoints (deRham (linePrestack k)) : SSet.{u + 1}) _⦋0⦌)
        (R : {R : CommDGAlgCat.{u} k // IsSemifree R})
        (hb : (dgPoints.algebra (deRham (linePrestack k))).app _ b = algebraVertex R)
        (g : (polynomialDGAlgebra k 1).1 ⟶ R.1),
        (pointValue₀ b hb).hom (coordinateClass k) = (reductionClass hθ _).hom
            (componentClass R (zeroCyclesMap g (polynomialCycleHom (MvPolynomial.X 0)))) →
          ∃ e : Edge (lineImagePoint q) b,
            (dgPoints.algebra (deRham (linePrestack k))).app _ e.edge = (algebraEdge g).edge := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨θ, hθ, H, hH, hH₀, hH₁⟩ := hq
  refine ⟨θ, hθ, fun b R hb g hg => ?_⟩
  let y₁ := lineImagePoint q
  have hy₁ : (dgPoints.algebra (deRham (linePrestack k))).app _ y₁ =
      algebraVertex (polynomialDGAlgebra k 1) := rfl
  have hψ := homEquiv_comp_reductionClass_eq hθ g (ψ := pointValue₀ b hb) hg
  obtain ⟨ec, hec⟩ := exists_classicalEdge_toDeRham hθ hH hH₀ hH₁
    (c := (ClosedSupport.dgClassicalPoint (linePrestack k)).app _ y₁)
    (c' := (ClosedSupport.dgClassicalPoint (linePrestack k)).app _ b) rfl
    (classicalPointsAlgebra_dgClassicalPoint y₁ hy₁) (classicalPointsAlgebra_dgClassicalPoint b hb)
    ((algebraEdge g).map (toAnimated k))
    hψ
  exact exists_dgPointsEdge hy₁ hb (algebraEdge g) ec hec

omit [CharZero k] in
/-- A cycle of degree zero is the value of a map out of the polynomials at the coordinate. -/
theorem exists_hom_zeroCyclesMap_eq {R : CommDGAlgCat.{u} k} (a : zeroCycles R) :
    ∃ g : (polynomialDGAlgebra k 1).1 ⟶ R,
      zeroCyclesMap g (polynomialCycleHom (MvPolynomial.X 0)) = a := by
  let φ : MvPolynomial (Fin 1) k →ₐ[k] R.obj.carrier :=
    (zeroCycles R).val.comp (MvPolynomial.aeval fun _ => a)
  refine ⟨ObjectProperty.homMk
    { toAlgHom := φ
      map_mem := fun {n x} hx => by
        by_cases hn : n = 0
        · subst hn
          exact (MvPolynomial.aeval (fun _ => a) x).2.1
        · rw [eq_zero_of_mem_degreeZeroDeg hn hx, map_zero]
          exact zero_mem _
      map_d := fun x => (map_zero φ).trans (MvPolynomial.aeval (fun _ => a) x).2.2.symm }, ?_⟩
  exact Subtype.ext (congrArg Subtype.val (MvPolynomial.aeval_X (fun _ : Fin 1 => a) 0))

omit [CharZero k] in
/-- Every component is that of a cycle. -/
theorem surjective_componentClass (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) :
    Function.Surjective (componentClass R) :=
  surjective_piZeroClass (algebraVertex R) 0

omit [CharZero k] in
/-- The maps to the reduced components are surjective. -/
theorem surjective_reductionClass {θ : animatedAlgebras k ⊗ Δ[1] ⟶ animatedAlgebras k}
    (hθ : IsReductionTransformation k θ) (B : (animatedAlgebras k) _⦋0⦌) :
    Function.Surjective (reductionClass hθ B).hom :=
  (surjective_and_ker_eq_nilradical_homEquiv
    (e := (MapEdge.component θ hθ.1 hθ.2.1 B).map (piZero k)) (hθ.2.2 _)).1

omit [CharZero k] in
/-- An element with invertible image in the reduced components is invertible. -/
theorem isUnit_of_isUnit_reductionClass {θ : animatedAlgebras k ⊗ Δ[1] ⟶ animatedAlgebras k}
    (hθ : IsReductionTransformation k θ) {B : (animatedAlgebras k) _⦋0⦌}
    {x : (nerveEquiv ((piZero k).app _ B) : CommAlgCat.{u} k)}
    (h : IsUnit ((reductionClass hθ B).hom x)) : IsUnit x := by
  obtain ⟨hs, hker⟩ := surjective_and_ker_eq_nilradical_homEquiv
    (e := (MapEdge.component θ hθ.1 hθ.2.1 B).map (piZero k)) (hθ.2.2 _)
  have hker' : RingHom.ker (reductionClass hθ B).hom =
      nilradical (nerveEquiv ((piZero k).app _ B) : CommAlgCat.{u} k) := hker
  obtain ⟨y, hy⟩ := h.exists_right_inv
  obtain ⟨(y : (nerveEquiv ((piZero k).app _ B) : CommAlgCat.{u} k)), rfl⟩ := hs y
  have hy' : (reductionClass hθ B).hom (x * y) = 1 := (map_mul _ _ _).trans hy
  have hn : IsNilpotent (x * y - 1) := by
    refine mem_nilradical.1 (hker'.le (RingHom.mem_ker.2 ?_))
    rw [map_sub, map_one, hy', sub_self]
  have hu : IsUnit (x * y) := by simpa using hn.isUnit_add_one
  exact isUnit_of_mul_isUnit_left hu

omit [CharZero k] in
/-- A cycle with invertible component has invertible class in `H₀`. -/
theorem isUnit_toZeroHomology_of_piZeroClass [Algebra ℚ k] {m : SimplexCategoryᵒᵖ}
    (σ : (DGAlgebra k).obj m) (i : Fin (m.unop.len + 1))
    (a : zeroCycles (simplexAlgebra σ i).1) (h : IsUnit (piZeroClass σ i a)) :
    IsUnit (CommDGAlgCat.toZeroHomology _ a) := by
  have h' := h.map (zeroHomologyEquiv σ i).symm
  rwa [← zeroHomologyEquiv_toZeroHomology σ i a, AlgEquiv.symm_apply_apply] at h'

/-- A cycle whose class in the reduced components is invertible has invertible class in `H₀`. -/
theorem isUnit_toZeroHomology_of_reductionClass {θ : animatedAlgebras k ⊗ Δ[1] ⟶ animatedAlgebras k}
    (hθ : IsReductionTransformation k θ) (R : {R : CommDGAlgCat.{u} k // IsSemifree R})
    (a : zeroCycles R.1)
    (h : IsUnit ((reductionClass hθ ((toAnimated k).app _ (algebraVertex R))).hom
      (componentClass R a))) :
    IsUnit (CommDGAlgCat.toZeroHomology R.1 a) := by
  have hu : IsUnit (componentClass R a) := isUnit_of_isUnit_reductionClass hθ h
  exact isUnit_toZeroHomology_of_piZeroClass (algebraVertex R) (0 : Fin 1) a hu

omit [CharZero k] in
/-- The value at a point does not depend on the name of its algebra. -/
theorem isUnit_pointPiZero_congr {A B : (animatedAlgebras k) _⦋0⦌}
    {p : (Prestack.Spec A).points _⦋0⦌} (hp : (Prestack.Spec A).proj.app _ p = B)
    {x : (nerveEquiv ((piZero k).app _ A) : CommAlgCat.{u} k)}
    (h : IsUnit ((Spec.pointPiZero p rfl).hom x)) : IsUnit ((Spec.pointPiZero p hp).hom x) := by
  subst hp
  with_reducible exact h

omit [CharZero k] in
/-- A function invertible at every point of a prestack over `Spec A` is invertible at a classical
point under one of them. -/
theorem isUnit_reducedValue {A B : (animatedAlgebras k) _⦋0⦌} {U : Prestack k}
    (j : U ⟶ Spec A) {c : (classicalPoints (Spec A).obj).left _⦋0⦌}
    (c' : (classicalPoints U.obj).left _⦋0⦌) (hc : c.1.1 = (Hom.points j).app _ c'.1.1)
    (hz : (classicalPointsAlgebra (Spec A).obj).app _ c = (reducedPiZero k).app _ B)
    (a : (nerveEquiv ((piZero k).app _ A) : CommAlgCat.{u} k))
    {x : (nerveEquiv ((piZero k).app _ A) : CommAlgCat.{u} k)} (hx : a ∣ x)
    (hu : ∀ p : U.points _⦋0⦌, IsUnit ((Spec.pointPiZero ((Hom.points j).app _ p) rfl).hom x)) :
    IsUnit ((reducedValue c hz).hom a) := by
  have key : ∀ (p : (Spec A).points _⦋0⦌) (B : (animatedAlgebras k) _⦋0⦌)
      (hp : (Spec A).proj.app _ p = B), (∃ q, p = (Hom.points j).app _ q) →
      IsUnit ((Spec.pointPiZero p hp).hom x) := by
    rintro _ B hp ⟨q, rfl⟩
    with_reducible exact isUnit_pointPiZero_congr hp (hu q)
  refine isUnit_of_dvd_unit (map_dvd (reducedValue c hz).hom hx) ?_
  unfold reducedValue Spec.classicalPiZero
  exact key _ _ _ ⟨_, hc⟩

omit [CharZero k] in
/-- A function killed by a map is killed at every classical point under the map. -/
theorem reducedValue_eq_zero {A B : (animatedAlgebras k) _⦋0⦌} (φ : Spec B ⟶ Spec A)
    (c : (classicalPoints (Spec B).obj).left _⦋0⦌)
    (hz : (classicalPointsAlgebra (Spec B).obj).app _ c = (reducedPiZero k).app _ B)
    {c' : (classicalPoints (Spec A).obj).left _⦋0⦌}
    (hc : c' = (classicalPointsMap φ.hom).app _ c)
    (hz' : (classicalPointsAlgebra (Spec A).obj).app _ c' = (reducedPiZero k).app _ B)
    (hid : (Spec A).proj.app _ ((Hom.points φ).app _ (Spec.identityPoint B)) = B)
    {x : (nerveEquiv ((piZero k).app _ A) : CommAlgCat.{u} k)}
    (hx : (Spec.pointPiZero ((Hom.points φ).app _ (Spec.identityPoint B)) hid).hom x = 0) :
    (reducedValue c' hz').hom x = 0 := by
  subst hc
  unfold reducedValue
  rw [Spec.classicalPiZero_map φ c hz hid]
  exact (congrArg (Spec.classicalPiZero c hz).hom hx).trans (map_zero _)

omit [CharZero k] in
/-- Maps of de Rham prestacks keep the algebras of dg points. -/
theorem algebra_dgPointsMap_deRhamMap {Y Y₂ : Prestack k} (f : Y ⟶ Y₂)
    (b : (dgPoints (deRham Y) : SSet.{u + 1}) _⦋0⦌)
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (hb : (dgPoints.algebra (deRham Y)).app _ b = algebraVertex R) :
    (dgPoints.algebra (deRham Y₂)).app _ ((dgPointsMap (deRhamMap f)).app _ b) = algebraVertex R :=
  (congrArg (fun m : (dgPoints (deRham Y) : SSet.{u + 1}) ⟶ _ => m.app _ b)
      (dgPointsMap_algebra (deRhamMap f))).trans hb

omit [CharZero k] in
/-- Classical points commute with maps of de Rham prestacks. -/
theorem dgClassicalPoint_dgPointsMap {Y Y₂ : Prestack k} (f : Y ⟶ Y₂)
    (b : (dgPoints (deRham Y) : SSet.{u + 1}) _⦋0⦌) :
    (ClosedSupport.dgClassicalPoint Y₂).app _ ((dgPointsMap (deRhamMap f)).app _ b) =
      (classicalPointsMap f.hom).app _ ((ClosedSupport.dgClassicalPoint Y).app _ b) :=
  congrArg (fun m : (dgPoints (deRham Y) : SSet.{u + 1}) ⟶ _ => m.app _ b)
    (ClosedSupport.dgPointsMap_dgClassicalPoint f)

variable {ε : (polynomialDGAlgebra k 1).1 ⟶ groundAlgebra k}
  (hε : ∀ p : MvPolynomial (Fin 1) k, ε.hom.toAlgHom p = MvPolynomial.constantCoeff p)
  {o : Spec ((toAnimated k).app _ (algebraVertex (groundSemifree k))) ⟶ linePrestack k}
  (ho : IsMapOfAlgebraEdge ((algebraEdge (R := polynomialDGAlgebra k 1)
    (S := groundSemifree k) ε).map (toAnimated k)) o)

include ho in
omit [CharZero k] in
/-- The map of components of the image of the identity point under the origin. -/
theorem pointPiZero_origin (hp : (linePrestack k).proj.app _ ((Hom.points o).app _
      (Spec.identityPoint _)) = (toAnimated k).app _ (algebraVertex (groundSemifree k)))
    (p : MvPolynomial (Fin 1) k) :
    (Spec.pointPiZero ((Hom.points o).app _ (Spec.identityPoint _)) hp).hom
        (componentClass (polynomialDGAlgebra k 1) (polynomialCycleHom p)) =
      componentClass (groundSemifree k) (zeroCyclesMap ε (polynomialCycleHom p)) := by
  revert hp
  rw [show (Hom.points o).app _ (Spec.identityPoint _) = _ from ho]
  intro hp
  rw [Spec.pointPiZero_edgePoint _ hp]
  exact homEquiv_piZeroClass_algebraEdge (R := polynomialDGAlgebra k 1) (E := groundSemifree k)
    ε (polynomialCycleHom p)

include hε in
omit [CharZero k] in
/-- The cycle of the coordinate vanishes at the origin. -/
theorem zeroCyclesMap_origin_X :
    zeroCyclesMap ε (polynomialCycleHom (MvPolynomial.X 0)) = 0 :=
  Subtype.ext ((hε (MvPolynomial.X 0)).trans (MvPolynomial.constantCoeff_X k 0))

include hε ho in
/-- A component of the polynomials killed at the origin is a multiple of the coordinate. -/
theorem coordinateClass_dvd (hp : (linePrestack k).proj.app _ ((Hom.points o).app _
      (Spec.identityPoint _)) = (toAnimated k).app _ (algebraVertex (groundSemifree k)))
    {x : componentsOf (polynomialDGAlgebra k 1)}
    (hx : (Spec.pointPiZero ((Hom.points o).app _ (Spec.identityPoint _)) hp).hom x = 0) :
    coordinateClass k ∣ x := by
  obtain ⟨p, rfl⟩ := exists_componentClass_eq x
  rw [pointPiZero_origin ho hp] at hx
  obtain ⟨b, -, hb⟩ := (piZeroClass_eq_zero_iff _ _ _).1 hx
  have h0 : MvPolynomial.constantCoeff p = 0 := (hε p).symm.trans hb.symm
  obtain ⟨r, rfl⟩ : MvPolynomial.X 0 ∣ p := by
    rw [MvPolynomial.X_dvd_iff_modMonomial_eq_zero]
    refine MvPolynomial.ext _ _ fun m => ?_
    by_cases hm : Finsupp.single (0 : Fin 1) 1 ≤ m
    · rw [MvPolynomial.coeff_modMonomial_of_le _ hm, MvPolynomial.coeff_zero]
    · obtain rfl : m = 0 := Finsupp.ext fun a => by
        obtain rfl : a = 0 := Subsingleton.elim _ _
        by_contra hne
        exact hm (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hne))
      rw [MvPolynomial.coeff_modMonomial_of_not_le _ hm, MvPolynomial.coeff_zero]
      exact h0
  exact ⟨componentClass _ (polynomialCycleHom r), by rw [map_mul, map_mul]; rfl⟩

variable {q : linePrestack k ⟶ deRham (linePrestack k)}

include hε ho in
/-- **Points of a complement of the origin.**  Where a function killed at the origin is invertible,
the image of the identity point is joined over a map sending the coordinate to a unit of `H₀`. -/
theorem exists_edge_complement (hq : IsToDeRham q) {U : Prestack k} {j : U ⟶ linePrestack k}
    (hp : (linePrestack k).proj.app _ ((Hom.points o).app _
      (Spec.identityPoint _)) = (toAnimated k).app _ (algebraVertex (groundSemifree k)))
    {x : componentsOf (polynomialDGAlgebra k 1)}
    (hx : (Spec.pointPiZero ((Hom.points o).app _ (Spec.identityPoint _)) hp).hom x = 0)
    (hu : ∀ p : U.points _⦋0⦌,
      IsUnit ((Spec.pointPiZero ((Hom.points j).app _ p) rfl).hom x))
    (b : (dgPoints (deRham U) : SSet.{u + 1}) _⦋0⦌)
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (hb : (dgPoints.algebra (deRham U)).app _ b = algebraVertex R) :
    ∃ g : (polynomialDGAlgebra k 1).1 ⟶ R.1,
      IsUnit (CommDGAlgCat.toZeroHomology R.1
        (zeroCyclesMap g (polynomialCycleHom (MvPolynomial.X 0)))) ∧
      ∃ e : Edge (lineImagePoint q) ((dgPointsMap (deRhamMap j)).app _ b),
        (dgPoints.algebra (deRham (linePrestack k))).app _ e.edge = (algebraEdge g).edge := by
  obtain ⟨θ, hθ, hedge⟩ := exists_edge_of_classicalPiZero hq
  have hb' := algebra_dgPointsMap_deRhamMap j b hb
  have hs := surjective_reductionClass hθ ((toAnimated k).app _ (algebraVertex R))
  obtain ⟨t, ht⟩ := hs ((pointValue₀ _ hb').hom (coordinateClass k))
  obtain ⟨a, rfl⟩ := surjective_componentClass R t
  obtain ⟨g, rfl⟩ := exists_hom_zeroCyclesMap_eq a
  refine ⟨g, isUnit_toZeroHomology_of_reductionClass hθ R _ ?_, hedge _ R hb' g ht.symm⟩
  have hdvd := coordinateClass_dvd hε ho hp hx
  have hc : (((ClosedSupport.dgClassicalPoint (linePrestack k)).app _
      ((dgPointsMap (deRhamMap j)).app _ b))).1.1 =
      (Hom.points j).app _ ((ClosedSupport.dgClassicalPoint U).app _ b).1.1 := rfl
  rw [ht]
  have h1 := isUnit_reducedValue j
    ((ClosedSupport.dgClassicalPoint U).app _ b) hc
    (classicalPointsAlgebra_dgClassicalPoint _ hb') (coordinateClass k)
    hdvd (fun p => by with_reducible exact hu p)
  with_reducible exact h1

include hε ho in
omit [CharZero k] in
/-- **Points of the origin.**  The image of the identity point is joined to them over evaluation
at zero. -/
theorem exists_edge_origin (hq : IsToDeRham q)
    (b : (dgPoints (deRham (Spec ((toAnimated k).app _ (algebraVertex (groundSemifree k))))) :
      SSet.{u + 1}) _⦋0⦌)
    (hb : (dgPoints.algebra (deRham _)).app _ b = algebraVertex (groundSemifree k)) :
    ∃ e : Edge (lineImagePoint q) ((dgPointsMap (deRhamMap o)).app _ b),
      (dgPoints.algebra (deRham (linePrestack k))).app _ e.edge =
        (algebraEdge (R := polynomialDGAlgebra k 1) (S := groundSemifree k) ε).edge := by
  obtain ⟨θ, hθ, hedge⟩ := exists_edge_of_classicalPiZero hq
  have hb' := algebra_dgPointsMap_deRhamMap o b hb
  refine hedge _ _ hb' ε ?_
  rw [zeroCyclesMap_origin_X hε, map_zero, map_zero]
  have hid : (linePrestack k).proj.app _ ((Hom.points o).app _ (Spec.identityPoint _)) =
      (toAnimated k).app _ (algebraVertex (groundSemifree k)) :=
    (congrArg (fun m => m.app _ (Spec.identityPoint _)) (Hom.points_proj o)).trans
      (Spec.proj_identityPoint _)
  have hx : (Spec.pointPiZero ((Hom.points o).app _ (Spec.identityPoint _)) hid).hom
      (coordinateClass k) = 0 := by
    rw [coordinateClass, pointPiZero_origin ho hid, zeroCyclesMap_origin_X hε, map_zero]
  have h1 := reducedValue_eq_zero o ((ClosedSupport.dgClassicalPoint _).app _ b)
    (classicalPointsAlgebra_dgClassicalPoint b hb) (dgClassicalPoint_dgPointsMap o b)
    (classicalPointsAlgebra_dgClassicalPoint _ hb') hid hx
  with_reducible exact h1

end DerivedGeometry.Prestack

end
