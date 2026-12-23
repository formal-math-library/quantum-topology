/-
The based bundles over the cylinder: models, their classification, and their pieces.
-/
import Canon.FiniteGauge.CylinderCut
import Canon.FiniteGauge.PullbackFunctor
import Canon.Lemmas.FiniteGauge.Classification
import Canon.Lemmas.FundamentalGroup.Circle
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Product
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The based bundles over the cylinder

A principal bundle `R` over the circle with a point `e` over the base point and a group element
`g` give the model `[T]` over the cylinder `[0, 1] × S¹`: the bundle which is `R` over every
circle `{t} × S¹`, with the chosen points `e` over `(0, 1)` and `e g⁻¹` over `(1, 1)`.  Its
holonomy around `{0} × S¹` at the chosen point is the holonomy `x` of `R` at `e`, and the lift
of the segment `[0, 1] × {1}` from the chosen point over `(0, 1)` ends at the chosen point over
`(1, 1)` moved by `g`.

## Main results

* `FiniteGauge.exists_eq_cylinderClass`: every based bundle over the cylinder is isomorphic to a
  model.
* `FiniteGauge.cylinderClass_eq_iff`: two models are isomorphic exactly when they have the same
  `x` and the same `g`.
* `FiniteGauge.cylinderClass_cylinderFirst`, `FiniteGauge.cylinderClass_cylinderSecond`: the
  model with `⟨x, g⟩`, cut along the middle circle at the point `e a⁻¹`, falls into the models
  with `⟨x, a⟩` and with `⟨a x a⁻¹, g a⁻¹⟩`.
* `FiniteGauge.exists_cylinderClass_cut`: every cut of a based bundle over the cylinder is of
  this kind.
-/

namespace FiniteGauge

universe v

open CategoryTheory MulOpposite unitInterval

noncomputable section

/-! ### The cylinder -/

/-- The cylinder `[0, 1] × S¹` is path-connected. -/
theorem pathConnectedSpace_unitInterval_prod_circle : PathConnectedSpace (I × Circle) := by
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, unitInterval.zero_mem⟩
  have : LocallyPathConnectedSpace Circle :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 1)) Circle
  have : PathConnectedSpace Circle := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  infer_instance

/-- The cylinder `[0, 1] × S¹` is locally path-connected. -/
theorem locallyPathConnectedSpace_unitInterval_prod_circle :
    LocallyPathConnectedSpace (I × Circle) := by
  have : LocallyPathConnectedSpace I := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  have : LocallyPathConnectedSpace Circle :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 1)) Circle
  infer_instance

/-- The loop which runs once around the circle, counterclockwise, from the base point `1`. -/
def circleLoop : Path (1 : Circle) 1 :=
  (Circle.loop 0 1).cast Circle.exp_zero.symm Circle.exp_zero.symm

/-- The loop which runs once around the boundary circle `{0} × S¹` of the cylinder, from the
marked point `(0, 1)`. -/
def cylinderLoop : Path (cylinderPoints 0) (cylinderPoints 0) :=
  (Path.refl (0 : I)).prod circleLoop

/-- The circle as the boundary circle `{0} × S¹` of the cylinder. -/
def circleToCylinder : C(Circle, I × Circle) :=
  ⟨fun z => (0, z), by fun_prop⟩

/-- The projection of the cylinder onto the circle. -/
def cylinderToCircle : C(I × Circle, Circle) :=
  ⟨Prod.snd, continuous_snd⟩

variable {Γ : Type v} [Group Γ]

/-- A homomorphism from the fundamental group of the circle at `1` is determined by its value on
the class of the loop running once around the circle. -/
theorem monoidHom_eq_of_apply_circleLoop_eq {ρ ρ' : FundamentalGroup Circle 1 →* Γ}
    (h : ρ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk circleLoop)) =
      ρ' (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk circleLoop))) : ρ = ρ' := by
  have key : ∀ (z : Circle) (hz : z = Circle.exp 0) (φ φ' : FundamentalGroup Circle z →* Γ),
      φ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((Circle.loop 0 1).cast hz hz))) =
        φ' (FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk ((Circle.loop 0 1).cast hz hz))) → φ = φ' := by
    intro z hz φ φ' hφ
    subst hz
    have hgen : ∀ γ : FundamentalGroup Circle (Circle.exp 0), ∃ k : ℤ,
        γ = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Circle.loop 0 1)) ^ k := by
      intro γ
      refine ⟨Multiplicative.toAdd (Circle.fundamentalGroupEquiv (Circle.exp 0) γ),
        (Circle.fundamentalGroupEquiv (Circle.exp 0)).injective ?_⟩
      rw [map_zpow, Circle.fundamentalGroupEquiv_loop, ← ofAdd_zsmul, smul_eq_mul, mul_one,
        ofAdd_toAdd]
    ext γ
    obtain ⟨k, rfl⟩ := hgen γ
    rw [map_zpow, map_zpow]
    exact congrArg (· ^ k) hφ
  exact key 1 Circle.exp_zero.symm ρ ρ' h

/-- A class of loops of the boundary circle `{0} × S¹`, read in the cylinder, is the product of
the constant class of the interval and the class in the circle. -/
theorem map_circleToCylinder_eq_prod (r : Path.Homotopic.Quotient (1 : Circle) 1) :
    r.map circleToCylinder =
      Path.Homotopic.prod (Path.Homotopic.Quotient.mk (Path.refl (0 : I))) r := by
  induction r using Path.Homotopic.Quotient.ind with
  | _ p => rfl

/-- The fundamental group of the cylinder at the marked point `(0, 1)` is generated by the class
of the loop around the boundary circle `{0} × S¹`: a homomorphism from it is determined by its
value on this class. -/
theorem monoidHom_eq_of_apply_cylinderLoop_eq
    {ρ ρ' : FundamentalGroup (I × Circle) (cylinderPoints 0) →* Γ}
    (h : ρ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk cylinderLoop)) =
      ρ' (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk cylinderLoop))) : ρ = ρ' := by
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, unitInterval.zero_mem⟩
  have hsurj : ∀ γ : FundamentalGroup (I × Circle) (cylinderPoints 0),
      ∃ d : FundamentalGroup Circle 1, FundamentalGroup.map circleToCylinder 1 d = γ := by
    intro γ
    let q : Path.Homotopic.Quotient ((0 : I), (1 : Circle)) ((0 : I), (1 : Circle)) :=
      FundamentalGroup.toPath γ
    refine ⟨FundamentalGroup.fromPath (Path.Homotopic.projRight q), ?_⟩
    have h1 : Path.Homotopic.projLeft q = Path.Homotopic.Quotient.mk (Path.refl (0 : I)) :=
      Subsingleton.elim _ _
    have h2 : Path.Homotopic.prod (Path.Homotopic.projLeft q) (Path.Homotopic.projRight q) = q :=
      Path.Homotopic.prod_projLeft_projRight q
    rw [h1, ← map_circleToCylinder_eq_prod] at h2
    exact h2
  have hcomp : ρ.comp (FundamentalGroup.map circleToCylinder 1) =
      ρ'.comp (FundamentalGroup.map circleToCylinder 1) :=
    monoidHom_eq_of_apply_circleLoop_eq h
  ext γ
  obtain ⟨d, rfl⟩ := hsurj γ
  exact DFunLike.congr_fun hcomp d

/-! ### Holonomy and morphisms -/

namespace PrincipalBundleB

/-- The holonomy at `e` of the class of a loop `γ` is `h` when a lift of `γ` from `e` ends at
`e` moved by `h`. -/
theorem holonomy_eq_of_lift {X : Type} [TopologicalSpace X] (P : PrincipalBundleB Γ X) {x : X}
    (e : P.proj ⁻¹' {x}) (γ : Path x x) {L : I → P.TotalSpace} (hL : Continuous L)
    (hLγ : ∀ t, P.proj (L t) = γ t) (hL0 : L 0 = e) (h : Γ)
    (hL1 : L 1 = op h • (e : P.TotalSpace)) :
    P.holonomy e (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = h := by
  have h1 : op (P.holonomy e (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) •
      (e : P.TotalSpace) = L 1 :=
    (P.op_holonomy_smul e _).trans
      (P.isQuotientCoveringMap.isCoveringMap.monodromy_mk_eq_of_lift γ e hL hLγ hL0)
  have := P.isQuotientCoveringMap.isCancelSMul
  exact op_injective (IsCancelSMul.right_cancel _ _ _ (h1.trans hL1))

/-- The holonomy of a pull-back bundle: the class of a loop `γ` has at the point `(y, e)` of the
pull-back along `f` the holonomy which the class of the loop `f ∘ γ` has at `e`. -/
theorem holonomy_pullback {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (P : PrincipalBundleB Γ X) (f : C(Y, X)) {y : Y} (e : P.TotalSpace) (he : f y = P.proj e)
    (γ : Path y y) :
    (P.pullback f).holonomy (x := y) ⟨⟨(y, e), he⟩, rfl⟩
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      P.holonomy (x := f y) ⟨e, he.symm⟩
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ.map f.continuous))) := by
  have cov := P.isQuotientCoveringMap.isCoveringMap
  let L : C(I, P.TotalSpace) :=
    cov.liftPath ⟨fun t => f (γ t), by fun_prop⟩ e (by simpa using he)
  have hL : ∀ t, P.proj (L t) = f (γ t) := fun t => congrFun (cov.liftPath_lifts _ e _) t
  have hL0 : L 0 = e := cov.liftPath_zero _ e _
  have h1 : op (P.holonomy (x := f y) ⟨e, he.symm⟩
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ.map f.continuous)))) • e = L 1 :=
    (P.op_holonomy_smul (x := f y) ⟨e, he.symm⟩ _).trans
      (cov.monodromy_mk_eq_of_lift (γ.map f.continuous) ⟨e, he.symm⟩ L.continuous
        (fun t => hL t) hL0)
  let L' : I → (P.pullback f).TotalSpace := fun t => ⟨(γ t, L t), (hL t).symm⟩
  have hL'c : Continuous L' := Continuous.subtype_mk (γ.continuous.prodMk L.continuous) _
  refine (P.pullback f).holonomy_eq_of_lift (x := y) ⟨⟨(y, e), he⟩, rfl⟩ γ hL'c
    (fun t => rfl) ?_ _ ?_
  · exact Subtype.ext (Prod.ext γ.source hL0)
  · exact Subtype.ext (Prod.ext γ.target h1.symm)

/-- Over a path-connected, locally path-connected base, two bundles with points `e` and `e'`
over one base point, at which the holonomies are equal, are related by a morphism which takes
`e` to `e'`. -/
theorem exists_hom_apply_eq_of_holonomy_eq {X : Type} [TopologicalSpace X]
    [PathConnectedSpace X] [LocallyPathConnectedSpace X] (P Q : PrincipalBundleB Γ X) {x : X}
    (e : P.proj ⁻¹' {x}) (e' : Q.proj ⁻¹' {x}) (h : P.holonomy e = Q.holonomy e') :
    ∃ f : P ⟶ Q, f.toFun e = e' := by
  have H : P.isQuotientCoveringMap.fundamentalGroupToMulOpposite e =
      Q.isQuotientCoveringMap.fundamentalGroupToMulOpposite e' := by
    ext γ
    rw [← op_op_holonomy, ← op_op_holonomy, h]
  obtain ⟨φ, hφ, hφp, hφG, hφe⟩ :=
    P.isQuotientCoveringMap.exists_equivariant_map Q.isQuotientCoveringMap e e' H
  exact ⟨⟨φ, hφ, hφG, hφp⟩, hφe⟩

end PrincipalBundleB

namespace BasedBundle

variable {X : Type} [TopologicalSpace X] {ι : Type} {y : ι → X}

/-- Two based bundles are isomorphic exactly when there is a morphism from the one to the
other: every morphism of based bundles is an isomorphism. -/
theorem mk_eq_mk_iff_nonempty_hom {Q Q' : BasedBundle Γ y} :
    (Quotient.mk (isIsomorphicSetoid (BasedBundle Γ y)) Q = Quotient.mk _ Q') ↔
      Nonempty (Q ⟶ Q') := by
  rw [Quotient.eq]
  constructor
  · rintro ⟨i⟩
    exact ⟨i.hom⟩
  · rintro ⟨f⟩
    have hf := PrincipalBundleB.isIso_hom f.hom
    have hinv : ∀ i, PrincipalBundleB.Hom.toFun (inv f.hom) (Q'.point i) = Q.point i := fun i => by
      rw [← f.map_point i]
      exact congrFun (congrArg PrincipalBundleB.Hom.toFun (IsIso.hom_inv_id f.hom)) (Q.point i)
    exact ⟨⟨f, ⟨inv f.hom, hinv⟩, Hom.ext (IsIso.hom_inv_id f.hom),
      Hom.ext (IsIso.inv_hom_id f.hom)⟩⟩

/-- A morphism of based bundles preserves the holonomy at every chosen point. -/
theorem holonomy_point_eq_of_hom {Q Q' : BasedBundle Γ y} (f : Q ⟶ Q') (i : ι) :
    Q'.bundle.holonomy ⟨Q'.point i, Q'.proj_point i⟩ =
      Q.bundle.holonomy ⟨Q.point i, Q.proj_point i⟩ := by
  have h := PrincipalBundleB.holonomy_eq_of_hom f.hom
    (⟨Q.point i, Q.proj_point i⟩ : Q.bundle.proj ⁻¹' {y i})
  refine Eq.trans ?_ h
  congr 1
  exact Subtype.ext (f.map_point i).symm

end BasedBundle

/-! ### The models -/

/-- The holonomy `x` of a bundle over the circle around the circle, at a point `e` over the base
point. -/
def circleLoopHolonomy (R : PrincipalBundleB Γ Circle) (e : R.TotalSpace) (he : R.proj e = 1) :
    Γ :=
  R.holonomy (x := 1) ⟨e, he⟩ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk circleLoop))

/-- Every element of the group is the holonomy around the circle of a bundle over the circle. -/
theorem exists_circleLoopHolonomy_eq (x : Γ) :
    ∃ (R : PrincipalBundleB Γ Circle) (e : R.TotalSpace) (he : R.proj e = 1),
      circleLoopHolonomy R e he = x := by
  have : LocallyPathConnectedSpace Circle :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 1)) Circle
  have : PathConnectedSpace Circle := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  obtain ⟨R, ⟨e, he⟩, h⟩ := PrincipalBundleB.exists_holonomy_eq
    (ChartedSpace.semilocallySimplyConnected (EuclideanSpace ℝ (Fin 1)) Circle)
    ((zpowersHom Γ x).comp (Circle.fundamentalGroupEquiv (Circle.exp 0)).toMonoidHom)
  have key : ∀ (z : Circle) (hz : z = Circle.exp 0) (he' : R.proj e = z),
      R.holonomy (x := z) ⟨e, he'⟩ (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk ((Circle.loop 0 1).cast hz hz))) = x := by
    intro z hz he'
    subst hz
    have h1 := DFunLike.congr_fun h
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Circle.loop 0 1)))
    rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, Circle.fundamentalGroupEquiv_loop,
      zpowersHom_apply, toAdd_ofAdd, zpow_one] at h1
    exact h1
  exact ⟨R, e, he.trans Circle.exp_zero, key 1 Circle.exp_zero.symm _⟩

/-- Moving the point `e` to `e a⁻¹` conjugates the holonomy `x` to `a x a⁻¹`. -/
theorem circleLoopHolonomy_op_inv_smul (R : PrincipalBundleB Γ Circle) (e : R.TotalSpace)
    (he : R.proj e = 1) (a : Γ) :
    circleLoopHolonomy R (op a⁻¹ • e) ((R.isQuotientCoveringMap.map_smul _).trans he) =
      a * circleLoopHolonomy R e he * a⁻¹ := by
  have h := R.holonomy_smul (x := 1) ⟨e, he⟩ a⁻¹
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk circleLoop))
  rw [inv_inv] at h
  exact h

/-- The model `[T]` over the cylinder of a principal bundle `R` over the circle with a point `e`
over the base point and a group element `g`: the bundle which is `R` over every circle
`{t} × S¹`, with the chosen points `e` over `(0, 1)` and `e g⁻¹` over `(1, 1)`. -/
def cylinderModel (R : PrincipalBundleB Γ Circle) (e : R.TotalSpace) (he : R.proj e = 1)
    (g : Γ) : BasedBundle Γ cylinderPoints where
  bundle := R.pullback cylinderToCircle
  point := ![⟨(cylinderPoints 0, e), he.symm⟩,
    ⟨(cylinderPoints 1, op g⁻¹ • e), ((R.isQuotientCoveringMap.map_smul _).trans he).symm⟩]
  proj_point := Fin.forall_fin_two.2 ⟨rfl, rfl⟩

/-- The holonomy of a model around the boundary circle `{0} × S¹`, at the chosen point, is the
holonomy of the bundle over the circle around the circle. -/
theorem holonomy_cylinderModel (R : PrincipalBundleB Γ Circle) (e : R.TotalSpace)
    (he : R.proj e = 1) (g : Γ) :
    (cylinderModel R e he g).bundle.holonomy
        ⟨(cylinderModel R e he g).point 0, (cylinderModel R e he g).proj_point 0⟩
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk cylinderLoop)) =
      circleLoopHolonomy R e he :=
  R.holonomy_pullback cylinderToCircle e he.symm cylinderLoop

/-- The parallel transport of a model along the segment `[0, 1] × {1}` is `g`: the lift of the
segment which starts at the chosen point over `(0, 1)` ends at the chosen point over `(1, 1)`
moved by `g`. -/
theorem exists_lift_cylinderModel (R : PrincipalBundleB Γ Circle) (e : R.TotalSpace)
    (he : R.proj e = 1) (g : Γ) :
    ∃ L : C(I, (cylinderModel R e he g).bundle.TotalSpace),
      L 0 = (cylinderModel R e he g).point 0 ∧
      (∀ t, (cylinderModel R e he g).bundle.proj (L t) = (t, 1)) ∧
      L 1 = op g • (cylinderModel R e he g).point 1 := by
  refine ⟨⟨fun t => ⟨((t, 1), e), he.symm⟩, Continuous.subtype_mk (by fun_prop) _⟩, rfl,
    fun t => rfl, ?_⟩
  refine Subtype.ext (Prod.ext rfl ?_)
  change e = op g • op g⁻¹ • e
  rw [← mul_smul, ← op_mul, inv_mul_cancel, op_one, one_smul]

/-- Every based bundle over the cylinder is isomorphic to a model, whose bundle over the circle
is the restriction to the boundary circle `{0} × S¹`. -/
theorem exists_hom_cylinderModel (Q : BasedBundle Γ cylinderPoints) :
    ∃ (R : PrincipalBundleB Γ Circle) (e : R.TotalSpace) (he : R.proj e = 1) (g : Γ),
      Nonempty (Q ⟶ cylinderModel R e he g) := by
  have := pathConnectedSpace_unitInterval_prod_circle
  have := locallyPathConnectedSpace_unitInterval_prod_circle
  have he0 : circleToCylinder 1 = Q.bundle.proj (Q.point 0) := (Q.proj_point 0).symm
  let R : PrincipalBundleB Γ Circle := Q.bundle.pullback circleToCylinder
  let e : R.TotalSpace := ⟨(1, Q.point 0), he0⟩
  have he : R.proj e = 1 := rfl
  have hhol : Q.bundle.holonomy ⟨Q.point 0, Q.proj_point 0⟩ =
      (cylinderModel R e he 1).bundle.holonomy
        ⟨(cylinderModel R e he 1).point 0, (cylinderModel R e he 1).proj_point 0⟩ := by
    apply monoidHom_eq_of_apply_cylinderLoop_eq
    rw [holonomy_cylinderModel]
    exact (Q.bundle.holonomy_pullback circleToCylinder (Q.point 0) he0 circleLoop).symm
  obtain ⟨φ, hφ⟩ := PrincipalBundleB.exists_hom_apply_eq_of_holonomy_eq Q.bundle
    (cylinderModel R e he 1).bundle
    (⟨Q.point 0, Q.proj_point 0⟩ : Q.bundle.proj ⁻¹' {cylinderPoints 0})
    (⟨(cylinderModel R e he 1).point 0, (cylinderModel R e he 1).proj_point 0⟩ :
      (cylinderModel R e he 1).bundle.proj ⁻¹' {cylinderPoints 0}) hhol
  have hproj : (φ.toFun (Q.point 1)).1.1 = cylinderPoints 1 :=
    (φ.proj_toFun (Q.point 1)).trans (Q.proj_point 1)
  have hr : R.proj (φ.toFun (Q.point 1)).1.2 = R.proj e := by
    rw [← (φ.toFun (Q.point 1)).2, hproj]
    rfl
  obtain ⟨a, ha⟩ := R.isQuotientCoveringMap.apply_eq_iff_mem_orbit.mp hr
  refine ⟨R, e, he, (unop a)⁻¹, ⟨⟨φ, ?_⟩⟩⟩
  refine Fin.forall_fin_two.2 ⟨hφ, ?_⟩
  refine Subtype.ext (Prod.ext hproj ?_)
  change _ = op (unop a)⁻¹⁻¹ • e
  rw [inv_inv, op_unop]
  exact ha.symm

/-- Two models are isomorphic exactly when they have the same holonomy `x` and the same parallel
transport `g`. -/
theorem nonempty_hom_cylinderModel_iff (R R' : PrincipalBundleB Γ Circle) (e : R.TotalSpace)
    (he : R.proj e = 1) (e' : R'.TotalSpace) (he' : R'.proj e' = 1) (g g' : Γ) :
    Nonempty (cylinderModel R e he g ⟶ cylinderModel R' e' he' g') ↔
      circleLoopHolonomy R e he = circleLoopHolonomy R' e' he' ∧ g = g' := by
  have : LocallyPathConnectedSpace Circle :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 1)) Circle
  have : PathConnectedSpace Circle := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  constructor
  · rintro ⟨f⟩
    have hx : circleLoopHolonomy R e he = circleLoopHolonomy R' e' he' := by
      have h := BasedBundle.holonomy_point_eq_of_hom f 0
      rw [← holonomy_cylinderModel R e he g, ← holonomy_cylinderModel R' e' he' g', h]
    refine ⟨hx, ?_⟩
    -- the map `f` on the segment `[0, 1] × {1}` through `e`
    let c : I → R'.TotalSpace := fun t =>
      (f.hom.toFun (⟨((t, 1), e), he.symm⟩ : (R.pullback cylinderToCircle).TotalSpace)).1.2
    have hc : Continuous c := by
      have h1 : Continuous fun t : I =>
          (⟨((t, 1), e), he.symm⟩ : (R.pullback cylinderToCircle).TotalSpace) :=
        Continuous.subtype_mk (by fun_prop) _
      exact continuous_snd.comp (continuous_subtype_val.comp (f.hom.continuous_toFun.comp h1))
    have hproj : ∀ t, R'.proj (c t) = 1 := fun t => by
      have h1 :=
        (f.hom.toFun (⟨((t, 1), e), he.symm⟩ : (R.pullback cylinderToCircle).TotalSpace)).2
      have h2 :=
        f.hom.proj_toFun (⟨((t, 1), e), he.symm⟩ : (R.pullback cylinderToCircle).TotalSpace)
      rw [← h1]
      exact congrArg Prod.snd h2
    have h0 : c 0 = e' := congrArg (fun q => q.1.2) (f.map_point 0)
    have hconst : c = fun _ => e' :=
      R'.isQuotientCoveringMap.isCoveringMap.eq_of_comp_eq hc continuous_const
        (funext fun t => (hproj t).trans he'.symm) 0 h0
    have h1 : op g⁻¹ • c 1 = op g'⁻¹ • e' := by
      have h2 := congrArg (fun q => q.1.2) (f.map_point 1)
      refine Eq.trans ?_ h2
      exact congrArg (fun q => q.1.2) (f.hom.map_smul' (op g⁻¹)
        (⟨((1, 1), e), he.symm⟩ : (R.pullback cylinderToCircle).TotalSpace)).symm
    rw [hconst] at h1
    have h3 : (op g'⁻¹)⁻¹ * op g⁻¹ = 1 :=
      R'.isQuotientCoveringMap.eq_one_of_smul_eq (e := e')
        (by rw [mul_smul, h1, inv_smul_smul])
    exact inv_injective (op_injective (inv_mul_eq_one.mp h3).symm)
  · rintro ⟨hx, rfl⟩
    obtain ⟨ψ, hψ⟩ := PrincipalBundleB.exists_hom_apply_eq_of_holonomy_eq R R'
      (⟨e, he⟩ : R.proj ⁻¹' {1}) (⟨e', he'⟩ : R'.proj ⁻¹' {1})
      (monoidHom_eq_of_apply_circleLoop_eq hx)
    refine ⟨⟨ψ.pullback cylinderToCircle, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩⟩
    · exact Subtype.ext (Prod.ext rfl hψ)
    · refine Subtype.ext (Prod.ext rfl ?_)
      change ψ.toFun (op g⁻¹ • e) = op g⁻¹ • e'
      rw [ψ.map_smul', hψ]

/-! ### The pieces of a model -/

/-- The restriction of the bundle of a model to a half of the cylinder, read over the cylinder,
is the bundle of the model again: the point `(y, ((s + t) / 2, z), e)` goes to `(y, e)`. -/
def cylinderHalfHom (R : PrincipalBundleB Γ Circle) (s : Fin 2) :
    (R.pullback cylinderToCircle).pullback (cylinderHalf s) ⟶ R.pullback cylinderToCircle where
  toFun := fun q : {q : (I × Circle) × {r : (I × Circle) × R.TotalSpace //
      cylinderToCircle r.1 = R.proj r.2} // cylinderHalf s q.1 = q.2.1.1} =>
    (⟨(q.1.1, q.1.2.1.2), (congrArg Prod.snd q.2).trans q.1.2.2⟩ :
      {r : (I × Circle) × R.TotalSpace // cylinderToCircle r.1 = R.proj r.2})
  continuous_toFun := Continuous.subtype_mk
    ((continuous_fst.comp continuous_subtype_val).prodMk
      (continuous_snd.comp (continuous_subtype_val.comp
        (continuous_snd.comp continuous_subtype_val)))) _
  map_smul' _ _ := rfl
  proj_toFun _ := rfl

/-- The point `e a⁻¹` of a model over the base point `(1/2, 1)` of the middle circle. -/
def cylinderModelMid (R : PrincipalBundleB Γ Circle) (e : R.TotalSpace) (he : R.proj e = 1)
    (a : Γ) : (R.pullback cylinderToCircle).TotalSpace :=
  ⟨(cylinderMid, op a⁻¹ • e), ((R.isQuotientCoveringMap.map_smul _).trans he).symm⟩

/-- Every point of a model over `(1/2, 1)` is one of the points `e a⁻¹`. -/
theorem exists_eq_cylinderModelMid (R : PrincipalBundleB Γ Circle) (e : R.TotalSpace)
    (he : R.proj e = 1) (g : Γ) (p : (cylinderModel R e he g).bundle.TotalSpace)
    (hp : (cylinderModel R e he g).bundle.proj p = cylinderMid) :
    ∃ a : Γ, p = cylinderModelMid R e he a := by
  have hr : R.proj p.1.2 = R.proj e := by
    rw [← p.2, show p.1.1 = cylinderMid from hp]
    exact he.symm
  obtain ⟨a, ha⟩ := R.isQuotientCoveringMap.apply_eq_iff_mem_orbit.mp hr
  refine ⟨(unop a)⁻¹, Subtype.ext (Prod.ext hp ?_)⟩
  change _ = op (unop a)⁻¹⁻¹ • e
  rw [inv_inv, op_unop]
  exact ha.symm

/-- The first piece of the model with `⟨x, g⟩` cut at the point `e a⁻¹` is the model with
`⟨x, a⟩`. -/
theorem nonempty_hom_cylinderFirst_cylinderModel (R : PrincipalBundleB Γ Circle)
    (e : R.TotalSpace) (he : R.proj e = 1) (g a : Γ) :
    Nonempty ((cylinderModel R e he g).cylinderFirst (cylinderModelMid R e he a) rfl ⟶
      cylinderModel R e he a) :=
  ⟨⟨cylinderHalfHom R 0, Fin.forall_fin_two.2 ⟨rfl, rfl⟩⟩⟩

/-- The second piece of the model with `⟨x, g⟩` cut at the point `e a⁻¹` is the model with
`⟨a x a⁻¹, g a⁻¹⟩`, whose bundle over the circle has the point `e a⁻¹`. -/
theorem nonempty_hom_cylinderSecond_cylinderModel (R : PrincipalBundleB Γ Circle)
    (e : R.TotalSpace) (he : R.proj e = 1) (g a : Γ) :
    Nonempty ((cylinderModel R e he g).cylinderSecond (cylinderModelMid R e he a) rfl ⟶
      cylinderModel R (op a⁻¹ • e) ((R.isQuotientCoveringMap.map_smul _).trans he)
        (g * a⁻¹)) := by
  refine ⟨⟨cylinderHalfHom R 1, Fin.forall_fin_two.2 ⟨rfl, ?_⟩⟩⟩
  refine Subtype.ext (Prod.ext rfl ?_)
  change op g⁻¹ • e = op (g * a⁻¹)⁻¹ • op a⁻¹ • e
  rw [← mul_smul, ← op_mul, mul_inv_rev, inv_inv, inv_mul_cancel_left]

/-- Cutting is compatible with morphisms: a morphism of based bundles over the cylinder gives a
morphism of the first pieces, cut at corresponding points. -/
theorem nonempty_hom_cylinderFirst {Q Q' : BasedBundle Γ cylinderPoints} (f : Q ⟶ Q')
    (p : Q.bundle.TotalSpace) (hp : Q.bundle.proj p = cylinderMid) :
    Nonempty (Q.cylinderFirst p hp ⟶
      Q'.cylinderFirst (f.hom.toFun p) ((f.hom.proj_toFun p).trans hp)) :=
  ⟨⟨f.hom.pullback (cylinderHalf 0), Fin.forall_fin_two.2
    ⟨Subtype.ext (Prod.ext rfl (f.map_point 0)), rfl⟩⟩⟩

/-- Cutting is compatible with morphisms: a morphism of based bundles over the cylinder gives a
morphism of the second pieces, cut at corresponding points. -/
theorem nonempty_hom_cylinderSecond {Q Q' : BasedBundle Γ cylinderPoints} (f : Q ⟶ Q')
    (p : Q.bundle.TotalSpace) (hp : Q.bundle.proj p = cylinderMid) :
    Nonempty (Q.cylinderSecond p hp ⟶
      Q'.cylinderSecond (f.hom.toFun p) ((f.hom.proj_toFun p).trans hp)) :=
  ⟨⟨f.hom.pullback (cylinderHalf 1), Fin.forall_fin_two.2
    ⟨rfl, Subtype.ext (Prod.ext rfl (f.map_point 1))⟩⟩⟩

/-! ### The classes -/

/-- The isomorphism class `[T]` of a model. -/
def cylinderClass (R : PrincipalBundleB Γ Circle) (e : R.TotalSpace) (he : R.proj e = 1)
    (g : Γ) : Quotient (isIsomorphicSetoid (BasedBundle Γ cylinderPoints)) :=
  Quotient.mk _ (cylinderModel R e he g)

/-- Two models have the same class exactly when they have the same holonomy `x` and the same
parallel transport `g`. -/
theorem cylinderClass_eq_iff (R R' : PrincipalBundleB Γ Circle) (e : R.TotalSpace)
    (he : R.proj e = 1) (e' : R'.TotalSpace) (he' : R'.proj e' = 1) (g g' : Γ) :
    cylinderClass R e he g = cylinderClass R' e' he' g' ↔
      circleLoopHolonomy R e he = circleLoopHolonomy R' e' he' ∧ g = g' :=
  BasedBundle.mk_eq_mk_iff_nonempty_hom.trans (nonempty_hom_cylinderModel_iff R R' e he e' he' g g')

/-- Every class of based bundles over the cylinder is the class of a model. -/
theorem exists_eq_cylinderClass (c : Quotient (isIsomorphicSetoid (BasedBundle Γ cylinderPoints))) :
    ∃ (R : PrincipalBundleB Γ Circle) (e : R.TotalSpace) (he : R.proj e = 1) (g : Γ),
      c = cylinderClass R e he g := by
  induction c using Quotient.inductionOn with | _ Q => ?_
  obtain ⟨R, e, he, g, hf⟩ := exists_hom_cylinderModel Q
  exact ⟨R, e, he, g, BasedBundle.mk_eq_mk_iff_nonempty_hom.mpr hf⟩

/-- The first piece of the model with `⟨x, g⟩`, cut at the point `e a⁻¹`, has the class of the
model with `⟨x, a⟩`. -/
theorem cylinderClass_cylinderFirst (R : PrincipalBundleB Γ Circle) (e : R.TotalSpace)
    (he : R.proj e = 1) (g a : Γ) :
    Quotient.mk (isIsomorphicSetoid (BasedBundle Γ cylinderPoints))
        ((cylinderModel R e he g).cylinderFirst (cylinderModelMid R e he a) rfl) =
      cylinderClass R e he a :=
  BasedBundle.mk_eq_mk_iff_nonempty_hom.mpr (nonempty_hom_cylinderFirst_cylinderModel R e he g a)

/-- The second piece of the model with `⟨x, g⟩`, cut at the point `e a⁻¹`, has the class of the
model with `⟨a x a⁻¹, g a⁻¹⟩`. -/
theorem cylinderClass_cylinderSecond (R : PrincipalBundleB Γ Circle) (e : R.TotalSpace)
    (he : R.proj e = 1) (g a : Γ) :
    Quotient.mk (isIsomorphicSetoid (BasedBundle Γ cylinderPoints))
        ((cylinderModel R e he g).cylinderSecond (cylinderModelMid R e he a) rfl) =
      cylinderClass R (op a⁻¹ • e) ((R.isQuotientCoveringMap.map_smul _).trans he) (g * a⁻¹) :=
  BasedBundle.mk_eq_mk_iff_nonempty_hom.mpr (nonempty_hom_cylinderSecond_cylinderModel R e he g a)

/-- Every cut of a based bundle over the cylinder along the middle circle is the cut of a model
with some `⟨x, g⟩` at a point `e a⁻¹`: the pieces have the classes of the models with `⟨x, a⟩`
and with `⟨a x a⁻¹, g a⁻¹⟩`. -/
theorem exists_cylinderClass_cut (Q : BasedBundle Γ cylinderPoints) (p : Q.bundle.TotalSpace)
    (hp : Q.bundle.proj p = cylinderMid) :
    ∃ (R : PrincipalBundleB Γ Circle) (e : R.TotalSpace) (he : R.proj e = 1) (g a : Γ),
      Quotient.mk _ Q = cylinderClass R e he g ∧
      Quotient.mk _ (Q.cylinderFirst p hp) = cylinderClass R e he a ∧
      Quotient.mk _ (Q.cylinderSecond p hp) =
        cylinderClass R (op a⁻¹ • e) ((R.isQuotientCoveringMap.map_smul _).trans he)
          (g * a⁻¹) := by
  obtain ⟨R, e, he, g, ⟨f⟩⟩ := exists_hom_cylinderModel Q
  obtain ⟨a, ha⟩ := exists_eq_cylinderModelMid R e he g (f.hom.toFun p)
    ((f.hom.proj_toFun p).trans hp)
  have key : ∀ (p' : (cylinderModel R e he g).bundle.TotalSpace)
      (hp' : (cylinderModel R e he g).bundle.proj p' = cylinderMid),
      p' = cylinderModelMid R e he a →
      Quotient.mk (isIsomorphicSetoid (BasedBundle Γ cylinderPoints))
          ((cylinderModel R e he g).cylinderFirst p' hp') = cylinderClass R e he a ∧
        Quotient.mk (isIsomorphicSetoid (BasedBundle Γ cylinderPoints))
          ((cylinderModel R e he g).cylinderSecond p' hp') =
          cylinderClass R (op a⁻¹ • e) ((R.isQuotientCoveringMap.map_smul _).trans he)
            (g * a⁻¹) := by
    rintro p' hp' rfl
    exact ⟨cylinderClass_cylinderFirst R e he g a, cylinderClass_cylinderSecond R e he g a⟩
  obtain ⟨k1, k2⟩ := key _ ((f.hom.proj_toFun p).trans hp) ha
  exact ⟨R, e, he, g, a, BasedBundle.mk_eq_mk_iff_nonempty_hom.mpr ⟨f⟩,
    (BasedBundle.mk_eq_mk_iff_nonempty_hom.mpr (nonempty_hom_cylinderFirst f p hp)).trans k1,
    (BasedBundle.mk_eq_mk_iff_nonempty_hom.mpr (nonempty_hom_cylinderSecond f p hp)).trans k2⟩

end

end FiniteGauge
