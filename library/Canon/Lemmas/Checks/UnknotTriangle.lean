/-
The type D structure of the exterior of the unknot with the framing one, and its pairings.
-/
import Canon.Lemmas.BorderedFloer.DiagramTransport
import Canon.Lemmas.Checks.SurgeryTriangleMaps
import Canon.Lemmas.Surgery.UnknotSolidTorus

/-!
# The surgery exact triangle of the unknot

The exterior of the unknot with the framing one is the solid torus of slope `-1`. Pairing it with
the solid tori of slopes `-1`, `0` and `∞` gives groups of dimension two, one and one.

## Main results

* `Checks.SurgeryTriangle.isCFD_unknotExterior`: the type D structure of the exterior.
* `Checks.SurgeryTriangle.finrank_homology_minusOneTorus`,
  `Checks.SurgeryTriangle.finrank_homology_zeroTorus`,
  `Checks.SurgeryTriangle.finrank_homology_infinityTorus`: the dimensions of the three pairings.
-/

open scoped Manifold Real
open Set Metric Topology BorderedFloer BorderedFloer.CurvePairing BorderedFloer.SolidDiagram
  BorderedFloer.SolidTorus BorderedFloer.TorusAlgebra Published2.HatFloer

noncomputable section

namespace Checks.SurgeryTriangle

/-! ### The exterior -/

/-- The plane is mapped onto the boundary torus of a tube. -/
theorem range_reversedBoundaryMap {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {K : Knot.Link (𝓡 3) M 1} (T : Knot.Tube K) :
    range (reversedBoundaryMap T) = T.boundaryTorus 0 := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨_, ⟨mem_univ _, ?_⟩, rfl⟩
    have h := Complex.norm_exp_ofReal_mul_I (2 * π * x.2)
    push_cast at h
    simpa using h
  · rintro ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
    refine ⟨(-t / (2 * π), Complex.arg w / (2 * π)), ?_⟩
    have h := Complex.norm_mul_exp_arg_mul_I w
    rw [mem_sphere_zero_iff_norm.1 hw, Complex.ofReal_one, one_mul] at h
    rw [reversedBoundaryMap]
    congr 2
    · field_simp
    · conv_rhs => rw [← h]
      congr 2
      push_cast
      field_simp

/-- A homeomorphic image of the solid torus is a bordered manifold. -/
theorem isBorderedStructure_image {X : Type} [TopologicalSpace X] (e : Space ≃ₜ X) :
    IsBorderedStructure (e '' edge) (e ∘ solidParam) where
  isTopologicalManifold := isTopologicalManifold_space.of_homeomorph e
  compactSpace := e.compactSpace
  connectedSpace := have := connectedSpace_space; e.surjective.connectedSpace e.continuous
  orientable := nonempty_orientation_of_isOpenEmbedding e.symm.isOpenEmbedding
  boundary_eq := by rw [← TopManifold.image_boundary e, boundary_space]
  continuous := e.continuous.comp isBorderedStructure_solid.continuous
  range_eq := by rw [range_comp, isBorderedStructure_solid.range_eq]
  apply_eq_iff x y := e.injective.eq_iff.trans (isBorderedStructure_solid.apply_eq_iff x y)

/-- The two models of the solid torus, with the disc reflected. -/
def shrink : Space ≃ₜ closedBall (0 : ℂ) 1 × Circle :=
  (((Homeomorph.mulLeft₀ (2⁻¹ : ℂ) (by norm_num)).trans
      Complex.conjCLE.toHomeomorph).subtype (p := (· ∈ closedBall (0 : ℂ) 2))
      (q := (· ∈ closedBall (0 : ℂ) 1)) (fun z => by
        simp [inv_mul_le_iff₀])).prodCongr (.refl Circle)

/-- The values on the boundary torus. -/
theorem shrink_polar (u v : Circle) : shrink (polar ⟨2, zero_le_two, le_rfl⟩ u v) =
    (⟨((u⁻¹ : Circle) : ℂ), mem_closedBall_zero_iff.2 (u⁻¹).norm_coe.le⟩, v) := by
  refine Prod.ext (Subtype.ext ?_) rfl
  show (starRingEnd ℂ) (2⁻¹ * (((2 : ℝ) : ℂ) * (u : ℂ))) = ((u⁻¹ : Circle) : ℂ)
  rw [Circle.coe_inv_eq_conj, Complex.ofReal_ofNat, inv_mul_cancel_left₀ two_ne_zero]

/-- The solid torus as the exterior of the unknot. -/
def unknotExterior : Space ≃ₜ (Knot.SphereTube.tube 1).exterior :=
  (shrink.trans Surgery.Unknot.exteriorHomeo).trans
    (Homeomorph.setCongr (Surgery.Unknot.exterior_tube 1).symm)

/-- Equal subsets are homeomorphic by a map that does not move the points. -/
theorem coe_setCongr {X : Type*} [TopologicalSpace X] {s t : Set X} (h : s = t) (x : s) :
    ((Homeomorph.setCongr h x : t) : X) = x := rfl

/-- The homeomorphism in terms of that of the exterior. -/
theorem coe_unknotExterior (y : Space) :
    (unknotExterior y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      Surgery.Unknot.exteriorHomeo (shrink y) := by
  rw [unknotExterior, Homeomorph.trans_apply, coe_setCongr, Homeomorph.trans_apply]

/-- On the boundary the solid torus is mapped along the parametrisation of the boundary torus. -/
theorem unknotExterior_solidParam (x : ℝ × ℝ) :
    (unknotExterior (solidParam x) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      reversedBoundaryMap (Knot.SphereTube.tube 1) x := by
  have h1 : reversedBoundaryMap (Knot.SphereTube.tube 1) x = Knot.SphereTube.tubeMap 1
    (-(2 * π * x.1), Complex.exp (2 * π * x.2 * Complex.I)) := rfl
  rw [h1, coe_unknotExterior, Surgery.Unknot.tubeMap_eq, zpow_one, solidParam, shrink_polar,
    Surgery.Unknot.coe_exteriorHomeo_circle, ← Circle.exp_neg]
  congr 1
  rw [mul_sub, sub_eq_neg_add, Circle.exp_add, Circle.coe_mul, Circle.coe_exp (2 * π * x.2)]
  push_cast
  rfl

/-- **The exterior of the unknot** with the framing one has the type D structure of the solid torus
of slope `-1`. -/
theorem isCFD_unknotExterior : IsCFD
    (Subtype.val ⁻¹' (Knot.SphereTube.tube 1).boundaryTorus 0 :
      Set (Knot.SphereTube.tube 1).exterior)
    (unknotExterior ∘ solidParam) minusOneTorus := by
  have h := DiagramTransport.isCFD_of_homeomorph unknotExterior
    (isBorderedStructure_image unknotExterior) (fun _ => rfl) CurveInvariantModel.slopeOne_isCFD
  rw [← minusOneTorus_eq] at h
  have hb : (Subtype.val ⁻¹' (Knot.SphereTube.tube 1).boundaryTorus 0 :
      Set (Knot.SphereTube.tube 1).exterior) = unknotExterior '' edge := by
    rw [← isBorderedStructure_solid.range_eq, ← range_reversedBoundaryMap]
    ext y
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨_, mem_range_self x, Subtype.ext ((unknotExterior_solidParam x).trans hx)⟩
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨x, (unknotExterior_solidParam x).symm⟩
  rwa [hb]

/-! ### The pairings -/

/-- A functional that detects the homology shows that its dimension is one. -/
theorem finrank_homology_eq_one {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {d : V →ₗ[K] V} (f : V →ₗ[K] K) (hf : ∀ v, f (d v) = 0) {z : V} (hz : d z = 0) (hz1 : f z = 1)
    (h : ∀ v, d v = 0 → f v = 0 → ∃ u, d u = v) : Module.finrank K (homology d) = 1 := by
  have hs : Function.Surjective (f.comp (LinearMap.ker d).subtype) := fun k =>
    ⟨k • ⟨z, hz⟩, by simp [hz1]⟩
  have hk : (LinearMap.range d).submoduleOf (LinearMap.ker d) =
      LinearMap.ker (f.comp (LinearMap.ker d).subtype) := by
    ext ⟨v, hv⟩
    constructor
    · rintro ⟨u, hu⟩
      exact (congrArg f hu.symm).trans (hf u)
    · exact fun h' => h v hv h'
  rw [((Submodule.quotEquivOfEq _ _ hk).trans
    (LinearMap.quotKerEquivOfSurjective _ hs)).finrank_eq, Module.finrank_self]

/-- The morphisms from the solid torus of slope `-1` to that of slope `0`. -/
def toZero (c : Fin 3 → ZMod 2) : morphisms minusOneTorus zeroTorus :=
  ⟨!![ofCoeffs (c 0) 0 0 0 0 (c 1) 0 0; ofCoeffs 0 0 0 (c 2) 0 0 0 0], fun x y => by
    fin_cases x <;> fin_cases y <;> revert c <;> decide +kernel⟩

/-- The morphisms are given by three coefficients. -/
theorem exists_toZero (f : morphisms minusOneTorus zeroTorus) : ∃ c, toZero c = f := by
  have h0 : ι 0 * f.1 0 0 * ι 0 = f.1 0 0 := f.2 0 0
  have h1 : ι 1 * f.1 1 0 * ι 0 = f.1 1 0 := f.2 1 0
  refine ⟨![e₀ (f.1 0 0), r₁₂ (f.1 0 0), r₂ (f.1 1 0)], Subtype.ext (Matrix.ext fun x y => ?_)⟩
  fin_cases y
  fin_cases x
  · show ofCoeffs (e₀ (f.1 0 0)) 0 0 0 0 (r₁₂ (f.1 0 0)) 0 0 = f.1 0 0
    rw [← h0]
    ext <;> simp [mul_def, ι]
  · show ofCoeffs 0 0 0 (r₂ (f.1 1 0)) 0 0 0 0 = f.1 1 0
    rw [← h1]
    ext <;> simp [mul_def, ι]

/-- The morphisms to the solid torus of slope `0` have homology of dimension one. -/
theorem finrank_homology_zeroTorus :
    Module.finrank (ZMod 2) (homology (morphismDiff minusOneTorus zeroTorus)) = 1 := by
  let f : morphisms minusOneTorus zeroTorus →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun g => r₂ (g.1 1 0)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine finrank_homology_eq_one f (fun g => ?_) (z := toZero ![1, 0, 1]) (by decide +kernel)
    (by decide +kernel) fun g hg hf => ?_
  · obtain ⟨c, rfl⟩ := exists_toZero g
    revert c
    decide +kernel
  · obtain ⟨c, rfl⟩ := exists_toZero g
    refine ⟨toZero ![c 1, 0, 0], ?_⟩
    revert c
    decide +kernel

/-- The morphisms from the solid torus of slope `-1` to that of slope `∞`. -/
def toInfinity (c : Fin 5 → ZMod 2) : morphisms minusOneTorus infinityTorus :=
  ⟨!![ofCoeffs 0 0 (c 0) 0 (c 1) 0 0 (c 2); ofCoeffs 0 (c 3) 0 0 0 0 (c 4) 0], fun x y => by
    fin_cases x <;> fin_cases y <;> revert c <;> decide +kernel⟩

/-- The morphisms are given by five coefficients. -/
theorem exists_toInfinity (f : morphisms minusOneTorus infinityTorus) : ∃ c, toInfinity c = f := by
  have h0 : ι 0 * f.1 0 0 * ι 1 = f.1 0 0 := f.2 0 0
  have h1 : ι 1 * f.1 1 0 * ι 1 = f.1 1 0 := f.2 1 0
  refine ⟨![r₁ (f.1 0 0), r₃ (f.1 0 0), r₁₂₃ (f.1 0 0), e₁ (f.1 1 0), r₂₃ (f.1 1 0)],
    Subtype.ext (Matrix.ext fun x y => ?_)⟩
  fin_cases y
  fin_cases x
  · show ofCoeffs 0 0 (r₁ (f.1 0 0)) 0 (r₃ (f.1 0 0)) 0 0 (r₁₂₃ (f.1 0 0)) = f.1 0 0
    rw [← h0]
    ext <;> simp [mul_def, ι]
  · show ofCoeffs 0 (e₁ (f.1 1 0)) 0 0 0 0 (r₂₃ (f.1 1 0)) 0 = f.1 1 0
    rw [← h1]
    ext <;> simp [mul_def, ι]

/-- The morphisms to the solid torus of slope `∞` have homology of dimension one. -/
theorem finrank_homology_infinityTorus :
    Module.finrank (ZMod 2) (homology (morphismDiff minusOneTorus infinityTorus)) = 1 := by
  let f : morphisms minusOneTorus infinityTorus →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun g => r₃ (g.1 0 0) + r₂₃ (g.1 1 0)
      map_add' := fun a b => add_add_add_comm _ _ _ _
      map_smul' := fun c a => (mul_add _ _ _).symm }
  refine finrank_homology_eq_one f (fun g => ?_) (z := toInfinity ![0, 1, 0, 0, 0])
    (by decide +kernel) (by decide +kernel) fun g hg hf => ?_
  · obtain ⟨c, rfl⟩ := exists_toInfinity g
    revert c
    decide +kernel
  · obtain ⟨c, rfl⟩ := exists_toInfinity g
    refine ⟨toInfinity ![c 2, 0, 0, c 1, 0], ?_⟩
    revert c
    decide +kernel

/-- The composite of a cycle with the connecting morphism is a boundary. -/
theorem morphismDiff_toInfinity (c : Fin 3 → ZMod 2)
    (h : morphismDiff minusOneTorus zeroTorus (toZero c) = 0) :
    (morphismDiff minusOneTorus infinityTorus (toInfinity ![c 1, 0, 0, c 0, 0])).1 =
      (toZero c).1 * connection.1.1 := by
  revert c
  decide +kernel

/-- The composite of a cycle with the connecting morphism as the boundary of a morphism. -/
theorem morphismDiff_toInfinity_eq (c : Fin 3 → ZMod 2)
    (h : morphismDiff minusOneTorus zeroTorus (toZero c) = 0) :
    morphismDiff minusOneTorus infinityTorus (toInfinity ![c 1, 0, 0, c 0, 0]) =
      postcomp minusOneTorus connection.1.2 (toZero c) := by
  refine Subtype.ext ?_
  rw [morphismDiff_toInfinity c h]
  rfl

/-- A class is carried to zero when the composite is a boundary. -/
theorem compose_mk_eq_zero {G G' G'' : Type*} [Fintype G] [DecidableEq G] [Fintype G']
    [DecidableEq G'] [Fintype G''] [DecidableEq G''] (N : TypeD G) {N' : TypeD G'} {N'' : TypeD G''}
    (g : LinearMap.ker (morphismDiff N' N'')) (f : LinearMap.ker (morphismDiff N N'))
    {u : morphisms N N''} (hu : morphismDiff N N'' u = postcomp N g.1.2 f.1) :
    compose N g (Submodule.Quotient.mk f) = 0 := by
  rw [compose, homologyMap_mk, Submodule.Quotient.mk_eq_zero]
  exact ⟨u, hu⟩

/-- The connecting map vanishes for the solid torus of slope `-1`. -/
theorem compose_connection_eq_zero (y : homology (morphismDiff minusOneTorus zeroTorus)) :
    compose minusOneTorus connection y = 0 := by
  obtain ⟨⟨g, hg⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  obtain ⟨c, rfl⟩ := exists_toZero g
  exact compose_mk_eq_zero minusOneTorus connection ⟨toZero c, hg⟩ (morphismDiff_toInfinity_eq c hg)

/-- The dimensions in an exact triangle with a vanishing map. -/
theorem finrank_eq_add {K A B C : Type*} [Field K] [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] [Module K A] [Module K B] [Module K C] [FiniteDimensional K A]
    {α : A →ₗ[K] B} {β : B →ₗ[K] C} {γ : C →ₗ[K] A} (h : Published2.IsExactTriangle α β γ)
    (hβ : ∀ y, β y = 0) : Module.finrank K A = Module.finrank K B + Module.finrank K C := by
  have hs : Function.Surjective α := fun y => (h.exact_left y).1 (hβ y)
  have hi : Function.Injective γ := (injective_iff_map_eq_zero γ).2 fun x hx => by
    obtain ⟨y, rfl⟩ := (h.exact_middle x).1 hx
    exact hβ y
  rw [← α.finrank_range_add_finrank_ker, LinearMap.range_eq_top.2 hs, finrank_top,
    h.exact_right.linearMap_ker_eq, LinearMap.finrank_range_of_inj hi]

/-- The morphisms of the solid torus of slope `-1` have homology of dimension two. -/
theorem finrank_homology_minusOneTorus :
    Module.finrank (ZMod 2) (homology (morphismDiff minusOneTorus minusOneTorus)) = 2 := by
  rw [finrank_eq_add (isExactTriangle_compose minusOneTorus) compose_connection_eq_zero,
    finrank_homology_zeroTorus, finrank_homology_infinityTorus]

end Checks.SurgeryTriangle

end
