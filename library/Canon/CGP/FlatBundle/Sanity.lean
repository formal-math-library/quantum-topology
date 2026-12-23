/-
Tests for flat `ℂˣ`-bundles trivialised at the base points.
-/
import Canon.CGP.DecoratedSurface
import Canon.CGP.FlatBundle
import Canon.Lemmas.CGP.SphereLoop
import Canon.Lemmas.CGP.TorusBase
import Canon.Lemmas.SingularHomology.SphereTopology
import Canon.Models.FlatTorusLoops

/-!
# Tests for flat `ℂˣ`-bundles trivialised at the base points

* The surface and the points: the base points are as many as the connected components
  (`natCard_connectedComponents`), they are as many points of the complement of the removed
  points (`ncard_basePoints`), and this complement is open (`isOpen_compl`).
* The relative group is the absolute one, as the source says: forgetting the base points is a
  bijection onto the first cohomology of the complement (`forget_bijective`), so a bundle is
  determined by the values of its class on loops (`eq_of_evalLoop_eq`).  With two base points
  in one component this fails (`not_injective_forget_torus_two_base`).
* Reading as a bundle: `ℂ / 2ℤ` is identified with `ℂˣ` by `a ↦ exp(π i a)` (`unitOfClass`,
  `unitOfClass_bijective`); the holonomy along a loop (`holonomy`) is multiplicative along
  concatenated loops, invariant under homotopy, and determines the bundle
  (`eq_of_holonomy_eq`).
* Examples: on the torus with one base point, the bundle whose class has the value `a` on the
  first circle and `0` on the second (`torusBundle`), with holonomies `exp(π i a)` and `1`, so
  that the torus carries more than one bundle (`exists_ne_torus`); on the sphere with two
  points removed, the bundle whose holonomy around the removed points is a given unit and its
  inverse (`sphereBundle`); the trivial bundle, with the zero class
  (`exists_toClass_eq_zero`); the class of a decorated surface
  (`exists_toClass_eq_cohomologyClass`).
* Failing examples: the torus with two base points, with its base point removed, or with
  infinitely many points removed, carries no such bundle.
-/

namespace CGP.FlatBundle

open AlgebraicTopology BordismB

variable {S : ClosedOrientedManifold 2} {n : ℕ} {base : Fin n → S.carrier} {P : Set S.carrier}

/-! ### The surface and the points -/

/-- The base points of a surface with a flat bundle are as many as its connected components. -/
theorem natCard_connectedComponents (ω : FlatBundle S base P) :
    Nat.card (ConnectedComponents S.carrier) = n :=
  natCard_connectedComponents_of_existsUnique ω.existsUnique_base

/-- The bundle is trivialised at `n` points of the complement of the removed points. -/
theorem ncard_basePoints (ω : FlatBundle S base P) :
    (Subtype.val ⁻¹' Set.range base : Set ↥Pᶜ).ncard = n :=
  ncard_preimage_range_of_injective
    (injective_of_existsUnique_mem_connectedComponent ω.existsUnique_base) ω.base_notMem

/-- The complement of the removed points is an open subset of the surface. -/
theorem isOpen_compl (ω : FlatBundle S base P) : IsOpen Pᶜ :=
  ω.finite.isClosed.isOpen_compl

/-! ### The relative group is the absolute group -/

/-- On a surface with a flat bundle, forgetting the base points is a bijection from the first
cohomology of the complement of the removed points relative to the base points onto the first
cohomology of this complement, with coefficients in `ℂ / 2ℤ`. -/
theorem forget_bijective (ω : FlatBundle S base P) :
    Function.Bijective (relativeCohomology.forget ℤ ↥Pᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      (Subtype.val ⁻¹' Set.range base) 1) :=
  forget_bijective_of_existsUnique ω.existsUnique_base P _

/-- A flat bundle is determined by the values of its class on the loops of the complement of the
removed points. -/
theorem eq_of_evalLoop_eq (ω ω' : FlatBundle S base P)
    (h : ∀ (x : ↥Pᶜ) (γ : Path x x),
      relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ γ ω.toClass =
        relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ γ ω'.toClass) :
    ω = ω' :=
  FlatBundle.ext (relativeCohomology.eq_of_evalLoop_eq ℤ _ _
    (eq_of_joined_of_existsUnique ω.existsUnique_base P) _ _ h)

/-- Relative to two different base points, the neutral element and a point `x`, the first
cohomology of the torus with no point removed is not its first cohomology: one base point in
each component is needed. -/
theorem not_injective_forget_torus_two_base {x : Manifold.FlatTorus 2} (hx : x ≠ 0) :
    ¬ Function.Injective (relativeCohomology.forget ℤ ↥(∅ : Set flatTorus.carrier)ᶜ
      (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      (Subtype.val ⁻¹' Set.range ![(0 : Manifold.FlatTorus 2), x]) 1) :=
  have := nontrivial_complex_mod_two
  not_injective_forget_flatTorus_pair hx

/-! ### The reading as a bundle -/

/-- The identification of `ℂ / 2ℤ` with `ℂˣ`: the class of `a` goes to `exp(π i a)`. -/
noncomputable def unitOfClass : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ) →+ Additive ℂˣ :=
  QuotientAddGroup.lift _
    { toFun := fun a => Additive.ofMul
        (Units.mk0 (Complex.exp (Real.pi * Complex.I * a)) (Complex.exp_ne_zero _))
      map_zero' := congrArg Additive.ofMul (Units.ext (by simp))
      map_add' := fun a b => congrArg Additive.ofMul
        (Units.ext (by simp [mul_add, Complex.exp_add])) }
    fun a ha => congrArg Additive.ofMul (Units.ext (exp_pi_mul_I_mul_eq_one_iff.2 ha))

/-- The unit of the class of `a` is `exp(π i a)`. -/
theorem coe_unitOfClass (a : ℂ) :
    ((unitOfClass (a : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))).toMul : ℂ) =
      Complex.exp (Real.pi * Complex.I * a) :=
  rfl

/-- The class of `1` goes to `-1`. -/
theorem coe_unitOfClass_one :
    ((unitOfClass ((1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))).toMul : ℂ) = -1 := by
  rw [coe_unitOfClass, mul_one, Complex.exp_pi_mul_I]

/-- The map `a ↦ exp(π i a)` identifies `ℂ / 2ℤ` with `ℂˣ`. -/
theorem unitOfClass_bijective : Function.Bijective unitOfClass := by
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun c hc => ?_
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective c
    exact (QuotientAddGroup.eq_zero_iff _).2
      (exp_pi_mul_I_mul_eq_one_iff.1 (congrArg (fun u : ℂˣ => (u : ℂ)) (congrArg Additive.toMul hc)))
  · intro u
    obtain ⟨a, ha⟩ := exists_exp_pi_mul_I_mul_eq u.toMul.ne_zero
    exact ⟨(a : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)), congrArg Additive.ofMul (Units.ext ha)⟩

/-- The holonomy of a flat bundle along a loop of the complement of the removed points: the
unit which corresponds to the value of the class of the bundle on the loop. -/
noncomputable def holonomy (ω : FlatBundle S base P) {x : ↥Pᶜ} (γ : Path x x) : ℂˣ :=
  (unitOfClass (relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ γ
    ω.toClass)).toMul

/-- The holonomy along a constant loop is `1`. -/
theorem holonomy_refl (ω : FlatBundle S base P) (x : ↥Pᶜ) : holonomy ω (Path.refl x) = 1 := by
  rw [holonomy, relativeCohomology.evalLoop_refl, map_zero]
  rfl

/-- The holonomy along a concatenation of two loops is the product of the holonomies. -/
theorem holonomy_trans (ω : FlatBundle S base P) {x : ↥Pᶜ} (γ γ' : Path x x) :
    holonomy ω (γ.trans γ') = holonomy ω γ * holonomy ω γ' := by
  rw [holonomy, relativeCohomology.evalLoop_trans, map_add]
  rfl

/-- Homotopic loops have the same holonomy: the bundle is flat. -/
theorem holonomy_eq_of_homotopic (ω : FlatBundle S base P) {x : ↥Pᶜ} {γ γ' : Path x x}
    (h : γ.Homotopic γ') : holonomy ω γ = holonomy ω γ' := by
  rw [holonomy, relativeCohomology.evalLoop_eq_of_homotopic _ h]
  rfl

/-- A flat bundle trivialised at the base points is determined by its holonomies. -/
theorem eq_of_holonomy_eq (ω ω' : FlatBundle S base P)
    (h : ∀ (x : ↥Pᶜ) (γ : Path x x), holonomy ω γ = holonomy ω' γ) : ω = ω' :=
  eq_of_evalLoop_eq ω ω' fun x γ =>
    unitOfClass_bijective.1 (Additive.toMul.injective (h x γ))

/-! ### Examples -/

/-- The flat bundle on the torus with one base point and no removed point whose class is the
class of the first angle with the value `a`. -/
noncomputable def torusBundle (a : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    FlatBundle flatTorus (fun _ : Fin 1 => (0 : Manifold.FlatTorus 2)) ∅ where
  toClass := windingClass ℤ torusFullAngle _ (subsingleton_preimage_range_fin_one _) a
  existsUnique_base := existsUnique_mem_connectedComponent_flatTorus _
  base_notMem := fun _ h => h
  finite := Set.finite_empty

/-- The class of the bundle `torusBundle a` has the value `a` on the first circle. -/
theorem evalLoop_torusBundle_loopOne (a : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ torusLoopOne
      (torusBundle a).toClass = a :=
  evalLoop_windingClass_torusLoopOne _ (subsingleton_preimage_range_fin_one _) a

/-- The class of the bundle `torusBundle a` has the value `0` on the second circle. -/
theorem evalLoop_torusBundle_loopTwo (a : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ torusLoopTwo
      (torusBundle a).toClass = 0 :=
  evalLoop_windingClass_torusLoopTwo _ (subsingleton_preimage_range_fin_one _) a

/-- The holonomy of the bundle of the class of `a` along the first circle is `exp(π i a)`. -/
theorem holonomy_torusBundle_loopOne (a : ℂ) :
    (holonomy (torusBundle (a : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) torusLoopOne : ℂ) =
      Complex.exp (Real.pi * Complex.I * a) := by
  unfold holonomy
  rw [evalLoop_torusBundle_loopOne, coe_unitOfClass]

/-- The holonomy of the bundle `torusBundle a` along the second circle is `1`. -/
theorem holonomy_torusBundle_loopTwo (a : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    holonomy (torusBundle a) torusLoopTwo = 1 := by
  unfold holonomy
  rw [evalLoop_torusBundle_loopTwo, map_zero]
  rfl

/-- For a number `a` which is not an even integer, the holonomy of the bundle of the class of
`a` along the first circle is not `1`: the bundle is not trivial. -/
theorem holonomy_torusBundle_loopOne_ne_one {a : ℂ} (ha : ∀ k : ℤ, a ≠ 2 * k) :
    holonomy (torusBundle (a : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) torusLoopOne ≠ 1 := by
  intro h
  have h1 := congrArg (fun u : ℂˣ => (u : ℂ)) h
  simp only [holonomy_torusBundle_loopOne, Units.val_one] at h1
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (exp_pi_mul_I_mul_eq_one_iff.1 h1)
  refine ha k ?_
  rw [← hk, zsmul_eq_mul, mul_comm]

/-- The bundles `torusBundle a` are pairwise different. -/
theorem torusBundle_injective : Function.Injective torusBundle := fun a b h => by
  rw [← evalLoop_torusBundle_loopOne a, h, evalLoop_torusBundle_loopOne]

/-- The torus with one base point carries more than one flat bundle. -/
theorem exists_ne_torus :
    ∃ ω ω' : FlatBundle flatTorus (fun _ : Fin 1 => (0 : Manifold.FlatTorus 2)) ∅, ω ≠ ω' :=
  have := nontrivial_complex_mod_two
  (exists_pair_ne (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))).elim fun a ⟨b, hab⟩ =>
    ⟨torusBundle a, torusBundle b, fun h => hab (torusBundle_injective h)⟩

/-- The flat bundle on the sphere with the two poles `(1, 0, 0)` and `(-1, 0, 0)` removed, with
the base point `(0, 0, -1)`, whose class takes the value `d` on the loops winding once
counterclockwise in longitude. -/
noncomputable def sphereBundle (d : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    FlatBundle (ClosedOrientedManifold.sphere 2) (fun _ : Fin 1 => bottomPole)
      {rightPole, leftPole} where
  toClass := polarClass {rightPole, leftPole} (Set.mem_insert _ _)
    (Set.mem_insert_of_mem _ rfl) _ (subsingleton_preimage_range_const bottomPole) d
  existsUnique_base := fun x =>
    ⟨0, by rw [PreconnectedSpace.connectedComponent_eq_univ x]; trivial,
      fun j _ => Subsingleton.elim _ _⟩
  base_notMem := by
    rintro - (h | h)
    · exact bottomPole_ne_rightPole h
    · exact bottomPole_ne_leftPole h
  finite := (Set.finite_singleton _).insert _

/-- The holonomy of the bundle `sphereBundle d` along a loop which runs once, in the positive
sense, around the removed point `(1, 0, 0)` is the unit of `d`. -/
theorem holonomy_sphereBundle_right (d : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    {y : ↥({rightPole, leftPole} : Set (ClosedOrientedManifold.sphere 2).carrier)ᶜ}
    {γ : Path y y} (h : IsPositiveLoopAround (ClosedOrientedManifold.sphere 2)
      {rightPole, leftPole} rightPole γ) :
    holonomy (sphereBundle d) γ = (unitOfClass d).toMul := by
  unfold holonomy
  rw [show (sphereBundle d).toClass = polarClass {rightPole, leftPole} (Set.mem_insert _ _)
    (Set.mem_insert_of_mem _ rfl) _ (subsingleton_preimage_range_const bottomPole) d from rfl,
    IsPositiveLoopAround.evalLoop_polarClass_right _ _ _ _ d h]

/-- The holonomy of the bundle `sphereBundle d` along a loop which runs once, in the positive
sense, around the other removed point `(-1, 0, 0)` is the inverse of the unit of `d`. -/
theorem holonomy_sphereBundle_left (d : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    {y : ↥({rightPole, leftPole} : Set (ClosedOrientedManifold.sphere 2).carrier)ᶜ}
    {γ : Path y y} (h : IsPositiveLoopAround (ClosedOrientedManifold.sphere 2)
      {rightPole, leftPole} leftPole γ) :
    holonomy (sphereBundle d) γ = ((unitOfClass d).toMul)⁻¹ := by
  unfold holonomy
  rw [show (sphereBundle d).toClass = polarClass {rightPole, leftPole} (Set.mem_insert _ _)
    (Set.mem_insert_of_mem _ rfl) _ (subsingleton_preimage_range_const bottomPole) d from rfl,
    IsPositiveLoopAround.evalLoop_polarClass_left _ _ _ _ d h, map_neg]
  rfl

/-- There are loops running once around the removed point `(1, 0, 0)` of the sphere, and the
holonomy of the bundle of the class of `1` along them is `-1`. -/
theorem exists_holonomy_sphereBundle_eq_neg_one :
    ∃ (y : ↥({rightPole, leftPole} : Set (ClosedOrientedManifold.sphere 2).carrier)ᶜ)
      (γ : Path y y), IsPositiveLoopAround (ClosedOrientedManifold.sphere 2)
        {rightPole, leftPole} rightPole γ ∧
        (holonomy (sphereBundle ((1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) γ : ℂ) = -1 := by
  obtain ⟨y, γ, hγ⟩ := exists_isPositiveLoopAround (ClosedOrientedManifold.sphere 2)
    (P := {rightPole, leftPole}) ((Set.finite_singleton _).insert _) (Set.mem_insert _ _)
  exact ⟨y, γ, hγ, by rw [holonomy_sphereBundle_right _ hγ, coe_unitOfClass_one]⟩

/-- The trivial bundle: when every connected component contains exactly one base point and
finitely many points other than the base points are removed, the zero class is a flat bundle,
and its holonomy along every loop is `1`. -/
theorem exists_toClass_eq_zero (h : ∀ x : S.carrier, ∃! i, base i ∈ connectedComponent x)
    (hP : ∀ i, base i ∉ P) (hfin : P.Finite) :
    ∃ ω : FlatBundle S base P, ω.toClass = 0 ∧ ∀ (x : ↥Pᶜ) (γ : Path x x), holonomy ω γ = 1 :=
  ⟨⟨0, h, hP, hfin⟩, rfl, fun x γ => by
    rw [holonomy, map_zero, map_zero]
    rfl⟩

/-- The class of a decorated surface is a flat bundle trivialised at the base points, on the
complement of the marked points. -/
theorem exists_toClass_eq_cohomologyClass {r : ℕ} (D : DecoratedSurface r) :
    ∃ ω : FlatBundle D.surface D.base (MarkedPoint.pt '' D.marks),
      ω.toClass = D.cohomologyClass :=
  ⟨⟨D.cohomologyClass, D.existsUnique_base, D.base_notMem, D.finite_marks.image _⟩, rfl⟩

/-! ### Failing examples -/

/-- The torus with two base points, the neutral element and any point `x`, carries no flat
bundle trivialised at the base points. -/
theorem isEmpty_torus_two_base (x : Manifold.FlatTorus 2) :
    IsEmpty (FlatBundle flatTorus ![(0 : Manifold.FlatTorus 2), x] ∅) :=
  ⟨fun ω => by
    have h := natCard_connectedComponents ω
    rw [natCard_connectedComponents_flatTorus] at h
    omega⟩

/-- The torus whose base point is removed carries no flat bundle trivialised at the base
point. -/
theorem isEmpty_torus_base_removed :
    IsEmpty (FlatBundle flatTorus (fun _ : Fin 1 => (0 : Manifold.FlatTorus 2))
      ({0} : Set (Manifold.FlatTorus 2))) :=
  ⟨fun ω => ω.base_notMem 0 rfl⟩

/-- The torus with all points but the base point removed carries no flat bundle trivialised at
the base point. -/
theorem isEmpty_torus_compl_base :
    IsEmpty (FlatBundle flatTorus (fun _ : Fin 1 => (0 : Manifold.FlatTorus 2))
      ({0} : Set (Manifold.FlatTorus 2))ᶜ) :=
  ⟨fun ω => not_isOpen_singleton_flatTorus (0 : Manifold.FlatTorus 2)
    (isClosed_compl_iff.1 (isOpen_compl_iff.1 (isOpen_compl ω)))⟩

end CGP.FlatBundle
