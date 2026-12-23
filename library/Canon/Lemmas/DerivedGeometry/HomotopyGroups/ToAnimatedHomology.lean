import Canon.DerivedGeometry.DG.Homology
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ToAnimatedClasses

/-!
# The homotopy groups of the animated algebra of a dg algebra are its homology

For a `ℚ`-algebra `k` and a simplex of semifree dg algebras with vertices `Rᵢ`, the components of
the animated algebra of `Rᵢ` are `H₀(Rᵢ)` and its homotopy groups are the `Hₙ(Rᵢ)`, semilinearly
over this identification and naturally along the simplex.

* `DerivedGeometry.piZeroEquiv`, `DerivedGeometry.zeroHomologyEquiv`: components.
* `DerivedGeometry.homotopyGroupEquiv`: homotopy groups, semilinearly
  (`DerivedGeometry.homotopyGroupEquiv_smul`).
* `DerivedGeometry.piZeroEquiv_map`, `DerivedGeometry.homotopyGroupEquiv_map`: naturality.
-/

universe u

open CategoryTheory Simplicial Opposite SimplicialCategory SSet InfinityCat CommDGAlgCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k] {m : SimplexCategoryᵒᵖ}
variable (σ : (DGAlgebra k).obj m) (i : Fin (m.unop.len + 1))

omit [Algebra ℚ k] in
/-- Every component is that of a cycle of degree zero. -/
theorem surjective_piZeroClass : Function.Surjective (piZeroClass σ i) := by
  intro c
  let c₀ : π₀ (pointsSpace (simplexAlgebra σ i).1 ⟨1⟩) := c
  obtain ⟨v, hv⟩ : ∃ v, π₀.mk v = mapπ₀ (pointsEval (simplexAlgebra σ i).1) c₀ := by
    induction mapπ₀ (pointsEval (simplexAlgebra σ i).1) c₀ using π₀.rec with
    | mk v => exact ⟨v, rfl⟩
  obtain ⟨a, rfl⟩ := exists_constCycle_eq v
  exact ⟨a, (bijective_mapπ₀_pointsEval _).1
    ((mapπ₀_pointsEval_piZeroClass σ i a).trans hv)⟩

/-- A cycle of degree zero has the zero component exactly when it bounds. -/
theorem piZeroClass_eq_zero_iff (a : zeroCycles (simplexAlgebra σ i).1) :
    piZeroClass σ i a = 0 ↔ ∃ b ∈ (simplexAlgebra σ i).1.obj.deg 1,
      (simplexAlgebra σ i).1.obj.d b = a.1 := by
  rw [← map_zero (piZeroClass σ i)]
  refine ⟨fun h => ?_, fun ⟨b, hb, e⟩ => ?_⟩
  · have h' := congrArg (fun c : π₀ (pointsSpace (simplexAlgebra σ i).1 ⟨1⟩) =>
      mapπ₀ (pointsEval (simplexAlgebra σ i).1) c) h
    have h'' := ((mapπ₀_pointsEval_piZeroClass σ i a).symm.trans h').trans
      (mapπ₀_pointsEval_piZeroClass σ i 0)
    obtain ⟨b, hb, e⟩ := exists_primitive_of_mk_eq h''.symm
    exact ⟨b, hb, e.trans (sub_zero _)⟩
  · refine (bijective_mapπ₀_pointsEval _).1 ?_
    exact ((mapπ₀_pointsEval_piZeroClass σ i a).trans
      (mk_constCycle_eq_of_boundary hb (e.trans (sub_zero _).symm)).symm).trans
        (mapπ₀_pointsEval_piZeroClass σ i 0).symm

/-- The kernel of the component is the ideal of boundaries. -/
theorem ker_piZeroClass :
    RingHom.ker (piZeroClass σ i) = zeroBoundaries (simplexAlgebra σ i).1 :=
  Ideal.ext fun a => piZeroClass_eq_zero_iff σ i a

/-- The components are the homology of degree zero. -/
def zeroHomologyEquiv : (simplexAlgebra σ i).1.zeroHomology ≃ₐ[k]
    (animatedAlgebras.piZeroChain ((toAnimated k).app m σ)).obj i :=
  (Ideal.quotientEquivAlgOfEq k (ker_piZeroClass σ i).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (surjective_piZeroClass σ i))

theorem zeroHomologyEquiv_toZeroHomology (a : zeroCycles (simplexAlgebra σ i).1) :
    zeroHomologyEquiv σ i (toZeroHomology _ a) = piZeroClass σ i a :=
  rfl

omit [Algebra ℚ k] in
/-- A cycle of degree zero has the zero class in `H₀` exactly when it bounds. -/
theorem zeroCycleClass_eq_zero_iff {R : CommDGAlgCat.{u} k} (a : zeroCycles R) :
    zeroCycleClass R a = 0 ↔ ∃ b ∈ R.obj.deg 1, R.obj.d b = a.1 :=
  Subtype.ext_iff.trans (homologyClass_eq_zero_iff (homogeneousOfZero a))

/-- The components of the animated algebra are `H₀`. -/
def piZeroEquiv : (simplexAlgebra σ i).1.homologyZero ≃+*
    (animatedAlgebras.piZeroChain ((toAnimated k).app m σ)).obj i :=
  RingEquiv.ofBijective
    ((zeroCycleClass (simplexAlgebra σ i).1).liftOfSurjective zeroCycleClass_surjective
      ⟨(piZeroClass σ i).toRingHom, fun a ha =>
        (piZeroClass_eq_zero_iff σ i a).2 ((zeroCycleClass_eq_zero_iff a).1 ha)⟩)
    ⟨(injective_iff_map_eq_zero _).2 fun h e => by
      obtain ⟨a, rfl⟩ := zeroCycleClass_surjective h
      rw [RingHom.liftOfSurjective_comp_apply] at e
      exact (zeroCycleClass_eq_zero_iff a).2 ((piZeroClass_eq_zero_iff σ i a).1 e),
    fun c => by
      obtain ⟨a, rfl⟩ := surjective_piZeroClass σ i c
      exact ⟨zeroCycleClass (simplexAlgebra σ i).1 a, RingHom.liftOfSurjective_comp_apply _ _ _ _⟩⟩

theorem piZeroEquiv_zeroCycleClass (a : zeroCycles (simplexAlgebra σ i).1) :
    piZeroEquiv σ i (zeroCycleClass (simplexAlgebra σ i).1 a) = piZeroClass σ i a := by
  exact RingHom.liftOfSurjective_comp_apply (zeroCycleClass (simplexAlgebra σ i).1)
    zeroCycleClass_surjective ⟨(piZeroClass σ i).toRingHom, fun b hb =>
      (piZeroClass_eq_zero_iff σ i b).2 ((zeroCycleClass_eq_zero_iff b).1 hb)⟩ a

omit [Algebra ℚ k] in
/-- Classes of cycles of degree `n` lie in the homotopy group. -/
theorem sphereEvaluation_sphereClass_eq_zero {n : ℕ}
    (c : homogeneousCycles (simplexAlgebra σ i).1 (n : ℤ)) :
    ((animatedAlgebras.sphereEvaluation n ((toAnimated k).app m σ)).app i).hom
        (sphereClass σ i n (sphereCycle 0 c)) = 0 :=
  (sphereEvaluation_sphereClass σ i 0 c).trans (map_zero _)

/-- The element of the homotopy group of a cycle of degree `n`. -/
def homotopyClass (n : ℕ) : homogeneousCycles (simplexAlgebra σ i).1 (n : ℤ) →+
    animatedAlgebras.homotopyGroup n ((toAnimated k).app m σ) i :=
  AddMonoidHom.mk' (fun c => ⟨sphereClass σ i n (sphereCycle 0 c),
      RingHom.mem_ker.2 (sphereEvaluation_sphereClass_eq_zero σ i c)⟩)
    fun c c' => Subtype.ext (by
      show sphereClass σ i n (sphereCycle 0 (c + c')) =
        sphereClass σ i n (sphereCycle 0 c) + sphereClass σ i n (sphereCycle 0 c')
      rw [← map_add, ← sphereCycle_add, add_zero])

/-- A class of two cycles is null exactly when both bound. -/
theorem sphereClass_eq_zero_iff {n : ℕ} (a : zeroCycles (simplexAlgebra σ i).1)
    (c : homogeneousCycles (simplexAlgebra σ i).1 (n : ℤ)) :
    sphereClass σ i n (sphereCycle a c) = 0 ↔
      (∃ b ∈ (simplexAlgebra σ i).1.obj.deg 1, (simplexAlgebra σ i).1.obj.d b = a.1) ∧
        c.1 ∈ homogeneousBoundaries (simplexAlgebra σ i).1 (n : ℤ) := by
  rw [← map_zero (sphereClass σ i n), ← sphereCycle_zero]
  refine ⟨fun h => ?_, fun ⟨⟨b, hb, e⟩, ⟨b', hb', e'⟩⟩ => ?_⟩
  · have h' := congrArg (fun x : π₀ (sHom (animatedAlgebras.sphere.{u} n)
        (pointsSpace (simplexAlgebra σ i).1 ⟨1⟩)) =>
      classMap (animatedAlgebras.sphere.{u} n) (pointsEval (simplexAlgebra σ i).1) x) h
    have h'' := ((classMap_pointsEval_sphereClass σ i n _).symm.trans h').trans
      (classMap_pointsEval_sphereClass σ i n _)
    obtain ⟨hb, b, hb', e⟩ := exists_primitives_of_sphereMap a.2.1 a.2.2 c.2.1 c.2.2 h''
    exact ⟨hb, b, hb', e⟩
  · refine (bijective_classMap_pointsEval _ _).1 ?_
    refine ((classMap_pointsEval_sphereClass σ i n _).trans ?_).trans
      (classMap_pointsEval_sphereClass σ i n _).symm
    let z := constForms (simplexAlgebra σ i).1 (op ⦋n + 1⦌) b +
      formTerm (simplexAlgebra σ i).1 (n + 1) b' (PolynomialForm.relativeLift k n)
    have hz : z ∈ (formsAlg (simplexAlgebra σ i).1 (op ⦋n + 1⦌)).deg 1 := by
      refine add_mem (constForms_mem hb) ?_
      have := formTerm_mem (simplexAlgebra σ i).1 hb' (PolynomialForm.relativeLift_mem k n)
      rwa [show ((n : ℤ) + 1 + -(n : ℤ)) = 1 by omega] at this
    refine (classOf_eq_of_faces _ _ hz fun j => ?_).symm
    refine (val_sphereCycle_face a c j).trans ?_
    show _ = cycleVal _ ((sphereCycle (n := n) (0 : zeroCycles (simplexAlgebra σ i).1) 0).1 _
      (boundaryFace n j)) + _
    rw [sphereCycle_zero]
    show _ = (0 : (formsAlg (simplexAlgebra σ i).1 (op ⦋n⦌)).carrier) + _
    rw [zero_add, map_add, formsAlgMap_constForms, formsAlgMap_δ_formTerm, map_add, d_constForms,
      d_formTerm, e, e']
    by_cases hj : j = 0
    · subst hj
      rw [if_pos rfl, PolynomialForm.pullback_zero_relativeLift, PolynomialForm.d_relativeClass,
        formTerm_zero, add_zero]
    · rw [if_neg hj, PolynomialForm.pullback_relativeLift_of_ne k hj, map_zero, formTerm_zero,
        formTerm_zero, add_zero, add_zero, add_zero]

/-- Every element of the homotopy group is that of a cycle. -/
theorem surjective_homotopyClass (n : ℕ) : Function.Surjective (homotopyClass σ i n) := by
  rintro ⟨x, hx⟩
  let x₀ : π₀ (sHom (animatedAlgebras.sphere.{u} n) (pointsSpace (simplexAlgebra σ i).1 ⟨1⟩)) := x
  obtain ⟨f, hf⟩ := classOf_surjective (animatedAlgebras.sphere.{u} n)
    (classMap (animatedAlgebras.sphere.{u} n) (pointsEval (simplexAlgebra σ i).1) x₀)
  obtain ⟨a, c, ha, hda, hc, hdc, e⟩ := exists_classOf_eq_sphereMap f
  have hx' : sphereClass σ i n (sphereCycle ⟨a, ha, hda⟩ ⟨c, hc, hdc⟩) = x :=
    (bijective_classMap_pointsEval _ _).1
      ((classMap_pointsEval_sphereClass σ i n _).trans (e.symm.trans hf))
  refine ⟨⟨c, hc, hdc⟩, Subtype.ext ?_⟩
  rw [← hx'] at hx
  obtain ⟨b, hb, hba⟩ := (piZeroClass_eq_zero_iff σ i _).1
    ((sphereEvaluation_sphereClass σ i _ _).symm.trans (RingHom.mem_ker.1 hx))
  show sphereClass σ i n (sphereCycle 0 ⟨c, hc, hdc⟩) = x
  refine Eq.trans ?_ hx'
  have hsum : sphereCycle (⟨a, ha, hda⟩ : zeroCycles (simplexAlgebra σ i).1) ⟨c, hc, hdc⟩ =
      sphereCycle (n := n) ⟨a, ha, hda⟩ 0 + sphereCycle 0 ⟨c, hc, hdc⟩ := by
    rw [← sphereCycle_add, add_zero, zero_add]
  rw [hsum, map_add, (sphereClass_eq_zero_iff σ i (n := n) ⟨a, ha, hda⟩ 0).2
    ⟨⟨b, hb, hba⟩, zero_mem _⟩, zero_add]

/-- The element of a cycle vanishes exactly when it bounds. -/
theorem homotopyClass_eq_zero_iff (n : ℕ) (c : homogeneousCycles (simplexAlgebra σ i).1 (n : ℤ)) :
    homotopyClass σ i n c = 0 ↔
      c.1 ∈ homogeneousBoundaries (simplexAlgebra σ i).1 (n : ℤ) :=
  Subtype.ext_iff.trans ((sphereClass_eq_zero_iff σ i 0 c).trans
    ⟨fun h => h.2, fun h => ⟨⟨0, zero_mem _, map_zero _⟩, h⟩⟩)

/-- The homotopy groups of the animated algebra are the homology. -/
def homotopyGroupEquiv (n : ℕ) : (simplexAlgebra σ i).1.homologyModule (n : ℤ) ≃+
    animatedAlgebras.homotopyGroup n ((toAnimated k).app m σ) i :=
  AddEquiv.ofBijective
    ((toHomologyModule (simplexAlgebra σ i).1 (n : ℤ)).liftOfSurjective
      (toHomologyModule_surjective _) ⟨homotopyClass σ i n, fun c hc =>
        (homotopyClass_eq_zero_iff σ i n c).2 ((toHomologyModule_eq_zero_iff c).1 hc)⟩)
    ⟨(injective_iff_map_eq_zero _).2 fun h e => by
      obtain ⟨c, rfl⟩ := toHomologyModule_surjective _ h
      rw [AddMonoidHom.liftOfRightInverse_comp_apply] at e
      exact (toHomologyModule_eq_zero_iff c).2 ((homotopyClass_eq_zero_iff σ i n c).1 e),
    fun x => by
      obtain ⟨c, rfl⟩ := surjective_homotopyClass σ i n x
      exact ⟨toHomologyModule (simplexAlgebra σ i).1 (n : ℤ) c, AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _⟩⟩

theorem homotopyGroupEquiv_toHomologyModule (n : ℕ)
    (c : homogeneousCycles (simplexAlgebra σ i).1 (n : ℤ)) :
    homotopyGroupEquiv σ i n (toHomologyModule (simplexAlgebra σ i).1 (n : ℤ) c) = homotopyClass σ i n c := by
  exact AddMonoidHom.liftOfRightInverse_comp_apply
    (toHomologyModule (simplexAlgebra σ i).1 (n : ℤ)) _
    (Function.rightInverse_surjInv (toHomologyModule_surjective _)) ⟨homotopyClass σ i n, fun b hb =>
      (homotopyClass_eq_zero_iff σ i n b).2 ((toHomologyModule_eq_zero_iff b).1 hb)⟩ c

set_option synthInstance.maxHeartbeats 100000 in
/-- The identification is semilinear over that of the components. -/
theorem homotopyGroupEquiv_smul (n : ℕ) (r : (simplexAlgebra σ i).1.homologyZero)
    (h : (simplexAlgebra σ i).1.homologyModule (n : ℤ)) :
    homotopyGroupEquiv σ i n (r • h) = piZeroEquiv σ i r • homotopyGroupEquiv σ i n h := by
  obtain ⟨a, rfl⟩ := zeroCycleClass_surjective r
  obtain ⟨c, rfl⟩ := toHomologyModule_surjective _ h
  rw [← toHomologyModule_mul, homotopyGroupEquiv_toHomologyModule,
    homotopyGroupEquiv_toHomologyModule, piZeroEquiv_zeroCycleClass]
  refine Subtype.ext ?_
  show sphereClass σ i n (sphereCycle 0 ⟨c.1 * a.1, _⟩) =
    ((animatedAlgebras.sphereConstants n ((toAnimated k).app m σ)).app i).hom (piZeroClass σ i a) *
      sphereClass σ i n (sphereCycle 0 c)
  rw [sphereConstants_piZeroClass, ← map_mul, mul_comm, sphereCycle_mul]

/-- The identification of the components is natural along the simplex. -/
theorem piZeroEquiv_map {i j : Fin (m.unop.len + 1)} (h : i ≤ j)
    (r : (simplexAlgebra σ i).1.homologyZero) :
    piZeroEquiv σ j (homologyZeroMap (simplexMap σ h) r) =
      ((animatedAlgebras.piZeroChain ((toAnimated k).app m σ)).map (homOfLE h)).hom
        (piZeroEquiv σ i r) := by
  obtain ⟨a, rfl⟩ := zeroCycleClass_surjective r
  rw [homologyZeroMap_zeroCycleClass, piZeroEquiv_zeroCycleClass, piZeroEquiv_zeroCycleClass,
    piZeroChain_map_piZeroClass]

/-- The identification of the homotopy groups is natural along the simplex. -/
theorem homotopyGroupEquiv_map (n : ℕ) {i j : Fin (m.unop.len + 1)} (h : i ≤ j)
    (x : (simplexAlgebra σ i).1.homologyModule (n : ℤ)) :
    homotopyGroupEquiv σ j n (homologyModuleMap (simplexMap σ h) (n : ℤ) x) =
      animatedAlgebras.homotopyGroupMap n ((toAnimated k).app m σ) h
        (homotopyGroupEquiv σ i n x) := by
  obtain ⟨c, rfl⟩ := toHomologyModule_surjective _ x
  rw [homologyModuleMap_toHomologyModule, homotopyGroupEquiv_toHomologyModule,
    homotopyGroupEquiv_toHomologyModule]
  refine Subtype.ext ?_
  show sphereClass σ j n (sphereCycle 0 _) =
    ((animatedAlgebras.sphereClasses n ((toAnimated k).app m σ)).map (homOfLE h)).hom
      (sphereClass σ i n (sphereCycle 0 c))
  rw [sphereClasses_map_sphereClass, cycleMapsPostcomp_sphereCycle, map_zero]

end DerivedGeometry

end
