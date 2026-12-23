import Canon.DerivedGeometry.DG.ModuleFamily
import Canon.DerivedGeometry.DG.ModuleFamily.Total.Sanity
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilySegal
import Canon.Lemmas.DerivedGeometry.DGModule.DegreeZero
import Canon.Lemmas.InfinityCat.CoherentRelative

/-!
# Checks of the family of modules

A tuple of semifree modules gives a vertex over its algebra and its number of modules, so that it
lies among the modules over its algebra and over no other.  A map of tuples gives an edge over its
map of algebras and its map of positions, and the modules over an algebra hold the edges over its
identity alone: the reflection of the line is an edge between tuples over the polynomials that is
none of their modules.  Over a `ℚ`-algebra the family is a coCartesian family of symmetric monoidal
infinity-categories.

Between single modules the edges of two chain maps agree in the homotopy category exactly when the
maps are chain homotopic, modules of negative degree included: the inclusion of a module in the
cone of its identity becomes zero, the identity of the ground ring does not, and a polynomial `p`
becomes zero on the resolution of the origin of the line exactly when it vanishes there.
-/

namespace DerivedGeometry.ModuleFamilySanity

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat

variable {k : Type u} [CommRing k]

section Vertices

/-- The vertex of a tuple goes to its algebra. -/
theorem moduleFamilyToAlgebra_vertex (X : SemifreeTuple k) :
    (moduleFamilyToAlgebra k).app (op ⦋0⦌)
        ((CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋0⦌) (ComposableArrows.mk₀ X)) =
      ((CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋0⦌) (nerveEquiv.symm X.alg)) := by
  refine EnrichedFunctor.ext _ (fun _ => rfl) (fun i j => (Category.comp_id _).trans ?_)
  rfl

/-- The vertex of a tuple goes to its number of modules. -/
theorem moduleFamilyToNFin_vertex (X : SemifreeTuple k) :
    (moduleFamilyToNFin k).app (op ⦋0⦌)
        ((CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋0⦌) (ComposableArrows.mk₀ X)) =
      NFin.pt.{u + 1} X.index.card := by
  refine (CoherentNerve.toNerveApp_ofOrderFunctor _ 0 _).trans ?_
  show ComposableArrows.mk₀ _ ⋙ moduleTuplesToFinPtd k =
    ComposableArrows.mk₀ (FinPtd.of X.index.card)
  exact ComposableArrows.ext₀ rfl

/-- The projection of the family remembers both. -/
theorem moduleFamilyProj_vertex (X : SemifreeTuple k) :
    (moduleFamilyProj k).app (op ⦋0⦌)
        ((CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋0⦌) (ComposableArrows.mk₀ X)) =
      (((CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋0⦌) (nerveEquiv.symm X.alg)),
        NFin.pt.{u + 1} X.index.card) :=
  Prod.ext (moduleFamilyToAlgebra_vertex X) (moduleFamilyToNFin_vertex X)

/-- Distinct semifree algebras are distinct objects. -/
theorem algebraVertex_injective :
    Function.Injective fun R : {R : CommDGAlgCat.{u} k // IsSemifree R} =>
      ((CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋0⦌) (nerveEquiv.symm R)) :=
  fun _ _ h => congrArg (fun x : ComposableArrows _ 0 => x.obj 0)
    (CoherentNerve.ofNerve_app_injective _ (op ⦋0⦌) h)

/-- A tuple is among the modules over an algebra exactly when it is its algebra. -/
theorem vertex_mem_Mod_iff (X : SemifreeTuple k)
    (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) :
    ((CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋0⦌) (ComposableArrows.mk₀ X)) ∈
        (Mod ((CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋0⦌)
          (nerveEquiv.symm R))).obj (op ⦋0⦌) ↔
      X.alg = R := by
  show (moduleFamilyToAlgebra k).app (op ⦋0⦌) _ ∈
    (SSet.Subcomplex.ofSimplex _).obj (op ⦋0⦌) ↔ _
  rw [moduleFamilyToAlgebra_vertex]
  refine (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).trans ?_
  refine ⟨fun ⟨f, hf⟩ => algebraVertex_injective ?_,
    fun h => ⟨𝟙 _, by rw [h]; exact Functor.map_id_apply (DGAlgebra k) _ _⟩⟩
  have hf' : f = 𝟙 _ := Subsingleton.elim _ _
  rw [hf', op_id] at hf
  exact hf.symm.trans (Functor.map_id_apply (DGAlgebra k) _ _)

/-- Among the modules over an algebra a tuple goes to its number of modules. -/
theorem modProj_vertex (X : SemifreeTuple k)
    (h : ((CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋0⦌) (ComposableArrows.mk₀ X)) ∈
      (Mod ((CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋0⦌)
        (nerveEquiv.symm X.alg))).obj (op ⦋0⦌)) :
    (modProj ((CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋0⦌)
      (nerveEquiv.symm X.alg))).app
        (op ⦋0⦌) ⟨_, h⟩ =
      NFin.pt.{u + 1} X.index.card :=
  moduleFamilyToNFin_vertex X

/-- Over the polynomials in one variable the ground ring's modules are not found. -/
theorem vertex_ground_not_mem (X : SemifreeTuple ℚ)
    (hX : X.alg = ⟨groundAlgebra ℚ, isSemifree_groundAlgebra ℚ⟩) :
    ((CoherentNerve.ofNerve (moduleTuples ℚ).Obj).app (op ⦋0⦌) (ComposableArrows.mk₀ X)) ∉
      (Mod ((CoherentNerve.ofNerve (semifreeAlgebras ℚ).Obj).app (op ⦋0⦌)
        (nerveEquiv.symm (polynomialDGAlgebra ℚ 1)))).obj (op ⦋0⦌) := by
  rw [vertex_mem_Mod_iff, hX]
  intro h
  have key : ∀ R : {R : CommDGAlgCat.{0} ℚ // IsSemifree R},
      R = ⟨groundAlgebra ℚ, isSemifree_groundAlgebra ℚ⟩ →
        Function.Surjective (algebraMap ℚ R.1.obj.carrier) := by
    rintro _ rfl
    exact fun x => ⟨x, rfl⟩
  obtain ⟨r, hr⟩ := key _ h.symm (MvPolynomial.X (0 : Fin 1))
  have := congrArg MvPolynomial.totalDegree
    (show (MvPolynomial.C r : MvPolynomial (Fin 1) ℚ) = MvPolynomial.X 0 from hr)
  simp at this

end Vertices

section Edges

variable {X Y : (moduleTuples k).Obj} (f : X ⟶ Y)

/-- The map of algebras of a map of tuples. -/
noncomputable def algebraMapOf :
    @Quiver.Hom (semifreeAlgebras k).Obj _ (SemifreeTuple.alg X) (SemifreeTuple.alg Y) :=
  ⟨{ app := fun n => (f.1.app n).algHom
     naturality := fun _ _ g => congrArg ModuleTuple.Hom.algHom (f.1.naturality g) }, f.2⟩

/-- The edge of a map of tuples. -/
noncomputable abbrev edgeOf : (moduleFamily k) _⦋1⦌ :=
  (CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌) (ComposableArrows.mk₁ f)

/-- The edge of a map of tuples goes to the edge of its map of algebras and to its map of
positions. -/
theorem moduleFamilyProj_edge :
    (moduleFamilyProj k).app (op ⦋1⦌) (edgeOf f) =
      ((CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (algebraMapOf f)),
        ComposableArrows.mk₁ (show FinPtd.of.{u + 1} (SemifreeTuple.index X).card ⟶
          FinPtd.of (SemifreeTuple.index Y).card from (f.1.app (op ⦋0⦌)).indexHom)) := by
  refine Prod.ext ?_ ?_
  · refine (ConcreteCategory.congr_hom (NatTrans.congr_app
      (CoherentNerve.ofNerve_comp_mapOfEnriched.{u, u + 1} (moduleTuplesToAlgebras k)) (op ⦋1⦌))
        (ComposableArrows.mk₁ f)).trans ?_
    exact congrArg ((CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋1⦌))
      (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)
  · refine (CoherentNerve.toNerveApp_ofOrderFunctor (isConstantOnEdges_moduleTuplesToFinPtd k) 1
      (ComposableArrows.mk₁ f)).trans ?_
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- Between tuples over one algebra an edge lies among the modules over it exactly when its map of
algebras is the identity. -/
theorem edge_mem_Mod_iff {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} {n m : FinPtd.{u}}
    {M : Fin n.card → SemifreeModule R.1.obj} {N : Fin m.card → SemifreeModule R.1.obj}
    (f : @Quiver.Hom (moduleTuples k).Obj _ ⟨R, n, M⟩ ⟨R, m, N⟩) :
    edgeOf f ∈ (Mod ((CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋0⦌)
        (nerveEquiv.symm R))).obj (op ⦋1⦌) ↔ algebraMapOf f = 𝟙 _ := by
  have h := congrArg Prod.fst (moduleFamilyProj_edge f)
  refine (mem_ofSimplex_vertex_iff _ _).trans ((Eq.congr_left h).trans ?_)
  have hσ : (DGAlgebra k).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
      ((CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋0⦌) (nerveEquiv.symm R)) =
        (CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋1⦌)
          (ComposableArrows.mk₁ (𝟙 (show (semifreeAlgebras k).Obj from R))) :=
    (NatTrans.naturality_apply (CoherentNerve.ofNerve (semifreeAlgebras k).Obj) _ _).symm.trans
      (congrArg ((CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋1⦌))
        (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm))
  refine (Eq.congr_right hσ).trans
    (((CoherentNerve.ofNerve_app_injective _ (op ⦋1⦌)).eq_iff).trans ⟨fun e => ?_, fun e => ?_⟩)
  · exact (Functor.congr_hom e (homOfLE (show (0 : Fin 2) ≤ 1 by decide))).trans
      ((Category.id_comp _).trans (Category.comp_id _))
  · rw [e]

/-- The reflection of the line. -/
noncomputable def reflection : (polynomialDGAlgebra ℚ 1).1 ⟶ (polynomialDGAlgebra ℚ 1).1 :=
  ObjectProperty.homMk (DGModule.degreeZeroHom
    (MvPolynomial.aeval fun i => -MvPolynomial.X i : MvPolynomial (Fin 1) ℚ →ₐ[ℚ] _))

/-- The reflection of the line gives an edge between tuples over the polynomials that is no edge
of the modules over them. -/
theorem exists_edge_not_mem :
    ∃ e : (moduleFamily ℚ) _⦋1⦌,
      (∀ i, (moduleFamily ℚ).δ i e ∈ (Mod ((CoherentNerve.ofNerve (semifreeAlgebras ℚ).Obj).app
        (op ⦋0⦌) (nerveEquiv.symm (polynomialDGAlgebra ℚ 1)))).obj (op ⦋0⦌)) ∧
      e ∉ (Mod ((CoherentNerve.ofNerve (semifreeAlgebras ℚ).Obj).app
        (op ⦋0⦌) (nerveEquiv.symm (polynomialDGAlgebra ℚ 1)))).obj (op ⦋1⦌) := by
  let X : SemifreeTuple ℚ := ⟨polynomialDGAlgebra ℚ 1, FinPtd.of 0, fun a => a.elim0⟩
  let F : X.toModuleTuple ⟶ X.toModuleTuple := ⟨reflection, 𝟙 _, fun a => a.elim0⟩
  let f : @Quiver.Hom (moduleTuples ℚ).Obj _ X X :=
    (tupleConstantForms ℚ).map (InducedCategory.homMk F : @Quiver.Hom (SemifreeTuples ℚ) _ X X)
  refine ⟨edgeOf f, fun i => ?_, fun h => ?_⟩
  · have h : (moduleFamily ℚ).δ i (edgeOf f) =
        (CoherentNerve.ofNerve (moduleTuples ℚ).Obj).app (op ⦋0⦌) (ComposableArrows.mk₀ X) := by
      refine (SSet.δ_naturality_apply (CoherentNerve.ofNerve (moduleTuples ℚ).Obj) i _).symm.trans
        (congrArg ((CoherentNerve.ofNerve (moduleTuples ℚ).Obj).app (op ⦋0⦌)) ?_)
      fin_cases i <;> exact ComposableArrows.ext₀ rfl
    rw [h]
    exact (vertex_mem_Mod_iff X _).2 rfl
  · have h₁ : (f.1.app (op ⦋0⦌)).algHom = 𝟙 _ :=
      congrArg (fun g => g.1.app (op ⦋0⦌)) ((edge_mem_Mod_iff f).1 h)
    have h₂ : (constIncl (polynomialDGAlgebra ℚ 1).1).app (op ⦋0⦌) =
        reflection ≫ (constIncl (polynomialDGAlgebra ℚ 1).1).app (op ⦋0⦌) := by
      refine Eq.trans ?_ (constIncl_formsMap reflection (op ⦋0⦌))
      rw [show formsMap reflection (op ⦋0⦌) = 𝟙 _ from (tupleExtension_algHom F _).symm.trans h₁,
        Category.comp_id]
    have h₃ : (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℚ) =
        reflection.hom.toAlgHom (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℚ) := by
      have h := congrArg (fun g : (polynomialDGAlgebra ℚ 1).1 ⟶
        (tensorForms (polynomialDGAlgebra ℚ 1).1).obj (op ⦋0⦌) =>
          g.hom.toAlgHom (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℚ)) h₂
      exact DGModule.constIncl_zero_bijective.1 h
    have h₄ : (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℚ) = -MvPolynomial.X 0 :=
      h₃.trans (MvPolynomial.aeval_X _ _)
    exact MvPolynomial.X_ne_zero (R := ℚ) (0 : Fin 1) (self_eq_neg.1 h₄)

end Edges

section Rational

variable [Algebra ℚ k]

/-- Over a `ℚ`-algebra modules and base change form a coCartesian family of symmetric monoidal
infinity-categories. -/
theorem isCoCartesianFamily : IsCoCartesianFamily (moduleFamilyProj k) :=
  isCoCartesianFamily_moduleFamilyProj k

/-- Over a `ℚ`-algebra the modules over each semifree algebra are a symmetric monoidal
infinity-category. -/
theorem isSymmetricMonoidal (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) :
    IsSymmetricMonoidal (modProj ((CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋0⦌)
      (nerveEquiv.symm R))) :=
  isSymmetricMonoidal_modProj R

end Rational

section Homotopy

variable {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} {P Q : SemifreeModule R.1.obj}

/-- The homotopy category of the single modules over `R`. -/
abbrev HoMod (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) : Type (u + 1) :=
  ((SSet.truncation 2).obj (underlying (modProj
    ((CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋0⦌)
      (nerveEquiv.symm R))))).HomotopyCategory

/-- A chain map of semifree modules, as a map of the homotopy category. -/
noncomputable def hoMap (g : DGModule.homCycles P.toDGModule Q.toDGModule 0) :
    (SSet.Truncated.HomotopyCategory.mk (moduleObject R P) : HoMod R) ⟶
      SSet.Truncated.HomotopyCategory.mk (moduleObject R Q) :=
  SSet.Truncated.HomotopyCategory.homMk (chainMapEdge g).toTruncated

/-- Chain maps agree in the homotopy category exactly when they are chain homotopic. -/
theorem hoMap_eq_iff [Algebra ℚ k] (f g : P.toDGModule ⟶ Q.toDGModule) :
    hoMap (R := R) (DGModule.homCycleOfHom f) = hoMap (R := R) (DGModule.homCycleOfHom g) ↔
      ∃ h ∈ DGModule.gradedHom P.toDGModule Q.toDGModule 1,
        DGModule.homD P.toDGModule Q.toDGModule 1 h =
          (DGModule.homCycleOfHom f).1 - (DGModule.homCycleOfHom g).1 := by
  refine (homMk_chainMapEdge_eq_iff (R := R)).trans ?_
  rw [← sub_eq_zero]
  exact (congrArg (· = 0) (QuotientAddGroup.mk_sub _ _ _).symm).to_iff.trans
    (DGModule.homClass_eq_zero_iff _)

/-- The inclusion of a module of any degrees in the cone of its identity is the zero map of the
homotopy category. -/
theorem hoMap_coneIncl_eq_zero [Algebra ℚ k] :
    hoMap (R := R) (DGModule.homCycleOfHom (SemifreeModule.coneIncl (𝟙 P.toDGModule))) =
      hoMap (R := R) 0 := by
  refine (homMk_chainMapEdge_eq_iff (R := R)).2 (Eq.trans ?_ (QuotientAddGroup.mk_zero _).symm)
  have h := DGModule.homClass_coneIncl_comp_eq_zero (M := P)
    (𝟙 (SemifreeModule.cone (𝟙 P.toDGModule)).toDGModule)
  rwa [Category.comp_id] at h

/-- The identity of the ground ring is not homotopic to zero. -/
theorem hoMap_id_ne_zero :
    hoMap (R := ⟨groundAlgebra ℚ, isSemifree_groundAlgebra ℚ⟩) (DGModule.homCycleOfHom
      (𝟙 (SemifreeModule.unit (groundAlgebra ℚ).obj).toDGModule)) ≠
        hoMap (R := ⟨groundAlgebra ℚ, isSemifree_groundAlgebra ℚ⟩) 0 := by
  intro e
  obtain ⟨h, hh, hd⟩ := (DGModule.homClass_eq_zero_iff _).1
    ((homMk_chainMapEdge_eq_iff.1 e).trans (QuotientAddGroup.mk_zero _))
  let x : PUnit.{1} →₀ ℚ := Finsupp.single PUnit.unit 1
  have hx : x ∈ (SemifreeModule.unit (groundAlgebra ℚ).obj).toDGModule.deg 0 :=
    SemifreeModule.single_mem (SemifreeModule.unit (groundAlgebra ℚ).obj)
      (SetLike.one_mem_graded _) (zero_add _)
  have h₁ : h x = 0 := Finsupp.ext fun i =>
    eq_zero_of_mem_groundDeg ℚ one_ne_zero (hh.1 hx i)
  have e₁ := DFunLike.congr_fun hd x
  have hdx : (SemifreeModule.unit (groundAlgebra ℚ).obj).toDGModule.d x = 0 := by
    refine (SemifreeModule.extendD_single _ _ _).trans ?_
    simp only [SemifreeModule.unit, LinearMap.zero_apply]
    refine (congrArg₂ (· + ·) (Finsupp.single_zero _) ?_).trans (add_zero _)
    exact Finsupp.ext fun _ => mul_zero _
  have e₂ : x = 0 := by
    refine (e₁.symm.trans ((DGModule.homD_apply _ _ _ _ _).trans ?_) :)
    rw [h₁, hdx, map_zero, map_zero, smul_zero, sub_zero]
    rfl
  exact one_ne_zero (Finsupp.single_eq_zero.1 e₂)

end Homotopy

section Origin

/-- A linear map of the resolution of the origin that raises degrees by `n` is a map of degree
`n`. -/
theorem mem_gradedHom_origin {n : ℤ} (f : (Fin 2 →₀ Line) →ₗ[Line] (Fin 2 →₀ Line))
    (hf : ∀ (m : ℤ) (x : Fin 2 →₀ Line), x ∈ originResolution.degSubgroup m →
      f x ∈ originResolution.degSubgroup (m + n)) :
    f.toAddMonoidHom ∈
      DGModule.gradedHom originResolution.toDGModule originResolution.toDGModule n := by
  refine ⟨fun {m x} hx => hf m x hx, fun {e a} ha (x : Fin 2 →₀ Line) => ?_⟩
  by_cases he : e = 0
  · rw [he, mul_zero, Int.negOnePow_zero, Units.val_one, one_smul]
    exact f.map_smul a x
  · obtain rfl := CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg he ha
    exact ((congrArg f (zero_smul Line x)).trans f.map_zero).trans
      ((congrArg _ (zero_smul Line (f x))).trans (smul_zero _)).symm

/-- A polynomial, as an endomorphism of the resolution of the origin of the line. -/
noncomputable def originScalar (p : Line) :
    DGModule.homCycles originResolution.toDGModule originResolution.toDGModule 0 :=
  ⟨(LinearMap.lsmul Line (Fin 2 →₀ Line) p).toAddMonoidHom,
    mem_gradedHom_origin _ fun m x hx i => by
      rw [add_zero]
      have h := SetLike.GradedMul.mul_mem (CommDGAlgCat.mem_degreeZeroDeg_zero p) (hx i)
      rwa [zero_add] at h,
    AddMonoidHom.ext fun (x : Fin 2 →₀ Line) => by
      have h : originResolution.toDGModule.d (p • x : Fin 2 →₀ Line) =
          (p • (Finsupp.single 0 (x 1 * coord)) : Fin 2 →₀ Line) := by
        refine (extendD_originDifferential _).trans ?_
        rw [Finsupp.smul_apply, smul_eq_mul, mul_assoc]
        exact (Finsupp.smul_single p _ _).symm
      refine (DGModule.homD_apply _ _ _ _ _).trans (sub_eq_zero.2 (h.trans ?_))
      rw [Int.negOnePow_zero, Units.val_one, one_smul]
      exact congrArg (p • ·) (extendD_originDifferential x).symm⟩

/-- On the resolution of the origin of the line a polynomial is the zero map of the homotopy
category exactly when it vanishes at the origin. -/
theorem hoMap_originScalar_eq_zero_iff (p : Line) :
    hoMap (R := polynomialDGAlgebra ℚ 1) (originScalar p) =
      hoMap (R := polynomialDGAlgebra ℚ 1) (P := originResolution) (Q := originResolution) 0 ↔
        coord ∣ p := by
  refine (homMk_chainMapEdge_eq_iff (R := polynomialDGAlgebra ℚ 1)).trans ?_
  rw [show DGModule.homClass 0 = 0 from QuotientAddGroup.mk_zero _,
    DGModule.homClass_eq_zero_iff]
  refine ⟨fun ⟨h, hh, e⟩ => ?_, fun ⟨q, hq⟩ => ?_⟩
  · let x : Fin 2 →₀ Line := Finsupp.single 0 1
    let y : Fin 2 →₀ Line := h x
    have e₀ : originResolution.toDGModule.d (h x) -
        ((0 + 1 : ℤ).negOnePow : ℤ) • h (originResolution.toDGModule.d x) =
          (p • x : Fin 2 →₀ Line) := DFunLike.congr_fun e x
    have e₁ : originResolution.toDGModule.d x = 0 := by
      refine (extendD_originDifferential _).trans ?_
      rw [Finsupp.single_eq_of_ne (by decide), zero_mul]
      exact Finsupp.single_zero _
    rw [e₁, map_zero, smul_zero, sub_zero] at e₀
    have e₂ : Finsupp.single (0 : Fin 2) (y 1 * coord) = p • x :=
      (extendD_originDifferential y).symm.trans e₀
    have e₃ := DFunLike.congr_fun e₂ 0
    rw [Finsupp.single_eq_same, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]
      at e₃
    exact ⟨y 1, e₃.symm.trans (mul_comm _ _)⟩
  · let H : (Fin 2 →₀ Line) →ₗ[Line] (Fin 2 →₀ Line) :=
      Finsupp.lsingle 1 ∘ₗ LinearMap.lsmul Line Line q ∘ₗ Finsupp.lapply 0
    refine ⟨H.toAddMonoidHom, mem_gradedHom_origin H fun m x hx i => ?_,
      AddMonoidHom.ext fun (x : Fin 2 →₀ Line) => ?_⟩
    · let i' : Fin 2 := i
      obtain hi | hi : i' = 0 ∨ i' = 1 := by omega
      · exact (congrArg (· ∈ _) (show H x i = 0 from Finsupp.single_eq_of_ne
          (show i' ≠ 1 from by rw [hi]; decide))).mpr (zero_mem _)
      · have h := SetLike.GradedMul.mul_mem (CommDGAlgCat.mem_degreeZeroDeg_zero q) (hx (0 : Fin 2))
        rw [show i = (1 : Fin 2) from hi]
        have e : m + (0 + 1) - originResolution.degree (1 : Fin 2) =
            0 + (m - originResolution.degree (0 : Fin 2)) := by
          show m + (0 + 1) - ((1 : Fin 2).val : ℤ) = 0 + (m - ((0 : Fin 2).val : ℤ))
          simp
        rw [e]
        exact (congrArg (· ∈ _) Finsupp.single_eq_same).mpr h
    · have h₁ : originResolution.toDGModule.d (H x) =
          (Finsupp.single 0 (p * x 0) : Fin 2 →₀ Line) := by
        refine (extendD_originDifferential _).trans (congrArg (Finsupp.single 0) ?_)
        refine (congrArg (· * coord) Finsupp.single_eq_same).trans ?_
        show q * x 0 * coord = _
        rw [hq]
        ring
      have h₂ : H (originResolution.toDGModule.d x) = Finsupp.single 1 (p * x 1) := by
        refine congrArg (Finsupp.single 1) ?_
        refine (congrArg (fun z : Fin 2 →₀ Line => q * z 0) (extendD_originDifferential x)).trans ?_
        show q * (Finsupp.single (0 : Fin 2) (x 1 * coord)) 0 = _
        rw [Finsupp.single_eq_same, hq]
        ring
      refine (DGModule.homD_apply _ _ _ _ _).trans ?_
      rw [zero_add, Int.negOnePow_one, Units.val_neg, Units.val_one, neg_one_smul, sub_neg_eq_add]
      have h₃ : (Finsupp.single 0 (p * x 0) + Finsupp.single 1 (p * x 1) : Fin 2 →₀ Line) =
          p • x := Finsupp.ext fun i => by fin_cases i <;> simp
      exact (congrArg₂ (fun a b : Fin 2 →₀ Line => a + b) h₁ h₂).trans h₃

end Origin

end DerivedGeometry.ModuleFamilySanity
