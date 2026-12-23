import Canon.DerivedGeometry.DG.Algebra.Sanity
import Canon.DerivedGeometry.DG.ModuleFamily.Total
import Canon.DerivedGeometry.DG.RestrictScalars
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Extension
import Canon.Lemmas.DerivedGeometry.DG.AlgebraEdges
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilyFibration
import Canon.Lemmas.DerivedGeometry.DG.TupleConstantForms
import Canon.Lemmas.DerivedGeometry.DGExamples.OriginFibre
import Canon.Lemmas.DerivedGeometry.DGModule.HomotopyCategory

/-!
# Checks of the total space of the family of modules

Over the polynomials in one variable a tuple holds a resolution of the origin, while the origin
itself is a module of no tuple and the functions on two points are the algebra of none.

A map of tuples is the same as a map of algebras, a map of positions and semilinear multilinear
chain maps; an `m`-simplex of maps is the same as such a map into the forms on `Δᵐ`.  Over a
`ℚ`-algebra the total space is an infinity-category.  Composites in it are unique only up to
homotopy: the inclusion of the ground ring in the cone of its identity and zero are two composites
of the same pair of edges.
-/

namespace DerivedGeometry.ModuleFamilySanity

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat

variable {k : Type u} [CommRing k]

section Tuples

/-- There are tuples over every semifree algebra with any number of modules, none included. -/
theorem exists_tuple (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) (p : ℕ) :
    ∃ X : SemifreeTuple k, X.alg = R ∧ X.index.card = p :=
  ⟨⟨R, FinPtd.of p, fun _ => SemifreeModule.unit R.1.obj⟩, rfl, rfl⟩

/-- The functions on two points are the algebra of no tuple: they are not semifree. -/
theorem alg_ne_pointPair (X : SemifreeTuple ℚ) : X.alg.1 ≠ DGAlgebraSanity.pointPair :=
  fun h => DGAlgebraSanity.not_isSemifree_pointPair (h ▸ X.alg.2)

/-- The polynomials in one variable. -/
abbrev Line : Type := (polynomialDGAlgebra ℚ 1).1.obj.carrier

/-- The coordinate of the line. -/
noncomputable abbrev coord : Line := (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℚ)

/-- The differential of the resolution of the origin on the two generators. -/
noncomputable def originDifferential (i : Fin 2) : Fin 2 →₀ Line :=
  if i = 1 then Finsupp.single 0 coord else 0

/-- The differential of the resolution of the origin. -/
theorem extendD_originDifferential (y : Fin 2 →₀ Line) :
    SemifreeModule.extendD (polynomialDGAlgebra ℚ 1).1.obj originDifferential y =
      Finsupp.single (0 : Fin 2) (y 1 * coord) := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add y z hy hz => rw [map_add, hy, hz, ← Finsupp.single_add, Finsupp.add_apply, add_mul]
  | single i p =>
    rw [SemifreeModule.extendD_single, Twist.twist_apply (CommDGAlgCat.mem_degreeZeroDeg_zero p)]
    fin_cases i
    · simp [originDifferential]
    · simp [originDifferential]

/-- The resolution `ℚ[x] → ℚ[x]` of the origin of the line: a generator of degree one whose
differential is `x` times one of degree zero. -/
noncomputable def originResolution : SemifreeModule (polynomialDGAlgebra ℚ 1).1.obj where
  basis := Fin 2
  degree i := i.val
  rank i := i.val
  differential := originDifferential
  differential_mem i j := by
    fin_cases i
    · simp [originDifferential]
    · fin_cases j
      · simpa [originDifferential] using CommDGAlgCat.mem_degreeZeroDeg_zero (k := ℚ) coord
      · simp [originDifferential]
  rank_lt i j h := by
    fin_cases i
    · simp [originDifferential] at h
    · fin_cases j
      · simp
      · simp [originDifferential] at h
  differential_sq i := by
    rw [extendD_originDifferential]
    fin_cases i <;> simp [originDifferential]

/-- Over the polynomials in one variable a tuple may hold a resolution of the origin: it has an
element `e` such that `p e` is a boundary exactly when `x` divides `p`. -/
theorem exists_originTuple :
    ∃ (X : SemifreeTuple ℚ) (φ : (polynomialDGAlgebra ℚ 1).1 ≅ X.alg.1) (a : Fin X.index.card)
      (e : (X.obj a).toDGModule.carrier), ∀ p : Line,
        (∃ y, (X.obj a).toDGModule.d y = φ.hom.hom.toAlgHom p • e) ↔ coord ∣ p := by
  refine ⟨⟨polynomialDGAlgebra ℚ 1, FinPtd.of 1, fun _ => originResolution⟩, Iso.refl _,
    (0 : Fin 1), (Finsupp.single 0 1 : Fin 2 →₀ Line),
    fun p => ⟨fun ⟨y, hy⟩ => ?_, fun ⟨q, hq⟩ => ?_⟩⟩
  · let z : Fin 2 →₀ Line := y
    have h : Finsupp.single (0 : Fin 2) (z 1 * coord) = (p • Finsupp.single 0 1 : Fin 2 →₀ Line) :=
      (extendD_originDifferential y).symm.trans hy
    have h₁ := DFunLike.congr_fun h 0
    rw [Finsupp.single_eq_same, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]
      at h₁
    exact ⟨z 1, h₁.symm.trans (mul_comm _ _)⟩
  · refine ⟨(Finsupp.single 1 q : Fin 2 →₀ Line), (extendD_originDifferential _).trans ?_⟩
    rw [Finsupp.single_eq_same, mul_comm, ← hq]
    exact ((Finsupp.smul_single p (0 : Fin 2) (1 : Line)).trans (by rw [smul_eq_mul, mul_one])).symm

/-- The modules of a tuple are free over the algebra: an element that is no zero divisor kills
nothing in them. -/
theorem eq_zero_of_smul_eq_zero (X : SemifreeTuple k) (a : Fin X.index.card)
    (N : DGModule X.alg.1.obj) (e : (X.obj a).toDGModule ≅ N) {r : X.alg.1.obj.carrier}
    (hr : ∀ s, r * s = 0 → s = 0) {u : N.carrier} (hu : r • u = 0) : u = 0 := by
  let m : (X.obj a).basis →₀ X.alg.1.obj.carrier := e.inv.toLinearMap u
  have hm : r • m = 0 :=
    (e.inv.toLinearMap.map_smul r u).symm.trans ((congrArg _ hu).trans (map_zero _))
  have hm₀ : m = 0 := Finsupp.ext fun i => hr _ (DFunLike.congr_fun hm i)
  have h := congrArg (fun g : N ⟶ N => g.toLinearMap u) e.inv_hom_id
  exact h.symm.trans ((congrArg e.hom.toLinearMap hm₀).trans (map_zero e.hom.toLinearMap))

/-- The origin of the line: the ground field with `x` acting as zero. -/
noncomputable def originModule : DGModule (polynomialDGAlgebra ℚ 1).1.obj :=
  (SemifreeModule.unit (groundAlgebra ℚ).obj).toDGModule.restrictScalars DGExamples.lineMap.hom

/-- The origin itself is no module of a tuple, since `x` kills it. -/
theorem isEmpty_iso_originModule (n : FinPtd)
    (M : Fin n.card → SemifreeModule (polynomialDGAlgebra ℚ 1).1.obj) (a : Fin n.card) :
    IsEmpty (((⟨polynomialDGAlgebra ℚ 1, n, M⟩ : SemifreeTuple ℚ).obj a).toDGModule ≅
      originModule) := by
  refine ⟨fun e => ?_⟩
  have h : ∀ u : originModule.carrier, u = 0 := fun u =>
    eq_zero_of_smul_eq_zero ⟨polynomialDGAlgebra ℚ 1, n, M⟩ a originModule e (r := coord)
      (fun s hs => (mul_eq_zero.1 hs).resolve_left (MvPolynomial.X_ne_zero 0)) (by
        show (DGExamples.lineMap.hom.toAlgHom coord : ℚ) • (show PUnit.{1} →₀ ℚ from u) = 0
        rw [show DGExamples.lineMap.hom.toAlgHom coord = (0 : ℚ) from DGExamples.lineMap_X 0,
          zero_smul])
  exact one_ne_zero (α := ℚ) (Finsupp.single_eq_zero.1
    (h (Finsupp.single PUnit.unit 1 : PUnit.{1} →₀ ℚ)))

end Tuples

section Maps

/-- At each level the differential of a generator is pushed forward from the module. -/
theorem forms_d_gen (X : SemifreeTuple k) (n : SimplexCategoryᵒᵖ) (a : Fin X.index.card)
    (i : (X.obj a).basis) :
    ((((moduleTuples k).obj X).obj n).obj a).d
        (((X.obj a).baseChange ((constIncl X.alg.1).app n).hom).gen i).val =
      ((X.obj a).differential i).mapRange ((constIncl X.alg.1).app n).hom.toAlgHom (map_zero _) :=
        by
  refine (SemifreeModule.extendD_single _ _ _).trans ?_
  have h1 : ((tensorForms X.alg.1).obj n).obj.d 1 = 0 := by
    simpa using ((tensorForms X.alg.1).obj n).obj.d_mul
      (1 : ((tensorForms X.alg.1).obj n).obj.carrier) (SetLike.one_mem_graded _)
  rw [h1, Twist.twist_apply (SetLike.one_mem_graded _), Int.negOnePow_zero, Units.val_one,
    one_smul]
  exact (congrArg₂ (· + ·) (Finsupp.single_zero _) (one_smul _ _)).trans (zero_add _)

/-- The `m`-simplices of maps from `X` to `Y` are the maps of algebras with tuples of modules
from `X` to `Y ⊗ Ω(Δᵐ)`: such a simplex is known, and may be prescribed, on the elements
`x ⊗ 1`. -/
theorem simplex_bijective (X Y : SemifreeTuple k) (d : SimplexCategoryᵒᵖ) :
    Function.Bijective fun F : ((moduleTuples k).hom X Y : SSet.{u}).obj d =>
      X.constants d ≫ F.1.app d (𝟙 d) := by
  refine ⟨fun F G h => ?_, fun G => ?_⟩
  · have hA : (algebraPart X Y).app d F.1 = (algebraPart X Y).app d G.1 :=
      congrArg Subtype.val ((mapsUnderFormsEquiv X.alg.1 Y.alg.1 d).injective
        (a₁ := ⟨(algebraPart X Y).app d F.1, F.2⟩) (a₂ := ⟨(algebraPart X Y).app d G.1, G.2⟩)
        (congrArg ModuleTuple.Hom.algHom h))
    refine Subtype.ext (tupleSimplex_ext hA (SemifreeTuple.hom_ext_constants
      (congrArg (fun H => H.app d (𝟙 d)) hA) ?_ h))
    exact (Category.id_comp _).symm.trans
      ((congrArg ModuleTuple.Hom.indexHom h).trans (Category.id_comp _))
  · let ψ := simplexOfMap (R := X.alg.1) (S := Y.alg.1) (d := d) G.algHom
    have hψ : (constIncl X.alg.1).app d ≫ ψ.app d (𝟙 d) = G.algHom :=
      underlyingMap_simplexOfMap (R := X.alg.1) (S := Y.alg.1) (d := d) G.algHom
    have key : ∀ (φ : X.alg.1 ⟶ (Y.level d).alg), (constIncl X.alg.1).app d ≫ ψ.app d (𝟙 d) = φ →
        ∀ j (M : MultilinearMap φ.hom X.toModuleTuple.obj (Koszul.fibre G.indexHom j)
          ((Y.level d).obj j)), ∃ g : MultilinearMap (ψ.app d (𝟙 d)).hom (X.level d).obj
          (Koszul.fibre G.indexHom j) ((Y.level d).obj j),
        ∀ x, g.toFun (baseChangeElements X.obj ((constIncl X.alg.1).app d).hom x) = M.toFun x := by
      rintro _ rfl j M
      exact exists_multilinearMap_baseChange X.obj _ _ M
    choose g hg using fun j => key _ hψ j (G.maps j)
    obtain ⟨F, hF, hF'⟩ := exists_tupleSimplex ψ ⟨ψ.app d (𝟙 d), G.indexHom, g⟩ rfl
    refine ⟨⟨F, (congrArg (· ∈ (mapsUnderForms X.alg.1 Y.alg.1).obj d) hF).mpr
      (simplexOfMap_mem _)⟩, (congrArg (X.constants d ≫ ·) hF').trans
        (ModuleTuple.Hom.ext hψ (Category.id_comp _) fun j x => ?_)⟩
    exact (SemifreeTuple.constants_comp_maps _ j x).trans (hg j x)

open DGModule Koszul in
/-- The forms of a tuple on a point are the tuple itself. -/
theorem exists_constants_inverse (Y : SemifreeTuple k) :
    ∃ G : Y.level (op ⦋0⦌) ⟶ Y.toModuleTuple,
      Y.constants (op ⦋0⦌) ≫ G = 𝟙 _ ∧ G ≫ Y.constants (op ⦋0⦌) = 𝟙 _ := by
  obtain ⟨ψ, hψ⟩ := exists_comp_constants_eq (𝟙 ((tensorForms Y.alg.1).obj (op ⦋0⦌)))
  have hψ' : ∀ r, ((constIncl Y.alg.1).app (op ⦋0⦌)).hom.toAlgHom (ψ.hom.toAlgHom r) = r :=
    fun r => congrArg (fun φ => φ.hom.toAlgHom r) hψ
  have hs : ∀ (a) (r : (Y.level (op ⦋0⦌)).alg.obj.carrier)
      (u : ((Y.level (op ⦋0⦌)).obj a).carrier), (pointInverse (Y.obj a)).toLinearMap (r • u) =
        ψ.hom.toAlgHom r • (pointInverse (Y.obj a)).toLinearMap u := fun a r u => by
    conv_lhs => rw [← hψ' r]
    exact (pointInverse (Y.obj a)).toLinearMap.map_smul (ψ.hom.toAlgHom r) u
  let G : Y.level (op ⦋0⦌) ⟶ Y.toModuleTuple :=
    { algHom := ψ
      indexHom := 𝟙 _
      maps := fun a => MultilinearMap.ofSemilinear ψ.hom (Y.level (op ⦋0⦌)).obj a
        (ModuleTuple.fibre_id a) (Y.obj a).toDGModule
        (pointInverse (Y.obj a)).toLinearMap.toAddMonoidHom
        (fun h => (pointInverse (Y.obj a)).map_mem h) (hs a)
        (fun u => (pointInverse (Y.obj a)).map_d u) }
  refine ⟨G, ModuleTuple.Hom.ext ?_ (Category.comp_id _) fun j x => ?_,
    ModuleTuple.Hom.ext hψ (Category.comp_id _) fun j x => ?_⟩
  · exact ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun r =>
      constIncl_zero_bijective.1 (hψ' _)))
  · refine (SemifreeTuple.constants_comp_maps G j x).trans ?_
    exact congrArg (fun g : (Y.obj j).toDGModule ⟶ _ => g.toLinearMap (x j).val)
      (constantsMap_pointInverse (Y.obj j))
  · change ((crossing G.indexHom _ _).negOnePow : ℤ) • _ = _
    rw [show crossing G.indexHom _ _ = 0 from crossing_id_eq_zero _ _,
      Int.negOnePow_zero, Units.val_one, one_smul]
    exact congrArg (fun g : levelModule (Y.obj j) (op ⦋0⦌) ⟶ _ => g.toLinearMap (x j).val)
      (pointInverse_constantsMap (Y.obj j))

/-- The maps of tuples are the maps of the operator category: a map of algebras, a map of
positions and semilinear multilinear chain maps, with `x ⊗ 1 ↦ F x ⊗ 1`. -/
theorem exists_mapsEquiv (X Y : SemifreeTuple k) :
    ∃ e : (X.toModuleTuple ⟶ Y.toModuleTuple) ≃ @Quiver.Hom (moduleTuples k).Obj _ X Y,
      ∀ F n, X.constants n ≫ (e F).1.app n = F ≫ Y.constants n := by
  obtain ⟨c, hc, hc'⟩ := exists_constants_inverse Y
  let e : (X.toModuleTuple ⟶ Y.toModuleTuple) → @Quiver.Hom (moduleTuples k).Obj _ X Y := fun F =>
    (tupleConstantForms k).map (InducedCategory.homMk F : @Quiver.Hom (SemifreeTuples k) _ X Y)
  have he : ∀ F n, X.constants n ≫ (e F).1.app n = F ≫ Y.constants n :=
    fun F n => constants_tupleExtension F n
  refine ⟨Equiv.ofBijective e ⟨fun F G h => ?_, fun f => ?_⟩, he⟩
  · have h₀ : F ≫ Y.constants (op ⦋0⦌) = G ≫ Y.constants (op ⦋0⦌) :=
      (he F _).symm.trans ((congrArg (fun f => X.constants (op ⦋0⦌) ≫ f.1.app (op ⦋0⦌)) h).trans
        (he G _))
    have h₁ := congrArg (· ≫ c) h₀
    simp only [Category.assoc] at h₁
    rwa [hc, Category.comp_id, Category.comp_id] at h₁
  · let f₀ : X.toModuleTuple ⟶ Y.level (op ⦋0⦌) := X.constants (op ⦋0⦌) ≫ f.1.app (op ⦋0⦌)
    refine ⟨f₀ ≫ c, Subtype.ext ((SimplicialCategory.homEquiv' _ _).injective
      (congrArg Subtype.val ((simplex_bijective X Y (op ⦋0⦌)).1 (a₁ := ⟨_, (e _).2⟩)
        (a₂ := ⟨_, f.2⟩) ((he _ (op ⦋0⦌)).trans ?_))))⟩
    exact (Category.assoc _ _ _).trans ((congrArg (f₀ ≫ ·) hc').trans (Category.comp_id _))

open DGModule in
/-- Between single modules the maps of tuples that fix the algebra and the position are the chain
maps: `g` gives the map with `x ⊗ 1 ↦ g x ⊗ 1`. -/
theorem exists_chainMapsEquiv {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (P Q : SemifreeModule R.1.obj) :
    ∃ e : (P.toDGModule ⟶ Q.toDGModule) ≃
        {f : @Quiver.Hom (moduleTuples k).Obj _ (oneTuple R P) (oneTuple R Q) //
          ∀ n, (f.1.app n).algHom = 𝟙 _ ∧ (f.1.app n).indexHom = 𝟙 _},
      ∀ g n (x : P.toDGModule.Homog), (((e g).1.1.app n).maps (0 : Fin 1)).toFun
        (fun _ => ⟨x.degree, P.toBaseChange ((constIncl R.1).app n).hom x.val,
          P.toBaseChange_mem _ x.mem⟩) =
        Q.toBaseChange ((constIncl R.1).app n).hom (g.toLinearMap x.val) := by
  let c : (n : SimplexCategoryᵒᵖ) → op ⦋0⦌ ⟶ n := fun n => (SimplexCategory.const n.unop ⦋0⦌ 0).op
  let F : (P.toDGModule ⟶ Q.toDGModule) → @Quiver.Hom (semifreeModules R).Obj _ P Q := moduleHom
  let e : (P.toDGModule ⟶ Q.toDGModule) →
      {f : @Quiver.Hom (moduleTuples k).Obj _ (oneTuple R P) (oneTuple R Q) //
        ∀ n, (f.1.app n).algHom = 𝟙 _ ∧ (f.1.app n).indexHom = 𝟙 _} := fun g =>
    ⟨⟨(F g).1, fun n θ => (congrArg ((formsIncl R.1).app n ≫ ·) ((F g).2 n θ).1).trans
      (Category.comp_id _)⟩, fun n => (F g).2 n (c n)⟩
  refine ⟨Equiv.ofBijective e ⟨fun g g' h => (moduleHom_bijective _ _).1 (Subtype.ext
    (congrArg (fun f => f.1.1) h)), fun f => ?_⟩, fun g n x => ?_⟩
  · obtain ⟨g, hg⟩ := (moduleHom_bijective (R := R) P Q).2 ⟨f.1.1, fun n _ => f.2 n⟩
    exact ⟨g, Subtype.ext (Subtype.ext (congrArg Subtype.val hg :))⟩
  · have h := (ofLevelHom_toMapSimplex (CoherentNerve.constSimplex (F g) n)).symm.trans
      (congrArg ofLevelHom (toMapSimplex_constSimplex_moduleHom g))
    refine (congrArg (fun C : (oneTuple R P).level n ⟶ (oneTuple R Q).level n =>
      (C.maps (0 : Fin 1)).toFun fun _ => ⟨x.degree,
        P.toBaseChange ((constIncl R.1).app n).hom x.val, P.toBaseChange_mem _ x.mem⟩) h).trans ?_
    exact congrArg (fun m : P.toDGModule ⟶ levelModule Q n => m.toLinearMap x.val)
      (levelAdjoint_levelHom g)

end Maps

section Rational

variable [Algebra ℚ k]

/-- Over a `ℚ`-algebra the maps of tuples form Kan complexes. -/
theorem kanComplex_hom (X Y : (moduleTuples k).Obj) :
    SSet.KanComplex (SimplicialCategory.sHom X Y) :=
  kanComplex_moduleTuples_hom k X Y

/-- Over a `ℚ`-algebra the total space is an infinity-category. -/
theorem quasicategory : SSet.Quasicategory (moduleFamily k) :=
  quasicategory_moduleFamily k

end Rational

/-- Two short edges have composites that differ: the total space is not the nerve of an
ordinary category. -/
theorem exists_triangles_ne :
    ∃ σ τ : (moduleFamily ℚ) _⦋2⦌, (moduleFamily ℚ).δ 0 σ = (moduleFamily ℚ).δ 0 τ ∧
      (moduleFamily ℚ).δ 2 σ = (moduleFamily ℚ).δ 2 τ ∧
      (moduleFamily ℚ).δ 1 σ ≠ (moduleFamily ℚ).δ 1 τ := by
  let R : {R : CommDGAlgCat.{0} ℚ // IsSemifree R} :=
    ⟨groundAlgebra ℚ, isSemifree_groundAlgebra ℚ⟩
  let P : SemifreeModule R.1.obj := SemifreeModule.unit R.1.obj
  let Q : SemifreeModule R.1.obj := SemifreeModule.cone (𝟙 P.toDGModule)
  let f : P.toDGModule ⟶ Q.toDGModule := SemifreeModule.coneIncl (𝟙 P.toDGModule)
  obtain ⟨g, hg⟩ := exists_homCycleOfHom_eq (0 : DGModule.homCycles P.toDGModule Q.toDGModule 0)
  have h : DGModule.homClass (DGModule.homCycleOfHom f) =
      DGModule.homClass (DGModule.homCycleOfHom g) := by
    rw [hg]
    refine Eq.trans ?_ (QuotientAddGroup.mk_zero _).symm
    have h := DGModule.homClass_coneIncl_comp_eq_zero (M := P) (𝟙 Q.toDGModule)
    rwa [Category.comp_id] at h
  have hfg : f ≠ g := fun e => by
    have h0 : (DGModule.homCycleOfHom f).1 = 0 := by
      rw [e, hg]
      rfl
    have h1 := DFunLike.congr_fun h0 (Finsupp.single PUnit.unit 1)
    have h2 : Finsupp.mapDomain Sum.inl (Finsupp.single PUnit.unit (1 : R.1.obj.carrier)) =
        (0 : Q.basis →₀ R.1.obj.carrier) :=
      (SemifreeModule.mapBasis_apply (M := P) (M' := Q) Sum.inl (fun _ => rfl) (fun _ => rfl)
        _).symm.trans h1
    rw [Finsupp.mapDomain_single] at h2
    exact one_ne_zero (α := ℚ) (Finsupp.single_eq_zero.1 h2)
  obtain ⟨e, he₁, he₀⟩ := DGModule.exists_edge_of_homClass_eq h.symm
  obtain ⟨E, rfl⟩ := toMapSimplex_surjective (M := (P : (semifreeModules R).Obj)) (N := Q) e
  obtain ⟨T, hT₀, hT₁, hT₂⟩ := (CoherentNerve.exists_two_simplex_iff
    (moduleHom (M := (P : (semifreeModules R).Obj)) (N := Q) g) (moduleHom f)).2
      ⟨E, (δ_eq_homEquiv'_iff E 1 g).2 he₁, (δ_eq_homEquiv'_iff E 0 f).2 he₀⟩
  let c := CoherentNerve.constSimplex
    (moduleHom (M := (P : (semifreeModules R).Obj)) (N := Q) f) (op ⦋1⦌)
  have hc : ∀ i : Fin 2, (SimplicialCategory.sHom _ _).δ i c =
      SimplicialCategory.homEquiv' _ _
        (moduleHom (M := (P : (semifreeModules R).Obj)) (N := Q) f) := fun i =>
    (CoherentNerve.map_constSimplex _ _).trans (CoherentNerve.constSimplex_zero _)
  obtain ⟨S, hS₀, hS₁, hS₂⟩ := (CoherentNerve.exists_two_simplex_iff _ _).2 ⟨c, hc 1, hc 0⟩
  refine ⟨(moduleNerveMap R).app _ T, (moduleNerveMap R).app _ S, ?_, ?_, fun e => ?_⟩
  · exact (SSet.δ_naturality_apply (moduleNerveMap R) 0 T).symm.trans
      ((congrArg _ (hT₀.trans hS₀.symm)).trans (SSet.δ_naturality_apply _ 0 S))
  · exact (SSet.δ_naturality_apply (moduleNerveMap R) 2 T).symm.trans
      ((congrArg _ (hT₂.trans hS₂.symm)).trans (SSet.δ_naturality_apply _ 2 S))
  · have e' := (SSet.δ_naturality_apply (moduleNerveMap R) 1 T).trans
      (e.trans (SSet.δ_naturality_apply (moduleNerveMap R) 1 S).symm)
    rw [hT₁, hS₁] at e'
    have h2 : (toModuleCategory R).app (op ⦋1⦌) ((CoherentNerve.ofNerve _).app _
        (ComposableArrows.mk₁ (moduleHom (M := (P : (semifreeModules R).Obj)) (N := Q) g))) =
        (toModuleCategory R).app (op ⦋1⦌) ((CoherentNerve.ofNerve _).app _
        (ComposableArrows.mk₁ (moduleHom (M := (P : (semifreeModules R).Obj)) (N := Q) f))) :=
      Subtype.ext (Subtype.ext e')
    have hi : IsIso ((moduleNerveIso R).hom.app (op ⦋1⦌)) := inferInstance
    have h3 := CoherentNerve.ofNerve_app_injective _ _ (((isIso_iff_bijective _).1 hi).1 h2)
    have h4 := Functor.congr_hom h3 (homOfLE (show (0 : Fin 2) ≤ 1 by decide))
    exact hfg ((moduleHom_bijective (R := R) _ _).1
      (h4.trans ((Category.id_comp _).trans (Category.comp_id _)))).symm

end DerivedGeometry.ModuleFamilySanity
