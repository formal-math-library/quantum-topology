import Canon.DerivedGeometry.DG.Algebra.Sanity
import Canon.DerivedGeometry.DG.AlgebraVertex.Sanity
import Canon.DerivedGeometry.DG.GroundAlgebra
import Canon.DerivedGeometry.DG.ModuleObjects
import Canon.Lemmas.DerivedGeometry.AnimatedDG.Conservative
import Canon.Lemmas.DerivedGeometry.BaseChange.QuasiIsoEdges
import Canon.Lemmas.DerivedGeometry.Cells.PolynomialExtension
import Canon.Lemmas.DerivedGeometry.DG.AlgebraEdgeMap
import Canon.Lemmas.DerivedGeometry.DG.AlgebraEdges
import Canon.Lemmas.DerivedGeometry.DG.ModuleDegrees
import Canon.Lemmas.DerivedGeometry.DGModule.BaseChangeTransport
import Canon.Lemmas.DerivedGeometry.DGModule.HeartEquivalence
import Canon.Lemmas.DerivedGeometry.DGModule.PairEdges
import Canon.Lemmas.DerivedGeometry.DGModule.Restriction
import Canon.Lemmas.DerivedGeometry.DGModule.RestrictionUnique
import Canon.Lemmas.DerivedGeometry.DGModule.UnitMaps
import Canon.Lemmas.DerivedGeometry.DGModule.UnitScalars
import Canon.Lemmas.DerivedGeometry.ReducedPoints.KoszulDiscrete

/-!
# Checks of the objects and maps of the family of modules

The edges between two algebras are those of the maps, each of one map, with their identities and
composites; over a `ℚ`-algebra they act on homotopy groups as the maps do on homology, and are
invertible exactly for the maps bijective on homology.  The base change of a tuple lies over its
map of algebras and sends generators to generators, the modules over `R` are the tuples with one
module over `R`, and over the ground ring the unit is in the heart, its shifts are not, and the
zero maps decide which edges are quasi-isomorphisms.

Over a `ℚ`-algebra, `R` is the unit of the tensor product of its modules, and the heart is the
category of modules over the homology of `R` in degree zero.  In the homotopy category the maps
between two modules are the chain maps up to homotopy, those from `R` to a module are its homology,
the endomorphisms of `R` are the homology of `R`, and `R` is compact.

The edges from the modules over `R` to their base changes are the components of a natural
transformation to a functor, the edges of two maps and of their composite bound triangles, and over
a `ℚ`-algebra the edges are coCartesian.  The base change is derived: the origin of the line has
homology in degree zero alone, its restriction to a point of the line only for non-zero-divisors.

Over a `ℚ`-algebra the scalars can be restricted along every map of algebras, in one way up to
natural equivalence and by a right adjoint of the base change, and each value is quasi-isomorphic to
the module with the scalars restricted.  The identity restricts the scalars along the identity, but
not along a translation of the line.
-/

namespace DerivedGeometry.ModuleObjectsSanity

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat

open DerivedGeometry.DGAlgebraSanity (tensorLeft_point_bijective)
open DerivedGeometry.AlgebraVertexSanity (algebraVertex_injective)

variable {k : Type u} [CommRing k] {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-! ### Algebras -/

/-- The vertex of the ground algebra. -/
theorem algebraVertex_ground :
    algebraVertex ⟨groundAlgebra k, isSemifree_groundAlgebra k⟩ = groundVertex k :=
  rfl

/-- The map at one level of forms of an edge of algebras. -/
noncomputable def algebraEdgeApp (e : (DGAlgebra k) _⦋1⦌) (n : SimplexCategoryᵒᵖ) :=
  ((CoherentNerve.underlying (show EnrichedFunctor SSet.{u}
      (SimplicialThickening (ULift.{u} (Fin 2))) (semifreeAlgebras k).Obj from e)).map
    (CoherentNerve.edgePath (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2)))).1.app n

/-- The edge of a map of algebras is the edge of the nerve given by that map. -/
theorem algebraEdge_eq (φ : R.1 ⟶ S.1) :
    (algebraEdge φ).edge =
      (CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (DGAlgebraSanity.ofDGMap R S φ)) :=
  rfl

/-- On the constants the edge of `φ` is `φ`, and it fixes the forms. -/
theorem algebraEdge_app (φ : R.1 ⟶ S.1) (n : SimplexCategoryᵒᵖ) :
    (constIncl R.1).app n ≫ algebraEdgeApp (algebraEdge φ).edge n = φ ≫ (constIncl S.1).app n ∧
      (formsIncl R.1).app n ≫ algebraEdgeApp (algebraEdge φ).edge n = (formsIncl S.1).app n := by
  have h : algebraEdgeApp (algebraEdge φ).edge n = formsMap φ n :=
    congrArg (fun f => f.1.app n)
      (CoherentNerve.underlying_ofOrderFunctor_map_edgePath
        (CoherentNerve.down.{u} 1 ⋙ ComposableArrows.mk₁ (DGAlgebraSanity.ofDGMap R S φ))
        ⟨0⟩ ⟨1⟩ (Fin.zero_le (1 : Fin 2)))
  exact ⟨(congrArg _ h).trans (constIncl_formsMap φ n),
    (congrArg _ h).trans (formsIncl_formsMap φ n)⟩

/-- The edge determines the map of algebras. -/
theorem algebraEdge_injective :
    Function.Injective fun φ : R.1 ⟶ S.1 => (algebraEdge φ).edge := fun φ ψ h => by
  have h' := CoherentNerve.ofNerve_app_injective (semifreeAlgebras k).Obj (op ⦋1⦌)
    ((algebraEdge_eq φ).symm.trans (h.trans (algebraEdge_eq ψ)))
  exact (DGAlgebraSanity.ofDGMap_bijective R S).1 (eq_of_heq
    (congr_arg_heq (fun x : ComposableArrows (semifreeAlgebras k).Obj 1 => x.hom) h'))

/-- The edge of the identity is degenerate. -/
theorem algebraEdge_id (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) :
    (algebraEdge (𝟙 R.1)).edge = (DGAlgebra k).σ 0 (algebraVertex R) := by
  rw [algebraEdge_eq]
  refine Eq.trans ?_ (SSet.σ_naturality_apply (CoherentNerve.ofNerve (semifreeAlgebras k).Obj)
    (n := 0) 0 (nerveEquiv.symm R))
  refine congrArg _ ?_
  have h : DGAlgebraSanity.ofDGMap R R (𝟙 R.1) = 𝟙 (show (semifreeAlgebras k).Obj from R) :=
    Subtype.ext (NatTrans.ext (funext fun _ => CommDGAlgCat.tensorMap_id))
  rw [h]
  exact ComposableArrows.ext₁ rfl rfl (by simp; rfl)

/-- The edges of two maps and that of their composite bound a triangle. -/
theorem nonempty_compStruct_algebraEdge {T : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (φ : R.1 ⟶ S.1) (ψ : S.1 ⟶ T.1) :
    Nonempty (SSet.Edge.CompStruct (algebraEdge φ) (algebraEdge ψ) (algebraEdge (φ ≫ ψ))) :=
  ((nerve.nonempty_compStruct_iff (algebraMapHom φ) (algebraMapHom ψ)
    (algebraMapHom (φ ≫ ψ))).2 (homOfMap_comp φ ψ).symm).map fun c =>
      c.map (CoherentNerve.ofNerve (semifreeAlgebras k).Obj)

/-- Every edge between the objects of two algebras is that of a map. -/
theorem algebraEdge_surjective :
    Function.Surjective fun φ : R.1 ⟶ S.1 => algebraEdge φ := fun e =>
  (exists_algebraEdge_eq e).imp fun _ h => SSet.Edge.ext h

/-- Over a `ℚ`-algebra the edge of a map acts on the homotopy groups of the animated algebras as
the map does on homology. -/
theorem exists_homotopyGroupMap_algebraEdge [Algebra ℚ k] (φ : R.1 ⟶ S.1) (n : ℕ) :
    ∃ (a : R.1.homologyModule (n : ℤ) ≃+ animatedAlgebras.homotopyGroup n
          ((toAnimated k).app (op ⦋1⦌) (algebraEdge φ).edge) (0 : Fin 2))
        (b : S.1.homologyModule (n : ℤ) ≃+ animatedAlgebras.homotopyGroup n
          ((toAnimated k).app (op ⦋1⦌) (algebraEdge φ).edge) (1 : Fin 2)),
      ∀ x, animatedAlgebras.homotopyGroupMap n ((toAnimated k).app (op ⦋1⦌) (algebraEdge φ).edge)
        (Fin.zero_le (1 : Fin 2)) (a x) = b (CommDGAlgCat.homologyModuleMap φ (n : ℤ) x) :=
  ⟨homotopyGroupEquiv (m := op ⦋1⦌) (algebraEdge φ).edge (0 : Fin 2) n,
    homotopyGroupEquiv (m := op ⦋1⦌) (algebraEdge φ).edge (1 : Fin 2) n, fun x =>
      ((congrArg (fun g : R.1 ⟶ S.1 => homotopyGroupEquiv (m := op ⦋1⦌) (algebraEdge φ).edge
        (1 : Fin 2) n (CommDGAlgCat.homologyModuleMap g (n : ℤ) x))
          (simplexMap_algebraEdge φ)).symm.trans
        (homotopyGroupEquiv_map (m := op ⦋1⦌) (algebraEdge φ).edge n
          (Fin.zero_le (1 : Fin 2)) x)).symm⟩

/-- Over a `ℚ`-algebra the edge of a map is invertible exactly when the map is bijective on
homology. -/
theorem isInvertibleEdge_algebraEdge_iff [Algebra ℚ k] (φ : R.1 ⟶ S.1) :
    IsInvertibleEdge (algebraEdge φ) ↔ IsHomologyBijective φ :=
  ⟨fun h => simplexMap_algebraEdge φ ▸
    isHomologyBijective_simplexMap (algebraEdge φ) (h.map (toAnimated k)),
    fun h => h.isInvertibleEdge_algebraEdge⟩

/-! ### Edges of tuples -/

/-- The edge of the family given by a map of tuples. -/
noncomputable def homEdge {X Y : (moduleTuples k).Obj} (f : X ⟶ Y) : (moduleFamily k) _⦋1⦌ :=
  (CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌) (ComposableArrows.mk₁ f)

/-- Every edge of the family is the edge of a map of tuples between its ends. -/
theorem exists_homEdge (e : (moduleFamily k) _⦋1⦌) :
    ∃ f : (show (moduleTuples k).Obj from tupleOf ((moduleFamily k).δ 1 e)) ⟶
        (show (moduleTuples k).Obj from tupleOf ((moduleFamily k).δ 0 e)), homEdge f = e :=
  ⟨_, (CoherentNerve.eq_ofOrderFunctor_mk₁ (show EnrichedFunctor SSet.{u}
    (SimplicialThickening (ULift.{u} (Fin 2))) (moduleTuples k).Obj from e)).symm⟩

/-- An edge is a quasi-isomorphism exactly when its map of tuples on the point is one. -/
theorem isQuasiIsoEdge_homEdge_iff {X Y : (moduleTuples k).Obj} (f : X ⟶ Y) :
    IsQuasiIsoEdge (homEdge f) ↔ ModuleTuple.IsQuasiIso (f.1.app (op ⦋0⦌)) :=
  iff_of_eq (congrArg (fun g : X ⟶ Y => ModuleTuple.IsQuasiIso (g.1.app (op ⦋0⦌)))
    (CoherentNerve.underlying_ofOrderFunctor_map_edgePath
      (CoherentNerve.down.{u} 1 ⋙ ComposableArrows.mk₁ f) ⟨0⟩ ⟨1⟩ (Fin.zero_le (1 : Fin 2))))

/-- A vertex of the family is the vertex of its tuple. -/
theorem tupleVertex_tupleOf (v : (moduleFamily k) _⦋0⦌) : tupleVertex (tupleOf v) = v := by
  obtain ⟨f, hf⟩ := exists_homEdge ((moduleFamily k).σ 0 v)
  have h := SSet.δ_naturality_apply (CoherentNerve.ofNerve (moduleTuples k).Obj) (n := 0) 1
    (ComposableArrows.mk₁ f)
  have h1 : (moduleFamily k).δ 1 ((moduleFamily k).σ 0 v) = v :=
    SSet.δ_comp_σ_succ_apply (i := (0 : Fin 1)) v
  refine Eq.trans ?_ ((h.trans (congrArg _ hf)).trans h1)
  exact congrArg _ (ComposableArrows.ext₀ (congrArg tupleOf h1).symm)

/-- The ends of the edge of a map of tuples. -/
theorem homEdge_ends {X Y : (moduleTuples k).Obj} (f : X ⟶ Y) :
    (moduleFamily k).δ 1 (homEdge f) = tupleVertex X ∧
      (moduleFamily k).δ 0 (homEdge f) = tupleVertex Y :=
  ⟨(SSet.δ_naturality_apply (CoherentNerve.ofNerve (moduleTuples k).Obj) (n := 0) 1
      (ComposableArrows.mk₁ f)).symm.trans (congrArg _ (ComposableArrows.ext₀ rfl)),
    (SSet.δ_naturality_apply (CoherentNerve.ofNerve (moduleTuples k).Obj) (n := 0) 0
      (ComposableArrows.mk₁ f)).symm.trans (congrArg _ (ComposableArrows.ext₀ rfl))⟩

section BaseChange

variable (φ : R.1 ⟶ S.1) (n : ℕ) (M : Fin n → SemifreeModule R.1.obj)

/-- The base change goes from the tuple to the modules with the same generators over `S`. -/
theorem baseChangeEdge_ends :
    (moduleFamily k).δ 1 (baseChangeEdge φ n M) = tupleVertex ⟨R, FinPtd.of n, M⟩ ∧
      (moduleFamily k).δ 0 (baseChangeEdge φ n M) =
        tupleVertex ⟨S, FinPtd.of n, fun a => (M a).baseChange φ.hom⟩ :=
  homEdge_ends (baseChangeHom φ n M)

/-- The base change lies over the edge of the map of algebras. -/
theorem baseChangeEdge_toAlgebra :
    (moduleFamilyToAlgebra k).app (op ⦋1⦌) (baseChangeEdge φ n M) = (algebraEdge φ).edge := by
  rw [algebraEdge_eq]
  refine EnrichedFunctor.ext _ (fun i => ?_) fun i j => ?_
  · obtain ⟨⟨i⟩⟩ := i
    fin_cases i <;> rfl
  · obtain ⟨⟨i⟩⟩ := i
    obtain ⟨⟨j⟩⟩ := j
    fin_cases i <;> fin_cases j <;> refine (Category.comp_id _).trans ?_ <;> ext d σ <;>
      first
      | rfl
      | exact absurd (SimplicialThickening.Path.le ((σ : ComposableArrows _ _).obj 0))
          (by decide : ¬ (1 : Fin 2) ≤ 0)

/-- The base change does not move the positions. -/
theorem baseChangeEdge_toNFin :
    (moduleFamilyToNFin k).app (op ⦋1⦌) (baseChangeEdge φ n M) =
      (NFin.{u + 1}).σ 0 (NFin.pt n) := by
  refine (CoherentNerve.toNerveApp_ofOrderFunctor _ 1 _).trans ?_
  exact ComposableArrows.ext₁ rfl rfl (by simp; rfl)

end BaseChange

/-- The base change of the unit is the unit. -/
theorem baseChange_unit {A B : DGAlgCat.{u} k} (φ : A ⟶ B) :
    (SemifreeModule.unit A).baseChange φ = SemifreeModule.unit B := by
  have h : ∀ i : PUnit.{u + 1}, (0 : PUnit.{u + 1} →₀ A.carrier).mapRange φ.toAlgHom
      (map_zero _) = 0 := fun _ => Finsupp.mapRange_zero
  simp only [SemifreeModule.baseChange, SemifreeModule.free]
  congr 1
  exact funext h

/-! ### Quasi-isomorphisms -/

/-- The identity of a tuple gives a quasi-isomorphism. -/
theorem isQuasiIsoEdge_id (X : (moduleTuples k).Obj) : IsQuasiIsoEdge (homEdge (𝟙 X)) := by
  rw [isQuasiIsoEdge_homEdge_iff]
  refine ⟨inferInstanceAs (IsIso (𝟙 (SemifreeTuple.index X))), fun a j h m => ?_⟩
  obtain rfl : a = j := Option.some_injective _ h
  have hs : ∀ (x : ((SemifreeTuple.level X (op ⦋0⦌)).obj a).carrier)
      (hx : x ∈ ((SemifreeTuple.level X (op ⦋0⦌)).obj a).deg m),
      MultilinearMap.single ((ModuleTuple.Hom.id (SemifreeTuple.level X (op ⦋0⦌))).maps a)
        a m x hx = x := fun x hx => by
    refine congrArg DGModule.Homog.val (?_ : DGModule.slot (fun b =>
      ((SemifreeTuple.level X (op ⦋0⦌)).obj b).zeroHomog) a ⟨m, x, hx⟩ a = ⟨m, x, hx⟩)
    exact Function.update_self a _ _
  refine ⟨fun y hy => ⟨y, hy, ?_⟩, fun x hx hx' => ?_⟩
  · refine (congrArg (· - y) (hs y hy.1)).symm ▸ ?_
    rw [sub_self]
    exact zero_mem _
  · exact (hs x hx.1) ▸ hx'

/-- The identity edge at a vertex is degenerate. -/
theorem homEdge_id (X : (moduleTuples k).Obj) :
    homEdge (𝟙 X) = (moduleFamily k).σ 0 (tupleVertex X) := by
  refine Eq.trans ?_ (SSet.σ_naturality_apply (CoherentNerve.ofNerve (moduleTuples k).Obj)
    (n := 0) 0 (nerveEquiv.symm X))
  show (CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌) (ComposableArrows.mk₁ (𝟙 X)) = _
  refine congrArg _ ?_
  exact ComposableArrows.ext₁ rfl rfl ((((Category.id_comp _).trans (Category.comp_id _)).trans
    ((ComposableArrows.mk₀ X).map_id (0 : Fin 1))).symm)

section Zero

variable (R) (M N : SemifreeModule R.1.obj)

/-- The tuple with one module. -/
abbrev single : (moduleTuples k).Obj :=
  (⟨R, FinPtd.of 1, fun _ => M⟩ : SemifreeTuple k)

/-- The zero map at one level of forms. -/
noncomputable def zeroLevel (d : SimplexCategoryᵒᵖ) :
    (SemifreeTuple.level (single R M) d) ⟶ (SemifreeTuple.level (single R N) d) where
  algHom := 𝟙 _
  indexHom := 𝟙 _
  maps _ :=
    { toFun := fun _ => 0
      mem' := fun _ => zero_mem _
      congr' := fun _ => rfl
      map_add' := fun _ _ _ _ _ _ _ => (add_zero _).symm
      map_smul' := fun _ _ _ _ _ => by simp
      d_apply' := fun _ => by simp }

/-- The zero map between one-module tuples. -/
noncomputable def zeroMap : single R M ⟶ single R N :=
  ⟨{ app := zeroLevel R M N
     naturality := fun d d' f => by
       refine ModuleTuple.Hom.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
         rfl fun a x => ?_
       show (Int.negOnePow _ : ℤ) • (0 : ((SemifreeTuple.level (single R N) d').obj a).carrier) =
         (Int.negOnePow _ : ℤ) • N.baseChangeMap _ _ ((tensorForms R.1).map f).hom 0
       exact (smul_zero _).trans ((congrArg _ (map_zero _)).trans (smul_zero _)).symm },
    fun _ _ => Category.comp_id _⟩

/-- The module with no generators. -/
def empty : SemifreeModule R.1.obj :=
  SemifreeModule.free R.1.obj (fun i : PEmpty.{u + 1} => i.elim)

end Zero

/-- The ground ring, as a semifree algebra. -/
noncomputable abbrev ground (k : Type u) [CommRing k] :
    {R : CommDGAlgCat.{u} k // IsSemifree R} :=
  ⟨groundAlgebra k, isSemifree_groundAlgebra k⟩

/-- An element of the ground ring with forms on the point has degree zero. -/
theorem level_mem_deg_zero (a : ((tensorForms (groundAlgebra k)).obj (op ⦋0⦌)).obj.carrier) :
    a ∈ ((tensorForms (groundAlgebra k)).obj (op ⦋0⦌)).obj.deg 0 := by
  obtain ⟨c, rfl⟩ := (tensorLeft_point_bijective (groundAlgebra k)).2 a
  exact DGAlgCat.Hom.map_mem _ (show c ∈ groundDeg k 0 by simp [groundDeg])

/-- It has no element of another degree but zero. -/
theorem level_deg_eq_zero {n : ℤ} (hn : n ≠ 0)
    {a : ((tensorForms (groundAlgebra k)).obj (op ⦋0⦌)).obj.carrier}
    (ha : a ∈ ((tensorForms (groundAlgebra k)).obj (op ⦋0⦌)).obj.deg n) : a = 0 := by
  classical
  rw [← DirectSum.decompose_of_mem_same _ ha,
    DirectSum.decompose_of_mem_ne _ (level_mem_deg_zero a) hn.symm]

/-- The unit at the point has a class of degree zero that is no boundary. -/
theorem unit_gen_not_boundary [Nontrivial k] :
    ∃ y ∈ ((SemifreeTuple.level (single (ground k) (SemifreeModule.unit _)) (op ⦋0⦌)).obj
        (0 : Fin 1)).cycles 0,
      y ∉ ((SemifreeTuple.level (single (ground k) (SemifreeModule.unit _)) (op ⦋0⦌)).obj
        (0 : Fin 1)).boundaries 0 := by
  let A := ((tensorForms (groundAlgebra k)).obj (op ⦋0⦌)).obj
  let U : SemifreeModule A := (SemifreeModule.unit (groundAlgebra k).obj).baseChange
    ((constIncl (groundAlgebra k)).app (op ⦋0⦌)).hom
  show ∃ y ∈ U.toDGModule.cycles 0, y ∉ U.toDGModule.boundaries 0
  refine ⟨(U.gen PUnit.unit).val, ⟨(U.gen PUnit.unit).mem, ?_⟩, ?_⟩
  · refine (SemifreeModule.extendD_single _ (PUnit.unit : U.basis) (1 : A.carrier)).trans ?_
    have h2 : U.differential PUnit.unit = 0 := Finsupp.mapRange_zero (hf := map_zero _)
    refine (congrArg (fun z : PUnit.{u + 1} →₀ A.carrier =>
      Finsupp.single PUnit.unit (A.d 1) + Twist.twist A 1 • z) h2).trans ?_
    simp only [DGAlgCat.d_unit, Finsupp.single_zero, zero_add]
    exact Finsupp.ext fun _ => mul_zero _
  · rintro ⟨x, hx, e⟩
    have h0 : x = (0 : U.basis →₀ A.carrier) := Finsupp.ext fun i =>
      level_deg_eq_zero (n := 0 + 1 - 0) (by norm_num) (hx i)
    replace e := ((congrArg U.toDGModule.d h0).trans (map_zero U.toDGModule.d)).symm.trans e
    have e' : (0 : U.basis →₀ A.carrier) = Finsupp.single PUnit.unit 1 := e
    have h1 : (1 : A.carrier) = 0 :=
      ((DFunLike.congr_fun e' PUnit.unit).trans Finsupp.single_eq_same).symm
    exact one_ne_zero (α := k) ((tensorLeft_point_bijective (groundAlgebra k)).1
      ((map_one _).trans (h1.trans (map_zero _).symm)))

/-- No map from a module without generators is a quasi-isomorphism to the unit: it is not
surjective on homology. -/
theorem not_isQuasiIsoEdge_empty_to_unit [Nontrivial k] :
    ¬ IsQuasiIsoEdge (homEdge (zeroMap (ground k) (empty _) (SemifreeModule.unit _))) := by
  rw [isQuasiIsoEdge_homEdge_iff]
  intro h
  obtain ⟨y, hy, hy'⟩ := unit_gen_not_boundary (k := k)
  obtain ⟨x, hx, e⟩ := (h.2 (0 : Fin 1) (0 : Fin 1) rfl 0).1 y hy
  exact hy' ((congrArg (· ∈ ((SemifreeTuple.level (single (ground k) (SemifreeModule.unit _))
    (op ⦋0⦌)).obj (0 : Fin 1)).boundaries 0) ((neg_sub _ _).trans (sub_zero y))).mp (neg_mem e))

/-- The zero map out of the unit is no quasi-isomorphism: it is not injective on homology. -/
theorem not_isQuasiIsoEdge_unit_to_empty [Nontrivial k] :
    ¬ IsQuasiIsoEdge (homEdge (zeroMap (ground k) (SemifreeModule.unit _) (empty _))) := by
  rw [isQuasiIsoEdge_homEdge_iff]
  intro h
  obtain ⟨y, hy, hy'⟩ := unit_gen_not_boundary (k := k)
  exact hy' ((h.2 (0 : Fin 1) (0 : Fin 1) rfl 0).2 y hy (zero_mem _))

/-- A generator in degree one with the one in degree zero as differential. -/
noncomputable def disc : SemifreeModule (groundAlgebra k).obj where
  basis := ULift.{u} Bool
  degree b := if b.down then 1 else 0
  rank b := if b.down then 1 else 0
  differential b := if b.down then Finsupp.single ⟨false⟩ 1 else 0
  differential_mem i j := by
    obtain ⟨_ | _⟩ := i <;> obtain ⟨_ | _⟩ := j <;>
      simp [groundDeg]
  rank_lt i j := by
    obtain ⟨_ | _⟩ := i <;> obtain ⟨_ | _⟩ := j <;> simp
  differential_sq i := by
    obtain ⟨_ | _⟩ := i
    · exact map_zero _
    · refine (SemifreeModule.extendD_single _ _ _).trans ?_
      simp

/-- The zero map from an acyclic module is a quasi-isomorphism and no isomorphism. -/
theorem isQuasiIsoEdge_disc :
    IsQuasiIsoEdge (homEdge (zeroMap (ground k) (disc (k := k)) (empty _))) := by
  rw [isQuasiIsoEdge_homEdge_iff]
  refine ⟨inferInstanceAs (IsIso (𝟙 (FinPtd.of 1 : FinPtd.{u}))), fun a j _ m =>
    ⟨fun y _ => ⟨0, zero_mem _, ?_⟩, fun x hx _ => ?_⟩⟩
  · have : y = 0 := Finsupp.ext (fun i : PEmpty.{u + 1} => i.elim)
    subst this
    simp [MultilinearMap.single, zeroMap, zeroLevel]
    exact sub_mem (zero_mem _) (zero_mem _)
  let A := ((tensorForms (groundAlgebra k)).obj (op ⦋0⦌)).obj
  let D : SemifreeModule A :=
    (disc (k := k)).baseChange ((constIncl (groundAlgebra k)).app (op ⦋0⦌)).hom
  change x ∈ D.toDGModule.cycles m at hx
  show x ∈ D.toDGModule.boundaries m
  let x' : ULift.{u} Bool →₀ A.carrier := x
  have hA : ∀ a : A.carrier, A.d a = 0 ∧ Twist.twist A a = a := fun a =>
    ⟨level_deg_eq_zero (by norm_num) (A.d_mem (level_mem_deg_zero a)),
      (Twist.twist_apply (level_mem_deg_zero a)).trans (by simp)⟩
  let δ : ULift.{u} Bool → (ULift.{u} Bool →₀ A.carrier) := fun i =>
    if i.down then Finsupp.single ⟨false⟩ 1 else 0
  have hδ : D.differential = δ := by
    funext (i : ULift.{u} Bool)
    obtain ⟨_ | _⟩ := i
    · exact Finsupp.mapRange_zero (hf := map_zero _)
    · exact (Finsupp.mapRange_single (hf := map_zero _)).trans (congrArg _ (map_one _))
  have hd : ∀ z : ULift.{u} Bool →₀ A.carrier, SemifreeModule.extendD A δ z =
      Finsupp.single ⟨false⟩ (z ⟨true⟩) := fun z => by
    induction z using Finsupp.induction_linear with
    | zero => exact (map_zero _).trans (Finsupp.single_zero _).symm
    | add p q hp hq =>
      exact (map_add _ p q).trans ((congrArg₂ _ hp hq).trans (Finsupp.single_add _ _ _).symm)
    | single i c =>
      refine (SemifreeModule.extendD_single δ i c).trans ?_
      rw [(hA c).1, (hA c).2]
      obtain ⟨_ | _⟩ := i <;> simp [δ]
  have ht : x' ⟨true⟩ = 0 := by
    have h := DFunLike.congr_fun ((hd x').symm.trans
      ((congrArg (fun d => SemifreeModule.extendD A d x') hδ.symm).trans hx.2))
      (⟨false⟩ : ULift.{u} Bool)
    exact Finsupp.single_eq_same.symm.trans h
  refine ⟨Finsupp.single ⟨true⟩ (x' ⟨false⟩), D.single_mem (hx.1 ⟨false⟩) ?_, ?_⟩
  · show m - 0 + 1 = m + 1
    ring
  · refine ((congrArg (fun d => SemifreeModule.extendD A d
      (Finsupp.single (⟨true⟩ : ULift.{u} Bool) (x' ⟨false⟩))) hδ).trans (hd _)).trans
      (Finsupp.ext fun i => ?_)
    obtain ⟨_ | _⟩ := i
    · exact Finsupp.single_eq_same.trans Finsupp.single_eq_same
    · exact (Finsupp.single_eq_of_ne (by simp)).trans ht.symm

/-- On each level of forms the base change sends a generator to the same generator. -/
theorem baseChangeEdge_gen (φ : R.1 ⟶ S.1) (n : ℕ) (M : Fin n → SemifreeModule R.1.obj)
    (d : SimplexCategoryᵒᵖ) (a : Fin n) (i : (M a).basis)
    (x : ∀ b, ((SemifreeTuple.level (⟨R, FinPtd.of n, M⟩ : SemifreeTuple k) d).obj b).Homog)
    (hx : (x a).val = Finsupp.single i 1) :
    ∃ (f : (show (moduleTuples k).Obj from (⟨R, FinPtd.of n, M⟩ : SemifreeTuple k)) ⟶
        baseChangeTuple φ n M),
      homEdge f = baseChangeEdge φ n M ∧
        ((f.1.app d).maps a).toFun x = Finsupp.single i 1 := by
  refine ⟨baseChangeHom φ n M, rfl, ?_⟩
  refine (congrArg ((M a).baseChangeSquare φ.hom ((constIncl R.1).app d).hom
    ((constIncl S.1).app d).hom (formsMap φ d).hom) hx).trans ?_
  exact (Finsupp.mapRange_single (hf := map_zero _)).trans
    (congrArg _ (map_one (formsMap φ d).hom.toAlgHom))

/-- The base change along the identity is a quasi-isomorphism. -/
theorem isQuasiIsoEdge_baseChange_id (n : ℕ) (M : Fin n → SemifreeModule R.1.obj) :
    IsQuasiIsoEdge (baseChangeEdge (𝟙 R.1) n M) := by
  refine (isQuasiIsoEdge_homEdge_iff (baseChangeHom (𝟙 R.1) n M)).2 ?_
  refine ⟨inferInstanceAs (IsIso (𝟙 (FinPtd.of n : FinPtd.{u}))), fun a j h m => ?_⟩
  obtain rfl : a = j := Option.some_injective _ h
  let A := ((tensorForms R.1).obj (op ⦋0⦌)).obj
  let D : SemifreeModule A := (M a).baseChange ((constIncl R.1).app (op ⦋0⦌)).hom
  let D' : SemifreeModule A :=
    ((M a).baseChange (𝟙 R.1 : R.1 ⟶ R.1).hom).baseChange ((constIncl R.1).app (op ⦋0⦌)).hom
  have hχ : ∀ c : A.carrier, (formsMap (𝟙 R.1) (op ⦋0⦌)).hom.toAlgHom c = c := fun c =>
    congrArg (fun g : (tensorForms R.1).obj (op ⦋0⦌) ⟶ (tensorForms R.1).obj (op ⦋0⦌) =>
      g.hom.toAlgHom c) CommDGAlgCat.tensorMap_id
  have hv : ∀ x : (M a).basis →₀ A.carrier, (show (M a).basis →₀ A.carrier from
      (M a).baseChangeSquare (𝟙 R.1 : R.1 ⟶ R.1).hom ((constIncl R.1).app (op ⦋0⦌)).hom
        ((constIncl R.1).app (op ⦋0⦌)).hom (formsMap (𝟙 R.1) (op ⦋0⦌)).hom x) = x :=
    fun x => Finsupp.ext fun i => hχ (x i)
  have hdd : D'.differential = D.differential := funext fun i => Finsupp.ext fun _ => rfl
  have hd : ∀ w : (M a).basis →₀ A.carrier, SemifreeModule.extendD A D'.differential w =
      SemifreeModule.extendD A D.differential w := fun w =>
    congrArg (fun δ => SemifreeModule.extendD A δ w) hdd
  have hs : ∀ (x : ((SemifreeTuple.level (⟨R, FinPtd.of n, M⟩ : SemifreeTuple k)
      (op ⦋0⦌)).obj a).carrier) (hx : x ∈ ((SemifreeTuple.level
        (⟨R, FinPtd.of n, M⟩ : SemifreeTuple k) (op ⦋0⦌)).obj a).deg m),
      (show (M a).basis →₀ A.carrier from
        MultilinearMap.single (((baseChangeHom (𝟙 R.1) n M).1.app (op ⦋0⦌)).maps a) a m x hx) =
        (show (M a).basis →₀ A.carrier from x) := fun x hx => by
    refine Eq.trans ?_ (hv x)
    refine congrArg ((M a).baseChangeSquare (𝟙 R.1 : R.1 ⟶ R.1).hom
      ((constIncl R.1).app (op ⦋0⦌)).hom ((constIncl R.1).app (op ⦋0⦌)).hom
        (formsMap (𝟙 R.1) (op ⦋0⦌)).hom) ?_
    refine congrArg DGModule.Homog.val (?_ : DGModule.slot (fun b =>
      ((SemifreeTuple.level (⟨R, FinPtd.of n, M⟩ : SemifreeTuple k) (op ⦋0⦌)).obj b).zeroHomog)
        a ⟨m, x, hx⟩ a = ⟨m, x, hx⟩)
    exact Function.update_self a _ _
  refine ⟨fun y hy => ⟨y, ⟨hy.1, (hd y).symm.trans hy.2⟩, ?_⟩, fun x hx hx' => ?_⟩
  · refine (congrArg (· ∈ D'.toDGModule.boundaries m) ?_).mpr (zero_mem _)
    exact (congrArg (· - y) (hs y hy.1)).trans (sub_self _)
  · obtain ⟨w, hw, e⟩ := (congrArg (· ∈ D'.toDGModule.boundaries m) (hs x hx.1)).mp hx'
    exact ⟨w, hw, (hd w).symm.trans e⟩

/-! ### The modules over one algebra -/

/-- A fibre lies over its vertex. -/
theorem fibre_ι_comp {X Y : SSet.{u + 1}} (p : X ⟶ Y) (v : Y _⦋0⦌) :
    (InfinityCat.fibre p v).ι ≫ p = SSet.const v := by
  ext d ⟨x, hx⟩
  obtain ⟨f, hf⟩ := (SSet.Subcomplex.mem_ofSimplex_obj_iff v _).1 hx
  obtain rfl : f = d.unop.const ⦋0⦌ 0 :=
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => Fin.fin_one_eq_zero _))
  exact hf.symm

/-- The modules over `R` map to `R` and to the set with one position. -/
theorem moduleCategoryIncl_comp (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) :
    moduleCategoryIncl R ≫ moduleFamilyToAlgebra k = SSet.const (algebraVertex R) ∧
      moduleCategoryIncl R ≫ moduleFamilyToNFin k = SSet.const (NFin.pt 1) :=
  ⟨((Category.assoc _ _ _).trans
      (congrArg ((underlying (modProj (algebraVertex R))).ι ≫ ·)
        (fibre_ι_comp (moduleFamilyToAlgebra k) _))).trans (SSet.comp_const _ _),
    (Category.assoc _ _ _).trans (fibre_ι_comp (modProj (algebraVertex R)) _)⟩

/-- A constant map takes its value at each vertex. -/
theorem const_app_zero {X Y : SSet.{u + 1}} (v : Y _⦋0⦌) (x : X _⦋0⦌) :
    (SSet.const v : X ⟶ Y).app (op ⦋0⦌) x = v := by
  change Y.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op v = v
  rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id]
  simp

/-- The vertex of a tuple lies over the vertex of its algebra. -/
theorem toAlgebra_tupleVertex (X : SemifreeTuple k) :
    (moduleFamilyToAlgebra k).app (op ⦋0⦌) (tupleVertex X) = algebraVertex X.alg := by
  refine EnrichedFunctor.ext _ (fun i => ?_) fun i j => ?_
  · obtain ⟨⟨i⟩⟩ := i
    fin_cases i
    rfl
  · obtain ⟨⟨i⟩⟩ := i
    obtain ⟨⟨j⟩⟩ := j
    fin_cases i; fin_cases j
    refine (Category.comp_id _).trans ?_
    ext d σ
    rfl

/-- The tuple of a module over `R` has one module, and its algebra is `R`. -/
theorem tupleOf_moduleCategory (x : (moduleCategory R) _⦋0⦌) :
    (tupleOf ((moduleCategoryIncl R).app _ x)).alg = R ∧
      (tupleOf ((moduleCategoryIncl R).app _ x)).index.card = 1 := by
  have h := moduleCategoryIncl_comp R
  refine ⟨?_, ?_⟩
  · have h1 := congrArg (fun g : moduleCategory R ⟶ DGAlgebra k => g.app (op ⦋0⦌) x) h.1
    refine algebraVertex_injective ?_
    refine Eq.trans ?_ (h1.trans (const_app_zero _ _))
    exact (toAlgebra_tupleVertex _).symm.trans (congrArg ((moduleFamilyToAlgebra k).app _)
      (tupleVertex_tupleOf ((moduleCategoryIncl R).app _ x)))
  · exact congrArg (fun g : moduleCategory R ⟶ NFin.{u + 1} =>
      ((g.app (op ⦋0⦌) x : ComposableArrows FinPtd.{u + 1} 0).obj 0).card) h.2

/-- The modules over `R` are exactly the tuples with one position over `R`. -/
theorem moduleCategory_vertex_iff (X : SemifreeTuple k) :
    (∃ x, (moduleCategoryIncl R).app (op ⦋0⦌) x = tupleVertex X) ↔
      X.alg = R ∧ X.index.card = 1 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hx⟩
    have h := tupleOf_moduleCategory x
    rw [hx] at h
    exact h
  · rintro ⟨rfl, hc⟩
    exact ⟨⟨⟨tupleVertex X, (tupleVertex_mem X hc).1⟩, (tupleVertex_mem X hc).2⟩, rfl⟩

/-- A pair of modules is no object of the modules over `R`. -/
theorem pair_not_module (M : SemifreeModule R.1.obj) :
    ¬ ∃ x, (moduleCategoryIncl R).app (op ⦋0⦌) x =
      tupleVertex (⟨R, FinPtd.of 2, fun _ => M⟩ : SemifreeTuple k) := by
  rw [moduleCategory_vertex_iff]
  exact fun h => (show ¬ (2 : ℕ) = 1 by omega) h.2

/-- The unit object is the unit tuple, and the base change of the unit along the identity. -/
theorem unitObject_tuple (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) :
    (moduleCategoryIncl R).app (op ⦋0⦌) (unitObject R) = tupleVertex (unitTuple R) ∧
      (moduleFamily k).δ 0 (baseChangeEdge (𝟙 R.1) 1 fun _ => SemifreeModule.unit R.1.obj) =
        (moduleCategoryIncl R).app (op ⦋0⦌) (unitObject R) := by
  refine ⟨rfl, (baseChangeEdge_ends _ _ _).2.trans ?_⟩
  refine congrArg tupleVertex (congrArg (SemifreeTuple.mk R (FinPtd.of 1)) (funext fun _ => ?_))
  exact baseChange_unit _

/-- The base change of the unit object is the unit object. -/
theorem baseChangeEdge_unit (φ : R.1 ⟶ S.1) :
    (moduleFamily k).δ 0 (baseChangeEdge φ 1 fun _ => SemifreeModule.unit R.1.obj) =
      (moduleCategoryIncl S).app (op ⦋0⦌) (unitObject S) :=
  (baseChangeEdge_ends _ _ _).2.trans (congrArg tupleVertex
    (congrArg (SemifreeTuple.mk S (FinPtd.of 1)) (funext fun _ => baseChange_unit _)))

/-- A one-position tuple over the ground ring, as a module. -/
noncomputable def groundObject (M : SemifreeModule (groundAlgebra k).obj) :
    (moduleCategory (ground k)) _⦋0⦌ :=
  ⟨⟨tupleVertex (single (ground k) M), (tupleVertex_mem (single (ground k) M) rfl).1⟩,
    (tupleVertex_mem (single (ground k) M) rfl).2⟩

/-- Over the ground ring the unit is in the heart. -/
theorem unitObject_mem_heart : unitObject (ground k) ∈ heartObjects (ground k) := by
  intro a i hi x hx
  change PUnit.{u + 1} →₀ k at x
  have h0 : x = 0 := Finsupp.ext fun j =>
    eq_zero_of_mem_groundDeg k (n := i - 0) (by simpa using hi) (hx.1 j)
  subst h0
  exact zero_mem _

/-- Over the ground ring the differential of `c • e` is `c • de`. -/
theorem ground_extendD {ι : Type u} (δ : ι → (ι →₀ (groundAlgebra k).obj.carrier)) (i : ι)
    (c : (groundAlgebra k).obj.carrier) :
    SemifreeModule.extendD (groundAlgebra k).obj δ (Finsupp.single i c) = c • δ i := by
  have hc : c ∈ groundDeg k 0 := by simp [groundDeg]
  rw [SemifreeModule.extendD_single, Twist.twist_apply (n := 0) hc]
  simp

/-- A free generator in a degree other than zero is not in the heart, on either side. -/
theorem shift_not_mem_heart [Nontrivial k] {n : ℤ} (hn : n ≠ 0) :
    groundObject (SemifreeModule.free (groundAlgebra k).obj fun _ : PUnit.{u + 1} => n) ∉
      heartObjects (ground k) := by
  intro h
  let M := SemifreeModule.free (groundAlgebra k).obj fun _ : PUnit.{u + 1} => n
  have h' : M.toDGModule.HomologyVanishes n := h (0 : Fin 1) n hn
  have hx : (M.gen PUnit.unit).val ∈ M.toDGModule.cycles n :=
    ⟨(M.gen PUnit.unit).mem, (ground_extendD (fun _ : PUnit.{u + 1} => 0) PUnit.unit 1).trans
      (Finsupp.ext fun _ => mul_zero _)⟩
  obtain ⟨y, hy, e⟩ := h' hx
  have h0 : y = (0 : PUnit.{u + 1} →₀ k) := Finsupp.ext fun j =>
    eq_zero_of_mem_groundDeg k (n := n + 1 - n) (by omega) (hy j)
  have e' : (0 : PUnit.{u + 1} →₀ k) = Finsupp.single PUnit.unit 1 :=
    ((congrArg M.toDGModule.d h0).trans (map_zero M.toDGModule.d)).symm.trans e
  exact one_ne_zero (α := k)
    ((DFunLike.congr_fun e' PUnit.unit).trans Finsupp.single_eq_same).symm

/-- An acyclic module is in the heart, although it has generators in two degrees. -/
theorem disc_mem_heart : groundObject (disc (k := k)) ∈ heartObjects (ground k) := by
  intro a i hi x hx
  change ULift.{u} Bool →₀ (groundAlgebra k).obj.carrier at x
  have hf : x ⟨false⟩ = 0 :=
    eq_zero_of_mem_groundDeg k (n := i - 0) (by simpa using hi) (hx.1 ⟨false⟩)
  by_cases hi1 : i = 1
  · subst hi1
    let δ : ULift.{u} Bool → (ULift.{u} Bool →₀ (groundAlgebra k).obj.carrier) := fun b =>
      if b.down then Finsupp.single ⟨false⟩ 1 else 0
    have hd : Finsupp.single (⟨false⟩ : ULift.{u} Bool) (x ⟨true⟩) = 0 := by
      have hx' : x = Finsupp.single (⟨true⟩ : ULift.{u} Bool) (x ⟨true⟩) := Finsupp.ext fun j => by
        obtain ⟨_ | _⟩ := j
        · simpa using hf
        · simp
      refine Eq.trans ?_ ((congrArg (SemifreeModule.extendD _ δ) hx').symm.trans hx.2)
      rw [ground_extendD]
      simp [δ]
    have ht0 : x ⟨true⟩ = 0 :=
      Finsupp.single_eq_same.symm.trans (DFunLike.congr_fun hd ⟨false⟩)
    have h0 : x = 0 := Finsupp.ext fun j => by
      obtain ⟨_ | _⟩ := j
      exacts [hf, ht0]
    subst h0
    exact zero_mem _
  · have h0 : x = 0 := Finsupp.ext fun j => by
      obtain ⟨_ | _⟩ := j
      · exact hf
      · exact eq_zero_of_mem_groundDeg k (n := i - 1) (by omega) (hx.1 ⟨true⟩)
    subst h0
    exact zero_mem _

/-! ### The algebra as a module over itself -/

/-- The unit object is the algebra, with its own differential, as a module over itself. -/
theorem exists_iso_self (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) :
    ∃ M : SemifreeModule R.1.obj,
      (moduleCategoryIncl R).app _ (unitObject R) =
          tupleVertex (⟨R, FinPtd.of 1, fun _ => M⟩ : SemifreeTuple k) ∧
        Nonempty (M.toDGModule ≅ DGModule.self R.1.obj) := by
  let A := R.1.obj.carrier
  have hx : ∀ x : PUnit.{u + 1} →₀ A, Finsupp.single PUnit.unit (x PUnit.unit) = x := fun x =>
    Finsupp.ext fun _ => Finsupp.single_eq_same
  have hd : ∀ x : PUnit.{u + 1} →₀ A, SemifreeModule.extendD R.1.obj (fun _ => 0) x =
      Finsupp.single PUnit.unit (R.1.obj.d (x PUnit.unit)) := fun x => by
    conv_lhs => rw [← hx x]
    rw [SemifreeModule.extendD_single, smul_zero, add_zero]
  refine ⟨SemifreeModule.unit R.1.obj, rfl, ⟨
    { toLinearMap := (Finsupp.lapply PUnit.unit : (PUnit.{u + 1} →₀ A) →ₗ[A] A)
      map_mem := fun {n x} h => sub_zero n ▸ h PUnit.unit
      map_d := fun x => (DFunLike.congr_fun (hd x) PUnit.unit).trans Finsupp.single_eq_same },
    { toLinearMap := (Finsupp.lsingle PUnit.unit : A →ₗ[A] (PUnit.{u + 1} →₀ A))
      map_mem := fun {n x} h => (SemifreeModule.unit R.1.obj).single_mem h (add_zero n)
      map_d := fun x => ((hd _).trans (congrArg (fun y => Finsupp.single PUnit.unit (R.1.obj.d y))
        Finsupp.single_eq_same)).symm },
    DGModule.hom_ext hx, DGModule.hom_ext fun _ => Finsupp.single_eq_same⟩⟩

/-- The algebra is the unit of the tensor product of its modules. -/
theorem exists_isUnitObject_unitObject [Algebra ℚ k]
    (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) :
    ∃ h : IsSymmetricMonoidal (modProj (algebraVertex R)),
      SymmetricMonoidalInfinityCategory.IsUnitObject
        ⟨Mod (algebraVertex R), modProj (algebraVertex R), h⟩ (unitObject R) :=
  ⟨isSymmetricMonoidal_modProj R, isUnitObject_unitObject R _⟩

/-- The maps between two modules in the homotopy category are the chain maps, up to homotopy. -/
theorem exists_homHomology_equiv [Algebra ℚ k] (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) :
    ∃ e : ∀ P Q : SemifreeModule R.1.obj, DGModule.homHomology P.toDGModule Q.toDGModule 0 ≃
        ((SSet.hoObj (moduleObject R P) : SSet.hoFunctor.obj (moduleCategory R)) ⟶
          SSet.hoObj (moduleObject R Q)),
      (∀ P, e P P (DGModule.homId P.toDGModule) = 𝟙 _) ∧
        ∀ P Q N x y, e P N (DGModule.homComp (add_zero 0) y x) = e P Q x ≫ e Q N y :=
  ⟨fun _ _ => Equiv.ofBijective _ hoClass_bijective, fun _ => hoClass_homId,
    fun _ _ _ x y => hoClass_homComp y x⟩

/-- Maps out of the algebra in the homotopy category are, naturally, the homology of degree zero. -/
theorem exists_unitObject_hom_equiv [Algebra ℚ k]
    (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) :
    ∃ e : ∀ M : SemifreeModule R.1.obj,
        ((SSet.hoObj (unitObject R) : SSet.hoFunctor.obj (moduleCategory R)) ⟶
          SSet.hoObj (moduleObject R M)) ≃ M.toDGModule.homology 0,
      ∀ (M N : SemifreeModule R.1.obj) (f : M.toDGModule ⟶ N.toDGModule)
        (x : (SSet.hoObj (unitObject R) : SSet.hoFunctor.obj (moduleCategory R)) ⟶
          SSet.hoObj (moduleObject R M)),
        e N (x ≫ moduleClass f) = DGModule.homologyMapDegree f 0 (e M x) := by
  choose e he using fun M : SemifreeModule R.1.obj =>
    DGModule.exists_homHomology_unit_equiv M.toDGModule 0
  let E := fun M : SemifreeModule R.1.obj => Equiv.ofBijective _ (hoClass_bijective (R := R)
    (P := SemifreeModule.unit R.1.obj) (Q := M))
  have hE : ∀ M y, (E M).symm (hoClass y) = y := fun M => (E M).symm_apply_apply
  refine ⟨fun M => (E M).symm.trans (e M).toEquiv, fun M N f x => ?_⟩
  obtain ⟨y, rfl⟩ := (hoClass_bijective (R := R) (P := SemifreeModule.unit R.1.obj) (Q := M)).2 x
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective y
  have h := hoClass_homComp (R := R) (DGModule.homClass (DGModule.homCycleOfHom f))
    (DGModule.homClass c)
  refine (congrArg (fun z => e N ((E N).symm z)) h.symm).trans ?_
  rw [hE]
  refine Eq.trans ?_ (congrArg (fun z => DGModule.homologyMapDegree f 0 (e M z))
    (hE M (DGModule.homClass c)).symm)
  rw [he]
  exact he N _

/-- A closed map of degree `n` carries cycles and boundaries to cycles and boundaries. -/
theorem mem_cycles_and_boundaries {A : DGAlgCat.{u} k} {M N : DGModule A} {n : ℤ}
    (r : DGModule.homCycles M N n) {m l : ℤ} (h : m + n = l) :
    (∀ x ∈ M.cycles m, r.1 x ∈ N.cycles l) ∧ ∀ x ∈ M.boundaries m, r.1 x ∈ N.boundaries l := by
  have hd : ∀ x, N.d (r.1 x) = (n.negOnePow : ℤ) • r.1 (M.d x) := fun x =>
    sub_eq_zero.1 (DFunLike.congr_fun r.2.2 x)
  subst h
  refine ⟨fun x hx => ⟨r.2.1.1 hx.1, (hd x).trans ?_⟩, ?_⟩
  · rw [show M.d x = 0 from hx.2, map_zero, smul_zero]
  · rintro _ ⟨y, hy, rfl⟩
    refine ⟨(n.negOnePow : ℤ) • r.1 y, zsmul_mem ?_ _, ?_⟩
    · rw [add_right_comm]
      exact r.2.1.1 hy
    · rw [map_zsmul, hd, smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]

/-- The homology of a shift. -/
theorem nonempty_homology_shift (M : SemifreeModule R.1.obj) (n : ℤ) :
    Nonempty ((M.shift n).toDGModule.homology 0 ≃+ M.toDGModule.homology (-n)) := by
  obtain ⟨i, r, hri, hir⟩ := M.exists_shiftCycles n
  have hi := mem_cycles_and_boundaries i (zero_add (-n))
  have hr := mem_cycles_and_boundaries r (neg_add_cancel n)
  let e : (M.shift n).toDGModule.cycles 0 ≃+ M.toDGModule.cycles (-n) :=
    { toFun x := ⟨i.1 x.1, hi.1 _ x.2⟩
      invFun y := ⟨r.1 y.1, hr.1 _ y.2⟩
      left_inv x := Subtype.ext (hri _)
      right_inv y := Subtype.ext (hir _)
      map_add' _ _ := Subtype.ext (map_add i.1 _ _) }
  refine ⟨QuotientAddGroup.congr _ _ e (AddSubgroup.ext fun y => ⟨?_, fun hy => ?_⟩)⟩
  · rintro ⟨x, hx, rfl⟩
    exact hi.2 _ hx
  · exact ⟨e.symm y, hr.2 _ hy, e.apply_symm_apply y⟩

/-- The extensions of degree `n` of a module by the algebra are its homology of degree `-n`. -/
theorem nonempty_unitObject_ext [Algebra ℚ k] (M : SemifreeModule R.1.obj) (n : ℤ) :
    Nonempty (((SSet.hoObj (unitObject R) : SSet.hoFunctor.obj (moduleCategory R)) ⟶
      SSet.hoObj (moduleObject R (M.shift n))) ≃ M.toDGModule.homology (-n)) := by
  obtain ⟨e, -⟩ := exists_unitObject_hom_equiv R
  exact (nonempty_homology_shift M n).map fun h => (e (M.shift n)).trans h.toEquiv

/-- The endomorphisms of the algebra in the homotopy category are the homology of degree zero. -/
theorem nonempty_end_unitObject [Algebra ℚ k] (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) :
    Nonempty (CommDGAlgCat.zeroHomology R.1 ≃*
      End (SSet.hoObj (unitObject R) : SSet.hoFunctor.obj (moduleCategory R))) := by
  refine ⟨{ Equiv.ofBijective _ (bijective_scalarEnd_unitObject (R := R)) with
    map_mul' := fun r s => ?_ }⟩
  have h : ∀ t, scalarEnd t (SSet.hoObj (unitObject R) : SSet.hoFunctor.obj (moduleCategory R)) =
      hoClass (t • DGModule.homId (SemifreeModule.unit R.1.obj).toDGModule) := fun t =>
    scalarEnd_moduleObject (P := SemifreeModule.unit R.1.obj) t
  refine (h _).trans ?_
  rw [mul_smul, smul_eq_homComp r, hoClass_homComp]
  exact (congrArg₂ (· ≫ ·) (h s) (h r)).symm

/-- The algebra is compact: each map from it to a direct sum factors through finitely many of the
summands. -/
theorem exists_finite_factor {J : Type u} (X : J → SemifreeModule R.1.obj)
    (f : (SSet.hoObj (unitObject R) : SSet.hoFunctor.obj (moduleCategory R)) ⟶
      SSet.hoObj (moduleObject R (SemifreeModule.sigma X))) :
    ∃ (s : Finset J)
      (g : (SSet.hoObj (unitObject R) : SSet.hoFunctor.obj (moduleCategory R)) ⟶
        SSet.hoObj (moduleObject R (SemifreeModule.sigma fun j : s => X j))),
      g ≫ moduleClass (SemifreeModule.sigmaDesc _ fun j : s => SemifreeModule.sigmaIncl X j) =
        f := by
  obtain ⟨a, rfl⟩ := exists_moduleClass_eq (P := SemifreeModule.unit R.1.obj) f
  obtain ⟨s, p, hs⟩ := SemifreeModule.exists_sum_projection X
    (a.toLinearMap ((SemifreeModule.unit R.1.obj).gen PUnit.unit).val)
  refine ⟨s, moduleClass (a ≫ ∑ j : s, p j ≫ SemifreeModule.sigmaIncl (fun j : s => X j) j),
    (moduleClass_comp _ _).trans (congrArg moduleClass (SemifreeModule.hom_ext _ fun i => ?_))⟩
  rw [Category.assoc, Preadditive.sum_comp]
  simp only [Category.assoc, SemifreeModule.sigmaIncl_desc]
  rw [Finset.sum_coe_sort s fun j => p j ≫ SemifreeModule.sigmaIncl X j]
  exact hs

/-! ### Base change as a functor -/

/-- **Base change is a functor.**  The edges of all modules over `R` are the components of a natural
transformation over `φ`, from the inclusion to a functor whose value at `M` is `S ⊗_R M`. -/
theorem exists_baseChange_functor (φ : R.1 ⟶ S.1) :
    ∃ (F : moduleCategory R ⟶ moduleCategory S) (h : moduleCategory R ⊗ Δ[1] ⟶ moduleFamily k),
      h ≫ moduleFamilyToAlgebra k = snd _ Δ[1] ≫ SSet.yonedaEquiv.symm (algebraEdge φ).edge ∧
        SSet.ι₀ ≫ h = moduleCategoryIncl R ∧ SSet.ι₁ ≫ h = F ≫ moduleCategoryIncl S ∧
        ∀ M : SemifreeModule R.1.obj,
          F.app _ (moduleObject R M) = moduleObject S (M.baseChange φ.hom) ∧
            SSet.yonedaEquiv (lift (SSet.const (moduleObject R M)) (𝟙 Δ[1]) ≫ h) =
              baseChangeEdge φ 1 fun _ => M := by
  have hinv : ∀ M, (moduleNerveIso R).inv.app (op ⦋0⦌) (moduleObject R M) =
      CoherentNerve.vertexOf (C := (semifreeModules R).Obj) M := fun M =>
    (congrArg ((moduleNerveIso R).inv.app (op ⦋0⦌)) (toModuleCategory_vertexOf M).symm).trans
      ((moduleNerveIso R).hom_inv_id_app_apply _ _)
  refine ⟨(moduleNerveIso R).inv ≫ CoherentNerve.mapOfEnriched (moduleBaseChange φ) ≫
    (moduleNerveIso S).hom, (moduleNerveIso R).inv ▷ Δ[1] ≫ baseChangeHomotopy φ, ?_, ?_, ?_,
    fun M => ⟨?_, ?_⟩⟩
  · rw [Category.assoc, baseChangeHomotopy_comp_toAlgebra, whiskerRight_snd_assoc]
  · rw [SSet.ι₀_comp_assoc]
    exact (congrArg ((moduleNerveIso R).inv ≫ ·) (CoherentNerve.ι₀_comp_transformation _
      (isNatural_baseChangeHom φ))).trans ((Iso.inv_comp_eq _).2 (toModuleCategory_incl R).symm)
  · rw [SSet.ι₁_comp_assoc, Category.assoc, Category.assoc]
    exact congrArg ((moduleNerveIso R).inv ≫ ·) (CoherentNerve.ι₁_comp_transformation _
      (isNatural_baseChangeHom φ))
  · refine (congrArg (fun v => (toModuleCategory S).app _
      ((CoherentNerve.mapOfEnriched (moduleBaseChange φ)).app _ v)) (hinv M)).trans ?_
    exact (congrArg _ (CoherentNerve.eq_vertexOf_obj (C := (semifreeModules S).Obj) _)).trans
      (toModuleCategory_vertexOf _)
  · refine Eq.trans ?_ (CoherentNerve.transformation_app_edge _ (isNatural_baseChangeHom φ)
      (CoherentNerve.vertexOf (C := (semifreeModules R).Obj) M))
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_lift_const_id]
    refine congrArg (fun v => (baseChangeHomotopy φ).app (op ⦋1⦌) (v, SSet.stdSimplex.objMk₁ 1)) ?_
    exact (SSet.σ_naturality_apply (moduleNerveIso R).inv 0 _).trans
      (congrArg ((SimplicialNerve (semifreeModules R).Obj).σ 0) (hinv M))

/-- Base changes along two maps and along their composite bound a triangle. -/
theorem exists_baseChange_triangle {T : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (φ : R.1 ⟶ S.1) (ψ : S.1 ⟶ T.1) (M : SemifreeModule R.1.obj) :
    ∃ t : (moduleFamily k) _⦋2⦌,
      (moduleFamily k).δ 2 t = baseChangeEdge φ 1 (fun _ => M) ∧
        (moduleFamily k).δ 0 t = baseChangeEdge ψ 1 (fun _ => M.baseChange φ.hom) ∧
          (moduleFamily k).δ 1 t = baseChangeEdge (φ ≫ ψ) 1 fun _ => M := by
  have key : ∀ (N : SemifreeModule T.1.obj) (_ : M.baseChange (φ ≫ ψ).hom = N)
      (u : (⟨R, M⟩ : SemifreePair k) ⟶ ⟨T, N⟩), DGModuleOver.Hom.algHom u = (φ ≫ ψ).hom →
      (∀ (i : M.basis) (j : N.basis), HEq i j →
        DGModuleOver.Hom.apply u (M.gen i).val = (N.gen j).val) →
      SemifreePair.edge u = baseChangeEdge (φ ≫ ψ) 1 fun _ => M := by
    rintro _ rfl u hu hi
    refine (congrArg SemifreePair.edge (DGModuleOver.hom_ext_gen hu fun i => ?_)).trans
      (SemifreePair.edge_toBaseChange (φ ≫ ψ) M)
    exact (hi i i HEq.rfl).trans (M.toBaseChange_gen (φ ≫ ψ).hom i).symm
  have hM : M.baseChange (φ ≫ ψ).hom = (M.baseChange φ.hom).baseChange ψ.hom := by
    unfold SemifreeModule.baseChange
    congr
    funext i
    exact Finsupp.ext fun _ => rfl
  let f := SemifreePair.toBaseChange φ M
  let g := SemifreePair.toBaseChange ψ (M.baseChange φ.hom)
  refine ⟨(SemifreePair.toFamily k).app (op ⦋2⦌) (ComposableArrows.mk₂ f g),
    (SSet.δ_naturality_apply (SemifreePair.toFamily k) 2 _).symm.trans ((congrArg _
      (nerve.δ₂_mk₂_eq f g)).trans (SemifreePair.edge_toBaseChange φ M)),
    (SSet.δ_naturality_apply (SemifreePair.toFamily k) 0 _).symm.trans ((congrArg _
      (nerve.δ₀_mk₂_eq f g)).trans (SemifreePair.edge_toBaseChange ψ _)),
    (SSet.δ_naturality_apply (SemifreePair.toFamily k) 1 _).symm.trans ((congrArg _
      (nerve.δ₁_mk₂_eq f g)).trans (key _ hM (f ≫ g) rfl fun i j hij => ?_))⟩
  obtain rfl : i = j := eq_of_heq hij
  exact (congrArg ((M.baseChange φ.hom).toBaseChange ψ.hom) (M.toBaseChange_gen φ.hom i)).trans
    ((M.baseChange φ.hom).toBaseChange_gen ψ.hom i)

/-- Over a `ℚ`-algebra the edge to the base change is coCartesian: the base change is universal
among the tuples over `S` with a map over `φ` from the given one. -/
theorem isCoCartesianEdge_baseChange [Algebra ℚ k] (φ : R.1 ⟶ S.1) (n : ℕ)
    (M : Fin n → SemifreeModule R.1.obj) :
    IsCoCartesianEdge (moduleFamilyToAlgebra k) (baseChangeEdge φ n M) :=
  isCoCartesianEdge_baseChangeEdge φ n M

/-! ### Restriction of scalars -/

/-- The simplex of the interval degenerate at a vertex is constant. -/
theorem const_eq_yoneda_σ {X : SSet.{u + 1}} (v : X _⦋0⦌) :
    (SSet.const v : Δ[1] ⟶ X) = SSet.yonedaEquiv.symm (X.σ 0 v) := by
  refine SSet.yonedaEquiv.injective ?_
  rw [Equiv.apply_symm_apply]
  exact congrArg (fun f => X.map f v) (Subsingleton.elim _ _)

/-- The identity is restriction of scalars along the identity. -/
theorem isRestrictionOfScalars_id (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) :
    IsRestrictionOfScalars (𝟙 R.1) (𝟙 (moduleCategory R)) := by
  refine ⟨fst _ _ ≫ moduleCategoryIncl R, ?_, ?_, ?_, ?_, fun x => ?_⟩
  · rw [Category.assoc, (moduleCategoryIncl_comp R).1, algebraEdge_id, ← const_eq_yoneda_σ]
    simp
  · rw [Category.assoc, (moduleCategoryIncl_comp R).2]
    simp
  · rfl
  · rfl
  · have h : IsQuasiIsoEdge ((moduleFamily k).σ 0 ((moduleCategoryIncl R).app _ x)) :=
      Eq.mp (congrArg IsQuasiIsoEdge ((homEdge_id _).trans
          (congrArg _ (tupleVertex_tupleOf ((moduleCategoryIncl R).app _ x)))))
        (isQuasiIsoEdge_id (tupleOf ((moduleCategoryIncl R).app _ x)))
    convert h using 1
    rw [lift_fst_assoc, SSet.const_comp, const_eq_yoneda_σ, Equiv.apply_symm_apply]

/-- Restriction of scalars gives, at each module, a quasi-isomorphism over the map of algebras
from the restricted module to the module. -/
theorem exists_edge {φ : R.1 ⟶ S.1} {G : moduleCategory S ⟶ moduleCategory R}
    (hG : IsRestrictionOfScalars φ G) (x : (moduleCategory S) _⦋0⦌) :
    ∃ e : (moduleFamily k) _⦋1⦌, IsQuasiIsoEdge e ∧
      (moduleFamily k).δ 1 e = (moduleCategoryIncl R).app _ (G.app _ x) ∧
      (moduleFamily k).δ 0 e = (moduleCategoryIncl S).app _ x ∧
      (moduleFamilyToAlgebra k).app _ e = (algebraEdge φ).edge ∧
      (moduleFamilyToNFin k).app _ e = (NFin.{u + 1}).σ 0 (NFin.pt 1) := by
  obtain ⟨h, hA, hN, h0, h1, hq⟩ := hG
  refine ⟨_, hq x, ?_, ?_, ?_, ?_⟩
  · refine Eq.trans ?_ (congrArg (fun g : moduleCategory S ⟶ moduleFamily k => g.app _ x) h0)
    refine (SSet.δ_naturality_apply (lift (SSet.const x) (𝟙 Δ[1]) ≫ h) 1 _).symm.trans ?_
    refine congrArg (h.app _) (Prod.ext ?_ ?_)
    · exact const_app_zero (X := Δ[1]) x _
    · ext i
      fin_cases i
      rfl
  · refine Eq.trans ?_ (congrArg (fun g : moduleCategory S ⟶ moduleFamily k => g.app _ x) h1)
    refine (SSet.δ_naturality_apply (lift (SSet.const x) (𝟙 Δ[1]) ≫ h) 0 _).symm.trans ?_
    refine congrArg (h.app _) (Prod.ext ?_ ?_)
    · exact const_app_zero (X := Δ[1]) x _
    · ext i
      fin_cases i
      rfl
  · refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
    rw [Category.assoc, hA, lift_snd_assoc, Category.id_comp, Equiv.apply_symm_apply]
  · refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
    rw [Category.assoc, hN, SSet.comp_const, const_eq_yoneda_σ, Equiv.apply_symm_apply]

/-- A functor constant at a module without generators is not restriction of scalars. -/
theorem not_isRestrictionOfScalars_const [Nontrivial k] :
    ¬ IsRestrictionOfScalars (𝟙 (groundAlgebra k))
      (SSet.const (groundObject (empty (ground k))) :
        moduleCategory (ground k) ⟶ moduleCategory (ground k)) := by
  intro hG
  obtain ⟨e, hq, hs, ht, -, -⟩ := exists_edge hG (unitObject (ground k))
  obtain ⟨f, hf⟩ := exists_homEdge e
  rw [← hf] at hq
  obtain ⟨y, hy, hy'⟩ := unit_gen_not_boundary (k := k)
  have hs' : tupleOf ((moduleFamily k).δ 1 e) = single (ground k) (empty _) :=
    congrArg tupleOf (hs.trans (congrArg _ (const_app_zero _ _)))
  have ht' : tupleOf ((moduleFamily k).δ 0 e) =
      single (ground k) (SemifreeModule.unit _) := congrArg tupleOf ht
  have key : ∀ {X Y : (moduleTuples k).Obj} (g : X ⟶ Y), X = single (ground k) (empty _) →
      Y = single (ground k) (SemifreeModule.unit _) → IsQuasiIsoEdge (homEdge g) → False := by
    intro X Y g hX hY hg
    subst hX hY
    rw [isQuasiIsoEdge_homEdge_iff] at hg
    obtain ⟨⟨r, hr, -⟩, hg⟩ := hg
    have h0 := congrFun hr (0 : Fin 1)
    cases hc : (g.1.app (op ⦋0⦌)).indexHom (0 : Fin 1) with
    | none => simp [CategoryStruct.comp, CategoryStruct.id, hc] at h0
    | some j =>
      obtain rfl : j = (0 : Fin 1) := Fin.fin_one_eq_zero j
      obtain ⟨x, hx, e⟩ := (hg (0 : Fin 1) (0 : Fin 1) hc 0).1 y hy
      obtain rfl : x = (0 : PEmpty.{u + 1} →₀
          ((tensorForms (groundAlgebra k)).obj (op ⦋0⦌)).obj.carrier) :=
        Finsupp.ext fun i => i.elim
      refine hy' ?_
      have hz := MultilinearMap.map_zsmul ((g.1.app (op ⦋0⦌)).maps (0 : Fin 1))
        (Koszul.mem_fibre.2 hc) (fun b => DGModule.zeroHomog _) 0 _ hx.1
      rw [zero_smul] at hz
      have hz' : ((g.1.app (op ⦋0⦌)).maps (0 : Fin 1)).single (0 : Fin 1) 0 _ hx.1 = 0 := by
        refine Eq.trans ?_ hz
        refine congrArg ((g.1.app (op ⦋0⦌)).maps (0 : Fin 1)).toFun (congrArg
          (DGModule.slot _ (0 : Fin 1)) (DGModule.Homog.ext rfl ?_))
        exact (zero_zsmul _).symm
      rw [hz'] at e
      exact (congrArg (· ∈ ((SemifreeTuple.level (single (ground k) (SemifreeModule.unit _))
        (op ⦋0⦌)).obj (0 : Fin 1)).boundaries 0) ((neg_sub _ _).trans (sub_zero y))).mp (neg_mem e)
  exact key f hs' ht' hq

/-- Over a `ℚ`-algebra the scalars can be restricted along every map. -/
theorem exists_isRestrictionOfScalars [Algebra ℚ k] (φ : R.1 ⟶ S.1) :
    ∃ G : moduleCategory S ⟶ moduleCategory R, IsRestrictionOfScalars φ G := by
  obtain ⟨-, -, G, -, -, -, hG, -⟩ := exists_transport_restriction φ
  exact ⟨G, hG⟩

/-- It is unique: two restrictions of scalars along the same map are naturally equivalent. -/
theorem areNaturallyEquivalent_of_isRestrictionOfScalars [Algebra ℚ k] {φ : R.1 ⟶ S.1}
    {G G' : moduleCategory S ⟶ moduleCategory R} (hG : IsRestrictionOfScalars φ G)
    (hG' : IsRestrictionOfScalars φ G') : AreNaturallyEquivalent G G' :=
  hG.areNaturallyEquivalent hG'

/-- Restriction of scalars along `φ` is right adjoint to the base change along `φ`. -/
theorem exists_adjunction_baseChange [Algebra ℚ k] (φ : R.1 ⟶ S.1) :
    ∃ (F : (Mod (algebraVertex R) : SSet.{u + 1}) ⟶ Mod (algebraVertex S))
      (F₁ : moduleCategory R ⟶ moduleCategory S) (G : moduleCategory S ⟶ moduleCategory R),
      IsAssociatedFunctor (moduleFamilyToAlgebra k) (algebraEdge φ) F ∧
        F₁ ≫ (underlying (modProj (algebraVertex S))).ι =
          (underlying (modProj (algebraVertex R))).ι ≫ F ∧
        IsRestrictionOfScalars φ G ∧
        ∃ (hR : SSet.Quasicategory (moduleCategory R)) (hS : SSet.Quasicategory (moduleCategory S)),
          Nonempty (InfinityCat.Adjunction (C := ⟨moduleCategory R, hR⟩)
            (D := ⟨moduleCategory S, hS⟩) (InducedCategory.homMk F₁)
              (InducedCategory.homMk G)) := by
  obtain ⟨F, F₁, G, hF, -, hF₁, hG, h⟩ := exists_transport_restriction φ
  exact ⟨F, F₁, G, hF, hF₁, hG, h⟩

/-- The value of a restriction of scalars along `φ` at a semifree module `N` is a semifree module
with a quasi-isomorphism to `N`, with the scalars restricted along `φ`. -/
theorem exists_quasiIso {φ : R.1 ⟶ S.1} {G : moduleCategory S ⟶ moduleCategory R}
    (hG : IsRestrictionOfScalars φ G) (N : SemifreeModule S.1.obj) :
    ∃ (M : SemifreeModule R.1.obj) (g : M.toDGModule ⟶ N.toDGModule.restrictScalars φ.hom),
      G.app _ (moduleObject S N) = moduleObject R M ∧ DGModule.quasiIsomorphisms R.1.obj g := by
  obtain ⟨e, hq, hs, ht, hA, hN⟩ := exists_edge hG (moduleObject S N)
  obtain ⟨M, hM⟩ := exists_eq_moduleObject (G.app _ (moduleObject S N))
  have he : e ∈ (InfinityCat.fibre (moduleFamilyToNFin k) (NFin.pt.{u + 1} 1)).obj (op ⦋1⦌) := by
    refine (mem_ofSimplex_vertex_iff (NFin.pt.{u + 1} 1) _).2 ?_
    exact hN
  obtain ⟨X, Y, f, rfl⟩ : ∃ (X Y : SemifreePair k) (f : X ⟶ Y), SemifreePair.edge f = e :=
    SemifreePair.exists_edge_eq ⟨e, he⟩
  have hX := (SemifreePair.tupleOf_δ_one_edge f).symm.trans (congrArg tupleOf (hs.trans
    (congrArg _ hM)))
  have hY := (SemifreePair.tupleOf_δ_zero_edge f).symm.trans (congrArg tupleOf ht)
  obtain ⟨A, P⟩ := X
  obtain ⟨B, Q⟩ := Y
  obtain rfl : A = R := congrArg SemifreeTuple.alg hX
  obtain rfl : B = S := congrArg SemifreeTuple.alg hY
  obtain rfl : P = M := by
    injection hX with _ _ h
    exact congrFun h 0
  obtain rfl : Q = N := by
    injection hY with _ _ h
    exact congrFun h 0
  obtain rfl : SemifreePair.algMap f = φ :=
    algebraEdge_injective ((SemifreePair.moduleFamilyToAlgebra_edge f).symm.trans hA)
  exact ⟨P, DGModuleOver.Hom.map f, hM, (SemifreePair.isQuasiIsoEdge_edge_iff f).1 hq⟩

/-- The functions on the line act on a combination of generators through the coefficients. -/
theorem line_extendD {ι : Type u} (δ : ι → (ι →₀ MvPolynomial (Fin 1) k)) (i : ι)
    (c : MvPolynomial (Fin 1) k) :
    SemifreeModule.extendD (polynomialDGAlgebra k 1).1.obj δ (Finsupp.single i c) = c • δ i := by
  rw [SemifreeModule.extendD_single,
    Twist.twist_apply (n := 0) (CommDGAlgCat.mem_degreeZeroDeg_zero c)]
  simp

variable (k) in
/-- The origin of the line, resolved by functions: the differential of a generator of degree one is
the coordinate times a generator of degree zero. -/
noncomputable def origin : SemifreeModule (polynomialDGAlgebra k 1).1.obj where
  basis := ULift.{u} Bool
  degree b := if b.down then 1 else 0
  rank b := if b.down then 1 else 0
  differential b := if b.down then Finsupp.single ⟨false⟩ (MvPolynomial.X 0) else 0
  differential_mem i j := by
    obtain ⟨_ | _⟩ := i <;> obtain ⟨_ | _⟩ := j <;>
      simp [CommDGAlgCat.degreeZeroDeg]
  rank_lt i j := by
    obtain ⟨_ | _⟩ := i <;> obtain ⟨_ | _⟩ := j <;> simp
  differential_sq i := by
    obtain ⟨_ | _⟩ := i
    · exact map_zero _
    · exact (line_extendD _ _ _).trans (smul_zero _)

/-- The differential of the resolution of the origin multiplies by the coordinate. -/
theorem origin_d (z : ULift.{u} Bool →₀ MvPolynomial (Fin 1) k) :
    SemifreeModule.extendD (polynomialDGAlgebra k 1).1.obj (origin k).differential z =
      (Finsupp.single ⟨false⟩ (z ⟨true⟩ * MvPolynomial.X 0) :
        ULift.{u} Bool →₀ MvPolynomial (Fin 1) k) := by
  induction z using Finsupp.induction_linear with
  | zero =>
    refine (map_zero _).trans ?_
    rw [Finsupp.zero_apply, zero_mul, Finsupp.single_zero]
    rfl
  | add x y hx hy =>
    refine (map_add _ x y).trans ((congrArg₂ _ hx hy).trans ?_)
    rw [Finsupp.add_apply, add_mul, Finsupp.single_add]
    rfl
  | single i c =>
    refine (line_extendD _ i c).trans ?_
    obtain ⟨_ | _⟩ := i <;> simp [origin]

/-- The point `c` of the line. -/
noncomputable def linePoint (c : k) : (polynomialDGAlgebra k 1).1 ⟶ (ground k).1 :=
  CommDGAlgCat.ofZeroCyclesHom (MvPolynomial.aeval fun _ => algebraMap k _ c)

/-- The restriction of the origin to the point `c`. -/
noncomputable def originAt (c : k) : SemifreeModule (ground k).1.obj :=
  (origin k).baseChange (linePoint c).hom

/-- The differential of the restriction to the point `c` multiplies by `c`. -/
theorem originAt_d (c : k) (z : ULift.{u} Bool →₀ k) :
    SemifreeModule.extendD (groundAlgebra k).obj (originAt c).differential z =
      (Finsupp.single ⟨false⟩ (z ⟨true⟩ * c) : ULift.{u} Bool →₀ k) := by
  have hc : (linePoint c).hom.toAlgHom (MvPolynomial.X 0) = c :=
    congrArg Subtype.val (MvPolynomial.aeval_X _ _)
  induction z using Finsupp.induction_linear with
  | zero =>
    refine (map_zero _).trans ?_
    rw [Finsupp.zero_apply, zero_mul, Finsupp.single_zero]
    rfl
  | add x y hx hy =>
    refine (map_add _ x y).trans ((congrArg₂ _ hx hy).trans ?_)
    rw [Finsupp.add_apply, add_mul, Finsupp.single_add]
    rfl
  | single i a =>
    refine (ground_extendD _ i a).trans ?_
    obtain ⟨_ | _⟩ := i
    · refine (congrArg (a • ·) (Finsupp.mapRange_zero (hf := map_zero _))).trans
        (Finsupp.ext fun j => (mul_zero a).trans ?_)
      simp
    · refine (congrArg (a • ·) ((Finsupp.mapRange_single (hf := map_zero _)).trans
        (congrArg _ hc))).trans ((Finsupp.smul_single _ _ _).trans ?_)
      rw [Finsupp.single_eq_same]
      rfl

/-- **The heart** is the category of all modules over the homology of `R` in degree zero. -/
theorem exists_isEquivalence_heart [Algebra ℚ k] (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) :
    ∃ H : (fullSubcomplex (moduleCategory R) (heartObjects R) : SSet.{u + 1}) ⟶
      nerve (ModuleCat.{u} (CommDGAlgCat.zeroHomology R.1)), IsEquivalence H :=
  DerivedGeometry.exists_isEquivalence_heart R

/-- The origin has homology in degree zero alone. -/
theorem origin_mem_heart :
    moduleObject (polynomialDGAlgebra k 1) (origin k) ∈ heartObjects (polynomialDGAlgebra k 1) := by
  intro a i hi x hx
  change ULift.{u} Bool →₀ MvPolynomial (Fin 1) k at x
  have hf : x ⟨false⟩ = 0 := CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg (k := k) (n := i - 0)
    (by simpa using hi) (hx.1 ⟨false⟩)
  have ht : x ⟨true⟩ = 0 := MvPolynomial.isRegular_X.right ((Finsupp.single_eq_same.symm.trans
    (DFunLike.congr_fun ((origin_d x).symm.trans hx.2) ⟨false⟩)).trans (zero_mul _).symm)
  have h0 : x = 0 := Finsupp.ext fun j => by
    obtain ⟨_ | _⟩ := j
    exacts [hf, ht]
  subst h0
  exact zero_mem _

/-- The restriction of the origin to the point `c` has homology in degree zero alone exactly when
`c` is no zero divisor. -/
theorem originAt_mem_heart_iff (c : k) :
    moduleObject (ground k) (originAt c) ∈ heartObjects (ground k) ↔
      ∀ a : k, a * c = 0 → a = 0 := by
  refine ⟨fun h a ha => ?_, fun h a i hi x hx => ?_⟩
  · have h1 : (originAt c).toDGModule.HomologyVanishes 1 := h (0 : Fin 1) 1 one_ne_zero
    let x : ULift.{u} Bool →₀ k := Finsupp.single ⟨true⟩ a
    have hx : x ∈ (originAt c).toDGModule.cycles 1 :=
      ⟨(originAt c).single_mem (show a ∈ groundDeg k 0 by simp [groundDeg]) rfl,
        (originAt_d c x).trans (by rw [Finsupp.single_eq_same, ha, Finsupp.single_zero]; rfl)⟩
    obtain ⟨y, -, hy⟩ := h1 hx
    have e : x = Finsupp.single ⟨false⟩ ((show ULift.{u} Bool →₀ k from y) ⟨true⟩ * c) :=
      hy.symm.trans (originAt_d c y)
    exact Finsupp.single_eq_same.symm.trans ((DFunLike.congr_fun e ⟨true⟩).trans
      (Finsupp.single_eq_of_ne (by simp)))
  · change ULift.{u} Bool →₀ k at x
    have hf : x ⟨false⟩ = 0 :=
      eq_zero_of_mem_groundDeg k (n := i - 0) (by simpa using hi) (hx.1 ⟨false⟩)
    have ht : x ⟨true⟩ = 0 := h _ (Finsupp.single_eq_same.symm.trans
      (DFunLike.congr_fun ((originAt_d c x).symm.trans hx.2) ⟨false⟩))
    have h0 : x = 0 := Finsupp.ext fun j => by
      obtain ⟨_ | _⟩ := j
      exacts [hf, ht]
    subst h0
    exact zero_mem _

/-- A cycle of degree zero that kills the homology of a module kills, through the map of algebras,
that of every module to whose restriction it is quasi-isomorphic. -/
theorem smul_mem_boundaries_of_quasiIso {A B : DGAlgCat.{u} k} {φ : A ⟶ B} {M : DGModule A}
    {N : DGModule B} {g : M ⟶ N.restrictScalars φ} (hg : DGModule.quasiIsomorphisms A g)
    {a : A.carrier} (ha : a ∈ A.deg 0) (hda : A.d a = 0) {n : ℤ}
    (h : ∀ x ∈ M.cycles n, a • x ∈ M.boundaries n) {y : N.carrier} (hy : y ∈ N.cycles n) :
    φ.toAlgHom a • y ∈ N.boundaries n := by
  obtain ⟨x, hx, hxy⟩ := (hg n).1 y hy
  obtain ⟨z, hz, hxy⟩ : ∃ z ∈ N.deg (n + 1),
      N.d z = (show N.carrier from g.toLinearMap x) - y := hxy
  obtain ⟨w, hw, hwx⟩ : ∃ w ∈ N.deg (n + 1), N.d w =
      φ.toAlgHom a • (show N.carrier from g.toLinearMap x) :=
    (g.toLinearMap.map_smul a x) ▸ DGModule.map_mem_boundaries g (h x hx)
  refine ⟨w - φ.toAlgHom a • z, sub_mem hw (by simpa using N.smul_mem (φ.map_mem ha) hz), ?_⟩
  rw [map_sub, hwx, N.d_smul z (φ.map_mem ha), ← φ.map_d, hda, map_zero, zero_smul, zero_add,
    Int.negOnePow_zero, Units.val_one, one_smul, hxy, smul_sub, sub_sub_cancel]

/-- The value at the origin of the coefficient of the generator of degree zero. -/
noncomputable def originValue (z : ULift.{u} Bool →₀ MvPolynomial (Fin 1) k) : k :=
  MvPolynomial.constantCoeff (z ⟨false⟩)

/-- The value vanishes on boundaries. -/
theorem originValue_boundary {z : ULift.{u} Bool →₀ MvPolynomial (Fin 1) k} {n : ℤ}
    (hz : z ∈ (origin k).toDGModule.boundaries n) : originValue z = 0 := by
  obtain ⟨w, -, hw⟩ := hz
  rw [← (show _ = z from (origin_d w).symm.trans hw), originValue, Finsupp.single_eq_same, map_mul,
    MvPolynomial.constantCoeff_X, mul_zero]

/-- The coordinate makes every cycle of degree zero a boundary. -/
theorem X_smul_mem_boundaries {z : ULift.{u} Bool →₀ MvPolynomial (Fin 1) k}
    (hz : z ∈ (origin k).toDGModule.deg 0) :
    ((MvPolynomial.X 0 : MvPolynomial (Fin 1) k) • z) ∈ (origin k).toDGModule.boundaries 0 := by
  have ht : z ⟨true⟩ = 0 :=
    CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg (k := k) (n := 0 - 1) (by decide) (hz ⟨true⟩)
  refine ⟨(Finsupp.single ⟨true⟩ (z ⟨false⟩) : ULift.{u} Bool →₀ MvPolynomial (Fin 1) k),
    (origin k).single_mem (CommDGAlgCat.mem_degreeZeroDeg_zero _) rfl, (origin_d _).trans ?_⟩
  rw [Finsupp.single_eq_same, mul_comm]
  refine Finsupp.ext fun i => ?_
  obtain ⟨_ | _⟩ := i
  · rw [Finsupp.single_eq_same]
    rfl
  · refine (Finsupp.single_eq_of_ne (by simp)).trans ?_
    exact ((congrArg (MvPolynomial.X 0 * ·) ht).trans (mul_zero _)).symm

/-- The identity does not restrict the scalars along a translation of the line. -/
theorem not_isRestrictionOfScalars_translation [Nontrivial k] :
    ¬ IsRestrictionOfScalars (R := polynomialDGAlgebra k 1) (S := polynomialDGAlgebra k 1)
      (CommDGAlgCat.ofAlgebraMap (MvPolynomial.aeval fun i => MvPolynomial.X i + 1))
      (𝟙 (moduleCategory (polynomialDGAlgebra k 1))) := by
  intro hG
  obtain ⟨M, g, hM, hg⟩ := exists_quasiIso hG (origin k)
  obtain rfl : origin k = M := by
    have h : (⟨polynomialDGAlgebra k 1, FinPtd.of 1, fun _ => origin k⟩ : SemifreeTuple k) =
        ⟨polynomialDGAlgebra k 1, FinPtd.of 1, fun _ => M⟩ :=
      congrArg (fun x => tupleOf ((moduleCategoryIncl _).app (op ⦋0⦌) x)) hM
    injection h with _ _ h
    exact congrFun h 0
  let e₀ : ULift.{u} Bool →₀ MvPolynomial (Fin 1) k := Finsupp.single ⟨false⟩ 1
  have he₀ : e₀ ∈ (origin k).toDGModule.cycles 0 :=
    ⟨(origin k).single_mem (CommDGAlgCat.mem_degreeZeroDeg_zero _) rfl, (origin_d e₀).trans (by
      rw [Finsupp.single_eq_of_ne (by simp), zero_mul, Finsupp.single_zero]; rfl)⟩
  have h := smul_mem_boundaries_of_quasiIso hg
    (CommDGAlgCat.mem_degreeZeroDeg_zero (MvPolynomial.X 0)) rfl
    (fun x hx => X_smul_mem_boundaries hx.1) he₀
  have h0 := originValue_boundary h
  change MvPolynomial.constantCoeff ((MvPolynomial.aeval (fun i => MvPolynomial.X i + 1)
    (MvPolynomial.X 0 : MvPolynomial (Fin 1) k) : MvPolynomial (Fin 1) k) * e₀ ⟨false⟩) = 0 at h0
  rw [Finsupp.single_eq_same, MvPolynomial.aeval_X, mul_one, map_add, MvPolynomial.constantCoeff_X,
    map_one, zero_add] at h0
  exact one_ne_zero h0

end DerivedGeometry.ModuleObjectsSanity
