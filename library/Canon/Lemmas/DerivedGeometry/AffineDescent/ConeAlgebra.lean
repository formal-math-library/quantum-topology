import Canon.Lemmas.DerivedGeometry.AffineStack.UnitDiagram
import Canon.Lemmas.DerivedGeometry.AnimatedDG.MapsToPoints
import Canon.Lemmas.DerivedGeometry.Cells.Semifree
import Canon.Lemmas.DerivedGeometry.DG.FamilyAlgebra
import Canon.Lemmas.DerivedGeometry.FlatDescent.ConeModule
import Canon.Lemmas.InfinityCat.AbelianCones.ConeDiagram
import Canon.Lemmas.InfinityCat.AbelianCones.VertexValue
import Canon.Lemmas.InfinityCat.InitialObjectChains

/-!
# The algebra of cones into a diagram of semifree algebras

The cones into the elements of a coherent diagram of semifree algebras form commutative dg
algebras at each degree: as maps of algebras commute with all the relations of cones, products of
cones are cones.  A semifree resolution of the connective algebra of cones gives an extension of
the diagram to an initial object, whose chains from the apex act through the members of cones.

## Main definitions and results

* `DerivedGeometry.unitDiagram.IsConeFamily`, with `isConeFamily_iff`;
* `DerivedGeometry.unitDiagram.coneAlgebra`, `apexAlgebra`, `apexMap`;
* `DerivedGeometry.unitDiagram.exists_apexExtension`: the extended diagram.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory InfinityCat CoherentNerve

namespace DerivedGeometry.unitDiagram

variable {k : Type u} [CommRing k] {Q : Type (u + 1)} [Category.{u + 1} Q]
  (c : nerve Q ⟶ DGAlgebra k) {P : Type u} [Category.{u} P] (w : P ⥤ Q)

/-- The indices of cones over one point. -/
abbrev PointConeIndex : Type u :=
  ModuleDiagram.ConeIndex (⊤ : (nerve P).Subcomplex) (SSet.stdSimplex.obj ⦋0⦌ : SSet.{u})

/-- The algebra at an index. -/
noncomputable abbrev coneLevel (i : PointConeIndex (P := P)) : CommDGAlgCat.{u} k :=
  level c w ((i.σ.1 : ComposableArrows P i.n).obj i.j.down) i.d

/-- The family of elements of one degree at all indices with the relations of cones. -/
structure IsConeFamily (m : ℤ) (z : ∀ i, (coneLevel c w i).obj.carrier) : Prop where
  /-- The elements have the degree. -/
  mem : ∀ i, z i ∈ (coneLevel c w i).obj.deg m
  /-- They commute with the operators. -/
  cone_map : ∀ (i : PointConeIndex (P := P)) {d' : SimplexCategoryᵒᵖ} (θ : i.d ⟶ d'),
    z ⟨i.n, i.σ, i.j, d', (SSet.stdSimplex.obj ⦋0⦌ : SSet.{u}).map θ i.b,
        (Chains _ _).map θ i.s⟩ =
      ((tensorForms (algebra c w ((i.σ.1 : ComposableArrows P i.n).obj i.j.down)).1).map
        θ).hom.toAlgHom (z i)
  /-- They are natural in the chain. -/
  cone_comap : ∀ {m' n : ℕ} (f : ⦋m'⦌ ⟶ ⦋n⦌) (σ : (⊤ : (nerve P).Subcomplex).obj (op ⦋n⦌))
    (j : Level.{u} m') (d : SimplexCategoryᵒᵖ) (b : (SSet.stdSimplex.obj ⦋0⦌ : SSet.{u}).obj d)
    (s : (Chains (CoherentNerve.apex m') (aboveApex m' j)).obj d),
    z ⟨n, σ, levelMap f j, d, b, Chains.push (coneMap f) s⟩ =
      z ⟨m', ((⊤ : (nerve P).Subcomplex) : SSet.{u}).map f.op σ, j, d, b, s⟩
  /-- They commute with composition. -/
  cone_comp : ∀ {n : ℕ} (σ : (⊤ : (nerve P).Subcomplex).obj (op ⦋n⦌)) (i j : Level.{u} n)
    (d : SimplexCategoryᵒᵖ) (b : (SSet.stdSimplex.obj ⦋0⦌ : SSet.{u}).obj d)
    (s : (Chains (CoherentNerve.apex n) (aboveApex n i)).obj d) (t : (Chains i j).obj d),
    z ⟨n, σ, j, d, b, Chains.comp s (Chains.push (aboveApex n) t)⟩ =
      ((unitDiagram c w).levelMor σ.1 i j d t).algHom.hom.toAlgHom (z ⟨n, σ, i, d, b, s⟩)

/-- The values of a cone form a cone family. -/
theorem isConeFamily_coefficient {m : ℤ}
    (h : ((unitDiagram c w).elements m).cones (⊤ : (nerve P).Subcomplex)
      (SSet.stdSimplex.obj ⦋0⦌ : SSet.{u})) :
    IsConeFamily c w m fun i => coefficient i.d (h.1 i.n i.σ i.j i.d i.b i.s) where
  mem _ := coefficient_mem _
  cone_map i d' θ := congrArg (coefficient d') (AbDiagram.cones.val_map h i.σ i.j θ i.b i.s)
  cone_comap f σ j d b s := congrArg (coefficient d) (AbDiagram.cones.val_comap h f σ j b s)
  cone_comp σ i j d b s t := (congrArg (coefficient d)
    (AbDiagram.cones.val_comp h σ i j b s t)).trans (coefficient_act σ.1 i j t _)

/-- A family is a cone family exactly when it is the family of values of a cone. -/
theorem isConeFamily_iff {m : ℤ} {z : ∀ i, (coneLevel c w i).obj.carrier} :
    IsConeFamily c w m z ↔ ∃ h : ((unitDiagram c w).elements m).cones
      (⊤ : (nerve P).Subcomplex) (SSet.stdSimplex.obj ⦋0⦌ : SSet.{u}),
        ∀ i : PointConeIndex (P := P), coefficient i.d (h.1 i.n i.σ i.j i.d i.b i.s) = z i := by
  refine ⟨fun hz => ?_, fun ⟨h, hh⟩ => funext hh ▸ isConeFamily_coefficient c w h⟩
  choose a ha using fun q => exists_coefficient_eq (hz.mem q)
  refine ⟨⟨fun n σ j d b s => a ⟨n, σ, j, d, b, s⟩, fun n σ j d d' θ b s => ?_,
    fun l n f σ j d b s => ?_, fun n σ i j d b s t => ?_⟩, fun i => ha i⟩
  · exact coefficient_injective ((ha _).trans ((hz.cone_map ⟨n, σ, j, d, b, s⟩ θ).trans
      ((congrArg _ (ha _).symm).trans (coefficient_map θ (a ⟨n, σ, j, d, b, s⟩)).symm)))
  · exact coefficient_injective
      ((ha _).trans ((hz.cone_comap f σ j d b s).trans (ha _).symm))
  · exact coefficient_injective ((ha _).trans ((hz.cone_comp σ i j d b s t).trans
      ((congrArg _ (ha _).symm).trans (coefficient_act σ.1 i j t _).symm)))

namespace IsConeFamily

variable {c w} {m n : ℤ} {z z' : ∀ i, (coneLevel c w i).obj.carrier}

/-- The sum of cone families. -/
theorem add (h : IsConeFamily c w m z) (h' : IsConeFamily c w m z') :
    IsConeFamily c w m (z + z') where
  mem i := add_mem (h.mem i) (h'.mem i)
  cone_map i _ θ := (congrArg₂ (· + ·) (h.cone_map i θ) (h'.cone_map i θ)).trans
    (map_add _ _ _).symm
  cone_comap f σ j d b s :=
    congrArg₂ (· + ·) (h.cone_comap f σ j d b s) (h'.cone_comap f σ j d b s)
  cone_comp σ i j d b s t := (congrArg₂ (· + ·) (h.cone_comp σ i j d b s t)
    (h'.cone_comp σ i j d b s t)).trans (map_add _ _ _).symm

variable (c w m) in
/-- The zero cone family. -/
theorem zero : IsConeFamily c w m 0 where
  mem _ := zero_mem _
  cone_map _ _ _ := (map_zero _).symm
  cone_comap _ _ _ _ _ _ := rfl
  cone_comp _ _ _ _ _ _ _ := (map_zero _).symm

/-- A multiple of a cone family. -/
theorem smul (a : k) (h : IsConeFamily c w m z) : IsConeFamily c w m (a • z) where
  mem i := Submodule.smul_mem _ a (h.mem i)
  cone_map i _ θ := (congrArg (a • ·) (h.cone_map i θ)).trans (map_smul _ a _).symm
  cone_comap f σ j d b s := congrArg (a • ·) (h.cone_comap f σ j d b s)
  cone_comp σ i j d b s t :=
    (congrArg (a • ·) (h.cone_comp σ i j d b s t)).trans (map_smul _ a _).symm

variable (c w) in
/-- The unit cone family. -/
theorem one : IsConeFamily c w 0 1 where
  mem _ := SetLike.GradedOne.one_mem
  cone_map _ _ _ := (map_one _).symm
  cone_comap _ _ _ _ _ _ := rfl
  cone_comp _ _ _ _ _ _ _ := (map_one _).symm

/-- The product of cone families. -/
theorem mul (h : IsConeFamily c w m z) (h' : IsConeFamily c w n z') :
    IsConeFamily c w (m + n) (z * z') where
  mem i := SetLike.GradedMul.mul_mem (h.mem i) (h'.mem i)
  cone_map i _ θ := (congrArg₂ (· * ·) (h.cone_map i θ) (h'.cone_map i θ)).trans
    (map_mul _ _ _).symm
  cone_comap f σ j d b s :=
    congrArg₂ (· * ·) (h.cone_comap f σ j d b s) (h'.cone_comap f σ j d b s)
  cone_comp σ i j d b s t := (congrArg₂ (· * ·) (h.cone_comp σ i j d b s t)
    (h'.cone_comp σ i j d b s t)).trans (map_mul _ _ _).symm

/-- The differential of a cone family. -/
theorem diff (h : IsConeFamily c w m z) :
    IsConeFamily c w (m - 1) fun i => (coneLevel c w i).obj.d (z i) where
  mem i := (coneLevel c w i).obj.d_mem (h.mem i)
  cone_map i _ θ := (congrArg _ (h.cone_map i θ)).trans (DGAlgCat.Hom.map_d _ _).symm
  cone_comap {_ n} f σ j d b s := congrArg
    (fun v => (level c w ((σ.1 : ComposableArrows P n).obj (levelMap f j).down) d).obj.d v)
    (h.cone_comap f σ j d b s)
  cone_comp σ i j d b s t :=
    (congrArg _ (h.cone_comp σ i j d b s t)).trans (DGAlgCat.Hom.map_d _ _).symm

end IsConeFamily

/-- The families of values of cones, as modules of families. -/
noncomputable def coneDegrees : CommDGAlgCat.FamilyDegrees (coneLevel c w) where
  deg m :=
    { carrier := {z | ∃ h : ((unitDiagram c w).elements m).cones
        (⊤ : (nerve P).Subcomplex) (SSet.stdSimplex.obj ⦋0⦌ : SSet.{u}),
          ∀ i : PointConeIndex (P := P), coefficient i.d (h.1 i.n i.σ i.j i.d i.b i.s) = z i}
      add_mem' := fun h h' => (isConeFamily_iff c w).1
        (((isConeFamily_iff c w).2 h).add ((isConeFamily_iff c w).2 h'))
      zero_mem' := (isConeFamily_iff c w).1 (IsConeFamily.zero c w m)
      smul_mem' := fun a _ h => (isConeFamily_iff c w).1 (((isConeFamily_iff c w).2 h).smul a) }
  mem h := ((isConeFamily_iff c w).2 h).mem
  one_mem := (isConeFamily_iff c w).1 (IsConeFamily.one c w)
  mul_mem h h' := (isConeFamily_iff c w).1
    (((isConeFamily_iff c w).2 h).mul ((isConeFamily_iff c w).2 h'))
  d_mem h := (isConeFamily_iff c w).1 ((isConeFamily_iff c w).2 h).diff

/-- The connective algebra of cones. -/
noncomputable abbrev coneAlgebra : CommDGAlgCat.{u} k :=
  (coneDegrees c w).connective.toCommDGAlg

/-- A relation of cone families holds for all elements of the algebra of cones. -/
theorem apply_eq_of_isConeFamily (y : (coneAlgebra c w).obj.carrier) (i i' : PointConeIndex (P := P))
    (φ : (coneLevel c w i).obj.carrier →ₗ[k] (coneLevel c w i').obj.carrier)
    (h : ∀ (m : ℤ) (z : ∀ i, (coneLevel c w i).obj.carrier), IsConeFamily c w m z →
      z i' = φ (z i)) :
    y.1 i' = φ (y.1 i) := by
  obtain ⟨y, hy⟩ := y
  change y ∈ ⨆ m, (coneDegrees c w).connective.deg m at hy
  refine Submodule.iSup_induction _ (motive := fun y => y i' = φ (y i)) hy
    (fun m z hz => h m z ((isConeFamily_iff c w).2 hz.1)) (map_zero φ).symm fun z z' hz hz' => ?_
  exact (congrArg₂ (· + ·) hz hz').trans (map_add φ _ _).symm

variable [Algebra ℚ k]

/-- The algebra at the apex: a semifree resolution of the algebra of cones. -/
noncomputable def apexAlgebra : (semifreeAlgebras k).Obj :=
  ⟨semifreeResolution (coneAlgebra c w), isSemifree_semifreeResolution _⟩

/-- Its map to the algebra at an index. -/
noncomputable def apexMap (i : PointConeIndex (P := P)) :
    (apexAlgebra c w).1 ⟶ coneLevel c w i :=
  resolutionProj (coneAlgebra c w) ≫ (coneDegrees c w).connective.eval i

/-- The maps commute with the operators. -/
theorem apexMap_map (i : PointConeIndex (P := P)) {d' : SimplexCategoryᵒᵖ} (θ : i.d ⟶ d') :
    apexMap c w ⟨i.n, i.σ, i.j, d', (SSet.stdSimplex.obj ⦋0⦌ : SSet.{u}).map θ i.b,
        (Chains _ _).map θ i.s⟩ =
      apexMap c w i ≫
        (tensorForms (algebra c w ((i.σ.1 : ComposableArrows P i.n).obj i.j.down)).1).map θ :=
  InducedCategory.Hom.ext (DGAlgCat.Hom.ext (AlgHom.ext fun x =>
    apply_eq_of_isConeFamily c w ((resolutionProj (coneAlgebra c w)).hom.toAlgHom x) i
      ⟨i.n, i.σ, i.j, d', (SSet.stdSimplex.obj ⦋0⦌ : SSet.{u}).map θ i.b,
        (Chains _ _).map θ i.s⟩
      ((tensorForms (algebra c w ((i.σ.1 : ComposableArrows P i.n).obj i.j.down)).1).map
        θ).hom.toAlgHom.toLinearMap fun _ _ hz => hz.cone_map i θ))

/-- The maps are natural in the chain. -/
theorem apexMap_comap {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (σ : (⊤ : (nerve P).Subcomplex).obj (op ⦋n⦌))
    (j : Level.{u} m) (d : SimplexCategoryᵒᵖ) (b : (SSet.stdSimplex.obj ⦋0⦌ : SSet.{u}).obj d)
    (s : (Chains (CoherentNerve.apex m) (aboveApex m j)).obj d) :
    apexMap c w ⟨n, σ, levelMap f j, d, b, Chains.push (coneMap f) s⟩ =
      apexMap c w ⟨m, ((⊤ : (nerve P).Subcomplex) : SSet.{u}).map f.op σ, j, d, b, s⟩ :=
  InducedCategory.Hom.ext (DGAlgCat.Hom.ext (AlgHom.ext fun x =>
    apply_eq_of_isConeFamily c w ((resolutionProj (coneAlgebra c w)).hom.toAlgHom x)
      ⟨m, ((⊤ : (nerve P).Subcomplex) : SSet.{u}).map f.op σ, j, d, b, s⟩
      ⟨n, σ, levelMap f j, d, b, Chains.push (coneMap f) s⟩ LinearMap.id
      fun _ _ hz => hz.cone_comap f σ j d b s))

/-- The maps commute with composition. -/
theorem apexMap_comp {n : ℕ} (σ : (⊤ : (nerve P).Subcomplex).obj (op ⦋n⦌)) (i j : Level.{u} n)
    (d : SimplexCategoryᵒᵖ) (b : (SSet.stdSimplex.obj ⦋0⦌ : SSet.{u}).obj d)
    (s : (Chains (CoherentNerve.apex n) (aboveApex n i)).obj d) (t : (Chains i j).obj d) :
    apexMap c w ⟨n, σ, j, d, b, Chains.comp s (Chains.push (aboveApex n) t)⟩ =
      apexMap c w ⟨n, σ, i, d, b, s⟩ ≫ ((unitDiagram c w).levelMor σ.1 i j d t).algHom :=
  InducedCategory.Hom.ext (DGAlgCat.Hom.ext (AlgHom.ext fun x =>
    apply_eq_of_isConeFamily c w ((resolutionProj (coneAlgebra c w)).hom.toAlgHom x)
      ⟨n, σ, i, d, b, s⟩ ⟨n, σ, j, d, b, Chains.comp s (Chains.push (aboveApex n) t)⟩
      ((unitDiagram c w).levelMor σ.1 i j d t).algHom.hom.toAlgHom.toLinearMap
      fun _ _ hz => hz.cone_comp σ i j d b s t))

/-- The coherent diagram of algebras along a chain. -/
noncomputable def chainDiagram {n : ℕ} (σ : ComposableArrows P n) :
    Diagram (C := (semifreeAlgebras k).Obj) fun i : Level.{u} n => algebra c w (σ.obj i.down) :=
  Diagram.ofFunctor (C := (semifreeAlgebras k).Obj)
    (show EnrichedFunctor SSet.{u} (SimplicialThickening (Level.{u} n)) (semifreeAlgebras k).Obj
      from c.app (op ⦋n⦌) (σ ⋙ w)) (fun i => obj_app_comp σ i)

/-- The algebras at the vertices of the cone on a chain. -/
noncomputable def coneObj {n : ℕ} (σ : ComposableArrows P n) (a : Level.{u} (n + 1)) :
    (semifreeAlgebras k).Obj :=
  Fin.cases (motive := fun _ => (semifreeAlgebras k).Obj) (apexAlgebra c w)
    (fun j => algebra c w (σ.obj j)) a.down

/-- The simplex of maps out of the apex of a chain of paths. -/
noncomputable def apexSimplex {n : ℕ} (σ : ComposableArrows P n) (j : Level.{u} n)
    (d : SimplexCategoryᵒᵖ) (s : (Chains (CoherentNerve.apex n) (aboveApex n j)).obj d) :
    (sHom (apexAlgebra c w) (algebra c w (σ.obj j.down))).obj d :=
  (mapsUnderFormsEquiv (apexAlgebra c w).1 (algebra c w (σ.obj j.down)).1 d).symm
    (apexMap c w ⟨n, ⟨σ, trivial⟩, j, d, pointSimplex d, s⟩)

/-- The cone on a chain, as a coherent diagram. -/
theorem exists_coneChainDiagram {n : ℕ} (σ : ComposableArrows P n) :
    ∃ F : Diagram (coneObj c w σ),
      (∀ (i j : Level.{u} n) (d : SimplexCategoryᵒᵖ) (t : (Chains i j).obj d),
        F.app (aboveApex n i) (aboveApex n j) d (Chains.push (aboveApex n) t) =
          (chainDiagram c w σ).app i j d t) ∧
      ∀ (j : Level.{u} n) (d : SimplexCategoryᵒᵖ)
        (s : (Chains (CoherentNerve.apex n) (aboveApex n j)).obj d),
        F.app (CoherentNerve.apex n) (aboveApex n j) d s = apexSimplex c w σ j d s :=
  exists_coneDiagram (obj := coneObj c w σ) (chainDiagram c w σ)
    (fun j d s => apexSimplex c w σ j d s)
    (fun j {d d'} θ s => (mapsUnderFormsEquiv _ _ d').injective <| by
      refine ((Equiv.apply_symm_apply _ _).trans ?_).trans
        ((mapsUnderFormsEquiv_map θ _).trans (congrArg (· ≫ _) (Equiv.apply_symm_apply _ _))).symm
      rw [← eq_pointSimplex ((SSet.stdSimplex.obj ⦋0⦌ : SSet.{u}).map θ (pointSimplex d))]
      exact apexMap_map c w ⟨n, ⟨σ, trivial⟩, j, d, pointSimplex d, s⟩ θ)
    fun i j d s t => (mapsUnderFormsEquiv _ _ d).injective <| by
      refine ((Equiv.apply_symm_apply _ _).trans ?_).trans
        ((mapsUnderFormsEquiv_sComp (apexSimplex c w σ i d s) (arrow σ i j t)).trans
          (congrArg₂ (fun a b => a ≫ b) (Equiv.apply_symm_apply _ _) (arrow_app σ i j d t))).symm
      exact apexMap_comp c w ⟨σ, trivial⟩ i j d (pointSimplex d) s t

/-- The cone on a chain, as a simplex. -/
noncomputable def apexCone {n : ℕ} (σ : ComposableArrows P n) :
    (DGAlgebra k).obj (op ⦋n + 1⦌) :=
  (exists_coneChainDiagram c w σ).choose.toFunctor

/-- The cone restricts to the simplex of the chain. -/
theorem map_δ_apexCone {n : ℕ} (σ : ComposableArrows P n) :
    (DGAlgebra k).map (SimplexCategory.δ 0).op (apexCone c w σ) = c.app (op ⦋n⦌) (σ ⋙ w) := by
  refine enrichedFunctor_ext_of_sigma fun i j d t => ?_
  obtain ⟨i⟩ := i
  obtain ⟨j⟩ := j
  refine Eq.trans ?_ (mk_sCast (obj_app_comp (c := c) σ i) (obj_app_comp (c := c) σ j)
    (((show EnrichedFunctor SSet.{u} (SimplicialThickening (Level.{u} n)) (semifreeAlgebras k).Obj
      from c.app (op ⦋n⦌) (σ ⋙ w)).map ⟨i⟩ ⟨j⟩).app d t))
  exact congrArg (fun v => (⟨_, _, v⟩ : Σ A B : (semifreeAlgebras k).Obj, (sHom A B).obj d))
    ((exists_coneChainDiagram c w σ).choose_spec.1 i j d t)

/-- The cones are natural in the chain. -/
theorem map_apexCone {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (σ : ComposableArrows P n) :
    (DGAlgebra k).map (coneSimplexMap f).op (apexCone c w σ) =
      apexCone c w (σ.whiskerLeft (SimplexCategory.toCat.map f).toFunctor) := by
  refine coneDiagram_functor_ext rfl ?_ fun j d s => ?_
  · have hf : SimplexCategory.δ 0 ≫ coneSimplexMap f = f ≫ SimplexCategory.δ 0 :=
      SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => rfl))
    show (DGAlgebra k).map (SimplexCategory.δ (n := m) 0).op
        ((DGAlgebra k).map (coneSimplexMap f).op (apexCone c w σ)) =
      (DGAlgebra k).map (SimplexCategory.δ (n := m) 0).op (apexCone c w _)
    rw [← Functor.map_comp_apply, ← op_comp, hf, op_comp, Functor.map_comp_apply]
    exact ((congrArg ((DGAlgebra k).map f.op) (map_δ_apexCone c w σ)).trans
      (NatTrans.naturality_apply c f.op (σ ⋙ w : ComposableArrows Q n)).symm).trans
        (map_δ_apexCone c w _).symm
  · have h₁ := (exists_coneChainDiagram c w σ).choose_spec.2 (levelMap f j) d
      (Chains.push (coneMap f) s)
    have h₂ := (exists_coneChainDiagram c w
      (σ.whiskerLeft (SimplexCategory.toCat.map f).toFunctor)).choose_spec.2 j d s
    refine (congrArg (fun v => (⟨_, _, v⟩ : Σ A B : (semifreeAlgebras k).Obj,
      (sHom A B).obj d)) h₁).trans (Eq.trans ?_ (congrArg (fun v =>
        (⟨_, _, v⟩ : Σ A B : (semifreeAlgebras k).Obj, (sHom A B).obj d)) h₂).symm)
    exact congrArg (fun v => (⟨apexAlgebra c w, algebra c w (σ.obj (levelMap f j).down),
        (mapsUnderFormsEquiv _ _ d).symm v⟩ :
          Σ A B : (semifreeAlgebras k).Obj, (sHom A B).obj d))
      (apexMap_comap c w f ⟨σ, trivial⟩ j d (pointSimplex d) s)

/-- The apex of every cone is the algebra at the apex. -/
theorem map_const_apexCone {n : ℕ} (σ : ComposableArrows P n) :
    (DGAlgebra k).map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op (apexCone c w σ) =
      algebraVertex (apexAlgebra c w) := by
  refine enrichedFunctor_ext_of_sigma fun i j d s => ?_
  obtain ⟨⟨i⟩⟩ := i
  obtain ⟨⟨j⟩⟩ := j
  obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
  obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
  obtain rfl := Chains.eq_id s
  exact (congrArg (fun v => (⟨_, _, v⟩ : Σ A B : (semifreeAlgebras k).Obj, (sHom A B).obj d))
    ((congrArg ((exists_coneChainDiagram c w σ).choose.app (CoherentNerve.apex n)
      (CoherentNerve.apex n) d) (Chains.eq_id _)).trans
        ((exists_coneChainDiagram c w σ).choose.app_id (CoherentNerve.apex n) d))).trans
    (congrArg (fun v => (⟨_, _, v⟩ : Σ A B : (semifreeAlgebras k).Obj, (sHom A B).obj d))
      (map_app_chainsId (show EnrichedFunctor SSet.{u} (SimplicialThickening (Level.{u} 0))
        (semifreeAlgebras k).Obj from algebraVertex (apexAlgebra c w)) ⟨0⟩ d)).symm

/-- **The extension of the diagram to an initial object.** -/
theorem exists_apexExtension :
    ∃ S : ∀ {n : ℕ}, ComposableArrows (WithInitial P) n → (DGAlgebra k).obj (op ⦋n⦌),
      (∀ {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (x : ComposableArrows (WithInitial P) n),
        (DGAlgebra k).map f.op (S x) =
          S (x.whiskerLeft (SimplexCategory.toCat.map f).toFunctor)) ∧
      (∀ {n : ℕ} (σ : ComposableArrows P n), S (apexChain σ) = apexCone c w σ) ∧
      S (ComposableArrows.mk₀ .star) = algebraVertex (apexAlgebra c w) :=
  exists_extend_apexChain (fun σ => apexCone c w σ) (fun f σ => map_apexCone c w f σ)
    fun σ => map_const_apexCone c w σ

end DerivedGeometry.unitDiagram
