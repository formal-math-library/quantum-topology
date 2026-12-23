import Canon.Lemmas.DerivedGeometry.DG.UnitSection
import Canon.Lemmas.DerivedGeometry.FlatDescent.ModuleDiagram

/-!
# The elements of a coherent diagram of semifree algebras

A coherent diagram of semifree algebras is one of modules, each algebra being a module over
itself.  The elements of the latter of one degree are those of the algebras with forms as
coefficients: the chains of paths act by the maps of algebras and the differential is that of the
algebras.

## Main definitions and results

* `DerivedGeometry.unitDiagram`: the diagram of modules.
* `DerivedGeometry.unitDiagram.coefficient`, with `coefficient_act`, `coefficient_map` and
  `coefficient_differential`.
-/

universe u

open CategoryTheory Opposite Simplicial InfinityCat CoherentNerve SimplicialCategory

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {R : Type (u + 1)} [Category.{u + 1} R]
  (c : nerve R ⟶ DGAlgebra k) {P : Type u} [Category.{u} P] (w : P ⥤ R)

/-- A coherent diagram of semifree algebras, as modules over themselves. -/
noncomputable def unitDiagram : ModuleDiagram k P where
  simplex {n} x := (unitSection k).app (op ⦋n⦌) (c.app (op ⦋n⦌) (x ⋙ w))
  simplex_comap {m n} f x := by
    have h₁ := NatTrans.naturality_apply (c ≫ unitSection k) f.op
      (x ⋙ w : ComposableArrows R n)
    have h₂ : (nerve R).map f.op (x ⋙ w) =
        x.whiskerLeft (SimplexCategory.toCat.map f).toFunctor ⋙ w := rfl
    rw [h₂] at h₁
    exact h₁.symm
  toNFin_simplex {n} x := by
    generalize c.app (op ⦋n⦌) (x ⋙ w) = y
    refine Eq.trans ?_ ((ConcreteCategory.congr_hom
      (NatTrans.congr_app (unitSection_toNFin k) (op ⦋n⦌)) y).trans ?_)
    · rfl
    · rfl

namespace unitDiagram

/-- The algebra at an object. -/
noncomputable abbrev algebra (p : P) : {A : CommDGAlgCat.{u} k // IsSemifree A} :=
  ((unitDiagram c w).tuple p).alg

/-- The algebra at an object and a level of forms. -/
noncomputable abbrev level (p : P) (d : SimplexCategoryᵒᵖ) : CommDGAlgCat.{u} k :=
  (tensorForms (algebra c w p).1).obj d

variable {c w} {n : ℕ} (σ : ComposableArrows P n) (i j : Level.{u} n) (d : SimplexCategoryᵒᵖ)

/-- The simplices of maps of unit tuples commute with transport. -/
theorem sCast_unitFunctor {A A' B B' : (semifreeAlgebras k).Obj} (hA : A' = A) (hB : B' = B)
    (hA' : (unitFunctor k).obj A' = (unitFunctor k).obj A)
    (hB' : (unitFunctor k).obj B' = (unitFunctor k).obj B) (v : (sHom A' B').obj d) :
    sCast hA' hB' (((unitFunctor k).map A' B').app d v) =
      ((unitFunctor k).map A B).app d (sCast hA hB v) := by
  subst hA hB
  rfl

/-- The object at a level of a simplex of the diagram is the algebra at its object. -/
theorem obj_app_comp :
    (show EnrichedFunctor SSet.{u} (SimplicialThickening (Level.{u} n)) (semifreeAlgebras k).Obj from
      c.app (op ⦋n⦌) (σ ⋙ w)).obj ⟨i⟩ = algebra c w (σ.obj i.down) :=
  congrArg SemifreeTuple.alg ((unitDiagram c w).obj_functorOf σ i)

variable {d} in
/-- The simplex of maps of algebras of a chain of paths. -/
noncomputable def arrow (s : (Chains i j).obj d) :
    (sHom (C := (semifreeAlgebras k).Obj) (algebra c w (σ.obj i.down))
      (algebra c w (σ.obj j.down))).obj d :=
  sCast (obj_app_comp σ i) (obj_app_comp σ j)
    (((show EnrichedFunctor SSet.{u} (SimplicialThickening (Level.{u} n)) (semifreeAlgebras k).Obj
      from c.app (op ⦋n⦌) (σ ⋙ w)).map ⟨i⟩ ⟨j⟩).app d s)

/-- A chain of paths acts by its simplex of maps of algebras. -/
theorem arrow_app (s : (Chains i j).obj d) :
    (arrow σ i j s : (sHom (C := (semifreeAlgebras k).Obj) (algebra c w (σ.obj i.down))
      (algebra c w (σ.obj j.down))).obj d).1.app d (𝟙 d) =
        ((unitDiagram c w).levelMor σ i j d s).algHom :=
  (congrArg (fun v : ((unitDiagram c w).tuple (σ.obj i.down)).level d ⟶
      ((unitDiagram c w).tuple (σ.obj j.down)).level d => v.algHom)
    (congrArg (fun v => v.1.app d (𝟙 d)) (sCast_unitFunctor d (obj_app_comp σ i) (obj_app_comp σ j)
      ((unitDiagram c w).obj_functorOf σ i) ((unitDiagram c w).obj_functorOf σ j)
      (((show EnrichedFunctor SSet.{u} (SimplicialThickening (Level.{u} n)) (semifreeAlgebras k).Obj
        from c.app (op ⦋n⦌) (σ ⋙ w)).map ⟨i⟩ ⟨j⟩).app d s)))).symm

/-- A chain of paths acts by a map of algebras. -/
theorem levelMor_eq (s : (Chains i j).obj d) :
    (unitDiagram c w).levelMor σ i j d s =
      unitLevelHom ((unitDiagram c w).levelMor σ i j d s).algHom := by
  let T : EnrichedFunctor SSet.{u} (SimplicialThickening (Level.{u} n))
    (semifreeAlgebras k).Obj := c.app (op ⦋n⦌) (σ ⋙ w)
  have hi : T.obj ⟨i⟩ = algebra c w (σ.obj i.down) :=
    congrArg SemifreeTuple.alg ((unitDiagram c w).obj_functorOf σ i)
  have hj : T.obj ⟨j⟩ = algebra c w (σ.obj j.down) :=
    congrArg SemifreeTuple.alg ((unitDiagram c w).obj_functorOf σ j)
  obtain ⟨φ, hφ⟩ : ∃ φ, (unitDiagram c w).levelMor σ i j d s = unitLevelHom φ :=
    ⟨((sCast hi hj ((T.map ⟨i⟩ ⟨j⟩).app d s)).1.app d (𝟙 d)),
      congrArg (fun v => v.1.app d (𝟙 d)) (sCast_unitFunctor d hi hj
        ((unitDiagram c w).obj_functorOf σ i) ((unitDiagram c w).obj_functorOf σ j)
        ((T.map ⟨i⟩ ⟨j⟩).app d s))⟩
  rw [hφ]
  rfl

variable {e e' : ℤ} {p : P}

/-- The coefficient of an element at the generator. -/
noncomputable def coefficient :
    (((unitDiagram c w).elements e).obj p).obj d →+ (level c w p d).obj.carrier where
  toFun v := (show PUnit.{u + 1} →₀ (level c w p d).obj.carrier from v.1) PUnit.unit
  map_zero' := rfl
  map_add' _ _ := rfl

variable {d}

/-- The coefficient has the degree of the element. -/
theorem coefficient_mem (v : (((unitDiagram c w).elements e).obj p).obj d) :
    coefficient d v ∈ (level c w p d).obj.deg e := by
  exact (congrArg (fun z => coefficient d v ∈ (level c w p d).obj.deg z) (sub_zero e)).mp
    (v.2 PUnit.unit)

/-- An element is known from its coefficient. -/
theorem coefficient_injective :
    Function.Injective (coefficient d :
      (((unitDiagram c w).elements e).obj p).obj d →+ (level c w p d).obj.carrier) :=
  fun _ _ h => Subtype.ext (Finsupp.ext fun _ => h)

/-- Every element of the algebra of one degree is a coefficient. -/
theorem exists_coefficient_eq {x : (level c w p d).obj.carrier}
    (hx : x ∈ (level c w p d).obj.deg e) :
    ∃ v : (((unitDiagram c w).elements e).obj p).obj d, coefficient d v = x :=
  ⟨⟨Finsupp.single (PUnit.unit : PUnit.{u + 1}) x, SemifreeModule.single_mem _ hx (add_zero e)⟩,
    Finsupp.single_eq_same⟩

/-- The simplicial operators act on coefficients by those of the algebra. -/
theorem coefficient_map {d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d')
    (v : (((unitDiagram c w).elements e).obj p).obj d) :
    coefficient d' ((((unitDiagram c w).elements e).obj p).map θ v) =
      ((tensorForms (algebra c w p).1).map θ).hom.toAlgHom (coefficient d v) :=
  rfl

/-- A chain of paths acts on coefficients by its map of algebras. -/
theorem coefficient_act (s : (Chains i j).obj d)
    (v : (((unitDiagram c w).elements e).obj (σ.obj i.down)).obj d) :
    coefficient d (((unitDiagram c w).elements e).act σ i j d s v) =
      ((unitDiagram c w).levelMor σ i j d s).algHom.hom.toAlgHom (coefficient d v) := by
  set G := (unitDiagram c w).levelMor σ i j d s with hG
  obtain ⟨φ, hφ⟩ : ∃ φ, G = unitLevelHom φ := ⟨_, levelMor_eq σ i j d s⟩
  have h₀ := (unitDiagram c w).fibre_levelMor σ i j d s
  rw [← hG] at h₀
  have h : Koszul.fibre (unitLevelHom φ).indexHom
      ((unitDiagram c w).position (σ.obj j.down)) =
        {(unitDiagram c w).position (σ.obj i.down)} := hφ ▸ h₀
  refine (congrArg (coefficient d) (DFunLike.congr_fun
    (ModuleTuple.onDegree_congr G h₀ e hφ h) v)).trans ?_
  let x := DGModule.slot (fun a => (⟨0, 0, zero_mem _⟩ :
    ((((unitDiagram c w).tuple (σ.obj i.down)).level d).obj a).Homog))
    ((unitDiagram c w).position _) ⟨e, v.1, v.2⟩
  have hx : x ((unitDiagram c w).position _) = ⟨e, v.1, v.2⟩ := Function.update_self ..
  change (show PUnit.{u + 1} →₀ (level c w (σ.obj j.down) d).obj.carrier from
    (ModuleTuple.onDegree (unitLevelHom φ) h e v).1) PUnit.unit = _
  rw [ModuleTuple.coe_onDegree (unitLevelHom φ) h e v x hx, hφ]
  exact congrArg (fun z => φ.hom.toAlgHom ((show PUnit.{u + 1} →₀ _ from z) PUnit.unit))
    (congrArg DGModule.Homog.val hx)

/-- The differential acts on coefficients by that of the algebra. -/
theorem coefficient_differential (h : e' + 1 = e)
    (v : (((unitDiagram c w).elements e).obj p).obj d) :
    coefficient d ((((unitDiagram c w).differential e e').app p).app d v) =
      (level c w p d).obj.d (coefficient d v) := by
  classical
  refine (congrArg (fun z => (show PUnit.{u + 1} →₀ (level c w p d).obj.carrier from z) PUnit.unit)
    (((unitDiagram c w).tuple p).degreeD_apply h v)).trans ?_
  have key : ∀ z : PUnit.{u + 1} →₀ (level c w p d).obj.carrier,
      SemifreeModule.extendD (level c w p d).obj
        (fun _ => (0 : PUnit.{u + 1} →₀ (level c w p d).obj.carrier)) z PUnit.unit =
          (level c w p d).obj.d (z PUnit.unit) := by
    intro z
    rw [Finsupp.unique_single z, SemifreeModule.extendD_single, smul_zero, add_zero,
      Finsupp.single_eq_same, Finsupp.single_eq_same]
  refine Eq.trans ?_ (key v.1)
  refine congrArg (fun δ => SemifreeModule.extendD (level c w p d).obj δ v.1 PUnit.unit) ?_
  exact funext fun _ => Finsupp.ext fun _ =>
    map_zero ((constIncl (algebra c w p).1).app d).hom.toAlgHom

variable (c w)

/-- The simplices of the diagram are those of the algebras as modules over themselves. -/
theorem simplex_eq {n : ℕ} (x : ComposableArrows P n) :
    (unitDiagram c w).simplex x = (unitSection k).app (op ⦋n⦌) (c.app (op ⦋n⦌) (x ⋙ w)) :=
  rfl

end unitDiagram

end DerivedGeometry
