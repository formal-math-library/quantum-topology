import Canon.Lemmas.DerivedGeometry.DGModule.FamilyModule
import Canon.Lemmas.DerivedGeometry.FlatDescent.ModuleDiagram

/-!
# The dg module of cones into a coherent diagram of modules

Let `D` be a coherent diagram of modules and let every index of a cone carry a map of algebras
out of `R`, compatibly with the operators, the chains and the composition.  Then the cones of
the elements of all degrees span a dg module over `R`, whose map at each index is semilinear.

## Main definitions and results

* `DerivedGeometry.ModuleDiagram.ConeIndex`, `DerivedGeometry.ModuleDiagram.ConeScalars`;
* `DerivedGeometry.ModuleDiagram.coneModule`, with `DerivedGeometry.ModuleDiagram.evalCone`;
* `DerivedGeometry.ModuleDiagram.mem_coneModule_deg_iff`: its elements of one degree are the cones.
-/

universe u

open CategoryTheory Opposite Simplicial CoherentNerve

namespace DerivedGeometry.ModuleDiagram

variable {k : Type u} [CommRing k]

section

variable {R S : DGAlgCat.{u} k} {m e : ℤ} {a : R.carrier}

/-- The product of a scalar and an element of one degree, along a map of algebras. -/
def scalarMul (φ : R ⟶ S) {N : DGModule S} (ha : a ∈ R.deg m) (x : N.deg e) : N.deg (m + e) :=
  ⟨φ.toAlgHom a • x.1, N.smul_mem (φ.map_mem ha) x.2⟩

/-- Restriction to another level commutes with products. -/
theorem scalarMul_restrict (X : SemifreeTuple k) (p : Fin X.index.card) {d d' : SimplexCategoryᵒᵖ}
    (θ : d ⟶ d') {φ : R ⟶ (X.level d).alg.obj} {φ' : R ⟶ (X.level d').alg.obj}
    (hφ : φ' = φ ≫ (X.levelMap θ).algHom.hom) (ha : a ∈ R.deg m)
    {x : (X.degreePart p e).obj d} {x' : (X.degreePart p e).obj d'}
    (hx : x' = (X.degreePart p e).map θ x) :
    scalarMul (N := (X.level d').obj p) φ' ha x' =
      (X.degreePart p (m + e)).map θ (scalarMul (N := (X.level d).obj p) φ ha x) := by
  subst hφ hx
  exact Subtype.ext (X.restrict_smul θ p _ _).symm

/-- Morphisms of tuples on the elements of one degree commute with products. -/
theorem scalarMul_onDegree {X Y : ModuleTuple.{u} k} {p : Fin X.index.card} {q : Fin Y.index.card}
    (G : X ⟶ Y) (h : Koszul.fibre G.indexHom q = {p}) {φ : R ⟶ X.alg.obj} {φ' : R ⟶ Y.alg.obj}
    (hφ : φ' = φ ≫ G.algHom.hom) (ha : a ∈ R.deg m) {x : (X.obj p).deg e} {x' : (Y.obj q).deg e}
    (hx : x' = ModuleTuple.onDegree G h e x) :
    scalarMul φ' ha x' = ModuleTuple.onDegree G h (m + e) (scalarMul φ ha x) := by
  subst hφ hx
  exact Subtype.ext (ModuleTuple.onDegree_smul G h e (φ.map_mem ha) x).symm

end

variable {P : Type u} [Category.{u} P] (D : ModuleDiagram k P)
  (A : (nerve P).Subcomplex) (B : SSet.{u})

/-- The indices of a cone. -/
structure ConeIndex where
  /-- The dimension of the chain. -/
  n : ℕ
  /-- The chain. -/
  σ : A.obj (op ⦋n⦌)
  /-- The vertex. -/
  j : Level.{u} n
  /-- The dimension of the parameter. -/
  d : SimplexCategoryᵒᵖ
  /-- The parameter. -/
  b : B.obj d
  /-- The chain of paths. -/
  s : (Chains (apex n) (aboveApex n j)).obj d

variable {A B}

/-- The tuple at an index. -/
noncomputable abbrev indexTuple (i : ConeIndex A B) : SemifreeTuple k :=
  D.tuple ((i.σ.1 : ComposableArrows P i.n).obj i.j.down)

/-- The module at an index. -/
noncomputable abbrev indexModule (i : ConeIndex A B) :
    DGModule ((D.indexTuple i).level i.d).alg.obj :=
  ((D.indexTuple i).level i.d).obj (D.position ((i.σ.1 : ComposableArrows P i.n).obj i.j.down))

section

variable {D} {R : DGAlgCat.{u} k}
  (φ : ∀ i : ConeIndex A B, R ⟶ ((D.indexTuple i).level i.d).alg.obj)

/-- Maps of algebras at the indices of cones commute with the operators. -/
def CommutesWithOperators : Prop :=
  ∀ (i : ConeIndex A B) {d' : SimplexCategoryᵒᵖ} (θ : i.d ⟶ d'),
    φ ⟨i.n, i.σ, i.j, d', B.map θ i.b, (Chains _ _).map θ i.s⟩ =
      φ i ≫ ((D.indexTuple i).levelMap θ).algHom.hom

/-- Maps of algebras at the indices of cones are natural in the chain. -/
def IsNaturalInChain : Prop :=
  ∀ {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (σ : A.obj (op ⦋n⦌)) (j : Level.{u} m)
    (d : SimplexCategoryᵒᵖ) (b : B.obj d) (s : (Chains (apex m) (aboveApex m j)).obj d),
    φ ⟨n, σ, levelMap f j, d, b, Chains.push (coneMap f) s⟩ =
      φ ⟨m, (A : SSet.{u}).map f.op σ, j, d, b, s⟩

/-- Maps of algebras at the indices of cones commute with composition. -/
def CommutesWithComposition : Prop :=
  ∀ {n : ℕ} (σ : A.obj (op ⦋n⦌)) (i j : Level.{u} n) (d : SimplexCategoryᵒᵖ)
    (b : B.obj d) (s : (Chains (apex n) (aboveApex n i)).obj d) (t : (Chains i j).obj d),
    φ ⟨n, σ, j, d, b, Chains.comp s (Chains.push (aboveApex n) t)⟩ =
      φ ⟨n, σ, i, d, b, s⟩ ≫ (D.levelMor σ.1 i j d t).algHom.hom

end

variable (A B)

/-- Maps out of one algebra to the algebras at the indices of cones, compatible as cones are. -/
structure ConeScalars (R : DGAlgCat.{u} k) where
  /-- The maps. -/
  app : ∀ i : ConeIndex A B, R ⟶ ((D.indexTuple i).level i.d).alg.obj
  /-- They commute with the operators. -/
  app_map : CommutesWithOperators app
  /-- They are natural in the chain. -/
  app_comap : IsNaturalInChain app
  /-- They commute with composition. -/
  app_comp : CommutesWithComposition app

variable {A B} {R : DGAlgCat.{u} k} (ψ : D.ConeScalars A B R)

/-- A cone, as a family of elements. -/
noncomputable def coneElements (e : ℤ) :
    (D.elements e).cones A B →+ DGModule.FamilyCarrier ψ.app D.indexModule :=
  AddMonoidHom.mk' (fun h i => (h.1 i.n i.σ i.j i.d i.b i.s).1) fun _ _ => rfl

/-- The product of a scalar and a cone. -/
noncomputable def coneSMul {m e : ℤ} {a : R.carrier} (ha : a ∈ R.deg m)
    (h : (D.elements e).cones A B) : (D.elements (m + e)).cones A B :=
  ⟨fun n σ j d b s => scalarMul (ψ.app ⟨n, σ, j, d, b, s⟩) ha (h.1 n σ j d b s),
    fun n σ j _ _ θ b s => scalarMul_restrict _ _ θ (ψ.app_map ⟨n, σ, j, _, b, s⟩ θ) ha
      (AbDiagram.cones.val_map h σ j θ b s),
    fun _ _ f σ j d b s => congrArg₂ (fun φ x => scalarMul φ ha x) (ψ.app_comap f σ j d b s)
      (AbDiagram.cones.val_comap h f σ j b s),
    fun _ σ i j d b s t => scalarMul_onDegree _ (D.fibre_levelMor σ.1 i j d t)
      (ψ.app_comp σ i j d b s t) ha (AbDiagram.cones.val_comp h σ i j b s t)⟩

/-- The cones, as groups of families. -/
noncomputable def coneFamily : DGModule.Family ψ.app D.indexModule where
  elements e := (D.coneElements ψ e).range
  mem := by
    rintro e _ ⟨h, rfl⟩ i
    exact (h.1 i.n i.σ i.j i.d i.b i.s).2
  smul_mem := by
    rintro m e a _ ha ⟨h, rfl⟩
    exact ⟨D.coneSMul ψ ha h, rfl⟩
  d_mem := by
    rintro e _ ⟨h, rfl⟩
    exact ⟨AbDiagram.cones.map (D.differential e (e - 1)) h, funext fun i =>
      (D.indexTuple i).degreeD_apply (sub_add_cancel e 1) _⟩

/-- The dg module of the cones. -/
noncomputable def coneModule : DGModule R :=
  (D.coneFamily ψ).toDGModule

/-- The value of a cone at one index. -/
noncomputable def evalCone (i : ConeIndex A B) :
    D.coneModule ψ ⟶ DGModule.restrictScalars (ψ.app i) (D.indexModule i) :=
  (D.coneFamily ψ).eval i

/-- Elements with the same values are equal. -/
theorem coneModule_ext {x y : (D.coneModule ψ).carrier}
    (h : ∀ i, (D.evalCone ψ i).toLinearMap x = (D.evalCone ψ i).toLinearMap y) : x = y :=
  Subtype.ext (funext h)

/-- The elements of one degree are those whose values are those of a cone of that degree. -/
theorem mem_coneModule_deg_iff {e : ℤ} {x : (D.coneModule ψ).carrier} :
    x ∈ (D.coneModule ψ).deg e ↔ ∃ h : (D.elements e).cones A B,
      ∀ i : ConeIndex A B, (D.evalCone ψ i).toLinearMap x = (h.1 i.n i.σ i.j i.d i.b i.s).1 :=
  ⟨fun ⟨h, hh⟩ => ⟨h, fun i => (congrFun hh i).symm⟩,
    fun ⟨h, hh⟩ => ⟨h, funext fun i => (hh i).symm⟩⟩

/-- Every cone is the family of the values of an element of its degree. -/
theorem exists_coneModule_eq {e : ℤ} (h : (D.elements e).cones A B) :
    ∃ x ∈ (D.coneModule ψ).deg e,
      ∀ i : ConeIndex A B, (D.evalCone ψ i).toLinearMap x = (h.1 i.n i.σ i.j i.d i.b i.s).1 :=
  (D.coneFamily ψ).exists_mem_deg ⟨h, rfl⟩

end DerivedGeometry.ModuleDiagram
