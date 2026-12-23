import Canon.Lemmas.DerivedGeometry.DGModule.Recursion
import Canon.Lemmas.DerivedGeometry.FlatDescent.ConeModule
import Canon.Lemmas.DerivedGeometry.FlatDescent.PairLifting
import Canon.Lemmas.InfinityCat.AbelianCones.ApexCone

/-!
# The dg module of pairs of cones and elements at the initial object

Let `D` be a coherent diagram of modules on `P` with an initial object adjoined and `ι : B' ⟶ B`
a map of parameters.  The pairs of a cone on `P` with parameters in `B` and a family of elements
at the initial object with parameters in `B'`, agreeing along `ι` through the cone of the value
there, span a dg module over an algebra with compatible maps to the algebras at all indices.
If the cone of the value is a quasi-isomorphism, maps of a semifree module into it extend from a
simplicial subset of the parameters along which maps lift against fibrations.

## Main definitions and results

* `DerivedGeometry.ModuleDiagram.PairScalars`, `DerivedGeometry.ModuleDiagram.pairModule`;
* `DerivedGeometry.ModuleDiagram.exists_pairModule_hom`.
-/

universe u

open CategoryTheory Opposite Simplicial CoherentNerve

namespace DerivedGeometry.ModuleDiagram

variable {k : Type u} [CommRing k] {P : Type u} [Category.{u} P]
  (D : ModuleDiagram k (WithInitial P)) {B B' : SSet.{u}}

/-- The object at an index. -/
abbrev indexObj (i : ConeIndex (⊤ : (nerve P).Subcomplex) B) : WithInitial P :=
  .of ((i.σ.1 : ComposableArrows P i.n).obj i.j.down)

/-- The module at an object and a level. -/
noncomputable abbrev levelObj (p : WithInitial P) (d : SimplexCategoryᵒᵖ) :
    DGModule ((D.tuple p).level d).alg.obj :=
  ((D.tuple p).level d).obj (D.position p)

/-- Maps out of one algebra to the algebras at the indices of cones and at the initial object,
compatible as pairs are. -/
structure PairScalars (ι : B' ⟶ B) (R : DGAlgCat.{u} k) where
  /-- The maps at the indices of cones. -/
  cone : ∀ i : ConeIndex (⊤ : (nerve P).Subcomplex) B,
    R ⟶ ((D.tuple (indexObj i)).level i.d).alg.obj
  /-- The maps at the initial object. -/
  apex : ∀ (d : SimplexCategoryᵒᵖ), B'.obj d → (R ⟶ ((D.tuple .star).level d).alg.obj)
  /-- They commute with the operators. -/
  cone_map : ∀ (i : ConeIndex (⊤ : (nerve P).Subcomplex) B) {d' : SimplexCategoryᵒᵖ}
    (θ : i.d ⟶ d'), cone ⟨i.n, i.σ, i.j, d', B.map θ i.b, (Chains _ _).map θ i.s⟩ =
      cone i ≫ ((D.tuple (indexObj i)).levelMap θ).algHom.hom
  /-- They are natural in the chain. -/
  cone_comap : ∀ {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (σ : (⊤ : (nerve P).Subcomplex).obj (op ⦋n⦌))
    (j : Level.{u} m) (d : SimplexCategoryᵒᵖ) (b : B.obj d)
    (s : (Chains (CoherentNerve.apex m) (aboveApex m j)).obj d),
    cone ⟨n, σ, levelMap f j, d, b, Chains.push (coneMap f) s⟩ =
      cone ⟨m, ((⊤ : (nerve P).Subcomplex) : SSet.{u}).map f.op σ, j, d, b, s⟩
  /-- They commute with composition. -/
  cone_comp : ∀ {n : ℕ} (σ : (⊤ : (nerve P).Subcomplex).obj (op ⦋n⦌)) (i j : Level.{u} n)
    (d : SimplexCategoryᵒᵖ) (b : B.obj d) (s : (Chains (CoherentNerve.apex n) (aboveApex n i)).obj d)
    (t : (Chains i j).obj d),
    cone ⟨n, σ, j, d, b, Chains.comp s (Chains.push (aboveApex n) t)⟩ =
      cone ⟨n, σ, i, d, b, s⟩ ≫
        (D.levelMor ((σ.1 : ComposableArrows P n) ⋙ WithInitial.incl) i j d t).algHom.hom
  /-- The maps at the initial object commute with the operators. -/
  apex_map : ∀ {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') (x : B'.obj d),
    apex d' (B'.map θ x) = apex d x ≫ ((D.tuple .star).levelMap θ).algHom.hom
  /-- They agree along the map of parameters. -/
  compat : ∀ {n : ℕ} (σ : (⊤ : (nerve P).Subcomplex).obj (op ⦋n⦌)) (j : Level.{u} n)
    (d : SimplexCategoryᵒᵖ) (x : B'.obj d) (s : (Chains (CoherentNerve.apex n) (aboveApex n j)).obj d),
    cone ⟨n, σ, j, d, ι.app d x, s⟩ = apex d x ≫
      (D.levelMor (apexChain σ.1) (CoherentNerve.apex n) (aboveApex n j) d s).algHom.hom

variable (B B') in
/-- The families of elements of one degree: cones and elements at the initial object. -/
abbrev PairFamily (e : ℤ) : Type u :=
  ((D.complex.comap WithInitial.incl).obj e).cones (⊤ : (nerve P).Subcomplex) B ×
    (∀ d, B'.obj d → ((D.complex.valueComplex .star).X e).obj d)

/-- The pairs of one degree. -/
noncomputable def pairs (ι : B' ⟶ B) (e : ℤ) : AddSubgroup (D.PairFamily B B' e) where
  carrier := {p | (∀ (d d' : SimplexCategoryᵒᵖ) (θ : d ⟶ d') (x : B'.obj d),
      p.2 d' (B'.map θ x) = ((D.elements e).obj .star).map θ (p.2 d x)) ∧
    ∀ (n : ℕ) (σ : (⊤ : (nerve P).Subcomplex).obj (op ⦋n⦌)) (j : Level.{u} n)
      (d : SimplexCategoryᵒᵖ) (x : B'.obj d) (s : (Chains (apex n) (aboveApex n j)).obj d),
      p.1.1 n σ j d (ι.app d x) s =
        (D.elements e).act (apexChain σ.1) (apex n) (aboveApex n j) d s (p.2 d x)}
  add_mem' := by
    rintro p q ⟨hp, hp'⟩ ⟨hq, hq'⟩
    refine ⟨fun d d' θ x => ?_, fun n σ j d x s => ?_⟩
    · exact ((congrArg₂ (· + ·) (hp d d' θ x) (hq d d' θ x)).trans
        (map_add (((D.elements e).obj .star).map θ).hom _ _).symm :)
    · exact ((congrArg₂ (· + ·) (hp' n σ j d x s) (hq' n σ j d x s)).trans
        (map_add ((D.elements e).act (apexChain σ.1) (apex n) (aboveApex n j) d s) _ _).symm :)
  zero_mem' := ⟨fun _ _ θ _ => (map_zero (((D.elements e).obj .star).map θ).hom).symm,
    fun n σ j d _ s =>
      (map_zero ((D.elements e).act (apexChain σ.1) (apex n) (aboveApex n j) d s)).symm⟩
  neg_mem' := by
    rintro p ⟨hp, hp'⟩
    refine ⟨fun d d' θ x => ?_, fun n σ j d x s => ?_⟩
    · exact ((congrArg Neg.neg (hp d d' θ x)).trans
        (map_neg (((D.elements e).obj .star).map θ).hom _).symm :)
    · exact ((congrArg Neg.neg (hp' n σ j d x s)).trans
        (map_neg ((D.elements e).act (apexChain σ.1) (apex n) (aboveApex n j) d s) _).symm :)

variable (B B') in
/-- The indices of pairs. -/
abbrev PairIndex : Type u :=
  ConeIndex (⊤ : (nerve P).Subcomplex) B ⊕ (Σ d : SimplexCategoryᵒᵖ, B'.obj d)

/-- The algebra at an index. -/
noncomputable def pairAlgebra : PairIndex (P := P) B B' → DGAlgCat.{u} k :=
  Sum.elim (fun q => ((D.tuple (indexObj q)).level q.d).alg.obj)
    fun x => ((D.tuple .star).level x.1).alg.obj

/-- The module at an index. -/
noncomputable def pairObjModule (i : PairIndex (P := P) B B') : DGModule (D.pairAlgebra i) :=
  match i with
  | Sum.inl q => D.levelObj (indexObj q) q.d
  | Sum.inr x => D.levelObj .star x.1

variable {D} {ι : B' ⟶ B} {R : DGAlgCat.{u} k} (ψ : D.PairScalars ι R)

/-- The maps at all indices. -/
noncomputable def PairScalars.app (i : PairIndex (P := P) B B') : R ⟶ D.pairAlgebra i :=
  match i with
  | Sum.inl q => ψ.cone q
  | Sum.inr x => ψ.apex x.1 x.2

/-- A pair, as a family of elements. -/
noncomputable def pairElements (e : ℤ) :
    D.pairs ι e →+ DGModule.FamilyCarrier ψ.app D.pairObjModule :=
  AddMonoidHom.mk' (fun p i => match i with
    | Sum.inl q => (p.1.1.1 q.n q.σ q.j q.d q.b q.s).1
    | Sum.inr x => (p.1.2 x.1 x.2).1)
    fun _ _ => funext fun i => by cases i <;> rfl

/-- The product of a scalar and the cone of a pair. -/
noncomputable def pairSMulCone {m e : ℤ} {a : R.carrier} (ha : a ∈ R.deg m) (p : D.pairs ι e) :
    ((D.complex.comap WithInitial.incl).obj (m + e)).cones (⊤ : (nerve P).Subcomplex) B :=
  ⟨fun n σ j d b s => scalarMul (ψ.cone ⟨n, σ, j, d, b, s⟩) ha (p.1.1.1 n σ j d b s),
    fun n σ j _ _ θ b s => scalarMul_restrict _ _ θ (ψ.cone_map ⟨n, σ, j, _, b, s⟩ θ) ha
      (AbDiagram.cones.val_map p.1.1 σ j θ b s),
    fun _ _ f σ j d b s => congrArg₂ (fun φ x => scalarMul φ ha x) (ψ.cone_comap f σ j d b s)
      (AbDiagram.cones.val_comap p.1.1 f σ j b s),
    fun n σ i j d b s t => scalarMul_onDegree _
      (D.fibre_levelMor ((σ.1 : ComposableArrows P n) ⋙ WithInitial.incl) i j d t)
      (ψ.cone_comp σ i j d b s t) ha (AbDiagram.cones.val_comp p.1.1 σ i j b s t)⟩

/-- The product of a scalar and a pair. -/
noncomputable def pairSMul {m e : ℤ} {a : R.carrier} (ha : a ∈ R.deg m) (p : D.pairs ι e) :
    D.pairs ι (m + e) :=
  ⟨(pairSMulCone ψ ha p, fun d x => scalarMul (ψ.apex d x) ha (p.1.2 d x)),
    fun d d' θ x => scalarMul_restrict _ _ θ (ψ.apex_map θ x) ha (p.2.1 d d' θ x),
    fun n σ j d x s => scalarMul_onDegree _ (D.fibre_levelMor (apexChain σ.1) _ _ d s)
      (ψ.compat σ j d x s) ha (p.2.2 n σ j d x s)⟩

/-- The differential of a pair. -/
noncomputable def pairDiff (e e' : ℤ) (p : D.pairs ι e) : D.pairs ι e' :=
  ⟨(AbDiagram.cones.map ((D.differential e e').comap WithInitial.incl) p.1.1,
      fun d x => ((D.differential e e').app .star).app d (p.1.2 d x)),
    fun d d' θ x => (congrArg (((D.differential e e').app .star).app d') (p.2.1 d d' θ x)).trans
      (NatTrans.naturality_apply ((D.differential e e').app .star) θ _),
    fun n σ j d x s => (congrArg (((D.differential e e').app _).app d) (p.2.2 n σ j d x s)).trans
      ((D.differential e e').act_app (apexChain σ.1) _ _ d s _)⟩

/-- The pairs, as groups of families. -/
noncomputable def pairFamily : DGModule.Family ψ.app D.pairObjModule where
  elements e := (pairElements ψ e).range
  mem := by
    rintro e _ ⟨p, rfl⟩ (i | x)
    exacts [(p.1.1.1 i.n i.σ i.j i.d i.b i.s).2, (p.1.2 x.1 x.2).2]
  smul_mem := by
    rintro m e a _ ha ⟨p, rfl⟩
    exact ⟨pairSMul ψ ha p, funext fun i => by cases i <;> rfl⟩
  d_mem := by
    rintro e _ ⟨p, rfl⟩
    refine ⟨pairDiff e (e - 1) p, funext fun i => ?_⟩
    cases i <;> exact (D.tuple _).degreeD_apply (sub_add_cancel e 1) _

/-- The dg module of pairs. -/
noncomputable def pairModule : DGModule R :=
  (pairFamily ψ).toDGModule

/-- The value of a pair at an index of cones. -/
noncomputable def PairScalars.evalCone (i : ConeIndex (⊤ : (nerve P).Subcomplex) B) :
    pairModule ψ ⟶ DGModule.restrictScalars (ψ.cone i) (D.levelObj (indexObj i) i.d) :=
  (pairFamily ψ).eval (Sum.inl i)

/-- The value of a pair at the initial object. -/
noncomputable def PairScalars.evalApex (d : SimplexCategoryᵒᵖ) (x : B'.obj d) :
    pairModule ψ ⟶ DGModule.restrictScalars (ψ.apex d x) (D.levelObj .star d) :=
  (pairFamily ψ).eval (Sum.inr ⟨d, x⟩)

/-- An element has the values of a pair. -/
def PairScalars.HasValues {e : ℤ} (w : (pairModule ψ).carrier) (p : D.pairs ι e) : Prop :=
  (∀ i, (ψ.evalCone i).toLinearMap w = (p.1.1.1 i.n i.σ i.j i.d i.b i.s).1) ∧
    ∀ d x, (ψ.evalApex d x).toLinearMap w = (p.1.2 d x).1

/-- An element of one degree has the values of a pair. -/
theorem exists_pair {e : ℤ} {w : (pairModule ψ).carrier} (hw : w ∈ (pairModule ψ).deg e) :
    ∃ p : D.pairs ι e, ψ.HasValues w p := by
  obtain ⟨p, hp⟩ := hw
  exact ⟨p, fun i => (congrFun hp (Sum.inl i)).symm,
    fun d x => (congrFun hp (Sum.inr ⟨d, x⟩)).symm⟩

/-- The values of a pair are those of an element of its degree. -/
theorem exists_pairModule_eq {e : ℤ} (p : D.pairs ι e) :
    ∃ w ∈ (pairModule ψ).deg e, ψ.HasValues w p := by
  obtain ⟨w, hw, h⟩ := (pairFamily ψ).exists_mem_deg ⟨p, rfl⟩
  exact ⟨w, hw, fun i => h (Sum.inl i), fun d x => h (Sum.inr ⟨d, x⟩)⟩

/-- Elements with the same values are equal. -/
theorem pairModule_ext {w w' : (pairModule ψ).carrier}
    (h : ∀ i, (ψ.evalCone i).toLinearMap w = (ψ.evalCone i).toLinearMap w')
    (h' : ∀ d x, (ψ.evalApex d x).toLinearMap w = (ψ.evalApex d x).toLinearMap w') : w = w' :=
  Subtype.ext (funext fun i => match i with
    | Sum.inl i => h i
    | Sum.inr ⟨d, x⟩ => h' d x)

end DerivedGeometry.ModuleDiagram
