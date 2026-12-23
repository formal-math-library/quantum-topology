import Canon.Lemmas.ComplementaryLemmas.OperadOverL.Monad

/-!
# Free algebras over an operad in spectra

Every spectrum has a free algebra over every operad over the linear isometries operad. Its points
are classes of expressions in the points of the spectrum, the base points, the structure maps, the
inverses of the adjoint structure maps, and the operations. An expression counts if it has a value
in every algebra with a map from the spectrum, two expressions are identified if they have the same
values, and the topology is the coarsest one in which the values are continuous.

## Main definitions

* `ComplementaryLemmas.OperadOverL.freeAlgebra`: the free algebra.

## Main results

* `ComplementaryLemmas.OperadOverL.existsUnique_freeAlgebra`: its universal property.
-/

universe u v w

open CategoryTheory CoordinateFree OnePoint Topology
open CoordinateFree.IndexingSet (imageLevel)

noncomputable section

namespace ComplementaryLemmas

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

namespace OperadOverL

variable (U) in
/-- The levels of spectra over `U`: its finite-dimensional subspaces. -/
abbrev Levels : IndexingSet U := IndexingSet.univ

variable (C : OperadOverL.{u, w} U) (X : Spectrum.{u, v} (Levels U))

/-- Expressions in the points of `X`, the base points, the structure maps, the inverses of the
adjoint structure maps, and the operations of `C`. -/
inductive Word : Levels U → Type (max u v w)
  | gen {V : Levels U} (x : X.obj.space V) : Word V
  | base (V : Levels U) : Word V
  | push {V W : Levels U} (h : V.1 ≤ W.1) (t : Word V) (a : OnePoint ↥(W.1 ⊓ V.1ᗮ)) : Word W
  | lift {V W : Levels U} (h : V.1 ≤ W.1) (t : OnePoint ↥(W.1 ⊓ V.1ᗮ) → Word W) : Word V
  | op {n : ℕ} (c : C.ops n) (V : Fin n → Levels U) (W : Levels U)
      (hW : W.1 = (imageLevel (C.aug n c) V).1) (t : ∀ i, Word (V i)) : Word W

/-- A `C`-algebra with a map from `X`. -/
structure AlgebraUnder where
  /-- The spectrum. -/
  spectrum : Spectrum.{u, v} (Levels U)
  /-- The structure of a `C`-algebra. -/
  action : C.Action spectrum
  /-- The map from `X`. -/
  hom : X ⟶ spectrum

variable {C X}

/-- The relation that says that an expression has this value in an algebra with a map from `X`. -/
inductive Value (A : AlgebraUnder.{u, v, w} C X) :
    ∀ {V : Levels U}, Word C X V → A.spectrum.obj.space V → Prop
  | gen {V : Levels U} (x : X.obj.space V) : Value A (.gen x) (A.hom.hom.map V x)
  | base (V : Levels U) : Value A (.base V) (A.spectrum.obj.base V)
  | push {V W : Levels U} (h : V.1 ≤ W.1) {t : Word C X V} {z : A.spectrum.obj.space V}
      (hz : Value A t z) (a : OnePoint ↥(W.1 ⊓ V.1ᗮ)) :
      Value A (.push h t a) (A.spectrum.obj.structureMap V W h (z, a))
  | lift {V W : Levels U} (h : V.1 ≤ W.1) {t : OnePoint ↥(W.1 ⊓ V.1ᗮ) → Word C X W}
      {z : A.spectrum.obj.space V}
      (ht : ∀ a, Value A (t a) (A.spectrum.obj.structureMap V W h (z, a))) : Value A (.lift h t) z
  | op {n : ℕ} (c : C.ops n) {V : Fin n → Levels U} {W : Levels U}
      (hW : W.1 = (imageLevel (C.aug n c) V).1)
      {t : ∀ i, Word C X (V i)} {z : ∀ i, A.spectrum.obj.space (V i)}
      (hz : ∀ i, Value A (t i) (z i)) :
      Value A (.op c V W hW t) ((A.action.family n).map c V W hW z)

/-- An expression has at most one value. -/
theorem Value.unique {A : AlgebraUnder.{u, v, w} C X} {V : Levels U} {t : Word C X V}
    {z z' : A.spectrum.obj.space V} (hz : Value A t z) (hz' : Value A t z') : z = z' := by
  induction hz with
  | gen x => cases hz'; rfl
  | base V => cases hz'; rfl
  | push h _ a ih => cases hz' with | push _ hw => rw [ih hw]
  | lift h _ ih =>
    cases hz' with
    | lift _ hw =>
      exact (A.spectrum.property _ _ h).injective
        (Subtype.ext (ContinuousMap.ext fun a => ih a (hw a)))
  | op c _ _ ih => cases hz' with | op _ _ hw => rw [funext fun i => ih i (hw i)]

variable (C X) in
/-- Expressions with a value in every algebra with a map from `X` are identified if they always have
the same value. -/
def termSetoid (V : Levels U) :
    Setoid {t : Word C X V // ∀ A : AlgebraUnder.{u, v, w} C X, ∃ z, Value A t z} where
  r t t' := ∀ A, (t.2 A).choose = (t'.2 A).choose
  iseqv := ⟨fun _ _ => rfl, fun h A => (h A).symm, fun h h' A => (h A).trans (h' A)⟩

variable (C X) in
/-- The points of the free algebra. -/
def Point (V : Levels U) : Type (max u v w) := Quotient (termSetoid C X V)

namespace Point

variable {V : Levels U} (A : AlgebraUnder.{u, v, w} C X)

/-- The value of a point in an algebra with a map from `X`. -/
def eval : Point C X V → A.spectrum.obj.space V :=
  Quotient.lift (fun t => (t.2 A).choose) fun _ _ h => h A

/-- An expression of a point. -/
def term (x : Point C X V) : Word C X V := (Quotient.out x).1

theorem value_term (x : Point C X V) : Value A x.term (eval A x) := by
  conv => rhs; rw [← Quotient.out_eq x]
  exact ((Quotient.out x).2 A).choose_spec

/-- The point of an expression with the given values. -/
def ofValues (t : Word C X V) (z : ∀ A : AlgebraUnder.{u, v, w} C X, A.spectrum.obj.space V)
    (h : ∀ A, Value A t (z A)) : Point C X V :=
  Quotient.mk _ ⟨t, fun A => ⟨_, h A⟩⟩

@[simp]
theorem eval_ofValues (t : Word C X V) (z : ∀ A : AlgebraUnder.{u, v, w} C X,
    A.spectrum.obj.space V) (h : ∀ A, Value A t (z A)) : eval A (ofValues t z h) = z A :=
  (Exists.choose_spec (⟨_, h A⟩ : ∃ z, Value A t z)).unique (h A)

/-- Points with the same values are equal. -/
theorem ext {x y : Point C X V} (h : ∀ A, eval A x = eval A y) : x = y := by
  induction x using Quotient.inductionOn
  induction y using Quotient.inductionOn
  exact Quotient.sound h

/-- The coarsest topology in which all values are continuous. -/
instance : TopologicalSpace (Point C X V) :=
  ⨅ A : AlgebraUnder.{u, v, w} C X, .induced (eval A) inferInstance

theorem continuous_iff {T : Type*} [TopologicalSpace T] {f : T → Point C X V} :
    Continuous f ↔ ∀ A, Continuous fun t => eval A (f t) :=
  continuous_iInf_rng.trans (forall_congr' fun _ => continuous_induced_rng)

theorem continuous_eval : Continuous (eval (V := V) A) := continuous_iff.1 continuous_id A

end Point

open Point

variable (C X) in
/-- The prespectrum of the points of the free algebra. -/
def freeObj : Prespectrum.{u, max u v w} (Levels U) where
  space := Point C X
  base V := ofValues (.base V) (fun A => A.spectrum.obj.base V) fun _ => .base V
  structureMap V W h := ⟨fun p => ofValues (.push h p.1.term p.2)
    (fun A => A.spectrum.obj.structureMap V W h (eval A p.1, p.2)) fun A =>
      .push h (value_term A p.1) p.2, continuous_iff.2 fun A => by
        simp only [eval_ofValues]
        exact (A.spectrum.obj.structureMap V W h).continuous.comp
          (((continuous_eval A).comp continuous_fst).prodMk continuous_snd)⟩
  structureMap_base V W h a := Point.ext fun A => by
    simp [A.spectrum.obj.structureMap_base]
  structureMap_infty V W h x := Point.ext fun A => by
    simp [A.spectrum.obj.structureMap_infty]
  structureMap_self V x := Point.ext fun A => by
    simp [A.spectrum.obj.structureMap_self]
  structureMap_trans V₁ V₂ V₃ h₁₂ h₂₃ x a b := Point.ext fun A => by
    simp [A.spectrum.obj.structureMap_trans]

theorem eval_structureMap (A : AlgebraUnder.{u, v, w} C X) {V W : Levels U} (h : V.1 ≤ W.1)
    (p : Point C X V × OnePoint ↥(W.1 ⊓ V.1ᗮ)) : eval A ((freeObj C X).structureMap V W h p) =
      A.spectrum.obj.structureMap V W h (eval A p.1, p.2) :=
  eval_ofValues A (.push h p.1.term p.2)
    (fun A => A.spectrum.obj.structureMap V W h (eval A p.1, p.2))
    fun A => .push h (value_term A p.1) p.2

theorem eval_base (A : AlgebraUnder.{u, v, w} C X) (V : Levels U) :
    eval A ((freeObj C X).base V) = A.spectrum.obj.base V :=
  eval_ofValues A (.base V) (fun A => A.spectrum.obj.base V) fun _ => .base V

/-- The points of the free algebra form a spectrum. -/
theorem isSpectrum_freeObj : Prespectrum.IsSpectrum (freeObj C X) := by
  intro V W h
  let post (A : AlgebraUnder.{u, v, w} C X) (φ : ContinuousMap.BasedMap
      (∞ : OnePoint ↥(W.1 ⊓ V.1ᗮ)) ((freeObj C X).base W)) :
      ContinuousMap.BasedMap (∞ : OnePoint ↥(W.1 ⊓ V.1ᗮ)) (A.spectrum.obj.base W) :=
    ⟨(⟨eval A, continuous_eval A⟩ : C(Point C X W, A.spectrum.obj.space W)).comp φ.1,
      (congrArg (eval A) φ.2).trans (eval_base A W)⟩
  have hpost (A) : Continuous (post A) :=
    ((ContinuousMap.continuous_postcomp _).comp continuous_subtype_val).subtype_mk _
  have key (A : AlgebraUnder.{u, v, w} C X) (φ) (a) : A.spectrum.obj.structureMap V W h
      ((A.spectrum.property V W h).homeomorph.symm (post A φ), a) = eval A (φ.1 a) :=
    congrArg (fun ψ => ψ.1 a) ((A.spectrum.property V W h).homeomorph.apply_symm_apply (post A φ))
  let e : Point C X V ≃ₜ ContinuousMap.BasedMap
      (∞ : OnePoint ↥(W.1 ⊓ V.1ᗮ)) ((freeObj C X).base W) :=
    { toFun := (freeObj C X).adjointStructureMap V W h
      invFun φ := ofValues (.lift h fun a => (φ.1 a).term)
        (fun A => (A.spectrum.property V W h).homeomorph.symm (post A φ)) fun A =>
          .lift h fun a => key A φ a ▸ value_term A (φ.1 a)
      left_inv x := Point.ext fun A => by
        rw [eval_ofValues, Homeomorph.symm_apply_eq]
        exact Subtype.ext (ContinuousMap.ext fun a => eval_structureMap A h (x, a))
      right_inv φ := Subtype.ext (ContinuousMap.ext fun a => Point.ext fun A =>
        (eval_structureMap A h _).trans (by rw [eval_ofValues]; exact key A φ a))
      continuous_toFun := (((freeObj C X).structureMap V W h).curry.continuous).subtype_mk _
      continuous_invFun := continuous_iff.2 fun A => by
        simp only [eval_ofValues]
        exact (A.spectrum.property V W h).homeomorph.symm.continuous.comp (hpost A) }
  exact e.isHomeomorph

/-- An operation on points of the free algebra. -/
def pointOp {n : ℕ} (c : C.ops n) (V : Fin n → Levels U) (W : Levels U)
    (hW : W.1 = (imageLevel (C.aug n c) V).1) (x : ∀ i, Point C X (V i)) : Point C X W :=
  ofValues (.op c V W hW fun i => (x i).term)
    (fun A => (A.action.family n).map c V W hW fun i => eval A (x i)) fun A =>
      .op c hW fun i => value_term A (x i)

@[simp]
theorem eval_pointOp (A : AlgebraUnder.{u, v, w} C X) {n : ℕ} (c : C.ops n)
    (V : Fin n → Levels U) (W : Levels U) (hW : W.1 = (imageLevel (C.aug n c) V).1)
    (x : ∀ i, Point C X (V i)) :
    eval A (pointOp c V W hW x) = (A.action.family n).map c V W hW fun i => eval A (x i) :=
  eval_ofValues A _ (fun A => (A.action.family n).map c V W hW fun i => eval A (x i)) _

/-- A point of `X` as a point of the free algebra. -/
def pointGen {V : Levels U} (x : X.obj.space V) : Point C X V :=
  ofValues (.gen x) (fun A => A.hom.hom.map V x) fun _ => .gen x

@[simp]
theorem eval_pointGen (A : AlgebraUnder.{u, v, w} C X) {V : Levels U} (x : X.obj.space V) :
    eval A (pointGen x) = A.hom.hom.map V x :=
  eval_ofValues A _ (fun A => A.hom.hom.map V x) _

section Free

variable (C) (X : Spectrum.{u, max u v w} (Levels U))

/-- The free `C`-algebra on `X`, as a spectrum. -/
def freeAlgebra : Spectrum.{u, max u v w} (Levels U) :=
  ⟨freeObj.{u, max u v w, w} C X, isSpectrum_freeObj.{u, max u v w, w}⟩

/-- The operations on the free `C`-algebra. -/
def freeFamily (n : ℕ) : SmashFamily.{u, max u v w, w} (C.aug n)
    (fun _ => (freeAlgebra.{u, v, w} C X).obj) (freeAlgebra.{u, v, w} C X).obj where
  map := pointOp.{u, max u v w, w}
  map_base c V W hW x i hx := Point.ext.{u, max u v w, w} fun A =>
    (eval_pointOp A c V W hW x).trans (((A.action.family n).map_base c V W hW _ i
      ((congrArg (eval A) hx).trans (eval_base A _))).trans (eval_base A W).symm)
  map_structureMap c V V' hV W W' hW hW' h x a b hb := Point.ext.{u, max u v w, w} fun A =>
    (eval_pointOp A c V' W' hW' _).trans <|
      (congrArg ((A.action.family n).map c V' W' hW')
        (funext fun i => eval_structureMap A (hV i) (x i, OnePoint.some (a i)))).trans <|
      ((A.action.family n).map_structureMap c V V' hV W W' hW hW' h _ a b hb).trans <|
      ((eval_structureMap A h _).trans (congrArg (fun z => A.spectrum.obj.structureMap W W' h
        (z, OnePoint.some b)) (eval_pointOp A c V W hW x))).symm
  continuous_map P _ _ _ t V W hW x := Point.continuous_iff.{u, max u v w, w}.2 fun A => by
    refine ((A.action.family n).continuous_map P t V W hW ⟨fun p i => eval A (x p i),
      continuous_pi fun i => (continuous_eval A).comp
        ((continuous_apply i).comp x.continuous)⟩).congr fun q => ?_
    induction q using OnePoint.rec with
    | infty => exact (eval_base A W).symm
    | coe p =>
      exact ((eval_structureMap A _ _).trans (congrArg (fun z => A.spectrum.obj.structureMap _ W _
        (z, OnePoint.some _)) (eval_pointOp A _ V _ rfl (x p.1.1)))).symm

/-- The free `C`-algebra on `X` is a `C`-algebra. -/
def freeAction : C.Action (freeAlgebra.{u, v, w} C X) where
  family := freeFamily.{u, v, w} C X
  map_act c σ V W hW hW' x := Point.ext.{u, max u v w, w} fun A =>
    (eval_pointOp A _ _ W hW' _).trans ((A.action.map_act c σ V W hW hW' _).trans
      (eval_pointOp A c V W hW x).symm)
  map_one V hV _ := Point.ext.{u, max u v w, w} fun A =>
    (eval_pointOp A _ _ V hV _).trans (A.action.map_one V hV _)
  map_comp js c d V V' W hV hW hW' x := Point.ext.{u, max u v w, w} fun A =>
    (eval_pointOp A _ V W hW' x).trans <|
      (A.action.map_comp js c d V V' W hV hW hW' _).trans <|
      ((eval_pointOp A c V' W hW _).trans (congrArg ((A.action.family _).map c V' W hW)
        (funext fun i => eval_pointOp A (d i) _ (V' i) (hV i) _))).symm

/-- The map from `X` to the free `C`-algebra on `X`. -/
def freeUnit : X ⟶ freeAlgebra.{u, v, w} C X :=
  ObjectProperty.homMk
    { map V := ⟨pointGen.{u, max u v w, w}, Point.continuous_iff.{u, max u v w, w}.2 fun A => by
        simp only [eval_pointGen]
        exact (A.hom.hom.map V).continuous⟩
      map_base V := Point.ext.{u, max u v w, w} fun A =>
        (eval_pointGen A _).trans ((A.hom.hom.map_base V).trans (eval_base A V).symm)
      map_structureMap V W h p := Point.ext.{u, max u v w, w} fun A =>
        (eval_pointGen A _).trans <| (A.hom.hom.map_structureMap V W h p).trans <|
          ((eval_structureMap A h _).trans (congrArg (fun z => A.spectrum.obj.structureMap V W h
            (z, p.2)) (eval_pointGen A p.1))).symm }

variable {C X}

/-- The values in an algebra with a map from `X`, as a map of spectra. -/
def evalHom (A : AlgebraUnder.{u, max u v w, w} C X) : freeAlgebra.{u, v, w} C X ⟶ A.spectrum :=
  ObjectProperty.homMk ⟨fun _ => ⟨eval A, continuous_eval A⟩, eval_base A, fun _ _ h p =>
    eval_structureMap A h p⟩

theorem isHom_evalHom (A : AlgebraUnder.{u, max u v w, w} C X) :
    IsHom (freeAction.{u, v, w} C X) A.action (evalHom.{u, v, w} A) :=
  fun c V W hW x => eval_pointOp A c V W hW x

theorem freeUnit_evalHom (A : AlgebraUnder.{u, max u v w, w} C X) :
    freeUnit.{u, v, w} C X ≫ evalHom.{u, v, w} A = A.hom :=
  ObjectProperty.hom_ext _ (Prespectrum.Hom.ext (funext fun _ => ContinuousMap.ext fun x =>
    eval_pointGen A x))

/-- Maps of `C`-algebras out of the free `C`-algebra that agree on `X` are equal. -/
theorem freeAlgebra_hom_ext {Y : Spectrum.{u, max u v w} (Levels U)} {b : C.Action Y}
    {φ ψ : freeAlgebra.{u, v, w} C X ⟶ Y} (hφ : IsHom (freeAction.{u, v, w} C X) b φ)
    (hψ : IsHom (freeAction.{u, v, w} C X) b ψ)
    (h : freeUnit.{u, v, w} C X ≫ φ = freeUnit.{u, v, w} C X ≫ ψ) : φ = ψ := by
  have key {V : Levels U} (t : Word.{u, max u v w, w} C X V) : ∀ x : Point.{u, max u v w, w} C X V,
      (∀ A, Value A t (eval A x)) → φ.hom.map V x = ψ.hom.map V x := by
    induction t with
    | gen y =>
      intro x hx
      obtain rfl : x = pointGen y := Point.ext fun A => (hx A).unique (by
        rw [eval_pointGen]; exact .gen y)
      exact congrArg (fun g : X ⟶ Y => g.hom.map _ y) h
    | base V =>
      intro x hx
      obtain rfl : x = (freeObj C X).base V := Point.ext fun A => (hx A).unique (by
        rw [eval_base]; exact .base V)
      exact (φ.hom.map_base V).trans (ψ.hom.map_base V).symm
    | @push V W hVW t a ih =>
      intro x hx
      have hz (A) : ∃ z, Value A t z ∧ eval A x = A.spectrum.obj.structureMap V W hVW (z, a) := by
        have hA := hx A
        generalize eval A x = y at hA ⊢
        cases hA with | push _ hz => exact ⟨_, hz, rfl⟩
      choose z hz hxz using hz
      obtain rfl : x = (freeObj C X).structureMap V W hVW (ofValues t z hz, a) :=
        Point.ext fun A => (hxz A).trans ((eval_structureMap A hVW _).trans
          (congrArg (fun z => A.spectrum.obj.structureMap V W hVW (z, a))
            (eval_ofValues A t z hz))).symm
      have e := ih (ofValues t z hz) fun A => by rw [eval_ofValues]; exact hz A
      exact (φ.hom.map_structureMap V W hVW (ofValues t z hz, a)).trans
        ((congrArg (fun y => Y.obj.structureMap V W hVW (y, a)) e).trans
          (ψ.hom.map_structureMap V W hVW (ofValues t z hz, a)).symm)
    | @lift V W hVW t ih =>
      intro x hx
      refine (Y.property V W hVW).injective (Subtype.ext (ContinuousMap.ext fun a => ?_))
      have e := ih a ((freeObj C X).structureMap V W hVW (x, a)) fun A => by
        have hA := hx A
        rw [show eval A ((freeObj C X).structureMap V W hVW (x, a)) = _ from
          eval_structureMap A hVW (x, a)]
        generalize eval A x = y at hA ⊢
        cases hA with | lift _ ht => exact ht a
      exact (φ.hom.map_structureMap V W hVW (x, a)).symm.trans
        (e.trans (ψ.hom.map_structureMap V W hVW (x, a)))
    | @op n c V W hW t ih =>
      intro x hx
      have hz (A) : ∃ z, (∀ i, Value A (t i) (z i)) ∧
          eval A x = (A.action.family n).map c V W hW z := by
        have hA := hx A
        generalize eval A x = y at hA ⊢
        cases hA with | op _ _ hz => exact ⟨_, hz, rfl⟩
      choose z hz hxz using hz
      obtain rfl : x = pointOp c V W hW fun i => ofValues (t i) (fun A => z A i) fun A => hz A i :=
        Point.ext fun A => (hxz A).trans (by simp only [eval_pointOp, eval_ofValues])
      refine (hφ c V W hW _).trans (Eq.trans ?_ (hψ c V W hW _).symm)
      exact congrArg ((b.family n).map c V W hW) (funext fun i => ih i _ fun A => by
        rw [eval_ofValues]; exact hz A i)
  exact ObjectProperty.hom_ext _ (Prespectrum.Hom.ext (funext fun _ => ContinuousMap.ext fun x =>
    key x.term x fun A => value_term A x))

/-- Every map from `X` to a `C`-algebra extends to exactly one map of `C`-algebras from the free
`C`-algebra on `X`. -/
theorem existsUnique_freeAlgebra {Y : Spectrum.{u, max u v w} (Levels U)} (b : C.Action Y)
    (f : X ⟶ Y) :
    ∃! φ : freeAlgebra.{u, v, w} C X ⟶ Y,
      IsHom (freeAction.{u, v, w} C X) b φ ∧ freeUnit.{u, v, w} C X ≫ φ = f :=
  ⟨evalHom.{u, v, w} ⟨Y, b, f⟩, ⟨isHom_evalHom.{u, v, w} _, freeUnit_evalHom.{u, v, w} _⟩,
    fun _ hψ => freeAlgebra_hom_ext hψ.1 (isHom_evalHom.{u, v, w} ⟨Y, b, f⟩)
      (hψ.2.trans (freeUnit_evalHom.{u, v, w} ⟨Y, b, f⟩).symm)⟩

end Free

end OperadOverL

end ComplementaryLemmas
