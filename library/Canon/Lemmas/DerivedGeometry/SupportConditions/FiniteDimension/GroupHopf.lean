/-
The Hopf algebra of a group given by its nerve.
-/
import Canon.Lemmas.DerivedGeometry.SupportConditions.FiniteDimension.Nerve
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# The Hopf algebra of a group given by its nerve

Let `U` be the nerve of a groupoid whose source and target agree, so that all the vertices of a
finite set give one map from the ring of objects `k` to its value. Then `U(2)` is a Hopf algebra
over `k`: an edge reads it in any value of `U`, adding a point along a point glues one more copy
of it, comultiplication is the long edge of a triangle, and the antipode reverses the edge.
-/

open CategoryTheory Limits TensorProduct

universe u

namespace DerivedGeometry.SupportConditions.GroupNerve

open FintypeCat

/-- The two element set. -/
abbrev two : FintypeCat.{0} := of (Fin 2)

/-- The edge between two elements. -/
def edge {T : FintypeCat.{0}} (x y : T) : two ⟶ T := homMk ![x, y]

/-- A set with one more point is nonempty. -/
instance nonempty_appendRight (S : FintypeCat.{0}) :
    Nonempty ((appendRight point).obj S) :=
  ⟨Sum.inr PUnit.unit⟩

/-- The added point. -/
abbrev pt (S : FintypeCat.{0}) : (appendRight point).obj S := Sum.inr PUnit.unit

/-- An old point, seen after one point is added. -/
abbrev old {S : FintypeCat.{0}} (s : S) : (appendRight point).obj S := Sum.inl s

variable (U : FintypeCat.{0} ⥤ CommRingCat.{u})

/-- The value at a nonempty set as an algebra over the value at a point. -/
@[instance_reducible]
noncomputable def vertexAlgebra (T : FintypeCat.{0})
    [Nonempty T] : Algebra (U.obj point) (U.obj T) :=
  (U.map (vertex (Classical.arbitrary T))).hom.toAlgebra

attribute [local instance 100] vertexAlgebra

variable {U}

/-- Composites act by composition. -/
theorem map_comp_apply {R S T : FintypeCat.{0}} (f : R ⟶ S) (g : S ⟶ T) (a : U.obj R) :
    (U.map g).hom ((U.map f).hom a) = (U.map (f ≫ g)).hom a := by
  rw [U.map_comp]
  rfl

/-- Evaluate a map of finite sets out of two elements. -/
theorem eq_edge {T : FintypeCat.{0}} (f : two ⟶ T) : f = edge (f 0) (f 1) := by
  ext i
  fin_cases i <;> rfl

/-- An edge followed by a map. -/
theorem edge_comp {S T : FintypeCat.{0}} (x y : S) (f : S ⟶ T) :
    edge x y ≫ f = edge (f x) (f y) :=
  eq_edge _

variable (hst : U.map (vertex (0 : two)) = U.map (vertex (1 : two)))

include hst in
/-- All vertices give the same map from the objects. -/
theorem map_vertex_eq {T : FintypeCat.{0}} (s t : T) :
    U.map (vertex s) = U.map (vertex t) := by
  rw [show vertex s = vertex (0 : two) ≫ edge s t from by ext; rfl,
    show vertex t = vertex (1 : two) ≫ edge s t from by ext; rfl, U.map_comp, U.map_comp, hst]

include hst in
/-- The structure map is that of any vertex. -/
theorem algebraMap_eq {T : FintypeCat.{0}} [Nonempty T] (t : T) :
    algebraMap (U.obj point) (U.obj T) = (U.map (vertex t)).hom :=
  congrArg CommRingCat.Hom.hom (map_vertex_eq hst _ t)

/-- A map of nonempty finite sets gives a map of algebras. -/
noncomputable def mapHom {S T : FintypeCat.{0}} [Nonempty S] [Nonempty T] (f : S ⟶ T) :
    U.obj S →ₐ[U.obj point] U.obj T :=
  { (U.map f).hom with
    commutes' := fun a ↦ by
      obtain ⟨s⟩ := ‹Nonempty S›
      change (U.map f).hom (algebraMap (U.obj point) (U.obj S) a) = _
      rw [algebraMap_eq hst s, algebraMap_eq hst (f s), map_comp_apply]
      rfl }

/-- The underlying map of `mapHom`. -/
theorem mapHom_apply {S T : FintypeCat.{0}} [Nonempty S] [Nonempty T] (f : S ⟶ T) (a : U.obj S) :
    mapHom hst f a = (U.map f).hom a :=
  rfl

/-- The functions on the group, read on an edge. -/
noncomputable def edgeHom {T : FintypeCat.{0}} [Nonempty T] (x y : T) :
    U.obj two →ₐ[U.obj point] U.obj T :=
  mapHom hst (edge x y)

/-- Edges are natural. -/
theorem mapHom_edgeHom {S T : FintypeCat.{0}} [Nonempty S] [Nonempty T] (f : S ⟶ T) (x y : S) :
    (mapHom hst f).comp (edgeHom hst x y) = edgeHom hst (f x) (f y) := by
  refine AlgHom.ext fun a ↦ ?_
  change (U.map f).hom ((U.map (edge x y)).hom a) = (U.map (edge (f x) (f y))).hom a
  rw [map_comp_apply, edge_comp]

/-- The standard edge reads a function as itself. -/
theorem edgeHom_zero_one : edgeHom hst (0 : two) (1 : two) = AlgHom.id (U.obj point) (U.obj two) := by
  refine AlgHom.ext fun a ↦ ?_
  change (U.map (edge (0 : two) (1 : two))).hom a = a
  rw [show edge (0 : two) (1 : two) = 𝟙 two from (eq_edge (𝟙 two)).symm, U.map_id]
  rfl

/-- The value at the unit. -/
noncomputable def unitHom : U.obj two →ₐ[U.obj point] U.obj point :=
  { (U.map (edge PUnit.unit PUnit.unit : two ⟶ point)).hom with
    commutes' := fun a ↦ by
      change (U.map _).hom (algebraMap (U.obj point) (U.obj two) a) = a
      rw [algebraMap_eq hst (0 : two), map_comp_apply]
      rw [show vertex (0 : two) ≫ (edge PUnit.unit PUnit.unit : two ⟶ point) = 𝟙 point from by
        ext, U.map_id]
      rfl }

/-- A loop reads a function as its value at the unit. -/
theorem edgeHom_self {T : FintypeCat.{0}} [Nonempty T] (x : T) (h : U.obj two) :
    edgeHom hst x x h = algebraMap (U.obj point) (U.obj T) (unitHom hst h) := by
  rw [algebraMap_eq hst x]
  change (U.map (edge x x)).hom h = (U.map (vertex x)).hom ((U.map _).hom h)
  rw [map_comp_apply, edge_comp]
  rfl

variable (hU : IsGroupoidNerve U)

include hU in
/-- Adding a point along a point glues one copy of the value at two points. -/
theorem bijective_glue (T : FintypeCat.{0}) [Nonempty T] (t : T)
    (e : two ≅ (appendRight point).obj point) :
    Function.Bijective (Algebra.TensorProduct.productMap (mapHom hst (inlHom T point))
      (mapHom hst (e.hom ≫ (appendRight point).map (vertex t)))) := by
  have hg : U.map (inlHom point point) ≫ U.map e.inv =
      CommRingCat.ofHom (algebraMap (U.obj point) (U.obj two)) := by
    rw [← U.map_comp]
    ext a
    change _ = algebraMap (U.obj point) (U.obj two) a
    rw [algebraMap_eq hst (e.inv (Sum.inl PUnit.unit : (appendRight point).obj point))]
    rfl
  have hf : U.map (vertex t) = CommRingCat.ofHom (algebraMap (U.obj point) (U.obj T)) := by
    ext a
    change _ = algebraMap (U.obj point) (U.obj T) a
    rw [algebraMap_eq hst t]
  have hP : IsPushout (CommRingCat.ofHom (algebraMap (U.obj point) (U.obj T)))
      (CommRingCat.ofHom (algebraMap (U.obj point) (U.obj two))) (U.map (inlHom T point))
      (U.map (e.hom ≫ (appendRight point).map (vertex t))) :=
    (hU.isPushout T point t).of_iso (Iso.refl _) (Iso.refl _) (U.mapIso e).symm (Iso.refl _)
      (by simp [hf]) (by simpa using hg) (by simp) (by
        simp only [Iso.symm_hom, Functor.mapIso_inv, Iso.refl_hom, Category.comp_id]
        rw [← U.map_comp, e.inv_hom_id_assoc])
  let i := (CommRingCat.isPushout_tensorProduct (U.obj point) (U.obj T) (U.obj two)).isoIsPushout
    _ _ hP
  have key : ∀ z, Algebra.TensorProduct.productMap (mapHom hst (inlHom T point))
      (mapHom hst (e.hom ≫ (appendRight point).map (vertex t))) z = i.hom.hom z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | tmul a b =>
      rw [Algebra.TensorProduct.productMap_apply_tmul]
      have h₁ := congrArg (fun q : U.obj T ⟶ U.obj _ ↦ q.hom a)
        ((CommRingCat.isPushout_tensorProduct (U.obj point) (U.obj T)
          (U.obj two)).inl_isoIsPushout_hom _ _ hP)
      have h₂ := congrArg (fun q : U.obj two ⟶ U.obj _ ↦ q.hom b)
        ((CommRingCat.isPushout_tensorProduct (U.obj point) (U.obj T)
          (U.obj two)).inr_isoIsPushout_hom _ _ hP)
      calc _ = i.hom.hom (a ⊗ₜ 1) * i.hom.hom (1 ⊗ₜ b) := (congrArg₂ (· * ·) h₁ h₂).symm
        _ = i.hom.hom ((a ⊗ₜ 1) * (1 ⊗ₜ b)) := (map_mul _ _ _).symm
        _ = _ := by rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  rw [show (⇑(Algebra.TensorProduct.productMap (mapHom hst (inlHom T point))
      (mapHom hst (e.hom ≫ (appendRight point).map (vertex t))))) = ⇑i.hom.hom from funext key]
  exact ConcreteCategory.bijective_of_isIso i.hom

/-- The two element set as a point with one more. -/
def twoIso : two ≅ (appendRight point).obj point :=
  FintypeCat.equivEquivIso
    { toFun := ![old PUnit.unit, pt point]
      invFun := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun x ↦ by rcases x with x | x <;> rfl }

/-- The two element set as a point with one more, reversed. -/
def twoIso' : two ≅ (appendRight point).obj point :=
  FintypeCat.equivEquivIso
    { toFun := ![pt point, old PUnit.unit]
      invFun := Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun x ↦ by rcases x with x | x <;> rfl }

include hU in
/-- Gluing an edge to the new point. -/
theorem bijective_glue_out (T : FintypeCat.{0}) [Nonempty T] (t : T) :
    Function.Bijective (Algebra.TensorProduct.productMap (mapHom hst (inlHom T point))
      (edgeHom hst (old t) (pt T))) := by
  have h := bijective_glue hst hU T t twoIso
  rwa [eq_edge (twoIso.hom ≫ (appendRight point).map (vertex t))] at h

include hU in
/-- Gluing an edge from the new point. -/
theorem bijective_glue_in (T : FintypeCat.{0}) [Nonempty T] (t : T) :
    Function.Bijective (Algebra.TensorProduct.productMap (mapHom hst (inlHom T point))
      (edgeHom hst (pt T) (old t))) := by
  have h := bijective_glue hst hU T t twoIso'
  rwa [eq_edge (twoIso'.hom ≫ (appendRight point).map (vertex t))] at h

/-- Two consecutive edges. -/
noncomputable def path {T : FintypeCat.{0}} [Nonempty T] (x y z : T) :
    U.obj two ⊗[U.obj point] U.obj two →ₐ[U.obj point] U.obj T :=
  Algebra.TensorProduct.productMap (edgeHom hst x y) (edgeHom hst y z)

/-- Paths are natural. -/
theorem mapHom_path {S T : FintypeCat.{0}} [Nonempty S] [Nonempty T] (f : S ⟶ T) (x y z : S) :
    (mapHom hst f).comp (path hst x y z) = path hst (f x) (f y) (f z) := by
  refine Algebra.TensorProduct.ext' fun a b ↦ ?_
  simp only [path, AlgHom.comp_apply, Algebra.TensorProduct.productMap_apply_tmul, map_mul,
    ← mapHom_edgeHom hst f]

/-- The triangle. -/
abbrev triangle : FintypeCat.{0} := (appendRight point).obj two

include hU in
/-- The standard path in the triangle is an isomorphism. -/
theorem bijective_path :
    Function.Bijective (path hst (old (0 : two)) (old (1 : two)) (pt two)) := by
  have h := bijective_glue_out hst hU two (1 : two)
  have : mapHom hst (inlHom two point) = edgeHom hst (old (0 : two)) (old (1 : two)) := by
    rw [edgeHom, eq_edge (inlHom two point)]
    rfl
  rwa [this] at h

/-- The comultiplication: the long edge of the triangle. -/
noncomputable def comulHom :
    U.obj two →ₐ[U.obj point] U.obj two ⊗[U.obj point] U.obj two :=
  (AlgEquiv.ofBijective _ (bijective_path hst hU)).symm.toAlgHom.comp
    (edgeHom hst (old (0 : two)) (pt two))

/-- The comultiplication splits an edge at any point. -/
theorem path_comulHom {T : FintypeCat.{0}} [Nonempty T] (x y z : T) :
    (path hst x y z).comp (comulHom hst hU) = edgeHom hst x z := by
  refine AlgHom.ext fun a ↦ ?_
  let f : triangle ⟶ T := homMk (Sum.elim ![x, y] fun _ ↦ z)
  have h₁ := AlgHom.congr_fun (mapHom_path hst f (old (0 : two)) (old (1 : two)) (pt two))
    (comulHom hst hU a)
  have h₂ : path hst (old (0 : two)) (old (1 : two)) (pt two) (comulHom hst hU a) =
      edgeHom hst (old (0 : two)) (pt two) a :=
    (AlgEquiv.ofBijective _ (bijective_path hst hU)).apply_symm_apply _
  rw [AlgHom.comp_apply, h₂, ← AlgHom.comp_apply, mapHom_edgeHom] at h₁
  exact h₁.symm

/-- The bialgebra of a group nerve. -/
@[instance_reducible]
noncomputable def bialgebra : Bialgebra (U.obj point) (U.obj two) :=
  Bialgebra.ofAlgHom (comulHom hst hU) (unitHom hst)
    (by
      let T := (appendRight point).obj triangle
      let p : Fin 4 → T := ![old (old 0), old (old 1), old (pt two), pt triangle]
      let Ψ : U.obj two ⊗[U.obj point] (U.obj two ⊗[U.obj point] U.obj two) →ₐ[U.obj point]
          U.obj T :=
        Algebra.TensorProduct.productMap (edgeHom hst (p 0) (p 1)) (path hst (p 1) (p 2) (p 3))
      have hΨ : Function.Injective Ψ := by
        have hb := (bijective_glue_out hst hU triangle (pt two)).comp
          (((AlgEquiv.ofBijective _ (bijective_path hst hU)).toLinearEquiv.rTensor
            (U.obj two)).bijective.comp
          (Algebra.TensorProduct.assoc (U.obj point) (U.obj point) (U.obj point) (U.obj two)
            (U.obj two) (U.obj two)).symm.bijective)
        refine (Function.Bijective.injective ?_)
        convert hb using 1
        funext z
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul a z =>
          induction z using TensorProduct.induction_on with
          | zero => simp
          | tmul b c =>
            simp only [Function.comp_apply, Algebra.TensorProduct.assoc_symm_tmul,
              LinearEquiv.rTensor_tmul, AlgEquiv.toLinearEquiv_apply, AlgEquiv.ofBijective_apply,
              Algebra.TensorProduct.productMap_apply_tmul, Ψ, path, map_mul, ← mul_assoc]
            rw [← AlgHom.comp_apply, ← AlgHom.comp_apply, mapHom_edgeHom, mapHom_edgeHom]
            rfl
          | add x y hx hy => simp only [tmul_add, map_add, hx, hy, Function.comp_apply] at *
        | add x y hx hy => simp only [map_add, hx, hy, Function.comp_apply] at *
      refine AlgHom.ext fun h ↦ hΨ ?_
      have hl : ∀ z : U.obj two ⊗[U.obj point] U.obj two, Ψ ((Algebra.TensorProduct.assoc (U.obj point) (U.obj point) (U.obj point)
          (U.obj two) (U.obj two) (U.obj two)) (Algebra.TensorProduct.map (comulHom hst hU)
            (AlgHom.id (U.obj point) (U.obj two)) z)) = path hst (p 0) (p 2) (p 3) z := by
        intro z
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul a b =>
          have hw : ∀ w, Ψ ((Algebra.TensorProduct.assoc (U.obj point) (U.obj point) (U.obj point)
              (U.obj two) (U.obj two) (U.obj two)) (w ⊗ₜ b)) =
                path hst (p 0) (p 1) (p 2) w * edgeHom hst (p 2) (p 3) b := by
            intro w
            induction w using TensorProduct.induction_on with
            | zero => simp
            | tmul u v => simp [Ψ, path, mul_assoc]
            | add x y hx hy => simp only [add_tmul, map_add, add_mul, hx, hy]
          rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, hw, ← AlgHom.comp_apply,
            path_comulHom]
          simp [path]
        | add x y hx hy => simp only [map_add, hx, hy]
      have hr : ∀ z : U.obj two ⊗[U.obj point] U.obj two, Ψ (Algebra.TensorProduct.map (AlgHom.id (U.obj point) (U.obj two)) (comulHom hst hU) z) =
          path hst (p 0) (p 1) (p 3) z := by
        intro z
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul a b =>
          simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Ψ,
            Algebra.TensorProduct.productMap_apply_tmul]
          rw [← AlgHom.comp_apply, path_comulHom]
          simp [path]
        | add x y hx hy => simp only [map_add, hx, hy]
      refine (hl _).trans (Eq.trans ?_ (hr _).symm)
      exact (AlgHom.congr_fun (path_comulHom hst hU _ _ _) h).trans
        (AlgHom.congr_fun (path_comulHom hst hU _ _ _) h).symm)
    (by
      refine AlgHom.ext fun h ↦ ?_
      refine (Algebra.TensorProduct.lid (U.obj point) (U.obj two)).injective ?_
      have hz : ∀ z, Algebra.TensorProduct.lid (U.obj point) (U.obj two)
          (Algebra.TensorProduct.map (unitHom hst) (AlgHom.id (U.obj point) (U.obj two)) z) =
            path hst (0 : two) (0 : two) (1 : two) z := by
        intro z
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul a b => simp [path, edgeHom_self, edgeHom_zero_one, Algebra.smul_def]
        | add x y hx hy => simp only [map_add, hx, hy]
      refine (hz _).trans ?_
      refine (AlgHom.congr_fun (path_comulHom hst hU _ _ _) h).trans ?_
      rw [edgeHom_zero_one]
      simp)
    (by
      refine AlgHom.ext fun h ↦ ?_
      refine (Algebra.TensorProduct.rid (U.obj point) (U.obj point) (U.obj two)).injective ?_
      have hz : ∀ z, Algebra.TensorProduct.rid (U.obj point) (U.obj point) (U.obj two)
          (Algebra.TensorProduct.map (AlgHom.id (U.obj point) (U.obj two)) (unitHom hst) z) =
            path hst (0 : two) (1 : two) (1 : two) z := by
        intro z
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul a b => simp [path, edgeHom_self, edgeHom_zero_one, Algebra.smul_def, mul_comm]
        | add x y hx hy => simp only [map_add, hx, hy]
      refine (hz _).trans ?_
      refine (AlgHom.congr_fun (path_comulHom hst hU _ _ _) h).trans ?_
      rw [edgeHom_zero_one]
      simp)

/-- The Hopf algebra of a group nerve. -/
@[instance_reducible]
noncomputable def hopfAlgebra : HopfAlgebra (U.obj point) (U.obj two) :=
  letI := bialgebra hst hU
  HopfAlgebra.ofAlgHom (edgeHom hst (1 : two) (0 : two))
    (by
      refine AlgHom.ext fun h ↦ ?_
      have hz : ∀ z, Algebra.TensorProduct.lift (edgeHom hst (1 : two) (0 : two))
          (AlgHom.id (U.obj point) (U.obj two)) (fun _ _ ↦ Commute.all _ _) z =
            path hst (1 : two) (0 : two) (1 : two) z := by
        intro z
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul a b => simp [path, edgeHom_zero_one]
        | add x y hx hy => simp only [map_add, hx, hy]
      refine (hz _).trans ?_
      change (path hst (1 : two) (0 : two) (1 : two)).comp (comulHom hst hU) h = _
      rw [path_comulHom]
      exact edgeHom_self hst _ h)
    (by
      refine AlgHom.ext fun h ↦ ?_
      have hz : ∀ z, Algebra.TensorProduct.lift (AlgHom.id (U.obj point) (U.obj two))
          (edgeHom hst (1 : two) (0 : two)) (fun _ _ ↦ Commute.all _ _) z =
            path hst (0 : two) (1 : two) (0 : two) z := by
        intro z
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul a b => simp [path, edgeHom_zero_one]
        | add x y hx hy => simp only [map_add, hx, hy]
      refine (hz _).trans ?_
      change (path hst (0 : two) (1 : two) (0 : two)).comp (comulHom hst hU) h = _
      rw [path_comulHom]
      exact edgeHom_self hst _ h)

end DerivedGeometry.SupportConditions.GroupNerve
