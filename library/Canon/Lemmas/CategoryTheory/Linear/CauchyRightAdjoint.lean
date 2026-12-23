/-
The Cauchy completion of a small linear category is the category of the profunctors from the point
that have a right adjoint.
-/
import Canon.Lemmas.CategoryTheory.Linear.CauchyCompactProjective
import Mathlib.CategoryTheory.Limits.Shapes.End

/-!
# The Cauchy completion by profunctors with a right adjoint

Let `C` be a small `k`-linear category. A linear presheaf `F` on `C` is a profunctor from the point
to `C`, and a linear copresheaf `G` is a profunctor from `C` to the point. The composite of `F` and
`G` is the `k`-module `∫^c F(c) ⊗ G(c)`, and that of `G` and `F` is `(a, c) ↦ F(a) ⊗ G(c)`. So `G`
is a right adjoint of `F` by a unit, an element of `∫^c F(c) ⊗ G(c)`, and a counit, bilinear maps
`F(a) × G(c) → C(a, c)` natural in `a` and `c`, that satisfy the two triangle identities.

A presheaf has a right adjoint if and only if it is compact projective: the unit is a finite sum of
elements `p ⊗ q`, and these give a retraction of a finite sum of representable presheaves onto `F`.
Therefore the Cauchy completion, defined by idempotent matrices, is the category of the presheaves
that have a right adjoint as profunctors.

## Main definitions and results

* `CategoryTheory.Linear.RightAdjoint k F`: a right adjoint of the profunctor `F`.
* `CategoryTheory.Linear.hasRightAdjoint_eq_isCompactProjective`
* `CategoryTheory.cauchyCompletion.exists_equivalence_hasRightAdjoint`
-/

noncomputable section

universe w

namespace CategoryTheory

open Limits MonoidalCategory Opposite TensorProduct

namespace Linear

variable (k : Type w) [CommRing k] {C : Type w} [SmallCategory C] [Preadditive C] [Linear k C]

/-- The bifunctor `(a, c) ↦ F(a) ⊗ G(c)` of a presheaf `F` and a copresheaf `G`. -/
def tensorBifunctor (F : LeftModule k C) (G : RightModule k C) : Cᵒᵖ ⥤ C ⥤ ModuleCat.{w} k :=
  F.obj ⋙ curriedTensor (ModuleCat.{w} k) ⋙ (Functor.whiskeringLeft C _ _).obj G.obj

/-- A counit for the profunctors `F` from the point to `C` and `G` from `C` to the point: bilinear
maps `F(a) × G(c) → C(a, c)` that are natural in `a` and in `c`. -/
structure PointCounit (F : LeftModule k C) (G : RightModule k C) where
  /-- The bilinear map `F(a) × G(c) → C(a, c)`. -/
  app (a c : C) : F.obj.obj (op a) →ₗ[k] G.obj.obj c →ₗ[k] (a ⟶ c)
  map_left {a b : C} (f : a ⟶ b) (c : C) (x : F.obj.obj (op b)) (y : G.obj.obj c) :
    app a c ((F.obj.map f.op).hom x) y = f ≫ app b c x y
  map_right (a : C) {c d : C} (g : c ⟶ d) (x : F.obj.obj (op a)) (y : G.obj.obj c) :
    app a d x ((G.obj.map g).hom y) = app a c x y ≫ g

namespace PointCounit

variable {k} {F : LeftModule k C} {G : RightModule k C} (ε : PointCounit k F G)

/-- The map `F(c) ⊗ G(c) → F(a)` that `x ∈ F(a)` gives: it sends `p ⊗ q` to `F(ε(x, q))(p)`. -/
def leftApp (a : C) (x : F.obj.obj (op a)) (c : C) :
    ((tensorBifunctor k F G).obj (op c)).obj c ⟶ F.obj.obj (op a) :=
  ModuleCat.ofHom (TensorProduct.lift (LinearMap.mk₂ k
    (fun (p : F.obj.obj (op c)) (q : G.obj.obj c) => (F.obj.map (ε.app a c x q).op).hom p)
    (fun _ _ _ => map_add _ _ _) (fun _ _ _ => map_smul _ _ _)
    (fun p q q' => by rw [map_add, LeftModule.map_add_op]; rfl)
    (fun r p q => by rw [map_smul, LeftModule.map_smul_op]; rfl)))

/-- The map `F(a) ⊗ G(a) → G(c)` that `y ∈ G(c)` gives: it sends `p ⊗ q` to `G(ε(p, y))(q)`. -/
def rightApp (c : C) (y : G.obj.obj c) (a : C) :
    ((tensorBifunctor k F G).obj (op a)).obj a ⟶ G.obj.obj c :=
  ModuleCat.ofHom (TensorProduct.lift (LinearMap.mk₂ k
    (fun (p : F.obj.obj (op a)) (q : G.obj.obj a) => (G.obj.map (ε.app a c p y)).hom q)
    (fun p p' q => by
      have h := G.property (1 : k) (ε.app a c p y) (ε.app a c p' y)
      rw [one_smul, one_smul] at h
      rw [map_add, LinearMap.add_apply, h]
      rfl)
    (fun r p q => by
      have h := G.property r (ε.app a c p y) 0
      have h0 := G.property (1 : k) (0 : a ⟶ c) 0
      rw [one_smul, one_smul, add_zero, left_eq_add] at h0
      rw [h0, add_zero, add_zero] at h
      rw [map_smul, LinearMap.smul_apply, h]
      rfl)
    (fun _ _ _ => map_add _ _ _) (fun _ _ _ => map_smul _ _ _)))

/-- The maps `leftApp` are compatible with the morphisms of `C`. -/
theorem leftApp_condition (a : C) (x : F.obj.obj (op a)) ⦃i j : C⦄ (g : i ⟶ j) :
    ((tensorBifunctor k F G).map g.op).app i ≫ ε.leftApp a x i =
      ((tensorBifunctor k F G).obj (op j)).map g ≫ ε.leftApp a x j := by
  refine ModuleCat.MonoidalCategory.tensor_ext fun (p : F.obj.obj (op j)) (q : G.obj.obj i) => ?_
  change (F.obj.map (ε.app a i x q).op).hom ((F.obj.map g.op).hom p) =
    (F.obj.map (ε.app a j x ((G.obj.map g).hom q)).op).hom p
  rw [ε.map_right, op_comp, Functor.map_comp]
  rfl

/-- The maps `rightApp` are compatible with the morphisms of `C`. -/
theorem rightApp_condition (c : C) (y : G.obj.obj c) ⦃i j : C⦄ (g : i ⟶ j) :
    ((tensorBifunctor k F G).map g.op).app i ≫ ε.rightApp c y i =
      ((tensorBifunctor k F G).obj (op j)).map g ≫ ε.rightApp c y j := by
  refine ModuleCat.MonoidalCategory.tensor_ext fun (p : F.obj.obj (op j)) (q : G.obj.obj i) => ?_
  change (G.obj.map (ε.app i c ((F.obj.map g.op).hom p) y)).hom q =
    (G.obj.map (ε.app j c p y)).hom ((G.obj.map g).hom q)
  rw [ε.map_left, Functor.map_comp]
  rfl

/-- The map `∫^c F(c) ⊗ G(c) → F(a)` that `x ∈ F(a)` gives: it sends `p ⊗ q` to `F(ε(x, q))(p)`. -/
def left (a : C) (x : F.obj.obj (op a)) : coend (tensorBifunctor k F G) ⟶ F.obj.obj (op a) :=
  coend.desc (ε.leftApp a x) (ε.leftApp_condition a x)

/-- The map `∫^a F(a) ⊗ G(a) → G(c)` that `y ∈ G(c)` gives: it sends `p ⊗ q` to `G(ε(p, y))(q)`. -/
def right (c : C) (y : G.obj.obj c) : coend (tensorBifunctor k F G) ⟶ G.obj.obj c :=
  coend.desc (ε.rightApp c y) (ε.rightApp_condition c y)

/-- The value of `left` at a pure tensor. -/
theorem left_ι (a : C) (x : F.obj.obj (op a)) (c : C) (p : F.obj.obj (op c)) (q : G.obj.obj c) :
    (ε.left a x).hom ((coend.ι (tensorBifunctor k F G) c).hom (p ⊗ₜ[k] q)) =
      (F.obj.map (ε.app a c x q).op).hom p :=
  congrArg (fun f => f.hom (p ⊗ₜ[k] q))
    (coend.ι_desc (ε.leftApp a x) (ε.leftApp_condition a x) c)

/-- The value of `right` at a pure tensor. -/
theorem right_ι (c : C) (y : G.obj.obj c) (a : C) (p : F.obj.obj (op a)) (q : G.obj.obj a) :
    (ε.right c y).hom ((coend.ι (tensorBifunctor k F G) a).hom (p ⊗ₜ[k] q)) =
      (G.obj.map (ε.app a c p y)).hom q :=
  congrArg (fun f => f.hom (p ⊗ₜ[k] q))
    (coend.ι_desc (ε.rightApp c y) (ε.rightApp_condition c y) a)

end PointCounit

/-- A right adjoint of the linear presheaf `F`, as a profunctor from the point to `C`: a copresheaf
with a unit, an element of the composite `∫^c F(c) ⊗ G(c)`, and a counit that satisfy the two
triangle identities. -/
structure RightAdjoint (F : LeftModule k C) where
  /-- The right adjoint, a profunctor from `C` to the point. -/
  dual : RightModule k C
  /-- The counit, from the composite of `dual` and `F` to the identity profunctor of `C`. -/
  counit : PointCounit k F dual
  /-- The unit, from the identity profunctor of the point to the composite of `F` and `dual`. -/
  unit : (coend (tensorBifunctor k F dual) : ModuleCat.{w} k)
  left_triangle (a : C) (x : F.obj.obj (op a)) : (counit.left a x).hom unit = x
  right_triangle (c : C) (y : dual.obj.obj c) : (counit.right c y).hom unit = y

variable (C) in
/-- The property of a linear presheaf to have a right adjoint as a profunctor from the point. -/
def HasRightAdjoint : ObjectProperty (LeftModule k C) := fun F => Nonempty (RightAdjoint k F)

variable {k}

/-- Every element of the composite `∫^c F(c) ⊗ G(c)` is a finite sum of elements `p ⊗ q`. -/
theorem exists_coend_eq_sum (F : LeftModule k C) (G : RightModule k C)
    (u : (coend (tensorBifunctor k F G) : ModuleCat.{w} k)) :
    ∃ (n : ℕ) (z : Fin n → C) (p : ∀ i, F.obj.obj (op (z i))) (q : ∀ i, G.obj.obj (z i)),
      u = ∑ i, (coend.ι (tensorBifunctor k F G) (z i)).hom (p i ⊗ₜ[k] q i) := by
  let T : Type w := Σ c : C, F.obj.obj (op c) × G.obj.obj c
  let e (t : T) : (coend (tensorBifunctor k F G) : ModuleCat.{w} k) :=
    (coend.ι (tensorBifunctor k F G) t.1).hom (t.2.1 ⊗ₜ[k] t.2.2)
  let N : Submodule k (coend (tensorBifunctor k F G) : ModuleCat.{w} k) :=
    Submodule.span k (Set.range e)
  have hN : ModuleCat.ofHom N.mkQ = 0 := coend.hom_ext fun c => by
    refine ModuleCat.MonoidalCategory.tensor_ext fun (p : F.obj.obj (op c)) (q : G.obj.obj c) => ?_
    exact (Submodule.Quotient.mk_eq_zero N).2 (Submodule.subset_span ⟨⟨c, p, q⟩, rfl⟩)
  have hu : u ∈ N := (Submodule.Quotient.mk_eq_zero N).1 (congrArg (fun f => f.hom u) hN)
  obtain ⟨n, r, g, hg⟩ := Submodule.mem_span_set'.1 hu
  choose t ht using fun i => (g i).2
  refine ⟨n, fun i => (t i).1, fun i => r i • (t i).2.1, fun i => (t i).2.2, ?_⟩
  rw [← hg]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← ht i]
  exact (map_smul (coend.ι (tensorBifunctor k F G) (t i).1).hom (r i)
    ((t i).2.1 ⊗ₜ[k] (t i).2.2)).symm

/-- The value of a sum of morphisms of presheaves at an element. -/
theorem sum_hom_app {F G : LeftModule k C} {ι : Type*} [Fintype ι] (f : ι → (F ⟶ G)) (a : C)
    (x : F.obj.obj (op a)) :
    ((∑ i, f i : F ⟶ G).hom.app (op a)).hom x = ∑ i, ((f i).hom.app (op a)).hom x :=
  map_sum (AddMonoidHom.mk' (fun γ : F ⟶ G => (γ.hom.app (op a)).hom x) fun _ _ => rfl) f _

/-- A presheaf that has a right adjoint as a profunctor is compact projective. -/
theorem RightAdjoint.isCompactProjective {F : LeftModule k C} (R : RightAdjoint k F) :
    IsCompactProjective k F := by
  obtain ⟨n, z, p, q, hu⟩ := exists_coend_eq_sum F R.dual R.unit
  let v (i : Fin n) : F ⟶ (yonedaModule k C).obj (z i) := ObjectProperty.homMk
    { app := fun a => ModuleCat.ofHom
        { toFun := fun x : F.obj.obj a => (R.counit.app a.unop (z i) x (q i) : a.unop ⟶ z i)
          map_add' := fun x y => by rw [map_add]; rfl
          map_smul' := fun r x => by rw [map_smul]; rfl }
      naturality := fun a b f => ModuleCat.hom_ext (LinearMap.ext fun x =>
        R.counit.map_left f.unop (z i) x (q i)) }
  refine isCompactProjective_of_sum (fun i => (yonedaModule k C).obj (z i))
    (fun i => isCompactProjective_yonedaModule k (z i)) (fun i => yonedaModuleDesc F (p i)) v
    (ObjectProperty.hom_ext _ (NatTrans.ext (funext fun a => ModuleCat.hom_ext
      (LinearMap.ext fun (x : F.obj.obj (op a.unop)) => ?_))))
  refine (sum_hom_app _ a.unop x).trans (Eq.trans ?_ (R.left_triangle a.unop x))
  rw [hu, map_sum]
  exact Finset.sum_congr rfl fun i _ => (R.counit.left_ι a.unop x (z i) (p i) (q i)).symm

/-- A compact projective presheaf has a right adjoint as a profunctor: the copresheaf of its
morphisms to the representable presheaves. -/
theorem IsCompactProjective.hasRightAdjoint {F : LeftModule k C} (hF : IsCompactProjective k F) :
    HasRightAdjoint k C F := by
  obtain ⟨ι, _, z, v, u, hs⟩ := cauchyCompletion.exists_sum_comp_eq_id_of_isCompactProjective k F hF
  let G : RightModule k C := ⟨yonedaModule k C ⋙ (linearCoyoneda k (LeftModule k C)).obj (op F),
    fun a c r f g => ModuleCat.hom_ext (LinearMap.ext fun (φ : F ⟶ (yonedaModule k C).obj a) =>
      ObjectProperty.hom_ext _ (NatTrans.ext (funext fun b => ModuleCat.hom_ext
        (LinearMap.ext fun x => by
          let h : b.unop ⟶ a := (φ.hom.app b).hom x
          change h ≫ (r • f + g) = r • (h ≫ f) + h ≫ g
          rw [Preadditive.comp_add, Linear.comp_smul]))))⟩
  let ε : PointCounit k F G :=
    { app := fun a c => LinearMap.mk₂ k
        (fun (x : F.obj.obj (op a)) (φ : F ⟶ (yonedaModule k C).obj c) =>
          ((φ.hom.app (op a)).hom x : a ⟶ c))
        (fun _ _ _ => map_add _ _ _) (fun _ _ _ => map_smul _ _ _)
        (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      map_left := fun f c x φ => congrArg (fun γ => γ.hom x) (φ.hom.naturality f.op)
      map_right := fun a c d g x φ => rfl }
  refine ⟨G, ε, ∑ i, (coend.ι (tensorBifunctor k F G) (z i)).hom
    (((u i).hom.app (op (z i))).hom (𝟙 (z i)) ⊗ₜ[k] v i), fun a x => ?_, fun c φ => ?_⟩
  · rw [map_sum]
    refine (Finset.sum_congr rfl fun i _ => (ε.left_ι a x (z i) _ (v i)).trans ?_).trans
      ((sum_hom_app (fun i => v i ≫ u i) a x).symm.trans
        (congrArg (fun γ => (γ.hom.app (op a)).hom x) hs))
    let h : a ⟶ z i := ((v i).hom.app (op a)).hom x
    exact (congrArg (fun γ => γ.hom (𝟙 (z i))) ((u i).hom.naturality h.op)).symm.trans
      (congrArg ((u i).hom.app (op a)).hom (Category.comp_id h))
  · rw [map_sum]
    refine (Finset.sum_congr rfl fun i _ => (ε.right_ι c φ (z i) _ (v i)).trans ?_).trans
      ((Preadditive.sum_comp Finset.univ (fun i => v i ≫ u i) φ).symm.trans
        ((congrArg (· ≫ φ) hs).trans (Category.id_comp φ)))
    refine Eq.trans ?_ (Category.assoc (v i) (u i) φ).symm
    refine congrArg (v i ≫ ·) (ObjectProperty.hom_ext _ (NatTrans.ext (funext fun a =>
      ModuleCat.hom_ext (LinearMap.ext fun (h : a.unop ⟶ z i) => ?_))))
    have h₁ := congrArg (fun γ => γ.hom (𝟙 (z i))) ((u i ≫ φ).hom.naturality h.op)
    exact h₁.symm.trans (congrArg ((u i ≫ φ).hom.app a).hom (Category.comp_id h))

variable (k C) in
/-- A presheaf has a right adjoint as a profunctor if and only if it is compact projective. -/
theorem hasRightAdjoint_eq_isCompactProjective :
    HasRightAdjoint k C = IsCompactProjective k (X := LeftModule k C) :=
  funext fun _ => propext ⟨fun ⟨R⟩ => R.isCompactProjective, fun h => h.hasRightAdjoint⟩

end Linear

namespace cauchyCompletion

variable (k : Type w) [CommRing k] (C : Type w) [SmallCategory C] [Preadditive C] [Linear k C]

/-- **The two definitions of the Cauchy completion agree**: the category of idempotent matrices over
a small linear category `C` is the category of the profunctors from the point to `C` that have a
right adjoint, compatibly with the inclusions of `C`. -/
theorem exists_equivalence_hasRightAdjoint :
    ∃ e : cauchyCompletion k C ≌ (Linear.HasRightAdjoint k C).FullSubcategory,
      e.functor.Additive ∧
        Nonempty (incl k C ⋙ e.functor ⋙ (Linear.HasRightAdjoint k C).ι ≅
          Linear.yonedaModule k C) := by
  rw [Linear.hasRightAdjoint_eq_isCompactProjective]
  exact ⟨(compactProjectiveFunctor k C).asEquivalence,
    inferInstanceAs (compactProjectiveFunctor k C).Additive,
    ⟨NatIso.ofComponents (restrictedYonedaInclIso k C) fun {x y} f => by
      have h : (restrictedYonedaInclIso k C x).inv ≫ (restrictedYoneda k C).map ((incl k C).map f) =
          (Linear.yonedaModule k C).map f ≫ (restrictedYonedaInclIso k C y).inv :=
        ObjectProperty.hom_ext _ (NatTrans.ext (funext fun a => ModuleCat.hom_ext
          (LinearMap.ext fun g => ((incl k C).map_comp g f).symm)))
      exact (Iso.inv_comp_eq _).1 ((Category.assoc _ _ _).symm.trans ((Iso.eq_comp_inv _).1 h))⟩⟩

end cauchyCompletion

end CategoryTheory
