/-
The extension of a sheaf on the trivial points to the whole character stack.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Stack.Cover
import Canon.Bridge.Proofs.FactorizationHomology.Stack.Descent
import Canon.CharacterStack.QCoh
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# Extending a sheaf from the trivial points

The value at a point of the character stack of a quasi-coherent sheaf on the prestack of
homomorphisms and conjugations is the module of the elements at the trivialisation over the
torsor whose images in all trivialisations do not depend on the map used.

## Main definitions

* `Stack.extend`: the quasi-coherent sheaf on the character stack;
* `Stack.extendMap`: its action on morphisms of sheaves.

## Main results

* `Stack.isScalarExtension_value`: the value at a point becomes the value at the trivialisation
  after extension of scalars.
-/

open AffineGroup CategoryTheory
open scoped TensorProduct

universe u v

noncomputable section

namespace FactorizationHomology.Bridge.Stack

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
variable {Γ : Type u} [Group Γ] {X : Type v} [TopologicalSpace X] [Unique (ZerothHomotopy X)]
  (e : ∀ c : ZerothHomotopy X, FundamentalGroup X c.out ≃* Γ)
  (N : (pointsStack k H Γ).QCoh)

variable {e} {y : (CharacterStack k H X).obj}

/-- The transition of a sheaf between two trivialisations. -/
def move (c c' : Cover e y) (f : c.point.ring ⟶ c'.point.ring) (hf : c.base ≫ f = c'.base) :
    N.module c.point →ₛₗ[f.hom.toRingHom] N.module c'.point :=
  N.map (c.arrow c' f hf)

theorem move_move (c c' c'' : Cover e y) (f : c.point.ring ⟶ c'.point.ring)
    (hf : c.base ≫ f = c'.base) (f' : c'.point.ring ⟶ c''.point.ring)
    (hf' : c'.base ≫ f' = c''.base) (m : N.module c.point) :
    move N c' c'' f' hf' (move N c c' f hf m) =
      move N c c'' (f ≫ f') (by rw [← Category.assoc, hf, hf']) m :=
  (N.map_comp _ _ m).symm.trans (congrArg (fun j => N.map j m) (Cover.arrow_comp f hf f' hf'))

theorem move_id (c : Cover e y) (m : N.module c.point) :
    move N c c (𝟙 _) (Category.comp_id _) m = m :=
  (congrArg (fun j => N.map j m) c.arrow_id).trans (N.map_id _ m)

theorem isScalarExtension_move (c c' : Cover e y) (f : c.point.ring ⟶ c'.point.ring)
    (hf : c.base ≫ f = c'.base) : IsScalarExtension (move N c c' f hf) :=
  N.cartesian (c.arrow c' f hf)

theorem move_congr {c c' : Cover e y} {f f' : c.point.ring ⟶ c'.point.ring} (h : f = f')
    (hf : c.base ≫ f = c'.base) (m : N.module c.point) :
    move N c c' f hf m = move N c c' f' (h ▸ hf) m := by
  subst h
  rfl

theorem move_pullback {y' : (CharacterStack k H X).obj} (ψ : y ⟶ y') (c c' : Cover e y')
    (f : c.point.ring ⟶ c'.point.ring) (hf : c.base ≫ f = c'.base) (m : N.module c.point) :
    move N (c.pullback ψ) (c'.pullback ψ) f (Cover.pullback_comp_base ψ f hf) m =
      move N c c' f hf m :=
  congrArg (fun j => N.map j m) (Cover.arrow_pullback ψ f hf)

variable (e) (y)

/-- The module at the trivialisation over the torsor, over the algebra of the point. -/
abbrev restrictedBase : ModuleCat.{u} y.1 :=
  (ModuleCat.restrictScalars (Cover.baseCover e y).base.hom.toRingHom).obj
    (N.module (Cover.baseCover e y).point)

/-- The elements whose images in every trivialisation do not depend on the map used. -/
def invariants : Submodule y.1 (restrictedBase e N y) where
  carrier := {m | ∀ (c : Cover e y) (f f' : (Cover.baseCover e y).point.ring ⟶ c.point.ring)
    (hf : (Cover.baseCover e y).base ≫ f = c.base)
    (hf' : (Cover.baseCover e y).base ≫ f' = c.base),
    move N _ c f hf m = move N _ c f' hf' m}
  add_mem' {a b} ha hb := fun c f f' hf hf' =>
    ((move N _ c f hf).map_add a b).trans
      ((congrArg₂ (· + ·) (ha c f f' hf hf') (hb c f f' hf hf')).trans
        ((move N _ c f' hf').map_add a b).symm)
  zero_mem' := fun c f f' hf hf' =>
    (map_zero (move N _ c f hf)).trans (map_zero (move N _ c f' hf')).symm
  smul_mem' r m hm := fun c f f' hf hf' => by
    have h : f.hom ((Cover.baseCover e y).base.hom r) = f'.hom ((Cover.baseCover e y).base.hom r) :=
      AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom (hf.trans hf'.symm)) r
    refine ((move N _ c f hf).map_smulₛₗ ((Cover.baseCover e y).base.hom r) m).trans ?_
    refine Eq.trans ?_
      ((move N _ c f' hf').map_smulₛₗ ((Cover.baseCover e y).base.hom r) m).symm
    exact congrArg₂ (· • ·) h (hm c f f' hf hf')

/-- The value at a point of the extension of the sheaf. -/
abbrev value : ModuleCat.{u} y.1 :=
  ModuleCat.of y.1 (invariants e N y)

/-- The inclusion of the value at a point in the module at the trivialisation over the torsor. -/
def inclusion :
    value e N y →ₛₗ[(Cover.baseCover e y).base.hom.toRingHom]
      N.module (Cover.baseCover e y).point where
  toFun m := m.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {e y}

/-- The image in a trivialisation of an element of the value at a point. -/
def eval (c : Cover e y) : value e N y →ₛₗ[c.base.hom.toRingHom] N.module c.point where
  toFun m := move N (Cover.baseCover e y) c (CommAlgCat.ofHom (c.sec default))
    (Cover.baseCover_comp c) m.1
  map_add' a b := (move N _ c _ (Cover.baseCover_comp c)).map_add a.1 b.1
  map_smul' r m :=
    ((move N _ c _ (Cover.baseCover_comp c)).map_smulₛₗ
      ((Cover.baseCover e y).base.hom r) m.1).trans
      (congrArg (· • _)
        (AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom (Cover.baseCover_comp c)) r))

theorem move_eq_eval (m : value e N y) (c : Cover e y)
    (f : (Cover.baseCover e y).point.ring ⟶ c.point.ring)
    (hf : (Cover.baseCover e y).base ≫ f = c.base) : move N _ c f hf m.1 = eval N c m :=
  m.2 c f _ hf _

theorem move_eval (m : value e N y) (c c' : Cover e y) (f : c.point.ring ⟶ c'.point.ring)
    (hf : c.base ≫ f = c'.base) : move N c c' f hf (eval N c m) = eval N c' m :=
  (move_move N _ c c' _ _ f hf m.1).trans (move_eq_eval N m c' _ _)

theorem eval_baseCover (m : value e N y) : eval N (Cover.baseCover e y) m = m.1 :=
  (move_eq_eval N m _ (𝟙 _) (Category.comp_id _)).symm.trans (move_id N _ m.1)

open Algebra.TensorProduct (includeLeft includeRight) in
variable (e y) in
/-- The value at a point becomes the module at the trivialisation over the torsor after
extension of scalars. -/
theorem isScalarExtension_value : IsScalarExtension (inclusion e N y) := by
  let R := y.1
  let B := (y.2 default).torsor.carrier
  let : Algebra R B := (y.2 default).torsor.str.toRingHom.toAlgebra
  have : IsScalarTower k R B :=
    IsScalarTower.of_algebraMap_eq fun c => ((y.2 default).torsor.str.commutes c).symm
  have hflat : Module.Flat R B :=
    (y.2 default).torsor.faithfullyFlat.flat
  let c₁ : Cover e y := Cover.baseCover e y
  let c₂ : Cover e y := Cover.ofSec e y (CommAlgCat.of k (B ⊗[R] B))
    ((includeLeft : B →ₐ[R] B ⊗[R] B).restrictScalars k)
  let c₃ : Cover e y := Cover.ofSec e y (CommAlgCat.of k ((B ⊗[R] B) ⊗[R] B))
    (((includeLeft : B ⊗[R] B →ₐ[R] (B ⊗[R] B) ⊗[R] B).comp
      (includeLeft : B →ₐ[R] B ⊗[R] B)).restrictScalars k)
  have b₁ : ∀ r, c₁.base.hom r = algebraMap R B r := fun r => rfl
  have b₂ : ∀ r, c₂.base.hom r = algebraMap R (B ⊗[R] B) r := fun r =>
    (includeLeft : B →ₐ[R] B ⊗[R] B).commutes r
  have b₃ : ∀ r, c₃.base.hom r = algebraMap R ((B ⊗[R] B) ⊗[R] B) r := fun r =>
    ((includeLeft : B ⊗[R] B →ₐ[R] (B ⊗[R] B) ⊗[R] B).comp
      (includeLeft : B →ₐ[R] B ⊗[R] B)).commutes r
  have h₁₂ : ∀ f : B →ₐ[R] B ⊗[R] B,
      c₁.base ≫ CommAlgCat.ofHom (f.restrictScalars k) = c₂.base := fun f =>
    CommAlgCat.hom_ext (AlgHom.ext fun r =>
      ((congrArg f (b₁ r)).trans (f.commutes r)).trans (b₂ r).symm)
  have h₁₃ : ∀ f : B →ₐ[R] (B ⊗[R] B) ⊗[R] B,
      c₁.base ≫ CommAlgCat.ofHom (f.restrictScalars k) = c₃.base := fun f =>
    CommAlgCat.hom_ext (AlgHom.ext fun r =>
      ((congrArg f (b₁ r)).trans (f.commutes r)).trans (b₃ r).symm)
  have h₂₃ : ∀ f : B ⊗[R] B →ₐ[R] (B ⊗[R] B) ⊗[R] B,
      c₂.base ≫ CommAlgCat.ofHom (f.restrictScalars k) = c₃.base := fun f =>
    CommAlgCat.hom_ext (AlgHom.ext fun r =>
      ((congrArg f (b₂ r)).trans (f.commutes r)).trans (b₃ r).symm)
  have h₂₁ : c₂.base ≫ CommAlgCat.ofHom
      ((Algebra.TensorProduct.lmul' R : B ⊗[R] B →ₐ[R] B).restrictScalars k) = c₁.base :=
    CommAlgCat.hom_ext (AlgHom.ext fun r =>
      ((congrArg (Algebra.TensorProduct.lmul' R : B ⊗[R] B →ₐ[R] B) (b₂ r)).trans
        ((Algebra.TensorProduct.lmul' R : B ⊗[R] B →ₐ[R] B).commutes r)).trans (b₁ r).symm)
  let N₁ : Type u := N.module c₁.point
  let N₂ : Type u := N.module c₂.point
  let N₃ : Type u := N.module c₃.point
  let : Module B N₁ := (N.module c₁.point).isModule
  let : Module (B ⊗[R] B) N₂ := (N.module c₂.point).isModule
  let : Module ((B ⊗[R] B) ⊗[R] B) N₃ := (N.module c₃.point).isModule
  let : Module R N₁ := (restrictedBase e N y).isModule
  have : IsScalarTower R B N₁ := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let M₁₂ (f : B →ₐ[R] B ⊗[R] B) :=
    move N c₁ c₂ (CommAlgCat.ofHom (f.restrictScalars k)) (h₁₂ f)
  let M₂₃ (f : B ⊗[R] B →ₐ[R] (B ⊗[R] B) ⊗[R] B) :=
    move N c₂ c₃ (CommAlgCat.ofHom (f.restrictScalars k)) (h₂₃ f)
  let M₁₃ (f : B →ₐ[R] (B ⊗[R] B) ⊗[R] B) :=
    move N c₁ c₃ (CommAlgCat.ofHom (f.restrictScalars k)) (h₁₃ f)
  let M₂₁ := move N c₂ c₁ (CommAlgCat.ofHom
    ((Algebra.TensorProduct.lmul' R : B ⊗[R] B →ₐ[R] B).restrictScalars k)) h₂₁
  let j₀ := M₁₂ includeLeft
  let j₁ := M₁₂ includeRight
  have hmem : ∀ m : N₁, m ∈ invariants e N y ↔ j₀ m = j₁ m := fun m =>
    ⟨fun hm => hm c₂ _ _ _ _, fun hm c f f' hf hf' => by
      let C := c.point.ring
      let : Algebra R C := c.base.hom.toRingHom.toAlgebra
      have : IsScalarTower k R C :=
        IsScalarTower.of_algebraMap_eq fun a => (c.base.hom.commutes a).symm
      let fR : B →ₐ[R] C :=
        { f.hom.toRingHom with
          commutes' := fun r => AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom hf) r }
      let fR' : B →ₐ[R] C :=
        { f'.hom.toRingHom with
          commutes' := fun r => AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom hf') r }
      let L : B ⊗[R] B →ₐ[R] C :=
        Algebra.TensorProduct.lift fR fR' fun _ _ => Commute.all _ _
      have hL : c₂.base ≫ CommAlgCat.ofHom (L.restrictScalars k) = c.base :=
        CommAlgCat.hom_ext (AlgHom.ext fun r =>
          ((congrArg L (b₂ r)).trans (L.commutes r)))
      have e₀ : CommAlgCat.ofHom ((includeLeft : B →ₐ[R] B ⊗[R] B).restrictScalars k) ≫
          CommAlgCat.ofHom (L.restrictScalars k) = f :=
        CommAlgCat.hom_ext (AlgHom.ext fun b => AlgHom.congr_fun
          (Algebra.TensorProduct.lift_comp_includeLeft fR fR' fun _ _ => Commute.all _ _) b)
      have e₁ : CommAlgCat.ofHom ((includeRight : B →ₐ[R] B ⊗[R] B).restrictScalars k) ≫
          CommAlgCat.ofHom (L.restrictScalars k) = f' :=
        CommAlgCat.hom_ext (AlgHom.ext fun b => AlgHom.congr_fun
          (Algebra.TensorProduct.lift_comp_includeRight fR fR' fun _ _ => Commute.all _ _) b)
      calc move N c₁ c f hf m = move N c₂ c _ hL (j₀ m) :=
            (move_congr N e₀.symm hf m).trans (move_move N c₁ c₂ c _ _ _ hL m).symm
        _ = move N c₂ c _ hL (j₁ m) := congrArg _ hm
        _ = move N c₁ c f' hf' m :=
            (move_move N c₁ c₂ c _ _ _ hL m).trans (move_congr N e₁ _ m)⟩
  have hcomp : ∀ (f : B →ₐ[R] B ⊗[R] B) (g : B ⊗[R] B →ₐ[R] (B ⊗[R] B) ⊗[R] B)
      (f' : B →ₐ[R] (B ⊗[R] B) ⊗[R] B), g.comp f = f' → ∀ n : N₁,
      M₂₃ g (M₁₂ f n) = M₁₃ f' n :=
    fun f g f' h n => (move_move N c₁ c₂ c₃ _ _ _ _ n).trans
      (move_congr N (CommAlgCat.hom_ext (AlgHom.ext fun b => AlgHom.congr_fun h b)) _ n)
  have hmul : ∀ f : B →ₐ[R] B ⊗[R] B,
      (Algebra.TensorProduct.lmul' R : B ⊗[R] B →ₐ[R] B).comp f = AlgHom.id R B → ∀ n : N₁,
      M₂₁ (M₁₂ f n) = n :=
    fun f h n => ((move_move N c₁ c₂ c₁ _ _ _ _ n).trans
      (move_congr N (f' := 𝟙 _) (CommAlgCat.hom_ext (AlgHom.ext fun b => AlgHom.congr_fun h b))
        _ n)).trans (move_id N c₁ n)
  let c₁₃ := ((includeLeft : B ⊗[R] B →ₐ[R] (B ⊗[R] B) ⊗[R] B).comp
    (includeLeft : B →ₐ[R] B ⊗[R] B))
  let c₁₃' := ((includeLeft : B ⊗[R] B →ₐ[R] (B ⊗[R] B) ⊗[R] B).comp
    (includeRight : B →ₐ[R] B ⊗[R] B))
  exact isScalarExtension_descent (R := R) (B := B) (N := N₁) (N₂ := N₂) (N₃ := N₃) j₀ j₁
    (isScalarExtension_move N c₁ c₂ _ (h₁₂ includeRight)) M₂₁
    (hmul _ (Algebra.TensorProduct.lmul'_comp_includeLeft))
    (hmul _ (Algebra.TensorProduct.lmul'_comp_includeRight))
    (fun n => M₁₃ c₁₃ n) (fun n => M₁₃ c₁₃' n) (M₁₃ includeRight)
    (isScalarExtension_move N c₁ c₃ _ (h₁₃ includeRight))
    (M₂₃ includeLeft) (M₂₃ (omitSecond R B)) (M₂₃ (omitFirst R B))
    (fun n => hcomp includeLeft includeLeft _ rfl n)
    (fun n => hcomp includeRight includeLeft _ rfl n)
    (fun n => hcomp includeLeft (omitSecond R B) _
      (Algebra.TensorProduct.map_comp_includeLeft _ _) n)
    (fun n => hcomp includeRight (omitSecond R B) _
      (Algebra.TensorProduct.map_comp_includeRight _ _) n)
    (fun n => hcomp includeLeft (omitFirst R B) _
      (Algebra.TensorProduct.map_comp_includeLeft _ _) n)
    (fun n => hcomp includeRight (omitFirst R B) _
      (Algebra.TensorProduct.map_comp_includeRight _ _) n)
    (invariants e N y) hmem (inclusion e N y) fun _ => rfl

/-- The image in every trivialisation is an extension of scalars of the value at a point. -/
theorem isScalarExtension_eval (c : Cover e y) : IsScalarExtension (eval N c) := by
  have : RingHomCompTriple (Cover.baseCover e y).base.hom.toRingHom
      (CommAlgCat.ofHom (c.sec default) : (Cover.baseCover e y).point.ring ⟶ _).hom.toRingHom
      c.base.hom.toRingHom :=
    ⟨congrArg AlgHom.toRingHom (c.sec_str default)⟩
  exact (isScalarExtension_value e N y).comp
    (g' := move N _ c _ (Cover.baseCover_comp c))
    (isScalarExtension_move N _ c _ (Cover.baseCover_comp c))

variable (e) in
/-- The restriction along a morphism of points. -/
def restrict {y y' : (CharacterStack k H X).obj} (ψ : y ⟶ y') :
    value e N y →ₛₗ[ψ.1.1.hom.toRingHom] value e N y' where
  toFun m := ⟨eval N ((Cover.baseCover e y').pullback ψ) m, fun c f f' hf hf' =>
    (move_pullback N ψ _ c f hf _).symm.trans
      (((move_eval N m ((Cover.baseCover e y').pullback ψ) (c.pullback ψ) f
            (Cover.pullback_comp_base ψ f hf)).trans
          (move_eval N m ((Cover.baseCover e y').pullback ψ) (c.pullback ψ) f'
            (Cover.pullback_comp_base ψ f' hf')).symm).trans
        (move_pullback N ψ _ c f' hf' _))⟩
  map_add' a b := Subtype.ext ((eval N _).map_add a b)
  map_smul' r m := Subtype.ext ((eval N _).map_smulₛₗ r m)

theorem eval_restrict {y y' : (CharacterStack k H X).obj} (ψ : y ⟶ y') (c : Cover e y')
    (m : value e N y) : eval N c (restrict e N ψ m) = eval N (c.pullback ψ) m :=
  (move_pullback N ψ _ c _ (Cover.baseCover_comp c) _).symm.trans
    (move_eval N m ((Cover.baseCover e y').pullback ψ) (c.pullback ψ) _
      (Cover.pullback_comp_base ψ _ (Cover.baseCover_comp c)))

variable (e) in
/-- The quasi-coherent sheaf on the character stack given by a sheaf on the trivial points. -/
def extend : (CharacterStack k H X).QCoh where
  module y := value e N y
  map ψ := restrict e N ψ
  map_id y m := Subtype.ext (eval_baseCover N m)
  map_comp {_ _ z} ψ ψ' m :=
    Subtype.ext (eval_restrict N ψ ((Cover.baseCover e z).pullback ψ') m).symm
  cartesian {y y'} ψ := by
    have : RingHomCompTriple ψ.1.1.hom.toRingHom
        (Cover.baseCover e y').base.hom.toRingHom
        ((Cover.baseCover e y').pullback ψ).base.hom.toRingHom := ⟨rfl⟩
    have hff : letI := (Cover.baseCover e y').base.hom.toRingHom.toAlgebra
        Module.FaithfullyFlat y'.1 (Cover.baseCover e y').point.ring :=
      (y'.2 default).torsor.faithfullyFlat
    exact IsScalarExtension.of_comp_faithfullyFlat (g := restrict e N ψ)
      (g' := inclusion e N y') hff (isScalarExtension_value e N y')
      (isScalarExtension_eval N ((Cover.baseCover e y').pullback ψ))

variable (e) in
/-- The map of extensions given by a map of sheaves. -/
def extendMap {N N' : (pointsStack k H Γ).QCoh} (α : N ⟶ N') : extend e N ⟶ extend e N' :=
  ⟨fun y =>
    { toFun := fun m => ⟨α.1 (Cover.baseCover e y).point m.1, fun c f f' hf hf' =>
        (α.2 _ m.1).symm.trans ((congrArg (α.1 c.point) (m.2 c f f' hf hf')).trans (α.2 _ m.1))⟩
      map_add' := fun a b => Subtype.ext ((α.1 _).map_add a.1 b.1)
      map_smul' := fun _ m => Subtype.ext ((α.1 _).map_smul _ m.1) },
    fun _ m => Subtype.ext (α.2 _ m.1)⟩

end FactorizationHomology.Bridge.Stack
