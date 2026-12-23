/-
Density of the pure tensors of a Deligne box and of the generator of its unit category.
-/
import Canon.CategoryTheory.Bicategory.Linear.DeligneMonoidal
import Canon.Lemmas.DeligneProduct.SumDense
import Canon.Lemmas.TensorCat.RetractExtension

/-!
# Linear functors are determined on pure tensors and on the unit

For any `DeligneBox`, the functor of pure tensors is dense for linear functors, hence so are the
triple pure tensors; for any `DeligneSymMonBicat`, so are the generator of the unit category and
the pure tensors with that generator as a factor.
-/

universe w v u u₁ u₂ u₃

open CategoryTheory CategoryTheory.Limits TensorProduct

namespace TensorCat

variable {k : Type w} [Field k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D]
  {E : Type u} [Category.{v} E] [Preadditive E] [Linear k E] {T : C × D ⥤ E}

/-- The functor of pure tensors of an idempotent complete Deligne product is dense. -/
theorem IsKaroubiDeligneProduct.isLinearDense (h : IsKaroubiDeligneProduct k T) :
    IsLinearDense k T := by
  intro A _ _ _ F G _ _ _ _
  refine bijective_whiskerLeft_of_retract T F G (fun Z => ?_) fun τ a b φ => ?_
  · obtain ⟨n, X, Y, into, back, hsum⟩ := h.exists_retract Z
    exact ⟨n, fun i => (X i, Y i), into, back, hsum⟩
  · obtain ⟨e, he⟩ := h.exists_homEquiv a.1 b.1 a.2 b.2
    obtain ⟨t, rfl⟩ := e.surjective φ
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul f g => rw [he]; exact τ.naturality (Prod.mkHom f g)
    | add s t hs ht =>
      rw [map_add, F.map_add, G.map_add, Preadditive.add_comp, Preadditive.comp_add, hs, ht]

/-- The functor of pure tensors of an idempotent complete Deligne product is bilinear. -/
theorem IsKaroubiDeligneProduct.isBilinearCurried (h : IsKaroubiDeligneProduct k T) :
    IsBilinearCurried k (Functor.curry.obj T) where
  add_left {x x'} f f' y := by
    obtain ⟨e, he⟩ := h.exists_homEquiv x x' y y
    change T.map (Prod.mkHom (f + f') (𝟙 y)) = _
    rw [← he, TensorProduct.add_tmul, map_add, he, he]
    rfl
  smul_left {x x'} a f y := by
    obtain ⟨e, he⟩ := h.exists_homEquiv x x' y y
    change T.map (Prod.mkHom (a • f) (𝟙 y)) = _
    rw [← he, ← TensorProduct.smul_tmul', map_smul, he]
    rfl
  add_right x {y y'} g g' := by
    obtain ⟨e, he⟩ := h.exists_homEquiv x x y y'
    change T.map (Prod.mkHom (𝟙 x) (g + g')) = _
    rw [← he, TensorProduct.tmul_add, map_add, he, he]
    rfl
  smul_right x {y y'} a g := by
    obtain ⟨e, he⟩ := h.exists_homEquiv x x y y'
    change T.map (Prod.mkHom (𝟙 x) (a • g)) = _
    rw [← he, TensorProduct.tmul_smul, map_smul, he]
    rfl

end TensorCat

namespace CategoryTheory.FinSemisimpleLinCat

open Bicategory TensorCat
open scoped CategoryTheory.Prod

variable {k : Type w} [Field k]

/-- The triple pure tensors `(x ⊠ y) ⊠ z` of a Deligne box are dense. -/
theorem DeligneBox.isLinearDense_triple {S : TensorAssociator (FinSemisimpleLinCat.{w, v, u} k)}
    (B : DeligneBox S) (C D E : FinSemisimpleLinCat.{w, v, u} k) :
    IsLinearDense k ((B.box C D).prod (𝟭 E.carrier) ⋙ B.box (S.tensorObj C D) E) :=
  have := (B.isDeligneProduct (S.tensorObj C D) E).isBilinearCurried
  (B.isDeligneProduct (S.tensorObj C D) E).isLinearDense.prod
    (B.isDeligneProduct C D).isLinearDense IsLinearDense.id

variable (V : DeligneSymMonBicat.{w, v, u} k)

/-- The generator of the unit category is dense. -/
theorem DeligneSymMonBicat.isLinearDense_unitObj :
    IsLinearDense k (Functor.fromPUnit.{v} V.unitObj) := by
  intro A _ _ _ F G _ _ _ _
  refine bijective_whiskerLeft_of_retract _ F G (fun Z => ?_) fun τ a b φ => ?_
  · obtain ⟨n, b, ⟨hb⟩, ⟨e⟩⟩ := V.unitObj_generates Z
    refine ⟨n, fun _ => ⟨⟨⟩⟩, fun i => e.inv ≫ b.π i, fun i => b.ι i ≫ e.hom, ?_⟩
    have h := congrArg (fun t => e.inv ≫ t ≫ e.hom) (IsBilimit.total hb)
    simpa [Preadditive.sum_comp, Preadditive.comp_sum] using h
  · obtain ⟨⟨⟩⟩ := a
    obtain ⟨⟨⟩⟩ := b
    obtain ⟨c, rfl⟩ := V.unitObj_scalar.2 φ
    simp only [Functor.fromPUnit, Functor.const_obj_obj, F.map_smul, G.map_smul, F.map_id, G.map_id,
      Linear.smul_comp, Linear.comp_smul]
    exact congrArg (c • ·) ((Category.id_comp _).trans (Category.comp_id _).symm)

/-- The pure tensors `1 ⊠ x` are dense. -/
theorem DeligneSymMonBicat.isLinearDense_left (C : FinSemisimpleLinCat.{w, v, u} k) :
    IsLinearDense k (Prod.sectR V.unitObj C.carrier ⋙ V.box.box V.monoidal.tensorUnit.unit C) := by
  have := (V.box.isDeligneProduct V.monoidal.tensorUnit.unit C).isBilinearCurried
  have hd := (V.box.isDeligneProduct V.monoidal.tensorUnit.unit C).isLinearDense.prod
    V.isLinearDense_unitObj (IsLinearDense.id (k := k) (C := C.carrier))
  intro A _ _ _ F G _ _ _ _
  refine ⟨fun α β h => hd.ext fun ⟨⟨⟨⟩⟩, y⟩ => congrArg (fun t => NatTrans.app t y) h, fun τ => ?_⟩
  refine ⟨hd.lift { app := fun p => τ.app p.2, naturality := ?_ }, ?_⟩
  · rintro ⟨⟨⟨⟩⟩, y⟩ ⟨⟨⟨⟩⟩, y'⟩ f
    exact τ.naturality f.2
  · ext y
    exact hd.lift_app _ (⟨⟨⟩⟩, y)

/-- The pure tensors `x ⊠ 1` are dense. -/
theorem DeligneSymMonBicat.isLinearDense_right (C : FinSemisimpleLinCat.{w, v, u} k) :
    IsLinearDense k (Prod.sectL C.carrier V.unitObj ⋙ V.box.box C V.monoidal.tensorUnit.unit) := by
  have := (V.box.isDeligneProduct C V.monoidal.tensorUnit.unit).isBilinearCurried
  have hd := (V.box.isDeligneProduct C V.monoidal.tensorUnit.unit).isLinearDense.prod
    (IsLinearDense.id (k := k) (C := C.carrier)) V.isLinearDense_unitObj
  intro A _ _ _ F G _ _ _ _
  refine ⟨fun α β h => hd.ext fun ⟨y, ⟨⟨⟩⟩⟩ => congrArg (fun t => NatTrans.app t y) h, fun τ => ?_⟩
  refine ⟨hd.lift { app := fun p => τ.app p.1, naturality := ?_ }, ?_⟩
  · rintro ⟨y, ⟨⟨⟩⟩⟩ ⟨y', ⟨⟨⟩⟩⟩ f
    exact τ.naturality f.1
  · ext y
    exact hd.lift_app _ (y, ⟨⟨⟩⟩)

end CategoryTheory.FinSemisimpleLinCat
