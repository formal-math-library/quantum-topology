/-
The Deligne product as lists of pairs, with the extension of bilinear functors.
-/
import Canon.Lemmas.CategoryTheory.FinSum
import Canon.TensorCat.Deligne
import Canon.TensorCat.DeligneProduct
import Mathlib.CategoryTheory.Functor.Currying
import Mathlib.CategoryTheory.Limits.FunctorCategory.Finite
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Preadditive.FunctorCategory

/-!
# Bilinear functors and the category of lists of pairs

For `k`-linear categories `C` and `D` the category `DeligneSum k C D` has the finite lists of
pairs `(x, y)` as objects and the matrices of elements of `Hom ⊗ₖ Hom` as morphisms.  A bilinear
functor of two variables `B : C ⥤ D ⥤ E`, with values in a category with finite biproducts,
extends to `DeligneSum.extend B`, whose composite with the functor of one-member lists is `B` on
the nose.  The target `E` may itself be a functor category, so trilinear functors extend too.
-/

open CategoryTheory CategoryTheory.Limits TensorProduct

universe w v v' u u₁ u₂ u' u₃

namespace TensorCat

/-- The category of finite lists of pairs of objects, with matrices of tensors of morphisms. -/
abbrev DeligneSum (k : Type w) (C : Type u₁) (D : Type u₂) : Type max u₁ u₂ :=
  FinSum (LinearProduct k C D)

/-- A functor of two variables, in curried form, is bilinear on morphisms: it is linear in each
variable. -/
class IsBilinearCurried (k : Type w) [Field k] {C : Type u₁} [Category.{v} C] [Preadditive C]
    [Linear k C] {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D] {E : Type u'}
    [Category.{v'} E] [Preadditive E] [Linear k E] (B : C ⥤ D ⥤ E) : Prop where
  /-- Additivity in the first variable. -/
  add_left {x x' : C} (f f' : x ⟶ x') (y : D) :
    (B.map (f + f')).app y = (B.map f).app y + (B.map f').app y
  /-- Homogeneity in the first variable. -/
  smul_left {x x' : C} (a : k) (f : x ⟶ x') (y : D) : (B.map (a • f)).app y = a • (B.map f).app y
  /-- Additivity in the second variable. -/
  add_right (x : C) {y y' : D} (g g' : y ⟶ y') :
    (B.obj x).map (g + g') = (B.obj x).map g + (B.obj x).map g'
  /-- Homogeneity in the second variable. -/
  smul_right (x : C) {y y' : D} (a : k) (g : y ⟶ y') : (B.obj x).map (a • g) = a • (B.obj x).map g

namespace IsBilinearCurried

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D]
  {E : Type u'} [Category.{v'} E] [Preadditive E] [Linear k E]
  (B : C ⥤ D ⥤ E) [IsBilinearCurried k B]

instance flip : IsBilinearCurried k B.flip where
  add_left g g' x := add_right (k := k) (B := B) x g g'
  smul_left a g x := smul_right (k := k) (B := B) x a g
  add_right y _ _ f f' := add_left (k := k) (B := B) f f' y
  smul_right y _ _ a f := smul_left (k := k) (B := B) a f y

include k in
theorem additive_obj (x : C) : (B.obj x).Additive := ⟨add_right (k := k) x _ _⟩

theorem linear_obj (x : C) : (B.obj x).Linear k := ⟨fun g a => smul_right x a g⟩

include k in
theorem additive : B.Additive :=
  ⟨fun {_ _ f f'} => NatTrans.ext (funext fun y => add_left (k := k) f f' y)⟩

theorem linear : B.Linear k :=
  ⟨fun f a => NatTrans.ext (funext fun y => smul_left a f y)⟩

/-- The bilinear map on morphisms of a bilinear functor. -/
def mapBilin (x x' : C) (y y' : D) :
    (x ⟶ x') →ₗ[k] (y ⟶ y') →ₗ[k] ((B.obj x).obj y ⟶ (B.obj x').obj y') :=
  LinearMap.mk₂ k (fun f g => (B.map f).app y ≫ (B.obj x').map g)
    (fun f f' g => by rw [add_left (k := k), Preadditive.add_comp])
    (fun a f g => by rw [smul_left, Linear.smul_comp])
    (fun f g g' => by rw [add_right (k := k), Preadditive.comp_add])
    (fun a f g => by rw [smul_right, Linear.comp_smul])

/-- The linear functor out of the linear product of a bilinear functor. -/
def linearExtend : LinearProduct k C D ⥤ E where
  obj p := (B.obj p.1).obj p.2
  map {p q} t := TensorProduct.lift (mapBilin B p.1 q.1 p.2 q.2) t
  map_id p := by
    rw [LinearProduct.id_eq]
    change (B.map (𝟙 p.1)).app p.2 ≫ (B.obj p.1).map (𝟙 p.2) = _
    simp
  map_comp {p q r} s t := by
    induction s using LinearProduct.hom_induction with
    | add s s' hs hs' => simp only [Preadditive.add_comp, map_add, hs, hs']
    | homMk f g =>
      induction t using LinearProduct.hom_induction with
      | add t t' ht ht' => simp only [Preadditive.comp_add, map_add, ht, ht']
      | homMk f' g' =>
        change (B.map (f ≫ f')).app p.2 ≫ (B.obj r.1).map (g ≫ g') =
          ((B.map f).app p.2 ≫ (B.obj q.1).map g) ≫ (B.map f').app q.2 ≫ (B.obj r.1).map g'
        simp

theorem linearExtend_map_homMk {p q : LinearProduct k C D} (f : p.1 ⟶ q.1) (g : p.2 ⟶ q.2) :
    (linearExtend (k := k) B).map (LinearProduct.homMk f g) = (B.map f).app p.2 ≫ (B.obj q.1).map g :=
  rfl

instance linearExtend_additive : (linearExtend (k := k) B).Additive where
  map_add {p q s t} := (TensorProduct.lift (mapBilin B p.1 q.1 p.2 q.2)).map_add s t

instance linearExtend_linear : (linearExtend (k := k) B).Linear k where
  map_smul {p q} s a := (TensorProduct.lift (mapBilin B p.1 q.1 p.2 q.2)).map_smul a s

end IsBilinearCurried

namespace DeligneSum

variable (k : Type w) [Field k] (C : Type u₁) [Category.{v} C] [Preadditive C] [Linear k C]
  (D : Type u₂) [Category.{v} D] [Preadditive D] [Linear k D]

/-- The pair functor to the linear product. -/
def pair : C × D ⥤ LinearProduct k C D where
  obj p := (p.1, p.2)
  map {p q} f := LinearProduct.homMk (p := (p.1, p.2)) (q := (q.1, q.2)) f.1 f.2
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The functor `(x, y) ↦ x ⊠ y` of one-member lists. -/
noncomputable def box : C × D ⥤ DeligneSum k C D :=
  pair k C D ⋙ FinSum.embedding (LinearProduct k C D)

/-- The functor `x ↦ y ↦ x ⊠ y`. -/
noncomputable def boxCurried : C ⥤ D ⥤ DeligneSum k C D :=
  Functor.curry.obj (box k C D)

instance boxCurried_bilinear : IsBilinearCurried k (boxCurried k C D) where
  add_left {x x'} f f' y := by
    exact (congrArg (FinSum.embedding (LinearProduct k C D)).map
      (LinearProduct.homMk_add_left (p := (x, y)) (q := (x', y)) f f' (𝟙 y))).trans
        (FinSum.embedding (LinearProduct k C D)).map_add
  smul_left {x x'} a f y := by
    exact (congrArg (FinSum.embedding (LinearProduct k C D)).map
      (LinearProduct.homMk_smul_left (p := (x, y)) (q := (x', y)) a f (𝟙 y))).trans
        ((FinSum.embedding (LinearProduct k C D)).map_smul _ _)
  add_right x {y y'} g g' := by
    exact (congrArg (FinSum.embedding (LinearProduct k C D)).map
      (LinearProduct.homMk_add_right (p := (x, y)) (q := (x, y')) (𝟙 x) g g')).trans
        (FinSum.embedding (LinearProduct k C D)).map_add
  smul_right x {y y'} a g := by
    exact (congrArg (FinSum.embedding (LinearProduct k C D)).map
      (LinearProduct.homMk_smul_right (p := (x, y)) (q := (x, y')) a (𝟙 x) g)).trans
        ((FinSum.embedding (LinearProduct k C D)).map_smul _ _)

/-- The lists of pairs are the Deligne product. -/
theorem isDeligneProduct_box : IsDeligneProduct k (box k C D) where
  hasFiniteBiproducts := inferInstance
  exists_homEquiv X X' Y Y' := by
    let p : LinearProduct k C D := (X, Y)
    let q : LinearProduct k C D := (X', Y')
    exact ⟨LinearEquiv.ofBijective
      ((FinSum.embedding (LinearProduct k C D)).mapLinearMap k (X := p) (Y := q))
      ⟨(FinSum.embedding (LinearProduct k C D)).map_injective,
        (FinSum.embedding (LinearProduct k C D)).map_surjective⟩,
      fun _ _ => rfl⟩
  exists_biproduct M := by
    obtain ⟨b, hb⟩ := FinSum.exists_bicone_single M
    exact ⟨M.length, fun i => (M.X i).1, fun i => (M.X i).2, b, hb⟩

variable {k C D} {E : Type u'} [Category.{v'} E] [Preadditive E] [Linear k E]
  [HasFiniteBiproducts E] (B : C ⥤ D ⥤ E) [IsBilinearCurried k B]

/-- The extension of a bilinear functor to the lists of pairs. -/
noncomputable def extend : DeligneSum k C D ⥤ E :=
  FinSum.lift (IsBilinearCurried.linearExtend (k := k) B)

instance extend_additive : (extend (k := k) B).Additive :=
  FinSum.lift_additive _

instance extend_linear : (extend (k := k) B).Linear k :=
  FinSum.lift_linear _

/-- The extension takes `B`'s values at the one-member lists. -/
theorem extend_obj_box (x : C) (y : D) :
    (extend (k := k) B).obj ((box k C D).obj (x, y)) = (B.obj x).obj y :=
  rfl

/-- The extension restricts to `B`. -/
theorem box_comp_extend : box k C D ⋙ extend (k := k) B = Functor.uncurry.obj B := by
  change pair k C D ⋙ FinSum.embedding (LinearProduct k C D) ⋙
      FinSum.lift (IsBilinearCurried.linearExtend (k := k) B) = _
  rw [FinSum.embedding_comp_lift]
  exact CategoryTheory.Functor.ext (fun _ => rfl) fun p q f =>
    ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The extension at a pair of morphisms. -/
theorem extend_map_box {x x' : C} {y y' : D} (f : x ⟶ x') (g : y ⟶ y') :
    (extend (k := k) B).map ((box k C D).map (Prod.mkHom f g)) = (B.map f).app y ≫ (B.obj x').map g := by
  have h := Functor.congr_hom (box_comp_extend (k := k) B) (X := (x, y)) (Y := (x', y'))
    (Prod.mkHom f g)
  exact h.trans ((Category.id_comp _).trans (Category.comp_id _))

end DeligneSum

section FunctorTarget

variable {k : Type w} [Field k] {A : Type u₁} [Category.{v} A] [Preadditive A] [Linear k A]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D]
  {E : Type u'} [Category.{v'} E] [Preadditive E] [Linear k E]

/-- Finite biproducts of a category of functors to a category with finite biproducts. -/
instance FinSum.hasFiniteBiproducts_functor [HasFiniteBiproducts E] :
    HasFiniteBiproducts (D ⥤ E) :=
  HasFiniteBiproducts.of_hasFiniteProducts

/-- A linear functor on lists with values in functors is bilinear as soon as its values at the
one-member lists are linear functors. -/
theorem isBilinearCurried_of_single (G : FinSum A ⥤ D ⥤ E) [G.Additive] [G.Linear k]
    (hadd : ∀ a, (G.obj ((FinSum.embedding A).obj a)).Additive)
    (hlin : ∀ a, (G.obj ((FinSum.embedding A).obj a)).Linear k) : IsBilinearCurried k G := by
  have hsum : ∀ (M : FinSum A) {y y' : D} (g : y ⟶ y'), ∃ (p : ∀ i, M ⟶ _)
      (s : ∀ i, (FinSum.embedding A).obj (M.X i) ⟶ M),
      (∀ g : y ⟶ y', (G.obj M).map g = ∑ i, (G.map (p i)).app y ≫
        (G.obj ((FinSum.embedding A).obj (M.X i))).map g ≫ (G.map (s i)).app y') := by
    intro M y y' _
    obtain ⟨p, s, h⟩ := FinSum.exists_sum_eq_id M
    refine ⟨p, s, fun g => ?_⟩
    have h' : ∑ i, (G.map (p i)).app y' ≫ (G.map (s i)).app y' = 𝟙 _ := by
      have := congrArg (fun t => (G.map t).app y') h
      simpa [Functor.map_sum] using this
    rw [← Category.comp_id ((G.obj M).map g), ← h', Preadditive.comp_sum]
    exact Finset.sum_congr rfl fun i _ => NatTrans.naturality_assoc _ _ _
  refine ⟨fun f f' y => by rw [G.map_add]; rfl, fun a f y => by rw [G.map_smul]; rfl,
    fun M y y' g g' => ?_, fun M y y' a g => ?_⟩
  · obtain ⟨p, s, h⟩ := hsum M g
    rw [h, h, h, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      rw [(hadd (M.X i)).map_add, Preadditive.add_comp, Preadditive.comp_add]
  · obtain ⟨p, s, h⟩ := hsum M g
    rw [h, h, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [(hlin (M.X i)).map_smul, Linear.smul_comp, Linear.comp_smul]

variable {C : Type u₃} [Category.{v} C] [Preadditive C] [Linear k C]

/-- The extension of a trilinear functor is bilinear. -/
theorem isBilinearCurried_extend [HasFiniteBiproducts E] (B : A ⥤ D ⥤ C ⥤ E)
    [IsBilinearCurried k B] (hadd : ∀ x y, ((B.obj x).obj y).Additive)
    (hlin : ∀ x y, ((B.obj x).obj y).Linear k) :
    IsBilinearCurried k (DeligneSum.extend (k := k) B) :=
  isBilinearCurried_of_single _ (fun p => hadd p.1 p.2) (fun p => hlin p.1 p.2)

end FunctorTarget

end TensorCat
