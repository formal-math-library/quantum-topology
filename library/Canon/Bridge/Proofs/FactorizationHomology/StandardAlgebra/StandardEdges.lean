import Canon.Bridge.Proofs.FactorizationHomology.StandardAlgebra.FibreValues
import Canon.PrTensor.AlgebraCells

/-!
# The tensor functors of comodules at the standard morphisms

* `FactorizationHomology.Bridge.isCocontinuousMultilinear_comodTensor`: the tensor product of
  comodules is cocontinuous and linear in each variable;
* `unitXi`, `mulXi`, `mulLeftXi`, `mulRightXi`, `unitLeftXi`, `unitRightXi`, `swapXi`: the
  representations of powers carry the standard morphisms to the standard morphisms of families.
-/

universe w

open CategoryTheory Limits MonoidalCategory PrTensor PrTensor.PrOp.Fam
open Canon (AlgebraicRep)
open Canon.AlgebraicRep (restrict tensorFunctor tensorMap)

noncomputable section

namespace FactorizationHomology.Bridge

variable (k : Type w) [Field k] (H : Type w) [CommRing H] [HopfAlgebra k H]

instance preservesColimits_tensorLeft_comod (V : Comod.{w, w, w} k H) :
    PreservesColimitsOfSize.{w, w} (MonoidalCategory.tensorLeft V) :=
  preservesColimits_of_natIso
    (F := comodToRep k H ⋙ (tensorFunctor _).obj ((comodToRep k H).obj V) ⋙ repToComod k H)
    (NatIso.ofComponents (fun W => (repToComod k H).mapIso (comodTensorIso k H V W).symm ≪≫
      ((comodRepEquivalence k H).unitIso.app (V ⊗ W)).symm)
      fun _ => Comod.hom_ext (TensorProduct.ext' fun _ _ => rfl))

instance preservesColimits_tensorRight_comod (W : Comod.{w, w, w} k H) :
    PreservesColimitsOfSize.{w, w} (MonoidalCategory.tensorRight W) :=
  preservesColimits_of_natIso
    (F := comodToRep k H ⋙ (tensorFunctor _).flip.obj ((comodToRep k H).obj W) ⋙ repToComod k H)
    (NatIso.ofComponents (fun V => (repToComod k H).mapIso (comodTensorIso k H V W).symm ≪≫
      ((comodRepEquivalence k H).unitIso.app (V ⊗ W)).symm)
      fun _ => Comod.hom_ext (TensorProduct.ext' fun _ _ => rfl))

theorem isCocontinuousMultilinear_comodTensor :
    IsCocontinuousMultilinear k (uncurry₂ (curriedTensor (comodPr k H).carrier)) :=
  isCocontinuousMultilinear_uncurry₂ (A := comodPr k H) (B := comodPr k H) (D := comodPr k H) _
    (fun b => ⟨inferInstanceAs (MonoidalCategory.tensorRight (b : Comod.{w, w, w} k H)).Additive,
      inferInstanceAs ((MonoidalCategory.tensorRight (b : Comod.{w, w, w} k H)).Linear k),
      inferInstanceAs (PreservesColimitsOfSize.{w, w}
        (MonoidalCategory.tensorRight (b : Comod.{w, w, w} k H)))⟩)
    fun a => ⟨inferInstanceAs (MonoidalCategory.tensorLeft (a : Comod.{w, w, w} k H)).Additive,
      inferInstanceAs ((MonoidalCategory.tensorLeft (a : Comod.{w, w, w} k H)).Linear k),
      inferInstanceAs (PreservesColimitsOfSize.{w, w}
        (MonoidalCategory.tensorLeft (a : Comod.{w, w, w} k H)))⟩

/-! ### The standard morphisms -/

/-- The morphism of standard objects with a given map of indices. -/
abbrev stdMor {n m : Fin 4} (α : Fin n.1 → Option (Fin m.1)) : stdTag.{w} n ⟶ stdTag m :=
  InducedCategory.homMk ⟨α, fun _ _ _ _ => PUnit.unit⟩

/-- A morphism of standard objects is given by its map of indices. -/
theorem eq_stdMor {n m : Fin 4} (f : stdTag.{w} n ⟶ stdTag m) : f = stdMor f.hom.index :=
  InducedCategory.hom_ext (CompFam.Hom.ext rfl fun _ _ _ _ _ => rfl)

/-- No member to the only one. -/
abbrev unitM : stdTag.{w} 0 ⟶ stdTag 1 := stdMor (n := 0) (m := 1) fun i => i.elim0
/-- Two members to the only one. -/
abbrev mulM : stdTag.{w} 2 ⟶ stdTag 1 := stdMor (n := 2) (m := 1) fun _ => some (0 : Fin 1)
/-- The first two of three members to the first of two. -/
abbrev mulLeftM : stdTag.{w} 3 ⟶ stdTag 2 :=
  stdMor (n := 3) (m := 2) (![some 0, some 0, some 1] : Fin 3 → Option (Fin 2))
/-- The last two of three members to the second of two. -/
abbrev mulRightM : stdTag.{w} 3 ⟶ stdTag 2 :=
  stdMor (n := 3) (m := 2) (![some 0, some 1, some 1] : Fin 3 → Option (Fin 2))
/-- One member to the second of two. -/
abbrev unitLeftM : stdTag.{w} 1 ⟶ stdTag 2 := stdMor (n := 1) (m := 2) fun _ => some (1 : Fin 2)
/-- One member to the first of two. -/
abbrev unitRightM : stdTag.{w} 1 ⟶ stdTag 2 := stdMor (n := 1) (m := 2) fun _ => some (0 : Fin 2)
/-- Two members exchanged. -/
abbrev swapM : stdTag.{w} 2 ⟶ stdTag 2 :=
  stdMor (n := 2) (m := 2) (![some 1, some 0] : Fin 2 → Option (Fin 2))

/-- An isomorphism between composites of morphisms of families, given by its components. -/
def cellOfComponents {X Y W Z : PrOp.Fam.{w} k} {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ W} {t : W ⟶ Z}
    (e : ∀ (x : X.total) (j : Fin Z.1), (Hom.functor g).obj ((Hom.functor f).obj x) j ≅
      (Hom.functor t).obj ((Hom.functor h).obj x) j)
    (he : ∀ {x y : X.total} (u : x ⟶ y) (j : Fin Z.1),
      (Hom.functor g).map ((Hom.functor f).map u) j ≫ (e y j).hom =
        (e x j).hom ≫ (Hom.functor t).map ((Hom.functor h).map u) j)
    (hi : ∀ o, g.1.1 (f.1.1 o) = t.1.1 (h.1.1 o)) : f ≫ g ⟶ h ≫ t :=
  ⟨NatIso.ofComponents (fun x => Pi.isoMk (e x)) fun u => funext (he u), funext hi⟩

theorem natural_trans {A : Type*} [Category A] {p p' q q' r r' : A} {a : p ⟶ p'} {b : q ⟶ q'}
    {c : r ⟶ r'} {e : p ⟶ q} {e' : p' ⟶ q'} {t : q ⟶ r} {t' : q' ⟶ r'} (h : a ≫ e' = e ≫ b)
    (h' : b ≫ t' = t ≫ c) : a ≫ e' ≫ t' = (e ≫ t) ≫ c := by
  rw [Category.assoc, ← h', reassoc_of% h]

theorem natural_trivial {A : Type*} [Category A] {p p' q r : A} {a : p ⟶ p'} {e : p ⟶ q}
    {e' : p' ⟶ q} {t : q ⟶ r} {c : r ⟶ r} (h : a ≫ e' = e) (hc : c = 𝟙 r) :
    a ≫ e' ≫ t = (e ≫ t) ≫ c := by
  rw [hc, Category.comp_id, reassoc_of% h]

/-- The representations of a family of comodules at a standard object. -/
abbrev toReps (n : Fin 4) (x : (stdValue k H (stdTag.{w} n)).total) :
    (repFam k H (stdComp.{w} n.1)).total :=
  (Hom.functor (stdTo k H (stdTag n))).obj x

/-- The maps of representations of a map of families of comodules at a standard object. -/
abbrev toRepsMap (n : Fin 4) {x y : (stdValue k H (stdTag.{w} n)).total} (u : x ⟶ y) :
    toReps k H n x ⟶ toReps k H n y :=
  (Hom.functor (stdTo k H (stdTag n))).map u

/-- The representations send no object, to the unit. -/
def unitXi : stdTo k H (stdTag 0) ≫ repHom k H unitM.hom ⟶
    unitHom (comodPr k H) ≫ stdTo k H (stdTag 1) :=
  cellOfComponents k (fun x j => match j with
      | ⟨0, _⟩ => emptyFibre k H unitM.hom (toReps k H 0 x)
          (j := (⟨0, by decide⟩ : Fin 1)) rfl ≪≫ powTrivial k H)
    (fun {x y} u j => match j with
      | ⟨0, _⟩ => (natural_trivial (emptyFibre_naturality k H unitM.hom _
          (j := (⟨0, by decide⟩ : Fin 1)) (toRepsMap k H 0 u) rfl) ((toPow k H).map_id _) :))
    fun o => match o with
      | none => by with_unfolding_all rfl

/-- The representations send two objects, to their tensor product. -/
def mulXi : stdTo k H (stdTag 2) ≫ repHom k H mulM.hom ⟶
    tensorHom (comodPr k H) (isCocontinuousMultilinear_comodTensor k H) ≫
      stdTo k H (stdTag 1) :=
  cellOfComponents k (fun x j => match j with
      | ⟨0, _⟩ => pairFibre k H mulM.hom (toReps k H 2 x)
          (j := (⟨0, by decide⟩ : Fin 1))
          ⟨⟨0, by decide⟩, rfl⟩ ⟨⟨1, by decide⟩, rfl⟩ rfl ≪≫
            powTensor k H (x (0 : Fin 2)) (x (1 : Fin 2)))
    (fun {x y} u j => match j with
      | ⟨0, _⟩ => (natural_trans (pairFibre_naturality k H mulM.hom _
          (j := (⟨0, by decide⟩ : Fin 1)) (toRepsMap k H 2 u)
          ⟨⟨0, by decide⟩, rfl⟩ ⟨⟨1, by decide⟩, rfl⟩ rfl)
          (powTensor_naturality k H (u (0 : Fin 2)) (u (1 : Fin 2))) :))
    fun o => match o with
      | none => by with_unfolding_all rfl
      | some ⟨0, _⟩ => by with_unfolding_all rfl
      | some ⟨1, _⟩ => by with_unfolding_all rfl

/-- The representations send the first two of three objects, to their tensor product. -/
def mulLeftXi : stdTo k H (stdTag 3) ≫ repHom k H mulLeftM.hom ⟶
    tensorLeftHom (comodPr k H) (isCocontinuousMultilinear_comodTensor k H) ≫
      stdTo k H (stdTag 2) :=
  cellOfComponents k (fun x j => match j with
      | ⟨0, _⟩ => pairFibre k H mulLeftM.hom (toReps k H 3 x)
          (j := (⟨0, by decide⟩ : Fin 2))
          ⟨⟨0, by decide⟩, rfl⟩ ⟨⟨1, by decide⟩, rfl⟩ rfl ≪≫
            powTensor k H (x (0 : Fin 3)) (x (1 : Fin 3))
      | ⟨1, _⟩ => singleFibre k H mulLeftM.hom (toReps k H 3 x)
          (j := (⟨1, by decide⟩ : Fin 2))
          ⟨⟨2, by decide⟩, rfl⟩ rfl)
    (fun {x y} u j => match j with
      | ⟨0, _⟩ => (natural_trans (pairFibre_naturality k H mulLeftM.hom _
          (j := (⟨0, by decide⟩ : Fin 2)) (toRepsMap k H 3 u)
          ⟨⟨0, by decide⟩, rfl⟩ ⟨⟨1, by decide⟩, rfl⟩ rfl)
          (powTensor_naturality k H (u (0 : Fin 3)) (u (1 : Fin 3))) :)
      | ⟨1, _⟩ => (singleFibre_naturality k H mulLeftM.hom _
          (j := (⟨1, by decide⟩ : Fin 2)) (toRepsMap k H 3 u) ⟨⟨2, by decide⟩, rfl⟩ rfl :))
    fun o => match o with
      | none => by with_unfolding_all rfl
      | some ⟨0, _⟩ => by with_unfolding_all rfl
      | some ⟨1, _⟩ => by with_unfolding_all rfl
      | some ⟨2, _⟩ => by with_unfolding_all rfl

/-- The representations send the last two of three objects, to their tensor product. -/
def mulRightXi : stdTo k H (stdTag 3) ≫ repHom k H mulRightM.hom ⟶
    tensorRightHom (comodPr k H) (isCocontinuousMultilinear_comodTensor k H) ≫
      stdTo k H (stdTag 2) :=
  cellOfComponents k (fun x j => match j with
      | ⟨0, _⟩ => singleFibre k H mulRightM.hom (toReps k H 3 x)
          (j := (⟨0, by decide⟩ : Fin 2))
          ⟨⟨0, by decide⟩, rfl⟩ rfl
      | ⟨1, _⟩ => pairFibre k H mulRightM.hom (toReps k H 3 x)
          (j := (⟨1, by decide⟩ : Fin 2))
          ⟨⟨1, by decide⟩, rfl⟩ ⟨⟨2, by decide⟩, rfl⟩ rfl ≪≫
            powTensor k H (x (1 : Fin 3)) (x (2 : Fin 3)))
    (fun {x y} u j => match j with
      | ⟨0, _⟩ => (singleFibre_naturality k H mulRightM.hom _
          (j := (⟨0, by decide⟩ : Fin 2)) (toRepsMap k H 3 u) ⟨⟨0, by decide⟩, rfl⟩ rfl :)
      | ⟨1, _⟩ => (natural_trans (pairFibre_naturality k H mulRightM.hom _
          (j := (⟨1, by decide⟩ : Fin 2)) (toRepsMap k H 3 u)
          ⟨⟨1, by decide⟩, rfl⟩ ⟨⟨2, by decide⟩, rfl⟩ rfl)
          (powTensor_naturality k H (u (1 : Fin 3)) (u (2 : Fin 3))) :))
    fun o => match o with
      | none => by with_unfolding_all rfl
      | some ⟨0, _⟩ => by with_unfolding_all rfl
      | some ⟨1, _⟩ => by with_unfolding_all rfl
      | some ⟨2, _⟩ => by with_unfolding_all rfl

/-- The representations send an object, to the unit and itself. -/
def unitLeftXi : stdTo k H (stdTag 1) ≫ repHom k H unitLeftM.hom ⟶
    unitLeftHom (comodPr k H) ≫ stdTo k H (stdTag 2) :=
  cellOfComponents k (fun x j => match j with
      | ⟨0, _⟩ => emptyFibre k H unitLeftM.hom (toReps k H 1 x)
          (j := (⟨0, by decide⟩ : Fin 2)) rfl ≪≫ powTrivial k H
      | ⟨1, _⟩ => singleFibre k H unitLeftM.hom (toReps k H 1 x)
          (j := (⟨1, by decide⟩ : Fin 2))
          ⟨⟨0, by decide⟩, rfl⟩ rfl)
    (fun {x y} u j => match j with
      | ⟨0, _⟩ => (natural_trivial (emptyFibre_naturality k H unitLeftM.hom _
          (j := (⟨0, by decide⟩ : Fin 2)) (toRepsMap k H 1 u) rfl) ((toPow k H).map_id _) :)
      | ⟨1, _⟩ => (singleFibre_naturality k H unitLeftM.hom _
          (j := (⟨1, by decide⟩ : Fin 2)) (toRepsMap k H 1 u) ⟨⟨0, by decide⟩, rfl⟩ rfl :))
    fun o => match o with
      | none => by with_unfolding_all rfl
      | some ⟨0, _⟩ => by with_unfolding_all rfl

/-- The representations send an object, to itself and the unit. -/
def unitRightXi : stdTo k H (stdTag 1) ≫ repHom k H unitRightM.hom ⟶
    unitRightHom (comodPr k H) ≫ stdTo k H (stdTag 2) :=
  cellOfComponents k (fun x j => match j with
      | ⟨0, _⟩ => singleFibre k H unitRightM.hom (toReps k H 1 x)
          (j := (⟨0, by decide⟩ : Fin 2))
          ⟨⟨0, by decide⟩, rfl⟩ rfl
      | ⟨1, _⟩ => emptyFibre k H unitRightM.hom (toReps k H 1 x)
          (j := (⟨1, by decide⟩ : Fin 2)) rfl ≪≫ powTrivial k H)
    (fun {x y} u j => match j with
      | ⟨0, _⟩ => (singleFibre_naturality k H unitRightM.hom _
          (j := (⟨0, by decide⟩ : Fin 2)) (toRepsMap k H 1 u) ⟨⟨0, by decide⟩, rfl⟩ rfl :)
      | ⟨1, _⟩ => (natural_trivial (emptyFibre_naturality k H unitRightM.hom _
          (j := (⟨1, by decide⟩ : Fin 2)) (toRepsMap k H 1 u) rfl) ((toPow k H).map_id _) :))
    fun o => match o with
      | none => by with_unfolding_all rfl
      | some ⟨0, _⟩ => by with_unfolding_all rfl

/-- The representations send two objects, exchanged. -/
def swapXi : stdTo k H (stdTag 2) ≫ repHom k H swapM.hom ⟶
    Hom.swap (comodPr k H) (comodPr k H) ≫ stdTo k H (stdTag 2) :=
  cellOfComponents k (fun x j => match j with
      | ⟨0, _⟩ => (singleFibre k H swapM.hom (toReps k H 2 x)
          (j := (⟨0, by decide⟩ : Fin 2)) ⟨⟨1, by decide⟩, rfl⟩ rfl :)
      | ⟨1, _⟩ => (singleFibre k H swapM.hom (toReps k H 2 x)
          (j := (⟨1, by decide⟩ : Fin 2)) ⟨⟨0, by decide⟩, rfl⟩ rfl :))
    (fun {x y} u j => match j with
      | ⟨0, _⟩ => (singleFibre_naturality k H swapM.hom _
          (j := (⟨0, by decide⟩ : Fin 2)) (toRepsMap k H 2 u) ⟨⟨1, by decide⟩, rfl⟩ rfl :)
      | ⟨1, _⟩ => (singleFibre_naturality k H swapM.hom _
          (j := (⟨1, by decide⟩ : Fin 2)) (toRepsMap k H 2 u) ⟨⟨0, by decide⟩, rfl⟩ rfl :))
    fun o => match o with
      | none => by with_unfolding_all rfl
      | some ⟨0, _⟩ => by with_unfolding_all rfl
      | some ⟨1, _⟩ => by with_unfolding_all rfl

end FactorizationHomology.Bridge

end
