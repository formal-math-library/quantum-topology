import Canon.Bridge.Proofs.FactorizationHomology.StandardAlgebra.FibreTensor
import Canon.Other.Proofs.Lemmas.AlgebraicGroup.RepColimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Pi.Basic

/-!
# Tensoring over a list, as a functor of all factors

* `Canon.AlgebraicRep.listTensorFunctor`: the tensor product over a list as a functor of the
  factors;
* `Canon.AlgebraicRep.cocontinuous_listTensorFunctor`: in one factor that occurs exactly once it
  is additive, linear and preserves colimits.
-/

open CategoryTheory Limits TensorProduct MonoidalCategory

noncomputable section

namespace Canon.AlgebraicRep

universe u v w₁ w₂

variable {k : Type u} [CommRing k] {G : CommAlgCat.{u} k ⥤ GrpCat.{u}} {ι : Type v}

/-- The tensor product over a list depends only on the factors at its members. -/
theorem listTensor_congr {X Y : ι → AlgebraicRep G} :
    ∀ {l : List ι}, (∀ i ∈ l, X i = Y i) → listTensor X l = listTensor Y l
  | [], _ => rfl
  | [i], h => h i (List.mem_singleton_self i)
  | i :: _ :: _, h => congrArg₂ tensor (h i List.mem_cons_self)
      (listTensor_congr fun m hm => h m (List.mem_cons_of_mem i hm))

/-- Maps of tensor products over a list that are identifications in every factor are
identifications. -/
theorem listTensorMap_eqToHom {X Y : ι → AlgebraicRep G} {f : ∀ i, X i ⟶ Y i} :
    ∀ {l : List ι} (h : ∀ i ∈ l, X i = Y i), (∀ i (hi : i ∈ l), f i = eqToHom (h i hi)) →
      listTensorMap f l = eqToHom (listTensor_congr h)
  | [], _, _ => rfl
  | [i], _, hf => hf i (List.mem_singleton_self i)
  | i :: j :: l, h, hf => by
    have aux : ∀ {A A' B B' : AlgebraicRep G} (p : A = A') (q : B = B'),
        tensorMap (eqToHom p) (eqToHom q) = eqToHom (congrArg₂ tensor p q) := by
      intro A A' B B' p q
      subst p q
      exact hom_ext TensorProduct.map_id
    change tensorMap (f i) (listTensorMap f (j :: l)) = _
    rw [hf i List.mem_cons_self, listTensorMap_eqToHom (fun m hm => h m
      (List.mem_cons_of_mem i hm)) fun m hm => hf m (List.mem_cons_of_mem i hm)]
    exact aux _ _

variable (G) in
/-- The tensor product over a list as a functor of the factors. -/
@[simps]
def listTensorFunctor (l : List ι) : (ι → AlgebraicRep G) ⥤ AlgebraicRep G where
  obj X := listTensor X l
  map f := listTensorMap f l
  map_id X := listTensorMap_id X l
  map_comp f g := listTensorMap_comp f g l

/-- Tensoring with a fixed representation on the right preserves colimits. -/
instance preservesColimits_tensorRight (W : AlgebraicRep G) :
    PreservesColimitsOfSize.{u, u} ((tensorFunctor G).flip.obj W) := by
  have : PreservesColimitsOfSize.{u, u} (MonoidalCategory.tensorRight W.module) :=
    preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight W.module)
  have : PreservesColimitsOfSize.{u, u}
      ((tensorFunctor G).flip.obj W ⋙ forgetAction G) :=
    preservesColimits_of_natIso
      (F := forgetAction G ⋙ MonoidalCategory.tensorRight W.module)
      (NatIso.ofComponents (fun _ => Iso.refl _) fun f =>
        ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl))
  exact preservesColimits_of_reflects_of_preserves _ (forgetAction G)

/-- Tensoring with a fixed representation on the left preserves colimits. -/
instance preservesColimits_tensorLeft (V : AlgebraicRep G) :
    PreservesColimitsOfSize.{u, u} ((tensorFunctor G).obj V) := by
  have : PreservesColimitsOfSize.{u, u} ((tensorFunctor G).obj V ⋙ forgetAction G) :=
    preservesColimits_of_natIso
      (F := forgetAction G ⋙ MonoidalCategory.tensorLeft V.module)
      (NatIso.ofComponents (fun _ => Iso.refl _) fun f =>
        ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl))
  exact preservesColimits_of_reflects_of_preserves _ (forgetAction G)

variable {C : Type w₁} [Category.{w₂} C] [Preadditive C] [Linear k C]

/-- In one factor that occurs exactly once, the others being constant, tensoring over a list is
additive, linear and preserves colimits. -/
theorem cocontinuous_listTensorFunctor [DecidableEq ι] (F : ι → C ⥤ AlgebraicRep G) (i : ι)
    (h₁ : (F i).Additive) (h₂ : (F i).Linear k) (h₃ : PreservesColimitsOfSize.{u, u} (F i))
    (hc : ∀ j, j ≠ i → ∃ a, F j = (Functor.const C).obj a) :
    ∀ l : List ι, l.Nodup → i ∈ l →
      (Functor.pi' F ⋙ listTensorFunctor G l).Additive ∧
        (Functor.pi' F ⋙ listTensorFunctor G l).Linear k ∧
        PreservesColimitsOfSize.{u, u} (Functor.pi' F ⋙ listTensorFunctor G l) := by
  intro l
  induction l with
  | nil => exact fun _ h => absurd h List.not_mem_nil
  | cons j l ih =>
    intro hl hi
    obtain ⟨hj, hl'⟩ := List.nodup_cons.1 hl
    cases l with
    | nil =>
      obtain rfl : i = j := List.mem_singleton.1 hi
      have e : Functor.pi' F ⋙ listTensorFunctor G [i] = F i := rfl
      rw [e]
      exact ⟨h₁, h₂, h₃⟩
    | cons m l =>
      rcases List.mem_cons.1 hi with rfl | hi'
      · by_cases hC : Nonempty C
        · obtain ⟨x₀⟩ := hC
          let T := listTensor (fun n => (F n).obj x₀) (m :: l)
          have hobj : ∀ x y, ∀ n ∈ m :: l, (F n).obj x = (F n).obj y := fun x y n hn => by
            obtain ⟨a, ha⟩ := hc n fun e => hj (e ▸ hn)
            exact (Functor.congr_obj ha x).trans (Functor.congr_obj ha y).symm
          have hconst : ∀ {x y : C} (f : x ⟶ y),
              listTensorMap (fun n => (F n).map f) (m :: l) =
                eqToHom (listTensor_congr (hobj x y)) := fun {x y} f =>
            listTensorMap_eqToHom (hobj x y) fun n hn => by
              obtain ⟨a, ha⟩ := hc n fun e => hj (e ▸ hn)
              rw [Functor.congr_hom ha f]
              simp
          have hT : ∀ x, listTensor (fun n => (F n).obj x) (m :: l) = T := fun x =>
            listTensor_congr (hobj x x₀)
          have e : F i ⋙ (tensorFunctor G).flip.obj T ≅
              Functor.pi' F ⋙ listTensorFunctor G (i :: m :: l) :=
            NatIso.ofComponents (fun x => eqToIso (congrArg (tensor ((F i).obj x)) (hT x).symm))
              fun {x y} f => by
                have aux : ∀ {A A' B Bx By : AlgebraicRep G} (g : A ⟶ A') (_ : B = Bx)
                    (_ : B = By) (r : Bx = By) (hx : tensor A B = tensor A Bx)
                    (hy : tensor A' B = tensor A' By),
                    tensorMap g (𝟙 B) ≫ eqToHom hy = eqToHom hx ≫ tensorMap g (eqToHom r) := by
                  intro A A' B Bx By g px py r hx hy
                  subst px py
                  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
                change tensorMap ((F i).map f) (𝟙 T) ≫
                    eqToHom (congrArg (tensor ((F i).obj y)) (hT y).symm) =
                  eqToHom (congrArg (tensor ((F i).obj x)) (hT x).symm) ≫
                    tensorMap ((F i).map f) (listTensorMap (fun n => (F n).map f) (m :: l))
                rw [hconst f]
                exact aux _ (hT x).symm (hT y).symm _ _ _
          have : ((tensorFunctor G).flip.obj T).Additive :=
            ⟨fun {V V'} {f g} => hom_ext (TensorProduct.ext' fun _ _ => add_tmul _ _ _)⟩
          have : ((tensorFunctor G).flip.obj T).Linear k :=
            ⟨fun {V V'} f r => hom_ext (TensorProduct.ext' fun _ _ => (smul_tmul' _ _ _).symm)⟩
          have ha : (F i ⋙ (tensorFunctor G).flip.obj T).Additive := inferInstance
          have hlin : (F i ⋙ (tensorFunctor G).flip.obj T).Linear k := inferInstance
          exact ⟨Functor.additive_of_iso e, Functor.linear_of_iso k e,
            preservesColimits_of_natIso e⟩
        · have : IsEmpty C := not_nonempty_iff.1 hC
          exact ⟨⟨fun {x} => (IsEmpty.false x).elim⟩, ⟨fun {x} => (IsEmpty.false x).elim⟩,
            ⟨fun {J} _ => ⟨fun {K} => ⟨fun {c} _ => (IsEmpty.false c.pt).elim⟩⟩⟩⟩
      · have hne : j ≠ i := fun e => hj (e ▸ hi')
        obtain ⟨a, ha⟩ := hc j hne
        obtain ⟨iha, ihl, ihc⟩ := ih hl' hi'
        have haobj : ∀ x, (F j).obj x = a := fun x => Functor.congr_obj ha x
        have e : (Functor.pi' F ⋙ listTensorFunctor G (m :: l)) ⋙ (tensorFunctor G).obj a ≅
            Functor.pi' F ⋙ listTensorFunctor G (j :: m :: l) :=
          NatIso.ofComponents (fun x => eqToIso (congrArg
            (fun b => tensor b (listTensor (fun n => (F n).obj x) (m :: l))) (haobj x).symm))
            fun {x y} f => by
              have hm : (F j).map f = eqToHom ((haobj x).trans (haobj y).symm) := by
                rw [Functor.congr_hom ha f]
                simp
              have aux : ∀ {A Ax Ay D E : AlgebraicRep G} (g : D ⟶ E) (_ : A = Ax) (_ : A = Ay)
                  (r : Ax = Ay) (hx : tensor A D = tensor Ax D) (hy : tensor A E = tensor Ay E),
                  tensorMap (𝟙 A) g ≫ eqToHom hy = eqToHom hx ≫ tensorMap (eqToHom r) g := by
                intro A Ax Ay D E g px py r hx hy
                subst px py
                simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
              change tensorMap (𝟙 a) (listTensorMap (fun n => (F n).map f) (m :: l)) ≫
                  eqToHom (congrArg (fun b => tensor b (listTensor (fun n => (F n).obj y) (m :: l)))
                    (haobj y).symm) =
                eqToHom (congrArg (fun b => tensor b (listTensor (fun n => (F n).obj x) (m :: l)))
                    (haobj x).symm) ≫
                  tensorMap ((F j).map f) (listTensorMap (fun n => (F n).map f) (m :: l))
              rw [hm]
              exact aux _ (haobj x).symm (haobj y).symm _ _ _
        have : ((tensorFunctor G).obj a).Additive :=
          ⟨fun {V V'} {f g} => hom_ext (TensorProduct.ext' fun _ _ => tmul_add _ _ _)⟩
        have : ((tensorFunctor G).obj a).Linear k :=
          ⟨fun {V V'} f r => hom_ext (TensorProduct.ext' fun _ _ => tmul_smul _ _ _)⟩
        exact ⟨Functor.additive_of_iso e, Functor.linear_of_iso k e,
          preservesColimits_of_natIso e⟩

end Canon.AlgebraicRep

end
