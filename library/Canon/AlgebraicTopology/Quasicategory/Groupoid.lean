import Canon.AlgebraicTopology.Quasicategory.CommMon


open CategoryTheory

namespace FinBasedSet

structure FinSetOver (S : FinBasedSet) : Type where
  card : ℕ
  label : Fin card → S.obj.X

namespace FinSetOver

variable {S T : FinBasedSet}

def support (x : FinSetOver S) : Set (Fin x.card) :=
  {i | x.label i ≠ S.obj.point}

@[ext]
structure Hom (x y : FinSetOver S) : Type where
  equiv : x.support ≃ y.support
  label_equiv : ∀ i, y.label (equiv i).1 = x.label i.1

instance : Category (FinSetOver S) where
  Hom := Hom
  id _ := ⟨Equiv.refl _, fun _ => rfl⟩
  comp φ ψ := ⟨φ.equiv.trans ψ.equiv, fun i => (ψ.label_equiv _).trans (φ.label_equiv i)⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

def map (f : S ⟶ T) : FinSetOver S ⥤ FinSetOver T where
  obj x := ⟨x.card, fun i => f.hom.toFun (x.label i)⟩
  map {x y} φ :=
    have sub : ∀ (z : FinSetOver S) (i : Fin z.card),
        i ∈ support (⟨z.card, fun i => f.hom.toFun (z.label i)⟩ : FinSetOver T) →
          i ∈ z.support := fun z i hi => by
      simp only [support, Set.mem_ofPred_eq] at *
      aesop (add simp Pointed.Hom.map_point)
    { equiv :=
        { toFun := fun i => ⟨(φ.equiv ⟨i.1, sub x i.1 i.2⟩).1, by
            intro hc
            exact i.2 ((congrArg f.hom.toFun (φ.label_equiv _)).symm.trans hc)⟩
          invFun := fun j => ⟨(φ.equiv.symm ⟨j.1, sub y j.1 j.2⟩).1, by
            intro hc
            refine j.2 (Eq.trans (congrArg f.hom.toFun ?_) hc)
            rw [← φ.label_equiv, Equiv.apply_symm_apply]⟩
          left_inv := fun i => Subtype.ext (by simp)
          right_inv := fun j => Subtype.ext (by simp) }
      label_equiv := fun i => congrArg f.hom.toFun (φ.label_equiv _) }
  map_id _ := rfl
  map_comp _ _ := rfl

end FinSetOver

def finSetBij : FinBasedSet ⥤ SSet.{0} where
  obj S := nerve (FinSetOver S)
  map f := nerveMap (FinSetOver.map f)
  map_id _ := rfl
  map_comp _ _ := rfl

end FinBasedSet
