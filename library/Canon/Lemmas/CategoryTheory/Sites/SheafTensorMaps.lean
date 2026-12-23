import Mathlib.CategoryTheory.Sites.Monoidal

/-!
# Maps from tensor products of sheaves

The maps from the tensor product of two sheaves to a sheaf are the maps from the tensor product of
the underlying presheaves.

## Main definitions and results

* `SheafTensor.toTensor F G`: the map from the tensor product of the presheaves.
* `SheafTensor.bijective_toTensor_comp`: the bijection.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace SheafTensor

variable {C : Type*} [Category* C] {J : GrothendieckTopology C} {A : Type*} [Category* A]
  [HasWeakSheafify J A] [MonoidalCategory A] [(J.W (A := A)).IsMonoidal]

attribute [local instance] Sheaf.monoidalCategory

/-- The map from the tensor product of two sheaves as presheaves to the one as sheaves. -/
def toTensor (F G : Sheaf J A) : F.obj ⊗ G.obj ⟶ (F ⊗ G).obj :=
  let _ := (sheafificationAdjunction J A).rightAdjointLaxMonoidal
  Functor.LaxMonoidal.μ (sheafToPresheaf J A) F G

theorem toTensor_whiskerRight {F F' : Sheaf J A} (f : F ⟶ F') (G : Sheaf J A) :
    toTensor F G ≫ (f ▷ G).hom = f.hom ▷ G.obj ≫ toTensor F' G :=
  let _ := (sheafificationAdjunction J A).rightAdjointLaxMonoidal
  (Functor.LaxMonoidal.μ_natural_left (F := sheafToPresheaf J A) f G).symm

theorem toTensor_whiskerLeft (F : Sheaf J A) {G G' : Sheaf J A} (g : G ⟶ G') :
    toTensor F G ≫ (F ◁ g).hom = F.obj ◁ g.hom ≫ toTensor F G' :=
  let _ := (sheafificationAdjunction J A).rightAdjointLaxMonoidal
  (Functor.LaxMonoidal.μ_natural_right (F := sheafToPresheaf J A) F g).symm

/-- The maps from the tensor product of two sheaves are those from the one of the presheaves. -/
theorem bijective_toTensor_comp (F G H : Sheaf J A) :
    Function.Bijective fun f : F ⊗ G ⟶ H ↦ toTensor F G ≫ f.hom := by
  let adj := sheafificationAdjunction J A
  have h (f : F ⊗ G ⟶ H) : toTensor F G ≫ f.hom = adj.homEquiv _ _
      ((Functor.OplaxMonoidal.δ _ _ _ ≫ (adj.counit.app F ⊗ₘ adj.counit.app G)) ≫ f) :=
    (adj.homEquiv_naturality_right _ f).symm
  rw [funext h]
  refine (adj.homEquiv _ _).bijective.comp ?_
  have : IsIso (Functor.OplaxMonoidal.δ (presheafToSheaf J A) F.obj G.obj ≫
      (adj.counit.app F ⊗ₘ adj.counit.app G)) := inferInstance
  exact ⟨fun f g h ↦ (cancel_epi _).1 h, fun f ↦ ⟨inv _ ≫ f, IsIso.hom_inv_id_assoc _ f⟩⟩

variable {F F' G G' H H' : Sheaf J A}

/-- The map from the tensor product of two sheaves that a map of presheaves defines. -/
def tensorLift (f : F.obj ⊗ G.obj ⟶ H.obj) : F ⊗ G ⟶ H :=
  (Equiv.ofBijective _ (bijective_toTensor_comp F G H)).symm f

theorem toTensor_tensorLift (f : F.obj ⊗ G.obj ⟶ H.obj) :
    toTensor F G ≫ (tensorLift f).hom = f :=
  (Equiv.ofBijective _ (bijective_toTensor_comp F G H)).apply_symm_apply f

theorem eq_tensorLift {f : F.obj ⊗ G.obj ⟶ H.obj} {g : F ⊗ G ⟶ H}
    (h : toTensor F G ≫ g.hom = f) : g = tensorLift f :=
  (Equiv.eq_symm_apply (Equiv.ofBijective _ (bijective_toTensor_comp F G H))).2 h

theorem tensorLift_comp (f : F.obj ⊗ G.obj ⟶ H.obj) (g : H ⟶ H') :
    tensorLift f ≫ g = tensorLift (f ≫ g.hom) :=
  eq_tensorLift ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ g.hom) (toTensor_tensorLift f)))

theorem whiskerRight_tensorLift (g : F ⟶ F') (f : F'.obj ⊗ G.obj ⟶ H.obj) :
    g ▷ G ≫ tensorLift f = tensorLift (g.hom ▷ G.obj ≫ f) :=
  eq_tensorLift ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (tensorLift f).hom)
    (toTensor_whiskerRight g G)).trans ((Category.assoc _ _ _).trans
      (congrArg (g.hom ▷ G.obj ≫ ·) (toTensor_tensorLift f)))))

theorem whiskerLeft_tensorLift (g : G ⟶ G') (f : F.obj ⊗ G'.obj ⟶ H.obj) :
    F ◁ g ≫ tensorLift f = tensorLift (F.obj ◁ g.hom ≫ f) :=
  eq_tensorLift ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (tensorLift f).hom)
    (toTensor_whiskerLeft F g)).trans ((Category.assoc _ _ _).trans
      (congrArg (F.obj ◁ g.hom ≫ ·) (toTensor_tensorLift f)))))

theorem tensorLift_add [Preadditive A] (f g : F.obj ⊗ G.obj ⟶ H.obj) :
    tensorLift (f + g) = tensorLift f + tensorLift g :=
  (eq_tensorLift ((Preadditive.comp_add _ _ _ _ _ _).trans
    (congrArg₂ (· + ·) (toTensor_tensorLift f) (toTensor_tensorLift g)))).symm

theorem tensorLift_units_smul [Preadditive A] (n : ℤˣ) (f : F.obj ⊗ G.obj ⟶ H.obj) :
    tensorLift (n • f) = n • tensorLift f :=
  (AddMonoidHom.mk' (fun f : F.obj ⊗ G.obj ⟶ H.obj ↦ tensorLift f) tensorLift_add).map_zsmul n f

/-- A family of maps from tensor products with a sheaf `S` is universal for a sheaf `F` if it is so
for presheaves. -/
theorem bijective_whiskerRight_tensorLift {ι : Type*} {F S : Sheaf J A} {G H : ι → Sheaf J A}
    (v : ∀ i, S.obj ⊗ (G i).obj ⟶ (H i).obj)
    (h : Function.Bijective fun (g : F.obj ⟶ S.obj) i ↦ g ▷ (G i).obj ≫ v i) :
    Function.Bijective fun (g : F ⟶ S) i ↦ g ▷ G i ≫ tensorLift (v i) := by
  have h₁ := ((Function.Bijective.piMap fun i ↦
    (Equiv.ofBijective _ (bijective_toTensor_comp F (G i) (H i))).symm.bijective).comp h).comp
      (f := fun g : F ⟶ S ↦ g.hom) ⟨fun _ _ h ↦ Sheaf.hom_ext h, fun g ↦ ⟨⟨g⟩, rfl⟩⟩
  exact (congrArg Function.Bijective (funext fun g ↦ funext fun i ↦
    whiskerRight_tensorLift g (v i))).mpr h₁

end SheafTensor
