import Canon.AlgebraicTopology.Spectrum.SModule.Basic
import Canon.AlgebraicTopology.Spectrum.LSpectrum.Basic
import Canon.AlgebraicTopology.Spectrum.HomotopyCategory
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers

universe u v

open CategoryTheory Limits Opposite

noncomputable section

namespace CoordinateFree

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

set_option hygiene false in
local notation "𝕌" => (IndexingSet.univ : IndexingSet U)

variable {𝕃 : Monad (Spectrum.{u, v} 𝕌)} (L : LSmashStructure 𝕃)

structure LSmashStructure.SAlgebra where
  carrier : L.SModule
  unit : L.sphere ⟶ carrier.obj
  mul : (L.smash.obj carrier.obj).obj carrier.obj ⟶ carrier.obj
  mul_assoc : (L.smash.map mul).app carrier.obj ≫ mul =
    (L.assoc carrier.obj carrier.obj carrier.obj).hom ≫ (L.smash.obj carrier.obj).map mul ≫ mul
  unit_mul : (L.smash.map unit).app carrier.obj ≫ mul = L.unitMap.app carrier.obj
  mul_unit : (L.smash.obj carrier.obj).map unit ≫ mul =
    (L.braid carrier.obj L.sphere).hom ≫ L.unitMap.app carrier.obj

structure LSmashStructure.CommSAlgebra extends L.SAlgebra where
  mul_comm : (L.braid carrier.obj carrier.obj).hom ≫ mul = mul

namespace LSmashStructure.SAlgebra

variable {L} (R : L.SAlgebra)

abbrev Mod : Type _ :=
  ObjectProperty.FullSubcategory fun M : L.ModuleSpectrum R.unit R.mul => L.IsSModule M.carrier

def Mod.forget : R.Mod ⥤ L.SModule where
  obj M := ⟨M.obj.carrier, M.property⟩
  map f := ObjectProperty.homMk f.hom.hom

def Mod.weakEquivalences : MorphismProperty R.Mod :=
  fun _ _ f => Spectrum.IsWeakEquivalence f.hom.hom.f

abbrev Mod.DerivedCategory : Type _ := (Mod.weakEquivalences R).Localization

end LSmashStructure.SAlgebra

def LSmashStructure.shuffle (X P Q : 𝕃.Algebra) :
    (L.smash.obj X).obj ((L.smash.obj P).obj Q) ⟶ (L.smash.obj P).obj ((L.smash.obj X).obj Q) :=
  (L.assoc X P Q).inv ≫ (L.smash.map (L.braid X P).hom).app Q ≫ (L.assoc P X Q).hom

namespace LSmashStructure.SAlgebra

variable {L} (R : L.SAlgebra) (M N : R.Mod)

def functionLeft : (L.function.obj (op M.obj.carrier)).obj N.obj.carrier ⟶
    (L.function.obj (op ((L.smash.obj R.carrier.obj).obj M.obj.carrier))).obj N.obj.carrier :=
  (L.function.map M.obj.act.op).app N.obj.carrier

def functionRight : (L.function.obj (op M.obj.carrier)).obj N.obj.carrier ⟶
    (L.function.obj (op ((L.smash.obj R.carrier.obj).obj M.obj.carrier))).obj N.obj.carrier :=
  (L.adj _).homEquiv _ _ (L.shuffle _ _ _ ≫
    (L.smash.obj R.carrier.obj).map ((L.adj M.obj.carrier).counit.app N.obj.carrier) ≫ N.obj.act)

variable [HasEqualizers 𝕃.Algebra]

def functionEq : 𝕃.Algebra := equalizer (R.functionLeft M N) (R.functionRight M N)

def functionSModule : 𝕃.Algebra := (L.smash.obj L.sphere).obj (R.functionEq M N)

end LSmashStructure.SAlgebra

namespace LSmashStructure

def functionComp (M N P : 𝕃.Algebra) :
    (L.smash.obj ((L.function.obj (op N)).obj P)).obj ((L.function.obj (op M)).obj N) ⟶
      (L.function.obj (op M)).obj P :=
  (L.adj M).homEquiv _ _ ((L.assoc _ _ M).hom ≫
    (L.smash.obj _).map ((L.adj M).counit.app N) ≫ (L.adj N).counit.app P)

def functionId (M : 𝕃.Algebra) : L.sphere ⟶ (L.function.obj (op M)).obj M :=
  (L.adj M).homEquiv _ _ (L.unitMap.app M)

end LSmashStructure

namespace LSmashStructure.SAlgebra

variable {L} (R : L.SAlgebra) [HasEqualizers 𝕃.Algebra]

def functionEqι (M N : R.Mod) :
    R.functionEq M N ⟶ (L.function.obj (op M.obj.carrier)).obj N.obj.carrier :=
  equalizer.ι (R.functionLeft M N) (R.functionRight M N)

end LSmashStructure.SAlgebra

namespace LSmashStructure

private theorem shuffle_naturality_left {X X' : 𝕃.Algebra} (g : X ⟶ X') (P Q : 𝕃.Algebra) :
    (L.smash.map g).app ((L.smash.obj P).obj Q) ≫ L.shuffle X' P Q =
      L.shuffle X P Q ≫ (L.smash.obj P).map ((L.smash.map g).app Q) := by
  have h1 : (L.smash.map g).app ((L.smash.obj P).obj Q) ≫ (L.assoc X' P Q).inv =
      (L.assoc X P Q).inv ≫ (L.smash.map ((L.smash.map g).app P)).app Q := by
    rw [Iso.comp_inv_eq, Category.assoc, L.assoc_naturality_left, Iso.inv_hom_id_assoc]
  have h2 : (L.smash.map ((L.smash.map g).app P)).app Q ≫ (L.smash.map (L.braid X' P).hom).app Q =
      (L.smash.map (L.braid X P).hom).app Q ≫ (L.smash.map ((L.smash.obj P).map g)).app Q := by
    rw [← NatTrans.comp_app, ← Functor.map_comp, L.braid_naturality_left, Functor.map_comp,
      NatTrans.comp_app]
  simp only [LSmashStructure.shuffle, Category.assoc]
  rw [reassoc_of% h1, reassoc_of% h2, L.assoc_naturality_middle]

private theorem shuffle_naturality_right (X P : 𝕃.Algebra) {Q Q' : 𝕃.Algebra} (h : Q ⟶ Q') :
    (L.smash.obj X).map ((L.smash.obj P).map h) ≫ L.shuffle X P Q' =
      L.shuffle X P Q ≫ (L.smash.obj P).map ((L.smash.obj X).map h) := by
  have h1 : (L.smash.obj X).map ((L.smash.obj P).map h) ≫ (L.assoc X P Q').inv =
      (L.assoc X P Q).inv ≫ (L.smash.obj ((L.smash.obj X).obj P)).map h := by
    rw [Iso.comp_inv_eq, Category.assoc, L.assoc_naturality_right, Iso.inv_hom_id_assoc]
  simp only [LSmashStructure.shuffle, Category.assoc]
  rw [reassoc_of% h1, (L.smash.map (L.braid X P).hom).naturality_assoc h,
    L.assoc_naturality_right]

variable {L} in
private theorem braid_smash (hsymm : ∀ X Y, (L.braid X Y).hom ≫ (L.braid Y X).hom = 𝟙 _)
    (A B C : 𝕃.Algebra) :
    (L.braid ((L.smash.obj A).obj B) C).hom = (L.assoc A B C).hom ≫
      (L.smash.obj A).map (L.braid B C).hom ≫ (L.assoc A C B).inv ≫
        (L.smash.map (L.braid A C).hom).app B ≫ (L.assoc C A B).hom := by
  have e : ∀ X Y, (L.braid X Y).hom = (L.braid Y X).inv := fun X Y =>
    (Iso.hom_comp_eq_id (L.braid Y X)).1 (hsymm Y X)
  have hx := L.hexagon C A B
  rw [← Iso.eq_inv_comp] at hx
  rw [e _ C, e B C, e A C]
  symm
  rw [← Iso.hom_comp_eq_id, reassoc_of% hx]
  simp only [Iso.map_hom_inv_id_assoc, Iso.hom_inv_id_assoc, Iso.map_hom_inv_id_app_assoc,
    Iso.inv_hom_id]

variable {L} in
private theorem assoc_shuffle (hsymm : ∀ X Y, (L.braid X Y).hom ≫ (L.braid Y X).hom = 𝟙 _)
    (A B C M : 𝕃.Algebra) :
    (L.assoc A B ((L.smash.obj C).obj M)).hom ≫ (L.smash.obj A).map (L.shuffle B C M) ≫
        L.shuffle A C ((L.smash.obj B).obj M) =
      L.shuffle ((L.smash.obj A).obj B) C M ≫ (L.smash.obj C).map (L.assoc A B M).hom := by
  have p1 := L.pentagon A B C M
  have p2 : (L.assoc A ((L.smash.obj C).obj B) M).hom ≫
      (L.smash.obj A).map (L.assoc C B M).hom =
      (L.smash.map (L.assoc A C B).inv).app M ≫ (L.assoc ((L.smash.obj A).obj C) B M).hom ≫
        (L.assoc A C ((L.smash.obj B).obj M)).hom := by
    rw [← L.pentagon, ← NatTrans.comp_app_assoc, ← Functor.map_comp, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]
  simp only [LSmashStructure.shuffle, braid_smash hsymm, Functor.map_comp, NatTrans.comp_app,
    Category.assoc]
  rw [Iso.eq_inv_comp, ← reassoc_of% p1, Iso.map_hom_inv_id_assoc,
    ← reassoc_of% (L.assoc_naturality_middle A (L.braid B C).hom M), reassoc_of% p2,
    Iso.hom_inv_id_assoc, L.pentagon C A B M,
    reassoc_of% (L.assoc_naturality_left (L.braid A C).hom B M)]

variable {L} in
private theorem shuffle_unitMap
    (htri : ∀ X Y, (L.assoc X L.sphere Y).hom ≫ (L.smash.obj X).map (L.unitMap.app Y) =
      (L.smash.map ((L.braid X L.sphere).hom ≫ L.unitMap.app X)).app Y)
    (hsymm : ∀ X Y, (L.braid X Y).hom ≫ (L.braid Y X).hom = 𝟙 _) (X Y : 𝕃.Algebra) :
    L.shuffle L.sphere X Y ≫ (L.smash.obj X).map (L.unitMap.app Y) =
      L.unitMap.app ((L.smash.obj X).obj Y) := by
  rw [shuffle, Category.assoc, Category.assoc, htri, ← NatTrans.comp_app, ← Functor.map_comp,
    ← Category.assoc (L.braid L.sphere X).hom, hsymm, Category.id_comp, Iso.inv_comp_eq,
    L.unitMap_assoc]

variable {L} in
private theorem sphere_map_unitMap
    (hτ : (L.braid L.sphere L.sphere).hom ≫ L.unitMap.app L.sphere = L.unitMap.app L.sphere)
    (htri : ∀ X Y, (L.assoc X L.sphere Y).hom ≫ (L.smash.obj X).map (L.unitMap.app Y) =
      (L.smash.map ((L.braid X L.sphere).hom ≫ L.unitMap.app X)).app Y) (X : 𝕃.Algebra) :
    (L.smash.obj L.sphere).map (L.unitMap.app X) =
      L.unitMap.app ((L.smash.obj L.sphere).obj X) := by
  rw [← cancel_epi (L.assoc L.sphere L.sphere X).hom, htri, hτ, L.unitMap_assoc]

private theorem assoc_sphere_smash (X Y Z : 𝕃.Algebra) :
    (L.smash.map ((L.assoc L.sphere X ((L.smash.obj L.sphere).obj Y)).hom ≫
        (L.smash.obj L.sphere).map ((L.smash.obj X).map (L.unitMap.app Y)))).app
          ((L.smash.obj L.sphere).obj Z) ≫
      (L.assoc L.sphere ((L.smash.obj X).obj Y) ((L.smash.obj L.sphere).obj Z)).hom ≫
        (L.smash.obj L.sphere).map ((L.smash.obj ((L.smash.obj X).obj Y)).map
          (L.unitMap.app Z)) ≫ (L.smash.obj L.sphere).map (L.assoc X Y Z).hom =
    (L.assoc ((L.smash.obj L.sphere).obj X) ((L.smash.obj L.sphere).obj Y)
        ((L.smash.obj L.sphere).obj Z)).hom ≫
      (L.smash.obj ((L.smash.obj L.sphere).obj X)).map
        ((L.assoc L.sphere Y ((L.smash.obj L.sphere).obj Z)).hom ≫
          (L.smash.obj L.sphere).map ((L.smash.obj Y).map (L.unitMap.app Z))) ≫
      (L.assoc L.sphere X ((L.smash.obj L.sphere).obj ((L.smash.obj Y).obj Z))).hom ≫
        (L.smash.obj L.sphere).map ((L.smash.obj X).map
          (L.unitMap.app ((L.smash.obj Y).obj Z))) := by
  have inner : ((L.smash.map ((L.smash.obj X).map (L.unitMap.app Y))).app
        ((L.smash.obj L.sphere).obj Z) ≫
      (L.smash.obj ((L.smash.obj X).obj Y)).map (L.unitMap.app Z)) ≫ (L.assoc X Y Z).hom =
      (L.assoc X ((L.smash.obj L.sphere).obj Y) ((L.smash.obj L.sphere).obj Z)).hom ≫
        (L.smash.obj X).map ((L.smash.map (L.unitMap.app Y)).app ((L.smash.obj L.sphere).obj Z) ≫
          (L.smash.obj Y).map (L.unitMap.app Z)) := by
    have n1 := (L.smash.map ((L.smash.obj X).map (L.unitMap.app Y))).naturality
      (L.unitMap.app Z)
    have n2 := (L.smash.map (L.unitMap.app Y)).naturality (L.unitMap.app Z)
    have n3 := L.assoc_naturality_right X ((L.smash.obj L.sphere).obj Y) (L.unitMap.app Z)
    dsimp only [Functor.id_obj] at n1 n2 n3 ⊢
    rw [Category.assoc, ← reassoc_of% n1, L.assoc_naturality_middle, reassoc_of% n3,
      ← Functor.map_comp, ← n2]
  have last : (L.assoc L.sphere Y ((L.smash.obj L.sphere).obj Z)).hom ≫
      (L.smash.obj L.sphere).map ((L.smash.obj Y).map (L.unitMap.app Z)) ≫
        L.unitMap.app ((L.smash.obj Y).obj Z) =
      (L.smash.map (L.unitMap.app Y)).app ((L.smash.obj L.sphere).obj Z) ≫
        (L.smash.obj Y).map (L.unitMap.app Z) := by
    have n := L.unitMap.naturality ((L.smash.obj Y).map (L.unitMap.app Z))
    dsimp only [Functor.id_obj, Functor.id_map] at n ⊢
    rw [n, reassoc_of% (L.unitMap_assoc Y _)]
  simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc]
  rw [reassoc_of% (L.assoc_naturality_middle L.sphere ((L.smash.obj X).map (L.unitMap.app Y))
      ((L.smash.obj L.sphere).obj Z)), ← Functor.map_comp_assoc, ← Functor.map_comp,
    inner, Functor.map_comp, reassoc_of% (L.pentagon L.sphere X _ _), ← last]
  simp only [Functor.map_comp]
  rw [reassoc_of% (L.assoc_naturality_right L.sphere X
      ((L.smash.obj L.sphere).map ((L.smash.obj Y).map (L.unitMap.app Z)))),
    reassoc_of% (L.assoc_naturality_right L.sphere X
      (L.assoc L.sphere Y ((L.smash.obj L.sphere).obj Z)).hom)]

@[reassoc]
private theorem functionComp_counit (M N P : 𝕃.Algebra) :
    (L.smash.map (L.functionComp M N P)).app M ≫ (L.adj M).counit.app P =
      (L.assoc _ _ M).hom ≫ (L.smash.obj _).map ((L.adj M).counit.app N) ≫
        (L.adj N).counit.app P := by
  exact ((L.adj M).homEquiv_counit ..).symm.trans (Equiv.symm_apply_apply _ _)

@[reassoc]
private theorem functionId_counit (M : 𝕃.Algebra) :
    (L.smash.map (L.functionId M)).app M ≫ (L.adj M).counit.app M = L.unitMap.app M := by
  exact ((L.adj M).homEquiv_counit ..).symm.trans (Equiv.symm_apply_apply _ _)

private theorem functionComp_assoc (M N P Q : 𝕃.Algebra) :
    (L.smash.map (L.functionComp N P Q)).app ((L.function.obj (op M)).obj N) ≫
        L.functionComp M N Q =
      (L.assoc _ _ _).hom ≫ (L.smash.obj _).map (L.functionComp M N P) ≫
        L.functionComp M P Q := by
  apply ((L.adj M).homEquiv _ _).symm.injective
  simp only [Adjunction.homEquiv_counit, Functor.flip_obj_map, Functor.map_comp,
    NatTrans.comp_app, Category.assoc, functionComp_counit, Functor.id_obj]
  rw [reassoc_of% (L.assoc_naturality_left (L.functionComp N P Q) _ M),
    ← (L.smash.map (L.functionComp N P Q)).naturality_assoc, functionComp_counit,
    reassoc_of% (L.assoc_naturality_middle _ (L.functionComp M N P) M),
    ← Functor.map_comp_assoc, functionComp_counit]
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% (L.pentagon _ _ _ M)]
  have n := L.assoc_naturality_right ((L.function.obj (op P)).obj Q)
    ((L.function.obj (op N)).obj P) ((L.adj M).counit.app N)
  dsimp only [Functor.id_obj, Functor.flip_obj_obj, Functor.comp_obj] at n ⊢
  rw [reassoc_of% n]

private theorem functionId_comp (M N : 𝕃.Algebra) :
    (L.smash.map (L.functionId N)).app ((L.function.obj (op M)).obj N) ≫ L.functionComp M N N =
      L.unitMap.app ((L.function.obj (op M)).obj N) := by
  apply ((L.adj M).homEquiv _ _).symm.injective
  simp only [Adjunction.homEquiv_counit, Functor.flip_obj_map, Functor.map_comp,
    NatTrans.comp_app, Category.assoc, functionComp_counit, Functor.id_obj]
  have n := L.unitMap.naturality ((L.adj M).counit.app N)
  dsimp only [Functor.id_obj, Functor.id_map, Functor.flip_obj_obj, Functor.comp_obj] at n ⊢
  rw [reassoc_of% (L.assoc_naturality_left (L.functionId N) _ M),
    ← (L.smash.map (L.functionId N)).naturality_assoc, functionId_counit, n,
    reassoc_of% L.unitMap_assoc]

variable {L} in
private theorem comp_functionId
    (htri : ∀ X Y, (L.assoc X L.sphere Y).hom ≫ (L.smash.obj X).map (L.unitMap.app Y) =
      (L.smash.map ((L.braid X L.sphere).hom ≫ L.unitMap.app X)).app Y) (M N : 𝕃.Algebra) :
    (L.smash.obj ((L.function.obj (op M)).obj N)).map (L.functionId M) ≫ L.functionComp M M N =
      (L.braid _ L.sphere).hom ≫ L.unitMap.app ((L.function.obj (op M)).obj N) := by
  apply ((L.adj M).homEquiv _ _).symm.injective
  simp only [Adjunction.homEquiv_counit, Functor.flip_obj_map, Functor.map_comp,
    NatTrans.comp_app, Category.assoc, functionComp_counit, Functor.id_obj]
  rw [reassoc_of% (L.assoc_naturality_middle _ (L.functionId M) M), ← Functor.map_comp_assoc,
    functionId_counit, reassoc_of% htri, Functor.map_comp, NatTrans.comp_app, Category.assoc]

end LSmashStructure

namespace LSmashStructure.SAlgebra

variable {L} (R : L.SAlgebra)

private theorem homEquiv_symm_functionLeft {M N : R.Mod} {X : 𝕃.Algebra}
    (g : X ⟶ (L.function.obj (op M.obj.carrier)).obj N.obj.carrier) :
    ((L.adj ((L.smash.obj R.carrier.obj).obj M.obj.carrier)).homEquiv _ _).symm
      (g ≫ R.functionLeft M N) = (L.smash.obj X).map M.obj.act ≫
        (L.smash.map g).app M.obj.carrier ≫ (L.adj M.obj.carrier).counit.app N.obj.carrier := by
  have hc := conjugateEquiv_counit (L.adj M.obj.carrier) (L.adj _)
    (L.smash.flip.map M.obj.act) N.obj.carrier
  rw [L.conjugateEquiv_flip_map] at hc
  rw [Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc, SAlgebra.functionLeft, hc,
    ← Category.assoc, ← Category.assoc]
  congr 1
  exact ((L.smash.map g).naturality M.obj.act).symm

private theorem homEquiv_symm_functionRight {M N : R.Mod} {X : 𝕃.Algebra}
    (g : X ⟶ (L.function.obj (op M.obj.carrier)).obj N.obj.carrier) :
    ((L.adj ((L.smash.obj R.carrier.obj).obj M.obj.carrier)).homEquiv _ _).symm
      (g ≫ R.functionRight M N) = L.shuffle X R.carrier.obj M.obj.carrier ≫
        (L.smash.obj R.carrier.obj).map ((L.smash.map g).app M.obj.carrier ≫
          (L.adj M.obj.carrier).counit.app N.obj.carrier) ≫ N.obj.act := by
  rw [Adjunction.homEquiv_naturality_left_symm, SAlgebra.functionRight, Equiv.symm_apply_apply]
  simp only [Functor.map_comp, Category.assoc]
  exact (reassoc_of% (L.shuffle_naturality_left g R.carrier.obj M.obj.carrier)) _

private theorem functionEq_condition {M N : R.Mod} {X : 𝕃.Algebra}
    (g : X ⟶ (L.function.obj (op M.obj.carrier)).obj N.obj.carrier)
    (hg : (L.smash.obj X).map M.obj.act ≫ (L.smash.map g).app M.obj.carrier ≫
        (L.adj M.obj.carrier).counit.app N.obj.carrier =
      L.shuffle X R.carrier.obj M.obj.carrier ≫ (L.smash.obj R.carrier.obj).map
        ((L.smash.map g).app M.obj.carrier ≫ (L.adj M.obj.carrier).counit.app N.obj.carrier) ≫
        N.obj.act) :
    g ≫ R.functionLeft M N = g ≫ R.functionRight M N := by
  apply ((L.adj _).homEquiv _ _).symm.injective
  rw [homEquiv_symm_functionLeft, homEquiv_symm_functionRight, hg]

private theorem linear_comp (hsymm : ∀ X Y, (L.braid X Y).hom ≫ (L.braid Y X).hom = 𝟙 _)
    {M N P : R.Mod} {A B : 𝕃.Algebra}
    (f : (L.smash.obj B).obj M.obj.carrier ⟶ N.obj.carrier)
    (k : (L.smash.obj A).obj N.obj.carrier ⟶ P.obj.carrier)
    (hf : (L.smash.obj B).map M.obj.act ≫ f = L.shuffle B R.carrier.obj M.obj.carrier ≫
      (L.smash.obj R.carrier.obj).map f ≫ N.obj.act)
    (hk : (L.smash.obj A).map N.obj.act ≫ k = L.shuffle A R.carrier.obj N.obj.carrier ≫
      (L.smash.obj R.carrier.obj).map k ≫ P.obj.act) :
    (L.smash.obj ((L.smash.obj A).obj B)).map M.obj.act ≫ (L.assoc A B M.obj.carrier).hom ≫
        (L.smash.obj A).map f ≫ k =
      L.shuffle ((L.smash.obj A).obj B) R.carrier.obj M.obj.carrier ≫
        (L.smash.obj R.carrier.obj).map ((L.assoc A B M.obj.carrier).hom ≫
          (L.smash.obj A).map f ≫ k) ≫ P.obj.act := by
  rw [reassoc_of% (L.assoc_naturality_right A B M.obj.act), ← Functor.map_comp_assoc, hf]
  simp only [Functor.map_comp, Category.assoc]
  rw [hk, reassoc_of% (L.shuffle_naturality_right A R.carrier.obj f),
    reassoc_of% (assoc_shuffle hsymm A B R.carrier.obj M.obj.carrier)]

variable [HasEqualizers 𝕃.Algebra]

private theorem functionEq_ι_linear (M N : R.Mod) :
    (L.smash.obj (R.functionEq M N)).map M.obj.act ≫
        (L.smash.map (R.functionEqι M N)).app
          M.obj.carrier ≫ (L.adj M.obj.carrier).counit.app N.obj.carrier =
      L.shuffle (R.functionEq M N) R.carrier.obj M.obj.carrier ≫
        (L.smash.obj R.carrier.obj).map ((L.smash.map
          (R.functionEqι M N)).app M.obj.carrier ≫
            (L.adj M.obj.carrier).counit.app N.obj.carrier) ≫ N.obj.act := by
  have h := congrArg ((L.adj ((L.smash.obj R.carrier.obj).obj M.obj.carrier)).homEquiv _ _).symm
    (equalizer.condition (R.functionLeft M N) (R.functionRight M N))
  rwa [homEquiv_symm_functionLeft, homEquiv_symm_functionRight] at h

end LSmashStructure.SAlgebra

namespace LSmashStructure.SAlgebra

variable {L} (R : L.SAlgebra) [HasEqualizers 𝕃.Algebra]

def functionEqComp (hsymm : ∀ X Y, (L.braid X Y).hom ≫ (L.braid Y X).hom = 𝟙 _)
    (M N P : R.Mod) :
    (L.smash.obj (R.functionEq N P)).obj (R.functionEq M N) ⟶ R.functionEq M P :=
  equalizer.lift ((L.smash.map (R.functionEqι N P)).app
      (R.functionEq M N) ≫ (L.smash.obj ((L.function.obj (op N.obj.carrier)).obj P.obj.carrier)).map
        (R.functionEqι M N) ≫ L.functionComp _ _ _) (by
    apply functionEq_condition
    have ht : (L.smash.map
          ((L.smash.map (R.functionEqι N P)).app
            (R.functionEq M N) ≫ (L.smash.obj ((L.function.obj (op N.obj.carrier)).obj
              P.obj.carrier)).map (R.functionEqι M N) ≫
              L.functionComp _ _ _)).app M.obj.carrier ≫
          (L.adj M.obj.carrier).counit.app P.obj.carrier =
        (L.assoc (R.functionEq N P) (R.functionEq M N) M.obj.carrier).hom ≫
          (L.smash.obj (R.functionEq N P)).map ((L.smash.map
          (R.functionEqι M N)).app M.obj.carrier ≫
            (L.adj M.obj.carrier).counit.app N.obj.carrier) ≫ (L.smash.map
              (R.functionEqι N P)).app N.obj.carrier ≫
          (L.adj N.obj.carrier).counit.app P.obj.carrier := by
      simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc, functionComp_counit]
      rw [reassoc_of% (L.assoc_naturality_middle _ (R.functionEqι M N) M.obj.carrier),
        reassoc_of% (L.assoc_naturality_left (R.functionEqι N P) _ M.obj.carrier)]
      dsimp only [Functor.id_obj]
      rw [(L.smash.map (R.functionEqι N P)).naturality_assoc,
        (L.smash.map (R.functionEqι N P)).naturality_assoc]
    rw [ht]
    exact R.linear_comp hsymm _ _ (R.functionEq_ι_linear M N) (R.functionEq_ι_linear N P))

def functionEqId
    (htri : ∀ X Y, (L.assoc X L.sphere Y).hom ≫ (L.smash.obj X).map (L.unitMap.app Y) =
      (L.smash.map ((L.braid X L.sphere).hom ≫ L.unitMap.app X)).app Y)
    (hsymm : ∀ X Y, (L.braid X Y).hom ≫ (L.braid Y X).hom = 𝟙 _) (M : R.Mod) :
    L.sphere ⟶ R.functionEq M M :=
  equalizer.lift (L.functionId M.obj.carrier) (by
    apply functionEq_condition
    rw [functionId_counit]
    have n := L.unitMap.naturality M.obj.act
    dsimp only [Functor.id_obj, Functor.id_map] at n ⊢
    rw [n, reassoc_of% (shuffle_unitMap htri hsymm R.carrier.obj M.obj.carrier)])

def functionSModuleComp (hsymm : ∀ X Y, (L.braid X Y).hom ≫ (L.braid Y X).hom = 𝟙 _)
    (M N P : R.Mod) :
    (L.smash.obj (R.functionSModule N P)).obj (R.functionSModule M N) ⟶ R.functionSModule M P :=
  (L.assoc L.sphere (R.functionEq N P) ((L.smash.obj L.sphere).obj (R.functionEq M N))).hom ≫
    (L.smash.obj L.sphere).map ((L.smash.obj (R.functionEq N P)).map
      (L.unitMap.app (R.functionEq M N)) ≫ R.functionEqComp hsymm M N P)

def functionSModuleUnit (hS : L.IsSModule L.sphere)
    (htri : ∀ X Y, (L.assoc X L.sphere Y).hom ≫ (L.smash.obj X).map (L.unitMap.app Y) =
      (L.smash.map ((L.braid X L.sphere).hom ≫ L.unitMap.app X)).app Y)
    (hsymm : ∀ X Y, (L.braid X Y).hom ≫ (L.braid Y X).hom = 𝟙 _) (M : R.Mod) :
    L.sphere ⟶ R.functionSModule M M :=
  have : IsIso (L.unitMap.app L.sphere) := ⟨@IsIso.out _ _ _ _ _ hS⟩
  inv (L.unitMap.app L.sphere) ≫ (L.smash.obj L.sphere).map (R.functionEqId htri hsymm M)

def endSAlgebra (hS : L.IsSModule L.sphere)
    (hτ : (L.braid L.sphere L.sphere).hom ≫ L.unitMap.app L.sphere = L.unitMap.app L.sphere)
    (htri : ∀ X Y, (L.assoc X L.sphere Y).hom ≫ (L.smash.obj X).map (L.unitMap.app Y) =
      (L.smash.map ((L.braid X L.sphere).hom ≫ L.unitMap.app X)).app Y)
    (hsymm : ∀ X Y, (L.braid X Y).hom ≫ (L.braid Y X).hom = 𝟙 _) (M : R.Mod) : L.SAlgebra where
  carrier := ⟨R.functionSModule M M, by
    have : IsIso (L.unitMap.app L.sphere) := hS
    have h := L.unitMap_assoc L.sphere (R.functionEq M M)
    rw [← Iso.eq_inv_comp] at h
    show IsIso (L.unitMap.app ((L.smash.obj L.sphere).obj (R.functionEq M M)))
    rw [h]
    infer_instance⟩
  unit := R.functionSModuleUnit hS htri hsymm M
  mul := R.functionSModuleComp hsymm M M M
  mul_assoc := by
    have hc : ∀ N P Q : R.Mod, R.functionEqComp hsymm N P Q ≫ R.functionEqι N Q =
        (L.smash.map (R.functionEqι P Q)).app (R.functionEq N P) ≫
          (L.smash.obj ((L.function.obj (op P.obj.carrier)).obj Q.obj.carrier)).map
            (R.functionEqι N P) ≫ L.functionComp _ _ _ := fun _ _ _ => equalizer.lift_ι _ _
    have hassoc : (L.smash.map (R.functionEqComp hsymm M M M)).app (R.functionEq M M) ≫
          R.functionEqComp hsymm M M M =
        (L.assoc _ _ _).hom ≫ (L.smash.obj (R.functionEq M M)).map
          (R.functionEqComp hsymm M M M) ≫ R.functionEqComp hsymm M M M := by
      have : Mono (R.functionEqι M M) := equalizer.ι_mono
      refine (cancel_mono (R.functionEqι M M)).1 ?_
      simp only [Category.assoc, hc]
      rw [← NatTrans.comp_app_assoc, ← Functor.map_comp, hc,
        (L.smash.map (R.functionEqι M M)).naturality_assoc (R.functionEqComp hsymm M M M),
        ← Functor.map_comp_assoc, hc]
      simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc]
      rw [← (L.smash.map (L.functionComp _ _ _)).naturality_assoc (R.functionEqι M M),
        L.functionComp_assoc, reassoc_of% (L.assoc_naturality_right _ _ (R.functionEqι M M)),
        reassoc_of% (L.assoc_naturality_middle _ (R.functionEqι M M) _),
        reassoc_of% (L.assoc_naturality_left (R.functionEqι M M) _ _)]
    dsimp only [functionSModuleComp, functionSModule]
    have key := L.assoc_sphere_smash (R.functionEq M M) (R.functionEq M M) (R.functionEq M M)
    have n := L.unitMap.naturality (R.functionEqComp hsymm M M M)
    dsimp only [Functor.id_obj, Functor.id_map] at n
    have h2 : (L.smash.obj L.sphere).map ((L.smash.obj (R.functionEq M M)).map
          ((L.smash.obj L.sphere).map (R.functionEqComp hsymm M M M))) ≫
        (L.smash.obj L.sphere).map ((L.smash.obj (R.functionEq M M)).map
          (L.unitMap.app (R.functionEq M M))) =
        (L.smash.obj L.sphere).map ((L.smash.obj (R.functionEq M M)).map
          (L.unitMap.app ((L.smash.obj (R.functionEq M M)).obj (R.functionEq M M)))) ≫
        (L.smash.obj L.sphere).map ((L.smash.obj (R.functionEq M M)).map
          (R.functionEqComp hsymm M M M)) := by
      simp only [← Functor.map_comp, n]
    simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc] at key ⊢
    rw [reassoc_of% (L.assoc_naturality_middle L.sphere (R.functionEqComp hsymm M M M) _),
      ← (L.smash.obj L.sphere).map_comp_assoc,
      ← (L.smash.map (R.functionEqComp hsymm M M M)).naturality, Functor.map_comp_assoc]
    dsimp only [Functor.id_obj]
    rw [← Functor.map_comp, hassoc, Functor.map_comp, Functor.map_comp,
      reassoc_of% key, reassoc_of% (L.assoc_naturality_right L.sphere (R.functionEq M M)
        ((L.smash.obj L.sphere).map (R.functionEqComp hsymm M M M))), reassoc_of% h2]
  unit_mul := by
    have hid_comp : (L.smash.map (R.functionEqId htri hsymm M)).app (R.functionEq M M) ≫
        R.functionEqComp hsymm M M M = L.unitMap.app (R.functionEq M M) := by
      have : Mono (R.functionEqι M M) := equalizer.ι_mono
      refine (cancel_mono (R.functionEqι M M)).1 ?_
      have hc : R.functionEqComp hsymm M M M ≫ R.functionEqι M M =
          (L.smash.map (R.functionEqι M M)).app (R.functionEq M M) ≫
            (L.smash.obj ((L.function.obj (op M.obj.carrier)).obj M.obj.carrier)).map
              (R.functionEqι M M) ≫ L.functionComp _ _ _ := equalizer.lift_ι _ _
      have hi : R.functionEqId htri hsymm M ≫ R.functionEqι M M = L.functionId M.obj.carrier :=
        equalizer.lift_ι _ _
      simp only [Category.assoc, hc]
      rw [← NatTrans.comp_app_assoc, ← Functor.map_comp, hi,
        ← (L.smash.map (L.functionId _)).naturality_assoc, L.functionId_comp]
      exact L.unitMap.naturality _
    have : IsIso (L.unitMap.app L.sphere) := hS
    dsimp only [functionSModuleComp, functionSModuleUnit, functionSModule]
    have n := L.unitMap.naturality (L.unitMap.app (R.functionEq M M))
    dsimp only [Functor.id_obj, Functor.id_map] at n
    have h3 : (L.smash.obj L.sphere).map ((L.smash.map (R.functionEqId htri hsymm M)).app
          ((L.smash.obj L.sphere).obj (R.functionEq M M))) ≫
        (L.smash.obj L.sphere).map ((L.smash.obj (R.functionEq M M)).map
          (L.unitMap.app (R.functionEq M M))) ≫
        (L.smash.obj L.sphere).map (R.functionEqComp hsymm M M M) =
        (L.smash.obj L.sphere).map (L.unitMap.app ((L.smash.obj L.sphere).obj (R.functionEq M M))) ≫
        (L.smash.obj L.sphere).map (L.unitMap.app (R.functionEq M M)) := by
      simp only [← Functor.map_comp]
      rw [← (L.smash.map (R.functionEqId htri hsymm M)).naturality_assoc]
      dsimp only [Functor.id_obj]
      rw [hid_comp, n]
    simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc]
    rw [reassoc_of% (L.assoc_naturality_middle L.sphere (R.functionEqId htri hsymm M) _), h3,
      reassoc_of% (htri L.sphere ((L.smash.obj L.sphere).obj (R.functionEq M M))), hτ,
      ← NatTrans.comp_app_assoc, ← Functor.map_comp,
      IsIso.inv_hom_id, CategoryTheory.Functor.map_id,
      NatTrans.id_app, Category.id_comp]
    exact sphere_map_unitMap hτ htri _
  mul_unit := by
    have hcomp_id : (L.smash.obj (R.functionEq M M)).map (R.functionEqId htri hsymm M) ≫
          R.functionEqComp hsymm M M M =
        (L.braid _ L.sphere).hom ≫ L.unitMap.app (R.functionEq M M) := by
      have : Mono (R.functionEqι M M) := equalizer.ι_mono
      refine (cancel_mono (R.functionEqι M M)).1 ?_
      have hc : R.functionEqComp hsymm M M M ≫ R.functionEqι M M =
          (L.smash.map (R.functionEqι M M)).app (R.functionEq M M) ≫
            (L.smash.obj ((L.function.obj (op M.obj.carrier)).obj M.obj.carrier)).map
              (R.functionEqι M M) ≫ L.functionComp _ _ _ := equalizer.lift_ι _ _
      have hi : R.functionEqId htri hsymm M ≫ R.functionEqι M M = L.functionId M.obj.carrier :=
        equalizer.lift_ι _ _
      simp only [Category.assoc, hc]
      rw [(L.smash.map (R.functionEqι M M)).naturality_assoc, ← Functor.map_comp_assoc, hi,
        comp_functionId htri, reassoc_of% (L.braid_naturality_left (R.functionEqι M M) L.sphere)]
      congr 1
      exact L.unitMap.naturality _
    have : IsIso (L.unitMap.app L.sphere) := hS
    dsimp only [functionSModuleComp, functionSModuleUnit, functionSModule]
    have ne := L.unitMap.naturality (R.functionEqId htri hsymm M)
    dsimp only [Functor.id_obj, Functor.id_map] at ne
    have h4 : (L.smash.obj L.sphere).map ((L.smash.obj (R.functionEq M M)).map
          ((L.smash.obj L.sphere).map (R.functionEqId htri hsymm M))) ≫
        (L.smash.obj L.sphere).map ((L.smash.obj (R.functionEq M M)).map
          (L.unitMap.app (R.functionEq M M))) ≫
        (L.smash.obj L.sphere).map (R.functionEqComp hsymm M M M) =
        (L.smash.obj L.sphere).map ((L.smash.obj (R.functionEq M M)).map
          (L.unitMap.app L.sphere)) ≫ (L.smash.obj L.sphere).map
          ((L.braid (R.functionEq M M) L.sphere).hom ≫ L.unitMap.app (R.functionEq M M)) := by
      simp only [← Functor.map_comp]
      rw [← Functor.map_comp_assoc, ne, Functor.map_comp_assoc, hcomp_id]
    simp only [Functor.map_comp, Category.assoc]
    rw [reassoc_of% (L.assoc_naturality_right L.sphere (R.functionEq M M)
        ((L.smash.obj L.sphere).map (R.functionEqId htri hsymm M))), h4,
      ← reassoc_of% (L.assoc_naturality_right L.sphere (R.functionEq M M)
        (L.unitMap.app L.sphere)), ← Functor.map_comp_assoc, IsIso.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.id_comp, braid_smash hsymm]
    simp only [Functor.map_comp, Category.assoc]
    rw [L.unitMap_assoc, ← NatTrans.comp_app, ← Functor.map_comp L.smash, hτ, ← L.unitMap_assoc,
      Iso.inv_hom_id_assoc, ← sphere_map_unitMap hτ htri]

end LSmashStructure.SAlgebra

end CoordinateFree
