import Canon.Bridge.Proofs.FactorizationHomology.StandardAlgebra.StandardValues
import Canon.Comodule.Symmetric

/-!
# Values at morphisms between families of points

At a morphism between families of sets with one point each, the value at a member of the target
is the tensor product of the factors in its fibre, with no restriction.

* `FactorizationHomology.Bridge.emptyFibre`, `singleFibre`, `pairFibre`: fibres of zero, one and
  two members;
* `powTrivial`, `powTensor`: comodules carry the unit and the tensor product to those of
  representations of the power of a point.
-/

universe w

open CategoryTheory Limits MonoidalCategory TensorProduct PrTensor PrTensor.PrOp.Fam
open Canon (AlgebraicRep groupFunctorPi affineGroupPoints)
open Canon.AlgebraicRep (restrict listTensor pureTensor tensorMap)

noncomputable section

namespace FactorizationHomology.Bridge

section List

variable {k : Type w} [CommRing k] {G : CommAlgCat.{w} k ⥤ GrpCat.{w}} {ι : Type*}
  (X : ι → AlgebraicRep G) {l : List ι}

theorem exists_iso_of_eq_nil (h : l = []) :
    ∃ e : listTensor X l ≅ Canon.AlgebraicRep.trivial G (ModuleCat.of k k),
      ∀ v, e.hom.hom (pureTensor v l) = (1 : k) := by
  subst h
  exact ⟨Iso.refl _, fun _ => rfl⟩

theorem exists_iso_of_eq_pair {a b : ι} (h : l = [a, b]) :
    ∃ e : listTensor X l ≅ Canon.AlgebraicRep.tensor (X a) (X b),
      ∀ v, e.hom.hom (pureTensor v l) = (v a ⊗ₜ[k] v b : (X a).module ⊗[k] (X b).module) := by
  subst h
  exact ⟨Iso.refl _, fun _ => rfl⟩

end List

variable (k : Type w) [Field k] (H : Type w) [CommRing H] [HopfAlgebra k H]

/-- The group functor of one point. -/
abbrev powGroup : CommAlgCat.{w} k ⥤ GrpCat.{w} :=
  groupFunctorPi k (affineGroupPoints k H) PUnit.{w + 1}

theorem memberMap_std {n m : ℕ} (f : stdComp.{w} n ⟶ stdComp m) {j : Fin m}
    (i : {i : Fin n // f.index i = some j}) : memberMap k H f i = 𝟙 (powGroup k H) :=
  NatTrans.ext (funext fun _ => rfl)

section Fibre

variable {n m : ℕ} (f : stdComp.{w} n ⟶ stdComp m) (W : (repFam k H (stdComp.{w} n)).total)
  (j : Fin m)

theorem exists_emptyFibre (h : CompFam.fibreList f j = []) :
    ∃ e : listTensor (factor k H f W j) (CompFam.fibreList f j) ≅
        Canon.AlgebraicRep.trivial (powGroup k H) (ModuleCat.of k k),
      ∀ v, e.hom.hom (pureAt k H f W v j) = (1 : k) := by
  obtain ⟨e, he⟩ := exists_iso_of_eq_nil (factor k H f W j) h
  exact ⟨e, fun v => he _⟩

theorem exists_singleFibre (i : {i : Fin n // f.index i = some j})
    (h : CompFam.fibreList f j = [i]) :
    ∃ e : listTensor (factor k H f W j) (CompFam.fibreList f j) ≅
        (W i.1 : AlgebraicRep (powGroup k H)),
      ∀ v, e.hom.hom (pureAt k H f W v j) = v i.1 := by
  obtain ⟨e, he⟩ := exists_iso_of_eq_singleton (factor k H f W j) h
  exact ⟨e ≪≫ restrictIdIso (memberMap_std k H f i) _, fun v => he _⟩

theorem exists_pairFibre (i i' : {i : Fin n // f.index i = some j})
    (h : CompFam.fibreList f j = [i, i']) :
    ∃ e : listTensor (factor k H f W j) (CompFam.fibreList f j) ≅
        Canon.AlgebraicRep.tensor (W i.1 : AlgebraicRep (powGroup k H))
          (W i'.1 : AlgebraicRep (powGroup k H)),
      ∀ v, e.hom.hom (pureAt k H f W v j) =
        (v i.1 ⊗ₜ[k] v i'.1 : (W i.1).module ⊗[k] (W i'.1).module) := by
  obtain ⟨e, he⟩ := exists_iso_of_eq_pair (factor k H f W j) h
  refine ⟨e ≪≫ Canon.AlgebraicRep.tensorIso (restrictIdIso (memberMap_std k H f i) _)
    (restrictIdIso (memberMap_std k H f i') _), fun v => ?_⟩
  exact congrArg (Canon.AlgebraicRep.tensorIso (restrictIdIso (memberMap_std k H f i) _)
    (restrictIdIso (memberMap_std k H f i') _)).hom.hom (he _)

/-- The value at an empty fibre is trivial. -/
def emptyFibre (h : CompFam.fibreList f j = []) :
    (Hom.functor (repHom k H f)).obj W j ≅
      Canon.AlgebraicRep.trivial (powGroup k H) (ModuleCat.of k k) :=
  (exists_emptyFibre k H f W j h).choose

/-- The value at a fibre with one member is the factor. -/
def singleFibre (i : {i : Fin n // f.index i = some j}) (h : CompFam.fibreList f j = [i]) :
    (Hom.functor (repHom k H f)).obj W j ≅
      (W i.1 : AlgebraicRep (powGroup k H)) :=
  (exists_singleFibre k H f W j i h).choose

/-- The value at a fibre with two members is the tensor product of the factors. -/
def pairFibre (i i' : {i : Fin n // f.index i = some j})
    (h : CompFam.fibreList f j = [i, i']) :
    (Hom.functor (repHom k H f)).obj W j ≅
      Canon.AlgebraicRep.tensor (W i.1 : AlgebraicRep (powGroup k H))
        (W i'.1 : AlgebraicRep (powGroup k H)) :=
  (exists_pairFibre k H f W j i i' h).choose

theorem emptyFibre_pureAt (h : CompFam.fibreList f j = []) (v : ∀ i, (W i).module) :
    (emptyFibre k H f W j h).hom.hom (pureAt k H f W v j) = (1 : k) :=
  (exists_emptyFibre k H f W j h).choose_spec v

theorem singleFibre_pureAt (i : {i : Fin n // f.index i = some j})
    (h : CompFam.fibreList f j = [i]) (v : ∀ i, (W i).module) :
    (singleFibre k H f W j i h).hom.hom (pureAt k H f W v j) = v i.1 :=
  (exists_singleFibre k H f W j i h).choose_spec v

theorem pairFibre_pureAt (i i' : {i : Fin n // f.index i = some j})
    (h : CompFam.fibreList f j = [i, i']) (v : ∀ i, (W i).module) :
    (pairFibre k H f W j i i' h).hom.hom (pureAt k H f W v j) =
      (v i.1 ⊗ₜ[k] v i'.1 : (W i.1).module ⊗[k] (W i'.1).module) :=
  (exists_pairFibre k H f W j i i' h).choose_spec v

variable {W' : (repFam k H (stdComp.{w} n)).total} (u : W ⟶ W')

theorem emptyFibre_naturality (h : CompFam.fibreList f j = []) :
    (Hom.functor (repHom k H f)).map u j ≫ (emptyFibre k H f W' j h).hom =
      (emptyFibre k H f W j h).hom :=
  repHom_hom_ext k H f W j fun v => by
    refine (congrArg (emptyFibre k H f W' j h).hom.hom (repHom_map_pureAt k H f u v j)).trans ?_
    exact (emptyFibre_pureAt k H f W' j h _).trans (emptyFibre_pureAt k H f W j h v).symm

theorem singleFibre_naturality (i : {i : Fin n // f.index i = some j})
    (h : CompFam.fibreList f j = [i]) :
    (Hom.functor (repHom k H f)).map u j ≫ (singleFibre k H f W' j i h).hom =
      (singleFibre k H f W j i h).hom ≫ u i.1 :=
  repHom_hom_ext k H f W j fun v => by
    refine (congrArg (singleFibre k H f W' j i h).hom.hom (repHom_map_pureAt k H f u v j)).trans ?_
    exact (singleFibre_pureAt k H f W' j i h _).trans
      (congrArg (u i.1).hom (singleFibre_pureAt k H f W j i h v)).symm

theorem pairFibre_naturality (i i' : {i : Fin n // f.index i = some j})
    (h : CompFam.fibreList f j = [i, i']) :
    (Hom.functor (repHom k H f)).map u j ≫ (pairFibre k H f W' j i i' h).hom =
      (pairFibre k H f W j i i' h).hom ≫ tensorMap (u i.1) (u i'.1) :=
  repHom_hom_ext k H f W j fun v => by
    refine (congrArg (pairFibre k H f W' j i i' h).hom.hom (repHom_map_pureAt k H f u v j)).trans ?_
    exact (pairFibre_pureAt k H f W' j i i' h _).trans
      (congrArg (tensorMap (u i.1) (u i'.1)).hom (pairFibre_pureAt k H f W j i i' h v)).symm

end Fibre

/-- The unit comodule is trivial. -/
def powTrivial : Canon.AlgebraicRep.trivial (powGroup k H) (ModuleCat.of k k) ≅
    (toPow k H).obj (𝟙_ (Comod.{w, w, w} k H)) :=
  (restrict (pointProj _)).mapIso (comodUnitIso k H).symm

/-- The tensor product of comodules is that of representations. -/
def powTensor (V W : Comod.{w, w, w} k H) :
    Canon.AlgebraicRep.tensor ((toPow k H).obj V) ((toPow k H).obj W) ≅
      (toPow k H).obj (V ⊗ W) :=
  (restrict (pointProj _)).mapIso (comodTensorIso k H V W).symm

theorem powTensor_naturality {V V' W W' : Comod.{w, w, w} k H} (a : V ⟶ V') (b : W ⟶ W') :
    tensorMap ((toPow k H).map a) ((toPow k H).map b) ≫ (powTensor k H V' W').hom =
      (powTensor k H V W).hom ≫ (toPow k H).map (a ▷ W ≫ V' ◁ b) :=
  Canon.AlgebraicRep.hom_ext (TensorProduct.ext' fun _ _ => rfl)

end FactorizationHomology.Bridge

end
