import Canon.Bridge.Proofs.FactorizationHomology.StandardAlgebra.RepPseudo
import Canon.Bridge.Proofs.FactorizationHomology.Representations.Equivalence

/-!
# Comodules at a member with one component

* `FactorizationHomology.Bridge.toPow`, `fromPow`: comodules over `H` as representations of the
  power of `Spec H` indexed by a point, and back;
* `toPowUnit`, `toPowCounit`: the two isomorphisms, identities on vectors;
* `coordwise`, `coordwiseIso`: morphisms of families given member by member.
-/

universe w

open CategoryTheory Limits PrTensor PrTensor.PrOp.Fam
open Canon (AlgebraicRep groupFunctorPi affineGroupPoints)
open Canon.AlgebraicRep (restrict)

noncomputable section

namespace FactorizationHomology.Bridge

section Coordwise

variable {k : Type w} [CommRing k] {m : ℕ} {C D : Fin m → Pr.{w, w, w+1} k}

/-- The morphism of families that applies a functor to each member. -/
def coordwise (F : ∀ i, (C i).carrier ⥤ (D i).carrier) (h₁ : ∀ i, (F i).Additive)
    (h₂ : ∀ i, (F i).Linear k) (h₃ : ∀ i, PreservesColimitsOfSize.{w, w} (F i)) :
    PrOp.Fam.of C ⟶ PrOp.Fam.of D :=
  Hom.mk' some (fun j => Pi.eval (fun i : {i : Fin m // some i = some j} =>
      (PrOp.Fam.of C).cat i.1) ⟨j, rfl⟩ ⋙ F j) fun j i x => by
    obtain rfl : i = ⟨j, rfl⟩ := Subtype.ext (Option.some_injective _ i.2)
    rw [← Functor.assoc, single_comp_eval_self]
    have := h₁ j
    have := h₂ j
    have := h₃ j
    exact ⟨inferInstance, inferInstance, inferInstance⟩

/-- Member by member isomorphisms to the identity give one for morphisms of families. -/
def coordwiseIso {F : ∀ i, (C i).carrier ⥤ (D i).carrier}
    {G : ∀ i, (D i).carrier ⥤ (C i).carrier} {h₁ : ∀ i, (F i).Additive}
    {h₂ : ∀ i, (F i).Linear k} {h₃ : ∀ i, PreservesColimitsOfSize.{w, w} (F i)}
    {g₁ : ∀ i, (G i).Additive}
    {g₂ : ∀ i, (G i).Linear k} {g₃ : ∀ i, PreservesColimitsOfSize.{w, w} (G i)}
    (e : ∀ i, F i ⋙ G i ≅ 𝟭 (C i).carrier) :
    coordwise F h₁ h₂ h₃ ≫ coordwise G g₁ g₂ g₃ ⟶ 𝟙 (PrOp.Fam.of C) :=
  ⟨NatIso.ofComponents (fun x => Pi.isoMk fun i => (e i).app (x i)) fun {x y} u =>
      funext fun i => (e i).hom.naturality (u i),
    funext fun o => by cases o <;> rfl⟩

end Coordwise

section Point

variable {k : Type w} [CommRing k] (G : CommAlgCat.{w} k ⥤ GrpCat.{w})

/-- The power indexed by a point projects to the group. -/
def pointProj : groupFunctorPi k G PUnit.{w + 1} ⟶ G where
  app R := GrpCat.ofHom (Pi.evalMonoidHom (fun _ => G.obj R) PUnit.unit)

/-- The group maps to the power indexed by a point. -/
def pointDiag : G ⟶ groupFunctorPi k G PUnit.{w + 1} where
  app R := GrpCat.ofHom (MonoidHom.pi fun _ => MonoidHom.id _)

theorem pointDiag_pointProj : 𝟙 G = pointDiag G ≫ pointProj G :=
  NatTrans.ext (funext fun _ => rfl)

theorem pointProj_pointDiag :
    𝟙 (groupFunctorPi k G PUnit.{w + 1}) = pointProj G ≫ pointDiag G :=
  NatTrans.ext (funext fun _ => rfl)

end Point

variable (k : Type w) [Field k] (H : Type w) [CommRing H] [HopfAlgebra k H]

/-- Comodules as representations of the power indexed by a point. -/
abbrev toPow : Comod.{w, w, w} k H ⥤
    AlgebraicRep (groupFunctorPi k (affineGroupPoints k H) PUnit.{w + 1}) :=
  comodToRep k H ⋙ restrict (pointProj (affineGroupPoints k H))

/-- Representations of the power indexed by a point as comodules. -/
abbrev fromPow : AlgebraicRep (groupFunctorPi k (affineGroupPoints k H) PUnit.{w + 1}) ⥤
    Comod.{w, w, w} k H :=
  restrict (pointDiag (affineGroupPoints k H)) ⋙ repToComod k H

instance : (repToComod k H).Additive where
  map_add := Comod.hom_ext rfl

instance : (repToComod k H).Linear k where
  map_smul _ _ := Comod.hom_ext rfl

instance preservesColimits_comodToRep : PreservesColimitsOfSize.{w, w} (comodToRep k H) :=
  (comodRepEquivalence k H).toAdjunction.leftAdjoint_preservesColimits

instance preservesColimits_repToComod : PreservesColimitsOfSize.{w, w} (repToComod k H) :=
  (comodRepEquivalence k H).symm.toAdjunction.leftAdjoint_preservesColimits

/-- Going to the power and back changes nothing. -/
def toPowUnit : toPow k H ⋙ fromPow k H ≅ 𝟭 (Comod.{w, w, w} k H) :=
  NatIso.ofComponents (fun V => (repToComod k H).mapIso
      (restrictCompIso (pointDiag (affineGroupPoints k H)) (pointProj (affineGroupPoints k H))
        (pointDiag_pointProj (affineGroupPoints k H)) ((comodToRep k H).obj V) ≪≫
          restrictIdIso rfl _) ≪≫
      ((comodRepEquivalence k H).unitIso.app V).symm)
    fun _ => Comod.hom_ext rfl

/-- Going from the power and back changes nothing. -/
def toPowCounit : fromPow k H ⋙ toPow k H ≅ 𝟭 _ :=
  NatIso.ofComponents (fun V => (restrict (pointProj (affineGroupPoints k H))).mapIso
      ((comodRepEquivalence k H).counitIso.app
        ((restrict (pointDiag (affineGroupPoints k H))).obj V)) ≪≫
      restrictCompIso (pointProj (affineGroupPoints k H)) (pointDiag (affineGroupPoints k H))
        (pointProj_pointDiag (affineGroupPoints k H)) V ≪≫
      restrictIdIso rfl _)
    fun _ => Canon.AlgebraicRep.hom_ext rfl

/-- The triangle identity of the two isomorphisms. -/
theorem toPow_triangle (V : Comod.{w, w, w} k H) :
    (toPowCounit k H).inv.app ((toPow k H).obj V) ≫ (toPow k H).map ((toPowUnit k H).hom.app V) =
      𝟙 ((toPow k H).obj V) :=
  Canon.AlgebraicRep.hom_ext rfl

end FactorizationHomology.Bridge

end
