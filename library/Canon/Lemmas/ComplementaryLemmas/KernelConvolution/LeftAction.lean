import Canon.Lemmas.ComplementaryLemmas.KernelConvolution.Monoidal
import Mathlib.CategoryTheory.Monoidal.Action.Basic

/-!
# The monoidal category of kernels acts on sheaves
-/

universe v u v₁ u₁

open CategoryTheory MonoidalCategory Functor.OplaxMonoidal AlgebraicGeometry Limits

noncomputable section

namespace ComplementaryLemmas.KernelConvolution

variable {C : Type u} [Category.{v} C] [HasPullbacks C] {X S : C} {f : X ⟶ S}
  {F : SheafFormalism.{v, u, v₁, u₁} C} {W Q : C} {a : W ⟶ X} {b : W ⟶ Q} {g : Q ⟶ S}

namespace Action

variable (A : Action f (pullback.fst f f) (pullback.snd f f) F) (B : Action f a b F)

/-- The action of `K * l` for a map `l` of kernels. -/
lemma whiskerLeft_act (hW : IsPullback a b f g) (K : F.D (pullback f f)) {L L' : F.D (pullback f f)}
    (l : L ⟶ L') (G : F.D W) :
    (B.act.map ((A.act.obj K).map l)).app G = (associator A B hW K L G).hom ≫
      (B.act.obj K).map ((B.act.map l).app G) ≫ (associator A B hW K L' G).inv := by
  have h := associator_naturality A B (𝟙 K) l (𝟙 G) hW
  rw [map_id_left, map_id_right, map_id_left, map_id_right] at h
  rw [← Category.assoc, Iso.eq_comp_inv, h]

/-- The action of `k * L` for a map `k` of kernels. -/
lemma whiskerRight_act (hW : IsPullback a b f g) {K K' : F.D (pullback f f)} (k : K ⟶ K')
    (L : F.D (pullback f f)) (G : F.D W) :
    (B.act.map ((A.act.map k).app L)).app G = (associator A B hW K L G).hom ≫
      (B.act.map k).app ((B.act.obj L).obj G) ≫ (associator A B hW K' L G).inv := by
  have h := associator_naturality A B k (𝟙 L) (𝟙 G) hW
  rw [map_id_right, map_id_right, map_id_left, CategoryTheory.Functor.map_id, map_id_right] at h
  rw [← Category.assoc, Iso.eq_comp_inv, h]

end Action

/-- The monoidal category of kernels acts on the sheaves on `W`. -/
@[implicit_reducible]
def monoidalLeftAction (A : Action f (pullback.fst f f) (pullback.snd f f) F) (B : Action f a b F)
    (hW : IsPullback a b f g) {P : MorphismProperty C} (O : UnitKernel f F P)
    (hl : ∀ K, IsIso (A.leftUnitorHom O K)) (hr : ∀ K, IsIso (A.rightUnitorHom O K))
    (hB : ∀ G, IsIso (B.leftUnitorHom O G)) :
    letI := monoidalCategory A O hl hr
    MonoidalLeftAction (Kernel f F) (F.D W) :=
  letI := monoidalCategory A O hl hr
  { actionObj K G := (B.act.obj K).obj G
    actionHomLeft k G := (B.act.map k).app G
    actionHomRight K _ _ m := (B.act.obj K).map m
    actionHom k m := B.map k m
    actionAssocIso K L G := A.associator B hW K L G
    actionUnitIso G := @asIso _ _ _ _ (B.leftUnitorHom O G) (hB G)
    actionHom_def _ _ := rfl
    actionHomRight_id K G := (B.act.obj K).map_id G
    id_actionHomLeft K G := congrArg (fun t => t.app G) (B.act.map_id K)
    actionHom_comp k k' m m' := (B.map_comp_map k m k' m').symm
    actionAssocIso_hom_naturality k l m := A.associator_naturality B k l m hW
    actionUnitIso_hom_naturality m := (B.leftUnitorHom_naturality O m).symm
    whiskerLeft_actionHomLeft K _ _ l G := A.whiskerLeft_act B hW K l G
    whiskerRight_actionHomLeft L k G := A.whiskerRight_act B hW k L G
    associator_actionHom K L M G := A.pentagon_act B hW K L M G
    leftUnitor_actionHom K G :=
      (B.map_id_right (A.leftUnitorHom O K) G).symm.trans (A.leftUnitor_map B O hW K G).symm
    rightUnitor_actionHom K G := (A.triangle_act B O hW K G).symm }

end ComplementaryLemmas.KernelConvolution
