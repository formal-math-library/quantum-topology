import Canon.Lemmas.BordismPresentation.StringNet.Words.Glue
import Canon.Lemmas.BordismPresentation.StringNet.Words.LineTurn

/-!
# The calculus of values with legs in a pivotal category

The rotation of legs, the composition along legs and parallel strands of a pivotal category
satisfy the laws of `GlueCalculus`.

## Main definitions

* `BordismPresentation.StringNets.lineCalculus`: the operations `lineOps` with their laws.
-/

open _root_.BordismPresentation.StringNet (lineObj opposite glueLines)

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Autonomous

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- A full turn of a value with legs is the identity. -/
theorem linePairing_isCyclic : (linePairing (C := C)).IsCyclic :=
  fun U V _ _ h h' a => turn_turn U V h h' a

/-- The operations on values with legs are those of bending along the signed colours. -/
theorem lineOps_eq : (lineOps : GlueOps.{u, v} (C × Bool)) = linePairing.ops := by
  have hr : (rotateBy : ∀ U V : List (C × Bool), (𝟙_ C ⟶ lineObj (U ++ V)) → _) =
      fun U V a => linePairing.turn U V rfl rfl a := by
    funext U V a
    exact rotateBy_eq U V a
  have hg : (glueLines : ∀ U X W : List (C × Bool), (𝟙_ C ⟶ lineObj (U ++ X)) → _) =
      fun U X W a b => a ≫ inWord U [] (by simp) (by simp) (linePairing.bend X rfl b) := by
    funext U X W a b
    exact glueLines_eq U X W a b rfl _ _
  have hi : (nestedTurnOn : ∀ X : List (C × Bool), 𝟙_ C ⟶ _) = linePairing.cup := by
    funext X
    exact nestedTurnOn_eq X
  unfold lineOps LetterPairing.ops
  congr 1

/-- A calculus with the same operations, given by other definitions. -/
def GlueCalculus.copy {ι : Type*} (G : GlueCalculus.{_, v} ι) (O : GlueOps.{_, v} ι)
    (h : O = G.toGlueOps) : GlueCalculus.{_, v} ι where
  toGlueOps := O
  flip_flip := by subst h; exact G.flip_flip
  rot_rot := by subst h; exact G.rot_rot
  rot_nil := by subst h; exact G.rot_nil
  rot_append := by subst h; exact G.rot_append
  glue_idv := by subst h; exact G.glue_idv
  idv_append := by subst h; exact G.idv_append
  idv_flip := by subst h; exact G.idv_flip
  glue_comm := by subst h; exact G.glue_comm
  glue_assoc := by subst h; exact G.glue_assoc
  glue_exchange := by subst h; exact G.glue_exchange

/-- The rotation of legs, the composition along legs and parallel strands of a pivotal category,
with their laws. -/
def lineCalculus : GlueCalculus.{u, v} (C × Bool) :=
  (linePairing.calculus linePairing_isCyclic).copy lineOps lineOps_eq

end BordismPresentation.StringNets
