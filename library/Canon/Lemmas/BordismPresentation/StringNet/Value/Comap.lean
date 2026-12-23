import Canon.Lemmas.BordismPresentation.StringNet.Calculus

/-!
# The calculus of values for labels over labels

A map of labels that commutes with the opposites pulls a calculus of values back: a value with
the finer labels is one with their images.

## Main definitions

* `BordismPresentation.StringNets.GlueCalculus.comap`: the pulled back calculus.
-/

namespace BordismPresentation.StringNets

universe u u' v

variable {ι : Type u} {κ : Type u'}

theorem map_revFlip {flip : ι → ι} {flipK : κ → κ} {f : κ → ι} (hf : ∀ x, f (flipK x) = flip (f x))
    (X : List κ) : (revFlip flipK X).map f = revFlip flip (X.map f) := by
  simp [revFlip, List.map_reverse, Function.comp_def, hf]

namespace GlueOps

variable (G : GlueOps.{u, v} ι)

theorem cast_heq {L L' : List ι} (h : L = L') (a : G.Val L) : HEq (G.cast h a) a := by
  subst h; rfl

theorem rot_heq {U U' V V' : List ι} (hU : U = U') (hV : V = V') {a : G.Val (U ++ V)}
    {a' : G.Val (U' ++ V')} (ha : HEq a a') : HEq (G.rot U V a) (G.rot U' V' a') := by
  subst hU hV; rw [eq_of_heq ha]

theorem glue_heq {U U' X X' V V' : List ι} (hU : U = U') (hX : X = X') (hV : V = V')
    {a : G.Val (U ++ X)} {a' : G.Val (U' ++ X')} (ha : HEq a a')
    {b : G.Val (revFlip G.flip X ++ V)} {b' : G.Val (revFlip G.flip X' ++ V')} (hb : HEq b b') :
    HEq (G.glue U X V a b) (G.glue U' X' V' a' b') := by
  subst hU hX hV; rw [eq_of_heq ha, eq_of_heq hb]

theorem idv_heq {X X' : List ι} (hX : X = X') : HEq (G.idv X) (G.idv X') := by
  subst hX; rfl

/-- The operations pulled back along a map of labels. -/
def comap (f : κ → ι) (flipK : κ → κ) (hf : ∀ x, f (flipK x) = G.flip (f x)) :
    GlueOps.{u', v} κ where
  flip := flipK
  Val L := G.Val (L.map f)
  rot U V a := G.cast List.map_append.symm
    (G.rot (U.map f) (V.map f) (G.cast List.map_append a))
  glue U X V a b := G.cast List.map_append.symm
    (G.glue (U.map f) (X.map f) (V.map f) (G.cast List.map_append a)
      (G.cast (by rw [List.map_append, map_revFlip hf]) b))
  idv X := G.cast (by rw [List.map_append, map_revFlip hf]) (G.idv (X.map f))

end GlueOps

namespace GlueCalculus

open GlueOps

/-- The calculus pulled back along a map of labels. -/
def comap (G : GlueCalculus.{u, v} ι) (f : κ → ι) (flipK : κ → κ)
    (hf : ∀ x, f (flipK x) = G.flip (f x)) (hK : ∀ x, flipK (flipK x) = x) :
    GlueCalculus.{u', v} κ where
  toGlueOps := G.toGlueOps.comap f flipK hf
  flip_flip := hK
  rot_rot U V a := by
    have key := heq_of_eq (G.rot_rot (U.map f) (V.map f) (G.cast List.map_append a))
    refine eq_of_heq (HEq.trans ?_ (key.trans (G.cast_heq _ _)))
    dsimp only [GlueOps.comap]
    repeat' first
      | exact HEq.rfl
      | refine (cast_heq _ _ _).trans ?_
      | refine HEq.trans ?_ (cast_heq _ _ _).symm
      | refine rot_heq _ ?_ ?_ ?_
      | refine glue_heq _ ?_ ?_ ?_ ?_ ?_
      | refine idv_heq _ ?_
      | simp
  rot_nil U a := by
    have key := heq_of_eq (G.rot_nil (U.map f) (G.cast (by simp) a))
    refine eq_of_heq (HEq.trans ?_ (key.trans ?_))
    all_goals
      dsimp only [GlueOps.comap]
      repeat' first
        | exact HEq.rfl
        | refine (cast_heq _ _ _).trans ?_
        | refine HEq.trans ?_ (cast_heq _ _ _).symm
  rot_append U V W a := by
    have key := heq_of_eq (G.rot_append (U.map f) (V.map f) (W.map f) (G.cast (by simp) a))
    refine eq_of_heq (HEq.trans ?_ (key.trans ?_))
    all_goals
      dsimp only [GlueOps.comap]
      repeat' first
        | exact HEq.rfl
        | refine (cast_heq _ _ _).trans ?_
        | refine HEq.trans ?_ (cast_heq _ _ _).symm
        | refine rot_heq _ ?_ ?_ ?_
        | refine glue_heq _ ?_ ?_ ?_ ?_ ?_
        | refine idv_heq _ ?_
        | simp
  glue_idv U X a := by
    have key := heq_of_eq (G.glue_idv (U.map f) (X.map f) (G.cast List.map_append a))
    refine eq_of_heq (HEq.trans ?_ (key.trans (G.cast_heq _ _)))
    dsimp only [GlueOps.comap]
    repeat' first
      | exact HEq.rfl
      | refine (cast_heq _ _ _).trans ?_
      | refine HEq.trans ?_ (cast_heq _ _ _).symm
      | refine rot_heq _ ?_ ?_ ?_
      | refine glue_heq _ ?_ ?_ ?_ ?_ ?_
      | refine idv_heq _ ?_
      | simp
  idv_append X Y := by
    have key := heq_of_eq (G.idv_append (X.map f) (Y.map f))
    refine eq_of_heq (HEq.trans ?_ (key.trans ?_))
    all_goals
      dsimp only [GlueOps.comap]
      repeat' first
        | exact HEq.rfl
        | refine (cast_heq _ _ _).trans ?_
        | refine HEq.trans ?_ (cast_heq _ _ _).symm
        | refine rot_heq _ ?_ ?_ ?_
        | refine glue_heq _ ?_ ?_ ?_ ?_ ?_
        | refine idv_heq _ ?_
        | simp [map_revFlip hf]
  idv_flip l := by
    have key := heq_of_eq (G.idv_flip (f l))
    refine eq_of_heq (HEq.trans ?_ (key.trans ?_))
    all_goals
      dsimp only [GlueOps.comap]
      repeat' first
        | exact HEq.rfl
        | refine (cast_heq _ _ _).trans ?_
        | refine HEq.trans ?_ (cast_heq _ _ _).symm
        | refine rot_heq _ ?_ ?_ ?_
        | refine glue_heq _ ?_ ?_ ?_ ?_ ?_
        | refine idv_heq _ ?_
        | simp [hf]
  glue_comm U X V a b := by
    have key := heq_of_eq (G.glue_comm (U.map f) (X.map f) (V.map f) (G.cast List.map_append a)
      (G.cast (by simp [map_revFlip hf, GlueOps.comap]) b))
    refine eq_of_heq (HEq.trans ?_ (key.trans ?_))
    all_goals
      dsimp only [GlueOps.comap]
      repeat' first
        | exact HEq.rfl
        | refine (cast_heq _ _ _).trans ?_
        | refine HEq.trans ?_ (cast_heq _ _ _).symm
        | refine rot_heq _ ?_ ?_ ?_
        | refine glue_heq _ ?_ ?_ ?_ ?_ ?_
        | refine idv_heq _ ?_
        | simp [map_revFlip hf]
  glue_assoc P₁ P₂ P₃ Q X Y a₁ a₂ a₃ := by
    have key := heq_of_eq (G.glue_assoc (P₁.map f) (P₂.map f) (P₃.map f) (Q.map f) (X.map f)
      (Y.map f) (G.cast List.map_append a₁) (G.cast (by simp [map_revFlip hf, GlueOps.comap]) a₂)
      (G.cast (by simp [map_revFlip hf, GlueOps.comap]) a₃))
    refine eq_of_heq (HEq.trans ?_ (key.trans ?_))
    all_goals
      dsimp only [GlueOps.comap]
      repeat' first
        | exact HEq.rfl
        | refine (cast_heq _ _ _).trans ?_
        | refine HEq.trans ?_ (cast_heq _ _ _).symm
        | refine rot_heq _ ?_ ?_ ?_
        | refine glue_heq _ ?_ ?_ ?_ ?_ ?_
        | refine idv_heq _ ?_
        | simp [map_revFlip hf]
  glue_exchange P₁ P₂ P₃ P₄ H₁ H₂ J₁ J₂ a₁ a₂ b₁ b₂ := by
    have key := heq_of_eq (G.glue_exchange (P₁.map f) (P₂.map f) (P₃.map f) (P₄.map f) (H₁.map f)
      (H₂.map f) (J₁.map f) (J₂.map f) (G.cast (by simp) a₁)
      (G.cast (by simp [map_revFlip hf, GlueOps.comap]) a₂)
      (G.cast (by simp [map_revFlip hf, GlueOps.comap]) b₁)
      (G.cast (by simp [map_revFlip hf, GlueOps.comap]) b₂))
    refine eq_of_heq (HEq.trans ?_ (key.trans ?_))
    all_goals
      dsimp only [GlueOps.comap]
      repeat' first
        | exact HEq.rfl
        | refine (cast_heq _ _ _).trans ?_
        | refine HEq.trans ?_ (cast_heq _ _ _).symm
        | refine rot_heq _ ?_ ?_ ?_
        | refine glue_heq _ ?_ ?_ ?_ ?_ ?_
        | refine idv_heq _ ?_
        | simp [map_revFlip hf]

end GlueCalculus

end BordismPresentation.StringNets
