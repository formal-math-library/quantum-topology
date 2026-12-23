import Canon.Lemmas.BordismPresentation.StringNet.Value.Legs

/-!
# Rearranged composites of values

The laws of the calculus on legs for values given up to rotation: composites read in the other
direction, three cells in a row, and four cells round a crossing.

## Main results

* `BordismPresentation.StringNets.turned_glue_comm`: the two directions of a cut.
* `BordismPresentation.StringNets.turned_glue_assoc`: three cells in a row.
* `BordismPresentation.StringNets.turned_glue_exchange`: four cells round a crossing.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory
open _root_.BordismPresentation.StringNet

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- A rotation between transports is a rotation. -/
theorem turned_cast_rot {L L' U V : List (Leg C)} (e : L = U ++ V) (e' : V ++ U = L')
    (x : legCalculus.Val L) :
    Turned ⟨L, x⟩ ⟨L', legCalculus.cast e' (legCalculus.rot U V (legCalculus.cast e x))⟩ := by
  subst e e'
  exact ⟨U, V, x, rfl, rfl⟩

/-- A composite read in the other direction. -/
theorem turned_glue_comm {U X V : List (Leg C)} (a : legCalculus.Val (U ++ X))
    (b : legCalculus.Val (revFlip flipLeg X ++ V)) :
    ∃ (a' : legCalculus.Val (V ++ revFlip flipLeg X))
      (b' : legCalculus.Val (revFlip flipLeg (revFlip flipLeg X) ++ U)),
      Turned ⟨_, b⟩ ⟨_, a'⟩ ∧ Turned ⟨_, a⟩ ⟨_, b'⟩ ∧
        Turned ⟨_, legCalculus.glue U X V a b⟩
          ⟨_, legCalculus.glue V (revFlip flipLeg X) U a' b'⟩ := by
  refine ⟨legCalculus.rot (revFlip flipLeg X) V b,
    legCalculus.cast (congrArg (· ++ U) (revFlip_revFlip legCalculus.flip_flip X).symm)
      (legCalculus.rot U X a), ⟨_, _, b, rfl, rfl⟩, ⟨U, X, a, rfl, sigma_cast _ _⟩,
    U, V, legCalculus.glue U X V a b, rfl, ?_⟩
  exact congrArg (Sigma.mk (V ++ U)) (legCalculus.glue_comm U X V a b).symm

/-- Three cells in a row. -/
theorem turned_glue_assoc {P₁ P₂ P₃ R X Y : List (Leg C)} (a₁ : legCalculus.Val (P₁ ++ X))
    (a₂ : legCalculus.Val (revFlip flipLeg X ++ (P₂ ++ (Y ++ P₃))))
    (a : legCalculus.Val ((P₃ ++ P₁ ++ P₂) ++ Y))
    (a₃ : legCalculus.Val (revFlip flipLeg Y ++ R))
    (ha : ((P₃ ++ P₁ ++ P₂) ++ Y).Nodup)
    (ta : Turned ⟨_, legCalculus.glue P₁ X (P₂ ++ (Y ++ P₃)) a₁ a₂⟩ ⟨_, a⟩) :
    ∃ (a₂' : legCalculus.Val ((P₃ ++ revFlip flipLeg X ++ P₂) ++ Y))
      (w : legCalculus.Val (revFlip flipLeg X ++ (P₂ ++ R ++ P₃))),
      Turned ⟨_, a₂⟩ ⟨_, a₂'⟩ ∧
      Turned ⟨_, legCalculus.glue (P₃ ++ revFlip flipLeg X ++ P₂) Y R a₂' a₃⟩ ⟨_, w⟩ ∧
      Turned ⟨_, legCalculus.glue P₁ X (P₂ ++ R ++ P₃) a₁ w⟩
        ⟨_, legCalculus.glue (P₃ ++ P₁ ++ P₂) Y R a a₃⟩ := by
  have key := legCalculus.glue_assoc P₁ P₂ P₃ R X Y a₁ a₂ a₃
  have ea := Turned.eq ha (((turned_cast_rot (U := P₁ ++ P₂ ++ Y) (V := P₃) (by simp) (by simp)
    (legCalculus.glue P₁ X (P₂ ++ (Y ++ P₃)) a₁ a₂)).symm).trans ta)
  subst ea
  refine ⟨_, _, turned_cast_rot (U := revFlip flipLeg X ++ (P₂ ++ Y)) (V := P₃) (by simp)
    (by simp) a₂, turned_cast_rot (U := P₃) (V := revFlip flipLeg X ++ (P₂ ++ R)) (by simp)
      (by simp) _, ?_⟩
  refine Turned.symm ((turned_cast_rot (L := P₃ ++ P₁ ++ P₂ ++ R)
    (L' := P₁ ++ (P₂ ++ R ++ P₃)) (U := P₃) (V := P₁ ++ P₂ ++ R) (by simp) (by simp) _).trans ?_)
  exact (congrArg (Sigma.mk (P₁ ++ (P₂ ++ R ++ P₃))) key) ▸ Turned.refl _

/-- **Four cells round a crossing**: `P₁` upper left, `P₂` lower left, `P₃` lower right, `P₄`
upper right. -/
theorem turned_glue_exchange {P₁ P₂ P₃ P₄ H₁ H₂ J₁ J₂ : List (Leg C)}
    (A₁ : legCalculus.Val ((J₁ ++ P₁) ++ H₁))
    (A₂ : legCalculus.Val (revFlip flipLeg H₁ ++ (P₂ ++ J₂)))
    (B₁ : legCalculus.Val ((P₄ ++ revFlip flipLeg J₁) ++ H₂))
    (B₂ : legCalculus.Val (revFlip flipLeg H₂ ++ (revFlip flipLeg J₂ ++ P₃)))
    (a : legCalculus.Val ((P₁ ++ P₂) ++ (J₂ ++ J₁)))
    (b : legCalculus.Val (revFlip flipLeg (J₂ ++ J₁) ++ (P₃ ++ P₄)))
    (ha : ((P₁ ++ P₂) ++ (J₂ ++ J₁)).Nodup)
    (hb : (revFlip flipLeg (J₂ ++ J₁) ++ (P₃ ++ P₄)).Nodup)
    (ta : Turned ⟨_, legCalculus.glue (J₁ ++ P₁) H₁ (P₂ ++ J₂) A₁ A₂⟩ ⟨_, a⟩)
    (tb : Turned ⟨_, legCalculus.glue (P₄ ++ revFlip flipLeg J₁) H₂
      (revFlip flipLeg J₂ ++ P₃) B₁ B₂⟩ ⟨_, b⟩) :
    ∃ (a₁ : legCalculus.Val ((P₁ ++ H₁) ++ J₁))
      (b₁ : legCalculus.Val (revFlip flipLeg J₁ ++ (H₂ ++ P₄)))
      (a₂ : legCalculus.Val ((revFlip flipLeg H₁ ++ P₂) ++ J₂))
      (b₂ : legCalculus.Val (revFlip flipLeg J₂ ++ (P₃ ++ revFlip flipLeg H₂)))
      (T : legCalculus.Val ((P₄ ++ P₁) ++ (H₁ ++ H₂)))
      (B : legCalculus.Val (revFlip flipLeg (H₁ ++ H₂) ++ (P₂ ++ P₃))),
      Turned ⟨_, A₁⟩ ⟨_, a₁⟩ ∧ Turned ⟨_, B₁⟩ ⟨_, b₁⟩ ∧ Turned ⟨_, A₂⟩ ⟨_, a₂⟩ ∧
      Turned ⟨_, B₂⟩ ⟨_, b₂⟩ ∧
      Turned ⟨_, legCalculus.glue (P₁ ++ H₁) J₁ (H₂ ++ P₄) a₁ b₁⟩ ⟨_, T⟩ ∧
      Turned ⟨_, legCalculus.glue (revFlip flipLeg H₁ ++ P₂) J₂ (P₃ ++ revFlip flipLeg H₂) a₂ b₂⟩
        ⟨_, B⟩ ∧
      Turned ⟨_, legCalculus.glue (P₄ ++ P₁) (H₁ ++ H₂) (P₂ ++ P₃) T B⟩
        ⟨_, legCalculus.glue (P₁ ++ P₂) (J₂ ++ J₁) (P₃ ++ P₄) a b⟩ := by
  -- the four cells with the base points of the law
  obtain ⟨c₁, hc₁, t₁⟩ : ∃ c₁ : legCalculus.Val (P₁ ++ (H₁ ++ J₁)),
      legCalculus.cast (by simp) (legCalculus.rot (P₁ ++ H₁) J₁ (legCalculus.cast (by simp) c₁)) =
        A₁ ∧ Turned ⟨_, A₁⟩ ⟨_, c₁⟩ :=
    ⟨legCalculus.cast (by simp) (legCalculus.rot J₁ (P₁ ++ H₁) (legCalculus.cast (by simp) A₁)),
      by simp only [GlueOps.cast_cast, GlueOps.cast_rfl, legCalculus.rot_rot],
      turned_cast_rot _ _ _⟩
  obtain ⟨c₂, hc₂, t₂⟩ : ∃ c₂ : legCalculus.Val (P₂ ++ (J₂ ++ revFlip flipLeg H₁)),
      legCalculus.cast (by simp) (legCalculus.rot (P₂ ++ J₂) (revFlip flipLeg H₁)
        (legCalculus.cast (by simp) c₂)) = A₂ ∧ Turned ⟨_, A₂⟩ ⟨_, c₂⟩ :=
    ⟨legCalculus.cast (by simp) (legCalculus.rot (revFlip flipLeg H₁) (P₂ ++ J₂)
        (legCalculus.cast (by simp) A₂)),
      by simp only [GlueOps.cast_cast, GlueOps.cast_rfl, legCalculus.rot_rot],
      turned_cast_rot _ _ _⟩
  obtain ⟨d₁, hd₁, t₃⟩ : ∃ d₁ : legCalculus.Val (revFlip flipLeg J₁ ++ (H₂ ++ P₄)),
      legCalculus.cast (by simp) (legCalculus.rot (revFlip flipLeg J₁ ++ H₂) P₄
        (legCalculus.cast (by simp) d₁)) = B₁ ∧ Turned ⟨_, B₁⟩ ⟨_, d₁⟩ :=
    ⟨legCalculus.cast (by simp) (legCalculus.rot P₄ (revFlip flipLeg J₁ ++ H₂)
        (legCalculus.cast (by simp) B₁)),
      by simp only [GlueOps.cast_cast, GlueOps.cast_rfl, legCalculus.rot_rot],
      turned_cast_rot _ _ _⟩
  obtain ⟨d₂, hd₂, t₄⟩ : ∃ d₂ : legCalculus.Val (P₃ ++ (revFlip flipLeg H₂ ++ revFlip flipLeg J₂)),
      legCalculus.cast (by simp)
          (legCalculus.rot P₃ (revFlip flipLeg H₂ ++ revFlip flipLeg J₂) d₂) =
        B₂ ∧ Turned ⟨_, B₂⟩ ⟨_, d₂⟩ :=
    ⟨legCalculus.rot (revFlip flipLeg H₂ ++ revFlip flipLeg J₂) P₃ (legCalculus.cast (by simp) B₂),
      by simp only [GlueOps.cast_cast, GlueOps.cast_rfl, legCalculus.rot_rot],
      ⟨_, _, _, (sigma_cast _ B₂).symm, rfl⟩⟩
  have key := legCalculus.glue_exchange P₁ P₂ P₃ P₄ H₁ H₂ J₁ J₂ c₁ c₂ d₁ d₂
  have ea := Turned.eq ha (((turned_cast_rot (U := J₁) (V := P₁ ++ P₂ ++ J₂) (by simp) (by simp)
    (legCalculus.glue (J₁ ++ P₁) H₁ (P₂ ++ J₂) A₁ A₂)).symm).trans ta)
  have eb := Turned.eq hb (((turned_cast_rot (U := P₄)
    (V := revFlip flipLeg J₁ ++ (revFlip flipLeg J₂ ++ P₃)) (by simp) (by simp)
    (legCalculus.glue (P₄ ++ revFlip flipLeg J₁) H₂ (revFlip flipLeg J₂ ++ P₃) B₁ B₂)).symm).trans
      tb)
  subst ea eb
  refine ⟨legCalculus.cast (by simp) c₁, d₁,
    legCalculus.cast (by simp) (legCalculus.rot (P₂ ++ J₂) (revFlip flipLeg H₁)
      (legCalculus.cast (by simp) c₂)),
    legCalculus.cast (by simp) (legCalculus.rot (P₃ ++ revFlip flipLeg H₂) (revFlip flipLeg J₂)
      (legCalculus.cast (by simp) d₂)), _, _,
    t₁.trans (by rw [sigma_cast]; exact Turned.refl _), t₃,
    t₂.trans (turned_cast_rot _ _ _), t₄.trans (turned_cast_rot _ _ _),
    turned_cast_rot (U := P₁ ++ H₁ ++ H₂) (V := P₄) (by simp) (by simp) _,
    turned_cast_rot (U := revFlip flipLeg H₁ ++ P₂ ++ P₃) (V := revFlip flipLeg H₂) (by simp)
      (by simp) _, ?_⟩
  refine (turned_cast_rot (L := P₄ ++ P₁ ++ (P₂ ++ P₃)) (L' := P₁ ++ P₂ ++ (P₃ ++ P₄)) (U := P₄)
    (V := P₁ ++ P₂ ++ P₃) (by simp) (by simp) _).trans ?_
  subst hc₁ hc₂ hd₁ hd₂
  exact (congrArg (Sigma.mk (P₁ ++ P₂ ++ (P₃ ++ P₄))) key) ▸ Turned.refl _

end BordismPresentation.StringNets
