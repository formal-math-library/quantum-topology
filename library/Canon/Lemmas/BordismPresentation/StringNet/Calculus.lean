import Mathlib.Data.List.Rotate

/-!
# The calculus of values of pictures in cells

A cell with labelled legs on its boundary, read counterclockwise from a base point, has a value.
Two values are composed along a common stretch of boundary and a value is turned to another base
point.  This file lists the laws of these operations that the comparison of cuttings of a cell
uses; the instance of a pivotal category is constructed elsewhere.
-/

namespace BordismPresentation.StringNets

universe u v

variable {ι : Type u}

/-- A list of labels read backwards, every label replaced by the opposite one. -/
def revFlip (flip : ι → ι) (L : List ι) : List ι :=
  (L.map flip).reverse

@[simp]
theorem revFlip_nil (flip : ι → ι) : revFlip flip [] = [] := rfl

@[simp]
theorem revFlip_append (flip : ι → ι) (L L' : List ι) :
    revFlip flip (L ++ L') = revFlip flip L' ++ revFlip flip L := by
  simp [revFlip]

@[simp]
theorem revFlip_singleton (flip : ι → ι) (l : ι) : revFlip flip [l] = [flip l] := rfl

theorem revFlip_revFlip {flip : ι → ι} (h : ∀ l, flip (flip l) = l) (L : List ι) :
    revFlip flip (revFlip flip L) = L := by
  simp [revFlip, Function.comp_def, h]

/-- Values of cells: for every word of labels a type, the rotation of words, the composition
along a common subword, and the value of parallel strands. -/
structure GlueOps (ι : Type u) where
  /-- The opposite label. -/
  flip : ι → ι
  /-- The values with a given word of legs. -/
  Val : List ι → Type v
  /-- Another base point. -/
  rot : ∀ U V, Val (U ++ V) → Val (V ++ U)
  /-- The composite along the word `X`. -/
  glue : ∀ U X V, Val (U ++ X) → Val (revFlip flip X ++ V) → Val (U ++ V)
  /-- The value of parallel strands. -/
  idv : ∀ X, Val (revFlip flip X ++ X)

namespace GlueOps

variable (G : GlueOps.{u, v} ι)

/-- A value for an equal word. -/
def cast {L L' : List ι} (h : L = L') (a : G.Val L) : G.Val L' :=
  h ▸ a

@[simp]
theorem cast_rfl {L : List ι} (a : G.Val L) : G.cast rfl a = a := rfl

@[simp]
theorem cast_cast {L L' L'' : List ι} (h : L = L') (h' : L' = L'') (a : G.Val L) :
    G.cast h' (G.cast h a) = G.cast (h.trans h') a := by
  subst h h'; rfl

end GlueOps

/-- The laws of values of cells. -/
structure GlueCalculus (ι : Type u) extends GlueOps.{u, v} ι where
  flip_flip : ∀ l, flip (flip l) = l
  rot_rot : ∀ U V (a : Val (U ++ V)), rot V U (rot U V a) = a
  rot_nil : ∀ U (a : Val U),
    rot [] U a = toGlueOps.cast (List.append_nil U).symm a
  rot_append : ∀ U V W (a : Val (U ++ (V ++ W))),
    rot V (W ++ U) (toGlueOps.cast (List.append_assoc V W U) (rot U (V ++ W) a)) =
      toGlueOps.cast (List.append_assoc W U V).symm
        (rot (U ++ V) W (toGlueOps.cast (List.append_assoc U V W).symm a))
  glue_idv : ∀ U X (a : Val (U ++ X)), glue U X X a (idv X) = a
  idv_append : ∀ X Y,
    idv (X ++ Y) = toGlueOps.cast (by simp)
      (rot (revFlip flip X ++ (X ++ Y)) (revFlip flip Y)
        (toGlueOps.cast (by simp)
          (glue (revFlip flip X ++ X) [] (Y ++ revFlip flip Y)
            (toGlueOps.cast (List.append_nil _).symm (idv X))
            (toGlueOps.cast (by simp) (rot (revFlip flip Y) Y (idv Y))))))
  idv_flip : ∀ l,
    rot (revFlip flip [l]) [l] (idv [l]) =
      toGlueOps.cast (by simp [flip_flip]) (idv [flip l])
  glue_comm : ∀ U X V (a : Val (U ++ X)) (b : Val (revFlip flip X ++ V)),
    rot U V (glue U X V a b) =
      glue V (revFlip flip X) U (rot (revFlip flip X) V b)
        (toGlueOps.cast (by rw [revFlip_revFlip flip_flip]) (rot U X a))
  /-- Three cells `1 | 2 | 3` in a row. -/
  glue_assoc : ∀ P₁ P₂ P₃ Q X Y (a₁ : Val (P₁ ++ X))
    (a₂ : Val (revFlip flip X ++ (P₂ ++ (Y ++ P₃)))) (a₃ : Val (revFlip flip Y ++ Q)),
    toGlueOps.cast (by simp)
        (rot P₃ (P₁ ++ P₂ ++ Q) (toGlueOps.cast (by simp)
          (glue (P₃ ++ P₁ ++ P₂) Y Q
            (toGlueOps.cast (by simp)
              (rot (P₁ ++ P₂ ++ Y) P₃ (toGlueOps.cast (by simp)
                (glue P₁ X (P₂ ++ (Y ++ P₃)) a₁ a₂))))
            a₃))) =
      glue P₁ X (P₂ ++ Q ++ P₃) a₁
        (toGlueOps.cast (by simp)
          (rot P₃ (revFlip flip X ++ (P₂ ++ Q)) (toGlueOps.cast (by simp)
            (glue (P₃ ++ revFlip flip X ++ P₂) Y Q
              (toGlueOps.cast (by simp)
                (rot (revFlip flip X ++ (P₂ ++ Y)) P₃ (toGlueOps.cast (by simp) a₂)))
              a₃))))
  /-- Four cells around a crossing of two cuts: `P₁` upper left, `P₂` lower left, `P₃` lower
  right, `P₄` upper right. -/
  glue_exchange : ∀ P₁ P₂ P₃ P₄ H₁ H₂ J₁ J₂ (a₁ : Val (P₁ ++ (H₁ ++ J₁)))
    (a₂ : Val (P₂ ++ (J₂ ++ revFlip flip H₁)))
    (b₁ : Val (revFlip flip J₁ ++ (H₂ ++ P₄)))
    (b₂ : Val (P₃ ++ (revFlip flip H₂ ++ revFlip flip J₂))),
    glue (P₁ ++ P₂) (J₂ ++ J₁) (P₃ ++ P₄)
        (toGlueOps.cast (by simp)
          (rot J₁ (P₁ ++ P₂ ++ J₂) (toGlueOps.cast (by simp)
            (glue (J₁ ++ P₁) H₁ (P₂ ++ J₂)
              (toGlueOps.cast (by simp) (rot (P₁ ++ H₁) J₁ (toGlueOps.cast (by simp) a₁)))
              (toGlueOps.cast (by simp)
                (rot (P₂ ++ J₂) (revFlip flip H₁) (toGlueOps.cast (by simp) a₂)))))))
        (toGlueOps.cast (by simp)
          (rot P₄ (revFlip flip J₁ ++ (revFlip flip J₂ ++ P₃)) (toGlueOps.cast (by simp)
            (glue (P₄ ++ revFlip flip J₁) H₂ (revFlip flip J₂ ++ P₃)
              (toGlueOps.cast (by simp)
                (rot (revFlip flip J₁ ++ H₂) P₄ (toGlueOps.cast (by simp) b₁)))
              (toGlueOps.cast (by simp)
                (rot P₃ (revFlip flip H₂ ++ revFlip flip J₂) b₂)))))) =
      toGlueOps.cast (by simp)
        (rot P₄ (P₁ ++ P₂ ++ P₃) (toGlueOps.cast (by simp)
          (glue (P₄ ++ P₁) (H₁ ++ H₂) (P₂ ++ P₃)
            (toGlueOps.cast (by simp)
              (rot (P₁ ++ H₁ ++ H₂) P₄ (toGlueOps.cast (by simp)
                (glue (P₁ ++ H₁) J₁ (H₂ ++ P₄) (toGlueOps.cast (by simp) a₁) b₁))))
            (toGlueOps.cast (by simp)
              (rot (revFlip flip H₁ ++ P₂ ++ P₃) (revFlip flip H₂) (toGlueOps.cast (by simp)
                (glue (revFlip flip H₁ ++ P₂) J₂ (P₃ ++ revFlip flip H₂)
                  (toGlueOps.cast (by simp)
                    (rot (P₂ ++ J₂) (revFlip flip H₁) (toGlueOps.cast (by simp) a₂)))
                  (toGlueOps.cast (by simp)
                    (rot (P₃ ++ revFlip flip H₂) (revFlip flip J₂)
                      (toGlueOps.cast (by simp) b₂))))))))))

end BordismPresentation.StringNets
