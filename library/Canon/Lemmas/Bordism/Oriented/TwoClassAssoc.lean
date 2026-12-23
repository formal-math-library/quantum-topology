/-
The associativity isomorphisms of the gluing of oriented bordisms and the classes of their
mapping cylinders.
-/
import Canon.Bordism.Glue
import Canon.Lemmas.Bordism.GluingAssoc
import Canon.Lemmas.Bordism.Oriented.TwoClassCalculus

/-!
# The associator of the gluing of oriented bordisms

For three composable oriented bordisms the two iterated gluings `(W₁ ∪ W₂) ∪ W₃` and
`W₁ ∪ (W₂ ∪ W₃)` are isomorphic by an isomorphism which respects the three pieces.  The class of
its mapping cylinder is natural for the horizontal composition of classes of bordisms between
bordisms, and satisfies the pentagon identity.

## Main definitions

* `BordismB.glueL W₁ W₂`, `BordismB.glueR W₁ W₂`: the maps of the two pieces into the carrier of
  `BordismB.glue W₁ W₂`.
* `BordismB.glueDiffeo φ φ'`: the isomorphism of the gluings which isomorphisms of the pieces
  induce.
* `BordismB.assocDiffeo W₁ W₂ W₃`: the isomorphism of bordisms from `glue (glue W₁ W₂) W₃` onto
  `glue W₁ (glue W₂ W₃)` which respects the three pieces.

## Main results

* `BordismB.IsGluing.exists_collarDiffeo`: isomorphisms of the pieces of two gluings induce an
  isomorphism of the gluings.
* `BordismB.TwoBordism.Class.hcomp_hcomp_vcomp_assoc`: naturality of the associator.
* `BordismB.pentagon_assocDiffeo`: the pentagon identity, for the isomorphisms.
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold

noncomputable section

namespace BordismB

variable {m : ℕ} {M N P Q R : ClosedOrientedManifold m}

/-- Isomorphisms of the pieces glue to an isomorphism of the gluings. -/
theorem IsGluing.exists_collarDiffeo {S T : BordismB M N} {S' T' : BordismB N P}
    {A B : BordismB M P} {a₁ : S.carrier → A.carrier} {a₂ : S'.carrier → A.carrier}
    {b₁ : T.carrier → B.carrier} {b₂ : T'.carrier → B.carrier} (h : IsGluing S S' A a₁ a₂)
    (h' : IsGluing T T' B b₁ b₂) (φ : CollarDiffeo S T) (φ' : CollarDiffeo S' T') :
    ∃ ψ : CollarDiffeo A B, (∀ p, ψ (a₁ p) = b₁ (φ p)) ∧ ∀ p, ψ (a₂ p) = b₂ (φ' p) := by
  have h'' : IsGluing S S' B (b₁ ∘ φ) (b₂ ∘ φ') :=
    h'.of_equiv_source φ.symm.toDiffeomorph φ.symm.preserves φ.symm.inCollar φ.symm.outCollar
      φ'.symm.toDiffeomorph φ'.symm.preserves φ'.symm.inCollar φ'.symm.outCollar
  obtain ⟨ψ, hψ₁, hψ₂⟩ := h.exists_comparison h''
  have hloc := h.isLocalDiffeomorph_comparison h'' hψ₁ hψ₂
  have hbij := h.bijective_comparison h'' hψ₁ hψ₂
  refine ⟨⟨hloc.diffeomorphOfBijective hbij, h.preserves_comparison h'' hψ₁ hψ₂, ?_, ?_⟩,
    hψ₁, hψ₂⟩
  · obtain ⟨ε, hε, hc⟩ := h.exists_inCollar
    obtain ⟨ε', hε', hc'⟩ := h''.exists_inCollar
    refine ⟨min ε ε', lt_min hε hε', fun p hp => ?_⟩
    change ψ (A.inCollar p) = B.inCollar p
    rw [← hc p (lt_of_lt_of_le hp (min_le_left _ _)), hψ₁,
      hc' p (lt_of_lt_of_le hp (min_le_right _ _))]
  · obtain ⟨ε, hε, hc⟩ := h.exists_outCollar
    obtain ⟨ε', hε', hc'⟩ := h''.exists_outCollar
    refine ⟨min ε ε', lt_min hε hε', fun p hp => ?_⟩
    change ψ (A.outCollar p) = B.outCollar p
    rw [← hc p (lt_of_lt_of_le hp (min_le_left _ _)), hψ₂,
      hc' p (lt_of_lt_of_le hp (min_le_right _ _))]

/-- An isomorphism of gluings is determined by its values on the two pieces. -/
theorem IsGluing.collarDiffeo_ext {S : BordismB M N} {S' : BordismB N P} {A B : BordismB M P}
    {a₁ : S.carrier → A.carrier} {a₂ : S'.carrier → A.carrier} (h : IsGluing S S' A a₁ a₂)
    {ψ χ : CollarDiffeo A B} (h₁ : ∀ p, ψ (a₁ p) = χ (a₁ p)) (h₂ : ∀ p, ψ (a₂ p) = χ (a₂ p)) :
    ψ = χ := by
  refine CollarDiffeo.ext fun x => ?_
  rcases h.exists_eq x with ⟨p, rfl⟩ | ⟨p, rfl⟩
  · exact h₁ p
  · exact h₂ p

/-- The map of the first bordism into the carrier of the gluing of two bordisms. -/
def glueL (W₁ : BordismB M N) (W₂ : BordismB N P) (w : W₁.carrier) : (glue W₁ W₂).carrier :=
  glueInl W₁ W₂ w

/-- The map of the second bordism into the carrier of the gluing of two bordisms. -/
def glueR (W₁ : BordismB M N) (W₂ : BordismB N P) (w : W₂.carrier) : (glue W₁ W₂).carrier :=
  glueInr W₁ W₂ w

/-- The gluing of two bordisms is a gluing by the maps of the two pieces. -/
theorem isGluing_glueL_glueR (W₁ : BordismB M N) (W₂ : BordismB N P) :
    IsGluing W₁ W₂ (glue W₁ W₂) (glueL W₁ W₂) (glueR W₁ W₂) :=
  isGluing_glue W₁ W₂

/-- Every point of a gluing of two bordisms lies in one of the two pieces. -/
theorem glue_cases (W₁ : BordismB M N) (W₂ : BordismB N P) (x : (glue W₁ W₂).carrier) :
    (∃ w, x = glueL W₁ W₂ w) ∨ ∃ w, x = glueR W₁ W₂ w := by
  rcases (isGluing_glueL_glueR W₁ W₂).exists_eq x with ⟨w, rfl⟩ | ⟨w, rfl⟩
  · exact Or.inl ⟨w, rfl⟩
  · exact Or.inr ⟨w, rfl⟩

section GlueDiffeo

variable {S T : BordismB M N} {S' T' : BordismB N P}

/-- The isomorphism of the gluings which two isomorphisms of the pieces induce. -/
def glueDiffeo (φ : CollarDiffeo S T) (φ' : CollarDiffeo S' T') :
    CollarDiffeo (glue S S') (glue T T') :=
  Classical.choose
    ((isGluing_glueL_glueR S S').exists_collarDiffeo (isGluing_glueL_glueR T T') φ φ')

/-- On the first piece of the gluing, the isomorphism of the gluings induced by `φ` and `φ'` is `φ`.
-/
@[simp]
theorem glueDiffeo_glueL (φ : CollarDiffeo S T) (φ' : CollarDiffeo S' T') (w : S.carrier) :
    glueDiffeo φ φ' (glueL S S' w) = glueL T T' (φ w) :=
  (Classical.choose_spec
    ((isGluing_glueL_glueR S S').exists_collarDiffeo (isGluing_glueL_glueR T T') φ φ')).1 w

/-- On the second piece of the gluing, the isomorphism of the gluings induced by `φ` and `φ'` is
`φ'`. -/
@[simp]
theorem glueDiffeo_glueR (φ : CollarDiffeo S T) (φ' : CollarDiffeo S' T') (w : S'.carrier) :
    glueDiffeo φ φ' (glueR S S' w) = glueR T T' (φ' w) :=
  (Classical.choose_spec
    ((isGluing_glueL_glueR S S').exists_collarDiffeo (isGluing_glueL_glueR T T') φ φ')).2 w

/-- The mapping cylinder of the gluing of two isomorphisms is the horizontal composite of the
mapping cylinders. -/
theorem TwoBordism.Class.hcomp_ofDiffeo_glue (φ : CollarDiffeo S T) (φ' : CollarDiffeo S' T') :
    TwoBordism.Class.hcomp (isGluing_glueL_glueR S S') (isGluing_glueL_glueR T T')
      (TwoBordism.Class.ofDiffeo φ) (TwoBordism.Class.ofDiffeo φ') =
        TwoBordism.Class.ofDiffeo (glueDiffeo φ φ') :=
  TwoBordism.Class.hcomp_ofDiffeo _ _ φ φ' _ (glueDiffeo_glueL φ φ') (glueDiffeo_glueR φ φ')

end GlueDiffeo

section Assoc

variable (W₁ : BordismB M N) (W₂ : BordismB N P) (W₃ : BordismB P Q)

/-- The two iterated gluings of three bordisms are isomorphic by an isomorphism which respects
the three pieces. -/
theorem exists_assocDiffeo :
    ∃ a : CollarDiffeo (glue (glue W₁ W₂) W₃) (glue W₁ (glue W₂ W₃)),
      (∀ w, a (glueL (glue W₁ W₂) W₃ (glueL W₁ W₂ w)) = glueL W₁ (glue W₂ W₃) w) ∧
      (∀ w, a (glueL (glue W₁ W₂) W₃ (glueR W₁ W₂ w)) =
        glueR W₁ (glue W₂ W₃) (glueL W₂ W₃ w)) ∧
      ∀ w, a (glueR (glue W₁ W₂) W₃ w) = glueR W₁ (glue W₂ W₃) (glueR W₂ W₃ w) := by
  have h₁₂ := isGluing_glueL_glueR W₁ W₂
  have h₂₃ := isGluing_glueL_glueR W₂ W₃
  have h := isGluing_glueL_glueR (glue W₁ W₂) W₃
  obtain ⟨a, ha₁, ha₂⟩ := (h₁₂.assoc h₂₃ h).exists_collarDiffeo
    (isGluing_glueL_glueR W₁ (glue W₂ W₃)) (CollarDiffeo.refl _) (CollarDiffeo.refl _)
  refine ⟨a, ha₁, fun w => ?_, fun w => ?_⟩
  · rw [← IsGluing.assocMap_left h₁₂ h₂₃ h w]
    exact ha₂ (glueL W₂ W₃ w)
  · rw [← IsGluing.assocMap_right h₁₂ h₂₃ h w]
    exact ha₂ (glueR W₂ W₃ w)

/-- The isomorphism of bordisms from `(W₁ ∪ W₂) ∪ W₃` onto `W₁ ∪ (W₂ ∪ W₃)` which respects the
three pieces. -/
def assocDiffeo : CollarDiffeo (glue (glue W₁ W₂) W₃) (glue W₁ (glue W₂ W₃)) :=
  Classical.choose (exists_assocDiffeo W₁ W₂ W₃)

/-- The associativity isomorphism of the gluing of three bordisms respects the first piece `W₁`. -/
@[simp]
theorem assocDiffeo_left (w : W₁.carrier) :
    assocDiffeo W₁ W₂ W₃ (glueL (glue W₁ W₂) W₃ (glueL W₁ W₂ w)) = glueL W₁ (glue W₂ W₃) w :=
  (Classical.choose_spec (exists_assocDiffeo W₁ W₂ W₃)).1 w

/-- The associativity isomorphism of the gluing of three bordisms respects the middle piece `W₂`. -/
@[simp]
theorem assocDiffeo_middle (w : W₂.carrier) :
    assocDiffeo W₁ W₂ W₃ (glueL (glue W₁ W₂) W₃ (glueR W₁ W₂ w)) =
      glueR W₁ (glue W₂ W₃) (glueL W₂ W₃ w) :=
  (Classical.choose_spec (exists_assocDiffeo W₁ W₂ W₃)).2.1 w

/-- The associativity isomorphism of the gluing of three bordisms respects the last piece `W₃`. -/
@[simp]
theorem assocDiffeo_right (w : W₃.carrier) :
    assocDiffeo W₁ W₂ W₃ (glueR (glue W₁ W₂) W₃ w) = glueR W₁ (glue W₂ W₃) (glueR W₂ W₃ w) :=
  (Classical.choose_spec (exists_assocDiffeo W₁ W₂ W₃)).2.2 w

end Assoc

/-- **Naturality of the associator.**  The class of the mapping cylinder of the associativity
isomorphism intertwines the two bracketings of the horizontal composite of three classes. -/
theorem TwoBordism.Class.hcomp_hcomp_vcomp_assoc {S₁ T₁ : BordismB M N} {S₂ T₂ : BordismB N P}
    {S₃ T₃ : BordismB P Q} (f : TwoBordism.Class S₁ T₁) (g : TwoBordism.Class S₂ T₂)
    (h : TwoBordism.Class S₃ T₃) :
    TwoBordism.Class.vcomp
        (TwoBordism.Class.hcomp (isGluing_glueL_glueR _ _) (isGluing_glueL_glueR _ _)
          (TwoBordism.Class.hcomp (isGluing_glueL_glueR _ _) (isGluing_glueL_glueR _ _) f g) h)
        (TwoBordism.Class.ofDiffeo (assocDiffeo T₁ T₂ T₃)) =
      TwoBordism.Class.vcomp (TwoBordism.Class.ofDiffeo (assocDiffeo S₁ S₂ S₃))
        (TwoBordism.Class.hcomp (isGluing_glueL_glueR _ _) (isGluing_glueL_glueR _ _) f
          (TwoBordism.Class.hcomp (isGluing_glueL_glueR _ _) (isGluing_glueL_glueR _ _) g h)) := by
  rw [TwoBordism.Class.hcomp_assoc (isGluing_glueL_glueR _ _) (isGluing_glueL_glueR _ _)
    (isGluing_glueL_glueR _ _) (isGluing_glueL_glueR _ _) (isGluing_glueL_glueR _ _)
    (isGluing_glueL_glueR _ _) f g h]
  refine TwoBordism.Class.hcomp_comm_ofDiffeo _ _ (isGluing_glueL_glueR _ _)
    (isGluing_glueL_glueR _ _) (assocDiffeo S₁ S₂ S₃) (assocDiffeo_left S₁ S₂ S₃) (fun x => ?_)
    (assocDiffeo T₁ T₂ T₃) (assocDiffeo_left T₁ T₂ T₃) (fun x => ?_) f _
  · rcases glue_cases S₂ S₃ x with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · rw [IsGluing.assocMap_left (isGluing_glueL_glueR _ _) (isGluing_glueL_glueR _ _)
        (isGluing_glueL_glueR _ _)]
      exact assocDiffeo_middle S₁ S₂ S₃ w
    · rw [IsGluing.assocMap_right (isGluing_glueL_glueR _ _) (isGluing_glueL_glueR _ _)
        (isGluing_glueL_glueR _ _)]
      exact assocDiffeo_right S₁ S₂ S₃ w
  · rcases glue_cases T₂ T₃ x with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · rw [IsGluing.assocMap_left (isGluing_glueL_glueR _ _) (isGluing_glueL_glueR _ _)
        (isGluing_glueL_glueR _ _)]
      exact assocDiffeo_middle T₁ T₂ T₃ w
    · rw [IsGluing.assocMap_right (isGluing_glueL_glueR _ _) (isGluing_glueL_glueR _ _)
        (isGluing_glueL_glueR _ _)]
      exact assocDiffeo_right T₁ T₂ T₃ w

/-- **The pentagon identity** for the associativity isomorphisms of the gluing of bordisms. -/
theorem pentagon_assocDiffeo (W₁ : BordismB M N) (W₂ : BordismB N P) (W₃ : BordismB P Q)
    (W₄ : BordismB Q R) :
    (glueDiffeo (assocDiffeo W₁ W₂ W₃) (CollarDiffeo.refl W₄)).trans
        ((assocDiffeo W₁ (glue W₂ W₃) W₄).trans
          (glueDiffeo (CollarDiffeo.refl W₁) (assocDiffeo W₂ W₃ W₄))) =
      (assocDiffeo (glue W₁ W₂) W₃ W₄).trans (assocDiffeo W₁ W₂ (glue W₃ W₄)) := by
  refine (isGluing_glueL_glueR _ _).collarDiffeo_ext (fun x => ?_) fun w₄ => ?_
  · rcases glue_cases (glue W₁ W₂) W₃ x with ⟨y, rfl⟩ | ⟨w₃, rfl⟩
    · rcases glue_cases W₁ W₂ y with ⟨w₁, rfl⟩ | ⟨w₂, rfl⟩
      · simp
      · simp
    · simp
  · simp

end BordismB
