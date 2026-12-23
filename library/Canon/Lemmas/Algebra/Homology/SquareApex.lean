import Canon.Lemmas.Algebra.Homology.BiprodCochain
import Canon.Lemmas.Algebra.Homology.SquareRotation

/-!
# The complexes representing squares on a span and on a cospan

For a span `b ⟵ a ⟶ c` of complexes, morphisms out of the cone of `a ⊞ a ⟶ a ⊞ (b ⊞ c)` are the
families on `a`, `b`, `c` and two shifted families on `a`.  This cone is homotopy equivalent to the
cone of `a ⟶ b ⊞ c`.  Dually morphisms into the cocone of `b ⊞ (c ⊞ d) ⟶ d ⊞ d` are the families
into `b`, `c`, `d` and two shifted families into `d`, and it is homotopy equivalent to the cocone
of `b ⊞ c ⟶ d`.  So the comparison map of a square out of the first is a homotopy equivalence
exactly when that into the second is.

## Main results

* `CochainComplex.spanApex.ext`, `CochainComplex.spanApex.desc_leg`: morphisms out of the apex.
* `CochainComplex.cospanApex.ext`, `CochainComplex.cospanApex.lift_leg`: morphisms into the apex.
* `CochainComplex.isIso_quotient_comparison_iff`: the two comparisons of a square.
-/

universe v u

open CategoryTheory Limits CochainComplex.HomComplex

noncomputable section

namespace CochainComplex

variable {A : Type u} [Category.{v} A] [Preadditive A] [HasBinaryBiproducts A]
  {a b c d : CochainComplex A ℤ}

namespace spanApex

variable (φ : a ⟶ b) (γ : a ⟶ c)

/-- The map whose cone represents the families on a span. -/
abbrev edgesMap : a ⊞ a ⟶ a ⊞ (b ⊞ c) :=
  biprod.desc (biprod.lift (-𝟙 a) (φ ≫ biprod.inl)) (biprod.lift (-𝟙 a) (γ ≫ biprod.inr))

/-- The leg at the first corner. -/
def diag : a ⟶ mappingCone (edgesMap φ γ) :=
  biprod.inl ≫ mappingCone.inr (edgesMap φ γ)

/-- The leg at the corner to the right. -/
def right : b ⟶ mappingCone (edgesMap φ γ) :=
  biprod.inl ≫ biprod.inr ≫ mappingCone.inr (edgesMap φ γ)

/-- The leg at the corner below. -/
def bottom : c ⟶ mappingCone (edgesMap φ γ) :=
  biprod.inr ≫ biprod.inr ≫ mappingCone.inr (edgesMap φ γ)

/-- The leg on the edge to the right. -/
def upperCell : Cochain a (mappingCone (edgesMap φ γ)) (-1) :=
  (Cochain.ofHom (biprod.inl : a ⟶ a ⊞ a)).comp (mappingCone.inl (edgesMap φ γ)) (zero_add (-1))

/-- The leg on the edge below. -/
def lowerCell : Cochain a (mappingCone (edgesMap φ γ)) (-1) :=
  (Cochain.ofHom (biprod.inr : a ⟶ a ⊞ a)).comp (mappingCone.inl (edgesMap φ γ)) (zero_add (-1))

/-- The equation of the leg on the edge to the right. -/
theorem δ_upperCell : δ (-1) 0 (upperCell φ γ) =
    Cochain.ofHom (φ ≫ right φ γ) - Cochain.ofHom (diag φ γ) := by
  rw [upperCell, δ_ofHom_comp, mappingCone.δ_inl, ← Cochain.ofHom_comp, sub_eq_add_neg,
    ← Cochain.ofHom_neg, ← Cochain.ofHom_add]
  refine congrArg Cochain.ofHom ?_
  rw [diag, right, biprod.inl_desc_assoc, biprod.lift_eq]
  simp only [Preadditive.add_comp, Category.assoc, Preadditive.neg_comp, Category.id_comp]
  abel

/-- The equation of the leg on the edge below. -/
theorem δ_lowerCell : δ (-1) 0 (lowerCell φ γ) =
    Cochain.ofHom (γ ≫ bottom φ γ) - Cochain.ofHom (diag φ γ) := by
  rw [lowerCell, δ_ofHom_comp, mappingCone.δ_inl, ← Cochain.ofHom_comp, sub_eq_add_neg,
    ← Cochain.ofHom_neg, ← Cochain.ofHom_add]
  refine congrArg Cochain.ofHom ?_
  rw [diag, bottom, biprod.inr_desc_assoc, biprod.lift_eq]
  simp only [Preadditive.add_comp, Category.assoc, Preadditive.neg_comp, Category.id_comp]
  abel

variable {φ γ} {V : CochainComplex A ℤ}

/-- Morphisms out of the apex are determined by their composites with the five legs. -/
theorem ext {n m : ℤ} (hm : m + 1 = n) {ψ ψ' : Cochain (mappingCone (edgesMap φ γ)) V n}
    (h₀ : (Cochain.ofHom (diag φ γ)).comp ψ (zero_add n) =
      (Cochain.ofHom (diag φ γ)).comp ψ' (zero_add n))
    (h₁ : (Cochain.ofHom (right φ γ)).comp ψ (zero_add n) =
      (Cochain.ofHom (right φ γ)).comp ψ' (zero_add n))
    (h₂ : (Cochain.ofHom (bottom φ γ)).comp ψ (zero_add n) =
      (Cochain.ofHom (bottom φ γ)).comp ψ' (zero_add n))
    (e₁ : (upperCell φ γ).comp ψ (show -1 + n = m by lia) =
      (upperCell φ γ).comp ψ' (show -1 + n = m by lia))
    (e₂ : (lowerCell φ γ).comp ψ (show -1 + n = m by lia) =
      (lowerCell φ γ).comp ψ' (show -1 + n = m by lia)) : ψ = ψ' := by
  simp only [diag, right, bottom, upperCell, lowerCell, Cochain.ofHom_comp,
    Cochain.comp_assoc_of_first_is_zero_cochain] at h₀ h₁ h₂ e₁ e₂
  rw [mappingCone.ext_cochain_from_iff (edgesMap φ γ) m n hm]
  exact ⟨Cochain.ext_biprod_from e₁ e₂,
    Cochain.ext_biprod_from h₀ (Cochain.ext_biprod_from h₁ h₂)⟩

/-- The morphism out of the apex with given composites with the five legs. -/
def desc {n m : ℤ} (hm : m + 1 = n) (φ₀ : Cochain a V n) (φ₁ : Cochain b V n)
    (φ₂ : Cochain c V n) (η₁ η₂ : Cochain a V m) :
    Cochain (mappingCone (edgesMap φ γ)) V n :=
  mappingCone.descCochain (edgesMap φ γ) (Cochain.biprodDesc η₁ η₂)
    (Cochain.biprodDesc φ₀ (Cochain.biprodDesc φ₁ φ₂)) hm

/-- The composites of the morphism of given families with the legs. -/
theorem desc_leg {n m : ℤ} (hm : m + 1 = n) (φ₀ : Cochain a V n) (φ₁ : Cochain b V n)
    (φ₂ : Cochain c V n) (η₁ η₂ : Cochain a V m) :
    (Cochain.ofHom (diag φ γ)).comp (desc hm φ₀ φ₁ φ₂ η₁ η₂) (zero_add n) = φ₀ ∧
      (Cochain.ofHom (right φ γ)).comp (desc hm φ₀ φ₁ φ₂ η₁ η₂) (zero_add n) = φ₁ ∧
      (Cochain.ofHom (bottom φ γ)).comp (desc hm φ₀ φ₁ φ₂ η₁ η₂) (zero_add n) = φ₂ ∧
      (upperCell φ γ).comp (desc hm φ₀ φ₁ φ₂ η₁ η₂) (show -1 + n = m by lia) = η₁ ∧
      (lowerCell φ γ).comp (desc hm φ₀ φ₁ φ₂ η₁ η₂) (show -1 + n = m by lia) = η₂ := by
  simp only [diag, right, bottom, upperCell, lowerCell, desc, Cochain.ofHom_comp,
    Cochain.comp_assoc_of_first_is_zero_cochain, mappingCone.inl_descCochain,
    mappingCone.inr_descCochain, Cochain.inl_comp_biprodDesc, Cochain.inr_comp_biprodDesc,
    and_self]

variable (φ γ)

/-- The inclusion of the cone of `a ⟶ b ⊞ c`. -/
def fromCone : mappingCone (biprod.lift φ (-γ)) ⟶ mappingCone (edgesMap φ γ) :=
  mappingCone.desc _ (upperCell φ γ - lowerCell φ γ) (biprod.desc (right φ γ) (bottom φ γ)) (by
    rw [δ_sub, δ_upperCell, δ_lowerCell, biprod.lift_desc, Preadditive.neg_comp,
      ← sub_eq_add_neg, Cochain.ofHom_sub]
    abel)

/-- The projection to the cone of `a ⟶ b ⊞ c`. -/
def toCone : mappingCone (edgesMap φ γ) ⟶ mappingCone (biprod.lift φ (-γ)) :=
  mappingCone.desc _ (Cochain.biprodDesc (mappingCone.inl (biprod.lift φ (-γ))) 0)
    (biprod.desc (γ ≫ biprod.inr ≫ mappingCone.inr (biprod.lift φ (-γ)))
      (mappingCone.inr (biprod.lift φ (-γ)))) (by
    refine Cochain.ext_biprod_from ?_ ?_ <;>
      rw [← δ_ofHom_comp, ← Cochain.ofHom_comp]
    · rw [Cochain.inl_comp_biprodDesc, mappingCone.δ_inl]
      refine congrArg Cochain.ofHom ?_
      simp [biprod.lift_eq]
      abel
    · rw [Cochain.inr_comp_biprodDesc, δ_zero, eq_comm, ← Cochain.ofHom_zero]
      refine congrArg Cochain.ofHom ?_
      simp [biprod.lift_eq])

/-- The inclusion on the shifted part. -/
theorem inl_fromCone :
    (mappingCone.inl (biprod.lift φ (-γ))).comp (Cochain.ofHom (fromCone φ γ))
      (add_zero (-1)) = upperCell φ γ - lowerCell φ γ :=
  mappingCone.inl_desc _ _ _ _

/-- The inclusion on `b ⊞ c`. -/
theorem inr_fromCone :
    mappingCone.inr (biprod.lift φ (-γ)) ≫ fromCone φ γ =
      biprod.desc (right φ γ) (bottom φ γ) :=
  mappingCone.inr_desc _ _ _ _

/-- The projection on the leg at the first corner. -/
theorem diag_toCone : diag φ γ ≫ toCone φ γ =
    γ ≫ biprod.inr ≫ mappingCone.inr (biprod.lift φ (-γ)) := by
  simp [diag, toCone]

/-- The projection on the leg at the corner to the right. -/
theorem right_toCone : right φ γ ≫ toCone φ γ =
    biprod.inl ≫ mappingCone.inr (biprod.lift φ (-γ)) := by
  simp [right, toCone]

/-- The projection on the leg at the corner below. -/
theorem bottom_toCone : bottom φ γ ≫ toCone φ γ =
    biprod.inr ≫ mappingCone.inr (biprod.lift φ (-γ)) := by
  simp [bottom, toCone]

/-- The projection on the edge to the right. -/
theorem upperCell_toCone : (upperCell φ γ).comp (Cochain.ofHom (toCone φ γ)) (add_zero (-1)) =
    mappingCone.inl (biprod.lift φ (-γ)) := by
  rw [upperCell, Cochain.comp_assoc_of_first_is_zero_cochain, toCone, mappingCone.inl_desc,
    Cochain.inl_comp_biprodDesc]

/-- The projection on the edge below. -/
theorem lowerCell_toCone : (lowerCell φ γ).comp (Cochain.ofHom (toCone φ γ)) (add_zero (-1)) =
    0 := by
  rw [lowerCell, Cochain.comp_assoc_of_first_is_zero_cochain, toCone, mappingCone.inl_desc,
    Cochain.inr_comp_biprodDesc]

/-- The inclusion and the projection compose to the identity. -/
theorem fromCone_toCone : fromCone φ γ ≫ toCone φ γ = 𝟙 _ := by
  refine Cochain.ofHom_injective ?_
  rw [mappingCone.ext_cochain_from_iff (biprod.lift φ (-γ)) (-1) 0 (by lia)]
  refine ⟨?_, ?_⟩
  · rw [Cochain.comp_id, Cochain.ofHom_comp, ← Cochain.comp_assoc_of_second_is_zero_cochain,
      inl_fromCone, Cochain.sub_comp, upperCell_toCone, lowerCell_toCone, sub_zero]
  · simp only [← Cochain.ofHom_comp]
    refine congrArg Cochain.ofHom ?_
    rw [← Category.assoc, inr_fromCone, Category.comp_id]
    refine biprod.hom_ext' _ _ ?_ ?_ <;> simp [right_toCone, bottom_toCone]

/-- The homotopy equivalence with the cone of `a ⟶ b ⊞ c`. -/
def homotopyEquivCone : HomotopyEquiv (mappingCone (biprod.lift φ (-γ)))
    (mappingCone (edgesMap φ γ)) where
  hom := fromCone φ γ
  inv := toCone φ γ
  homotopyHomInvId := Homotopy.ofEq (fromCone_toCone φ γ)
  homotopyInvHomId := (Cochain.equivHomotopy _ _).symm
    ⟨desc (show (-2 : ℤ) + 1 = -1 by lia) (lowerCell φ γ) 0 0 0 0, by
      obtain ⟨s₀, s₁, s₂, t₁, t₂⟩ := desc_leg (φ := φ) (γ := γ)
        (show (-2 : ℤ) + 1 = -1 by lia) (lowerCell φ γ) 0 0 0 0
      have l₀ : diag φ γ ≫ toCone φ γ ≫ fromCone φ γ = γ ≫ bottom φ γ := by
        rw [reassoc_of% (diag_toCone φ γ), inr_fromCone, biprod.inr_desc]
      have l₁ : right φ γ ≫ toCone φ γ ≫ fromCone φ γ = right φ γ := by
        rw [reassoc_of% (right_toCone φ γ), inr_fromCone, biprod.inl_desc]
      have l₂ : bottom φ γ ≫ toCone φ γ ≫ fromCone φ γ = bottom φ γ := by
        rw [reassoc_of% (bottom_toCone φ γ), inr_fromCone, biprod.inr_desc]
      have c₁ : (upperCell φ γ).comp (Cochain.ofHom (toCone φ γ ≫ fromCone φ γ))
          (add_zero (-1)) = upperCell φ γ - lowerCell φ γ := by
        rw [Cochain.ofHom_comp, ← Cochain.comp_assoc_of_second_is_zero_cochain, upperCell_toCone,
          inl_fromCone]
      have c₂ : (lowerCell φ γ).comp (Cochain.ofHom (toCone φ γ ≫ fromCone φ γ))
          (add_zero (-1)) = 0 := by
        rw [Cochain.ofHom_comp, ← Cochain.comp_assoc_of_second_is_zero_cochain, lowerCell_toCone,
          Cochain.zero_comp]
      have cell : ∀ z : Cochain a (mappingCone (edgesMap φ γ)) (-1),
          z.comp (desc (show (-2 : ℤ) + 1 = -1 by lia) (lowerCell φ γ) 0 0 0 0)
              (show (-1 : ℤ) + -1 = -2 by lia) = 0 →
          z.comp (δ (-1) 0 (desc (show (-2 : ℤ) + 1 = -1 by lia) (lowerCell φ γ) 0 0 0 0))
              (add_zero (-1)) =
            (δ (-1) 0 z).comp (desc (show (-2 : ℤ) + 1 = -1 by lia) (lowerCell φ γ) 0 0 0 0)
              (zero_add (-1)) := fun z hz => by
        have h := δ_comp z (desc (φ := φ) (γ := γ) (show (-2 : ℤ) + 1 = -1 by lia)
          (lowerCell φ γ) 0 0 0 0) (show (-1 : ℤ) + -1 = -2 by lia) 0 0 (-1) (by lia) (by lia)
          (by lia)
        rw [hz, δ_zero, Int.negOnePow_neg, Int.negOnePow_one, Units.neg_smul, one_smul,
          ← sub_eq_add_neg] at h
        exact sub_eq_zero.1 h.symm
      rw [← sub_eq_iff_eq_add]
      refine ext (show (-1 : ℤ) + 1 = 0 by lia) ?_ ?_ ?_ ?_ ?_
      · rw [← δ_ofHom_comp, s₀, Cochain.comp_sub, ← Cochain.ofHom_comp, l₀, δ_lowerCell,
          Cochain.comp_id]
      · rw [← δ_ofHom_comp, s₁, Cochain.comp_sub, ← Cochain.ofHom_comp, l₁, δ_zero,
          Cochain.comp_id, sub_self]
      · rw [← δ_ofHom_comp, s₂, Cochain.comp_sub, ← Cochain.ofHom_comp, l₂, δ_zero,
          Cochain.comp_id, sub_self]
      · rw [cell _ t₁, δ_upperCell, Cochain.sub_comp, Cochain.ofHom_comp φ (right φ γ),
          Cochain.comp_assoc_of_first_is_zero_cochain, s₁, s₀, Cochain.comp_zero, zero_sub,
          Cochain.comp_sub, c₁, Cochain.comp_id, sub_sub_cancel_left]
      · rw [cell _ t₂, δ_lowerCell, Cochain.sub_comp, Cochain.ofHom_comp γ (bottom φ γ),
          Cochain.comp_assoc_of_first_is_zero_cochain, s₂, s₀, Cochain.comp_zero, zero_sub,
          Cochain.comp_sub, c₂, Cochain.comp_id, zero_sub]⟩

end spanApex

namespace cospanApex

variable (g : b ⟶ d) (f : c ⟶ d)

/-- The map whose cocone represents the families on a cospan. -/
abbrev edgesMap : b ⊞ (c ⊞ d) ⟶ d ⊞ d :=
  biprod.lift (biprod.desc g (biprod.desc 0 (-𝟙 d))) (biprod.desc 0 (biprod.desc f (-𝟙 d)))

/-- The leg at the last corner. -/
def diag : mappingCocone (edgesMap g f) ⟶ d :=
  mappingCocone.fst (edgesMap g f) ≫ biprod.snd ≫ biprod.snd

/-- The leg at the upper right corner. -/
def right : mappingCocone (edgesMap g f) ⟶ b :=
  mappingCocone.fst (edgesMap g f) ≫ biprod.fst

/-- The leg at the lower left corner. -/
def bottom : mappingCocone (edgesMap g f) ⟶ c :=
  mappingCocone.fst (edgesMap g f) ≫ biprod.snd ≫ biprod.fst

/-- The leg on the edge from the upper right corner. -/
def upperCell : Cochain (mappingCocone (edgesMap g f)) d (-1) :=
  -(mappingCocone.snd (edgesMap g f)).comp (Cochain.ofHom (biprod.fst : d ⊞ d ⟶ d))
    (add_zero (-1))

/-- The leg on the edge from the lower left corner. -/
def lowerCell : Cochain (mappingCocone (edgesMap g f)) d (-1) :=
  -(mappingCocone.snd (edgesMap g f)).comp (Cochain.ofHom (biprod.snd : d ⊞ d ⟶ d))
    (add_zero (-1))

/-- The differential of the second projection of a cocone. -/
theorem δ_snd {K L : CochainComplex A ℤ} (w : K ⟶ L) :
    δ (-1) 0 (mappingCocone.snd w) = -Cochain.ofHom (mappingCocone.fst w ≫ w) := by
  have h₁ : mappingCocone.descCochain w 0 (Cochain.ofHom (𝟙 L)) (neg_add_cancel 1) =
      mappingCocone.snd w := by
    ext p q hpq
    have e := mappingCocone.id_X w p q hpq
    conv_lhs => rw [← Category.id_comp ((mappingCocone.descCochain w 0 _ _).v p q hpq), ← e]
    simp [Preadditive.add_comp, Category.assoc]
  rw [← h₁, mappingCocone.δ_descCochain _ _ _ _ 1 (zero_add 1), δ_zero, δ_ofHom, Cochain.comp_zero,
    add_zero, zero_add, Cochain.comp_id, Int.negOnePow_neg, Int.negOnePow_one, Units.neg_smul,
    one_smul, Cochain.comp_neg, ← Cochain.ofHom_comp]

/-- Maps into a cocone are determined by their two components. -/
theorem hom_ext {K L M : CochainComplex A ℤ} (w : K ⟶ L) {θ θ' : M ⟶ mappingCocone w}
    (h₁ : θ ≫ mappingCocone.fst w = θ' ≫ mappingCocone.fst w)
    (h₂ : (Cochain.ofHom θ).comp (mappingCocone.snd w) (zero_add (-1)) =
      (Cochain.ofHom θ').comp (mappingCocone.snd w) (zero_add (-1))) : θ = θ' := by
  refine HomologicalComplex.Hom.ext (funext fun p => ?_)
  have e := mappingCocone.id_X w p (p + -1) rfl
  have h₁' := congrArg (fun x => HomologicalComplex.Hom.f x p) h₁
  have h₂' := Cochain.congr_v h₂ p (p + -1) rfl
  simp only [Cochain.zero_cochain_comp_v, Cochain.ofHom_v, HomologicalComplex.comp_f] at h₁' h₂'
  calc θ.f p = θ.f p ≫ ((mappingCocone.fst w).f p ≫ (mappingCocone.inl w).v p p (add_zero p) +
        (mappingCocone.snd w).v p (p + -1) rfl ≫
          (mappingCocone.inr w).1.v (p + -1) p (by lia)) :=
      (Category.comp_id _).symm.trans (congrArg (fun x => θ.f p ≫ x) e.symm)
    _ = θ'.f p ≫ ((mappingCocone.fst w).f p ≫ (mappingCocone.inl w).v p p (add_zero p) +
        (mappingCocone.snd w).v p (p + -1) rfl ≫
          (mappingCocone.inr w).1.v (p + -1) p (by lia)) := by
      rw [Preadditive.comp_add, Preadditive.comp_add, reassoc_of% h₁', reassoc_of% h₂']
    _ = θ'.f p := (congrArg (fun x => θ'.f p ≫ x) e).trans (Category.comp_id _)

/-- The equation of the leg on the edge from the upper right corner. -/
theorem δ_upperCell : δ (-1) 0 (upperCell g f) =
    Cochain.ofHom (right g f ≫ g) - Cochain.ofHom (diag g f) := by
  rw [upperCell, δ_neg, δ_comp_ofHom, δ_snd, Cochain.neg_comp, neg_neg, ← Cochain.ofHom_comp,
    sub_eq_add_neg, ← Cochain.ofHom_neg, ← Cochain.ofHom_add]
  refine congrArg Cochain.ofHom ?_
  rw [right, diag, Category.assoc, biprod.lift_fst, biprod.desc_eq, biprod.desc_eq]
  simp [Preadditive.comp_add]

/-- The equation of the leg on the edge from the lower left corner. -/
theorem δ_lowerCell : δ (-1) 0 (lowerCell g f) =
    Cochain.ofHom (bottom g f ≫ f) - Cochain.ofHom (diag g f) := by
  rw [lowerCell, δ_neg, δ_comp_ofHom, δ_snd, Cochain.neg_comp, neg_neg, ← Cochain.ofHom_comp,
    sub_eq_add_neg, ← Cochain.ofHom_neg, ← Cochain.ofHom_add]
  refine congrArg Cochain.ofHom ?_
  rw [bottom, diag, Category.assoc, biprod.lift_snd, biprod.desc_eq, biprod.desc_eq]
  simp [Preadditive.comp_add]

variable {g f} {V : CochainComplex A ℤ}

/-- The morphism into the apex with given components. -/
def lift {n m : ℤ} (hm : m + 1 = n) (φ₀ : Cochain V d n) (φ₁ : Cochain V b n)
    (φ₂ : Cochain V c n) (η₁ η₂ : Cochain V d m) :
    Cochain V (mappingCocone (edgesMap g f)) n :=
  mappingCocone.liftCochain (edgesMap g f) (Cochain.biprodLift φ₁ (Cochain.biprodLift φ₂ φ₀))
    (-Cochain.biprodLift η₁ η₂) hm

/-- The components of the morphism of given families. -/
theorem lift_leg {n m : ℤ} (hm : m + 1 = n) (φ₀ : Cochain V d n) (φ₁ : Cochain V b n)
    (φ₂ : Cochain V c n) (η₁ η₂ : Cochain V d m) :
    (lift hm φ₀ φ₁ φ₂ η₁ η₂).comp (Cochain.ofHom (diag g f)) (add_zero n) = φ₀ ∧
      (lift hm φ₀ φ₁ φ₂ η₁ η₂).comp (Cochain.ofHom (right g f)) (add_zero n) = φ₁ ∧
      (lift hm φ₀ φ₁ φ₂ η₁ η₂).comp (Cochain.ofHom (bottom g f)) (add_zero n) = φ₂ ∧
      (lift hm φ₀ φ₁ φ₂ η₁ η₂).comp (upperCell g f) (show n + -1 = m by lia) = η₁ ∧
      (lift hm φ₀ φ₁ φ₂ η₁ η₂).comp (lowerCell g f) (show n + -1 = m by lia) = η₂ := by
  simp only [diag, right, bottom, upperCell, lowerCell, lift, Cochain.ofHom_comp, Cochain.comp_neg,
    ← Cochain.comp_assoc_of_third_is_zero_cochain, mappingCocone.liftCochain_comp_fst,
    mappingCocone.liftCochain_comp_snd, Cochain.neg_comp, Cochain.biprodLift_comp_fst,
    Cochain.biprodLift_comp_snd, neg_neg, and_self]

/-- Morphisms into the apex are determined by their five components. -/
theorem ext {n m : ℤ} (hm : m + 1 = n) {ψ ψ' : Cochain V (mappingCocone (edgesMap g f)) n}
    (h₀ : ψ.comp (Cochain.ofHom (diag g f)) (add_zero n) =
      ψ'.comp (Cochain.ofHom (diag g f)) (add_zero n))
    (h₁ : ψ.comp (Cochain.ofHom (right g f)) (add_zero n) =
      ψ'.comp (Cochain.ofHom (right g f)) (add_zero n))
    (h₂ : ψ.comp (Cochain.ofHom (bottom g f)) (add_zero n) =
      ψ'.comp (Cochain.ofHom (bottom g f)) (add_zero n))
    (e₁ : ψ.comp (upperCell g f) (show n + -1 = m by lia) =
      ψ'.comp (upperCell g f) (show n + -1 = m by lia))
    (e₂ : ψ.comp (lowerCell g f) (show n + -1 = m by lia) =
      ψ'.comp (lowerCell g f) (show n + -1 = m by lia)) : ψ = ψ' := by
  simp only [diag, right, bottom, upperCell, lowerCell, Cochain.ofHom_comp, Cochain.comp_neg,
    neg_inj, ← Cochain.comp_assoc_of_third_is_zero_cochain] at h₀ h₁ h₂ e₁ e₂
  have key : ∀ x : Cochain V (mappingCocone (edgesMap g f)) n,
      x = mappingCocone.liftCochain (edgesMap g f)
        (x.comp (Cochain.ofHom (mappingCocone.fst (edgesMap g f))) (add_zero n))
        (x.comp (mappingCocone.snd (edgesMap g f)) (show n + -1 = m by lia)) hm := fun x => by
    ext p q hpq
    have e := mappingCocone.id_X (edgesMap g f) q (q + -1) rfl
    refine (cancel_epi (𝟙 _)).1 ?_
    rw [← Category.comp_id (x.v p q hpq), ← Category.comp_id
      ((mappingCocone.liftCochain (edgesMap g f) _ _ hm).v p q hpq), ← e]
    simp [Preadditive.comp_add, Cochain.comp_v x (mappingCocone.snd (edgesMap g f))
      (show n + -1 = m by lia) p q (q + -1) hpq rfl]
  rw [key ψ, key ψ', Cochain.ext_biprod_to h₁ (Cochain.ext_biprod_to h₂ h₀),
    Cochain.ext_biprod_to e₁ e₂]

variable (g f)

/-- The map to the cocone of `b ⊞ c ⟶ d`. -/
def toCocone : mappingCocone (edgesMap g f) ⟶ mappingCocone (biprod.desc g f) :=
  mappingCocone.lift _ (biprod.lift (right g f) (-bottom g f))
    (-(upperCell g f - lowerCell g f)) (by
      rw [δ_neg, δ_sub, δ_upperCell, δ_lowerCell, biprod.lift_desc, Preadditive.neg_comp,
        ← sub_eq_add_neg, Cochain.ofHom_sub]
      abel)

/-- The map from the cocone of `b ⊞ c ⟶ d`. -/
def fromCocone : mappingCocone (biprod.desc g f) ⟶ mappingCocone (edgesMap g f) :=
  mappingCocone.lift _
    (biprod.lift (mappingCocone.fst (biprod.desc g f) ≫ biprod.fst)
      (biprod.lift (-(mappingCocone.fst (biprod.desc g f) ≫ biprod.snd))
        (-(mappingCocone.fst (biprod.desc g f) ≫ biprod.snd) ≫ f)))
    (Cochain.biprodLift (mappingCocone.snd (biprod.desc g f)) 0) (by
      refine Cochain.ext_biprod_to ?_ ?_
      · rw [Cochain.add_comp, ← δ_comp_ofHom, Cochain.biprodLift_comp_fst, δ_snd,
          ← Cochain.ofHom_comp, ← Cochain.ofHom_neg, ← Cochain.ofHom_add, Cochain.zero_comp,
          ← Cochain.ofHom_zero]
        refine congrArg Cochain.ofHom ?_
        simp [biprod.desc_eq, Preadditive.comp_add]
      · rw [Cochain.add_comp, ← δ_comp_ofHom, Cochain.biprodLift_comp_snd, δ_zero, zero_add,
          ← Cochain.ofHom_comp, Cochain.zero_comp, ← Cochain.ofHom_zero]
        refine congrArg Cochain.ofHom ?_
        simp [biprod.desc_eq, Preadditive.comp_add])

/-- The second component of the map to the smaller cocone. -/
theorem toCocone_snd : (Cochain.ofHom (toCocone g f)).comp (mappingCocone.snd (biprod.desc g f))
    (zero_add (-1)) = -(upperCell g f - lowerCell g f) := by
  rw [toCocone, mappingCocone.ofHom_lift, mappingCocone.liftCochain_comp_snd]

/-- The first component of the map to the smaller cocone. -/
theorem toCocone_fst : toCocone g f ≫ mappingCocone.fst (biprod.desc g f) =
    biprod.lift (right g f) (-bottom g f) :=
  mappingCocone.lift_fst _ _ _ _

/-- The components of the map from the smaller cocone. -/
theorem fromCocone_leg :
    fromCocone g f ≫ diag g f = -(mappingCocone.fst (biprod.desc g f) ≫ biprod.snd) ≫ f ∧
      fromCocone g f ≫ right g f = mappingCocone.fst (biprod.desc g f) ≫ biprod.fst ∧
      fromCocone g f ≫ bottom g f = -(mappingCocone.fst (biprod.desc g f) ≫ biprod.snd) ∧
      (Cochain.ofHom (fromCocone g f)).comp (upperCell g f) (zero_add (-1)) =
        -mappingCocone.snd (biprod.desc g f) ∧
      (Cochain.ofHom (fromCocone g f)).comp (lowerCell g f) (zero_add (-1)) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [fromCocone, diag]
  · simp [fromCocone, right]
  · simp [fromCocone, bottom]
  · simp only [fromCocone, upperCell, Cochain.comp_neg, mappingCocone.ofHom_lift,
      ← Cochain.comp_assoc_of_third_is_zero_cochain, mappingCocone.liftCochain_comp_snd,
      Cochain.biprodLift_comp_fst]
  · simp only [fromCocone, lowerCell, Cochain.comp_neg, mappingCocone.ofHom_lift,
      ← Cochain.comp_assoc_of_third_is_zero_cochain, mappingCocone.liftCochain_comp_snd,
      Cochain.biprodLift_comp_snd, neg_zero]

/-- The map from the smaller cocone followed by the map to it is the identity. -/
theorem fromCocone_toCocone : fromCocone g f ≫ toCocone g f = 𝟙 _ := by
  obtain ⟨-, h₁, h₂, e₁, e₂⟩ := fromCocone_leg g f
  refine hom_ext _ ?_ ?_
  · rw [Category.assoc, toCocone_fst, Category.id_comp]
    refine biprod.hom_ext _ _ ?_ ?_ <;> simp [h₁, h₂]
  · rw [Cochain.ofHom_comp, Cochain.comp_assoc_of_first_is_zero_cochain, toCocone_snd,
      Cochain.comp_neg, Cochain.comp_sub, e₁, e₂, sub_zero, neg_neg, Cochain.id_comp]

/-- The homotopy equivalence with the cocone of `b ⊞ c ⟶ d`. -/
def homotopyEquivCocone : HomotopyEquiv (mappingCocone (edgesMap g f))
    (mappingCocone (biprod.desc g f)) where
  hom := toCocone g f
  inv := fromCocone g f
  homotopyInvHomId := Homotopy.ofEq (fromCocone_toCocone g f)
  homotopyHomInvId := (Cochain.equivHomotopy _ _).symm
    ⟨lift (show (-2 : ℤ) + 1 = -1 by lia) (lowerCell g f) 0 0 0 0, by
      obtain ⟨s₀, s₁, s₂, t₁, t₂⟩ := lift_leg (g := g) (f := f)
        (show (-2 : ℤ) + 1 = -1 by lia) (lowerCell g f) 0 0 0 0
      obtain ⟨h₀, h₁, h₂, e₁, e₂⟩ := fromCocone_leg g f
      have l₀ : (toCocone g f ≫ fromCocone g f) ≫ diag g f = bottom g f ≫ f := by
        rw [Category.assoc, h₀]
        simp [reassoc_of% (toCocone_fst g f)]
      have l₁ : (toCocone g f ≫ fromCocone g f) ≫ right g f = right g f := by
        rw [Category.assoc, h₁]
        simp [reassoc_of% (toCocone_fst g f)]
      have l₂ : (toCocone g f ≫ fromCocone g f) ≫ bottom g f = bottom g f := by
        rw [Category.assoc, h₂]
        simp [reassoc_of% (toCocone_fst g f)]
      have c₁ : (Cochain.ofHom (toCocone g f ≫ fromCocone g f)).comp (upperCell g f)
          (zero_add (-1)) = upperCell g f - lowerCell g f := by
        rw [Cochain.ofHom_comp, Cochain.comp_assoc_of_first_is_zero_cochain, e₁, Cochain.comp_neg,
          toCocone_snd, neg_neg]
      have c₂ : (Cochain.ofHom (toCocone g f ≫ fromCocone g f)).comp (lowerCell g f)
          (zero_add (-1)) = 0 := by
        rw [Cochain.ofHom_comp, Cochain.comp_assoc_of_first_is_zero_cochain, e₂, Cochain.comp_zero]
      have cell : ∀ z : Cochain (mappingCocone (edgesMap g f)) d (-1),
          (lift (show (-2 : ℤ) + 1 = -1 by lia) (lowerCell g f) 0 0 0 0).comp z
              (show (-1 : ℤ) + -1 = -2 by lia) = 0 →
          (δ (-1) 0 (lift (show (-2 : ℤ) + 1 = -1 by lia) (lowerCell g f) 0 0 0 0)).comp z
              (zero_add (-1)) =
            (lift (show (-2 : ℤ) + 1 = -1 by lia) (lowerCell g f) 0 0 0 0).comp (δ (-1) 0 z)
              (add_zero (-1)) := fun z hz => by
        have h := δ_comp (lift (g := g) (f := f) (show (-2 : ℤ) + 1 = -1 by lia)
          (lowerCell g f) 0 0 0 0) z (show (-1 : ℤ) + -1 = -2 by lia) 0 0 (-1) (by lia) (by lia)
          (by lia)
        rw [hz, δ_zero, Int.negOnePow_neg, Int.negOnePow_one, Units.neg_smul, one_smul,
          ← sub_eq_add_neg] at h
        exact (sub_eq_zero.1 h.symm).symm
      rw [← sub_eq_iff_eq_add]
      refine ext (show (-1 : ℤ) + 1 = 0 by lia) ?_ ?_ ?_ ?_ ?_
      · rw [← δ_comp_ofHom, s₀, Cochain.sub_comp, ← Cochain.ofHom_comp, l₀, δ_lowerCell,
          Cochain.id_comp]
      · rw [← δ_comp_ofHom, s₁, Cochain.sub_comp, ← Cochain.ofHom_comp, l₁, δ_zero,
          Cochain.id_comp, sub_self]
      · rw [← δ_comp_ofHom, s₂, Cochain.sub_comp, ← Cochain.ofHom_comp, l₂, δ_zero,
          Cochain.id_comp, sub_self]
      · rw [cell _ t₁, δ_upperCell, Cochain.comp_sub, Cochain.ofHom_comp (right g f) g,
          ← Cochain.comp_assoc_of_third_is_zero_cochain, s₁, s₀, Cochain.zero_comp, zero_sub,
          Cochain.sub_comp, c₁, Cochain.id_comp, sub_sub_cancel_left]
      · rw [cell _ t₂, δ_lowerCell, Cochain.comp_sub, Cochain.ofHom_comp (bottom g f) f,
          ← Cochain.comp_assoc_of_third_is_zero_cochain, s₂, s₀, Cochain.zero_comp, zero_sub,
          Cochain.sub_comp, c₂, Cochain.id_comp, zero_sub]⟩

end cospanApex

variable [HasZeroObject A] {φ : a ⟶ b} {γ : a ⟶ c} {g : b ⟶ d} {f : c ⟶ d} {h : a ⟶ d}
  {H K : Cochain a d (-1)}

/-- **The two comparisons of a square.**  The comparison out of the span apex is a homotopy
equivalence exactly when the one into the cospan apex is. -/
theorem isIso_quotient_comparison_iff
    (hH : δ (-1) 0 H = Cochain.ofHom (φ ≫ g) - Cochain.ofHom h)
    (hK : δ (-1) 0 K = Cochain.ofHom (γ ≫ f) - Cochain.ofHom h)
    (ψ : mappingCone (spanApex.edgesMap φ γ) ⟶ d)
    (hg : spanApex.right φ γ ≫ ψ = g) (hf : spanApex.bottom φ γ ≫ ψ = f)
    (hu : (spanApex.upperCell φ γ).comp (Cochain.ofHom ψ) (add_zero (-1)) = H)
    (hl : (spanApex.lowerCell φ γ).comp (Cochain.ofHom ψ) (add_zero (-1)) = K)
    (ψ' : a ⟶ mappingCocone (cospanApex.edgesMap g f))
    (hφ' : ψ' ≫ cospanApex.right g f = φ) (hγ' : ψ' ≫ cospanApex.bottom g f = γ)
    (hu' : (Cochain.ofHom ψ').comp (cospanApex.upperCell g f) (zero_add (-1)) = H)
    (hl' : (Cochain.ofHom ψ').comp (cospanApex.lowerCell g f) (zero_add (-1)) = K) :
    IsIso ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).map ψ) ↔
      IsIso ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).map ψ') := by
  let Q : CochainComplex A ℤ ⥤ HomotopyCategory A (ComplexShape.up ℤ) :=
    HomotopyCategory.quotient A (ComplexShape.up ℤ)
  let u := biprod.lift φ (-γ)
  let w := biprod.desc g f
  have hHK : δ (-1) 0 (H - K) = Cochain.ofHom (u ≫ w) := by
    rw [δ_sub, hH, hK, biprod.lift_desc, Preadditive.neg_comp, ← sub_eq_add_neg,
      Cochain.ofHom_sub]
    abel
  have hd : spanApex.fromCone φ γ ≫ ψ = mappingCone.desc u (H - K) w hHK := by
    refine Cochain.ofHom_injective ?_
    rw [mappingCone.ext_cochain_from_iff u (-1) 0 (by lia), mappingCone.inl_desc]
    refine ⟨?_, ?_⟩
    · rw [Cochain.ofHom_comp, ← Cochain.comp_assoc_of_second_is_zero_cochain,
        spanApex.inl_fromCone, Cochain.sub_comp, hu, hl]
    · rw [← Cochain.ofHom_comp, ← Cochain.ofHom_comp, mappingCone.inr_desc,
        reassoc_of% (spanApex.inr_fromCone φ γ)]
      refine congrArg Cochain.ofHom (biprod.hom_ext' _ _ ?_ ?_) <;> simp [w, hg, hf]
  have hl₀ : ψ' ≫ cospanApex.toCocone g f = mappingCocone.lift w u (-(H - K))
      (by rw [δ_neg, hHK, neg_add_cancel]) := by
    refine cospanApex.hom_ext w ?_ ?_
    · rw [Category.assoc, cospanApex.toCocone_fst, mappingCocone.lift_fst]
      refine biprod.hom_ext _ _ ?_ ?_ <;> simp [u, hφ', hγ']
    · rw [Cochain.ofHom_comp, Cochain.comp_assoc_of_first_is_zero_cochain,
        cospanApex.toCocone_snd, Cochain.comp_neg, Cochain.comp_sub, hu', hl',
        mappingCocone.ofHom_lift, mappingCocone.liftCochain_comp_snd]
  have hi : IsIso (Q.map (spanApex.fromCone φ γ)) :=
    (HomotopyCategory.isoOfHomotopyEquiv (spanApex.homotopyEquivCone φ γ)).isIso_hom
  have hj : IsIso (Q.map (cospanApex.toCocone g f)) :=
    (HomotopyCategory.isoOfHomotopyEquiv (cospanApex.homotopyEquivCocone g f)).isIso_hom
  have h₁ : IsIso (Q.map ψ) ↔ IsIso (Q.map (mappingCone.desc u (H - K) w hHK)) := by
    rw [← hd]
    exact ⟨fun h => (Q.map_comp (spanApex.fromCone φ γ) ψ).symm ▸ inferInstance,
      fun h => @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ hi
        ((Q.map_comp (spanApex.fromCone φ γ) ψ) ▸ h)⟩
  have h₂ : IsIso (Q.map ψ') ↔ IsIso (Q.map (mappingCocone.lift w u (-(H - K))
      (by rw [δ_neg, hHK, neg_add_cancel]))) := by
    rw [← hl₀]
    exact ⟨fun h => (Q.map_comp ψ' (cospanApex.toCocone g f)).symm ▸ inferInstance,
      fun h => @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ hj
        ((Q.map_comp ψ' (cospanApex.toCocone g f)) ▸ h)⟩
  exact h₁.trans ((isIso_quotient_desc_iff_lift u w (H - K) hHK).trans h₂.symm)

end CochainComplex
