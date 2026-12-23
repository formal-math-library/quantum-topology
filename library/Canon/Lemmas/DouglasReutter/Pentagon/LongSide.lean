/-
The long side of the pentagon: the positive and negative symbols cancel.
-/
import Canon.Lemmas.DouglasReutter.Moves.Cancellation
import Canon.Lemmas.DouglasReutter.Pentagon.LongSideHalf

/-!
# Cancellation along the long side of the pentagon

Summed over complete families on the edge `13` and the triangles `013`, `123`, `134`, the
products of the negative long composites with the positive ones expand the identity, as soon as
the factorisations of `[1(234)]` through the simple objects on `13` do (Lemma 4.3.8 of Douglas
and Reutter).  With the pairing on the short side this gives Corollary 4.3.10.

## Main results

* `DouglasReutter.Moves.longSum_eq_tracePairing`: the long sum is the pairing of the two short
  composites.
* `DouglasReutter.Moves.isCancelling_of_factorisation`: the cancellation.
-/

namespace DouglasReutter.Moves

open CategoryTheory Bicategory SemistrictMonoidal

universe w' w v u

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] {M : SemistrictMonoidal B}
  {O₀₁ O₁₂ O₂₃ O₃₄ O₀₂ O₁₃ O₂₄ O₀₃ O₁₄ O₀₄ : B}
  (t₀₁₂ : M.tensorObj O₀₁ O₁₂ ⟶ O₀₂) (t₁₂₃ : M.tensorObj O₁₂ O₂₃ ⟶ O₁₃)
  (t₂₃₄ : M.tensorObj O₂₃ O₃₄ ⟶ O₂₄) (t₀₁₃ : M.tensorObj O₀₁ O₁₃ ⟶ O₀₃)
  (t₀₂₃ : M.tensorObj O₀₂ O₂₃ ⟶ O₀₃) (t₁₂₄ : M.tensorObj O₁₂ O₂₄ ⟶ O₁₄)
  (t₁₃₄ : M.tensorObj O₁₃ O₃₄ ⟶ O₁₄) (t₀₁₄ : M.tensorObj O₀₁ O₁₄ ⟶ O₀₄)
  (t₀₂₄ : M.tensorObj O₀₂ O₂₄ ⟶ O₀₄) (t₀₃₄ : M.tensorObj O₀₃ O₃₄ ⟶ O₀₄)

/-- The last step of the long side, along `1234`. -/
abbrev lastLongPos (a₀ : assocLeft M t₁₂₃ t₁₃₄ ⟶ assocRight M t₂₃₄ t₁₂₄) :
    longMiddle t₁₂₃ t₁₃₄ t₀₁₄ ⟶ eqToHom (pentagon_assoc M O₀₁ O₁₂ O₂₃ O₃₄) ≫
      (M.tensorLeft O₀₁).obj (assocRight M t₂₃₄ t₁₂₄) ≫ t₀₁₄ :=
  eqToHom (pentagon_eq₂ M t₁₂₃ t₁₃₄ t₀₁₄) ≫
    (eqToHom (pentagon_assoc M O₀₁ O₁₂ O₂₃ O₃₄) ◁ ((M.tensorLeft O₀₁).map a₀ ▷ t₀₁₄))

/-- The first step of the long side in the opposite direction. -/
abbrev lastLongNeg (b₀ : assocRight M t₂₃₄ t₁₂₄ ⟶ assocLeft M t₁₂₃ t₁₃₄) :
    eqToHom (pentagon_assoc M O₀₁ O₁₂ O₂₃ O₃₄) ≫
      (M.tensorLeft O₀₁).obj (assocRight M t₂₃₄ t₁₂₄) ≫ t₀₁₄ ⟶ longMiddle t₁₂₃ t₁₃₄ t₀₁₄ :=
  (eqToHom (pentagon_assoc M O₀₁ O₁₂ O₂₃ O₃₄) ◁ ((M.tensorLeft O₀₁).map b₀ ▷ t₀₁₄)) ≫
    eqToHom (pentagon_eq₂ M t₁₂₃ t₁₃₄ t₀₁₄).symm

/-- The long composite in its two halves. -/
theorem composeLongPos_eq_halfLongPos (a₄ : assocLeft M t₀₁₂ t₀₂₃ ⟶ assocRight M t₁₂₃ t₀₁₃)
    (a₂ : assocLeft M t₀₁₃ t₀₃₄ ⟶ assocRight M t₁₃₄ t₀₁₄)
    (a₀ : assocLeft M t₁₂₃ t₁₃₄ ⟶ assocRight M t₂₃₄ t₁₂₄) :
    composeLongPos M t₀₁₂ t₁₂₃ t₂₃₄ t₀₁₃ t₀₂₃ t₁₂₄ t₁₃₄ t₀₁₄ t₀₃₄ a₄ a₂ a₀ =
      halfLongPos t₀₁₂ t₁₂₃ t₀₂₃ t₁₃₄ t₀₁₄ t₀₃₄ a₄ a₂ ≫
        lastLongPos t₁₂₃ t₂₃₄ t₁₂₄ t₁₃₄ t₀₁₄ a₀ := by
  simp only [composeLongPos, halfLongPos, lastLongPos, Category.assoc]

/-- The negative long composite in its two halves. -/
theorem composeLongNeg_eq_halfLongNeg (b₄ : assocRight M t₁₂₃ t₀₁₃ ⟶ assocLeft M t₀₁₂ t₀₂₃)
    (b₂ : assocRight M t₁₃₄ t₀₁₄ ⟶ assocLeft M t₀₁₃ t₀₃₄)
    (b₀ : assocRight M t₂₃₄ t₁₂₄ ⟶ assocLeft M t₁₂₃ t₁₃₄) :
    composeLongNeg M t₀₁₂ t₁₂₃ t₂₃₄ t₀₁₃ t₀₂₃ t₁₂₄ t₁₃₄ t₀₁₄ t₀₃₄ b₄ b₂ b₀ =
      lastLongNeg t₁₂₃ t₂₃₄ t₁₂₄ t₁₃₄ t₀₁₄ b₀ ≫
        halfLongNeg t₀₁₂ t₁₂₃ t₀₂₃ t₁₃₄ t₀₁₄ t₀₃₄ b₄ b₂ := by
  simp only [composeLongNeg, halfLongNeg, lastLongNeg, Category.assoc]

/-- The two last steps compose to the tensored composite on `1234`. -/
theorem lastLongNeg_comp_lastLongPos (b₀ : assocRight M t₂₃₄ t₁₂₄ ⟶ assocLeft M t₁₂₃ t₁₃₄)
    (a₀ : assocLeft M t₁₂₃ t₁₃₄ ⟶ assocRight M t₂₃₄ t₁₂₄) :
    lastLongNeg t₁₂₃ t₂₃₄ t₁₂₄ t₁₃₄ t₀₁₄ b₀ ≫ lastLongPos t₁₂₃ t₂₃₄ t₁₂₄ t₁₃₄ t₀₁₄ a₀ =
      eqToHom (pentagon_assoc M O₀₁ O₁₂ O₂₃ O₃₄) ◁
        ((M.tensorLeft O₀₁).map (b₀ ≫ a₀) ▷ t₀₁₄) := by
  simp [lastLongPos, lastLongNeg]

variable [∀ a b : B, Preadditive (a ⟶ b)] {k : Type w'} [Field k]
  [∀ a b : B, Linear k (a ⟶ b)] [IsAlgClosed k] (h : M.IsPrefusion k) {P : M.PlanarPivotal}
  (S : Pivotal P)

/-- Contraction of the two symbols over a complete family on `013` and the bases on its two
tetrahedra. -/
theorem sum_contraction_posValue_mul_negValue (t₀₂₄' : M.tensorObj O₀₂ O₂₄ ⟶ O₀₄)
    (R : HomFamily (M.tensorObj O₀₁ O₁₃) O₀₃)
    (b₃ : assocRight M t₁₂₄ t₀₁₄ ⟶ assocLeft M t₀₁₂ t₀₂₄)
    (b₁ : assocRight M t₂₃₄ t₀₂₄ ⟶ assocLeft M t₀₂₃ t₀₃₄)
    (a₃ : assocLeft M t₀₁₂ t₀₂₄' ⟶ assocRight M t₁₂₄ t₀₁₄)
    (a₁ : assocLeft M t₀₂₃ t₀₃₄ ⟶ assocRight M t₂₃₄ t₀₂₄')
    (e₀ : assocLeft M t₁₂₃ t₁₃₄ ⟶ assocRight M t₂₃₄ t₁₂₄)
    (d₀ : assocRight M t₂₃₄ t₁₂₄ ⟶ assocLeft M t₁₂₃ t₁₃₄) :
    ∑ i, h.dim S (R.hom i) *
      contraction h S (assocLeft M t₀₁₂ t₀₂₃) (assocRight M t₁₂₃ (R.hom i)) (fun e₄ d₄ =>
        contraction h S (assocLeft M (R.hom i) t₀₃₄) (assocRight M t₁₃₄ t₀₁₄) fun e₂ d₂ =>
          posValue h S t₀₁₂ t₁₂₃ t₂₃₄ (R.hom i) t₀₂₃ t₁₂₄ t₁₃₄ t₀₁₄ t₀₂₄ t₀₃₄ e₄ e₂ e₀ b₃ b₁ *
            negValue h S t₀₁₂ t₁₂₃ t₂₃₄ (R.hom i) t₀₂₃ t₁₂₄ t₁₃₄ t₀₁₄ t₀₂₄' t₀₃₄
              a₁ a₃ d₀ d₂ d₄) =
      h.tracePairing S _ _ (composeShortNeg M t₀₁₂ t₂₃₄ t₀₂₃ t₁₂₄ t₀₁₄ t₀₂₄ t₀₃₄ b₁ b₃)
        (composeShortPos M t₀₁₂ t₂₃₄ t₀₂₃ t₁₂₄ t₀₁₄ t₀₂₄' t₀₃₄ a₁ a₃ ≫
          eqToHom (pentagon_assoc M O₀₁ O₁₂ O₂₃ O₃₄) ◁
            ((M.tensorLeft O₀₁).map (d₀ ≫ e₀) ▷ t₀₁₄)) := by
  have hpair : ∀ {A Z : B} {f₁ f₂ f₃ : A ⟶ Z} (x : f₃ ⟶ f₁) (y : f₁ ⟶ f₂) (z : f₂ ⟶ f₃),
      h.tracePairing S _ _ x (y ≫ z) = h.tracePairing S _ _ (z ≫ x) y := fun x y z => by
    change h.endUnitEquiv (S.backTrace (_ ≫ _)) = h.endUnitEquiv (S.backTrace (_ ≫ _))
    rw [Category.assoc]
  rw [← lastLongNeg_comp_lastLongPos,
    ← Category.assoc (composeShortPos M t₀₁₂ t₂₃₄ t₀₂₃ t₁₂₄ t₀₁₄ t₀₂₄' t₀₃₄ a₁ a₃), hpair,
    eq_sum_halfLongPos t₀₁₂ t₁₂₃ t₀₂₃ t₁₃₄ t₀₁₄ t₀₃₄ h S R
      (composeShortPos M t₀₁₂ t₂₃₄ t₀₂₃ t₁₂₄ t₀₁₄ t₀₂₄' t₀₃₄ a₁ a₃ ≫
        lastLongNeg t₁₂₃ t₂₃₄ t₁₂₄ t₁₃₄ t₀₁₄ d₀)]
  simp only [map_sum, map_smul, smul_eq_mul, contraction, posValue_eq_tracePairing,
    negValue_eq_tracePairing, composeLongPos_eq_halfLongPos, composeLongNeg_eq_halfLongNeg,
    hpair]
  exact Finset.sum_congr rfl fun i _ => congrArg _ <| Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun l _ => mul_comm _ _

/-- **The long sum is the pairing of the two short composites**, given that the factorisations of
`[1(234)]` through the simple objects on `13` expand its identity (Lemma 4.3.8). -/
theorem longSum_eq_tracePairing (t₀₂₄' : M.tensorObj O₀₂ O₂₄ ⟶ O₀₄) (E : ObjectFamily B)
    (R₀₁₃ : ∀ i, HomFamily (M.tensorObj O₀₁ (E.obj i)) O₀₃)
    (R₁₂₃ : ∀ i, HomFamily (M.tensorObj O₁₂ O₂₃) (E.obj i))
    (R₁₃₄ : ∀ i, HomFamily (M.tensorObj (E.obj i) O₃₄) O₁₄)
    (hfac : ∑ i, (h.simpleDim S ⟨E.obj i, E.isSimple i⟩)⁻¹ •
      ∑ j₁, h.dim S ((R₁₂₃ i).hom j₁) • ∑ j₂, h.dim S ((R₁₃₄ i).hom j₂) •
        ∑ l, homDual h S (assocLeft M ((R₁₂₃ i).hom j₁) ((R₁₃₄ i).hom j₂))
            (assocRight M t₂₃₄ t₁₂₄) l ≫ homBasis h _ _ l =
      𝟙 (assocRight M t₂₃₄ t₁₂₄))
    (b₃ : assocRight M t₁₂₄ t₀₁₄ ⟶ assocLeft M t₀₁₂ t₀₂₄)
    (b₁ : assocRight M t₂₃₄ t₀₂₄ ⟶ assocLeft M t₀₂₃ t₀₃₄)
    (a₃ : assocLeft M t₀₁₂ t₀₂₄' ⟶ assocRight M t₁₂₄ t₀₁₄)
    (a₁ : assocLeft M t₀₂₃ t₀₃₄ ⟶ assocRight M t₂₃₄ t₀₂₄') :
    longSum h S t₀₁₂ t₀₂₃ t₀₃₄ t₀₁₄ t₁₂₄ t₂₃₄ t₀₂₄ t₀₂₄' E R₀₁₃ R₁₂₃ R₁₃₄ b₃ b₁ a₃ a₁ =
      h.tracePairing S _ _ (composeShortNeg M t₀₁₂ t₂₃₄ t₀₂₃ t₁₂₄ t₀₁₄ t₀₂₄ t₀₃₄ b₁ b₃)
        (composeShortPos M t₀₁₂ t₂₃₄ t₀₂₃ t₁₂₄ t₀₁₄ t₀₂₄' t₀₃₄ a₁ a₃) := by
  have := h.locallyLinear
  let Θ : (assocRight M t₂₃₄ t₁₂₄ ⟶ assocRight M t₂₃₄ t₁₂₄) →ₗ[k] k :=
    { toFun := fun u => h.tracePairing S _ _
        (composeShortNeg M t₀₁₂ t₂₃₄ t₀₂₃ t₁₂₄ t₀₁₄ t₀₂₄ t₀₃₄ b₁ b₃)
        (composeShortPos M t₀₁₂ t₂₃₄ t₀₂₃ t₁₂₄ t₀₁₄ t₀₂₄' t₀₃₄ a₁ a₃ ≫
          eqToHom (pentagon_assoc M O₀₁ O₁₂ O₂₃ O₃₄) ◁ ((M.tensorLeft O₀₁).map u ▷ t₀₁₄))
      map_add' := fun u v => by
        simp only [h.tensorLeft_map_add, LocallyLinear.add_whiskerRight (k := k),
          LocallyLinear.whiskerLeft_add (k := k), Preadditive.comp_add, map_add]
      map_smul' := fun c u => by
        simp only [h.tensorLeft_map_smul, LocallyLinear.smul_whiskerRight,
          LocallyLinear.whiskerLeft_smul, Linear.comp_smul, map_smul, RingHom.id_apply] }
  have hid : Θ (𝟙 _) = h.tracePairing S _ _
      (composeShortNeg M t₀₁₂ t₂₃₄ t₀₂₃ t₁₂₄ t₀₁₄ t₀₂₄ t₀₃₄ b₁ b₃)
      (composeShortPos M t₀₁₂ t₂₃₄ t₀₂₃ t₁₂₄ t₀₁₄ t₀₂₄' t₀₃₄ a₁ a₃) := by
    simp [Θ]
  rw [← hid, ← hfac]
  simp only [map_sum, map_smul, smul_eq_mul, longSum]
  refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
  simp only [Θ, LinearMap.coe_mk, AddHom.coe_mk, ← sum_contraction_posValue_mul_negValue
    t₀₁₂ _ t₂₃₄ t₀₂₃ t₁₂₄ _ t₀₁₄ t₀₂₄ t₀₃₄ h S t₀₂₄' (R₀₁₃ i) b₃ b₁ a₃ a₁,
    contraction, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j₁ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j₂ _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j₀ _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j₄ _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j₅ _ => Finset.sum_congr rfl fun l _ => ?_
  ring

/-- **Cancellation** (Corollary 4.3.10), given the factorisation of the identity of a 1-morphism
through the simple objects. -/
theorem isCancelling_of_factorisation
    (hfac : ∀ {O₁₂ O₂₃ O₃₄ O₂₄ O₁₄ : B}, IsSimple O₁₂ → IsSimple O₂₃ → IsSimple O₃₄ →
      IsSimple O₂₄ → IsSimple O₁₄ → ∀ (t₂₃₄ : M.tensorObj O₂₃ O₃₄ ⟶ O₂₄), Simple t₂₃₄ →
      ∀ (t₁₂₄ : M.tensorObj O₁₂ O₂₄ ⟶ O₁₄), Simple t₁₂₄ → ∀ (E : ObjectFamily B)
        (R₁₂₃ : ∀ i, HomFamily (M.tensorObj O₁₂ O₂₃) (E.obj i))
        (R₁₃₄ : ∀ i, HomFamily (M.tensorObj (E.obj i) O₃₄) O₁₄),
      ∑ i, (h.simpleDim S ⟨E.obj i, E.isSimple i⟩)⁻¹ •
        ∑ j₁, h.dim S ((R₁₂₃ i).hom j₁) • ∑ j₂, h.dim S ((R₁₃₄ i).hom j₂) •
          ∑ l, homDual h S (assocLeft M ((R₁₂₃ i).hom j₁) ((R₁₃₄ i).hom j₂))
              (assocRight M t₂₃₄ t₁₂₄) l ≫ homBasis h _ _ l =
        𝟙 (assocRight M t₂₃₄ t₁₂₄)) :
    IsCancelling h S := by
  intro o01 o12 o23 o34 o02 o24 o03 o14 o04 _ h12 h23 h34 _ h24 _ h14 _ t012 _ t023 _ t034 _
    t014 _ t124 ht124 t234 ht234 t024 ht024 E13 R013 R123 R134 b3 b1
  have hl := hfac h12 h23 h34 h24 h14 t234 ht234 t124 ht124 E13 R123 R134
  refine ⟨fun a3 a1 => ?_, fun t024' _ hne a3 a1 => ?_⟩
  · rw [longSum_eq_tracePairing t012 t234 t023 t124 t014 t024 t034 h S t024 E13 R013 R123 R134
      hl b3 b1 a3 a1, eq_inv_mul_iff_mul_eq₀ (h.dim_ne_zero S t024),
      dim_mul_tracePairing_composeShort, mul_comm]
  · rw [longSum_eq_tracePairing t012 t234 t023 t124 t014 t024 t034 h S t024' E13 R013 R123 R134
      hl b3 b1 a3 a1]
    exact tracePairing_composeShort_eq_zero h S t012 t234 t023 t124 t014 t034
      ⟨fun e => hne.false e.symm⟩ a1 a3 b1 b3

end DouglasReutter.Moves
