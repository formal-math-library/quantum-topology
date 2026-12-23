/-
The associator class of the circle is the class of regrouping.
-/
import Canon.Lemmas.Bordism.CircleCellsTwist
import Canon.Lemmas.BordismPresentation.Model.Build
import Canon.Lemmas.BordismPresentation.Model.CircleClasses
import Canon.Lemmas.BordismPresentation.Model.Hexagon
import Canon.Lemmas.BordismPresentation.Model.AxialRigidity

/-!
# The associator class is the class of regrouping

The reflections of the pants and of the identity move the collar lines onto collar lines, so the
isomorphism which absorbs the companion of the associativity commutes with the reflections.  An
associator class, absorbed, therefore commutes with the reflections of the two trees, as does the
isomorphism of regrouping, and by rigidity of axial models they are equal.  This gives the
hexagon law for all cells of the circle.

## Main results

* `BordismPresentation.Model.assocClass_eq_regroup`: the associator class is unique.
* `BordismPresentation.Model.BuildInput.IsCircleInput.hexagon`: the hexagon law.
-/

open CategoryTheory Bicategory
open BordismB BordismB.TwoBordism Oriented Oriented.CobBicat
open BordismPresentation.Motion
open scoped Manifold ContDiff ComplexConjugate
open Manifold (halfLineMk halfLineCoord halfLineCoord_nonneg shrunkCollar collarTwist
  collarTwist_apply collarTwist_of_notMem_range)

noncomputable section

namespace BordismPresentation

namespace Model

/-- A map which preserves a product structure moves incoming collar lines onto collar lines. -/
theorem exists_inCollar_of_isFibrewise {k : ℕ} {M N : ClosedOrientedManifold k} {S : BordismB M N}
    {τ : S.carrier → S.carrier} (h : IsFibrewise τ) :
    ∃ ρ : M.carrier → M.carrier, ∀ t x, τ (S.inCollar (t, x)) = S.inCollar (t, ρ x) := by
  obtain ⟨f, c, hc⟩ := h.exists_isProduct
  obtain ⟨ρ, h⟩ := h.exists_apply_eq hc
  refine ⟨ρ, fun t x => ?_⟩
  have h0 : 0 ≤ t.1 0 := halfLineCoord_nonneg t
  let u : Set.Icc (0 : ℝ) 1 :=
    ⟨t.1 0 / (1 + 2 * t.1 0), div_nonneg h0 (by linarith),
      (div_le_one (by linarith)).2 (by linarith)⟩
  rw [hc.2.1 t x u rfl, hc.2.1 t _ u rfl, h]

variable {m : (CobBicat.of circle).sum (CobBicat.of circle) ⟶ CobBicat.of circle}
  {ι : BordismB.carrier m → ℂ} {σ : BordismB.carrier m → BordismB.carrier m}
  {ιC : BordismB.carrier (𝟙 (CobBicat.of circle)) → ℂ}
  {ιL : BordismB.carrier (leftTree m) → ℂ} {ιR : BordismB.carrier (rightTree m) → ℂ}

/-- The reflection of a standard pair of pants moves collar lines of the legs onto collar
lines. -/
theorem exists_inCollar_reflection (hs : IsStandardPants m ι) (hσ : ∀ p, ι (σ p) = conj (ι p)) :
    ∃ ρ : (circle.sum circle).carrier → (circle.sum circle).carrier,
      ∀ t y, σ (m.inCollar (t, y)) = m.inCollar (t, ρ y) := by
  refine ⟨Sum.map (Inv.inv : Circle → Circle) (Inv.inv : Circle → Circle), fun t y => hs.1.1 ?_⟩
  rw [hσ]
  rcases y with w | w
  · change _ = ι (m.inCollar (t, Sum.inl ((Inv.inv : Circle → Circle) w)))
    rw [show ι (m.inCollar (t, Sum.inl w)) = _ from hs.2.2.1 (t, w),
      show ι (m.inCollar (t, Sum.inl ((Inv.inv : Circle → Circle) w))) = _ from
        hs.2.2.1 (t, (Inv.inv : Circle → Circle) w)]
    rw [map_add, map_mul, Complex.conj_ofReal]
    exact congrArg₂ (· + ·) (by simp [Complex.conj_ofNat])
      (congrArg (_ * ·) (Circle.coe_inv_eq_conj w).symm)
  · change _ = ι (m.inCollar (t, Sum.inr ((Inv.inv : Circle → Circle) w)))
    rw [show ι (m.inCollar (t, Sum.inr w)) = _ from hs.2.2.2.1 (t, w),
      show ι (m.inCollar (t, Sum.inr ((Inv.inv : Circle → Circle) w))) = _ from
        hs.2.2.2.1 (t, (Inv.inv : Circle → Circle) w)]
    rw [map_add, map_mul, Complex.conj_ofReal]
    exact congrArg₂ (· + ·) (by simp [Complex.conj_ofNat])
      (congrArg (_ * ·) (Circle.coe_inv_eq_conj w).symm)

/-- The form of the reflection of the left tree. -/
theorem isPiecewiseMap_leftTree (hM : IsTreeModels m ι ιC ιL ιR)
    (hσ : ∀ p, ι (σ p) = conj (ι p)) {τ : BordismB.carrier (leftTree m) → _}
    (hτ : ∀ x, ιL (τ x) = conj (ιL x)) :
    IsPiecewiseMap (glueL (homSum m (𝟙 (CobBicat.of circle))) m)
      (glueR (homSum m (𝟙 (CobBicat.of circle))) m)
      (IsPiecewiseMap Sum.inl Sum.inr (· = σ) IsFibrewise) (· = σ) τ := by
  obtain ⟨τC, hfC, hτC⟩ := hM.exists_cylinderReflection
  have hinj := hM.left.isPlanarEmbedding.1
  refine ⟨Sum.map σ τC, σ, ⟨σ, τC, rfl, hfC, fun _ => rfl, fun _ => rfl⟩, rfl, fun p => ?_,
    fun q => ?_⟩
  · rcases p with p | p
    · exact reflection_piece hinj hτ hσ (a := -1 / 4) (by simp [Complex.conj_ofNat]) (k := 12)
        (j := fun w => glueL (homSum m (𝟙 (CobBicat.of circle))) m (Sum.inl w))
        (fun w => by rw [hM.left_pants]; norm_num) p
    · exact reflection_piece hinj hτ hτC (a := 1 / 4) (by simp [Complex.conj_ofNat]) (k := 12)
        (j := fun w => glueL (homSum m (𝟙 (CobBicat.of circle))) m (Sum.inr w))
        (fun w => by rw [hM.left_cylinder]; norm_num) p
  · exact reflection_piece hinj hτ hσ (map_zero _) (k := 1)
      (fun w => by rw [hM.left_outer]; simp) q

/-- The form of the reflection of the right tree. -/
theorem isPiecewiseMap_rightTree (hM : IsTreeModels m ι ιC ιL ιR)
    (hσ : ∀ p, ι (σ p) = conj (ι p)) {τ : BordismB.carrier (rightTree m) → _}
    (hτ : ∀ x, ιR (τ x) = conj (ιR x)) :
    IsPiecewiseMap (glueL (homSum (𝟙 (CobBicat.of circle)) m) m)
      (glueR (homSum (𝟙 (CobBicat.of circle)) m) m)
      (IsPiecewiseMap Sum.inl Sum.inr IsFibrewise (· = σ)) (· = σ) τ := by
  obtain ⟨τC, hfC, hτC⟩ := hM.exists_cylinderReflection
  have hinj := hM.right.isPlanarEmbedding.1
  refine ⟨Sum.map τC σ, σ, ⟨τC, σ, hfC, rfl, fun _ => rfl, fun _ => rfl⟩, rfl, fun p => ?_,
    fun q => ?_⟩
  · rcases p with p | p
    · exact reflection_piece hinj hτ hτC (a := -1 / 4) (by simp [Complex.conj_ofNat]) (k := 12)
        (j := fun w => glueL (homSum (𝟙 (CobBicat.of circle)) m) m (Sum.inl w))
        (fun w => by rw [hM.right_cylinder]; norm_num) p
    · exact reflection_piece hinj hτ hσ (a := 1 / 4) (by simp [Complex.conj_ofNat]) (k := 12)
        (j := fun w => glueL (homSum (𝟙 (CobBicat.of circle)) m) m (Sum.inr w))
        (fun w => by rw [hM.right_pants]; norm_num) p
  · exact reflection_piece hinj hτ hσ (map_zero _) (k := 1)
      (fun w => by rw [hM.right_outer]; simp) q

/-- The reflection of the right tree moves its incoming collar lines onto collar lines. -/
theorem exists_inCollar_rightTree (hs : IsStandardPants m ι) (hM : IsTreeModels m ι ιC ιL ιR)
    (hσ : ∀ p, ι (σ p) = conj (ι p)) {τ : BordismB.carrier (rightTree m) → _}
    (hτ : ∀ x, ιR (τ x) = conj (ιR x)) :
    ∃ ρ : (circle.sum (circle.sum circle)).carrier → (circle.sum (circle.sum circle)).carrier,
      ∀ t y, τ ((rightTree m).inCollar (t, y)) = (rightTree m).inCollar (t, ρ y) := by
  obtain ⟨a₁, a₂, ⟨b₁, b₂, hb₁, hb₂, e₁, e₂⟩, -, ha, -⟩ := isPiecewiseMap_rightTree hM hσ hτ
  obtain rfl : b₂ = σ := hb₂
  obtain ⟨ρC, hρC⟩ := exists_inCollar_of_isFibrewise hb₁
  obtain ⟨ρm, hρm⟩ := exists_inCollar_reflection hs hσ
  refine ⟨Sum.map ρC ρm, fun t y => (ha _).trans (congrArg _ ?_)⟩
  rcases y with y | y
  · exact (e₁ _).trans (congrArg Sum.inl (hρC t y))
  · exact (e₂ _).trans (congrArg Sum.inr (hρm t y))

variable {P : CollarDiffeo (leftTree m) (BordismB.readIn (rightTree m)
    (Tight.sumAssoc (CobBicat.of circle) (CobBicat.of circle) (CobBicat.of circle)))} {F : ℂ → ℂ}

/-- **An associator class is the class of regrouping**, for every isomorphism which is, in the
models of the trees, a map of the plane commuting with complex conjugation. -/
theorem assocClass_eq_regroup (hs : IsStandardPants m ι) (hσ : ∀ p, ι (σ p) = conj (ι p))
    (hM : IsTreeModels m ι ιC ιL ιR) (hF : ∀ z, F (conj z) = conj (F z))
    (hP : ∀ x, ιR (P x) = F (ιL x))
    {a : leftTree m ⟶ companion (Tight.sumAssoc (CobBicat.of circle) (CobBicat.of circle)
      (CobBicat.of circle)) ≫ rightTree m}
    (h : Class.IsAssociatorClass (W := m) (C := 𝟙 (CobBicat.of circle))
      (R := companion
        (Tight.sumAssoc (CobBicat.of circle) (CobBicat.of circle) (CobBicat.of circle)))
      (Y := rightTree m) a σ
      (glueL (homSum m (𝟙 (CobBicat.of circle))) m) (glueR (homSum m (𝟙 (CobBicat.of circle))) m)
      Sum.inl Sum.inr
      (glueL (companion (Tight.sumAssoc (CobBicat.of circle) (CobBicat.of circle)
        (CobBicat.of circle))) (rightTree m))
      (glueR (companion (Tight.sumAssoc (CobBicat.of circle) (CobBicat.of circle)
        (CobBicat.of circle))) (rightTree m))
      (glueL (homSum (𝟙 (CobBicat.of circle)) m) m) (glueR (homSum (𝟙 (CobBicat.of circle)) m) m)
      Sum.inl Sum.inr) :
    a = (mapCyl (Y := CobBicat.of circle) P).hom ≫
      (inUnit (Tight.sumAssoc (CobBicat.of circle) (CobBicat.of circle) (CobBicat.of circle))
        (rightTree m)).inv := by
  let φ := Tight.sumAssoc (CobBicat.of circle) (CobBicat.of circle) (CobBicat.of circle)
  let g := rightTree m
  let J := absorbDiffeo φ g
  obtain ⟨τ, τ', he, hτ, τA, τY, hA, hY, eA, eY⟩ := h
  obtain ⟨R, rfl, hR⟩ := he.exists_eq_ofDiffeo
  obtain ⟨τL, hτL⟩ := hM.left.exists_reflection
  obtain ⟨τR, hτR⟩ := hM.right.exists_reflection
  obtain rfl : τ = τL := hτ.eq_associator_source
    (isGluing_glueL_glueR (homSum m (𝟙 (CobBicat.of circle))) m)
    (isPiecewiseMap_leftTree hM hσ hτL)
  obtain rfl : τY = τR := hY.eq_of_isGluing
    (isGluing_glueL_glueR (homSum (𝟙 (CobBicat.of circle)) m) m)
    (isPiecewiseMap_rightTree hM hσ hτR) (fun _ _ r r' e => r.symm.eq_sum_left r'.symm e)
    fun _ _ r r' => r.trans r'.symm
  have hc := isProduct_ofDiffeoChart φ.1 φ.2
  obtain ⟨ρA, hρA⟩ := hA.exists_apply_eq hc
  obtain ⟨ρ, hρ⟩ := exists_inCollar_rightTree hs hM hσ hτR
  have hseam : ∀ x, glueL (companion φ) g ((cylinderDiffeomorph _).symm (⟨1, by norm_num⟩, x)) =
      glueR (companion φ) g (g.inCollar (halfLineMk 0, φ.1 x)) := fun x =>
    ((isGluing_glueL_glueR (companion φ) g).eq_iff _ _).2 ⟨φ.1 x,
      (hc.2.2 _ x _ (by simp [halfLineMk])).symm, rfl⟩
  have hρφ : ∀ x, ρ (φ.1 x) = φ.1 (ρA x) := fun x => by
    have e := congrArg τ' (hseam x)
    have e' := (hseam (ρA x)).symm.trans ((congrArg _ (hρA _ x).symm).trans
      ((eA _).symm.trans (e.trans ((eY _).trans (congrArg _ (hρ _ _))))))
    exact (congrArg Prod.snd (g.injective_inCollar
      ((isGluing_glueL_glueR (companion φ) g).injective_right e'))).symm
  have hinvol : ∀ q, τY (τY q) = q := fun q =>
    hM.right.isPlanarEmbedding.1 (by rw [hτR, hτR, Complex.conj_conj])
  have hsh : ∀ p, τY (shrunkCollar g.inCollar 1 p) = shrunkCollar g.inCollar 1 (p.1, ρ p.2) :=
    fun p => hρ _ _
  have hinj := Manifold.injective_shrunkCollar g.injective_inCollar (δ := 1) one_pos
  have hJ : ∀ z, J (τ' z) = τY (J z) := fun z => by
    rcases glue_cases (companion φ) g z with ⟨w, rfl⟩ | ⟨q, rfl⟩
    · obtain ⟨⟨v, x⟩, rfl⟩ : ∃ p, (cylinderDiffeomorph _).symm p = w :=
        (cylinderDiffeomorph _).symm.surjective w
      refine ((congrArg J ((eA _).trans (congrArg _ (hρA v x)))).trans
        (absorbDiffeo_glueL φ g v (ρA x))).trans ?_
      exact (congrArg (fun y => g.inCollar (_, y)) (hρφ x).symm).trans
        ((hρ _ _).symm.trans (congrArg τY (absorbDiffeo_glueL φ g v x).symm))
    · refine ((congrArg J (eY q)).trans (absorbDiffeo_glueR φ g (τY q))).trans (Eq.trans ?_
        (congrArg τY (absorbDiffeo_glueR φ g q).symm))
      by_cases hq : q ∈ Set.range (shrunkCollar g.inCollar 1)
      · obtain ⟨p, rfl⟩ := hq
        rw [hsh, collarTwist_apply hinj, collarTwist_apply hinj, hsh]
      · rw [collarTwist_of_notMem_range hq, collarTwist_of_notMem_range]
        rintro ⟨p, hp⟩
        exact hq ⟨_, (hsh p).symm.trans ((congrArg τY hp).trans (hinvol q))⟩
  have e : Class.ofDiffeo (R.trans J) = Class.ofDiffeo P := by
    refine ofDiffeo_eq_of_reflection hM.left hτL (τ' := τY) P (R.trans J) (fun x => ?_) fun x => ?_
    · refine hM.right.isPlanarEmbedding.1 ?_
      exact (hP _).trans ((congrArg F (hτL x)).trans
        ((hF _).trans ((congrArg conj (hP x).symm).trans (hτR _).symm)))
    · change J (R (τ x)) = τY (J (R x))
      rw [hR, hJ]
  rw [inUnit_eq_mapCyl]
  change Class.ofDiffeo R = Class.vcomp (Class.ofDiffeo P) (Class.ofDiffeo J.symm)
  rw [← e, Class.vcomp_ofDiffeo]
  exact congrArg Class.ofDiffeo (CollarDiffeo.ext fun x => (J.symm_apply_apply (R x)).symm)

namespace BuildInput.IsCircleInput

variable {I : BuildInput} (hI : I.IsCircleInput)
include hI

/-- **The built data satisfy the hexagon law.** -/
theorem hexagon : BalancedPseudomonoid.HexagonLaw (BordismBicat 1).symmetric.hexagonators I.mul
    I.assoc I.braid := by
  obtain ⟨ι, κ, ⟨-, -, W, ι₀, hW, hWW, hιι⟩, -, σ, δ, hσ, -, hα, -, -, hβ, -⟩ := hI.circleCells
  obtain rfl := eq_of_heq hWW
  obtain rfl := eq_of_heq hιι
  obtain ⟨ιC, ιL, ιR, hM⟩ := exists_treeModels hW
  obtain ⟨P, F, hF, hFc, hP⟩ := exists_regroupDiffeo hM
  obtain ⟨h, hh, T, hT, hb⟩ := exists_eq_halfTwist_of_isCircleBraiding hW hβ
  refine hexagonLaw_circle hW hM hF hP hh hT I.assoc I.braid
    (assocClass_eq_regroup hW hσ hM hFc hP hα) (hb.trans ?_)
  exact (Class.vcomp_ofDiffeo T (absorbDiffeo legSwap _).symm).symm.trans
    (congrArg (fun e => Class.vcomp (Class.ofDiffeo T) e.inv) (inUnit_eq_mapCyl legSwap _).symm)

end BuildInput.IsCircleInput

end Model

end BordismPresentation
