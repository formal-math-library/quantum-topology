/-
Blanchet's category in a category with a unitary model.
-/
import Canon.Bridge.Proofs.Homfly.UnitaryWords
import Canon.Bridge.Proofs.TensorCat.AdjointImage
import Canon.Bridge.Proofs.TensorCat.UnitaryTrace
import Canon.Lemmas.Homfly.SUNSkein.Descent
import Canon.Lemmas.Homfly.SUNSkein.EvaluationFunctor
import Canon.Lemmas.Tangle.ColouredBraidColours
import Canon.Lemmas.Tangle.Ribbon.Generation
import Canon.Other.Proofs.Category.Modular.Basic
import Canon.Other.Proofs.Lemmas.Category.Unitary.PositiveDefinite
import Canon.TensorCat.SemisimpleSpherical

/-!
# Blanchet's category in a category with a unitary model

Let a braided functor send the skein category with coupons to a modular category with a unitary
model of positive dimensions, the point to a simple object, and the coupons to the two halves of
the antisymmetriser, on which the crossings act by one number of absolute value one.  Braids are
unitary there, and the adjoint of a cup, a cap or a coupon is a multiple of a cap, a cup or the
other coupon, as these span their spaces.  So the image is closed under adjoints, what has
vanishing trace pairing is sent to zero by positivity, and the functor descends.

## Main results

* `Homfly.CouponSkeinCategory.hasAdjointImage`: every adjoint of an image is an image.
* `Homfly.SUNSkeinCategory.exists_lift_of_unitary`: the functor on `H^{N,K}`.
-/

open CategoryTheory MonoidalCategory ComplexConjugate Functor.LaxMonoidal Functor.OplaxMonoidal
open TangleB

noncomputable section

universe v u

namespace CategoryTheory.ExactPairing

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] {A B : C} [ExactPairing A B]

/-- When all endomorphisms of `A` are scalars, every morphism `B ⊗ A ⟶ 𝟙` is a multiple of the
evaluation. -/
theorem exists_eq_smul_evaluation (hA : ∀ f : A ⟶ A, ∃ c : k, f = c • 𝟙 A)
    (h : B ⊗ A ⟶ 𝟙_ C) : ∃ c : k, h = c • ε_ A B := by
  obtain ⟨c, hc⟩ := hA (tensorLeftHomEquiv A A B (𝟙_ C) h ≫ (ρ_ A).hom)
  refine ⟨c, (tensorLeftHomEquiv A A B (𝟙_ C)).injective ?_⟩
  rw [← cancel_mono (ρ_ A).hom, hc]
  simp [tensorLeftHomEquiv]

omit [Linear k C] [MonoidalLinear k C] in
/-- The evaluation of a pairing of objects that are not zero is not zero. -/
theorem evaluation_ne_zero (hA : 𝟙 A ≠ 0) : ε_ A B ≠ 0 := fun h => by
  have h1 := ExactPairing.evaluation_coevaluation A B
  rw [h] at h1
  simp only [MonoidalPreadditive.whiskerLeft_zero, Limits.comp_zero] at h1
  apply hA
  rw [← (λ_ A).inv_hom_id, ← Category.comp_id (λ_ A).hom, ← (ρ_ A).inv_hom_id,
    ← Category.assoc (λ_ A).hom, ← h1, Limits.zero_comp, Limits.comp_zero]

omit [Linear k C] [MonoidalLinear k C] in
/-- The coevaluation of a pairing of objects that are not zero is not zero. -/
theorem coevaluation_ne_zero (hA : 𝟙 A ≠ 0) : η_ A B ≠ 0 := fun h => by
  have h1 := ExactPairing.evaluation_coevaluation A B
  rw [h] at h1
  simp only [MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp] at h1
  apply hA
  rw [← (λ_ A).inv_hom_id, ← Category.comp_id (λ_ A).hom, ← (ρ_ A).inv_hom_id,
    ← Category.assoc (λ_ A).hom, ← h1, Limits.zero_comp, Limits.comp_zero]

end CategoryTheory.ExactPairing

namespace Homfly.CouponSkeinCategory

variable {N : ℕ} {x s : ℂˣ}

/-- The class of a combination of tangles is the linear extension of the inclusion. -/
theorem combValue_eq_lift {X Y : FreeLinear ℂ FT} (f : X ⟶ Y) :
    combValue x s X Y f = (FreeLinear.lift ℂ (inclusion (k := ℂ) (N := N) x s)).map f := by
  induction f using FreeLinear.hom_induction with
  | zero => rw [map_zero, Functor.map_zero]; rfl
  | add f g hf hg => rw [map_add, Functor.map_add, hf, hg]; rfl
  | smul r f hf => rw [map_smul, Functor.map_smul, hf]; rfl
  | hsingle t => rw [combValue_single, FreeLinear.lift_map_single]

variable {U : Type u} [Category.{v} U] [Abelian U] [Linear ℂ U] [MonoidalCategory U]
  [MonoidalPreadditive U] [MonoidalLinear ℂ U] [BraidedCategory U]
  (S : Canon.UnitaryStructure U) (L : CouponSkeinCategory ℂ N x s ⥤ U) [L.Braided] [L.Additive]
  [L.Linear ℂ] (hε : S.IsUnitaryHom (ε L)) (hμ : ∀ X Y, S.IsUnitaryHom (μ L X Y))
  (hend : ∀ f : L.obj (obj x s [false]) ⟶ L.obj (obj x s [false]),
    ∃ c : ℂ, f = c • 𝟙 (L.obj (obj x s [false])))
  (hne : 𝟙 (L.obj (obj x s [false])) ≠ 0)

include hμ hend hne in
omit [L.Additive] in
/-- The adjoint of the image of a tangle is the image of a combination of tangles. -/
theorem hasAdjointImage_inclusion {v w : FT} (f : v ⟶ w) :
    S.HasAdjointImage L ((inclusion x s).map f) := by
  let T : FT ⥤ U := inclusion (k := ℂ) (N := N) x s ⋙ L
  let p : ExactPairing (T.obj (FT.of [false])) (T.obj (FT.of [true])) :=
    @Functor.Monoidal.mapExactPairing _ _ _ _ _ _ T _ (FT.of [false]) (FT.of [true])
      (FT.strandPairing false)
  -- the space of the two caps is a line
  have hline : ∀ h : T.obj (FT.of [true, false]) ⟶ T.obj (FT.of []),
      ∃ c : ℂ, h = c • T.map (FramedHom.cap false) := by
    intro h
    obtain ⟨c, hc⟩ := ExactPairing.exists_eq_smul_evaluation (k := ℂ)
      (A := T.obj (FT.of [false])) (B := T.obj (FT.of [true])) hend
      (μ T (FT.of [true]) (FT.of [false]) ≫ h ≫ η T)
    refine ⟨c, ?_⟩
    change μ T (FT.of [true]) (FT.of [false]) ≫ h ≫ η T =
      c • (μ T (FT.of [true]) (FT.of [false]) ≫ T.map (FramedHom.cap false) ≫ η T) at hc
    rw [← Linear.comp_smul, ← Linear.smul_comp, cancel_epi, cancel_mono] at hc
    exact hc
  have hline' : ∀ (h h₀ : T.obj (FT.of [true, false]) ⟶ T.obj (FT.of [])), h₀ ≠ 0 →
      ∃ c : ℂ, h = c • h₀ := by
    intro h h₀ h0
    obtain ⟨c, rfl⟩ := hline h
    obtain ⟨d, rfl⟩ := hline h₀
    have hd : d ≠ 0 := fun e => h0 (by rw [e, zero_smul])
    exact ⟨c / d, by rw [smul_smul, div_mul_cancel₀ _ hd]⟩
  let β : T.obj (FT.of [true, false]) ≅ T.obj (FT.of [false, true]) :=
    T.mapIso (β_ (FT.of [true]) (FT.of [false]))
  have hline'' : ∀ (h h₀ : T.obj (FT.of [false, true]) ⟶ T.obj (FT.of [])), h₀ ≠ 0 →
      ∃ c : ℂ, h = c • h₀ := by
    intro h h₀ h0
    obtain ⟨c, hc⟩ := hline' (β.hom ≫ h) (β.hom ≫ h₀) fun e =>
      h0 ((cancel_epi β.hom).1 (e.trans Limits.comp_zero.symm))
    rw [← Linear.comp_smul, cancel_epi] at hc
    exact ⟨c, hc⟩
  have hT : ∀ X Y, S.IsUnitaryHom (μ T X Y) := fun X Y => by
    have : μ T X Y = μ L _ _ ≫ L.map (μ (inclusion (k := ℂ) (N := N) x s) X Y) := rfl
    rw [this, show μ (inclusion (k := ℂ) (N := N) x s) X Y = 𝟙 _ from rfl]
    erw [L.map_id, Category.comp_id]
    exact hμ _ _
  -- the caps and cups are not zero
  have hcap : T.map (FramedHom.cap false) ≠ 0 := fun e => by
    refine ExactPairing.evaluation_ne_zero (A := T.obj (FT.of [false]))
      (B := T.obj (FT.of [true])) hne ?_
    change μ T (FT.of [true]) (FT.of [false]) ≫ T.map (FramedHom.cap false) ≫ η T = 0
    rw [e, Limits.zero_comp, Limits.comp_zero]
  have hcup : T.map (FramedHom.cup false) ≠ 0 := fun e => by
    refine ExactPairing.coevaluation_ne_zero (A := T.obj (FT.of [false]))
      (B := T.obj (FT.of [true])) hne ?_
    change ε T ≫ T.map (FramedHom.cup false) ≫ δ T (FT.of [false]) (FT.of [true]) = 0
    rw [e, Limits.zero_comp, Limits.comp_zero]
  have hne' : 𝟙 (T.obj (FT.of [true])) ≠ 0 := fun e => hcap <| by
    have h1 : 𝟙 (T.obj (FT.of [true]) ⊗ T.obj (FT.of [false])) = 0 := by
      rw [← id_whiskerRight, e, MonoidalPreadditive.zero_whiskerRight]
    rw [← cancel_epi (μ T (FT.of [true]) (FT.of [false])),
      ← Category.id_comp (μ T (FT.of [true]) (FT.of [false])), h1]
    simp
  let q : ExactPairing (T.obj (FT.of [true])) (T.obj (FT.of [false])) :=
    @Functor.Monoidal.mapExactPairing _ _ _ _ _ _ T _ (FT.of [true]) (FT.of [false])
      (FT.strandPairing true)
  have hcap' : T.map (FramedHom.cap true) ≠ 0 := fun e => by
    refine @ExactPairing.evaluation_ne_zero _ _ _ _ _ (T.obj (FT.of [true]))
      (T.obj (FT.of [false])) q hne' ?_
    change μ T (FT.of [false]) (FT.of [true]) ≫ T.map (FramedHom.cap true) ≫ η T = 0
    rw [e, Limits.zero_comp, Limits.comp_zero]
  have hcup' : T.map (FramedHom.cup true) ≠ 0 := fun e => by
    refine @ExactPairing.coevaluation_ne_zero _ _ _ _ _ (T.obj (FT.of [true]))
      (T.obj (FT.of [false])) q hne' ?_
    change ε T ≫ T.map (FramedHom.cup true) ≫ δ T (FT.of [true]) (FT.of [false]) = 0
    rw [e, Limits.zero_comp, Limits.comp_zero]
  have hdag : ∀ {X Y : U} {h : X ⟶ Y}, h ≠ 0 → S.dagger h ≠ 0 := fun {X Y h} h0 e =>
    h0 (by rw [← S.dagger_dagger h, e, S.toMonoidalUnitaryStructure.dagger_zero'])
  induction FramedHom.isGenerated f with
  | strands v =>
    exact ⟨𝟙 _, by
      rw [L.map_id, show (inclusion x s).map (FramedHom.strands v : FT.of v ⟶ FT.of v) = 𝟙 _ from
        (inclusion x s).map_id _, L.map_id, S.toMonoidalUnitaryStructure.dagger_id']⟩
  | crossing p a b =>
    have hβ : ∀ X Y : FT, S.IsUnitaryHom (T.map (β_ X Y).hom) := fun X Y => by
      rw [Functor.map_braiding]
      have h1 : S.IsUnitaryHom (β_ (T.obj X) (T.obj Y)).hom := by
        constructor <;> simp [S.dagger_braiding]
      exact ((hT X Y).of_inverse (Functor.Monoidal.μ_δ T X Y)).comp (h1.comp (hT Y X))
    rw [show (FramedHom.crossing p a b : FT.of [a, b] ⟶ FT.of [b, a]) = FT.braid p [a] [b] from
      (FT.braid_singleton p a b).symm]
    cases p with
    | true =>
      exact Canon.MonoidalUnitaryStructure.HasAdjointImage.of_isUnitaryHom
        ((inclusion x s).mapIso (β_ (FT.of [a]) (FT.of [b]))) (hβ _ _)
    | false =>
      refine Canon.MonoidalUnitaryStructure.HasAdjointImage.of_isUnitaryHom
        ((inclusion x s).mapIso (β_ (FT.of [b]) (FT.of [a])).symm) ?_
      exact (hβ (FT.of [b]) (FT.of [a])).of_inverse
        ((T.map_comp _ _).symm.trans
          ((congrArg T.map (β_ (FT.of [b]) (FT.of [a])).hom_inv_id).trans (T.map_id _)))
  | cup a =>
    cases a with
    | false =>
      obtain ⟨c, hc⟩ := hline'' (S.dagger (T.map (FramedHom.cup false))) _ hcap'
      exact ⟨c • (inclusion x s).map (FramedHom.cap true), by rw [L.map_smul]; exact hc.symm⟩
    | true =>
      obtain ⟨c, hc⟩ := hline (S.dagger (T.map (FramedHom.cup true)))
      exact ⟨c • (inclusion x s).map (FramedHom.cap false), by rw [L.map_smul]; exact hc.symm⟩
  | cap a =>
    cases a with
    | false =>
      obtain ⟨c, hc⟩ := hline' (T.map (FramedHom.cap false)) _ (hdag hcup')
      refine ⟨conj c • (inclusion x s).map (FramedHom.cup true), ?_⟩
      rw [L.map_smul]
      exact ((congrArg S.dagger hc).trans
        (by rw [S.dagger_smul, S.dagger_dagger]; rfl)).symm
    | true =>
      obtain ⟨c, hc⟩ := hline'' (T.map (FramedHom.cap true)) _ (hdag hcup)
      refine ⟨conj c • (inclusion x s).map (FramedHom.cup false), ?_⟩
      rw [L.map_smul]
      exact ((congrArg S.dagger hc).trans
        (by rw [S.dagger_smul, S.dagger_dagger]; rfl)).symm
  | @comp a b c g g' _ _ ih ih' =>
    rw [show (inclusion x s).map (FramedHom.comp g g' : FT.of a ⟶ FT.of c) =
      (inclusion x s).map (g : FT.of a ⟶ FT.of b) ≫
        (inclusion x s).map (g' : FT.of b ⟶ FT.of c) from (inclusion x s).map_comp _ _]
    exact ih.comp ih'
  | @tensor a b c d g g' _ _ ih ih' =>
    rw [show (inclusion x s).map (FramedHom.tensor g g' : FT.of (a ++ c) ⟶ FT.of (b ++ d)) =
      (inclusion x s).map (g : FT.of a ⟶ FT.of b) ⊗ₘ
        (inclusion x s).map (g' : FT.of c ⟶ FT.of d) from inclusion_tensorHom x s _ _]
    exact ih.tensor hμ ih'

variable (χ : ℂ) (hχ : χ * conj χ = 1)
  (hout : ∀ i, L.map (couponOut x s ≫ (FreeLinear.lift ℂ (inclusion (k := ℂ) (N := N) x s)).map
    (BraidRep.rep (wordObj ℂ [false]) N (Braid.BraidGroup.σ i)).hom) =
      χ • L.map (couponOut x s))
  (hpair : L.map (couponOut x s ≫ couponIn x s) = 𝟙 _)
  [Canon.HasScalarEnd_o ℂ (𝟙_ U)]

include hε hμ hχ hout hpair in
omit [MonoidalPreadditive U] [MonoidalLinear ℂ U] in
/-- The adjoints of the coupons are multiples of each other. -/
theorem hasAdjointImage_coupons :
    S.HasAdjointImage L (couponOut (k := ℂ) (N := N) x s) ∧
      S.HasAdjointImage L (couponIn (k := ℂ) (N := N) x s) := by
  let R := FreeLinear.lift ℂ (inclusion (k := ℂ) (N := N) x s)
  have : R.Additive := inferInstanceAs (FreeLinear.lift ℂ _).Additive
  have : R.Linear ℂ := inferInstanceAs ((FreeLinear.lift ℂ _).Linear ℂ)
  let _ : R.Monoidal := FreeLinear.liftMonoidal (inclusion (k := ℂ) (N := N) x s)
  let _ : R.Braided := FreeLinear.liftBraided (inclusion (k := ℂ) (N := N) x s)
  let W := wordObj ℂ [false]
  let Φ : Braid.BraidGroup N → (L.obj (R.obj (BraidRep.tensorPow W N)) ⟶
      L.obj (R.obj (BraidRep.tensorPow W N))) := fun b => L.map (R.map (BraidRep.rep W N b).hom)
  have hΦ : ∀ b, S.IsUnitaryHom (Φ b) := by
    intro b
    refine Canon.UnitaryStructure.isUnitaryHom_map_rep S (R ⋙ L) (fun X Y => ?_) ?_ W N b
    · have : μ (R ⋙ L) X Y = μ L _ _ ≫ L.map (μ R X Y) := rfl
      rw [this, show μ R X Y = 𝟙 _ from rfl]
      erw [L.map_id, Category.comp_id]
      exact hμ _ _
    · have : ε (R ⋙ L) = ε L ≫ L.map (ε R) := rfl
      rw [this, show ε R = 𝟙 _ from rfl]
      erw [L.map_id, Category.comp_id]
      exact hε
  let a : L.obj (𝟙_ _) ⟶ L.obj (R.obj (BraidRep.tensorPow W N)) := L.map (couponOut x s)
  let b : L.obj (R.obj (BraidRep.tensorPow W N)) ⟶ L.obj (𝟙_ _) := L.map (couponIn x s)
  let d := S.dagger a
  have e0 : Φ 1 = 𝟙 _ :=
    (congrArg (fun u : Aut (BraidRep.tensorPow W N) => L.map (R.map u.hom))
      (map_one (BraidRep.rep W N))).trans
        ((congrArg L.map (R.map_id _)).trans (L.map_id _))
  have emul : ∀ g g', Φ (g * g') = Φ g' ≫ Φ g := fun g g' =>
    (congrArg (fun u : Aut (BraidRep.tensorPow W N) => L.map (R.map u.hom))
      (map_mul (BraidRep.rep W N) g g')).trans
        ((congrArg L.map (R.map_comp _ _)).trans (L.map_comp _ _))
  -- the braids act on both by the same numbers
  have hboth : ∀ g, ∃ z : ℂ, z ≠ 0 ∧ a ≫ Φ g = z • a ∧ Φ g ≫ d = z • d := by
    intro g
    induction g using Braid.BraidGroup.induction_σ with
    | one => exact ⟨1, one_ne_zero, by rw [e0, Category.comp_id, one_smul],
        by rw [e0, Category.id_comp, one_smul]⟩
    | gen i =>
      have hi : a ≫ Φ (Braid.BraidGroup.σ i) = χ • a := (L.map_comp _ _).symm.trans (hout i)
      refine ⟨χ, left_ne_zero_of_mul_eq_one hχ, hi, ?_⟩
      have h1 := congrArg S.dagger hi
      rw [S.dagger_comp, S.dagger_smul] at h1
      have h2 := congrArg (Φ (Braid.BraidGroup.σ i) ≫ ·) h1
      simp only [← Category.assoc, (hΦ _).1, Category.id_comp, Linear.comp_smul] at h2
      change d = conj χ • (Φ (Braid.BraidGroup.σ i) ≫ d) at h2
      conv_rhs => rw [h2, smul_smul, hχ, one_smul]
    | mul g g' hg hg' =>
      obtain ⟨z, hz, h1, h2⟩ := hg
      obtain ⟨z', hz', h1', h2'⟩ := hg'
      have e := emul g g'
      refine ⟨z' * z, mul_ne_zero hz' hz, ?_, ?_⟩
      · rw [e, ← Category.assoc, h1', Linear.smul_comp, h1, smul_smul]
      · rw [e, Category.assoc, h2, Linear.comp_smul, h2', smul_smul, mul_comm]
    | inv g hg =>
      obtain ⟨z, hz, h1, h2⟩ := hg
      have e1 : Φ g ≫ Φ g⁻¹ = 𝟙 _ := by rw [← emul, inv_mul_cancel, e0]
      have e2 : Φ g⁻¹ ≫ Φ g = 𝟙 _ := by rw [← emul, mul_inv_cancel, e0]
      refine ⟨z⁻¹, inv_ne_zero hz, ?_, ?_⟩
      · have h := congrArg (· ≫ Φ g⁻¹) h1
        simp only [Category.assoc, e1, Category.comp_id, Linear.smul_comp] at h
        conv_rhs => rw [h, smul_smul, inv_mul_cancel₀ hz, one_smul]
      · have h := congrArg (Φ g⁻¹ ≫ ·) h2
        simp only [← Category.assoc, e2, Category.id_comp, Linear.comp_smul] at h
        conv_rhs => rw [h, smul_smul, inv_mul_cancel₀ hz, one_smul]
  have hsum : ∀ t : MonoidAlgebra ℂ (Braid.BraidGroup N), ∃ z : ℂ,
      a ≫ L.map (R.map (braidSumEnd ℂ W N t)) = z • a ∧
        L.map (R.map (braidSumEnd ℂ W N t)) ≫ d = z • d := by
    intro t
    induction t using MonoidAlgebra.induction_linear with
    | zero => exact ⟨0, by simp, by simp⟩
    | add t t' ht ht' =>
      obtain ⟨z, h1, h2⟩ := ht
      obtain ⟨z', h1', h2'⟩ := ht'
      refine ⟨z + z', ?_, ?_⟩
      · rw [map_add]; erw [R.map_add, L.map_add, Preadditive.comp_add]; rw [h1, h1', add_smul]
      · rw [map_add]; erw [R.map_add, L.map_add, Preadditive.add_comp]; rw [h2, h2', add_smul]
    | single g r =>
      obtain ⟨z, -, h1, h2⟩ := hboth g
      have e : L.map (R.map (braidSumEnd ℂ W N (MonoidAlgebra.single g r))) = r • Φ g := by
        rw [show braidSumEnd ℂ W N (MonoidAlgebra.single g r) =
          r • (BraidRep.rep W N g).hom from MonoidAlgebra.lift_single _ _ _, R.map_smul,
          L.map_smul]
      refine ⟨r * z, ?_, ?_⟩
      · rw [e, Linear.comp_smul, h1, smul_smul]
      · rw [e, Linear.smul_comp, h2, smul_smul]
  obtain ⟨z, hz1, hz2⟩ : ∃ z : ℂ, a ≫ L.map (R.map (antisymmetriser x s W N)) = z • a ∧
      L.map (R.map (antisymmetriser x s W N)) ≫ d = z • d := by
    obtain ⟨z, h1, h2⟩ := hsum (∑ π : Equiv.Perm (Fin N),
      MonoidAlgebra.single (Hecke.positivePermBraid π)
        ((-(↑(x * s)⁻¹ : ℂ)) ^ Garside.Perm.invCount π))
    refine ⟨((QuantumGroup.qFactorial s N)⁻¹ * (s : ℂ) ^ N.choose 2) * z, ?_, ?_⟩
    · rw [antisymmetriser]; erw [R.map_smul, L.map_smul, Linear.comp_smul]; rw [h1, smul_smul]
    · rw [antisymmetriser]; erw [R.map_smul, L.map_smul, Linear.smul_comp]; rw [h2, smul_smul]
  have hA : L.map (R.map (antisymmetriser x s W N)) = b ≫ a := by
    refine (congrArg L.map ((combValue_eq_lift _).symm.trans
      (couponIn_comp_couponOut x s).symm)).trans ?_
    exact L.map_comp (couponIn x s) (couponOut x s)
  have hab : a ≫ b = 𝟙 _ := (L.map_comp _ _).symm.trans hpair
  have hunit : ∀ h : L.obj (𝟙_ _) ⟶ L.obj (𝟙_ _), ∃ c : ℂ, h = c • 𝟙 _ := by
    intro h
    refine ⟨Canon.endScalar ℂ (ε L ≫ h ≫ η L), ?_⟩
    rw [← cancel_epi (ε L), ← cancel_mono (η L), Category.assoc, Category.assoc,
      Linear.smul_comp, Linear.comp_smul]
    simp
  have hne1 : 𝟙 (𝟙_ U) ≠ 0 := fun h => one_ne_zero (α := ℂ)
    ((Canon.HasScalarEnd_o.bijective_smul_id (k := ℂ) (X := 𝟙_ U)).1 (by simp [h]))
  have ha : a ≠ 0 := fun h => hne1 <| by
    rw [h, Limits.zero_comp] at hab
    rw [← Functor.Monoidal.ε_η L, ← Category.comp_id (ε L), ← hab, Limits.comp_zero,
      Limits.zero_comp]
  have hz : z = 1 := smul_left_injective ℂ ha <| by
    show z • a = (1 : ℂ) • a
    rw [← hz1, hA, reassoc_of% hab, one_smul]
  obtain ⟨c, hc⟩ := hunit (a ≫ d)
  have hd : d = c • b := by
    rw [hz, one_smul, hA, Category.assoc, hc, Linear.comp_smul, Category.comp_id] at hz2
    exact hz2.symm
  have hc0 : c ≠ 0 := fun h => ha <| by
    rw [h, zero_smul] at hd
    rw [← S.dagger_dagger a, show S.dagger a = 0 from hd,
      S.toMonoidalUnitaryStructure.dagger_zero']
  refine ⟨⟨c • couponIn x s, by rw [L.map_smul]; exact hd.symm⟩,
    ⟨(conj c)⁻¹ • couponOut x s, ?_⟩⟩
  rw [L.map_smul]
  have h := congrArg S.dagger hd
  rw [S.dagger_dagger, S.dagger_smul] at h
  show (conj c)⁻¹ • a = S.dagger b
  rw [h, smul_smul, inv_mul_cancel₀ (by simpa using hc0), one_smul]

include hε hμ hend hne hχ hout hpair in
/-- The adjoint of the image of a tangle with coupons is an image. -/
theorem hasAdjointImage_couponClass {X Y : CouponTangle ℂ N} (t : X ⟶ Y) :
    S.HasAdjointImage L ((couponClass x s).map t) := by
  induction t using TensorCat.WithCoupons.hom_induction with
  | of t => exact hasAdjointImage_inclusion S L hμ hend hne t
  | coupon i =>
    cases i with
    | true => exact (hasAdjointImage_coupons S L hε hμ χ hχ hout hpair).2
    | false => exact (hasAdjointImage_coupons S L hε hμ χ hχ hout hpair).1
  | comp f g hf hg =>
    rw [Functor.map_comp]
    exact hf.comp hg
  | tensor f g hf hg =>
    rw [couponClass_tensorHom]
    exact hf.tensor hμ hg

include hε hμ hend hne hχ hout hpair in
/-- **Adjoints of images are images.** -/
theorem hasAdjointImage {P Q : CouponSkeinCategory ℂ N x s} (f : P ⟶ Q) :
    S.HasAdjointImage L f := by
  obtain ⟨f, rfl⟩ := (couponSkeinIdeal ℂ N x s).quotientFunctor_map_surjective P.as Q.as f
  induction f using FreeLinear.hom_induction with
  | zero => rw [Functor.map_zero]; exact Canon.MonoidalUnitaryStructure.hasAdjointImage_zero (F := L) _ _
  | add f g hf hg => rw [Functor.map_add]; exact hf.add hg
  | smul r f hf => rw [Functor.map_smul]; exact hf.smul r
  | hsingle t => exact hasAdjointImage_couponClass S L hε hμ hend hne χ hχ hout hpair t

end Homfly.CouponSkeinCategory

namespace Homfly.SUNSkeinCategory

open CouponSkeinCategory (couponIn couponOut inclusion obj)

/-- **Functors out of `H^{N,K}` into a category with a unitary model.**  A braided linear functor
out of the skein category with coupons that preserves the twists, into a modular category with a
unitary model of positive dimensions, sending the point to a simple object on whose power the
antisymmetriser is cut out by a vector on which the crossings act by `-x s⁻¹`, induces a faithful
functor out of `H^{N,K}`. -/
theorem exists_lift_of_unitary {N : ℕ} (hN : 2 ≤ N) (x s : ℂˣ)
    (hxn : ‖(x : ℂ)‖ = 1) (hsn : ‖(s : ℂ)‖ = 1)
    {U : Type 1} [Category.{0} U] [Abelian U] [Linear ℂ U] [MonoidalCategory U]
    [MonoidalPreadditive U] [MonoidalLinear ℂ U] [RigidCategory U] [BraidedCategory U]
    [Canon.RibbonCategory U] [Canon.IsModularCategory ℂ U]
    (hU : Canon.IsUnitary U) (hpU : Canon.HasPositiveDimensions U)
    {D : LinearMonoidalCat.{0, 0, 1} ℂ} [BraidedCategory D] [RightRigidCategory D]
    {θ' : 𝟭 D ≅ 𝟭 D} (hmod : TensorCat.IsModular ℂ θ')
    (E : U ⥤ D) [E.Braided] [E.IsEquivalence] [E.Additive] [E.Linear ℂ]
    (hE : ∀ Y : U, E.map (Canon.RibbonCategory.twist Y).hom = θ'.hom.app (E.obj Y))
    (G : CouponSkeinCategory ℂ N x s ⥤ D) [G.Braided] [G.Additive] [G.Linear ℂ]
    (h : TensorCat.PreservesTwist G (CouponSkeinCategory.twist x s) θ')
    {X : D} (e : G.obj (CouponSkeinCategory.obj x s [false]) ≅ X) (hX : CategoryTheory.IsSimpleObject ℂ X)
    (ν : 𝟙_ D ⟶ BraidRep.tensorPow X N) (ν' : BraidRep.tensorPow X N ⟶ 𝟙_ D)
    (hA : ν' ≫ ν = antisymmetriser x s X N) (h1 : ν ≫ ν' = 𝟙 _)
    (hν : ∀ i : Fin (N - 1), ν ≫ (BraidRep.rep X N (Braid.BraidGroup.σ i)).hom =
      (-((x : ℂ) * (↑s⁻¹ : ℂ))) • ν) :
    ∃ (H : SUNSkeinCategory ℂ N x s ⥤ D) (_ : H.Braided), H.Additive ∧ H.Linear ℂ ∧
      H.Faithful ∧ TensorCat.PreservesTwist H (twist x s) θ' := by
  set χ : ℂ := -((x : ℂ) * (↑s⁻¹ : ℂ))
  have hχ : χ * conj χ = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp [χ, hxn, hsn]
  have hbij : Function.Bijective (algebraMap ℂ (End (𝟙_ D))) := hmod.1.1.unit_end
  have hne : (𝟙 (𝟙_ D) : 𝟙_ D ⟶ 𝟙_ D) ≠ 0 := fun h0 =>
    one_ne_zero (hbij.1 (show algebraMap ℂ (End (𝟙_ D)) 1 = algebraMap ℂ (End (𝟙_ D)) 0 by
      rw [map_one, map_zero]; exact h0))
  -- what the functor does to the coupons
  let R := FreeLinear.lift ℂ (inclusion (k := ℂ) (N := N) x s)
  have : R.Additive := inferInstanceAs (FreeLinear.lift ℂ _).Additive
  have : R.Linear ℂ := inferInstanceAs ((FreeLinear.lift ℂ _).Linear ℂ)
  let _ : R.Monoidal := FreeLinear.liftMonoidal (inclusion (k := ℂ) (N := N) x s)
  let _ : R.Braided := FreeLinear.liftBraided (inclusion (k := ℂ) (N := N) x s)
  let W := wordObj ℂ [false]
  let P : G.obj (R.obj (BraidRep.tensorPow W N)) ≅ BraidRep.tensorPow X N :=
    powImageIso (R ⋙ G) (W := W) e N
  let o : G.obj (𝟙_ _) ⟶ G.obj (R.obj (BraidRep.tensorPow W N)) := G.map (couponOut x s)
  let o' : G.obj (R.obj (BraidRep.tensorPow W N)) ⟶ G.obj (𝟙_ _) := G.map (couponIn x s)
  let a : 𝟙_ D ⟶ BraidRep.tensorPow X N := ε G ≫ o ≫ P.hom
  let b : BraidRep.tensorPow X N ⟶ 𝟙_ D := P.inv ≫ o' ≫ η G
  have hba : b ≫ a = ν' ≫ ν := by
    have h2 := map_antisymmetriser (R ⋙ G) (W := W) e x s N
    change G.map (R.map (antisymmetriser x s W N)) ≫ P.hom = P.hom ≫ antisymmetriser x s X N at h2
    have h3 : o' ≫ o = G.map (R.map (antisymmetriser x s W N)) :=
      (G.map_comp _ _).symm.trans (congrArg G.map
        ((CouponSkeinCategory.couponIn_comp_couponOut x s).trans
          (CouponSkeinCategory.combValue_eq_lift _)))
    rw [hA]
    simp only [a, b, Category.assoc, Functor.Monoidal.η_ε_assoc]
    refine (congrArg (P.inv ≫ ·) ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ P.hom) h3).trans h2))).trans ?_
    rw [Iso.inv_hom_id_assoc]
  obtain ⟨c, hc⟩ := hbij.2 (ν ≫ b)
  have hca : c • a = ν := by
    have h2 : ν ≫ ν' ≫ ν = ν := by rw [reassoc_of% h1]
    rw [← hba, ← Category.assoc, ← hc, Algebra.algebraMap_eq_smul_one] at h2
    rw [Linear.smul_comp, End.one_def, Category.id_comp] at h2
    exact h2
  have hc0 : c ≠ 0 := fun h0 => hne (by rw [← h1, ← hca, h0, zero_smul, Limits.zero_comp])
  have hb : b = c • ν' := by
    have h2 := congrArg (fun g => c • (g ≫ ν')) hba
    simp only [Category.assoc] at h2
    rw [h1, Category.comp_id, ← Linear.comp_smul, ← Linear.smul_comp, hca, h1,
      Category.comp_id] at h2
    exact h2
  have hab : a ≫ b = 𝟙 _ := by
    rw [hb, Linear.comp_smul, ← Linear.smul_comp, hca, h1]
  have hpair : G.map (couponOut x s ≫ couponIn x s) = G.map (𝟙 _) := by
    have h2 : ε G ≫ (o ≫ o') ≫ η G = 𝟙 _ := by simpa [a, b] using hab
    refine (G.map_comp _ _).trans (Eq.trans ?_ (G.map_id _).symm)
    change o ≫ o' = 𝟙 _
    rw [← cancel_epi (ε G), ← cancel_mono (η G), Category.assoc, h2]
    simp
  have hout : ∀ i, G.map (couponOut x s ≫ R.map (BraidRep.rep W N (Braid.BraidGroup.σ i)).hom) =
      G.map (χ • couponOut x s) := by
    intro i
    have h2 := map_braidSumEnd (R ⋙ G) (W := W) e N
      (MonoidAlgebra.single (Braid.BraidGroup.σ i) (1 : ℂ))
    rw [show braidSumEnd ℂ W N (MonoidAlgebra.single (Braid.BraidGroup.σ i) 1) =
        (1 : ℂ) • (BraidRep.rep W N (Braid.BraidGroup.σ i)).hom from
      MonoidAlgebra.lift_single _ _ _, show braidSumEnd ℂ X N
        (MonoidAlgebra.single (Braid.BraidGroup.σ i) 1) =
        (1 : ℂ) • (BraidRep.rep X N (Braid.BraidGroup.σ i)).hom from
      MonoidAlgebra.lift_single _ _ _, one_smul, one_smul] at h2
    change G.map (R.map _) ≫ P.hom = P.hom ≫ _ at h2
    have h3 : a ≫ (BraidRep.rep X N (Braid.BraidGroup.σ i)).hom = χ • a := by
      refine smul_right_injective (𝟙_ D ⟶ BraidRep.tensorPow X N) hc0 ?_
      show c • _ = c • _
      rw [← Linear.smul_comp, hca, hν, smul_comm, hca]
    simp only [a, Category.assoc] at h3
    rw [← h2] at h3
    refine (G.map_comp _ _).trans (Eq.trans ?_ (G.map_smul χ _).symm)
    change o ≫ G.map (R.map (BraidRep.rep W N (Braid.BraidGroup.σ i)).hom) = χ • o
    rw [← cancel_epi (ε G), ← cancel_mono P.hom]
    simp only [Category.assoc, Linear.comp_smul, Linear.smul_comp]
    exact h3
  -- the unitary copy
  let q := E.asEquivalence
  have : q.functor.Additive := inferInstanceAs E.Additive
  have : q.functor.Linear ℂ := inferInstanceAs (E.Linear ℂ)
  let _ : q.functor.Braided := ‹E.Braided›
  let _ := TensorCat.inverseBraided q
  let K := G ⋙ q.inverse
  obtain ⟨S, hS, -⟩ := Canon.IsUnitary.exists_isPositiveDefinite hU
  obtain ⟨L, _, i, hεL, hμL⟩ := CouponSkeinCategory.exists_unitary_copy K S
  have : L.Additive := Functor.additive_of_iso i
  have : L.Linear ℂ := Functor.linear_of_iso ℂ i
  have hL : ∀ {P Q : CouponSkeinCategory ℂ N x s} (f g : P ⟶ Q), G.map f = G.map g →
      L.map f = L.map g := fun f g hfg => by
    rw [← cancel_epi (i.hom.app _), ← i.hom.naturality, ← i.hom.naturality]
    exact congrArg (q.inverse.map · ≫ _) hfg
  have hendX : ∀ g : L.obj (obj x s [false]) ⟶ L.obj (obj x s [false]),
      ∃ z : ℂ, g = z • 𝟙 (L.obj (obj x s [false])) := by
    intro g
    let j : L.obj (obj x s [false]) ≅ q.inverse.obj X := (i.app _).symm ≪≫ q.inverse.mapIso e
    obtain ⟨z, hz⟩ := hX.2 (q.inverse.preimage (j.inv ≫ g ≫ j.hom))
    refine ⟨z, ?_⟩
    have h2 := congrArg q.inverse.map hz
    rw [q.inverse.map_preimage, Algebra.algebraMap_eq_smul_one] at h2
    erw [q.inverse.map_smul, q.inverse.map_id] at h2
    rw [← cancel_epi j.inv, ← cancel_mono j.hom, Category.assoc, ← h2, Linear.comp_smul,
      Category.comp_id, Linear.smul_comp, j.inv_hom_id]
  have hneX : 𝟙 (L.obj (obj x s [false])) ≠ 0 := fun h0 => by
    let j : L.obj (obj x s [false]) ≅ q.inverse.obj X := (i.app _).symm ≪≫ q.inverse.mapIso e
    refine one_ne_zero (α := ℂ) (hX.1 ?_)
    rw [map_one, map_zero]
    refine q.inverse.map_injective ?_
    erw [q.inverse.map_id, q.inverse.map_zero]
    rw [← j.inv_hom_id, ← Category.comp_id j.inv, h0, Limits.comp_zero, Limits.zero_comp]
  have hadj := fun {P Q : CouponSkeinCategory ℂ N x s} (f : P ⟶ Q) =>
    CouponSkeinCategory.hasAdjointImage S L hεL hμL hendX hneX χ hχ
      (fun j => (hL _ _ (hout j)).trans (L.map_smul _ _)) ((hL _ _ hpair).trans (L.map_id _)) f
  -- negligible morphisms die
  have hker : ∀ {P Q : CouponSkeinCategory ℂ N x s} (f : P ⟶ Q),
      (∀ g : Q ⟶ P, TensorCat.ribbonTrace θ' (G.map (f ≫ g)) = 0) → G.map f = 0 := by
    intro P Q f hf
    obtain ⟨g, hg⟩ := hadj f
    have htr : TensorCat.ribbonTrace (TensorCat.otherTwist U) (L.map (f ≫ g)) = 0 := by
      rw [show L.map (f ≫ g) = (i.app P).inv ≫ K.map (f ≫ g) ≫ (i.app P).hom from
        (NatIso.naturality_1 i (f ≫ g)).symm, TensorCat.ribbonTrace_conj]
      have hEθ : TensorCat.PreservesTwist E (TensorCat.otherTwist U) θ' := hE
      have h2 := TensorCat.ribbonTrace_map E hEθ (K.map (f ≫ g))
      have h3 : E.map (K.map (f ≫ g)) = (q.counitIso.app (G.obj P)).hom ≫ G.map (f ≫ g) ≫
          (q.counitIso.app (G.obj P)).inv := q.fun_inv_map _ _ _
      let J : E.obj (K.obj P) ≅ G.obj P := q.counitIso.app (G.obj P)
      have h4 : TensorCat.ribbonTrace θ' (E.map (K.map (f ≫ g))) = 0 := by
        rw [h3]
        exact (TensorCat.ribbonTrace_conj θ' J.symm (G.map (f ≫ g))).trans (hf g)
      rw [h4] at h2
      apply E.map_injective
      rw [← cancel_epi (ε E), ← cancel_mono (η E), Category.assoc, ← h2, E.map_zero]
      simp
    rw [L.map_comp, hg] at htr
    have h4 := Canon.MonoidalUnitaryStructure.eq_zero_of_ribbonTrace_comp_dagger hS hpU _ htr
    refine q.inverse.map_injective ?_
    rw [q.inverse.map_zero, ← cancel_mono (i.hom.app Q)]
    exact (i.hom.naturality f).trans (by rw [h4, Limits.comp_zero, Limits.zero_comp])
  have hunit : ∀ a : 𝟙_ (CouponSkeinCategory ℂ N x s) ⟶ 𝟙_ _, G.map a = 0 → a = 0 := by
    intro a ha
    obtain ⟨z, rfl⟩ := CouponSkeinCategory.exists_smul_id_unit x s (by omega) a
    rw [G.map_smul, G.map_id, smul_eq_zero] at ha
    rcases ha with rfl | h0
    · exact zero_smul _ _
    · refine absurd ?_ hne
      rw [← Functor.Monoidal.ε_η G, ← Category.comp_id (ε G), h0, Limits.comp_zero,
        Limits.zero_comp]
  have : IsIdempotentComplete D :=
    (CategoryTheory.Idempotents.isIdempotentComplete_iff_of_equivalence q).1 inferInstance
  obtain ⟨H, hB, hAdd, hLin, -, hFa, hP, -⟩ :=
    TensorCat.exists_lift_negligibleCompletion_of_forall G h hunit hker
      (sunNegligibleIdeal ℂ N x s) (fun f => mem_sunNegligibleIdeal_iff x s f)
  let H' : purifiedCouponSkein ℂ N x s ⥤ D := H
  let _ : H'.Braided := hB
  have : H'.Additive := hAdd
  have : H'.Linear ℂ := hLin
  have : H'.Faithful := hFa
  exact ⟨toPurified ℂ N x s ⋙ H', inferInstance, inferInstance, inferInstance, inferInstance,
    fun Y => hP ((toPurified ℂ N x s).obj Y)⟩

end Homfly.SUNSkeinCategory

end
