/-
The normalised modified trace of a factorizable category.
-/
import Canon.DGGPR.Proofs.NeckAlgebra
import Canon.DGGPR.Proofs.ScalarsAndTrace

/-!
# The normalised trace

The modified trace of a factorizable unimodular category is normalised by its value on the loop
coloured by the integral `Λ` round the projective cover of the unit. For the value `δ` there the
loop round every projective object is cut with the coefficient `δ`, so for `δ = Δ₊ Δ₋ = D²`
separating and non-separating spheres are cut with one coefficient.

## Main results

* `DGGPR.trace_loop_cover_eq`: the value at the cover is the scalar of the cutting property.
* `DGGPR.exists_normalisedTrace`: exactly one modified trace has a given nonzero value there.
* `DGGPR.cutting_of_normalised`, `DGGPR.neckCutting_of_normalised`: cutting for such a trace.
-/

open CategoryTheory MonoidalCategory Limits TensorCat
open Canon Canon.SlicedTangle Canon.RibbonCategory Lyubashenko Lyubashenko.Bichrome
open Lyubashenko.Contraction

noncomputable section

universe v

namespace DGGPR

attribute [local instance 1100] RightRigidCategory.rightDual LeftRigidCategory.leftDual

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] (hC : TensorCat.IsFiniteTensorCategory k C)
  (h1 : Simple (𝟙_ C)) {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ) (hu : IsDistinguishedInvertible (𝟙_ C))
  {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} (hF : IsDualCoend (𝟭 C) F i) {w : F ⊗ F ⟶ 𝟙_ C}
  (hw : IsLeftCoendPairing F i w) (hnd : IsNondegeneratePairing w) {m : F ⊗ F ⟶ F}
  (hm : IsDualCoendMul (𝟭 C) hF m) {ε : F ⟶ 𝟙_ C} (hε : IsCoendCounit (𝟭 C) F i ε)
  {Λ : 𝟙_ C ⟶ F} (hΛ0 : Λ ≠ 0) (hΛ : IsTwoSidedIntegral m ε Λ)

include hC h1 hu in
/-- For a nonzero trace the value at the cover of the unit of the loop coloured by `Λ` is the
scalar of the cutting property. -/
theorem trace_loop_cover_eq {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k}
    (ht : ModifiedTrace.IsRightTrace θ (isProjective C) t) (ht0 : t ≠ 0) {ζ : k}
    (hcut : ∀ (P : (isProjective C).FullSubcategory) (L : P.obj ⟶ P.obj),
      i P.obj ≫ (λ_ F).inv ≫ Λ ▷ F ≫ w = L ▷ (ᘁP.obj : C) ≫ ε_ (ᘁP.obj : C) P.obj →
      ∀ {A : Type v} [Fintype A] [DecidableEq A] (x : Module.Basis A k (𝟙_ C ⟶ P.obj))
        (y : A → (P.obj ⟶ 𝟙_ C)), (∀ a b, t P (y a ≫ x b) = if a = b then 1 else 0) →
        L = ζ • ∑ a, y a ≫ x a)
    (P : C) (p : P ⟶ 𝟙_ C) (hp : IsUniversalProjectiveCover p) (L : P ⟶ P)
    (hL : i P ≫ (λ_ F).inv ≫ Λ ▷ F ≫ w = L ▷ (ᘁP : C) ≫ ε_ (ᘁP : C) P) :
    t ⟨P, hp.projective⟩ L = ζ := by
  obtain ⟨n, x, y, hxy⟩ := exists_dualFamily hC h1 hu ht ht0 ⟨P, hp.projective⟩
  have := Lyubashenko.isTensor hC h1
  have := hC.2
  obtain ⟨a, ha⟩ := hC.2.abelian
  subst ha
  have := isFiniteTensorCategory_of_isTensor k C
  have : FiniteDimensional k (𝟙_ C ⟶ 𝟙_ C) :=
    IsFiniteAbelian.finiteDimensional_hom (k := k) _ _
  obtain ⟨P₁, p₁, hp₁, s, hs, hsoc, -⟩ := hu
  have : FiniteDimensional k (P ⟶ P) := IsFiniteAbelian.finiteDimensional_hom (k := k) _ _
  obtain ⟨e, -⟩ := hp.nonempty_iso k hp₁
  have hn : n = 1 := by
    have hs0 : s ≠ 0 := fun h => Simple.not_isZero (𝟙_ C) (by
      rw [h] at hs
      exact IsZero.of_mono_zero _ P₁)
    have h : Module.finrank k (𝟙_ C ⟶ P₁) = 1 := finrank_eq_one s hs0 fun b => by
      obtain ⟨c, hc⟩ := exists_eq_smul_socle k hsoc b
      exact ⟨c, hc.symm⟩
    rw [← h, ← (Linear.homCongr k (Iso.refl (𝟙_ C)) e).finrank_eq,
      Module.finrank_eq_card_basis x, Fintype.card_fin]
  rw [hcut ⟨P, hp.projective⟩ L hL (x.reindex Equiv.ulift.symm) (fun a => y a.down) fun a b => by
    rw [Module.Basis.reindex_apply, Equiv.symm_symm, hxy]
    exact if_congr Equiv.ulift.apply_eq_iff_eq rfl rfl, map_smul, map_sum]
  subst hn
  simp [hxy]

include hC h1 hθ hu hF hw hnd hm hε hΛ0 hΛ in
/-- **The normalised trace.** For `δ ≠ 0` exactly one modified trace on the projective objects
takes the value `δ` on the loop coloured by `Λ` round the cover of the unit. -/
theorem exists_normalisedTrace {δ : k} (hδ : δ ≠ 0) :
    ∃! t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k,
      ModifiedTrace.IsRightTrace θ (isProjective C) t ∧
      ∀ (P : C) (p : P ⟶ 𝟙_ C) (hp : IsUniversalProjectiveCover p) (L : P ⟶ P),
        i P ≫ (λ_ F).inv ≫ Λ ▷ F ≫ w = L ▷ (ᘁP : C) ≫ ε_ (ᘁP : C) P →
        t ⟨P, hp.projective⟩ L = δ := by
  obtain ⟨t, ht0, ht, huniq⟩ := exists_projectiveTrace hC h1 hθ hu
  obtain ⟨ζ, hζ, hcut⟩ := exists_cutting hC h1 hu ht ht0 hF hw hnd hm hε hΛ0 hΛ
  have hval := trace_loop_cover_eq hC h1 hu ht ht0 (fun P L hL => hcut P L hL)
  refine ⟨(δ / ζ) • t, ⟨⟨ht.1, ht.2.1, fun V W f g => ?_, fun V W h f => ?_⟩,
    fun P p hp L hL => ?_⟩, fun t' ⟨ht', hN⟩ => ?_⟩
  · simp [ht.2.2.1 V W f g]
  · simp [ht.2.2.2 V W h f]
  · simp [hval P p hp L hL, hζ]
  · obtain ⟨P₁, p₁, hp₁, -⟩ := hu
    obtain ⟨L, hL⟩ := exists_loop (i := i) ((λ_ F).inv ≫ Λ ▷ F ≫ w) P₁
    have h0 : t' ≠ 0 := fun h => hδ (by rw [← hN P₁ p₁ hp₁ L hL, h]; simp)
    obtain ⟨c, -, rfl⟩ := huniq t' ht' h0
    have hc := hN P₁ p₁ hp₁ L hL
    simp only [Pi.smul_apply, LinearMap.smul_apply, smul_eq_mul, hval P₁ p₁ hp₁ L hL] at hc
    rw [← hc, mul_div_assoc, div_self hζ, mul_one]

variable {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k}
  (ht : ModifiedTrace.IsRightTrace θ (isProjective C) t) {δ : k} (hδ : δ ≠ 0)
  (hN : ∀ (P : C) (p : P ⟶ 𝟙_ C) (hp : IsUniversalProjectiveCover p) (L : P ⟶ P),
    i P ≫ (λ_ F).inv ≫ Λ ▷ F ≫ w = L ▷ (ᘁP : C) ≫ ε_ (ᘁP : C) P →
    t ⟨P, hp.projective⟩ L = δ)

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C] in
include hu hδ hN in
/-- A normalised trace is not zero. -/
theorem normalised_ne_zero : t ≠ 0 := by
  obtain ⟨P₁, p₁, hp₁, -⟩ := hu
  obtain ⟨L, hL⟩ := exists_loop (i := i) ((λ_ F).inv ≫ Λ ▷ F ≫ w) P₁
  exact fun h => hδ (by rw [← hN P₁ p₁ hp₁ L hL, h]; simp)

include hC h1 hu ht hF hw hnd hm hε hΛ0 hΛ hδ hN in
/-- **Cutting for the normalised trace.** The loop round every projective object is `δ` times the
sum over dual families. -/
theorem cutting_of_normalised (P : (isProjective C).FullSubcategory) (L : P.obj ⟶ P.obj)
    (hL : i P.obj ≫ (λ_ F).inv ≫ Λ ▷ F ≫ w = L ▷ (ᘁP.obj : C) ≫ ε_ (ᘁP.obj : C) P.obj)
    {A : Type v} [Fintype A] [DecidableEq A] (x : Module.Basis A k (𝟙_ C ⟶ P.obj))
    (y : A → (P.obj ⟶ 𝟙_ C)) (hy : ∀ a b, t P (y a ≫ x b) = if a = b then 1 else 0) :
    L = δ • ∑ a, y a ≫ x a := by
  have ht0 := normalised_ne_zero hu hδ hN
  obtain ⟨ζ, -, hcut⟩ := exists_cutting hC h1 hu ht ht0 hF hw hnd hm hε hΛ0 hΛ
  obtain ⟨P₁, p₁, hp₁, h⟩ := id hu
  obtain ⟨L₁, hL₁⟩ := exists_loop (i := i) ((λ_ F).inv ≫ Λ ▷ F ≫ w) P₁
  have h' := trace_loop_cover_eq hC h1 hu ht ht0 (fun P L hL => hcut P L hL) P₁ p₁ hp₁ L₁ hL₁
  rw [hN P₁ p₁ hp₁ L₁ hL₁] at h'
  rw [h']
  exact hcut P L hL x y hy

include hC h1 hu ht hF hw hnd hm hε hΛ0 hΛ hδ hN in
/-- For a normalised trace the form `ω(Λ ⊗ -)` at the cover `p` of the unit is `δ` times the
evaluation of `p ≫ η` for a morphism `η` out of the unit, and the trace of `p ≫ η` is one. -/
theorem exists_section_of_normalised (P : C) (p : P ⟶ 𝟙_ C)
    (hp : IsUniversalProjectiveCover p) : ∃ η : 𝟙_ C ⟶ P,
      (λ_ _).inv ≫ (Λ ⊗ₘ i P) ≫ w = δ • (((p ≫ η) ▷ (ᘁP : C)) ≫ ε_ (ᘁP : C) P) ∧
        t ⟨P, hp.projective⟩ (p ≫ η) = 1 := by
  obtain ⟨n, x, y, hxy⟩ := exists_dualFamily hC h1 hu ht (normalised_ne_zero hu hδ hN)
    ⟨P, hp.projective⟩
  obtain ⟨L, hL⟩ := exists_loop (i := i) ((λ_ F).inv ≫ Λ ▷ F ≫ w) P
  have hcut := cutting_of_normalised hC h1 hu hF hw hnd hm hε hΛ0 hΛ ht hδ hN ⟨P, hp.projective⟩ L
    hL (x.reindex Equiv.ulift.symm) (fun a => y a.down) fun a b => by
      rw [Module.Basis.reindex_apply, Equiv.symm_symm, hxy]
      exact if_congr Equiv.ulift.apply_eq_iff_eq rfl rfl
  have := Lyubashenko.isTensor hC h1
  have := hC.2
  obtain ⟨a, ha⟩ := hC.2.abelian
  subst ha
  have := isFiniteTensorCategory_of_isTensor k C
  choose c hc using fun j => hom_cover_eq_smul k hp (y j)
  refine ⟨∑ j : ULift (Fin n), c j.down • x j.down, ?_, ?_⟩
  · have e : L = δ • (p ≫ ∑ j : ULift (Fin n), c j.down • x j.down) := by
      rw [hcut, Preadditive.comp_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [hc j.down, Linear.comp_smul, Linear.smul_comp]
    rw [← Linear.smul_comp, ← MonoidalLinear.smul_whiskerRight, ← e, ← hL,
      MonoidalCategory.tensorHom_def', Category.assoc, ← leftUnitor_inv_naturality_assoc]
  · have hval := hN P p hp L hL
    rw [hcut, map_smul, smul_eq_mul, mul_eq_left₀ hδ] at hval
    rw [← hval, Preadditive.comp_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [hc j.down, Linear.comp_smul, Linear.smul_comp]

variable {γ : F ⟶ F} (hγ : IsDualCoendAntipode (𝟭 C) F i γ) (hΛγ : Λ ≫ γ = Λ)

include hC h1 hu ht hF hw hnd hm hε hγ hΛ0 hΛ hΛγ hδ hN in
/-- **Neck cutting for the normalised trace.** A red circle round a blue bundle with a projective
line is `δ` times the sum over dual families of the two coupons on the bundle. -/
theorem neckCutting_of_normalised :
    letI := toOtherRibbonCategory θ hθ
    ∀ {red : C → Prop} (o : Bool) {c : C}, red c →
      ∀ {s r : List (TangleEnd C)}, (∀ a ∈ s, ¬ red a.1) → ∀ hs : isProjective C (lineObj s),
      ∀ {A : Type v} [Fintype A] [DecidableEq A] (x : Module.Basis A k (𝟙_ C ⟶ lineObj s))
        (y : A → (lineObj s ⟶ 𝟙_ C)),
      (∀ a b, t ⟨lineObj s, hs⟩ (y a ≫ x b) = if a = b then 1 else 0) →
      ∀ {b a : List (Sl C)}, IsPath [] b (s ++ r) → IsPath (s ++ r) a [] →
      IsSeparated red b → IsSeparated red a →
      ∀ {z : TangleEnd C}, z ∈ (nf red b).ends ++ (nf red a).ends → isProjective C z.1 →
        value (toRightCoendLeg i) Λ red (fun P f => t P f)
            (b ++ ((circleWord o s c).map (Slice.whisker · [] r) ++ a)) =
          δ * ∑ n, value (toRightCoendLeg i) Λ red (fun P f => t P f)
            (b ++ (⟨[], .coupon (s := s) (t := []) (y n), r⟩ ::
              ⟨[], .coupon (s := []) (t := s) (x n), r⟩ :: a)) :=
  value_circle_of_cutting hθ ht hw hε hγ hΛγ fun P L hL =>
    cutting_of_normalised hC h1 hu hF hw hnd hm hε hΛ0 hΛ ht hδ hN P L hL

end DGGPR
