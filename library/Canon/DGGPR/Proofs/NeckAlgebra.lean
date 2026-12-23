import Canon.DGGPR.Proofs.CuttingAlgebra
import Canon.Lyubashenko.Proofs.Bichrome.CircleCoupon

/-!
# Cutting a neck in a word

A bundle of blue strands whose line is projective, encircled by a red circle, is replaced by the
pairs of coupons of dual families, and the value is multiplied by one scalar `ζ ≠ 0`.

## Main results

* `DGGPR.value_circle_of_cutting`: the same for a given scalar with the cutting property.
* `DGGPR.exists_neckCutting`: neck cutting in a word with red and blue colours.
-/

open CategoryTheory MonoidalCategory Limits TensorCat
open Canon Canon.SlicedTangle Canon.RibbonCategory Lyubashenko Lyubashenko.Bichrome
open Lyubashenko.Contraction

noncomputable section

universe w v u

namespace DGGPR

attribute [local instance 1100] RightRigidCategory.rightDual LeftRigidCategory.leftDual

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] (hC : TensorCat.IsFiniteTensorCategory k C)
  (h1 : Simple (𝟙_ C)) {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ) (hu : IsDistinguishedInvertible (𝟙_ C))
  {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k}
  (ht : ModifiedTrace.IsRightTrace θ (isProjective C) t) (ht0 : t ≠ 0)
  {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} (hF : IsDualCoend (𝟭 C) F i) {w : F ⊗ F ⟶ 𝟙_ C}
  (hw : IsLeftCoendPairing F i w) (hnd : IsNondegeneratePairing w) {m : F ⊗ F ⟶ F}
  (hm : IsDualCoendMul (𝟭 C) hF m) {ε : F ⟶ 𝟙_ C} (hε : IsCoendCounit (𝟭 C) F i ε)
  {γ : F ⟶ F} (hγ : IsDualCoendAntipode (𝟭 C) F i γ)
  {Λ : 𝟙_ C ⟶ F} (hΛ0 : Λ ≠ 0) (hΛ : IsTwoSidedIntegral m ε Λ) (hΛγ : Λ ≫ γ = Λ)

omit [IsAlgClosed k] in
include hw hε hγ hΛγ ht in
/-- A red circle round a blue bundle with a projective line is, inside every word with a blue
colour of a projective object, `ζ` times the sum over dual families of the two coupons on the
bundle, for every scalar `ζ` with the cutting property of the loop coloured by `Λ`. -/
theorem value_circle_of_cutting {ζ : k}
    (hcut : ∀ (P : (isProjective C).FullSubcategory) (L : P.obj ⟶ P.obj),
      i P.obj ≫ (λ_ F).inv ≫ Λ ▷ F ≫ w = L ▷ (ᘁP.obj : C) ≫ ε_ (ᘁP.obj : C) P.obj →
      ∀ {A : Type v} [Fintype A] [DecidableEq A] (x : Module.Basis A k (𝟙_ C ⟶ P.obj))
        (y : A → (P.obj ⟶ 𝟙_ C)), (∀ a b, t P (y a ≫ x b) = if a = b then 1 else 0) →
        L = ζ • ∑ a, y a ≫ x a) :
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
          ζ * ∑ n, value (toRightCoendLeg i) Λ red (fun P f => t P f)
            (b ++ (⟨[], .coupon (s := s) (t := []) (y n), r⟩ ::
              ⟨[], .coupon (s := []) (t := s) (x n), r⟩ :: a)) := by
  let _ := toOtherRibbonCategory θ hθ
  intro red o c hc s r hsb hs A _ _ x y hxy b a hb ha sb sa z hz hzI
  have he : ∀ X : C, i X ≫ ε = ε_ (ᘁX : C) X := fun X => by simpa using hε.2 X
  obtain ⟨L, hL⟩ := exists_loop (i := i) ((λ_ F).inv ≫ Λ ▷ F ≫ w) (lineObj s)
  obtain ⟨Φ, hΦ, hΦα⟩ := exists_circleForm hθ hw hγ he hΛγ hL o
  have hj : IsRightDualCoend F (toRightCoendLeg i) := isRightDualCoend_toRightCoendLeg hw.1
  have hΦ' : ∀ U : C, lineObj s ◁ ((twist U).hom ▷ (Uᘁ : C) ≫ (β_ U (Uᘁ : C)).hom ≫
      toRightCoendLeg i U) ≫ Φ = (α_ (lineObj s) U (Uᘁ : C)).inv ≫
        (overUnder (lineObj s) U o ≫ overUnder U (lineObj s) o) ▷ (Uᘁ : C) ≫
        (α_ (lineObj s) U (Uᘁ : C)).hom ≫ lineObj s ◁ pivotalEvaluation U ≫
          (ρ_ (lineObj s)).hom := fun U => by
    rw [hΦ U]
    cases o <;> rfl
  rw [value_circle ht.2.1 t hj ht.2.2.1 o hc hsb hΦ' hΦα hb ha sb sa hz hzI]
  obtain ⟨φ, hφ⟩ := exists_linearMap_value_coupon (j := toRightCoendLeg i) (α := Λ) (red := red) t
    (l := []) (s := s) (u := s) (r := r) hb ha sb sa
  rw [hφ, hcut ⟨lineObj s, hs⟩ L hL x y hxy, map_smul, map_sum, smul_eq_mul]
  refine congrArg (ζ * ·) (Finset.sum_congr rfl fun n _ => ?_)
  rw [← hφ]
  exact value_coupon_comp ht.2.1 t hj ht.2.2.1 (l := [])
    (fun a ha => (List.mem_append.1 ha).elim (hsb a) (hsb a)) (y n) (x n) hb ha sb sa hz hzI

include hC h1 hu ht ht0 hw hnd hm hε hγ hΛ0 hΛ hΛγ in
/-- **Neck cutting.** There is one scalar `ζ ≠ 0` such that a red circle round a blue bundle `s`
with a projective line gives, inside every word with a blue colour of a projective object, `ζ`
times the sum over dual families `x`, `y` of the two coupons `y a` and `x a` on the bundle. -/
theorem exists_neckCutting :
    letI := toOtherRibbonCategory θ hθ
    ∃ ζ : k, ζ ≠ 0 ∧ ∀ {red : C → Prop} (o : Bool) {c : C}, red c →
      ∀ {s r : List (TangleEnd C)}, (∀ a ∈ s, ¬ red a.1) → ∀ hs : isProjective C (lineObj s),
      ∀ {A : Type v} [Fintype A] [DecidableEq A] (x : Module.Basis A k (𝟙_ C ⟶ lineObj s))
        (y : A → (lineObj s ⟶ 𝟙_ C)),
      (∀ a b, t ⟨lineObj s, hs⟩ (y a ≫ x b) = if a = b then 1 else 0) →
      ∀ {b a : List (Sl C)}, IsPath [] b (s ++ r) → IsPath (s ++ r) a [] →
      IsSeparated red b → IsSeparated red a →
      ∀ {z : TangleEnd C}, z ∈ (nf red b).ends ++ (nf red a).ends → isProjective C z.1 →
        value (toRightCoendLeg i) Λ red (fun P f => t P f)
            (b ++ ((circleWord o s c).map (Slice.whisker · [] r) ++ a)) =
          ζ * ∑ n, value (toRightCoendLeg i) Λ red (fun P f => t P f)
            (b ++ (⟨[], .coupon (s := s) (t := []) (y n), r⟩ ::
              ⟨[], .coupon (s := []) (t := s) (x n), r⟩ :: a)) := by
  let _ := toOtherRibbonCategory θ hθ
  obtain ⟨ζ, hζ, hcut⟩ := exists_cutting hC h1 hu ht ht0 hF hw hnd hm hε hΛ0 hΛ
  exact ⟨ζ, hζ, value_circle_of_cutting hθ ht hw hε hγ hΛγ hcut⟩

end DGGPR
