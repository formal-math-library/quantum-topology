import Canon.Lemmas.ClassicalLanglands.BunUnipotent.ChartDegree
import Canon.Lemmas.LanglandsStatement.LocalSystems.DeRham.TwoChartDuality

/-!
# Lines without sections on two charts

If the line of a character of a torus torsor has no sections, the difference map of its transition
on two affine charts is injective.

## Main results

* `ClassicalLanglands.CurveBridge.ker_lineDifference_eq_bot`
* `BunUnipotent.TwoCharts.ker_lineDifference_eq_bot`
-/

noncomputable section

universe u

open CategoryTheory CartesianMonoidalCategory AlgebraicGeometry BunUnipotent
open AlgebraicGeometry.SplitTorus ClassicalLanglands.CurveBridge

namespace AlgebraicGeometry.Scheme.Modules

/-- Multiples of a trivialising section vanish only if the factor does. -/
theorem IsTrivializingSection.eq_zero_of_smul_eq_zero {X : Scheme.{u}} {L : X.Modules}
    {U : X.Opens} {e : Γ(L, U)} (he : L.IsTrivializingSection e) {a : Γ(X, U)} (h : a • e = 0) :
    a = 0 := by
  refine (he U le_rfl).1 (?_ : a • L.presheaf.map _ e = (0 : Γ(X, U)) • L.presheaf.map _ e)
  rw [show L.presheaf.map _ e = e from sectionRes_self L e, h, zero_smul]

end AlgebraicGeometry.Scheme.Modules

namespace ClassicalLanglands.CurveBridge

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) {L : X.Modules}
  {U₀ U₁ : X.Opens} {e₀ : Γ(L, U₀)} {e₁ : Γ(L, U₁)} {t : Γ(X, U₀ ⊓ U₁)}

/-- **Lines without sections** have injective difference maps. -/
theorem ker_lineDifference_eq_bot (hcov : U₀ ⊔ U₁ = ⊤) (he₀ : L.IsTrivializingSection e₀)
    (he₁ : L.IsTrivializingSection e₁)
    (ht : L.presheaf.map (homOfLE inf_le_right).op e₁ =
      t • L.presheaf.map (homOfLE inf_le_left).op e₀) (hL : ∀ s : Γ(L, ⊤), s = 0) :
    LinearMap.ker (lineDifference (R₀ := chartAlg f U₀) (R₁ := chartAlg f U₁)
      (R := chartAlg f (U₀ ⊓ U₁)) (chartAlgRes f inf_le_left) (chartAlgRes f inf_le_right) t) =
        ⊥ := by
  refine LinearMap.ker_eq_bot'.2 fun ⟨(a : Γ(X, U₀)), (b : Γ(X, U₁))⟩ h => ?_
  have h' : X.presheaf.map (homOfLE (inf_le_left : U₀ ⊓ U₁ ≤ U₀)).op a =
      t * X.presheaf.map (homOfLE (inf_le_right : U₀ ⊓ U₁ ≤ U₁)).op b :=
    sub_eq_zero.1 ((sub_eq_add_neg _ _).trans h)
  obtain ⟨s, h₀, h₁⟩ := Scheme.Modules.exists_glue_of_cover L
    (fun y => (show y ∈ U₀ ⊔ U₁ from hcov ▸ trivial)) (a • e₀) (b • e₁) (by
      refine (L.map_smul (homOfLE inf_le_left) a e₀).trans
        (Eq.trans ?_ (L.map_smul (homOfLE inf_le_right) b e₁).symm)
      rw [h', ht, smul_smul, mul_comm])
  rw [hL s, map_zero] at h₀ h₁
  exact Prod.ext (he₀.eq_zero_of_smul_eq_zero h₀.symm) (he₁.eq_zero_of_smul_eq_zero h₁.symm)

end ClassicalLanglands.CurveBridge

namespace BunUnipotent.TwoCharts

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M]
  {C : Over (Spec (CommRingCat.of k))} {F : SchemeTorsor (scheme k M) C} {U₀ U₁ : C.left.Opens}
  (h₀ : IsAffineOpen U₀) (h₁ : IsAffineOpen U₁) (h₀₁ : IsAffineOpen (U₀ ⊓ U₁))
  (hcov : U₀ ⊔ U₁ = ⊤)
  (c : TwoCharts M C F (chartAlg C.hom U₀) (chartAlg C.hom U₁) (chartAlg C.hom (U₀ ⊓ U₁))
    (chartAlgRes C.hom inf_le_left) (chartAlgRes C.hom inf_le_right))
  (hc₀ : c.chart₀ = chartι h₀) (hc₁ : c.chart₁ = chartι h₁)

include h₀₁ hcov hc₀ hc₁ in
/-- **Characters without sections** have injective difference maps. -/
theorem ker_lineDifference_eq_bot {χ : M}
    (hχ : ∀ s : Γ(F.associatedBundle (FDComod.character k χ), ⊤), s = 0) :
    LinearMap.ker (lineDifference (chartAlgRes C.hom (inf_le_left : U₀ ⊓ U₁ ≤ U₀))
      (chartAlgRes C.hom (inf_le_right : U₀ ⊓ U₁ ≤ U₁)) (c.point (Multiplicative.ofAdd χ))) =
        ⊥ := by
  have hσ₀ : (openToChart h₀ ≫ c.sect₀) ≫ F.proj = openι U₀ :=
    (Category.assoc _ _ _).trans ((congrArg (openToChart h₀ ≫ ·)
      (c.sect₀_proj.trans hc₀)).trans (openToChart_chartι h₀))
  have hσ₁ : (openToChart h₁ ≫ c.sect₁) ≫ F.proj = openι U₁ :=
    (Category.assoc _ _ _).trans ((congrArg (openToChart h₁ ≫ ·)
      (c.sect₁_proj.trans hc₁)).trans (openToChart_chartι h₁))
  obtain ⟨e₀, e₁, he₀, he₁, ht⟩ := exists_characterFrames F _ _ hσ₀ hσ₁
    (openToChart h₀₁ ≫ charPoint c.point) (by
      have h := openToChart h₀₁ ≫= c.transition
      exact (openToChart_chartRes_assoc h₁ h₀₁ inf_le_right c.sect₁).symm.trans (h.trans
        ((comp_lift_assoc _ _ _ _).trans (congrArg (fun z ↦ lift z _ ≫ F.act)
          (openToChart_chartRes_assoc h₀ h₀₁ inf_le_left c.sect₀))))) χ
  rw [charFun_openToChart h₀₁] at ht
  exact ClassicalLanglands.CurveBridge.ker_lineDifference_eq_bot C.hom hcov he₀ he₁ ht hχ

end BunUnipotent.TwoCharts

end
