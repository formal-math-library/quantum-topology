/-
Vertical models of conformal nets compare the fusions over all standard forms at once.
-/
import Canon.Lemmas.VonNeumann.StandardForm.Uniqueness
import Canon.FieldTheoryResults.ConformalNets.Presentation

/-!
# Vertical fusions over different standard forms

A vertical fusion of sectors is formed over a standard form of the algebra between them.  Exactly
one unitary leads from one standard form to another, so a fusion over the one is a fusion over the
other.  A presentation of the 3-category of conformal nets compares its composites with all fusions,
and the comparisons can be chosen natural also between fusions over two standard forms.

## Main results

* `FieldTheoryResults.ConformalNets.isVerticalModel_iff`: the comparisons are natural over all standard forms
  at once.
-/

open CategoryTheory HigherCat Bicategory
open ConformalNet VonNeumannAlgebra StandardForm

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

section Change

variable {M N P : VonNeumannAlgCat.{0}} {S S' : StandardForm N.alg} {X : Bimodule M.alg N.alg}
  {Y : Bimodule N.alg P.alg}

/-- The standard form that is chosen for the algebra, the same for all `S`. -/
private def baseForm (S : StandardForm N.alg) : StandardForm N.alg :=
  Classical.choice ⟨S⟩

/-- The unitary to the chosen standard form. -/
private def baseUnitary (S : StandardForm N.alg) : S.space ≃ₗᵢ[ℂ] (baseForm S).space :=
  (S.exists_unitary (baseForm S)).choose

private theorem baseUnitary_rep (S : StandardForm N.alg) (x v) :
    baseUnitary S (S.rep x v) = (baseForm S).rep x (baseUnitary S v) :=
  (S.exists_unitary (baseForm S)).choose_spec.1 x v

private theorem baseUnitary_right (S : StandardForm N.alg) (y v) :
    baseUnitary S ((S.right y).unop v) = ((baseForm S).right y).unop (baseUnitary S v) :=
  (S.exists_unitary (baseForm S)).choose_spec.2.2.1 y v

private theorem baseUnitary_cone (S : StandardForm N.alg) (ξ) :
    ξ ∈ S.cone ↔ baseUnitary S ξ ∈ (baseForm S).cone :=
  (S.exists_unitary (baseForm S)).choose_spec.2.2.2 ξ

/-- A bounded vector over the chosen standard form as one over `S`. -/
private def ofBase (S : StandardForm N.alg) (ξ : (baseForm S).boundedVectors X) :
    S.boundedVectors X :=
  ⟨ξ.1 ∘L (baseUnitary S : S.space →L[ℂ] (baseForm S).space), mem_boundedVectors.2 fun y =>
    ContinuousLinearMap.ext fun v => by
      show ξ.1 (baseUnitary S ((S.right y).unop v)) = (X.right y).unop (ξ.1 (baseUnitary S v))
      rw [baseUnitary_right]
      exact DFunLike.congr_fun (mem_boundedVectors.1 ξ.2 y) (baseUnitary S v)⟩

private theorem innerN_ofBase (ξ ξ' : (baseForm S).boundedVectors X) :
    innerN (ofBase S ξ) (ofBase S ξ') = innerN ξ ξ' :=
  (baseForm S).rep_injective <| ContinuousLinearMap.ext fun v => ext_inner_left ℂ fun w => by
    obtain ⟨v, rfl⟩ := (baseUnitary S).surjective v
    obtain ⟨w, rfl⟩ := (baseUnitary S).surjective w
    rw [inner_rep_innerN, ← baseUnitary_rep, LinearIsometryEquiv.inner_map_map, inner_rep_innerN]
    rfl

/-- A fusion over `S` is one over the chosen standard form. -/
private def changeForm (R : RelativeTensorProduct S X Y) :
    RelativeTensorProduct (baseForm S) X Y where
  toBimodule := R.toBimodule
  tmul ξ η := R.tmul (ofBase S ξ) η
  inner_tmul ξ ξ' η η' := by rw [R.inner_tmul, innerN_ofBase]
  dense_span := by
    refine R.dense_span.mono (Submodule.span_mono ?_)
    rintro _ ⟨⟨ξ, η⟩, rfl⟩
    have hξ : ξ.1 ∘L ((baseUnitary S).symm : (baseForm S).space →L[ℂ] S.space) ∈
        (baseForm S).boundedVectors X := mem_boundedVectors.2 fun y =>
      ContinuousLinearMap.ext fun v => by
        obtain ⟨v, rfl⟩ := (baseUnitary S).surjective v
        show ξ.1 ((baseUnitary S).symm (((baseForm S).right y).unop (baseUnitary S v))) =
          (X.right y).unop (ξ.1 ((baseUnitary S).symm (baseUnitary S v)))
        rw [← baseUnitary_right, LinearIsometryEquiv.symm_apply_apply,
          LinearIsometryEquiv.symm_apply_apply]
        exact DFunLike.congr_fun (mem_boundedVectors.1 ξ.2 y) v
    exact ⟨(⟨_, hξ⟩, η), congrArg (R.tmul · η) (Subtype.ext (ContinuousLinearMap.ext fun v =>
      congrArg ξ.1 ((baseUnitary S).symm_apply_apply v)))⟩
  left_tmul x ξ ξ' η h := R.left_tmul x _ _ η <| ContinuousLinearMap.ext fun v =>
    DFunLike.congr_fun h (baseUnitary S v)
  tmul_right z ξ η := R.tmul_right z _ η

/-- The standard bimodule of the chosen form is that of `S`. -/
private theorem IsBimoduleUnitary.toBase {S : StandardForm N.alg} {Z : Bimodule N.alg N.alg}
    {U : S.space ≃ₗᵢ[ℂ] Z.space} (hU : IsBimoduleUnitary S.toBimodule Z U) :
    IsBimoduleUnitary (baseForm S).toBimodule Z ((baseUnitary S).symm.trans U) := by
  refine ⟨fun x ξ => ?_, fun y ξ => ?_⟩
  · obtain ⟨ξ, rfl⟩ := (baseUnitary S).surjective ξ
    show U ((baseUnitary S).symm ((baseForm S).rep x (baseUnitary S ξ))) =
      Z.left x (U ((baseUnitary S).symm (baseUnitary S ξ)))
    simp only [← baseUnitary_rep, LinearIsometryEquiv.symm_apply_apply]
    exact hU.1 x ξ
  · obtain ⟨ξ, rfl⟩ := (baseUnitary S).surjective ξ
    show U ((baseUnitary S).symm (((baseForm S).right y).unop (baseUnitary S ξ))) =
      (Z.right y).unop (U ((baseUnitary S).symm (baseUnitary S ξ)))
    simp only [← baseUnitary_right, LinearIsometryEquiv.symm_apply_apply]
    exact hU.2 y ξ

/-- The Connes fusion of two operators is one over the chosen standard form. -/
private theorem IsFusedOperator.toBase {X' : Bimodule M.alg N.alg} {Y' : Bimodule N.alg P.alg}
    {R : RelativeTensorProduct S X Y} {R' : RelativeTensorProduct S' X' Y'}
    {V : S.space ≃ₗᵢ[ℂ] S'.space} {f : X.space →L[ℂ] X'.space} {g : Y.space →L[ℂ] Y'.space}
    {T : R.toBimodule.space →L[ℂ] R'.toBimodule.space}
    (h : IsFusedOperator (NormalStarAlgHom.id _) R R' V f g T) :
    IsFusedOperator (NormalStarAlgHom.id _) (changeForm R) (changeForm R')
      (LinearIsometryEquiv.refl ℂ (baseForm S).space) f g T where
  bijective := h.bijective
  isCanonicalUnitary := ⟨fun _ _ => rfl, fun _ => Iff.rfl⟩
  first_linear := h.first_linear
  second_linear := h.second_linear
  map_tmul ξ ξ' η hξ := by
    have hV : V.trans (baseUnitary S') = baseUnitary S := by
      refine unitary_unique S (baseForm S) (fun x v => ?_) (fun ζ hζ => ?_) (baseUnitary_rep S)
        (baseUnitary_cone S)
      · exact (congrArg _ (h.isCanonicalUnitary.1 x v)).trans (baseUnitary_rep S' x _)
      · exact (baseUnitary_cone S' _).1 ((h.isCanonicalUnitary.2 ζ).1 hζ)
    refine h.map_tmul (ofBase S ξ) (ofBase S' ξ') η fun v => ?_
    exact (congrArg ξ'.1 (DFunLike.congr_fun hV v)).trans (hξ (baseUnitary S v))

/-- The top identity is one over the chosen standard form. -/
private theorem IsTopIdentity.toBase {S : StandardForm N.alg} {Z : Bimodule N.alg N.alg}
    {U : S.space ≃ₗᵢ[ℂ] Z.space} {R : RelativeTensorProduct S Z Y}
    {i : R.toBimodule.space →L[ℂ] Y.space} (h : IsTopIdentity U R i) :
    IsTopIdentity ((baseUnitary S).symm.trans U) (changeForm R) i where
  isBimoduleUnitary := IsBimoduleUnitary.toBase h.isBimoduleUnitary
  map_tmul ξ n η hξ := h.map_tmul (ofBase S ξ) n η fun v => (hξ (baseUnitary S v)).trans <| by
    show U ((baseUnitary S).symm ((baseForm S).rep n (baseUnitary S v))) = U (S.rep n v)
    rw [← baseUnitary_rep, LinearIsometryEquiv.symm_apply_apply]

/-- The bottom identity is one over the chosen standard form. -/
private theorem IsBottomIdentity.toBase {S : StandardForm N.alg} {Z : Bimodule N.alg N.alg}
    {U : S.space ≃ₗᵢ[ℂ] Z.space} {R : RelativeTensorProduct S X Z}
    {i : R.toBimodule.space →L[ℂ] X.space} (h : IsBottomIdentity U R i) :
    IsBottomIdentity ((baseUnitary S).symm.trans U) (changeForm R) i where
  isBimoduleUnitary := IsBimoduleUnitary.toBase h.isBimoduleUnitary
  map_tmul ξ v := (h.map_tmul (ofBase S ξ) ((baseUnitary S).symm v)).trans
    (congrArg ξ.1 ((baseUnitary S).apply_symm_apply v))

/-- The associator is one over the chosen standard forms. -/
private theorem IsVerticalAssociator.toBase {Q : VonNeumannAlgCat.{0}} {T : StandardForm P.alg}
    {Z : Bimodule P.alg Q.alg} {V : Bimodule M.alg P.alg} {V' : Bimodule N.alg Q.alg}
    {XY : RelativeTensorProduct S X Y} {u : XY.toBimodule.space ≃ₗᵢ[ℂ] V.space}
    {YZ : RelativeTensorProduct T Y Z} {w : YZ.toBimodule.space ≃ₗᵢ[ℂ] V'.space}
    {VZ : RelativeTensorProduct T V Z} {XV : RelativeTensorProduct S X V'}
    {a : VZ.toBimodule.space →L[ℂ] XV.toBimodule.space}
    (h : IsVerticalAssociator XY u YZ w VZ XV a) :
    IsVerticalAssociator (changeForm XY) u (changeForm YZ) w (changeForm VZ) (changeForm XV) a where
  first_isBimoduleUnitary := h.first_isBimoduleUnitary
  second_isBimoduleUnitary := h.second_isBimoduleUnitary
  map_tmul ξ η θ ζ hθ := h.map_tmul (ofBase S ξ) (ofBase T η) (ofBase T θ) ζ fun v =>
    hθ (baseUnitary T v)

end Change

/-- A vertical fusion over `S` is one over the chosen standard form. -/
private def VerticalFusion.toBase {A B : Net} {D E F : BicolouredNet A B}
    {S : StandardForm (E.alg BiInterval.standard).alg} {H : Sector D E} {K : Sector E F}
    {L : Sector D F} (v : VerticalFusion S H K L) : VerticalFusion (baseForm S) H K L :=
  ⟨changeForm v.product, v.iso, v.isBimoduleUnitary⟩

variable {W : NUpleSimplicialSpace.{0} 2} (hW : IsNFoldSegal W) {X Y : FiniteNet}
  (one : Defect X Y → W.Obj)
  (two : ∀ {D E : Defect X Y}, DefectSector D E → (W.homSpace (one D) (one E)).Obj)
  (three : ∀ {D E : Defect X Y} {H K : DefectSector D E}, Sector.Hom H.sector K.sector →
    ((W.homSpace (one D) (one E)).homSpace (two H) (two K)).Obj)

/-- **The fusions over all standard forms are compared at once.**  In a model of vertical fusion
there is an isomorphism from the composite of two sectors to each of their vertical fusions, over
any standard form of the algebra between them.  These can be chosen natural also for the Connes
fusions `ξ ⊠ η ↦ f ξ V⁻¹ ⊠ g η` of intertwiners that lead from a fusion over one standard form to
one over another, for the canonical unitary `V` between the two. -/
theorem isVerticalModel_iff :
    IsVerticalModel hW one two three ↔
      ∃ (c : ∀ {D E F : Defect X Y} {S : StandardForm (E.net.alg BiInterval.standard).alg}
          {H : DefectSector D E} {K : DefectSector E F} {L : DefectSector D F},
          VerticalFusion S H.sector K.sector L.sector →
            (twoFoldEdge hW (two H) ≫ twoFoldEdge hW (two K) ≅ twoFoldEdge hW (two L)))
        (u : ∀ {D : Defect X Y} {S : StandardForm (D.net.alg BiInterval.standard).alg}
          {H : DefectSector D D} (U : S.space ≃ₗᵢ[ℂ] H.sector.space),
          IsBimoduleUnitary S.toBimodule H.sector.toBimodule U →
            (𝟙 (twoFoldPt hW (one D)) ≅ twoFoldEdge hW (two H))),
        (∀ {D E F : Defect X Y} {S S' : StandardForm (E.net.alg BiInterval.standard).alg}
          {H H' : DefectSector D E} {K K' : DefectSector E F} {L L' : DefectSector D F}
          (v : VerticalFusion S H.sector K.sector L.sector)
          (v' : VerticalFusion S' H'.sector K'.sector L'.sector) (V : S.space ≃ₗᵢ[ℂ] S'.space)
          (f : Sector.Hom H.sector H'.sector) (g : Sector.Hom K.sector K'.sector)
          (h : Sector.Hom L.sector L'.sector),
          IsFusedOperator (NormalStarAlgHom.id _) v.product v'.product V f.toCLM g.toCLM
              ((v'.iso.symm.toContinuousLinearEquiv :
                  L'.sector.space →L[ℂ] v'.product.toBimodule.space) ∘L h.toCLM ∘L
                (v.iso.toContinuousLinearEquiv :
                  v.product.toBimodule.space →L[ℂ] L.sector.space)) →
            IsNaturalTwoFold hW (three f) (three g) (three h) (c v) (c v')) ∧
        (∀ {D E : Defect X Y} {S : StandardForm (D.net.alg BiInterval.standard).alg}
          {H : DefectSector D D} {K L : DefectSector D E} (U : S.space ≃ₗᵢ[ℂ] H.sector.space)
          (hU : IsBimoduleUnitary S.toBimodule H.sector.toBimodule U)
          (v : VerticalFusion S H.sector K.sector L.sector) (i : Sector.Hom L.sector K.sector),
          IsTopIdentity U v.product (i.toCLM ∘L
              (v.iso.toContinuousLinearEquiv : v.product.toBimodule.space →L[ℂ] L.sector.space)) →
            (u U hU).hom ▷ twoFoldEdge hW (two K) ≫ (c v).hom ≫ twoFoldFace hW (three i) =
              (λ_ (twoFoldEdge hW (two K))).hom) ∧
        (∀ {D E : Defect X Y} {S : StandardForm (E.net.alg BiInterval.standard).alg}
          {H L : DefectSector D E} {K : DefectSector E E} (U : S.space ≃ₗᵢ[ℂ] K.sector.space)
          (hU : IsBimoduleUnitary S.toBimodule K.sector.toBimodule U)
          (v : VerticalFusion S H.sector K.sector L.sector) (i : Sector.Hom L.sector H.sector),
          IsBottomIdentity U v.product (i.toCLM ∘L
              (v.iso.toContinuousLinearEquiv : v.product.toBimodule.space →L[ℂ] L.sector.space)) →
            twoFoldEdge hW (two H) ◁ (u U hU).hom ≫ (c v).hom ≫ twoFoldFace hW (three i) =
              (ρ_ (twoFoldEdge hW (two H))).hom) ∧
        ∀ {D E F G : Defect X Y} {S : StandardForm (E.net.alg BiInterval.standard).alg}
          {S' : StandardForm (F.net.alg BiInterval.standard).alg}
          {H : DefectSector D E} {K : DefectSector E F} {M : DefectSector F G}
          {HK : DefectSector D F} {KM : DefectSector E G} {P Q : DefectSector D G}
          (v₁ : VerticalFusion S H.sector K.sector HK.sector)
          (v₂ : VerticalFusion S' HK.sector M.sector P.sector)
          (v₃ : VerticalFusion S' K.sector M.sector KM.sector)
          (v₄ : VerticalFusion S H.sector KM.sector Q.sector) (i : Sector.Hom P.sector Q.sector),
          IsVerticalAssociator v₁.product v₁.iso v₃.product v₃.iso v₂.product v₄.product
              ((v₄.iso.symm.toContinuousLinearEquiv :
                  Q.sector.space →L[ℂ] v₄.product.toBimodule.space) ∘L i.toCLM ∘L
                (v₂.iso.toContinuousLinearEquiv :
                  v₂.product.toBimodule.space →L[ℂ] P.sector.space)) →
            (α_ (twoFoldEdge hW (two H)) (twoFoldEdge hW (two K)) (twoFoldEdge hW (two M))).hom ≫
                twoFoldEdge hW (two H) ◁ (c v₃).hom ≫ (c v₄).hom =
              (c v₁).hom ▷ twoFoldEdge hW (two M) ≫ (c v₂).hom ≫ twoFoldFace hW (three i) := by
  constructor
  · rintro ⟨c, u, h₁, h₂, h₃, h₄⟩
    exact ⟨fun v => c v.toBase, fun U hU => u _ (IsBimoduleUnitary.toBase hU),
      fun v v' V f g h hv => h₁ v.toBase v'.toBase f g h hv.toBase,
      fun U hU v i hi => h₂ _ (IsBimoduleUnitary.toBase hU) v.toBase i hi.toBase,
      fun U hU v i hi => h₃ _ (IsBimoduleUnitary.toBase hU) v.toBase i hi.toBase,
      fun v₁ v₂ v₃ v₄ i hi => h₄ v₁.toBase v₂.toBase v₃.toBase v₄.toBase i hi.toBase⟩
  · rintro ⟨c, u, h₁, h₂, h₃, h₄⟩
    exact ⟨c, u, fun v v' f g h hv => h₁ v v' _ f g h hv, h₂, h₃, h₄⟩

end FieldTheoryResults.ConformalNets
