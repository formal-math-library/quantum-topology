/-
The identity passes at vacuum sectors.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.IdentityNaturality.LeftPassIso
import Canon.Lemmas.FieldTheoryResults.ConformalNets.IdentityNaturality.RightPassIso
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.VerticalCoherence
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.WhiskerComposite

/-!
# The identity passes at vacuum sectors

At the vacuum sector of a defect either identity pass, followed by the lower unitor, is the
expansion of the fused vacuum sectors followed by the upper unitor: the expanded twists are
defined so that this holds.

## Main results

* `FieldTheoryResults.ConformalNets.IsConnesFusionMap.apply_id`: values over the identity of the middle.
* `FieldTheoryResults.ConformalNets.IsExpandedTwist.left_rep`: the expanded twist respects the upper side.
* `FieldTheoryResults.ConformalNets.IsRightExpandedTwist.left_rep`: so does the right one.
* `FieldTheoryResults.ConformalNets.IsLeftPassIso.comp_bottomUnit`,
  `FieldTheoryResults.ConformalNets.IsRightPassIso.comp_bottomUnit`: the passes at vacuum sectors.
-/

open CategoryTheory VonNeumannAlgebra VonNeumannAlgebra.StandardForm ConformalNet
  ConformalNet.BiInterval

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

/-- A value of Connes fusion over the identity of the middle algebra, on elementary vectors. -/
theorem IsConnesFusionMap.apply_id {M M' N P P' : VonNeumannAlgCat.{0}}
    {S : StandardForm N.alg} {X : Bimodule M.alg N.alg} {Y : Bimodule N.alg P.alg}
    {X' : Bimodule M'.alg N.alg} {Y' : Bimodule N.alg P'.alg} {L L' : Type}
    [NormedAddCommGroup L] [InnerProductSpace ℂ L] [NormedAddCommGroup L']
    [InnerProductSpace ℂ L'] {σ : NormalStarAlgHom N.alg N.alg} (hσ : ∀ n, σ n = n)
    {R : RelativeTensorProduct S X Y} {i : R.toBimodule.space ≃ₗᵢ[ℂ] L}
    {R' : RelativeTensorProduct S X' Y'} {i' : R'.toBimodule.space ≃ₗᵢ[ℂ] L'}
    {f : X.space →L[ℂ] X'.space} {g : Y.space →L[ℂ] Y'.space} {T : L →L[ℂ] L'}
    (h : IsConnesFusionMap σ R i R' i' f g T) (ξ : S.boundedVectors X)
    (ξ' : S.boundedVectors X') (η : Y.space) (hξ : ∀ v, ξ'.1 v = f (ξ.1 v)) :
    T (i (R.tmul ξ η)) = i' (R'.tmul ξ' (g η)) := by
  obtain ⟨W, hT⟩ := h
  obtain rfl : σ = NormalStarAlgHom.id N.alg := NormalStarAlgHom.ext hσ
  obtain rfl := hT.isCanonicalUnitary.unique Function.bijective_id (isCanonicalUnitary_id S)
  exact (LinearIsometryEquiv.symm_apply_eq _).1 (hT.map_tmul ξ ξ' η hξ)

section Left

variable {O : Operations} {A B : FiniteNet} {D E : Defect A B} {c d : ℝ → ℝ}
  {hc : IsGapCollapse c}
  {U₀ : (O.middle A).space ≃ₗᵢ[ℂ] (O.vacuum (Defect.identity A)).sector.space}

/-- An expanded twist respects the upper side. -/
theorem IsExpandedTwist.left_rep (hd : IsGapCollapse d) (hid : ∀ y, -(2 / 3) ≤ y → c y = y)
    (hid' : ∀ y, -(2 / 3) ≤ y → d y = y) (hU₀ : IsGapUnit c d (O.middle A) U₀)
    {ut : ∀ {A B : FiniteNet} (D : Defect A B),
      (O.standard D).space ≃ₗᵢ[ℂ] (O.leftUnit D).sector.space}
    (hu : O.IsLeftTwist hc ut) {p : O.VacuumPresentation (Defect.identity A) E}
    {v : (O.standard (O.comp (Defect.identity A) E)).space ≃ₗᵢ[ℂ] (O.leftUnit E).sector.space}
    (hv : IsExpandedTwist O U₀ p (ut E) v)
    (n : ((O.comp (Defect.identity A) E).net.alg standard).Elements)
    (z : (O.standard (O.comp (Defect.identity A) E)).space) :
    v ((O.standard (O.comp (Defect.identity A) E)).rep n z) =
      (O.leftUnit E).sector.toBimodule.left n (v z) := by
  obtain ⟨α, hα, hE, hE₁⟩ := hu E
  obtain ⟨β, hβ⟩ := exists_isCollapseHom A.isConformal E.isDefect (exists_isVacuum E)
    (O.fusion (Defect.identity A) E) hd
  obtain ⟨v', hv', hvl, -⟩ := exists_isExpandedTwist hid hid' hU₀ p hα hβ hE₁ hE
  obtain rfl := hv.unique hv' hU₀.1
  exact hvl n z

/-- The left expansion on elementary vectors. -/
theorem Operations.expansionLeft_apply (p : O.VacuumPresentation (Defect.identity A) E)
    (ξ : (O.middle A).boundedVectors (O.vacuum (Defect.identity A)).sector.firstBimodule)
    (η : (O.vacuum E).sector.space) :
    SectorHom.toCLM (Operations.expansionLeft p).hom
        ((O.leftFusion (Defect.identity A) (O.vacuum E)).iso
          ((O.leftFusion (Defect.identity A) (O.vacuum E)).product.tmul ξ η)) =
      p.iso (p.product.tmul ξ η) :=
  IsConnesFusionMap.apply_id (σ := _) (fun _ => rfl)
    (exists_fusionComparison (O.leftFusion (Defect.identity A) (O.vacuum E)) p).choose_spec.2.2
    ξ ξ η fun _ => rfl

/-- **The pass at a vacuum sector**, followed by the lower unitor, is the expansion
followed by the upper unitor. -/
theorem IsLeftPassIso.comp_bottomUnit (hd : IsGapCollapse d)
    (hid : ∀ y, -(2 / 3) ≤ y → c y = y) (hid' : ∀ y, -(2 / 3) ≤ y → d y = y)
    (hU₀ : IsGapUnit c d (O.middle A) U₀)
    {ut : ∀ {A B : FiniteNet} (D : Defect A B),
      (O.standard D).space ≃ₗᵢ[ℂ] (O.leftUnit D).sector.space}
    (hu : O.IsLeftTwist hc ut) {p : O.VacuumPresentation (Defect.identity A) D} {e b t}
    (h : IsLeftPassIso O (O.vacuum D) U₀ p (ut D) (ut D) e)
    (hb : O.IsBottomUnit (O.leftUnit D) b) (ht : O.IsTopUnit (O.leftUnit D) t)
    {k : SectorHom ⟨A, B, O.comp (Defect.identity A) D, D,
        O.vertical (O.whiskerLeft (Defect.identity A) (O.vacuum D)) (O.leftUnit D)⟩
      ⟨A, B, O.comp (Defect.identity A) D, D,
        O.vertical (O.vacuum (O.comp (Defect.identity A) D)) (O.leftUnit D)⟩}
    (hku : SectorObj.upperFunctor.map k =
      𝟙 (⟨A, B, O.comp (Defect.identity A) D⟩ : DefectObj))
    (hkl : SectorObj.lowerFunctor.map k = 𝟙 (⟨A, B, D⟩ : DefectObj))
    (hk : O.IsVerticalValue (Operations.expansionLeft p).hom
      (SectorHom.id ⟨A, B, O.comp (Defect.identity A) D, D, O.leftUnit D⟩) k.toCLM) :
    e.hom ≫ b.hom = k ≫ t.hom := by
  obtain ⟨he₁, he₂, v, P, hv, hP, he⟩ := h
  refine Operations.sectorHom_eq ?_ ?_ fun z => ?_
  · rw [Functor.map_comp, Functor.map_comp, he₁, hb.1, ht.1]
    exact (congrArg (· ≫ _) hku).symm
  · rw [Functor.map_comp, Functor.map_comp, he₂, hb.2.1, ht.2.1]
    exact (congrArg (· ≫ _) hkl).symm
  obtain ⟨_, _, _, hD₁⟩ := hu D
  obtain ⟨Q, Υ₁, Υ₂, hQ, hΥ₁, hΥ₂, heP⟩ := hP
  obtain ⟨Q', hQ', hv'⟩ := id hv
  obtain ⟨q, rfl⟩ := Υ₂.surjective z
  obtain ⟨η, rfl⟩ := Q.surjective q
  obtain ⟨w, rfl⟩ := (O.vacuumIso D).surjective η
  let x : (O.whiskerLeft (Defect.identity A) (O.vacuum D)).sector.space →L[ℂ]
      (O.vacuum (O.comp (Defect.identity A) D)).sector.space :=
    SectorHom.toCLM (Operations.expansionLeft p).hom
  let i : (O.vacuum (O.comp (Defect.identity A) D)).sector.space →L[ℂ]
      (O.standard (O.comp (Defect.identity A) D)).space :=
    (O.vacuumIso (O.comp (Defect.identity A) D)).symm.toContinuousLinearEquiv
  -- the right side, on the image of the second unit
  have key : ∀ q, SectorHom.toCLM t.hom (k.toCLM (Υ₂ q)) = v (i (x q)) := fun q => by
    refine DFunLike.congr_fun (StandardForm.ext_boundedRange
      (T := O.standard (O.comp (Defect.identity A) D))
      (X := (O.whiskerLeft (Defect.identity A) (O.vacuum D)).sector.toBimodule)
      (A := SectorHom.toCLM t.hom ∘L k.toCLM ∘L (Υ₂ : _ →L[ℂ] _))
      (B := (v : _ →L[ℂ] _) ∘L i ∘L x) fun ξ y => ?_) q
    obtain ⟨ξ', hξ'⟩ : ∃ ξ' : (O.standard (O.comp (Defect.identity A) D)).boundedVectors
        (O.vacuum (O.comp (Defect.identity A) D)).sector.toBimodule,
        ∀ y, ξ'.1 y = x (ξ.1 y) :=
      ⟨(O.standard (O.comp (Defect.identity A) D)).boundedVectorsComp x (fun n =>
        ((Operations.expansionLeft p).hom.comm_right n).trans (congrArg (fun m =>
          ((O.vacuum (O.comp (Defect.identity A) D)).sector.toBimodule.right m).unop ∘L x)
          (congrArg (fun g : DefectHom ⟨A, B, O.comp (Defect.identity A) D⟩
              ⟨A, B, O.comp (Defect.identity A) D⟩ => g.iso.hom standard n)
            (exists_fusionComparison (O.leftFusion (Defect.identity A) (O.vacuum D))
              p).choose_spec.2.1))) ξ, fun _ => rfl⟩
    obtain ⟨n, hn⟩ := Operations.exists_vacuum_coord ξ'
    show SectorHom.toCLM t.hom (k.toCLM (Υ₂ (ξ.1 y))) = v (i (x (ξ.1 y)))
    rw [hΥ₂ ξ y]
    refine (congrArg (SectorHom.toCLM t.hom)
      (Operations.IsVerticalValue.apply rfl hk ξ ξ' (v y) hξ')).trans
        ((ht.2.2.map_tmul ξ' n _ hn).trans ?_)
    refine (IsExpandedTwist.left_rep hd hid hid' hU₀ hu hv n y).symm.trans (congrArg v ?_)
    rw [← hξ' y, hn y]
    exact ((O.vacuumIso (O.comp (Defect.identity A) D)).symm_apply_apply _).symm
  have hx : x (Q (O.vacuumIso D w)) = Q' (O.vacuumIso D w) := by
    exact (congrArg x (hQ.apply hU₀.1 _)).trans
      ((Operations.expansionLeft_apply p _ _).trans (hQ'.apply hU₀.1 _).symm)
  show SectorHom.toCLM b.hom (SectorHom.toCLM e.hom (Υ₂ (Q (O.vacuumIso D w)))) =
    SectorHom.toCLM t.hom (k.toCLM (Υ₂ (Q (O.vacuumIso D w))))
  refine (congrArg (SectorHom.toCLM b.hom) ((he _).trans ((heP _).trans
    (hΥ₁.apply hD₁ _)))).trans (Eq.trans ?_ ((key _).trans (congrArg (fun s => v (i s)) hx)).symm)
  exact (hb.2.2.map_tmul _ w).trans (hv' _ w ((O.vacuumIso _).apply_symm_apply _)).symm

end Left

section Right

variable {O : Operations} {A B : FiniteNet} {D E : Defect A B} {c d : ℝ → ℝ}
  {hc : IsGapCollapse c}
  {U₀ : (O.middle B).space ≃ₗᵢ[ℂ] (O.vacuum (Defect.identity B)).sector.space}

/-- A right expanded twist respects the upper side. -/
theorem IsRightExpandedTwist.left_rep (hd : IsGapCollapse d) (hid : ∀ y, -(2 / 3) ≤ y → c y = y)
    (hid' : ∀ y, -(2 / 3) ≤ y → d y = y) (hU₀ : IsGapUnitRight c d (O.middle B) U₀)
    {ut : ∀ {A B : FiniteNet} (D : Defect A B),
      (O.standard D).space ≃ₗᵢ[ℂ] (O.rightUnit D).sector.space}
    (hu : O.IsRightTwist hc ut) {p : O.VacuumPresentation E (Defect.identity B)}
    {v : (O.standard (O.comp E (Defect.identity B))).space ≃ₗᵢ[ℂ] (O.rightUnit E).sector.space}
    (hv : IsRightExpandedTwist O U₀ p (ut E) v)
    (n : ((O.comp E (Defect.identity B)).net.alg standard).Elements)
    (z : (O.standard (O.comp E (Defect.identity B))).space) :
    v ((O.standard (O.comp E (Defect.identity B))).rep n z) =
      (O.rightUnit E).sector.toBimodule.left n (v z) := by
  obtain ⟨α, hα, hE, hE₁⟩ := hu E
  obtain ⟨β, hβ⟩ := exists_isMirroredCollapseHom B.isConformal E.isDefect (exists_isVacuum E)
    (O.fusion E (Defect.identity B)) hd
  obtain ⟨v', hv', hvl, -⟩ := exists_isRightExpandedTwist hid hid' hU₀ p hα hβ hE₁ hE
  obtain rfl := hv.unique hv'
  exact hvl n z

/-- The right expansion on elementary vectors. -/
theorem Operations.expansionRight_apply (p : O.VacuumPresentation E (Defect.identity B))
    (ξ : (O.middle B).boundedVectors (O.vacuum E).sector.firstBimodule)
    (η : (O.vacuum (Defect.identity B)).sector.space) :
    SectorHom.toCLM (Operations.expansionRight p).hom
        ((O.rightFusion (O.vacuum E) (Defect.identity B)).iso
          ((O.rightFusion (O.vacuum E) (Defect.identity B)).product.tmul ξ η)) =
      p.iso (p.product.tmul ξ η) :=
  IsConnesFusionMap.apply_id (σ := _) (fun _ => rfl)
    (exists_fusionComparison (O.rightFusion (O.vacuum E) (Defect.identity B)) p).choose_spec.2.2
    ξ ξ η fun _ => rfl

/-- **The pass at a vacuum sector**, followed by the lower unitor, is the expansion
followed by the upper unitor. -/
theorem IsRightPassIso.comp_bottomUnit (hd : IsGapCollapse d)
    (hid : ∀ y, -(2 / 3) ≤ y → c y = y) (hid' : ∀ y, -(2 / 3) ≤ y → d y = y)
    (hU₀ : IsGapUnitRight c d (O.middle B) U₀)
    {ut : ∀ {A B : FiniteNet} (D : Defect A B),
      (O.standard D).space ≃ₗᵢ[ℂ] (O.rightUnit D).sector.space}
    (hu : O.IsRightTwist hc ut) {p : O.VacuumPresentation D (Defect.identity B)} {e b t}
    (h : IsRightPassIso O (O.vacuum D) U₀ p (ut D) (ut D) e)
    (hb : O.IsBottomUnit (O.rightUnit D) b) (ht : O.IsTopUnit (O.rightUnit D) t)
    {k : SectorHom ⟨A, B, O.comp D (Defect.identity B), D,
        O.vertical (O.whiskerRight (O.vacuum D) (Defect.identity B)) (O.rightUnit D)⟩
      ⟨A, B, O.comp D (Defect.identity B), D,
        O.vertical (O.vacuum (O.comp D (Defect.identity B))) (O.rightUnit D)⟩}
    (hku : SectorObj.upperFunctor.map k =
      𝟙 (⟨A, B, O.comp D (Defect.identity B)⟩ : DefectObj))
    (hkl : SectorObj.lowerFunctor.map k = 𝟙 (⟨A, B, D⟩ : DefectObj))
    (hk : O.IsVerticalValue (Operations.expansionRight p).hom
      (SectorHom.id ⟨A, B, O.comp D (Defect.identity B), D, O.rightUnit D⟩) k.toCLM) :
    e.hom ≫ b.hom = k ≫ t.hom := by
  obtain ⟨he₁, he₂, v, P, hv, hP, he⟩ := h
  refine Operations.sectorHom_eq ?_ ?_ fun z => ?_
  · rw [Functor.map_comp, Functor.map_comp, he₁, hb.1, ht.1]
    exact (congrArg (· ≫ _) hku).symm
  · rw [Functor.map_comp, Functor.map_comp, he₂, hb.2.1, ht.2.1]
    exact (congrArg (· ≫ _) hkl).symm
  obtain ⟨_, _, _, hD₁⟩ := hu D
  obtain ⟨Q, Υ₁, Υ₂, hQ, hΥ₁, hΥ₂, heP⟩ := hP
  obtain ⟨Q', hQ', hv'⟩ := id hv
  obtain ⟨q, rfl⟩ := Υ₂.surjective z
  obtain ⟨η, rfl⟩ := Q.surjective q
  obtain ⟨w, rfl⟩ := (O.vacuumIso D).surjective η
  let x : (O.whiskerRight (O.vacuum D) (Defect.identity B)).sector.space →L[ℂ]
      (O.vacuum (O.comp D (Defect.identity B))).sector.space :=
    SectorHom.toCLM (Operations.expansionRight p).hom
  let i : (O.vacuum (O.comp D (Defect.identity B))).sector.space →L[ℂ]
      (O.standard (O.comp D (Defect.identity B))).space :=
    (O.vacuumIso (O.comp D (Defect.identity B))).symm.toContinuousLinearEquiv
  -- the right side, on the image of the second unit
  have key : ∀ q, SectorHom.toCLM t.hom (k.toCLM (Υ₂ q)) = v (i (x q)) := fun q => by
    refine DFunLike.congr_fun (StandardForm.ext_boundedRange
      (T := O.standard (O.comp D (Defect.identity B)))
      (X := (O.whiskerRight (O.vacuum D) (Defect.identity B)).sector.toBimodule)
      (A := SectorHom.toCLM t.hom ∘L k.toCLM ∘L (Υ₂ : _ →L[ℂ] _))
      (B := (v : _ →L[ℂ] _) ∘L i ∘L x) fun ξ y => ?_) q
    obtain ⟨ξ', hξ'⟩ : ∃ ξ' : (O.standard (O.comp D (Defect.identity B))).boundedVectors
        (O.vacuum (O.comp D (Defect.identity B))).sector.toBimodule,
        ∀ y, ξ'.1 y = x (ξ.1 y) :=
      ⟨(O.standard (O.comp D (Defect.identity B))).boundedVectorsComp x (fun n =>
        ((Operations.expansionRight p).hom.comm_right n).trans (congrArg (fun m =>
          ((O.vacuum (O.comp D (Defect.identity B))).sector.toBimodule.right m).unop ∘L x)
          (congrArg (fun g : DefectHom ⟨A, B, O.comp D (Defect.identity B)⟩
              ⟨A, B, O.comp D (Defect.identity B)⟩ => g.iso.hom standard n)
            (exists_fusionComparison (O.rightFusion (O.vacuum D) (Defect.identity B))
              p).choose_spec.2.1))) ξ, fun _ => rfl⟩
    obtain ⟨n, hn⟩ := Operations.exists_vacuum_coord ξ'
    show SectorHom.toCLM t.hom (k.toCLM (Υ₂ (ξ.1 y))) = v (i (x (ξ.1 y)))
    rw [hΥ₂ ξ y]
    refine (congrArg (SectorHom.toCLM t.hom)
      (Operations.IsVerticalValue.apply rfl hk ξ ξ' (v y) hξ')).trans
        ((ht.2.2.map_tmul ξ' n _ hn).trans ?_)
    refine (IsRightExpandedTwist.left_rep hd hid hid' hU₀ hu hv n y).symm.trans (congrArg v ?_)
    rw [← hξ' y, hn y]
    exact ((O.vacuumIso (O.comp D (Defect.identity B))).symm_apply_apply _).symm
  have hx : x (Q (O.vacuumIso D w)) = Q' (O.vacuumIso D w) := by
    refine DFunLike.congr_fun (StandardForm.ext_boundedRange (T := O.middle B)
      (X := (O.vacuum D).sector.firstBimodule) (A := x ∘L (Q : _ →L[ℂ] _))
      (B := (Q' : _ →L[ℂ] _)) fun ξ y => ?_) (O.vacuumIso D w)
    exact (congrArg x (hQ ξ y)).trans ((Operations.expansionRight_apply p _ _).trans (hQ' ξ y).symm)
  show SectorHom.toCLM b.hom (SectorHom.toCLM e.hom (Υ₂ (Q (O.vacuumIso D w)))) =
    SectorHom.toCLM t.hom (k.toCLM (Υ₂ (Q (O.vacuumIso D w))))
  refine (congrArg (SectorHom.toCLM b.hom) ((he _).trans ((heP _).trans
    (hΥ₁.apply hD₁ _)))).trans (Eq.trans ?_ ((key _).trans (congrArg (fun s => v (i s)) hx)).symm)
  exact (hb.2.2.map_tmul _ w).trans (hv' _ w ((O.vacuumIso _).apply_symm_apply _)).symm

end Right

end FieldTheoryResults.ConformalNets
