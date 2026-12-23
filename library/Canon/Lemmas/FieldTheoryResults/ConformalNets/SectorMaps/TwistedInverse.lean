/-
Inverses of sectors that are twisted standard spaces.
-/
import Canon.Lemmas.ConformalNet.Dual.TurnedVacuum
import Canon.Lemmas.ConformalNet.Dual.TwistedCalculus
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.TwistMap
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.VerticalCoherence

/-!
# Inverses of sectors that are twisted standard spaces

A sector from `X` to `D` whose space is the standard space of `D`, the upper half acting through
an isomorphism `α` of the algebras, has as inverse a sector from `D` to `X` of the same kind,
twisted below. Connes fusion cancels the middle action, so the two composites are vacuum sectors
by isomorphisms that have closed formulas on elementary vectors. These are natural, and they
satisfy the two triangle equations with the associator and the unitors.

## Main definitions

* `FieldTheoryResults.ConformalNets.Operations.IsUpperTwist`,
  `FieldTheoryResults.ConformalNets.Operations.IsLowerTwist`: standard spaces twisted on one side.
* `FieldTheoryResults.ConformalNets.Operations.IsTwistUnit`,
  `FieldTheoryResults.ConformalNets.Operations.IsTwistCounit`: the two isomorphisms.

## Main results

* `FieldTheoryResults.ConformalNets.Operations.IsUpperTwist.exists_inverse`: the inverse sector.
* `FieldTheoryResults.ConformalNets.Operations.exists_isTwistUnit`,
  `FieldTheoryResults.ConformalNets.Operations.exists_isTwistCounit`: the isomorphisms exist.
* `FieldTheoryResults.ConformalNets.Operations.IsTwistUnit.natural`,
  `FieldTheoryResults.ConformalNets.Operations.IsTwistCounit.natural`: they are natural.
* `FieldTheoryResults.ConformalNets.Operations.IsTwistUnit.triangle`,
  `FieldTheoryResults.ConformalNets.Operations.IsTwistUnit.triangle_inverse`: the triangle equations.
-/

open CategoryTheory VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe


namespace Operations

variable {O : Operations} {A B A' B' : FiniteNet} {X D : Defect A B} {X' D' : Defect A' B'}
  {α : NormalStarAlgHom (X.net.alg BiInterval.standard).alg (D.net.alg BiInterval.standard).alg}
  {α' : NormalStarAlgHom (X'.net.alg BiInterval.standard).alg (D'.net.alg BiInterval.standard).alg}
  {H : DefectSector X D} {K : DefectSector D X} {H' : DefectSector X' D'}
  {K' : DefectSector D' X'}
  {u : (O.standard D).space ≃ₗᵢ[ℂ] H.sector.space}
  {w : (O.standard D).space ≃ₗᵢ[ℂ] K.sector.space}
  {u' : (O.standard D').space ≃ₗᵢ[ℂ] H'.sector.space}
  {w' : (O.standard D').space ≃ₗᵢ[ℂ] K'.sector.space}

/-- `u` reads `H` as the standard space of its lower defect, twisted above by `α`. -/
def IsUpperTwist (O : Operations) {A B : FiniteNet} {X D : Defect A B}
    (α : NormalStarAlgHom (X.net.alg BiInterval.standard).alg (D.net.alg BiInterval.standard).alg)
    (H : DefectSector X D) (u : (O.standard D).space ≃ₗᵢ[ℂ] H.sector.space) : Prop :=
  (∀ x v, u ((O.standard D).rep (α x) v) = H.sector.toBimodule.left x (u v)) ∧
    ∀ y v, u (((O.standard D).right y).unop v) = (H.sector.toBimodule.right y).unop (u v)

/-- `w` reads `K` as the standard space of its upper defect, twisted below by `α`. -/
def IsLowerTwist (O : Operations) {A B : FiniteNet} {X D : Defect A B}
    (α : NormalStarAlgHom (X.net.alg BiInterval.standard).alg (D.net.alg BiInterval.standard).alg)
    (K : DefectSector D X) (w : (O.standard D).space ≃ₗᵢ[ℂ] K.sector.space) : Prop :=
  (∀ x v, w ((O.standard D).rep x v) = K.sector.toBimodule.left x (w v)) ∧
    ∀ y v, w (((O.standard D).right (α y)).unop v) = (K.sector.toBimodule.right y).unop (w v)

/-- **A twisted standard space has an inverse twisted on the other side.** -/
theorem IsUpperTwist.exists_inverse (hu : O.IsUpperTwist α H u) :
    ∃ (K : DefectSector D X) (w : (O.standard D).space ≃ₗᵢ[ℂ] K.sector.space),
      O.IsLowerTwist α K w := by
  obtain ⟨j, hj⟩ := exists_conjugation (H := H.sector.space)
  have hL : H.sector.toBimodule.IsTwistedStandard (O.standard D) α
      (NormalStarAlgHom.id (D.net.alg BiInterval.standard).alg) := ⟨u, hu.1, hu.2⟩
  have key (a : H.sector.space →L[ℂ] H.sector.space) (v : H.sector.space) :
      VonNeumannAlgebra.transpose j a (j v) = j (star a v) :=
    congrArg (fun t => j (star a t)) (hj v)
  have hM : (H.sector.turned hj).toBimodule.IsTwistedStandard (O.standard D)
      (NormalStarAlgHom.id (D.net.alg BiInterval.standard).alg) α := by
    rw [Sector.turned_toBimodule]
    refine hL.conjugate j (fun y v => ?_) (fun x v => ?_)
    · exact (key (H.sector.toBimodule.right y).unop v).trans
        (congrArg (fun a : (H.sector.space →L[ℂ] H.sector.space)ᵐᵒᵖ => j (a.unop v))
          (map_star H.sector.toBimodule.right y).symm)
    · exact (key (H.sector.toBimodule.left x) v).trans
        (congrArg (fun a : H.sector.space →L[ℂ] H.sector.space => j (a v))
          (map_star H.sector.toBimodule.left x).symm)
  obtain ⟨w, h₁, h₂⟩ := hM
  exact ⟨⟨H.sector.turned hj, H.separable⟩, w, h₁, h₂⟩

/-- The composite with the inverse below is the standard space of the upper defect. -/
theorem exists_twistComposite (hu : O.IsUpperTwist α H u) (hw : O.IsLowerTwist α K w)
    {Z : (O.standard X).space ≃ₗᵢ[ℂ] (O.standard D).space}
    (hZ : IsCanonicalUnitary (O.standard X) (O.standard D) α Z) :
    ∃ U : (O.standard X).space ≃ₗᵢ[ℂ] (O.vertical H K).sector.space,
      IsBimoduleUnitary (O.standard X).toBimodule (O.vertical H K).sector.toBimodule U ∧
        ∀ (ξ : (O.standard D).boundedVectors H.sector.toBimodule) v, (∀ y, ξ.1 y = u y) →
          U v = (O.verticalFusion H K).iso
            ((O.verticalFusion H K).product.tmul ξ (w (Z v))) := by
  let c := O.verticalFusion H K
  obtain ⟨Υ, hΥ⟩ := exists_isFirstUnit (X := H.sector.toBimodule) (Y := K.sector.toBimodule)
    (U := u) hu.2 c.product c.iso
  have hi := fun x η => hΥ.intertwines hu.2 c.isBimoduleUnitary (x := x) (n := α x) (hu.1 x) η
  refine ⟨Z.trans (w.trans Υ), ⟨fun x v => ?_, fun y v => ?_⟩, fun ξ v h => ?_⟩
  · exact (congrArg Υ ((congrArg w (hZ.1 x v)).trans (hw.1 (α x) (Z v)))).trans
      (hi x (w (Z v))).1
  · exact (congrArg Υ ((congrArg w (hZ.right y v)).trans (hw.2 y (Z v)))).trans
      ((hi 1 (w (Z v))).2 y)
  · exact (hΥ.apply hu.2 (w (Z v))).trans (congrArg (fun a => c.iso (c.product.tmul a (w (Z v))))
      (Subtype.ext (ContinuousLinearMap.ext fun y => (h y).symm)))

/-- The composite with the inverse above is the standard space of the lower defect. -/
theorem exists_twistCocomposite (hα : Function.Bijective α.toStarAlgHom)
    (hu : O.IsUpperTwist α H u) (hw : O.IsLowerTwist α K w)
    {Z : (O.standard X).space ≃ₗᵢ[ℂ] (O.standard D).space}
    (hZ : IsCanonicalUnitary (O.standard X) (O.standard D) α Z) :
    ∃ U : (O.standard D).space ≃ₗᵢ[ℂ] (O.vertical K H).sector.space,
      IsBimoduleUnitary (O.standard D).toBimodule (O.vertical K H).sector.toBimodule U ∧
        ∀ (ξ : (O.standard X).boundedVectors K.sector.toBimodule) v, (∀ y, ξ.1 y = w (Z y)) →
          U v = (O.verticalFusion K H).iso ((O.verticalFusion K H).product.tmul ξ (u v)) := by
  let c := O.verticalFusion K H
  have hU : ∀ y v, (Z.trans w) (((O.standard X).right y).unop v) =
      (K.sector.toBimodule.right y).unop ((Z.trans w) v) := fun y v =>
    (congrArg w (hZ.right y v)).trans (hw.2 y (Z v))
  obtain ⟨Υ, hΥ⟩ := exists_isFirstUnit (X := K.sector.toBimodule) (Y := H.sector.toBimodule)
    (U := Z.trans w) hU c.product c.iso
  have hi := fun x n (hn : α n = x) η => hΥ.intertwines hU c.isBimoduleUnitary (x := x) (n := n)
    (fun v => (congrArg w ((hZ.1 n v).trans (congrArg (fun z => (O.standard D).rep z (Z v))
      hn))).trans (hw.1 x (Z v))) η
  refine ⟨u.trans Υ, ⟨fun x v => ?_, fun y v => ?_⟩, fun ξ v h => ?_⟩
  · obtain ⟨n, hn⟩ := hα.2 x
    refine (congrArg Υ ?_).trans (hi x n hn (u v)).1
    exact (congrArg (fun z => u ((O.standard D).rep z v)) hn.symm).trans (hu.1 n v)
  · exact (congrArg Υ (hu.2 y v)).trans ((hi (α 1) 1 rfl (u v)).2 y)
  · exact (hΥ.apply hU (u v)).trans (congrArg (fun a => c.iso (c.product.tmul a (u v)))
      (Subtype.ext (ContinuousLinearMap.ext fun y => (h y).symm)))

/-- `e` is the unit of a twisted standard space and its inverse: it carries `u ⊠ w Z v` to the
vector of `v`, the identity on the defects. -/
def IsTwistUnit (O : Operations) {A B : FiniteNet} {X D : Defect A B}
    (α : NormalStarAlgHom (X.net.alg BiInterval.standard).alg (D.net.alg BiInterval.standard).alg)
    {H : DefectSector X D} {K : DefectSector D X}
    (u : (O.standard D).space ≃ₗᵢ[ℂ] H.sector.space)
    (w : (O.standard D).space ≃ₗᵢ[ℂ] K.sector.space)
    (e : (⟨A, B, X, X, O.vertical H K⟩ : SectorObj) ≅ ⟨A, B, X, X, O.vacuum X⟩) : Prop :=
  SectorObj.upperFunctor.map e.hom = 𝟙 (⟨A, B, X⟩ : DefectObj) ∧
    SectorObj.lowerFunctor.map e.hom = 𝟙 (⟨A, B, X⟩ : DefectObj) ∧
      ∀ {Z}, IsCanonicalUnitary (O.standard X) (O.standard D) α Z →
        ∀ (ξ : (O.standard D).boundedVectors H.sector.toBimodule) v, (∀ y, ξ.1 y = u y) →
          SectorHom.toCLM e.hom ((O.verticalFusion H K).iso
            ((O.verticalFusion H K).product.tmul ξ (w (Z v)))) = O.vacuumIso X v

/-- `e` is the counit of a twisted standard space and its inverse: it carries `w Z ⊠ u v` to the
vector of `v`, the identity on the defects. -/
def IsTwistCounit (O : Operations) {A B : FiniteNet} {X D : Defect A B}
    (α : NormalStarAlgHom (X.net.alg BiInterval.standard).alg (D.net.alg BiInterval.standard).alg)
    {H : DefectSector X D} {K : DefectSector D X}
    (u : (O.standard D).space ≃ₗᵢ[ℂ] H.sector.space)
    (w : (O.standard D).space ≃ₗᵢ[ℂ] K.sector.space)
    (e : (⟨A, B, D, D, O.vertical K H⟩ : SectorObj) ≅ ⟨A, B, D, D, O.vacuum D⟩) : Prop :=
  SectorObj.upperFunctor.map e.hom = 𝟙 (⟨A, B, D⟩ : DefectObj) ∧
    SectorObj.lowerFunctor.map e.hom = 𝟙 (⟨A, B, D⟩ : DefectObj) ∧
      ∀ {Z}, IsCanonicalUnitary (O.standard X) (O.standard D) α Z →
        ∀ (ξ : (O.standard X).boundedVectors K.sector.toBimodule) v, (∀ y, ξ.1 y = w (Z y)) →
          SectorHom.toCLM e.hom ((O.verticalFusion K H).iso
            ((O.verticalFusion K H).product.tmul ξ (u v))) = O.vacuumIso D v

/-- A standard space read in a sector is isomorphic to the vacuum sector. -/
theorem exists_sectorIso_vacuum {E : Defect A B} {L : DefectSector E E}
    {U : (O.standard E).space ≃ₗᵢ[ℂ] L.sector.space}
    (hU : IsBimoduleUnitary (O.standard E).toBimodule L.sector.toBimodule U) :
    ∃ e : (⟨A, B, E, E, L⟩ : SectorObj) ≅ ⟨A, B, E, E, O.vacuum E⟩,
      SectorObj.upperFunctor.map e.hom = 𝟙 (⟨A, B, E⟩ : DefectObj) ∧
        SectorObj.lowerFunctor.map e.hom = 𝟙 (⟨A, B, E⟩ : DefectObj) ∧
          ∀ v, SectorHom.toCLM e.hom (U v) = O.vacuumIso E v := by
  obtain ⟨hl, hr⟩ := O.isBimoduleUnitary_vacuumIso E
  obtain ⟨e, h₁, h₂, h₃, -⟩ := exists_sectorIso (H := L) (K := O.vacuum E)
    (U.symm.trans (O.vacuumIso E))
    ⟨fun x v => by
      obtain ⟨z, rfl⟩ := U.surjective v
      exact (congrArg (fun t => O.vacuumIso E (U.symm t)) (hU.1 x z).symm).trans
        ((congrArg (O.vacuumIso E) (U.symm_apply_apply _)).trans ((hl x z).trans
          (congrArg (fun t => (O.vacuum E).sector.toBimodule.left x (O.vacuumIso E t))
            (U.symm_apply_apply z).symm))),
    fun y v => by
      obtain ⟨z, rfl⟩ := U.surjective v
      exact (congrArg (fun t => O.vacuumIso E (U.symm t)) (hU.2 y z).symm).trans
        ((congrArg (O.vacuumIso E) (U.symm_apply_apply _)).trans ((hr y z).trans
          (congrArg (fun t => ((O.vacuum E).sector.toBimodule.right y).unop (O.vacuumIso E t))
            (U.symm_apply_apply z).symm)))⟩
  exact ⟨e, h₁, h₂, fun v => (h₃ _).trans (congrArg (O.vacuumIso E) (U.symm_apply_apply v))⟩

/-- **The unit exists.** -/
theorem exists_isTwistUnit (hα : Function.Bijective α.toStarAlgHom)
    (hu : O.IsUpperTwist α H u) (hw : O.IsLowerTwist α K w) :
    ∃ e, O.IsTwistUnit α u w e := by
  obtain ⟨Z, hZ⟩ := exists_isCanonicalUnitary (O.standard X) (O.standard D) α hα
  obtain ⟨U, hU, hU'⟩ := exists_twistComposite hu hw hZ
  obtain ⟨e, h₁, h₂, h₃⟩ := exists_sectorIso_vacuum hU
  refine ⟨e, h₁, h₂, fun {Z'} hZ' ξ v h => ?_⟩
  obtain rfl := hZ.unique hα hZ'
  exact (congrArg (SectorHom.toCLM e.hom) (hU' ξ v h).symm).trans (h₃ v)

/-- **The counit exists.** -/
theorem exists_isTwistCounit (hα : Function.Bijective α.toStarAlgHom)
    (hu : O.IsUpperTwist α H u) (hw : O.IsLowerTwist α K w) :
    ∃ e, O.IsTwistCounit α u w e := by
  obtain ⟨Z, hZ⟩ := exists_isCanonicalUnitary (O.standard X) (O.standard D) α hα
  obtain ⟨U, hU, hU'⟩ := exists_twistCocomposite hα hu hw hZ
  obtain ⟨e, h₁, h₂, h₃⟩ := exists_sectorIso_vacuum hU
  refine ⟨e, h₁, h₂, fun {Z'} hZ' ξ v h => ?_⟩
  obtain rfl := hZ.unique hα hZ'
  exact (congrArg (SectorHom.toCLM e.hom) (hU' ξ v h).symm).trans (h₃ v)

/-- Canonical unitaries on the two sides of a commuting square commute. -/
theorem canonicalUnitary_square {σ : NormalStarAlgHom (X.net.alg BiInterval.standard).alg
      (X'.net.alg BiInterval.standard).alg}
    {τ : NormalStarAlgHom (D.net.alg BiInterval.standard).alg (D'.net.alg BiInterval.standard).alg}
    (hα : Function.Bijective α.toStarAlgHom) (hτ : Function.Bijective τ.toStarAlgHom)
    (h : ∀ x, α' (σ x) = τ (α x)) {Z : (O.standard X).space ≃ₗᵢ[ℂ] (O.standard D).space}
    (hZ : IsCanonicalUnitary (O.standard X) (O.standard D) α Z)
    {Z' : (O.standard X').space ≃ₗᵢ[ℂ] (O.standard D').space}
    (hZ' : IsCanonicalUnitary (O.standard X') (O.standard D') α' Z')
    {W : (O.standard X).space ≃ₗᵢ[ℂ] (O.standard X').space}
    (hW : IsCanonicalUnitary (O.standard X) (O.standard X') σ W)
    {W' : (O.standard D).space ≃ₗᵢ[ℂ] (O.standard D').space}
    (hW' : IsCanonicalUnitary (O.standard D) (O.standard D') τ W') (v : (O.standard X).space) :
    W' (Z v) = Z' (W v) := by
  have e : τ.comp α = α'.comp σ := NormalStarAlgHom.ext fun x => (h x).symm
  have hb : Function.Bijective (τ.comp α).toStarAlgHom := (hτ.comp hα :)
  have h₁ : IsCanonicalUnitary (O.standard X) (O.standard D') (τ.comp α) (Z.trans W') :=
    hZ.trans hW'
  have h₂ : IsCanonicalUnitary (O.standard X) (O.standard D') (τ.comp α) (W.trans Z') :=
    e ▸ hW.trans hZ'
  exact DFunLike.congr_fun (h₁.unique hb h₂) v

section Natural

variable {f : DefectHom ⟨A, B, D⟩ ⟨A', B', D'⟩} {κ : DefectHom ⟨A, B, X⟩ ⟨A', B', X'⟩}
  {a : SectorHom ⟨A, B, X, D, H⟩ ⟨A', B', X', D', H'⟩}
  {b : SectorHom ⟨A, B, D, X, K⟩ ⟨A', B', D', X', K'⟩}

/-- **The unit is natural** for twist maps and the values of vertical composition and vertical
identity. -/
theorem IsTwistUnit.natural (hα : Function.Bijective α.toStarAlgHom)
    (hα' : Function.Bijective α'.toStarAlgHom) (hu : O.IsUpperTwist α H u)
    (hw : O.IsLowerTwist α K w) (hu' : O.IsUpperTwist α' H' u')
    {e} (he : O.IsTwistUnit α u w e) {e'} (he' : O.IsTwistUnit α' u' w' e')
    (hκ : ∀ x, α' (κ.iso.hom BiInterval.standard x) = f.iso.hom BiInterval.standard (α x))
    (ha : IsTwistMap (f.iso.hom BiInterval.standard) u u' a.toCLM)
    (hb : IsTwistMap (f.iso.hom BiInterval.standard) w w' b.toCLM)
    (hbu : ∀ x, b.upper.hom BiInterval.standard x = f.iso.hom BiInterval.standard x)
    {k : SectorHom ⟨A, B, X, X, O.vertical H K⟩ ⟨A', B', X', X', O.vertical H' K'⟩}
    (hk : O.IsVerticalValue a b k.toCLM)
    {l : SectorHom ⟨A, B, X, X, O.vacuum X⟩ ⟨A', B', X', X', O.vacuum X'⟩}
    (hl : O.IsVacuumValue κ l.toCLM)
    (hku : SectorObj.upperFunctor.map k = SectorObj.upperFunctor.map l)
    (hkl : SectorObj.lowerFunctor.map k = SectorObj.lowerFunctor.map l) :
    k ≫ e'.hom = e.hom ≫ l := by
  obtain ⟨W, hT⟩ := hk
  obtain ⟨Wκ, hWκ, hTκ⟩ := hl.exists_isCanonicalUnitary
  have hW := hT.isCanonicalUnitary
  have hW' : IsCanonicalUnitary (O.standard D) (O.standard D') (f.iso.hom BiInterval.standard) W :=
    ⟨fun x v => (hW.1 x v).trans (congrArg (fun y => (O.standard D').rep y (W v)) (hbu x)), hW.2⟩
  obtain ⟨Z, hZ⟩ := exists_isCanonicalUnitary (O.standard X) (O.standard D) α hα
  obtain ⟨Z', hZ'⟩ := exists_isCanonicalUnitary (O.standard X') (O.standard D') α' hα'
  obtain ⟨U, -, hU⟩ := exists_twistComposite hu hw hZ
  refine sectorHom_eq ?_ ?_ fun v => ?_
  · rw [Functor.map_comp, Functor.map_comp, he.1, he'.1, hku]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  · rw [Functor.map_comp, Functor.map_comp, he.2.1, he'.2.1, hkl]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  · obtain ⟨z, rfl⟩ := U.surjective v
    show SectorHom.toCLM e'.hom (k.toCLM (U z)) = l.toCLM (SectorHom.toCLM e.hom (U z))
    rw [hU (unitVector u hu.2) z fun _ => rfl]
    refine Eq.trans ?_ ((congrArg l.toCLM (he.2.2 hZ (unitVector u hu.2) z fun _ => rfl)).trans
      (hTκ z)).symm
    have h₁ := hT.map_tmul (unitVector u hu.2) (unitVector u' hu'.2) (w (Z z))
      fun y => (ha hW' y).symm
    refine (congrArg (SectorHom.toCLM e'.hom) ((LinearIsometryEquiv.symm_apply_eq _).1 h₁)).trans
      ?_
    refine Eq.trans (congrArg (fun t => SectorHom.toCLM e'.hom ((O.verticalFusion H' K').iso
      ((O.verticalFusion H' K').product.tmul (unitVector u' hu'.2) t))) ?_)
      (he'.2.2 hZ' (unitVector u' hu'.2) (Wκ z) fun _ => rfl)
    exact (hb hW' (Z z)).trans (congrArg w'
      (canonicalUnitary_square hα (f.iso.bijective _) hκ hZ hZ' hWκ hW' z))

/-- **The counit is natural** for twist maps and the values of vertical composition and vertical
identity. -/
theorem IsTwistCounit.natural (hα : Function.Bijective α.toStarAlgHom)
    (hα' : Function.Bijective α'.toStarAlgHom) (hu : O.IsUpperTwist α H u)
    (hw : O.IsLowerTwist α K w) (hw' : O.IsLowerTwist α' K' w')
    {e} (he : O.IsTwistCounit α u w e) {e'} (he' : O.IsTwistCounit α' u' w' e')
    (hκ : ∀ x, α' (κ.iso.hom BiInterval.standard x) = f.iso.hom BiInterval.standard (α x))
    (ha : IsTwistMap (f.iso.hom BiInterval.standard) u u' a.toCLM)
    (hb : IsTwistMap (f.iso.hom BiInterval.standard) w w' b.toCLM)
    (hau : ∀ x, a.upper.hom BiInterval.standard x = κ.iso.hom BiInterval.standard x)
    {k : SectorHom ⟨A, B, D, D, O.vertical K H⟩ ⟨A', B', D', D', O.vertical K' H'⟩}
    (hk : O.IsVerticalValue b a k.toCLM)
    {l : SectorHom ⟨A, B, D, D, O.vacuum D⟩ ⟨A', B', D', D', O.vacuum D'⟩}
    (hl : O.IsVacuumValue f l.toCLM)
    (hku : SectorObj.upperFunctor.map k = SectorObj.upperFunctor.map l)
    (hkl : SectorObj.lowerFunctor.map k = SectorObj.lowerFunctor.map l) :
    k ≫ e'.hom = e.hom ≫ l := by
  obtain ⟨W, hT⟩ := hk
  obtain ⟨Wf, hWf, hTf⟩ := hl.exists_isCanonicalUnitary
  have hW := hT.isCanonicalUnitary
  have hW' : IsCanonicalUnitary (O.standard X) (O.standard X') (κ.iso.hom BiInterval.standard) W :=
    ⟨fun x v => (hW.1 x v).trans (congrArg (fun y => (O.standard X').rep y (W v)) (hau x)), hW.2⟩
  obtain ⟨Z, hZ⟩ := exists_isCanonicalUnitary (O.standard X) (O.standard D) α hα
  obtain ⟨Z', hZ'⟩ := exists_isCanonicalUnitary (O.standard X') (O.standard D') α' hα'
  obtain ⟨U, -, hU⟩ := exists_twistCocomposite hα hu hw hZ
  have hξ : ∀ y v, (Z.trans w) (((O.standard X).right y).unop v) =
      (K.sector.toBimodule.right y).unop ((Z.trans w) v) := fun y v =>
    (congrArg w (hZ.right y v)).trans (hw.2 y (Z v))
  have hξ' : ∀ y v, (Z'.trans w') (((O.standard X').right y).unop v) =
      (K'.sector.toBimodule.right y).unop ((Z'.trans w') v) := fun y v =>
    (congrArg w' (hZ'.right y v)).trans (hw'.2 y (Z' v))
  refine sectorHom_eq ?_ ?_ fun v => ?_
  · rw [Functor.map_comp, Functor.map_comp, he.1, he'.1, hku]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  · rw [Functor.map_comp, Functor.map_comp, he.2.1, he'.2.1, hkl]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  · obtain ⟨z, rfl⟩ := U.surjective v
    show SectorHom.toCLM e'.hom (k.toCLM (U z)) = l.toCLM (SectorHom.toCLM e.hom (U z))
    rw [hU (unitVector _ hξ) z fun _ => rfl]
    refine Eq.trans ?_ ((congrArg l.toCLM (he.2.2 hZ (unitVector _ hξ) z fun _ => rfl)).trans
      (hTf z)).symm
    have h₁ := hT.map_tmul (unitVector _ hξ) (unitVector _ hξ') (u z) fun y =>
      ((hb hWf (Z y)).trans (congrArg w'
        (canonicalUnitary_square hα (f.iso.bijective _) hκ hZ hZ' hW' hWf y))).symm
    refine (congrArg (SectorHom.toCLM e'.hom) ((LinearIsometryEquiv.symm_apply_eq _).1 h₁)).trans
      ?_
    refine Eq.trans (congrArg (fun t => SectorHom.toCLM e'.hom ((O.verticalFusion K' H').iso
      ((O.verticalFusion K' H').product.tmul (unitVector _ hξ') t))) (ha hWf z))
      (he'.2.2 hZ' (unitVector _ hξ') (Wf z) fun _ => rfl)

end Natural

/-- **The first triangle equation** of the unit and the counit. -/
theorem IsTwistUnit.triangle (hα : Function.Bijective α.toStarAlgHom)
    (hu : O.IsUpperTwist α H u) (hw : O.IsLowerTwist α K w)
    {e} (he : O.IsTwistUnit α u w e) {e'} (he' : O.IsTwistCounit α u w e')
    {a t b} (ha : O.IsAssociatorIso H K H a) (ht : O.IsTopUnit H t) (hb : O.IsBottomUnit H b)
    {k : SectorHom ⟨A, B, X, D, O.vertical (O.vertical H K) H⟩
      ⟨A, B, X, D, O.vertical (O.vacuum X) H⟩}
    (hku : SectorObj.upperFunctor.map k = 𝟙 (⟨A, B, X⟩ : DefectObj))
    (hkl : SectorObj.lowerFunctor.map k = 𝟙 (⟨A, B, D⟩ : DefectObj))
    (hk : O.IsVerticalValue e.hom (SectorHom.id ⟨A, B, X, D, H⟩) k.toCLM)
    {l : SectorHom ⟨A, B, X, D, O.vertical H (O.vertical K H)⟩
      ⟨A, B, X, D, O.vertical H (O.vacuum D)⟩}
    (hlu : SectorObj.upperFunctor.map l = 𝟙 (⟨A, B, X⟩ : DefectObj))
    (hll : SectorObj.lowerFunctor.map l = 𝟙 (⟨A, B, D⟩ : DefectObj))
    (hl : O.IsVerticalValue (SectorHom.id ⟨A, B, X, D, H⟩) e'.hom l.toCLM) :
    a.hom ≫ l ≫ b.hom = (k : (⟨A, B, X, D, _⟩ : SectorObj) ⟶ ⟨A, B, X, D, _⟩) ≫ t.hom := by
  obtain ⟨Z, hZ⟩ := exists_isCanonicalUnitary (O.standard X) (O.standard D) α hα
  obtain ⟨U, ⟨-, hUr⟩, hU⟩ := exists_twistComposite hu hw hZ
  have hξ : ∀ y v, (Z.trans w) (((O.standard X).right y).unop v) =
      (K.sector.toBimodule.right y).unop ((Z.trans w) v) := fun y v =>
    (congrArg w (hZ.right y v)).trans (hw.2 y (Z v))
  have hv := (O.isBimoduleUnitary_vacuumIso X).2
  let c := O.verticalFusion (O.vertical H K) H
  obtain ⟨Υ, hΥ⟩ := exists_isFirstUnit (X := (O.vertical H K).sector.toBimodule)
    (Y := H.sector.toBimodule) (U := U) hUr c.product c.iso
  refine sectorHom_eq ?_ ?_ fun v => ?_
  · rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, ha.1, hlu, hb.1, hku, ht.1]
    exact congrArg (𝟙 (⟨A, B, X⟩ : DefectObj) ≫ ·) (Category.id_comp (𝟙 _))
  · rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, ha.2.1, hll, hb.2.1, hkl, ht.2.1]
    exact congrArg (𝟙 (⟨A, B, D⟩ : DefectObj) ≫ ·) (Category.id_comp (𝟙 _))
  · obtain ⟨h, rfl⟩ := Υ.surjective v
    obtain ⟨y, rfl⟩ := u.surjective h
    erw [hΥ.apply hUr]
    show SectorHom.toCLM b.hom (l.toCLM (SectorHom.toCLM a.hom _)) =
      SectorHom.toCLM t.hom (k.toCLM _)
    refine ((congrArg (fun z => SectorHom.toCLM b.hom (l.toCLM z))
      (ha.apply (unitVector u hu.2) (unitVector _ hξ) (unitVector U hUr) (u y)
        fun z => hU (unitVector u hu.2) z fun _ => rfl)).trans
      (congrArg (SectorHom.toCLM b.hom) ((IsVerticalValue.apply he'.1 hl (unitVector u hu.2)
        (unitVector u hu.2) _ fun _ => rfl).trans (congrArg (fun z =>
          (O.verticalFusion H (O.vacuum D)).iso
            ((O.verticalFusion H (O.vacuum D)).product.tmul (unitVector u hu.2) z))
          (he'.2.2 hZ (unitVector _ hξ) y fun _ => rfl))))).trans ?_
    refine (hb.2.2.map_tmul (unitVector u hu.2) y).trans (Eq.symm ?_)
    refine (congrArg (SectorHom.toCLM t.hom) (IsVerticalValue.apply rfl hk (unitVector U hUr)
      (unitVector (O.vacuumIso X) hv) (u y) fun z => Eq.symm ((congrArg (SectorHom.toCLM e.hom)
        (hU (unitVector u hu.2) z fun _ => rfl)).trans
          (he.2.2 hZ (unitVector u hu.2) z fun _ => rfl)))).trans ?_
    exact (ht.2.2.map_tmul (unitVector (O.vacuumIso X) hv) 1 (u y) fun z => congrArg (O.vacuumIso X)
      (DFunLike.congr_fun (map_one (O.standard X).rep) z).symm).trans
        (DFunLike.congr_fun (map_one H.sector.toBimodule.left) (u y))

/-- **The second triangle equation** of the unit and the counit. -/
theorem IsTwistUnit.triangle_inverse (hα : Function.Bijective α.toStarAlgHom)
    (hu : O.IsUpperTwist α H u) (hw : O.IsLowerTwist α K w)
    {e} (he : O.IsTwistUnit α u w e) {e'} (he' : O.IsTwistCounit α u w e')
    {a t b} (ha : O.IsAssociatorIso K H K a) (ht : O.IsTopUnit K t) (hb : O.IsBottomUnit K b)
    {k : SectorHom ⟨A, B, D, X, O.vertical (O.vertical K H) K⟩
      ⟨A, B, D, X, O.vertical (O.vacuum D) K⟩}
    (hku : SectorObj.upperFunctor.map k = 𝟙 (⟨A, B, D⟩ : DefectObj))
    (hkl : SectorObj.lowerFunctor.map k = 𝟙 (⟨A, B, X⟩ : DefectObj))
    (hk : O.IsVerticalValue e'.hom (SectorHom.id ⟨A, B, D, X, K⟩) k.toCLM)
    {l : SectorHom ⟨A, B, D, X, O.vertical K (O.vertical H K)⟩
      ⟨A, B, D, X, O.vertical K (O.vacuum X)⟩}
    (hlu : SectorObj.upperFunctor.map l = 𝟙 (⟨A, B, D⟩ : DefectObj))
    (hll : SectorObj.lowerFunctor.map l = 𝟙 (⟨A, B, X⟩ : DefectObj))
    (hl : O.IsVerticalValue (SectorHom.id ⟨A, B, D, X, K⟩) e.hom l.toCLM) :
    a.hom ≫ l ≫ b.hom = (k : (⟨A, B, D, X, _⟩ : SectorObj) ⟶ ⟨A, B, D, X, _⟩) ≫ t.hom := by
  obtain ⟨Z, hZ⟩ := exists_isCanonicalUnitary (O.standard X) (O.standard D) α hα
  obtain ⟨U, ⟨-, hUr⟩, hU⟩ := exists_twistCocomposite hα hu hw hZ
  have hξ : ∀ y v, (Z.trans w) (((O.standard X).right y).unop v) =
      (K.sector.toBimodule.right y).unop ((Z.trans w) v) := fun y v =>
    (congrArg w (hZ.right y v)).trans (hw.2 y (Z v))
  have hv := (O.isBimoduleUnitary_vacuumIso D).2
  let c := O.verticalFusion (O.vertical K H) K
  obtain ⟨Υ, hΥ⟩ := exists_isFirstUnit (X := (O.vertical K H).sector.toBimodule)
    (Y := K.sector.toBimodule) (U := U) hUr c.product c.iso
  refine sectorHom_eq ?_ ?_ fun v => ?_
  · rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, ha.1, hlu, hb.1, hku, ht.1]
    exact congrArg (𝟙 (⟨A, B, D⟩ : DefectObj) ≫ ·) (Category.id_comp (𝟙 _))
  · rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, ha.2.1, hll, hb.2.1, hkl, ht.2.1]
    exact congrArg (𝟙 (⟨A, B, X⟩ : DefectObj) ≫ ·) (Category.id_comp (𝟙 _))
  · obtain ⟨h, rfl⟩ := Υ.surjective v
    obtain ⟨y, rfl⟩ := (Z.trans w).surjective h
    erw [hΥ.apply hUr]
    show SectorHom.toCLM b.hom (l.toCLM (SectorHom.toCLM a.hom _)) =
      SectorHom.toCLM t.hom (k.toCLM _)
    refine ((congrArg (fun z => SectorHom.toCLM b.hom (l.toCLM z))
      (ha.apply (unitVector _ hξ) (unitVector u hu.2) (unitVector U hUr) (w (Z y))
        fun z => hU (unitVector _ hξ) z fun _ => rfl)).trans
      (congrArg (SectorHom.toCLM b.hom) ((IsVerticalValue.apply he.1 hl (unitVector _ hξ)
        (unitVector _ hξ) _ fun _ => rfl).trans (congrArg (fun z =>
          (O.verticalFusion K (O.vacuum X)).iso
            ((O.verticalFusion K (O.vacuum X)).product.tmul (unitVector _ hξ) z))
          (he.2.2 hZ (unitVector u hu.2) y fun _ => rfl))))).trans ?_
    refine (hb.2.2.map_tmul (unitVector _ hξ) y).trans (Eq.symm ?_)
    refine (congrArg (SectorHom.toCLM t.hom) (IsVerticalValue.apply rfl hk (unitVector U hUr)
      (unitVector (O.vacuumIso D) hv) (w (Z y)) fun z => Eq.symm ((congrArg
        (SectorHom.toCLM e'.hom) (hU (unitVector _ hξ) z fun _ => rfl)).trans
          (he'.2.2 hZ (unitVector _ hξ) z fun _ => rfl)))).trans ?_
    exact (ht.2.2.map_tmul (unitVector (O.vacuumIso D) hv) 1 (w (Z y)) fun z =>
      congrArg (O.vacuumIso D) (DFunLike.congr_fun (map_one (O.standard D).rep) z).symm).trans
        (DFunLike.congr_fun (map_one K.sector.toBimodule.left) (w (Z y)))

end Operations

end FieldTheoryResults.ConformalNets

end
