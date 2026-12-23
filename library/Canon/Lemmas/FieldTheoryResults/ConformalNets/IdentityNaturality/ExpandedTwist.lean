/-
The twist of a composite with an identity defect by the fusion of two vacuum sectors.
-/
import Canon.Lemmas.ConformalNet.Dual.FusionUnique
import Canon.Lemmas.FieldTheoryResults.ConformalNets.IdentityNaturality
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.WhiskerComposite

/-!
# Twists through the fusion of two vacuum sectors

A left identity sector read by one twist is read by a second one: the quasi-identity at the
vacuum sector of the defect, followed by the fusion of two vacuum sectors, carries the standard
form of the composite to that of the defect through the upper collapse on the left and the lower
one on the right. The second twist needs no choice of unitaries between the two collapses, so it is
natural when the gap units, the first twist and the presentations of the fused vacuum sectors are.

## Main definitions

* `FieldTheoryResults.ConformalNets.IsExpandedTwist`: the second twist.

## Main results

* `FieldTheoryResults.ConformalNets.IsCollapseHom.natural`: collapses commute with fused isomorphisms.
* `FieldTheoryResults.ConformalNets.exists_isExpandedTwist`: it exists and reads the lower collapse.
* `FieldTheoryResults.ConformalNets.IsExpandedTwist.natural`: it is natural.
-/

open CategoryTheory VonNeumannAlgebra ConformalNet ConformalNet.BiInterval

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

section Collapse

variable {A A' B B' : Net} {D : BicolouredNet A B} {F : BicolouredNet A B}
  {D' : BicolouredNet A' B'} {F' : BicolouredNet A' B'}

/-- **Collapses commute with fused isomorphisms.** -/
theorem IsCollapseHom.natural {φ : BicolouredNet.Fusion (BicolouredNet.identity A) D F}
    {φ' : BicolouredNet.Fusion (BicolouredNet.identity A') D' F'} {c : ℝ → ℝ}
    {hc : IsGapCollapse c} {α : NormalStarAlgHom (F.alg standard).alg (D.alg standard).alg}
    (hα : IsCollapseHom φ hc α)
    {α' : NormalStarAlgHom (F'.alg standard).alg (D'.alg standard).alg}
    (hα' : IsCollapseHom φ' hc α') {a : NetIso A A'} {b : NetIso B B'}
    {ι : DefectIsoOver a a (BicolouredNet.identity A) (BicolouredNet.identity A')}
    (hι : ∀ I x, ι.hom I x = a.hom I.oriented x)
    {e : DefectIsoOver a b D D'} {κ : DefectIsoOver a b F F'}
    (hκ : IsFusedIso φ φ' ι e κ) (x : (F.alg standard).Elements) :
    α' (κ.hom standard x) = e.hom standard (α x) := by
  have key : α'.comp (κ.hom standard) = (e.hom standard).comp α :=
    φ.hom_ext (fun x => by
      show α' (κ.hom standard (φ.left standard x)) = e.hom standard (α (φ.left standard x))
      exact (congrArg α' ((hκ standard).1 x)).trans ((hα'.2.1 _).trans
        (((congrArg (D'.white _) (hι _ x)).trans (e.natural_white _ x).symm).trans
          (congrArg (e.hom standard) (hα.2.1 x)).symm)))
      fun y => by
      show α' (κ.hom standard (φ.right standard y)) = e.hom standard (α (φ.right standard y))
      exact (congrArg α' ((hκ standard).2 y)).trans ((hα'.2.2 _).trans
        ((e.natural _ y).symm.trans (congrArg (e.hom standard) (hα.2.2 y)).symm))
  exact congr_elements x key

end Collapse

variable {O : Operations} {A A' B B' : FiniteNet} {E : Defect A B} {E' : Defect A' B'}
  {U₀ : (O.middle A).space ≃ₗᵢ[ℂ] (O.vacuum (Defect.identity A)).sector.space}
  {p : O.VacuumPresentation (Defect.identity A) E}
  {u : (O.standard E).space ≃ₗᵢ[ℂ] (O.leftUnit E).sector.space}
  {v : (O.standard (O.comp (Defect.identity A) E)).space ≃ₗᵢ[ℂ] (O.leftUnit E).sector.space}

/-- `v` is the twist `u` carried to the standard form of the composite by the quasi-identity at
the vacuum sector and the presentation `p` of the fused vacuum sector. -/
def IsExpandedTwist (O : Operations) {A B : FiniteNet} {E : Defect A B}
    (U₀ : (O.middle A).space ≃ₗᵢ[ℂ] (O.vacuum (Defect.identity A)).sector.space)
    (p : O.VacuumPresentation (Defect.identity A) E)
    (u : (O.standard E).space ≃ₗᵢ[ℂ] (O.leftUnit E).sector.space)
    (v : (O.standard (O.comp (Defect.identity A) E)).space ≃ₗᵢ[ℂ] (O.leftUnit E).sector.space) :
    Prop :=
  ∃ Q, IsFirstUnit (X := (O.vacuum (Defect.identity A)).sector.firstBimodule)
      (Y := (O.vacuum E).sector.secondBimodule) U₀ p.product p.iso Q ∧
    ∀ z η, O.vacuumIso (O.comp (Defect.identity A) E) z = Q (O.vacuumIso E η) → v z = u η

/-- **The expanded twist exists, reads the upper side as it is and the lower one through the lower
collapse.** -/
theorem exists_isExpandedTwist {c d : ℝ → ℝ} {hc : IsGapCollapse c} {hd : IsGapCollapse d}
    (hid : ∀ y, -(2 / 3) ≤ y → c y = y) (hid' : ∀ y, -(2 / 3) ≤ y → d y = y)
    (hU₀ : IsGapUnit c d (O.middle A) U₀) (p : O.VacuumPresentation (Defect.identity A) E)
    {α β : NormalStarAlgHom ((O.comp (Defect.identity A) E).net.alg standard).alg
      (E.net.alg standard).alg}
    (hα : IsCollapseHom (O.fusion (Defect.identity A) E) hc α)
    (hβ : IsCollapseHom (O.fusion (Defect.identity A) E) hd β)
    (hu : ∀ y w, u (((O.standard E).right y).unop w) =
      ((O.leftUnit E).sector.toBimodule.right y).unop (u w))
    (hu' : ∀ x w, u ((O.standard E).rep (α x) w) =
      (O.leftUnit E).sector.toBimodule.left x (u w)) :
    ∃ v, IsExpandedTwist O U₀ p u v ∧
      (∀ n w, v ((O.standard (O.comp (Defect.identity A) E)).rep n w) =
        (O.leftUnit E).sector.toBimodule.left n (v w)) ∧
      ∀ n w, v (((O.standard (O.comp (Defect.identity A) E)).right n).unop w) =
        ((O.leftUnit E).sector.toBimodule.right (β n)).unop (v w) := by
  obtain ⟨Q, hQ⟩ := exists_isFirstUnit (Y := (O.vacuum E).sector.secondBimodule) hU₀.1
    p.product p.iso
  obtain ⟨q₁, q₂⟩ := quasiIdentity_intertwines hc hd hid hid' hU₀
    (H := (O.vacuum E).sector) (C := p) hQ hα hβ
  obtain ⟨hl, hr⟩ := O.isBimoduleUnitary_vacuumIso (O.comp (Defect.identity A) E)
  obtain ⟨hl', hr'⟩ := O.isBimoduleUnitary_vacuumIso E
  let w := O.vacuumIso (O.comp (Defect.identity A) E)
  let w' := O.vacuumIso E
  let v := w.trans (Q.symm.trans (w'.symm.trans u))
  have hv : ∀ z η, w z = Q (w' η) → v z = u η := fun z η h => congrArg u
    ((congrArg w'.symm ((congrArg Q.symm h).trans (Q.symm_apply_apply _))).trans
      (w'.symm_apply_apply η))
  have hz : ∀ z, ∃ η, w z = Q (w' η) := fun z =>
    ⟨w'.symm (Q.symm (w z)), ((congrArg Q (w'.apply_symm_apply _)).trans
      (Q.apply_symm_apply _)).symm⟩
  refine ⟨v, ⟨Q, hQ, hv⟩, fun n z => ?_, fun n z => ?_⟩ <;> obtain ⟨η, h⟩ := hz z
  · rw [hv z η h]
    exact (hv _ _ ((hl n z).trans ((congrArg _ h).trans ((q₁ n _).symm.trans
      (congrArg Q (hl' (α n) η).symm))))).trans (hu' n η)
  · rw [hv z η h]
    exact (hv _ _ ((hr n z).trans ((congrArg _ h).trans ((q₂ n _).symm.trans
      (congrArg Q (hr' (β n) η).symm))))).trans (hu (β n) η)

/-- The expanded twist is unique. -/
theorem IsExpandedTwist.unique
    {v' : (O.standard (O.comp (Defect.identity A) E)).space ≃ₗᵢ[ℂ] (O.leftUnit E).sector.space}
    (h : IsExpandedTwist O U₀ p u v) (h' : IsExpandedTwist O U₀ p u v')
    (hU₀ : ∀ y w, U₀ (((O.middle A).right y).unop w) =
      ((O.vacuum (Defect.identity A)).sector.firstBimodule.right y).unop (U₀ w)) : v = v' := by
  obtain ⟨Q, hQ, hv⟩ := h
  obtain ⟨Q', hQ', hv'⟩ := h'
  obtain rfl := hQ.unique hQ' hU₀
  refine LinearIsometryEquiv.ext fun z => ?_
  have hz := ((congrArg Q ((O.vacuumIso E).apply_symm_apply _)).trans
    (Q.apply_symm_apply (O.vacuumIso (O.comp (Defect.identity A) E) z))).symm
  exact (hv z _ hz).trans (hv' z _ hz).symm

/-- **The expanded twist is natural**, when the gap units, the first twists and the presentations
are. -/
theorem IsExpandedTwist.natural (h : IsExpandedTwist O U₀ p u v)
    {U₀' : (O.middle A').space ≃ₗᵢ[ℂ] (O.vacuum (Defect.identity A')).sector.space}
    {p' : O.VacuumPresentation (Defect.identity A') E'}
    {u' : (O.standard E').space ≃ₗᵢ[ℂ] (O.leftUnit E').sector.space}
    {v' : (O.standard (O.comp (Defect.identity A') E')).space ≃ₗᵢ[ℂ] (O.leftUnit E').sector.space}
    (h' : IsExpandedTwist O U₀' p' u' v')
    (hU₀ : ∀ y w, U₀ (((O.middle A).right y).unop w) =
      ((O.vacuum (Defect.identity A)).sector.firstBimodule.right y).unop (U₀ w))
    (hU₀' : ∀ y w, U₀' (((O.middle A').right y).unop w) =
      ((O.vacuum (Defect.identity A')).sector.firstBimodule.right y).unop (U₀' w))
    {e : DefectHom ⟨A, B, E⟩ ⟨A', B', E'⟩}
    {κ : DefectHom ⟨A, B, O.comp (Defect.identity A) E⟩ ⟨A', B', O.comp (Defect.identity A') E'⟩}
    (hp : Operations.RespectsVacuumMaps p p' (identityFunctor.map (X := A) (Y := A') e.src) e κ)
    (hgap : ∀ {W₀ : (O.middle A).space ≃ₗᵢ[ℂ] (O.middle A').space}
        {f : (O.vacuum (Defect.identity A)).sector.space →L[ℂ]
          (O.vacuum (Defect.identity A')).sector.space},
      IsCanonicalUnitary (O.middle A) (O.middle A') (e.src.hom gluingInterval) W₀ →
        IsVacuumMap (X := (O.vacuum (Defect.identity A)).sector.toBimodule)
          (X' := (O.vacuum (Defect.identity A')).sector.toBimodule)
          (e.src.hom standard.oriented) (O.vacuumIso (Defect.identity A))
          (O.vacuumIso (Defect.identity A')) f →
        ∀ w, f (U₀ w) = U₀' (W₀ w))
    {W₁ : (O.standard E).space ≃ₗᵢ[ℂ] (O.standard E').space}
    (hW₁ : IsCanonicalUnitary (O.standard E) (O.standard E') (e.iso.hom standard) W₁)
    {W₂ : (O.standard (O.comp (Defect.identity A) E)).space ≃ₗᵢ[ℂ]
      (O.standard (O.comp (Defect.identity A') E')).space}
    (hW₂ : IsCanonicalUnitary (O.standard (O.comp (Defect.identity A) E))
      (O.standard (O.comp (Defect.identity A') E')) (κ.iso.hom standard) W₂)
    {a : (O.leftUnit E).sector.space →L[ℂ] (O.leftUnit E').sector.space}
    (ha : ∀ w, a (u w) = u' (W₁ w))
    (z : (O.standard (O.comp (Defect.identity A) E)).space) : a (v z) = v' (W₂ z) := by
  obtain ⟨Q, hQ, hv⟩ := h
  obtain ⟨Q', hQ', hv'⟩ := h'
  obtain ⟨W₀, hT⟩ := hp
  have hW₀ := hT.isCanonicalUnitary
  let ι : DefectHom ⟨A, A, Defect.identity A⟩ ⟨A', A', Defect.identity A'⟩ :=
    identityFunctor.map (X := A) (Y := A') e.src
  have hs : (O.vacuumFunctor.map (X := ⟨A, B, E⟩) (Y := ⟨A', B', E'⟩) e).src = e.src :=
    congrArg DefectHom.src
      (O.vacuumFunctor_map_boundary (X := ⟨A, B, E⟩) (Y := ⟨A', B', E'⟩) e).1
  rw [hs] at hW₀
  obtain ⟨V₁, hV₁, h₁⟩ :=
    (O.isVacuumMap_vacuumFunctor (X := ⟨A, B, E⟩) (Y := ⟨A', B', E'⟩) e).exists_isCanonicalUnitary
  obtain ⟨V₂, hV₂, h₂⟩ := (O.isVacuumMap_vacuumFunctor
    (X := ⟨A, B, O.comp (Defect.identity A) E⟩) (Y := ⟨A', B', O.comp (Defect.identity A') E'⟩)
    κ).exists_isCanonicalUnitary
  obtain rfl := hV₁.unique (e.iso.bijective standard) hW₁
  obtain rfl := hV₂.unique (κ.iso.bijective standard) hW₂
  obtain ⟨η, hη⟩ : ∃ η, O.vacuumIso (O.comp (Defect.identity A) E) z = Q (O.vacuumIso E η) :=
    ⟨(O.vacuumIso E).symm (Q.symm (O.vacuumIso (O.comp (Defect.identity A) E) z)),
      ((congrArg Q ((O.vacuumIso E).apply_symm_apply _)).trans (Q.apply_symm_apply _)).symm⟩
  rw [hv z η hη, ha]
  refine (hv' _ _ ((h₂ z).symm.trans ((congrArg _ hη).trans ?_))).symm
  exact (hQ.natural hQ' hU₀ hU₀' (fun w => hgap hW₀
    (O.isVacuumMap_vacuumFunctor (X := ⟨A, A, Defect.identity A⟩)
      (Y := ⟨A', A', Defect.identity A'⟩) ι) w) hT _).trans (congrArg Q' (h₁ η))

end FieldTheoryResults.ConformalNets
