/-
Two horizontal fusions of the same sectors.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.Horizontal

/-!
# Comparing horizontal fusions

Two horizontal fusions of the same two sectors with chosen identifications are joined by exactly
one isomorphism over the identities that is induced by the identities. It commutes with the values
of the two fusions on morphisms.

## Main results

* `FieldTheoryResults.ConformalNets.exists_fusionComparison`: the isomorphism.
* `FieldTheoryResults.ConformalNets.fusionComparison_natural`: it is natural.
-/

open CategoryTheory VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

variable {A B C A' B' C' : FiniteNet} {D₁ E₁ : Defect A B} {D₂ E₂ : Defect B C}
  {F₁ F₂ : Defect A C} {D₁' E₁' : Defect A' B'} {D₂' E₂' : Defect B' C'} {F₁' F₂' : Defect A' C'}
  {S : StandardForm (B.net.alg gluingInterval).alg}
  {S' : StandardForm (B'.net.alg gluingInterval).alg}
  {φ : BicolouredNet.Fusion D₁.net D₂.net F₁.net} {ψ : BicolouredNet.Fusion E₁.net E₂.net F₂.net}
  {φ' : BicolouredNet.Fusion D₁'.net D₂'.net F₁'.net}
  {ψ' : BicolouredNet.Fusion E₁'.net E₂'.net F₂'.net}
  {H : DefectSector D₁ E₁} {K : DefectSector D₂ E₂} {L M : DefectSector F₁ F₂}
  {H' : DefectSector D₁' E₁'} {K' : DefectSector D₂' E₂'} {L' M' : DefectSector F₁' F₂'}

/-- **Two horizontal fusions of the same sectors are isomorphic** over the identities, by the map
that the identities induce. -/
theorem exists_fusionComparison (c : HorizontalFusion S φ ψ H.sector K.sector L.sector)
    (d : HorizontalFusion S φ ψ H.sector K.sector M.sector) :
    ∃ e : (⟨A, C, F₁, F₂, L⟩ : SectorObj) ≅ ⟨A, C, F₁, F₂, M⟩,
      SectorObj.upperFunctor.map e.hom = 𝟙 (⟨A, C, F₁⟩ : DefectObj) ∧
      SectorObj.lowerFunctor.map e.hom = 𝟙 (⟨A, C, F₂⟩ : DefectObj) ∧
      IsHorizontalValue c d (SectorHom.id ⟨A, B, D₁, E₁, H⟩) (SectorHom.id ⟨B, C, D₂, E₂, K⟩)
        (SectorHom.toCLM e.hom) := by
  obtain ⟨k, hs, ht, hu, hl, hk⟩ := exists_horizontalHom_over c d (SectorHom.id _) (SectorHom.id _)
    rfl (DefectIsoOver.id F₁.net) (DefectIsoOver.id F₂.net) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) fun _ => rfl
  obtain ⟨l, hs', ht', hu', hl', hl''⟩ := exists_horizontalHom_over d c (SectorHom.id _)
    (SectorHom.id _) rfl (DefectIsoOver.id F₁.net) (DefectIsoOver.id F₂.net) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) fun _ => rfl
  refine ⟨⟨k, l, ?_, ?_⟩, DefectHom.ext hs ht hu, DefectHom.ext hs ht hl, hk⟩
  · refine horizontalHom_over_unique (k := k.comp l) (k' := SectorHom.id _) (f := SectorHom.id _)
      (g := SectorHom.id _) ?_ ?_ (fun I x => ?_) (fun I x => ?_)
      (isHorizontalValue_comp hk hl'') (isHorizontalValue_id c)
    · show k.src.comp l.src = _
      rw [hs, hs']; rfl
    · show k.tgt.comp l.tgt = _
      rw [ht, ht']; rfl
    · show l.upper.hom I (k.upper.hom I x) = x
      rw [hu, hu']; rfl
    · show l.lower.hom I (k.lower.hom I x) = x
      rw [hl, hl']; rfl
  · refine horizontalHom_over_unique (k := l.comp k) (k' := SectorHom.id _) (f := SectorHom.id _)
      (g := SectorHom.id _) ?_ ?_ (fun I x => ?_) (fun I x => ?_)
      (isHorizontalValue_comp hl'' hk) (isHorizontalValue_id d)
    · show l.src.comp k.src = _
      rw [hs, hs']; rfl
    · show l.tgt.comp k.tgt = _
      rw [ht, ht']; rfl
    · show k.upper.hom I (l.upper.hom I x) = x
      rw [hu', hu]; rfl
    · show k.lower.hom I (l.lower.hom I x) = x
      rw [hl', hl]; rfl

/-- **The comparison is natural** for the values of the two fusions on morphisms. -/
theorem fusionComparison_natural {c : HorizontalFusion S φ ψ H.sector K.sector L.sector}
    {d : HorizontalFusion S φ ψ H.sector K.sector M.sector}
    {c' : HorizontalFusion S' φ' ψ' H'.sector K'.sector L'.sector}
    {d' : HorizontalFusion S' φ' ψ' H'.sector K'.sector M'.sector}
    {e : (⟨A, C, F₁, F₂, L⟩ : SectorObj) ⟶ ⟨A, C, F₁, F₂, M⟩}
    {e' : (⟨A', C', F₁', F₂', L'⟩ : SectorObj) ⟶ ⟨A', C', F₁', F₂', M'⟩}
    (heu : SectorObj.upperFunctor.map e = 𝟙 (⟨A, C, F₁⟩ : DefectObj))
    (hel : SectorObj.lowerFunctor.map e = 𝟙 (⟨A, C, F₂⟩ : DefectObj))
    (he : IsHorizontalValue c d (SectorHom.id ⟨A, B, D₁, E₁, H⟩)
      (SectorHom.id ⟨B, C, D₂, E₂, K⟩) (SectorHom.toCLM e))
    (heu' : SectorObj.upperFunctor.map e' = 𝟙 (⟨A', C', F₁'⟩ : DefectObj))
    (hel' : SectorObj.lowerFunctor.map e' = 𝟙 (⟨A', C', F₂'⟩ : DefectObj))
    (he' : IsHorizontalValue c' d' (SectorHom.id ⟨A', B', D₁', E₁', H'⟩)
      (SectorHom.id ⟨B', C', D₂', E₂', K'⟩) (SectorHom.toCLM e'))
    {f : SectorHom ⟨A, B, D₁, E₁, H⟩ ⟨A', B', D₁', E₁', H'⟩}
    {g : SectorHom ⟨B, C, D₂, E₂, K⟩ ⟨B', C', D₂', E₂', K'⟩}
    {k : (⟨A, C, F₁, F₂, L⟩ : SectorObj) ⟶ ⟨A', C', F₁', F₂', L'⟩}
    {l : (⟨A, C, F₁, F₂, M⟩ : SectorObj) ⟶ ⟨A', C', F₁', F₂', M'⟩}
    (hu : SectorObj.upperFunctor.map k = SectorObj.upperFunctor.map l)
    (hl : SectorObj.lowerFunctor.map k = SectorObj.lowerFunctor.map l)
    (hk : IsHorizontalValue c c' f g (SectorHom.toCLM k))
    (hl' : IsHorizontalValue d d' f g (SectorHom.toCLM l)) : k ≫ e' = e ≫ l := by
  have hup : SectorObj.upperFunctor.map (k ≫ e') = SectorObj.upperFunctor.map (e ≫ l) := by
    rw [Functor.map_comp, Functor.map_comp]
    exact (congrArg (_ ≫ ·) heu').trans ((Category.comp_id _).trans
      ((hu.trans (Category.id_comp _).symm).trans (congrArg (· ≫ _) heu).symm))
  have hlo : SectorObj.lowerFunctor.map (k ≫ e') = SectorObj.lowerFunctor.map (e ≫ l) := by
    rw [Functor.map_comp, Functor.map_comp]
    exact (congrArg (_ ≫ ·) hel').trans ((Category.comp_id _).trans
      ((hl.trans (Category.id_comp _).symm).trans (congrArg (· ≫ _) hel).symm))
  have h₁ := isHorizontalValue_comp hk he'
  have h₂ := isHorizontalValue_comp he hl'
  rw [show f.comp (SectorHom.id _) = f from
      SectorHom.ext rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) f.toCLM.id_comp,
    show g.comp (SectorHom.id _) = g from
      SectorHom.ext rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) g.toCLM.id_comp] at h₁
  rw [show (SectorHom.id _).comp f = f from
      SectorHom.ext rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) f.toCLM.comp_id,
    show (SectorHom.id _).comp g = g from
      SectorHom.ext rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) g.toCLM.comp_id] at h₂
  exact horizontalHom_over_unique (congrArg DefectHom.src hup :) (congrArg DefectHom.tgt hup :)
    (fun I x => (congrArg (fun q : DefectHom _ _ => q.iso.hom I x) hup :))
    (fun I x => (congrArg (fun q : DefectHom _ _ => q.iso.hom I x) hlo :)) h₁ h₂

end FieldTheoryResults.ConformalNets

end
