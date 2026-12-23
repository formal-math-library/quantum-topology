/-
Horizontal fusion of morphisms of sectors over isomorphisms of nets and defects.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.HorizontalFusion
import Canon.Lemmas.FieldTheoryResults.ConformalNets.HorizontalHalves
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.Vertical

/-!
# Horizontal fusion on morphisms over isomorphisms

Two morphisms of sectors that agree on the middle net induce, over any isomorphisms of the fused
defects that carry the images of the parts to those of the parts, exactly one morphism of
horizontal fusions, by the canonical unitary of the middle standard forms.

## Main results

* `FieldTheoryResults.ConformalNets.exists_horizontalHom_over`: the morphism.
* `FieldTheoryResults.ConformalNets.horizontalHom_over_unique`,
  `FieldTheoryResults.ConformalNets.isHorizontalValue_id`, `FieldTheoryResults.ConformalNets.isHorizontalValue_comp`:
  it is unique and functorial.
-/

open CategoryTheory VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

open BiInterval (standard isUpper_standard isLower_standard_reverse isUpper_leftPart
  isUpper_rightPart isLower_leftPart isLower_rightPart)

variable {A B C A' B' C' A'' B'' C'' : FiniteNet}
  {D₁ E₁ : Defect A B} {D₂ E₂ : Defect B C} {F₁ F₂ : Defect A C}
  {D₁' E₁' : Defect A' B'} {D₂' E₂' : Defect B' C'} {F₁' F₂' : Defect A' C'}
  {D₁'' E₁'' : Defect A'' B''} {D₂'' E₂'' : Defect B'' C''} {F₁'' F₂'' : Defect A'' C''}
  {S : StandardForm (B.net.alg gluingInterval).alg}
  {S' : StandardForm (B'.net.alg gluingInterval).alg}
  {S'' : StandardForm (B''.net.alg gluingInterval).alg}
  {φ : BicolouredNet.Fusion D₁.net D₂.net F₁.net} {ψ : BicolouredNet.Fusion E₁.net E₂.net F₂.net}
  {φ' : BicolouredNet.Fusion D₁'.net D₂'.net F₁'.net}
  {ψ' : BicolouredNet.Fusion E₁'.net E₂'.net F₂'.net}
  {φ'' : BicolouredNet.Fusion D₁''.net D₂''.net F₁''.net}
  {ψ'' : BicolouredNet.Fusion E₁''.net E₂''.net F₂''.net}
  {H : DefectSector D₁ E₁} {K : DefectSector D₂ E₂} {L : DefectSector F₁ F₂}
  {H' : DefectSector D₁' E₁'} {K' : DefectSector D₂' E₂'} {L' : DefectSector F₁' F₂'}
  {H'' : DefectSector D₁'' E₁''} {K'' : DefectSector D₂'' E₂''} {L'' : DefectSector F₁'' F₂''}

/-- A map between two horizontal fusions is the one induced by `f` and `g`, over the isomorphism
of the middle nets of `g`. -/
abbrev IsHorizontalValue (c : HorizontalFusion S φ ψ H.sector K.sector L.sector)
    (c' : HorizontalFusion S' φ' ψ' H'.sector K'.sector L'.sector)
    (f : SectorHom ⟨A, B, D₁, E₁, H⟩ ⟨A', B', D₁', E₁', H'⟩)
    (g : SectorHom ⟨B, C, D₂, E₂, K⟩ ⟨B', C', D₂', E₂', K'⟩)
    (T : L.sector.space →L[ℂ] L'.sector.space) : Prop :=
  IsConnesFusionMap (M := D₁.net.alg standard.leftPart) (M' := D₁'.net.alg standard.leftPart)
    (P := E₂.net.alg standard.rightPart) (P' := E₂'.net.alg standard.rightPart)
    (g.src.hom gluingInterval) c.product c.iso c'.product c'.iso f.toCLM g.toCLM T

/-- A morphism of sectors respects the gluing interval on the black side. -/
theorem SectorHom.comm_first (f : SectorHom ⟨A, B, D₁, E₁, H⟩ ⟨A', B', D₁', E₁', H'⟩)
    (α : NetIso B.net B'.net) (hα : f.tgt = α) (n : (B.net.alg gluingInterval).Elements) :
    f.toCLM ∘L (H.sector.firstBimodule.right n).unop =
      (H'.sector.firstBimodule.right (α.hom gluingInterval n)).unop ∘L f.toCLM := by
  subst hα
  refine (f.comm_black _ isBlack_gluingBlack (B.net.map toGluingBlack n)).trans
    (congrArg (fun a => a ∘L f.toCLM) ?_)
  exact congrArg (H'.sector.black _ isBlack_gluingBlack) (f.tgt.natural toGluingBlack n)

/-- A morphism of sectors respects the gluing interval on the white side. -/
theorem SectorHom.comm_second (g : SectorHom ⟨B, C, D₂, E₂, K⟩ ⟨B', C', D₂', E₂', K'⟩)
    (n : (B.net.alg gluingInterval).Elements) :
    g.toCLM ∘L K.sector.secondBimodule.left n =
      K'.sector.secondBimodule.left (g.src.hom gluingInterval n) ∘L g.toCLM := by
  refine (g.comm_white _ isWhite_gluingWhite (B.net.map toGluingWhite n)).trans
    (congrArg (fun a => a ∘L g.toCLM) ?_)
  exact congrArg (K'.sector.white _ isWhite_gluingWhite) (g.src.natural toGluingWhite n)

variable {c : HorizontalFusion S φ ψ H.sector K.sector L.sector}
  {c' : HorizontalFusion S' φ' ψ' H'.sector K'.sector L'.sector}
  {c'' : HorizontalFusion S'' φ'' ψ'' H''.sector K''.sector L''.sector}

/-- **Two morphisms that agree on the middle net induce one of the horizontal fusions.** -/
theorem exists_horizontalHom_over (c : HorizontalFusion S φ ψ H.sector K.sector L.sector)
    (c' : HorizontalFusion S' φ' ψ' H'.sector K'.sector L'.sector)
    (f : SectorHom ⟨A, B, D₁, E₁, H⟩ ⟨A', B', D₁', E₁', H'⟩)
    (g : SectorHom ⟨B, C, D₂, E₂, K⟩ ⟨B', C', D₂', E₂', K'⟩) (hm : f.tgt = g.src)
    (κ₁ : DefectIsoOver f.src g.tgt F₁.net F₁'.net) (κ₂ : DefectIsoOver f.src g.tgt F₂.net F₂'.net)
    (hl₁ : ∀ x, κ₁.hom standard (φ.left standard x) =
      φ'.left standard (f.upper.hom standard.leftPart x))
    (hr₁ : ∀ y, κ₁.hom standard (φ.right standard y) =
      φ'.right standard (g.upper.hom standard.rightPart y))
    (hl₂ : ∀ x, κ₂.hom standard.reverse (ψ.left standard.reverse x) =
      ψ'.left standard.reverse (f.lower.hom standard.reverse.leftPart x))
    (hr₂ : ∀ y, κ₂.hom standard.reverse (ψ.right standard.reverse y) =
      ψ'.right standard.reverse (g.lower.hom standard.reverse.rightPart y)) :
    ∃ k : SectorHom ⟨A, C, F₁, F₂, L⟩ ⟨A', C', F₁', F₂', L'⟩,
      k.src = f.src ∧ k.tgt = g.tgt ∧ (∀ I x, k.upper.hom I x = κ₁.hom I x) ∧
        (∀ I x, k.lower.hom I x = κ₂.hom I x) ∧ IsHorizontalValue c c' f g k.toCLM := by
  let σ := g.src.hom gluingInterval
  have hσ : Function.Bijective σ.toStarAlgHom := g.src.bijective _
  have hf := f.comm_first g.src hm
  obtain ⟨W, hW⟩ := exists_isCanonicalUnitary S S' σ hσ
  obtain ⟨T₀, hT₀⟩ := exists_isFusedOperator (W := W) c.product c'.product
    (f.upper.hom standard.leftPart) (g.lower.hom standard.rightPart) hσ hW hf g.comm_second
  let G : Sector.Gluing H.sector K.sector := ⟨S, c.product⟩
  let G' : Sector.Gluing H'.sector K'.sector := ⟨S', c'.product⟩
  let U : G.space ≃ₗᵢ[ℂ] L.sector.space := c.iso
  let U' : G'.space ≃ₗᵢ[ℂ] L'.sector.space := c'.iso
  let T : L.sector.space →L[ℂ] L'.sector.space :=
    (U'.toContinuousLinearEquiv : G'.space →L[ℂ] _) ∘L T₀ ∘L
      (U.symm.toContinuousLinearEquiv : _ →L[ℂ] G.space)
  have hT : ∀ v, T (U v) = U' (T₀ v) := fun v =>
    congrArg (fun w => U' (T₀ w)) (U.symm_apply_apply v)
  have first : ∀ (a : H.sector.space →L[ℂ] H.sector.space)
      (a' : H'.sector.space →L[ℂ] H'.sector.space) (s : L.sector.space →L[ℂ] L.sector.space)
      (s' : L'.sector.space →L[ℂ] L'.sector.space),
      (∀ y, a ∘L (H.sector.firstBimodule.right y).unop =
        (H.sector.firstBimodule.right y).unop ∘L a) →
      (∀ y, a' ∘L (H'.sector.firstBimodule.right y).unop =
        (H'.sector.firstBimodule.right y).unop ∘L a') →
      f.toCLM ∘L a = a' ∘L f.toCLM →
      G.ActsOnFirst a ((U.symm.toContinuousLinearEquiv : L.sector.space →L[ℂ] G.space) ∘L s ∘L
        (U.toContinuousLinearEquiv : G.space →L[ℂ] L.sector.space)) →
      G'.ActsOnFirst a' ((U'.symm.toContinuousLinearEquiv : L'.sector.space →L[ℂ] G'.space) ∘L
        s' ∘L (U'.toContinuousLinearEquiv : G'.space →L[ℂ] L'.sector.space)) →
      T ∘L s = s' ∘L T := fun a a' s s' ha ha' haa hs hs' => by
    have key : ((U'.symm.toContinuousLinearEquiv : L'.sector.space →L[ℂ] G'.space) ∘L T ∘L s ∘L
          (U.toContinuousLinearEquiv : G.space →L[ℂ] L.sector.space)) =
        ((U'.symm.toContinuousLinearEquiv : L'.sector.space →L[ℂ] G'.space) ∘L s' ∘L T ∘L
          (U.toContinuousLinearEquiv : G.space →L[ℂ] L.sector.space)) :=
      G.product.ext_tmul fun ξ η => by
        obtain ⟨ξ', hξ⟩ := hT₀.exists_boundedVector ξ
        let ξa : G.std.boundedVectors H.sector.firstBimodule :=
          ⟨_, comp_mem_boundedVectors G ha ξ⟩
        let ξa' : G'.std.boundedVectors H'.sector.firstBimodule :=
          ⟨_, comp_mem_boundedVectors G' ha' ξ'⟩
        show U'.symm (T (s (U (G.product.tmul ξ η)))) = U'.symm (s' (T (U (G.product.tmul ξ η))))
        rw [← U.apply_symm_apply (s (U (G.product.tmul ξ η))), hT, hT, U'.symm_apply_apply,
          show U.symm (s (U (G.product.tmul ξ η))) = G.product.tmul ξa η from hs ξ ξa η rfl,
          show T₀ (G.product.tmul ξ η) = G'.product.tmul ξ' (g.toCLM η) from
            hT₀.map_tmul ξ ξ' η hξ]
        exact (hT₀.map_tmul ξa ξa' η fun v => (congrArg a' (hξ v)).trans
          (DFunLike.congr_fun haa (ξ.1 v)).symm).trans (hs' ξ' ξa' (g.toCLM η) rfl).symm
    refine ContinuousLinearMap.ext fun v => U'.symm.injective ?_
    obtain ⟨w, rfl⟩ := U.surjective v
    exact DFunLike.congr_fun key w
  have second : ∀ (b : K.sector.space →L[ℂ] K.sector.space)
      (b' : K'.sector.space →L[ℂ] K'.sector.space) (s : L.sector.space →L[ℂ] L.sector.space)
      (s' : L'.sector.space →L[ℂ] L'.sector.space), g.toCLM ∘L b = b' ∘L g.toCLM →
      G.ActsOnSecond b ((U.symm.toContinuousLinearEquiv : L.sector.space →L[ℂ] G.space) ∘L s ∘L
        (U.toContinuousLinearEquiv : G.space →L[ℂ] L.sector.space)) →
      G'.ActsOnSecond b' ((U'.symm.toContinuousLinearEquiv : L'.sector.space →L[ℂ] G'.space) ∘L
        s' ∘L (U'.toContinuousLinearEquiv : G'.space →L[ℂ] L'.sector.space)) →
      T ∘L s = s' ∘L T := fun b b' s s' hbb hs hs' => by
    have key : ((U'.symm.toContinuousLinearEquiv : L'.sector.space →L[ℂ] G'.space) ∘L T ∘L s ∘L
          (U.toContinuousLinearEquiv : G.space →L[ℂ] L.sector.space)) =
        ((U'.symm.toContinuousLinearEquiv : L'.sector.space →L[ℂ] G'.space) ∘L s' ∘L T ∘L
          (U.toContinuousLinearEquiv : G.space →L[ℂ] L.sector.space)) :=
      G.product.ext_tmul fun ξ η => by
        obtain ⟨ξ', hξ⟩ := hT₀.exists_boundedVector ξ
        show U'.symm (T (s (U (G.product.tmul ξ η)))) = U'.symm (s' (T (U (G.product.tmul ξ η))))
        rw [← U.apply_symm_apply (s (U (G.product.tmul ξ η))), hT, hT, U'.symm_apply_apply,
          show U.symm (s (U (G.product.tmul ξ η))) = G.product.tmul ξ (b η) from hs ξ η,
          show T₀ (G.product.tmul ξ η) = G'.product.tmul ξ' (g.toCLM η) from
            hT₀.map_tmul ξ ξ' η hξ]
        exact (hT₀.map_tmul ξ ξ' _ hξ).trans ((congrArg (fun v => G'.product.tmul ξ' v)
          (DFunLike.congr_fun hbb η)).trans (hs' ξ' (g.toCLM η)).symm)
    refine ContinuousLinearMap.ext fun v => U'.symm.injective ?_
    obtain ⟨w, rfl⟩ := U.surjective v
    exact DFunLike.congr_fun key w
  obtain ⟨h₁, h₂, h₃, h₄⟩ := c.isHorizontalFusionUnitary.halves
  obtain ⟨h₁', h₂', h₃', h₄'⟩ := c'.isHorizontalFusionUnitary.halves
  let P := transportSector rfl rfl κ₁ κ₂ L'.sector
  have hu : ∀ z, T ∘L L.sector.upper _ isUpper_standard z =
      P.upper _ isUpper_standard z ∘L T :=
    Sector.comp_eq_of_generated (f₁ := φ.left standard)
      (f₂ := φ.right standard) (L.sector.upper_normal _ _)
      (P.upper_normal _ _) (fun x => map_star (φ.left standard).toStarAlgHom x)
      (fun y => map_star (φ.right standard).toStarAlgHom y) (φ.generate standard) T
      (fun x => first _ _ _ _ (upper_leftPart_comp_right H.sector isUpper_standard x)
        (upper_leftPart_comp_right H'.sector isUpper_standard _) (f.comm_upper _ _ x) (h₁ x)
        (by
          show G'.ActsOnFirst _ (_ ∘L L'.sector.upper _ isUpper_standard
            (κ₁.hom standard (φ.left standard x)) ∘L _)
          rw [hl₁]
          exact h₁' _))
      fun y => second _ _ _ _ (g.comm_upper _ _ y) (h₂ y) (by
          show G'.ActsOnSecond _ (_ ∘L L'.sector.upper _ isUpper_standard
            (κ₁.hom standard (φ.right standard y)) ∘L _)
          rw [hr₁]
          exact h₂' _)
  have hlow : ∀ z, T ∘L L.sector.lower _ isLower_standard_reverse z =
      P.lower _ isLower_standard_reverse z ∘L T :=
    Sector.comp_eq_of_generated
      (f₁ := ψ.left standard.reverse)
      (f₂ := ψ.right standard.reverse)
      (L.sector.lower_normal _ _) (P.lower_normal _ _)
      (fun x => map_star (ψ.left standard.reverse).toStarAlgHom x)
      (fun y => map_star (ψ.right standard.reverse).toStarAlgHom y)
      (ψ.generate standard.reverse) T
      (fun x => first _ _ _ _ (lower_leftPart_comp_right H.sector x)
        (lower_leftPart_comp_right H'.sector _) (f.comm_lower _ _ x) (h₃ x)
        (by
          show G'.ActsOnFirst _ (_ ∘L L'.sector.lower _ isLower_standard_reverse
            (κ₂.hom standard.reverse (ψ.left standard.reverse x)) ∘L _)
          rw [hl₂]
          exact h₃' _))
      fun y => second _ _ _ _ (g.comm_lower _ _ y) (h₄ y) (by
          show G'.ActsOnSecond _ (_ ∘L L'.sector.lower _ isLower_standard_reverse
            (κ₂.hom standard.reverse (ψ.right standard.reverse y)) ∘L _)
          rw [hr₂]
          exact h₄' _)
  obtain ⟨k, hk⟩ := Sector.exists_hom_of_halves (K := P) A.isConformal C.isConformal F₁.isDefect
    F₂.isDefect T hu hlow
  refine ⟨⟨f.src, g.tgt, κ₁, κ₂, k.toCLM, k.comm_white, k.comm_black, k.comm_upper, k.comm_lower⟩,
    rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, W, hσ, hW, hf, g.comm_second, fun ξ ξ' η e => ?_⟩
  show U'.symm (k.toCLM (U (c.product.tmul ξ η))) = _
  rw [hk]
  exact (congrArg U'.symm (hT _)).trans ((U'.symm_apply_apply _).trans (hT₀.map_tmul ξ ξ' η e))

/-- The morphism of horizontal fusions is the only one. -/
theorem horizontalHom_over_unique {f : SectorHom ⟨A, B, D₁, E₁, H⟩ ⟨A', B', D₁', E₁', H'⟩}
    {g : SectorHom ⟨B, C, D₂, E₂, K⟩ ⟨B', C', D₂', E₂', K'⟩}
    {k k' : SectorHom ⟨A, C, F₁, F₂, L⟩ ⟨A', C', F₁', F₂', L'⟩}
    (hs : k.src = k'.src) (ht : k.tgt = k'.tgt) (hu : ∀ I x, k.upper.hom I x = k'.upper.hom I x)
    (hl : ∀ I x, k.lower.hom I x = k'.lower.hom I x) (h : IsHorizontalValue c c' f g k.toCLM)
    (h' : IsHorizontalValue c c' f g k'.toCLM) : k = k' :=
  SectorHom.ext hs ht hu hl (h.unique h')

/-- Identities induce the identity. -/
theorem isHorizontalValue_id (c : HorizontalFusion S φ ψ H.sector K.sector L.sector) :
    IsHorizontalValue c c (SectorHom.id ⟨A, B, D₁, E₁, H⟩) (SectorHom.id ⟨B, C, D₂, E₂, K⟩)
      (ContinuousLinearMap.id ℂ L.sector.space) :=
  isConnesFusionMap_id _ _

/-- Composites induce composites. -/
theorem isHorizontalValue_comp {f : SectorHom ⟨A, B, D₁, E₁, H⟩ ⟨A', B', D₁', E₁', H'⟩}
    {g : SectorHom ⟨B, C, D₂, E₂, K⟩ ⟨B', C', D₂', E₂', K'⟩}
    {f' : SectorHom ⟨A', B', D₁', E₁', H'⟩ ⟨A'', B'', D₁'', E₁'', H''⟩}
    {g' : SectorHom ⟨B', C', D₂', E₂', K'⟩ ⟨B'', C'', D₂'', E₂'', K''⟩}
    {T : L.sector.space →L[ℂ] L'.sector.space} {T' : L'.sector.space →L[ℂ] L''.sector.space}
    (h : IsHorizontalValue c c' f g T) (h' : IsHorizontalValue c' c'' f' g' T') :
    IsHorizontalValue c c'' (f.comp f') (g.comp g') (T' ∘L T) :=
  h.comp h'

end FieldTheoryResults.ConformalNets

end
