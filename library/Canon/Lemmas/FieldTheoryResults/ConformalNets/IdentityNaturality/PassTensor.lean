/-
The left identity pass of tensor products.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.IdentityNaturality.ExpandedTwist
import Canon.Lemmas.FieldTheoryResults.ConformalNets.IdentityNaturality.Pass
import Canon.Lemmas.FieldTheoryResults.ConformalNets.IdentityNaturality.TensorUnits
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorTensorLaws.HorizontalInterchange

/-!
# The left identity pass of tensor products

Identify the spaces under the pass of one sector with tensor products of those of two others, so
that gap units, twists and presentations are tensor products and fusions are compared by
interchanges. Then the expanded twist and the pass are tensor products of those of the two.

## Main results

* `FieldTheoryResults.ConformalNets.IsExpandedTwist.tensor`: expanded twists of tensor products.
* `FieldTheoryResults.ConformalNets.IsLeftPass.tensor`: passes of tensor products.
-/

open VonNeumannAlgebra VonNeumannAlgebra.HilbertTensor ConformalNet ConformalNet.BiInterval

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

/-- A tensor product of operators at a vector known to be a product. -/
theorem map_apply_of_eq {H H' K K' : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup K'] [InnerProductSpace ℂ K'] {f : H →L[ℂ] H'} {g : K →L[ℂ] K'}
    {t : HilbertTensor H K} {a : H} {b : K} (h : t = tensorVector a b) :
    map f g t = tensorVector (f a) (g b) :=
  (congrArg (map f g) h).trans (map_tensorVector _ _ _ _)

/-- A tensor product of two composites of three unitaries, applied. -/
theorem map_three_unitaries {G G' J J' K K' L L' : Type} [NormedAddCommGroup G]
    [InnerProductSpace ℂ G] [NormedAddCommGroup G'] [InnerProductSpace ℂ G']
    [NormedAddCommGroup J] [InnerProductSpace ℂ J] [NormedAddCommGroup J'] [InnerProductSpace ℂ J']
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [NormedAddCommGroup K'] [InnerProductSpace ℂ K']
    [NormedAddCommGroup L] [InnerProductSpace ℂ L] [NormedAddCommGroup L'] [InnerProductSpace ℂ L']
    {q : G ≃ₗᵢ[ℂ] J} {q' : G' ≃ₗᵢ[ℂ] J'} {s : J ≃ₗᵢ[ℂ] K} {s' : J' ≃ₗᵢ[ℂ] K'} {p : K ≃ₗᵢ[ℂ] L}
    {p' : K' ≃ₗᵢ[ℂ] L'} {r : G ≃ₗᵢ[ℂ] L} {r' : G' ≃ₗᵢ[ℂ] L'} (he : ∀ a, p (s (q a)) = r a)
    (he' : ∀ b, p' (s' (q' b)) = r' b) {t : HilbertTensor G G'} {x : HilbertTensor J J'}
    (h : x = map (q.toContinuousLinearEquiv : G →L[ℂ] J)
      (q'.toContinuousLinearEquiv : G' →L[ℂ] J') t) :
    map (r.toContinuousLinearEquiv : G →L[ℂ] L) (r'.toContinuousLinearEquiv : G' →L[ℂ] L') t =
      map (p.toContinuousLinearEquiv : K →L[ℂ] L) (p'.toContinuousLinearEquiv : K' →L[ℂ] L')
        (map (s.toContinuousLinearEquiv : J →L[ℂ] K) (s'.toContinuousLinearEquiv : J' →L[ℂ] K')
          x) := by
  subst h
  refine DFunLike.congr_fun (HilbertTensor.ext
    (f := map (r.toContinuousLinearEquiv : G →L[ℂ] L) (r'.toContinuousLinearEquiv : G' →L[ℂ] L'))
    (g := map (p.toContinuousLinearEquiv : K →L[ℂ] L) (p'.toContinuousLinearEquiv : K' →L[ℂ] L') ∘L
      map (s.toContinuousLinearEquiv : J →L[ℂ] K) (s'.toContinuousLinearEquiv : J' →L[ℂ] K') ∘L
      map (q.toContinuousLinearEquiv : G →L[ℂ] J) (q'.toContinuousLinearEquiv : G' →L[ℂ] J'))
    fun a b => ?_) t
  simp [he, he']

variable {O : Operations} {A A' A'' B B' B'' : FiniteNet} {D E : Defect A B} {D' E' : Defect A' B'}
  {D'' E'' : Defect A'' B''}
  {U₀ : (O.middle A).space ≃ₗᵢ[ℂ] (O.vacuum (Defect.identity A)).sector.space}
  {U₀' : (O.middle A').space ≃ₗᵢ[ℂ] (O.vacuum (Defect.identity A')).sector.space}
  {U₀'' : (O.middle A'').space ≃ₗᵢ[ℂ] (O.vacuum (Defect.identity A'')).sector.space}
  {w₀ : (O.middle A'').space ≃ₗᵢ[ℂ] HilbertTensor (O.middle A).space (O.middle A').space}
  {U : (O.vacuum (Defect.identity A'')).sector.space ≃ₗᵢ[ℂ] HilbertTensor
    (O.vacuum (Defect.identity A)).sector.space (O.vacuum (Defect.identity A')).sector.space}
  (hU₀ : ∀ y z, U₀ (((O.middle A).right y).unop z) =
    ((O.vacuum (Defect.identity A)).sector.firstBimodule.right y).unop (U₀ z))
  (hU₀' : ∀ y z, U₀' (((O.middle A').right y).unop z) =
    ((O.vacuum (Defect.identity A')).sector.firstBimodule.right y).unop (U₀' z))
  (hU₀'' : ∀ y z, U₀'' (((O.middle A'').right y).unop z) =
    ((O.vacuum (Defect.identity A'')).sector.firstBimodule.right y).unop (U₀'' z))
  (hgap : ∀ z, U (U₀'' z) = map
    (U₀.toContinuousLinearEquiv : _ →L[ℂ] (O.vacuum (Defect.identity A)).sector.space)
    (U₀'.toContinuousLinearEquiv : _ →L[ℂ] (O.vacuum (Defect.identity A')).sector.space) (w₀ z))

include hU₀ hU₀' hU₀'' hgap

/-- **The expanded twist of a tensor product is the tensor product of the expanded twists**, when
the presentations and the first twists are. -/
theorem IsExpandedTwist.tensor {p : O.VacuumPresentation (Defect.identity A) E}
    {p' : O.VacuumPresentation (Defect.identity A') E'}
    {p'' : O.VacuumPresentation (Defect.identity A'') E''}
    {u : (O.standard E).space ≃ₗᵢ[ℂ] (O.leftUnit E).sector.space}
    {u' : (O.standard E').space ≃ₗᵢ[ℂ] (O.leftUnit E').sector.space}
    {u'' : (O.standard E'').space ≃ₗᵢ[ℂ] (O.leftUnit E'').sector.space}
    {v : (O.standard (O.comp (Defect.identity A) E)).space ≃ₗᵢ[ℂ] (O.leftUnit E).sector.space}
    {v' : (O.standard (O.comp (Defect.identity A') E')).space ≃ₗᵢ[ℂ] (O.leftUnit E').sector.space}
    {v'' : (O.standard (O.comp (Defect.identity A'') E'')).space ≃ₗᵢ[ℂ]
      (O.leftUnit E'').sector.space}
    (h : IsExpandedTwist O U₀ p u v) (h' : IsExpandedTwist O U₀' p' u' v')
    (h'' : IsExpandedTwist O U₀'' p'' u'' v'')
    {V : (O.vacuum E'').sector.space ≃ₗᵢ[ℂ]
      HilbertTensor (O.vacuum E).sector.space (O.vacuum E').sector.space}
    {w₁ : (O.standard E'').space ≃ₗᵢ[ℂ] HilbertTensor (O.standard E).space (O.standard E').space}
    (hV : ∀ η, V (O.vacuumIso E'' η) = map
      ((O.vacuumIso E).toContinuousLinearEquiv : _ →L[ℂ] (O.vacuum E).sector.space)
      ((O.vacuumIso E').toContinuousLinearEquiv : _ →L[ℂ] (O.vacuum E').sector.space) (w₁ η))
    {Wc : (O.vacuum (O.comp (Defect.identity A'') E'')).sector.space ≃ₗᵢ[ℂ] HilbertTensor
      (O.vacuum (O.comp (Defect.identity A) E)).sector.space
      (O.vacuum (O.comp (Defect.identity A') E')).sector.space}
    {w₂ : (O.standard (O.comp (Defect.identity A'') E'')).space ≃ₗᵢ[ℂ] HilbertTensor
      (O.standard (O.comp (Defect.identity A) E)).space
      (O.standard (O.comp (Defect.identity A') E')).space}
    (hW : ∀ z, Wc (O.vacuumIso (O.comp (Defect.identity A'') E'') z) = map
      ((O.vacuumIso (O.comp (Defect.identity A) E)).toContinuousLinearEquiv :
        _ →L[ℂ] (O.vacuum (O.comp (Defect.identity A) E)).sector.space)
      ((O.vacuumIso (O.comp (Defect.identity A') E')).toContinuousLinearEquiv :
        _ →L[ℂ] (O.vacuum (O.comp (Defect.identity A') E')).sector.space) (w₂ z))
    (hp : IsHorizontalInterchange p p' p'' w₀ U V Wc (ContinuousLinearMap.id ℂ _))
    {Ub : (O.leftUnit E'').sector.space ≃ₗᵢ[ℂ]
      HilbertTensor (O.leftUnit E).sector.space (O.leftUnit E').sector.space}
    (hub : ∀ η, Ub (u'' η) = map
      (u.toContinuousLinearEquiv : _ →L[ℂ] (O.leftUnit E).sector.space)
      (u'.toContinuousLinearEquiv : _ →L[ℂ] (O.leftUnit E').sector.space) (w₁ η))
    (z : (O.standard (O.comp (Defect.identity A'') E'')).space) :
    Ub (v'' z) = map (v.toContinuousLinearEquiv : _ →L[ℂ] (O.leftUnit E).sector.space)
      (v'.toContinuousLinearEquiv : _ →L[ℂ] (O.leftUnit E').sector.space) (w₂ z) := by
  obtain ⟨Q, hQ, hv⟩ := h
  obtain ⟨Q', hQ', hv'⟩ := h'
  obtain ⟨Q'', hQ'', hv''⟩ := h''
  refine DFunLike.congr_fun (SectorObj.operator_ext w₂
    (S := Ub.toLinearIsometry.toContinuousLinearMap ∘L
      (v''.toContinuousLinearEquiv : _ →L[ℂ] (O.leftUnit E'').sector.space))
    (T := map (v.toContinuousLinearEquiv : _ →L[ℂ] (O.leftUnit E).sector.space)
      (v'.toContinuousLinearEquiv : _ →L[ℂ] (O.leftUnit E').sector.space) ∘L
        w₂.toLinearIsometry.toContinuousLinearMap) fun a b => ?_) z
  let z₀ := w₂.symm (tensorVector a b)
  let ηa := (O.vacuumIso E).symm (Q.symm (O.vacuumIso _ a))
  let ηb := (O.vacuumIso E').symm (Q'.symm (O.vacuumIso _ b))
  have ha : O.vacuumIso (O.comp (Defect.identity A) E) a = Q (O.vacuumIso E ηa) :=
    ((congrArg Q ((O.vacuumIso E).apply_symm_apply _)).trans (Q.apply_symm_apply _)).symm
  have hb : O.vacuumIso (O.comp (Defect.identity A') E') b = Q' (O.vacuumIso E' ηb) :=
    ((congrArg Q' ((O.vacuumIso E').apply_symm_apply _)).trans (Q'.apply_symm_apply _)).symm
  let η := w₁.symm (tensorVector ηa ηb)
  have hz : O.vacuumIso (O.comp (Defect.identity A'') E'') z₀ = Q'' (O.vacuumIso E'' η) := by
    refine Wc.injective ?_
    refine ((hW z₀).trans ?_).trans
      (firstUnit_tensor (R₁ := p.product) (R₂ := p'.product) (R := p''.product)
        (U := U) (V := V) (i₁ := p.iso) (i₂ := p'.iso) (i := p''.iso)
        (Θ := ContinuousLinearMap.id ℂ _) (W := Wc) hp hU₀ hU₀' hU₀'' hgap hQ hQ' hQ'' _).symm
    have hη := (hV η).trans (map_apply_of_eq (a := ηa) (b := ηb) (w₁.apply_symm_apply _))
    refine (map_apply_of_eq (a := a) (b := b) (w₂.apply_symm_apply _)).trans ?_
    refine Eq.trans ?_ (map_apply_of_eq hη).symm
    exact congrArg₂ tensorVector ha hb
  refine ((congrArg Ub (hv'' z₀ η hz)).trans (hub η)).trans ?_
  refine (map_apply_of_eq (a := ηa) (b := ηb) (w₁.apply_symm_apply _)).trans ?_
  refine Eq.trans ?_ (map_apply_of_eq (a := a) (b := b) (w₂.apply_symm_apply _)).symm
  exact congrArg₂ tensorVector (hv a ηa ha).symm (hv' b ηb hb).symm

/-- **The pass of a tensor product is the tensor product of the passes**, when the twists are and
the fusions are compared by interchanges. -/
theorem IsLeftPass.tensor {H : DefectSector D E} {H' : DefectSector D' E'}
    {H'' : DefectSector D'' E''}
    {u : (O.standard D).space ≃ₗᵢ[ℂ] (O.leftUnit D).sector.space}
    {u' : (O.standard D').space ≃ₗᵢ[ℂ] (O.leftUnit D').sector.space}
    {u'' : (O.standard D'').space ≃ₗᵢ[ℂ] (O.leftUnit D'').sector.space}
    {v : (O.standard (O.comp (Defect.identity A) E)).space ≃ₗᵢ[ℂ] (O.leftUnit E).sector.space}
    {v' : (O.standard (O.comp (Defect.identity A') E')).space ≃ₗᵢ[ℂ] (O.leftUnit E').sector.space}
    {v'' : (O.standard (O.comp (Defect.identity A'') E'')).space ≃ₗᵢ[ℂ]
      (O.leftUnit E'').sector.space}
    {P : (O.vertical (O.whiskerLeft (Defect.identity A) H) (O.leftUnit E)).sector.space ≃ₗᵢ[ℂ]
      (O.vertical (O.leftUnit D) H).sector.space}
    {P' : (O.vertical (O.whiskerLeft (Defect.identity A') H') (O.leftUnit E')).sector.space ≃ₗᵢ[ℂ]
      (O.vertical (O.leftUnit D') H').sector.space}
    {P'' : (O.vertical (O.whiskerLeft (Defect.identity A'') H'')
        (O.leftUnit E'')).sector.space ≃ₗᵢ[ℂ] (O.vertical (O.leftUnit D'') H'').sector.space}
    (h : IsLeftPass O H U₀ u v P) (h' : IsLeftPass O H' U₀' u' v' P')
    (h'' : IsLeftPass O H'' U₀'' u'' v'' P'')
    (hu : ∀ y w, u (((O.standard D).right y).unop w) =
      ((O.leftUnit D).sector.toBimodule.right y).unop (u w))
    (hu' : ∀ y w, u' (((O.standard D').right y).unop w) =
      ((O.leftUnit D').sector.toBimodule.right y).unop (u' w))
    (hu'' : ∀ y w, u'' (((O.standard D'').right y).unop w) =
      ((O.leftUnit D'').sector.toBimodule.right y).unop (u'' w))
    {V : H''.sector.space ≃ₗᵢ[ℂ] HilbertTensor H.sector.space H'.sector.space}
    {G₀ G₀' : BicolouredNet A''.net B''.net}
    {L : ConformalNet.Sector G₀ G₀'}
    {Wq : L.space ≃ₗᵢ[ℂ] HilbertTensor (O.whiskerLeft (Defect.identity A) H).sector.space
      (O.whiskerLeft (Defect.identity A') H').sector.space}
    {m : (O.whiskerLeft (Defect.identity A'') H'').sector.space →L[ℂ] L.space}
    (hm : IsHorizontalInterchange (O.leftFusion (Defect.identity A) H)
      (O.leftFusion (Defect.identity A') H') (O.leftFusion (Defect.identity A'') H'') w₀ U V Wq m)
    {w₁ : (O.standard D'').space ≃ₗᵢ[ℂ] HilbertTensor (O.standard D).space (O.standard D').space}
    {Ua : (O.leftUnit D'').sector.space ≃ₗᵢ[ℂ]
      HilbertTensor (O.leftUnit D).sector.space (O.leftUnit D').sector.space}
    (hua : ∀ z, Ua (u'' z) = map
      (u.toContinuousLinearEquiv : _ →L[ℂ] (O.leftUnit D).sector.space)
      (u'.toContinuousLinearEquiv : _ →L[ℂ] (O.leftUnit D').sector.space) (w₁ z))
    {w₂ : (O.standard (O.comp (Defect.identity A'') E'')).space ≃ₗᵢ[ℂ] HilbertTensor
      (O.standard (O.comp (Defect.identity A) E)).space
      (O.standard (O.comp (Defect.identity A') E')).space}
    {Ub : (O.leftUnit E'').sector.space ≃ₗᵢ[ℂ]
      HilbertTensor (O.leftUnit E).sector.space (O.leftUnit E').sector.space}
    (hub : ∀ z, Ub (v'' z) = map
      (v.toContinuousLinearEquiv : _ →L[ℂ] (O.leftUnit E).sector.space)
      (v'.toContinuousLinearEquiv : _ →L[ℂ] (O.leftUnit E').sector.space) (w₂ z))
    {Um : (O.whiskerLeft (Defect.identity A'') H'').sector.space ≃ₗᵢ[ℂ] HilbertTensor
      (O.whiskerLeft (Defect.identity A) H).sector.space
      (O.whiskerLeft (Defect.identity A') H').sector.space}
    (hUm : ∀ x, Um x = Wq (m x))
    (hbdd : ∀ (ξ₁ : (O.standard (O.comp (Defect.identity A) E)).boundedVectors
        (O.whiskerLeft (Defect.identity A) H).sector.toBimodule)
      (ξ₂ : (O.standard (O.comp (Defect.identity A') E')).boundedVectors
        (O.whiskerLeft (Defect.identity A') H').sector.toBimodule),
      ∃ ξ : (O.standard (O.comp (Defect.identity A'') E'')).boundedVectors
          (O.whiskerLeft (Defect.identity A'') H'').sector.toBimodule,
        ∀ z, Um (ξ.1 z) = map ξ₁.1 ξ₂.1 (w₂ z))
    {L₁ : Type} [NormedAddCommGroup L₁] [InnerProductSpace ℂ L₁]
    {U₁ : L₁ ≃ₗᵢ[ℂ] HilbertTensor (O.vertical (O.leftUnit D) H).sector.space
      (O.vertical (O.leftUnit D') H').sector.space}
    {T₁ : (O.vertical (O.leftUnit D'') H'').sector.space →L[ℂ] L₁}
    (hT₁ : ∀ (ξ₁ : (O.standard D).boundedVectors (O.leftUnit D).sector.toBimodule)
        (ξ₂ : (O.standard D').boundedVectors (O.leftUnit D').sector.toBimodule)
        (ξ : (O.standard D'').boundedVectors (O.leftUnit D'').sector.toBimodule) η₁ η₂,
      (∀ v, Ua (ξ.1 v) = map ξ₁.1 ξ₂.1 (w₁ v)) →
        U₁ (T₁ ((O.verticalFusion (O.leftUnit D'') H'').iso
          ((O.verticalFusion (O.leftUnit D'') H'').product.tmul ξ
            (V.symm (tensorVector η₁ η₂))))) =
          tensorVector ((O.verticalFusion (O.leftUnit D) H).iso
              ((O.verticalFusion (O.leftUnit D) H).product.tmul ξ₁ η₁))
            ((O.verticalFusion (O.leftUnit D') H').iso
              ((O.verticalFusion (O.leftUnit D') H').product.tmul ξ₂ η₂)))
    {L₂ : Type} [NormedAddCommGroup L₂] [InnerProductSpace ℂ L₂]
    {U₂ : L₂ ≃ₗᵢ[ℂ] HilbertTensor
      (O.vertical (O.whiskerLeft (Defect.identity A) H) (O.leftUnit E)).sector.space
      (O.vertical (O.whiskerLeft (Defect.identity A') H') (O.leftUnit E')).sector.space}
    {T₂ : (O.vertical (O.whiskerLeft (Defect.identity A'') H'')
      (O.leftUnit E'')).sector.space →L[ℂ] L₂}
    (hT₂ : ∀ (ξ₁ : (O.standard (O.comp (Defect.identity A) E)).boundedVectors
        (O.whiskerLeft (Defect.identity A) H).sector.toBimodule)
      (ξ₂ : (O.standard (O.comp (Defect.identity A') E')).boundedVectors
        (O.whiskerLeft (Defect.identity A') H').sector.toBimodule)
      (ξ : (O.standard (O.comp (Defect.identity A'') E'')).boundedVectors
        (O.whiskerLeft (Defect.identity A'') H'').sector.toBimodule) η₁ η₂,
      (∀ v, Um (ξ.1 v) = map ξ₁.1 ξ₂.1 (w₂ v)) →
        U₂ (T₂ ((O.verticalFusion (O.whiskerLeft (Defect.identity A'') H'') (O.leftUnit E'')).iso
          ((O.verticalFusion (O.whiskerLeft (Defect.identity A'') H'')
            (O.leftUnit E'')).product.tmul ξ (Ub.symm (tensorVector η₁ η₂))))) =
          tensorVector ((O.verticalFusion (O.whiskerLeft (Defect.identity A) H) (O.leftUnit E)).iso
              ((O.verticalFusion (O.whiskerLeft (Defect.identity A) H)
                (O.leftUnit E)).product.tmul ξ₁ η₁))
            ((O.verticalFusion (O.whiskerLeft (Defect.identity A') H') (O.leftUnit E')).iso
              ((O.verticalFusion (O.whiskerLeft (Defect.identity A') H')
                (O.leftUnit E')).product.tmul ξ₂ η₂)))
    (z : (O.vertical (O.whiskerLeft (Defect.identity A'') H'') (O.leftUnit E'')).sector.space) :
    U₁ (T₁ (P'' z)) = map
      (P.toContinuousLinearEquiv : _ →L[ℂ] (O.vertical (O.leftUnit D) H).sector.space)
      (P'.toContinuousLinearEquiv : _ →L[ℂ] (O.vertical (O.leftUnit D') H').sector.space)
      (U₂ (T₂ z)) := by
  obtain ⟨Q, Υ₁, Υ₂, hQ, hΥ₁, hΥ₂, e⟩ := h
  obtain ⟨Q', Υ₁', Υ₂', hQ', hΥ₁', hΥ₂', e'⟩ := h'
  obtain ⟨Q'', Υ₁'', Υ₂'', hQ'', hΥ₁'', hΥ₂'', e''⟩ := h''
  obtain ⟨q, rfl⟩ := Υ₂''.surjective z
  obtain ⟨η, rfl⟩ := Q''.surjective q
  have h₀ := firstUnit_tensor
    (R₁ := (O.leftFusion (Defect.identity A) H).product)
    (R₂ := (O.leftFusion (Defect.identity A') H').product)
    (R := (O.leftFusion (Defect.identity A'') H'').product)
    (i₁ := (O.leftFusion (Defect.identity A) H).iso)
    (i₂ := (O.leftFusion (Defect.identity A') H').iso)
    (i := (O.leftFusion (Defect.identity A'') H'').iso) (U := U) (V := V) (W := Wq) (Θ := m)
    hm hU₀ hU₀' hU₀'' hgap hQ hQ' hQ'' η
  have h₁ := firstUnit_tensor
    (R₁ := (O.verticalFusion (O.leftUnit D) H).product)
    (R₂ := (O.verticalFusion (O.leftUnit D') H').product)
    (R := (O.verticalFusion (O.leftUnit D'') H'').product)
    (i₁ := (O.verticalFusion (O.leftUnit D) H).iso)
    (i₂ := (O.verticalFusion (O.leftUnit D') H').iso)
    (i := (O.verticalFusion (O.leftUnit D'') H'').iso) (U := Ua) (V := V) (W := U₁) (Θ := T₁)
    hT₁ hu hu' hu'' hua hΥ₁ hΥ₁' hΥ₁'' η
  have h₂ := secondUnit_tensor
    (R₁ := (O.verticalFusion (O.whiskerLeft (Defect.identity A) H) (O.leftUnit E)).product)
    (R₂ := (O.verticalFusion (O.whiskerLeft (Defect.identity A') H') (O.leftUnit E')).product)
    (R := (O.verticalFusion (O.whiskerLeft (Defect.identity A'') H'') (O.leftUnit E'')).product)
    (i₁ := (O.verticalFusion (O.whiskerLeft (Defect.identity A) H) (O.leftUnit E)).iso)
    (i₂ := (O.verticalFusion (O.whiskerLeft (Defect.identity A') H') (O.leftUnit E')).iso)
    (i := (O.verticalFusion (O.whiskerLeft (Defect.identity A'') H'') (O.leftUnit E'')).iso)
    (U := Um) (V := Ub) (W := U₂) (Θ := T₂)
    hT₂ hbdd hub hΥ₂ hΥ₂' hΥ₂'' (Q'' η)
  rw [h₂]
  exact ((congrArg (fun t => U₁ (T₁ t)) (e'' η)).trans h₁).trans
    (map_three_unitaries e e' ((hUm _).trans h₀))

end FieldTheoryResults.ConformalNets

end
