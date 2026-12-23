/-
The cells of vertical composition at tensor products.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.VerticalCells
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalCells.VerticalAssociator
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalCells.VerticalUnits
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.VerticalSplit

/-!
# The cells of vertical composition at tensor products

At a tensor product of composable sectors the two vertical identities and the vertical associator
are the tensor products of their values at the factors, through the comparisons of composites of
tensor products and of vacuum sectors.

## Main results

* `FieldTheoryResults.ConformalNets.Operations.topIdIso_tensor`,
  `FieldTheoryResults.ConformalNets.Operations.bottomIdIso_tensor`: the vertical identities.
* `FieldTheoryResults.ConformalNets.Operations.vassocIso_tensor`: the vertical associator.
-/

open CategoryTheory VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

open SectorObj (upperFunctor lowerFunctor)

namespace Operations

variable (O : Operations)

/-- **The top identity at a tensor product.** -/
theorem topIdIso_tensor (h h' : SectorObj)
    (w : lowerFunctor.map (O.vacuumComparison (upperFunctor.obj h) (upperFunctor.obj h')) ≫
        eqToHom (O.topId_above (SectorObj.tensor h h')) =
      eqToHom (tensor_vertComposable (O.topId_above h) (O.topId_above h')) ≫
        upperFunctor.map (𝟙 (SectorObj.tensor h h'))) :
    O.vertMap (tensor_vertComposable (O.topId_above h) (O.topId_above h'))
          (O.topId_above (SectorObj.tensor h h'))
          (O.vacuumComparison (upperFunctor.obj h) (upperFunctor.obj h')) (𝟙 _) w ≫
        (O.topIdIso (SectorObj.tensor h h')).hom =
      O.splitVert (O.topId_above h) (O.topId_above h') ≫
        SectorObj.tensorMap (O.topIdIso h).hom (O.topIdIso h').hom := by
  obtain ⟨A, B, D, E, H⟩ := h
  obtain ⟨A', B', D', E', H'⟩ := h'
  obtain ⟨hu, hl, hΘ⟩ := O.splitVert_spec (O.vacuum D) H (O.vacuum D') H'
  obtain ⟨ku, kl, hk⟩ := O.vertMap_spec (H := tensorSector (O.vacuum D) (O.vacuum D'))
    (K := tensorSector H H') (H' := O.vacuum (tensorDefect D D')) (K' := tensorSector H H')
    (O.vacuumComparison ⟨A, B, D⟩ ⟨A', B', D'⟩) (𝟙 _) w
  exact ((O.exists_isTopUnit H).choose_spec.tensor (O.exists_isTopUnit H').choose_spec
    (O.exists_isTopUnit (tensorSector H H')).choose_spec hu hl hΘ
    (ku.trans (O.upper_vacuumComparison ⟨A, B, D⟩ ⟨A', B', D'⟩))
    (kl.trans (lowerFunctor.map_id _)) hk).symm

/-- **The bottom identity at a tensor product.** -/
theorem bottomIdIso_tensor (h h' : SectorObj)
    (w : lowerFunctor.map (𝟙 (SectorObj.tensor h h')) ≫
        eqToHom (O.bottomId_below (SectorObj.tensor h h')) =
      eqToHom (tensor_vertComposable (O.bottomId_below h) (O.bottomId_below h')) ≫
        upperFunctor.map (O.vacuumComparison (lowerFunctor.obj h) (lowerFunctor.obj h'))) :
    O.vertMap (tensor_vertComposable (O.bottomId_below h) (O.bottomId_below h'))
          (O.bottomId_below (SectorObj.tensor h h')) (𝟙 _)
          (O.vacuumComparison (lowerFunctor.obj h) (lowerFunctor.obj h')) w ≫
        (O.bottomIdIso (SectorObj.tensor h h')).hom =
      O.splitVert (O.bottomId_below h) (O.bottomId_below h') ≫
        SectorObj.tensorMap (O.bottomIdIso h).hom (O.bottomIdIso h').hom := by
  obtain ⟨A, B, D, E, H⟩ := h
  obtain ⟨A', B', D', E', H'⟩ := h'
  obtain ⟨hu, hl, hΘ⟩ := O.splitVert_spec H (O.vacuum E) H' (O.vacuum E')
  obtain ⟨ku, kl, hk⟩ := O.vertMap_spec (H := tensorSector H H')
    (K := tensorSector (O.vacuum E) (O.vacuum E')) (H' := tensorSector H H')
    (K' := O.vacuum (tensorDefect E E')) (𝟙 _) (O.vacuumComparison ⟨A, B, E⟩ ⟨A', B', E'⟩) w
  exact ((O.exists_isBottomUnit H).choose_spec.tensor (O.exists_isBottomUnit H').choose_spec
    (O.exists_isBottomUnit (tensorSector H H')).choose_spec hu hl hΘ
    (ku.trans (upperFunctor.map_id _))
    (kl.trans (O.lower_vacuumComparison ⟨A, B, E⟩ ⟨A', B', E'⟩)) hk).symm

/-- Vertical composites of isomorphisms are isomorphisms. -/
theorem isIso_vertMap {H K H' K' : SectorObj} (e : lowerFunctor.obj H = upperFunctor.obj K)
    (e' : lowerFunctor.obj H' = upperFunctor.obj K') (f : H ⟶ H') (g : K ⟶ K') [IsIso f] [IsIso g]
    (w : lowerFunctor.map f ≫ eqToHom e' = eqToHom e ≫ upperFunctor.map g) :
    IsIso (O.vertMap e e' f g w) := by
  have w' : lowerFunctor.map (inv f) ≫ eqToHom e = eqToHom e' ≫ upperFunctor.map (inv g) := by
    rw [Functor.map_inv, Functor.map_inv, IsIso.inv_comp_eq, ← Category.assoc, IsIso.eq_comp_inv]
    exact w.symm
  have one : ∀ {X Y : SectorObj} (e : lowerFunctor.obj X = upperFunctor.obj Y) (a : X ⟶ X)
      (b : Y ⟶ Y) (v : lowerFunctor.map a ≫ eqToHom e = eqToHom e ≫ upperFunctor.map b),
      a = 𝟙 X → b = 𝟙 Y → O.vertMap e e a b v = 𝟙 (O.vertObj e) := by
    intro X Y e a b v ha hb
    subst ha hb
    exact O.vertMap_id e v
  refine ⟨O.vertMap e' e (inv f) (inv g) w', ?_, ?_⟩
  · exact (O.vertMap_comp e e' e f g (inv f) (inv g) w w' (by simp)).symm.trans
      (one e _ _ _ (IsIso.hom_inv_id f) (IsIso.hom_inv_id g))
  · exact (O.vertMap_comp e' e e' (inv f) (inv g) f g w' w (by simp)).symm.trans
      (one e' _ _ _ (IsIso.inv_hom_id f) (IsIso.inv_hom_id g))

/-- **The vertical associator at a tensor product.** -/
theorem vassocIso_tensor {h k l h' k' l' : SectorObj}
    (e : lowerFunctor.obj h = upperFunctor.obj k) (e₂ : lowerFunctor.obj k = upperFunctor.obj l)
    (e' : lowerFunctor.obj h' = upperFunctor.obj k')
    (e₂' : lowerFunctor.obj k' = upperFunctor.obj l')
    (w₁ : lowerFunctor.map (O.splitVert e e') ≫
        eqToHom (tensor_vertComposable ((O.lower_vertObj e).trans e₂)
            ((O.lower_vertObj e').trans e₂')) =
      eqToHom ((O.lower_vertObj (tensor_vertComposable e e')).trans
          (tensor_vertComposable e₂ e₂')) ≫
        upperFunctor.map (𝟙 (SectorObj.tensor l l')))
    (w₂ : lowerFunctor.map (𝟙 (SectorObj.tensor h h')) ≫
        eqToHom (tensor_vertComposable (e.trans (O.upper_vertObj e₂).symm)
          (e'.trans (O.upper_vertObj e₂').symm)) =
      eqToHom ((tensor_vertComposable e e').trans
          (O.upper_vertObj (tensor_vertComposable e₂ e₂')).symm) ≫
        upperFunctor.map (O.splitVert e₂ e₂')) :
    O.vertMap ((O.lower_vertObj (tensor_vertComposable e e')).trans (tensor_vertComposable e₂ e₂'))
          (tensor_vertComposable ((O.lower_vertObj e).trans e₂) ((O.lower_vertObj e').trans e₂'))
          (O.splitVert e e') (𝟙 (SectorObj.tensor l l')) w₁ ≫
        O.splitVert ((O.lower_vertObj e).trans e₂) ((O.lower_vertObj e').trans e₂') ≫
          SectorObj.tensorMap (O.vassocIso h k l e e₂).hom (O.vassocIso h' k' l' e' e₂').hom =
      (O.vassocIso (SectorObj.tensor h h') (SectorObj.tensor k k') (SectorObj.tensor l l')
          (tensor_vertComposable e e') (tensor_vertComposable e₂ e₂')).hom ≫
        O.vertMap ((tensor_vertComposable e e').trans
              (O.upper_vertObj (tensor_vertComposable e₂ e₂')).symm)
            (tensor_vertComposable (e.trans (O.upper_vertObj e₂).symm)
              (e'.trans (O.upper_vertObj e₂').symm))
            (𝟙 (SectorObj.tensor h h')) (O.splitVert e₂ e₂') w₂ ≫
          O.splitVert (e.trans (O.upper_vertObj e₂).symm)
            (e'.trans (O.upper_vertObj e₂').symm) := by
  obtain ⟨A, B, D, E, H⟩ := h
  obtain ⟨A₀, B₀, E₀, F, K⟩ := k
  obtain ⟨A₁, B₁, F₁, G, L⟩ := l
  obtain ⟨A', B', D', E', H'⟩ := h'
  obtain ⟨A₀', B₀', E₀', F', K'⟩ := k'
  obtain ⟨A₁', B₁', F₁', G', L'⟩ := l'
  cases e
  cases e₂
  cases e'
  cases e₂'
  -- the comparisons, with tensor products of explicit composites as their objects
  let HH := SectorObj.tensor ⟨A, B, D, E, H⟩ ⟨A', B', D', E', H'⟩
  let KK := SectorObj.tensor ⟨A, B, E, F, K⟩ ⟨A', B', E', F', K'⟩
  let LL := SectorObj.tensor ⟨A, B, F, G, L⟩ ⟨A', B', F', G', L'⟩
  let U₁ := SectorObj.tensor ⟨A, B, D, F, O.vertical H K⟩ ⟨A', B', D', F', O.vertical H' K'⟩
  let U₃ := SectorObj.tensor ⟨A, B, E, G, O.vertical K L⟩ ⟨A', B', E', G', O.vertical K' L'⟩
  let U₂ := SectorObj.tensor ⟨A, B, D, G, O.vertical (O.vertical H K) L⟩
    ⟨A', B', D', G', O.vertical (O.vertical H' K') L'⟩
  let U₄ := SectorObj.tensor ⟨A, B, D, G, O.vertical H (O.vertical K L)⟩
    ⟨A', B', D', G', O.vertical H' (O.vertical K' L')⟩
  let Θ₁ : O.vertObj (H := HH) (K := KK) rfl ⟶ U₁ :=
    O.splitVert (H := ⟨A, B, D, E, H⟩) (K := ⟨A, B, E, F, K⟩) (H' := ⟨A', B', D', E', H'⟩)
      (K' := ⟨A', B', E', F', K'⟩) rfl rfl
  let Θ₂ : O.vertObj (H := U₁) (K := LL) rfl ⟶ U₂ :=
    O.splitVert (H := ⟨A, B, D, F, O.vertical H K⟩) (K := ⟨A, B, F, G, L⟩)
      (H' := ⟨A', B', D', F', O.vertical H' K'⟩) (K' := ⟨A', B', F', G', L'⟩) rfl rfl
  let Θ₃ : O.vertObj (H := KK) (K := LL) rfl ⟶ U₃ :=
    O.splitVert (H := ⟨A, B, E, F, K⟩) (K := ⟨A, B, F, G, L⟩) (H' := ⟨A', B', E', F', K'⟩)
      (K' := ⟨A', B', F', G', L'⟩) rfl rfl
  let Θ₄ : O.vertObj (H := HH) (K := U₃) rfl ⟶ U₄ :=
    O.splitVert (H := ⟨A, B, D, E, H⟩) (K := ⟨A, B, E, G, O.vertical K L⟩)
      (H' := ⟨A', B', D', E', H'⟩) (K' := ⟨A', B', E', G', O.vertical K' L'⟩) rfl rfl
  obtain ⟨su₁, sl₁, s₁⟩ := O.splitVert_spec H K H' K'
  obtain ⟨su₂, sl₂, s₂⟩ := O.splitVert_spec (O.vertical H K) L (O.vertical H' K') L'
  obtain ⟨su₃, sl₃, s₃⟩ := O.splitVert_spec K L K' L'
  obtain ⟨su₄, sl₄, s₄⟩ := O.splitVert_spec H (O.vertical K L) H' (O.vertical K' L')
  let k₁ := O.vertMap (H := O.vertObj (H := HH) (K := KK) rfl) (K := LL) (H' := U₁) (K' := LL)
    rfl rfl Θ₁ (𝟙 LL) w₁
  let k₂ := O.vertMap (H := HH) (K := O.vertObj (H := KK) (K := LL) rfl) (H' := HH) (K' := U₃)
    rfl rfl (𝟙 HH) Θ₃ w₂
  show k₁ ≫ Θ₂ ≫ SectorObj.tensorMap
      (O.vassocIso ⟨A, B, D, E, H⟩ ⟨A, B, E, F, K⟩ ⟨A, B, F, G, L⟩ rfl rfl).hom
      (O.vassocIso ⟨A', B', D', E', H'⟩ ⟨A', B', E', F', K'⟩ ⟨A', B', F', G', L'⟩ rfl rfl).hom =
    (O.vassocIso HH KK LL rfl rfl).hom ≫ k₂ ≫ Θ₄
  have : IsIso Θ₁ := O.isIso_splitVert (H := ⟨A, B, D, E, H⟩) (K := ⟨A, B, E, F, K⟩)
    (H' := ⟨A', B', D', E', H'⟩) (K' := ⟨A', B', E', F', K'⟩) rfl rfl
  have : IsIso Θ₂ := O.isIso_splitVert (H := ⟨A, B, D, F, O.vertical H K⟩)
    (K := ⟨A, B, F, G, L⟩) (H' := ⟨A', B', D', F', O.vertical H' K'⟩)
    (K' := ⟨A', B', F', G', L'⟩) rfl rfl
  have : IsIso k₁ := O.isIso_vertMap _ _ Θ₁ (𝟙 LL) _
  obtain ⟨u₁, l₁, v₁⟩ := O.vertMap_spec (H := O.vertical (tensorSector H H') (tensorSector K K'))
    (K := tensorSector L L') (H' := tensorSector (O.vertical H K) (O.vertical H' K'))
    (K' := tensorSector L L') Θ₁ (𝟙 LL) w₁
  obtain ⟨u₂, l₂, v₂⟩ := O.vertMap_spec (H := tensorSector H H')
    (K := O.vertical (tensorSector K K') (tensorSector L L')) (H' := tensorSector H H')
    (K' := tensorSector (O.vertical K L) (O.vertical K' L')) (𝟙 HH) Θ₃ w₂
  exact (O.exists_isAssociatorIso H K L).choose_spec.tensor
    (O.exists_isAssociatorIso H' K' L').choose_spec
    (O.exists_isAssociatorIso (tensorSector H H') (tensorSector K K')
      (tensorSector L L')).choose_spec
    (Θ₁ := Θ₁) (Θ₂ := Θ₂) (Θ₃ := Θ₃) (Θ₄ := Θ₄) (k₁ := k₁) (k₂ := k₂)
    sl₁ s₁ su₂ sl₂ s₂ su₃ s₃ su₄ sl₄ s₄ (@IsIso.comp_isIso _ _ _ _ _ k₁ Θ₂ ‹_› ‹_›)
    (u₁.trans su₁) (l₁.trans (lowerFunctor.map_id _)) v₁
    (u₂.trans (upperFunctor.map_id _)) (l₂.trans sl₃) v₂

end Operations

end FieldTheoryResults.ConformalNets

end
