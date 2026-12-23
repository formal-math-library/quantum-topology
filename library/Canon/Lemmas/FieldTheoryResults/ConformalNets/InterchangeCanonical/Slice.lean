/-
Slices of a vertical fusion by maps of its second factor into a vacuum sector.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Interchange
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.FusedOperator
import Canon.FieldTheoryResults.ConformalNets.Fused

/-!
# Slices of a vertical fusion

A map `T` from the second factor of a vertical fusion into a vacuum sector that commutes with the
upper half gives the map `ξ ⊠ η ↦ ξ (T η)` from the fusion to the first factor, its slice by `T`.
Slices intertwine what `T` does, and have its entries: where an entry of two maps is an action of
the lower half of the vacuum sector, that of their slices is the same action on the first factor.

## Main definitions

* `FieldTheoryResults.ConformalNets.IsSlice`: the slice.

## Main results

* `FieldTheoryResults.ConformalNets.exists_isSlice`, `FieldTheoryResults.ConformalNets.exists_isSlice_resolution`:
  slices exist, and resolutions give resolutions.
* `FieldTheoryResults.ConformalNets.IsSlice.entry`: their entries.
* `FieldTheoryResults.ConformalNets.IsSlice.natural`: their naturality.
-/

open VonNeumannAlgebra VonNeumannAlgebra.StandardForm ConformalNet Set

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

open BiInterval

variable {A B : Net} {D E G : BicolouredNet A B} {S : StandardForm (E.alg standard).alg}
  {H : Sector D E} {K : Sector E G} {L : Sector D G} {H₀ : Sector E E}
  {c : VerticalFusion S H K L} {u : S.space ≃ₗᵢ[ℂ] H₀.space}
  {T T' : K.space →L[ℂ] H₀.space} {W W' : L.space →L[ℂ] H.space}

/-- `W` is the slice of the fusion by `T`: it carries `ξ ⊠ η` to `ξ (T η)`, read through the
identification `u` of the standard space with the vacuum sector. -/
def IsSlice (c : VerticalFusion S H K L) (u : S.space ≃ₗᵢ[ℂ] H₀.space)
    (T : K.space →L[ℂ] H₀.space) (W : L.space →L[ℂ] H.space) : Prop :=
  ∀ (ξ : S.boundedVectors H.toBimodule) η, W (c.iso (c.product.tmul ξ η)) = ξ.1 (u.symm (T η))

/-- A map that commutes with the upper half, read on the standard form. -/
theorem symm_comp_left (hu : IsBimoduleUnitary S.toBimodule H₀.toBimodule u)
    (hT : ∀ x, T ∘L K.upper standard isUpper_standard x =
      H₀.upper standard isUpper_standard x ∘L T) (n : (E.alg standard).Elements) :
    ((u.symm : H₀.space →L[ℂ] S.space) ∘L T) ∘L K.toBimodule.left n =
      S.toBimodule.left n ∘L ((u.symm : H₀.space →L[ℂ] S.space) ∘L T) :=
  ContinuousLinearMap.ext fun v => u.injective <| by
    show u (u.symm (T (K.upper standard isUpper_standard n v))) =
      u (S.toBimodule.left n (u.symm (T v)))
    exact (u.apply_symm_apply _).trans ((DFunLike.congr_fun (hT n) v).trans
      ((congrArg (H₀.upper standard isUpper_standard n) (u.apply_symm_apply (T v)).symm).trans
        (hu.1 n (u.symm (T v))).symm))

/-- **Slices of a resolution exist and resolve the fusion.** -/
theorem exists_isSlice_resolution (hu : IsBimoduleUnitary S.toBimodule H₀.toBimodule u)
    {ι : Type} {T : ι → (K.space →L[ℂ] H₀.space)}
    (hT : ∀ i x, T i ∘L K.upper standard isUpper_standard x =
      H₀.upper standard isUpper_standard x ∘L T i) :
    ∃ W : ι → (L.space →L[ℂ] H.space),
      (∀ i, IsSlice c u (T i) (W i)) ∧ (IsResolution T → IsResolution W) := by
  let F₀ := VonNeumannAlgebra.ConnesFusion.fusion S H.toBimodule S.toBimodule
  let Ts : ι → (K.toBimodule.space →L[ℂ] S.toBimodule.space) := fun i =>
    (u.symm : H₀.space →L[ℂ] S.space) ∘L T i
  have hl : ∀ i n, Ts i ∘L K.toBimodule.left n = S.toBimodule.left n ∘L Ts i :=
    fun i n => symm_comp_left hu (hT i) n
  refine ⟨fun i => (fuseRightUnit F₀).hom.toCLM ∘L c.product.mapSecond F₀ (Ts i) (hl i) ∘L
    (c.iso.symm : L.space →L[ℂ] c.product.toBimodule.space), fun i ξ η => ?_, fun hR => ?_⟩
  · show (fuseRightUnit F₀).hom.toCLM
      (c.product.mapSecond F₀ (Ts i) (hl i) (c.iso.symm (c.iso (c.product.tmul ξ η)))) = _
    rw [c.iso.symm_apply_apply, c.product.mapSecond_tmul]
    exact fuseRightUnit_tmul F₀ ξ (u.symm (T i η))
  · have hTs : IsResolution Ts := IsResolution.of_hasSum fun v =>
      (hR.hasSum_norm_sq v).congr_fun fun i =>
        congrArg (fun r : ℝ => r ^ 2)
          (show ‖u.symm (T i v)‖ = ‖T i v‖ from u.symm.norm_map (T i v))
    refine IsResolution.of_hasSum fun v => ?_
    rw [← c.iso.symm.norm_map v]
    exact ((hTs.mapSecond hl c.product F₀).hasSum_norm_sq _).congr_fun fun i =>
      congrArg (fun r : ℝ => r ^ 2) (norm_fuseRightUnit F₀ _)

/-- **A slice exists.** -/
theorem exists_isSlice (hu : IsBimoduleUnitary S.toBimodule H₀.toBimodule u)
    (hT : ∀ x, T ∘L K.upper standard isUpper_standard x =
      H₀.upper standard isUpper_standard x ∘L T) : ∃ W, IsSlice c u T W :=
  let ⟨W, hW, _⟩ := exists_isSlice_resolution (c := c) hu (T := fun _ : Unit => T) fun _ => hT
  ⟨W (), hW ()⟩

/-- Maps out of a vertical fusion that agree on elementary tensors are equal. -/
theorem VerticalFusion.ext_tmul {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (c : VerticalFusion S H K L) {P Q : L.space →L[ℂ] X}
    (h : ∀ ξ η, P (c.iso (c.product.tmul ξ η)) = Q (c.iso (c.product.tmul ξ η))) : P = Q := by
  have key : P ∘L (c.iso : c.product.toBimodule.space →L[ℂ] L.space) =
      Q ∘L (c.iso : c.product.toBimodule.space →L[ℂ] L.space) := c.product.ext_tmul h
  ext v
  obtain ⟨w, rfl⟩ := c.iso.surjective v
  exact DFunLike.congr_fun key w

/-- A slice is unique. -/
theorem IsSlice.unique (h : IsSlice c u T W) (h' : IsSlice c u T W') : W = W' :=
  c.ext_tmul fun ξ η => (h ξ η).trans (h' ξ η).symm

/-- The adjoint of a slice carries `ξ v` to `ξ ⊠ T⋆ v`. -/
theorem IsSlice.adjoint_apply (hu : IsBimoduleUnitary S.toBimodule H₀.toBimodule u)
    (hT : ∀ x, T ∘L K.upper standard isUpper_standard x =
      H₀.upper standard isUpper_standard x ∘L T)
    (h : IsSlice c u T W) (ξ : S.boundedVectors H.toBimodule) (v : S.space) :
    W.adjoint (ξ.1 v) = c.iso (c.product.tmul ξ (T.adjoint (u v))) := by
  refine c.iso.symm.injective (Eq.trans ?_ (c.iso.symm_apply_apply _).symm)
  refine c.product.eq_of_inner_tmul fun ζ θ => ?_
  refine ((c.iso.inner_map_map _ _).symm.trans ((congrArg _ (c.iso.apply_symm_apply _)).trans
    (ContinuousLinearMap.adjoint_inner_right W _ _))).trans ?_
  refine ((congrArg (fun z => inner ℂ z (ξ.1 v)) (h ζ θ)).trans ?_).trans
    (c.product.inner_tmul _ _ _ _).symm
  refine (inner_rep_innerN ζ ξ _ _).symm.trans ?_
  refine (u.inner_map_map _ _).symm.trans ?_
  rw [u.apply_symm_apply]
  refine (congrArg _ (hu.1 (innerN ζ ξ) v)).trans ?_
  refine (ContinuousLinearMap.adjoint_inner_right T θ _).symm.trans (congrArg _ ?_)
  exact DFunLike.congr_fun
    (FieldTheoryResults.ConformalNets.adjoint_comp_left (Y := K.toBimodule) (Y' := H₀.toBimodule) hT
      (innerN ζ ξ)) (u v)

/-- A slice commutes with the upper half. -/
theorem IsSlice.comp_upper (h : IsSlice c u T W) (x : (D.alg standard).Elements) :
    W ∘L L.upper standard isUpper_standard x = H.upper standard isUpper_standard x ∘L W := by
  refine c.ext_tmul fun ξ η => ?_
  show W (L.toBimodule.left x (c.iso (c.product.tmul ξ η))) =
    H.toBimodule.left x (W (c.iso (c.product.tmul ξ η)))
  refine (congrArg W ((c.isBimoduleUnitary.1 x _).symm.trans
    (congrArg c.iso (c.product.left_tmul_comp x ξ η)))).trans ((h _ η).trans ?_)
  exact (congrArg (H.toBimodule.left x) (h ξ η)).symm

/-- Flipping back and forth does nothing. -/
theorem map_flip_flipBack (z : (E.alg standard.reverse).Elements) :
    E.map standard.flip (E.map (BicolouredNet.flipBack standard) z) = z :=
  (E.map_comp _ _ z).symm.trans (E.map_id _ z)

/-- What a map does on the lower half its slice does. -/
theorem IsSlice.comp_lower (hu : IsBimoduleUnitary S.toBimodule H₀.toBimodule u)
    (h : IsSlice c u T W) {z : (G.alg standard.reverse).Elements}
    {z' : (E.alg standard.reverse).Elements}
    (hz : T ∘L K.lower _ isLower_standard_reverse z =
      H₀.lower _ isLower_standard_reverse z' ∘L T) :
    W ∘L L.lower _ isLower_standard_reverse z = H.lower _ isLower_standard_reverse z' ∘L W := by
  obtain ⟨y, rfl⟩ : ∃ y, G.map standard.flip y = z := ⟨_, map_flip_flipBack z⟩
  obtain ⟨y', rfl⟩ : ∃ y', E.map standard.flip y' = z' := ⟨_, map_flip_flipBack z'⟩
  refine c.ext_tmul fun ξ η => ?_
  show W ((L.toBimodule.right y).unop (c.iso (c.product.tmul ξ η))) =
    (H.toBimodule.right y').unop (W (c.iso (c.product.tmul ξ η)))
  refine (congrArg W ((c.isBimoduleUnitary.2 y _).symm.trans
    (congrArg c.iso (c.product.tmul_right y ξ η)))).trans ((h ξ _).trans ?_)
  refine Eq.trans ?_ (congrArg (H.toBimodule.right y').unop (h ξ η)).symm
  refine Eq.trans (congrArg ξ.1 ?_)
    (DFunLike.congr_fun (mem_boundedVectors.1 ξ.2 y') (u.symm (T η)))
  refine u.injective ((u.apply_symm_apply _).trans ((DFunLike.congr_fun hz η).trans ?_))
  exact (congrArg _ (u.apply_symm_apply (T η)).symm).trans (hu.2 y' _).symm

/-- **Slices have the entries of their maps.** -/
theorem IsSlice.entry (hu : IsBimoduleUnitary S.toBimodule H₀.toBimodule u)
    (h : IsSlice c u T W) (h' : IsSlice c u T' W')
    (hT' : ∀ x, T' ∘L K.upper standard isUpper_standard x =
      H₀.upper standard isUpper_standard x ∘L T')
    {z : (G.alg standard.reverse).Elements} {z' : (E.alg standard.reverse).Elements}
    (hz : T ∘L K.lower _ isLower_standard_reverse z ∘L T'.adjoint =
      H₀.lower _ isLower_standard_reverse z') :
    W ∘L L.lower _ isLower_standard_reverse z ∘L W'.adjoint =
      H.lower _ isLower_standard_reverse z' := by
  obtain ⟨y, rfl⟩ : ∃ y, G.map standard.flip y = z := ⟨_, map_flip_flipBack z⟩
  obtain ⟨y', rfl⟩ : ∃ y', E.map standard.flip y' = z' := ⟨_, map_flip_flipBack z'⟩
  refine StandardForm.ext_boundedRange (T := S) (X := H.toBimodule) fun ξ v => ?_
  show W ((L.toBimodule.right y).unop (W'.adjoint (ξ.1 v))) =
    (H.toBimodule.right y').unop (ξ.1 v)
  refine (congrArg (fun w => W ((L.toBimodule.right y).unop w))
    (h'.adjoint_apply hu hT' ξ v)).trans ((congrArg W ((c.isBimoduleUnitary.2 y _).symm.trans
      (congrArg c.iso (c.product.tmul_right y ξ _)))).trans ((h ξ _).trans ?_))
  refine Eq.trans (congrArg ξ.1 ?_) (DFunLike.congr_fun (mem_boundedVectors.1 ξ.2 y') v)
  refine u.injective ((u.apply_symm_apply _).trans ((DFunLike.congr_fun hz (u v)).trans ?_))
  exact (hu.2 y' v).symm

/-- Slices have the entries of their maps. -/
theorem IsSlice.entry_one (hu : IsBimoduleUnitary S.toBimodule H₀.toBimodule u)
    (h : IsSlice c u T W) (h' : IsSlice c u T' W')
    (hT' : ∀ x, T' ∘L K.upper standard isUpper_standard x =
      H₀.upper standard isUpper_standard x ∘L T')
    {z' : (E.alg standard.reverse).Elements}
    (hz : T ∘L T'.adjoint = H₀.lower _ isLower_standard_reverse z') :
    W ∘L W'.adjoint = H.lower _ isLower_standard_reverse z' := by
  have e := h.entry hu h' hT' (z := 1) (z' := z') (by rw [map_one, one_comp_eq]; exact hz)
  rwa [map_one, one_comp_eq] at e

/-- **A slice by a map that commutes with `[-1, 5/3]` commutes with the gluing interval.** -/
theorem IsSlice.comp_blackEnd (hB : B.IsConformal)
    (hu : IsBimoduleUnitary S.toBimodule H₀.toBimodule u) (hI : (toBlackEnd standard).IsUpper)
    (hT : ∀ z, T ∘L K.upper _ hI z = H₀.upper _ hI z ∘L T) (h : IsSlice c u T W)
    (z : (B.alg gluingBlack).Elements) :
    W ∘L L.black _ isBlack_gluingBlack z = H.black _ isBlack_gluingBlack z ∘L W := by
  refine comp_black_gluing hB h.comp_upper (fun J hJ h₁ h₂ x => ?_) z
  have hh : 2 - J.lo ≤ standard.reverse.hi := by
    show 2 - J.lo ≤ (1 : ℝ)
    linarith
  rw [← L.lower_black hJ isLower_standard_reverse hh,
    ← H.lower_black hJ isLower_standard_reverse hh]
  refine h.comp_lower hu ?_
  rw [K.lower_black hJ isLower_standard_reverse hh, H₀.lower_black hJ isLower_standard_reverse hh]
  exact comp_black_of_upper hI hT hJ h₂ x

/-- **A slice by a map that commutes with `[-5/3, 1]` commutes with the gluing interval.** -/
theorem IsSlice.comp_whiteEnd (hA : A.IsConformal)
    (hu : IsBimoduleUnitary S.toBimodule H₀.toBimodule u) (hI : (toWhiteEnd standard).IsUpper)
    (hT : ∀ z, T ∘L K.upper _ hI z = H₀.upper _ hI z ∘L T) (h : IsSlice c u T W)
    (z : (A.alg gluingWhite).Elements) :
    W ∘L L.white _ isWhite_gluingWhite z = H.white _ isWhite_gluingWhite z ∘L W := by
  refine comp_white_gluing hA h.comp_upper (fun J hJ h₁ h₂ x => ?_) z
  have hh : standard.reverse.lo ≤ -2 - J.hi := by
    show (-1 : ℝ) ≤ -2 - J.hi
    linarith
  rw [← L.lower_white hJ isLower_standard_reverse hh,
    ← H.lower_white hJ isLower_standard_reverse hh]
  refine h.comp_lower hu ?_
  rw [K.lower_white hJ isLower_standard_reverse hh, H₀.lower_white hJ isLower_standard_reverse hh]
  exact comp_white_of_upper hI hT hJ h₁ x

variable {A' B' : Net} {D' E' G' : BicolouredNet A' B'}
  {S' : StandardForm (E'.alg standard).alg} {H' : Sector D' E'} {K' : Sector E' G'}
  {L' : Sector D' G'} {H₀' : Sector E' E'} {c' : VerticalFusion S' H' K' L'}
  {u' : S'.space ≃ₗᵢ[ℂ] H₀'.space}

/-- **Slices are natural**: a fused operator of `f` and `g` carries the slice by `T` to that by
`T₂` when `e` carries `T` to `T₂` over the unitary of the standard spaces. -/
theorem IsSlice.natural {T₂ : K'.space →L[ℂ] H₀'.space} {W₂ : L'.space →L[ℂ] H'.space}
    (h : IsSlice c u T W) (h₂ : IsSlice c' u' T₂ W₂)
    {σ : NormalStarAlgHom (E.alg standard).alg (E'.alg standard).alg}
    {U : S.space ≃ₗᵢ[ℂ] S'.space} {e : H₀.space →L[ℂ] H₀'.space} (he : ∀ v, e (u v) = u' (U v))
    {f : H.space →L[ℂ] H'.space} {g : K.space →L[ℂ] K'.space} (hg : ∀ η, T₂ (g η) = e (T η))
    {P : L.space →L[ℂ] L'.space}
    (hP : IsFusedOperator σ c.product c'.product U f g
      ((c'.iso.symm : L'.space →L[ℂ] c'.product.toBimodule.space) ∘L P ∘L
        (c.iso : c.product.toBimodule.space →L[ℂ] L.space))) :
    W₂ ∘L P = f ∘L W := by
  refine c.ext_tmul fun ξ η => ?_
  obtain ⟨ξ', hξ⟩ := hP.exists_boundedVector ξ
  have hP' := c'.iso.symm_apply_eq.1 (hP.map_tmul ξ ξ' η hξ)
  show W₂ (P (c.iso (c.product.tmul ξ η))) = f (W (c.iso (c.product.tmul ξ η)))
  refine (congrArg W₂ hP').trans ((h₂ _ _).trans ?_)
  refine Eq.trans ?_ ((hξ _).trans (congrArg f (h ξ η)).symm)
  exact congrArg ξ'.1 (u'.symm_apply_eq.2
    ((hg η).trans ((congrArg e (u.apply_symm_apply (T η)).symm).trans (he _))))

end FieldTheoryResults.ConformalNets

end
