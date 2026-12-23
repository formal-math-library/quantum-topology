/-
The canonical interchange and vertical units.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.InterchangeCanonical
import Canon.Lemmas.FieldTheoryResults.ConnesFusion.Coherence

/-!
# The interchange at vacuum sectors

If the two lower sectors are vacuum sectors, the identities are maps into vacuum sectors, so the
interchange followed by the slice is the fused map of the two slices: this is the lower unit law.
If the two upper sectors are vacuum sectors, every slice is a map composed with the upper unitor,
so the interchange followed by the upper unitor is the fused map of the two upper unitors.

## Main results

* `FieldTheoryResults.ConformalNets.isBlackEndMap_id`, `FieldTheoryResults.ConformalNets.isWhiteEndMap_id`: the
  identity is a map into a vacuum sector, which gives the lower unit law.
* `FieldTheoryResults.ConformalNets.IsInterchange.comp_top`: the upper unit law.
-/

open VonNeumannAlgebra VonNeumannAlgebra.StandardForm ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

open BiInterval

section

variable {A B : Net} {E : BicolouredNet A B} (H₀ : Sector E E)

/-- The identity commutes with the continued upper half on the black side. -/
theorem isBlackEndMap_id : IsBlackEndMap H₀ H₀ (ContinuousLinearMap.id ℂ H₀.space) := fun _ =>
  rfl

/-- The identity commutes with the continued upper half on the white side. -/
theorem isWhiteEndMap_id : IsWhiteEndMap H₀ H₀ (ContinuousLinearMap.id ℂ H₀.space) := fun _ =>
  rfl

variable {H₀} {G : BicolouredNet A B} {S : StandardForm (E.alg standard).alg} {K : Sector E G}
  {V : Sector E G} {c : VerticalFusion S H₀ K V} {u : S.space ≃ₗᵢ[ℂ] H₀.space}

/-- A bounded vector of a sector that a map carries into a vacuum sector is there the action of an
element of the algebra. -/
theorem exists_rep_of_boundedVector (hu : IsBimoduleUnitary S.toBimodule H₀.toBimodule u)
    {D : BicolouredNet A B} {L : Sector D E} {M : L.space →L[ℂ] H₀.space}
    (hM : ∀ y, M ∘L (L.toBimodule.right y).unop = (H₀.toBimodule.right y).unop ∘L M)
    (ξ : S.boundedVectors L.toBimodule) :
    ∃ n : (E.alg standard).Elements, ∀ v, M (ξ.1 v) = u (S.rep n v) := by
  obtain ⟨n, hn⟩ := FieldTheoryResults.ConnesFusion.exists_rep_eq (S := S)
    ⟨(u.symm : H₀.space →L[ℂ] S.space) ∘L M ∘L ξ.1, mem_boundedVectors.2 fun y =>
      ContinuousLinearMap.ext fun v => u.injective <| (u.apply_symm_apply _).trans <|
        (congrArg M (DFunLike.congr_fun (mem_boundedVectors.1 ξ.2 y) v)).trans <|
        (DFunLike.congr_fun (hM y) _).trans <| Eq.symm <|
        (hu.2 y _).trans (congrArg _ (u.apply_symm_apply _))⟩
  exact ⟨n, fun v => (u.apply_symm_apply _).symm.trans
    (congrArg u (DFunLike.congr_fun hn v).symm)⟩

/-- A slice of a fusion with a vacuum sector on top is the map composed with the upper unitor. -/
theorem IsSlice.eq_comp_top (hu : IsBimoduleUnitary S.toBimodule H₀.toBimodule u)
    {T : K.space →L[ℂ] H₀.space}
    (hT : ∀ x, T ∘L K.upper standard isUpper_standard x =
      H₀.upper standard isUpper_standard x ∘L T)
    {W : V.space →L[ℂ] H₀.space} (h : IsSlice c u T W) {τ : V.space →L[ℂ] K.space}
    (hτ : IsTopIdentity (X := H₀.toBimodule) (Y := K.toBimodule) u c.product
      (τ ∘L (c.iso : c.product.toBimodule.space →L[ℂ] V.space))) :
    W = T ∘L τ := by
  refine c.ext_tmul fun ξ η => ?_
  obtain ⟨n, hn⟩ := exists_rep_of_boundedVector hu (M := ContinuousLinearMap.id ℂ H₀.space)
    (fun _ => rfl) ξ
  show W (c.iso (c.product.tmul ξ η)) = T (τ (c.iso (c.product.tmul ξ η)))
  refine (h ξ η).trans ((hn _).trans ?_)
  refine Eq.trans ?_ (congrArg T (hτ.map_tmul ξ n η hn)).symm
  exact ((hu.1 n _).trans (congrArg (H₀.upper _ isUpper_standard n) (u.apply_symm_apply _))).trans
    (DFunLike.congr_fun (hT n) η).symm

end

variable {A B C : Net} {E₁ G₁ : BicolouredNet A B} {E₂ G₂ : BicolouredNet B C}
  {F F₂ : BicolouredNet A C} {ψ : BicolouredNet.Fusion E₁ E₂ F}
  {χ : BicolouredNet.Fusion G₁ G₂ F₂}
  {S : StandardForm (B.alg gluingInterval).alg} {S₁ : StandardForm (E₁.alg standard).alg}
  {S₂ : StandardForm (E₂.alg standard).alg} {S₀ : StandardForm (F.alg standard).alg}
  {H' : Sector E₁ G₁} {K' : Sector E₂ G₂}
  {L : Sector F F} {L' : Sector F F₂} {X : Sector F F₂} {V : Sector E₁ G₁}
  {W : Sector E₂ G₂} {Y : Sector F F₂} {H₀ : Sector E₁ E₁} {K₀ : Sector E₂ E₂}
  {L₀ : Sector F F} {cV : VerticalFusion S₁ H₀ H' V} {cW : VerticalFusion S₂ K₀ K' W}
  {cL : HorizontalFusion S ψ ψ H₀ K₀ L} {cL' : HorizontalFusion S ψ χ H' K' L'}
  {cX : VerticalFusion S₀ L L' X} {cY : HorizontalFusion S ψ χ V W Y}
  {c₀ : HorizontalFusion S ψ ψ H₀ K₀ L₀} {u₁ : S₁.space ≃ₗᵢ[ℂ] H₀.space}
  {u₂ : S₂.space ≃ₗᵢ[ℂ] K₀.space} {u₀ : S₀.space ≃ₗᵢ[ℂ] L₀.space} {U : Y.space ≃ₗᵢ[ℂ] X.space}

/-- **The upper unit law of the interchange.** Below the upper vacuum sectors the interchange
followed by the upper unitor, read through a presentation of the fused vacuum sector, is the
fused map of the two upper unitors. -/
theorem IsInterchange.comp_top (h : IsInterchange cV cW cL cL' cX cY c₀ u₁ u₂ u₀ U)
    (hB : B.IsConformal) (hE₁ : E₁.IsDefect) (hE₂ : E₂.IsDefect) (hH₀ : H₀.IsVacuum)
    (hK₀ : K₀.IsVacuum) (hu₁ : IsBimoduleUnitary S₁.toBimodule H₀.toBimodule u₁)
    (hu₂ : IsBimoduleUnitary S₂.toBimodule K₀.toBimodule u₂)
    (hu₀ : IsBimoduleUnitary S₀.toBimodule L₀.toBimodule u₀)
    {τ₁ : V.space →L[ℂ] H'.space} {τ₂ : W.space →L[ℂ] K'.space}
    (hτ₁ : IsTopIdentity (X := H₀.toBimodule) (Y := H'.toBimodule) u₁ cV.product
      (τ₁ ∘L (cV.iso : cV.product.toBimodule.space →L[ℂ] V.space)))
    (hτ₂ : IsTopIdentity (X := K₀.toBimodule) (Y := K'.toBimodule) u₂ cW.product
      (τ₂ ∘L (cW.iso : cW.product.toBimodule.space →L[ℂ] W.space)))
    (hc₁ : CommutesFirst V H' τ₁) {M₀ : L.space →L[ℂ] L₀.space}
    (hM₀ : IsPairMap cL c₀ (ContinuousLinearMap.id ℂ _) (ContinuousLinearMap.id ℂ _) M₀)
    (hM₀r : ∀ y, M₀ ∘L (L.toBimodule.right y).unop = (L₀.toBimodule.right y).unop ∘L M₀)
    {τ : X.space →L[ℂ] L'.space}
    (hτ : ∀ (ξ : S₀.boundedVectors L.toBimodule) n η, (∀ v, M₀ (ξ.1 v) = u₀ (S₀.rep n v)) →
      τ (cX.iso (cX.product.tmul ξ η)) = L'.upper standard isUpper_standard n η)
    {T : Y.space →L[ℂ] L'.space} (hT : IsPairMap cY cL' τ₁ τ₂ T) (v : Y.space) :
    τ (U v) = T v := by
  obtain ⟨ι, Ta, hTa, hTau⟩ := exists_resolution_blackEnd H' hH₀ hB hE₁ isUpper_toBlackEnd_standard
  obtain ⟨ι', Tb, hTb, hTbu⟩ :=
    exists_resolution_whiteEnd K' hK₀ hB hE₂ isUpper_toWhiteEnd_standard
  have hca : ∀ i, CommutesFirst H' H₀ (Ta i) := fun i y =>
    comp_black_of_upper isUpper_toBlackEnd_standard (hTau i) isBlack_gluingBlack
      le_rfl (B.map toGluingBlack y)
  have hcb : ∀ j, CommutesSecond K' K₀ (Tb j) := fun j n =>
    comp_white_of_upper isUpper_toWhiteEnd_standard (hTbu j) isWhite_gluingWhite
      (show -(5 / 3 : ℝ) ≤ -5 / 3 by norm_num) (B.map toGluingWhite n)
  obtain ⟨M, hM, hMres⟩ := exists_isPairMap_resolution cL' c₀ hca hcb
  refine (hMres hTa hTb).ext fun p => ?_
  obtain ⟨t, ht, -⟩ := exists_test_resolution (cV := cV) (cW := cW) (cL := cL) (cL' := cL')
    (cX := cX) (cY := cY) (c₀ := c₀) hB hu₁ hu₂ hu₀ (T := fun _ : Unit => Ta p.1)
    (T' := fun _ : Unit => Tb p.2) (fun _ => hTau p.1) fun _ => hTbu p.2
  let q := t ((), ())
  obtain ⟨(ea : q.a = Ta p.1), (eb : q.b = Tb p.2)⟩ := ht ((), ())
  have hMq : q.M = M p := (q.isPairMap).unique q.commutesFirst (by rw [ea, eb]; exact hM p)
  -- the slice of the test is the fused map after the unitor
  have hQ : M₀ ∘L q.Q = M p ∘L τ := cX.ext_tmul fun ξ η => by
    obtain ⟨n, hn⟩ := exists_rep_of_boundedVector hu₀ hM₀r ξ
    show M₀ (q.Q (cX.iso (cX.product.tmul ξ η))) = M p (τ (cX.iso (cX.product.tmul ξ η)))
    rw [hτ ξ n η hn, q.isSlice ξ η, hn, ← hMq]
    exact ((hu₀.1 n _).trans (congrArg (L₀.upper _ isUpper_standard n)
      (u₀.apply_symm_apply _))).trans (DFunLike.congr_fun (q.comp_upper n) η).symm
  have hVa : q.Va = q.a ∘L τ₁ :=
    q.isSlice_first.eq_comp_top hu₁ q.isBlackEndMap.comp_upper hτ₁
  have hWb : q.Wb = q.b ∘L τ₂ :=
    q.isSlice_second.eq_comp_top hu₂ q.isWhiteEndMap.comp_upper hτ₂
  have hP : M₀ ∘L q.P = M p ∘L T := cY.ext_tmul fun ξ η => by
    let ξτ := S.boundedVectorsComp (X := V.firstBimodule) (X' := H'.firstBimodule) τ₁ hc₁ ξ
    let ξa := S.boundedVectorsComp (X := H'.firstBimodule) (X' := H₀.firstBimodule) q.a
      q.commutesFirst ξτ
    show M₀ (q.P (cY.iso (cY.product.tmul ξ η))) = M p (T (cY.iso (cY.product.tmul ξ η)))
    rw [hT.apply ξ ξτ η rfl, ← hMq, q.isPairMap.apply ξτ ξa (τ₂ η) rfl,
      q.isPairMap_slices.apply ξ ξa η (by rw [hVa]; rfl), hWb]
    exact hM₀.apply ξa ξa _ rfl
  exact (DFunLike.congr_fun hQ (U v)).symm.trans
    ((congrArg M₀ (h q v)).trans (DFunLike.congr_fun hP v))

end FieldTheoryResults.ConformalNets

end
