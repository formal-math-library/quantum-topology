/-
The fused defect acts faithfully on a fusion of vacuum sectors.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MiddleSector
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMoving
import Canon.Lemmas.ConformalNet.Dual.VacuumUnique
import Canon.Lemmas.ConformalNet.Dual.FusionUnique

/-!
# The fused defect acts faithfully on a fusion of vacuum sectors

By uniqueness of vacuum sectors the upper half acts faithfully on every fusion of two of them. An
interval that reaches further, past one of the gluing intervals, is moved to the upper half by a
diffeomorphism supported in one monochrome part, which a unitary implements.

## Main results

* `FieldTheoryResults.ConformalNets.exists_faithful_pairActions`: on the two longer intervals.
-/

open Set VonNeumannAlgebra ConformalNet
open scoped ContDiff

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

open BiInterval

variable {A B C : Net} {D₁ : BicolouredNet A B} {D₂ : BicolouredNet B C} {F : BicolouredNet A C}
  (φ : BicolouredNet.Fusion D₁ D₂ F) {H : Sector D₁ D₁} {K : Sector D₂ D₂}

/-- The upper half acts faithfully on any fusion of two vacuum sectors. -/
theorem injective_fused_standard (hB : B.IsConformal) (hH : H.IsVacuum) (hK : K.IsVacuum)
    (G : Sector.Gluing H K) {Φ : (F.alg standard).Elements →⋆ₐ[ℂ] (G.space →L[ℂ] G.space)}
    (hn : IsNormalMap fun z => Φ z)
    (hl : ∀ x, G.ActsOnFirst (H.upper _ (IsUpper.leftPart isUpper_standard) x)
      (Φ (φ.left standard x)))
    (hr : ∀ y, G.ActsOnSecond (K.upper _ (IsUpper.rightPart isUpper_standard) y)
      (Φ (φ.right standard y))) : Function.Injective Φ := by
  obtain ⟨H₀, K₀, hH₀, hK₀, G₀, π, hinj, hπ, h₁, h₂⟩ := φ.realised
  obtain ⟨U, hu, hul⟩ := hH₀.exists_unitary_halves hH
  obtain ⟨V, hv, hvl⟩ := hK₀.exists_unitary_halves hK
  obtain ⟨e, hef, hes⟩ := G₀.exists_transport_both G U (Sector.map_black_gluing U hu hul hB) V
    (Sector.map_white_gluing V hv hvl hB)
  let σ := e.conjStarAlgEquiv.toStarAlgHom.comp π
  have hσ : IsNormalMap fun z => σ z := by
    have h := hπ.compress (e.symm.toContinuousLinearEquiv : G.space →L[ℂ] G₀.space)
      e.symm.toLinearIsometry.norm_toContinuousLinearMap_le
    rwa [e.symm.adjoint_eq_symm] at h
  have hle : standard.lo ≤ standard.leftPart.lo := le_rfl
  have heq : σ = Φ := IsNormalMap.eq_of_eqOn_generators
    ((φ.generate standard).2 (subset_generated _)) σ Φ hσ hn <| by
      rintro _ (⟨x, rfl⟩ | ⟨y, rfl⟩)
      · refine ⟨φ.left standard x, rfl, G.actsOnFirst_unique
          (Sector.upper_comp_mem_boundedVectors G x) (hef _ _ _ (fun v => ?_) (h₁ x)) (hl x)⟩
        rw [← H₀.upper_incl isUpper_leftPart isUpper_standard hle
          (by norm_num [standard, leftPart]),
          ← H.upper_incl isUpper_leftPart isUpper_standard hle
          (by norm_num [standard, leftPart])]
        exact hu _ v
      · refine ⟨φ.right standard y, rfl, G.actsOnSecond_unique (hes _ _ _ (fun v => ?_) (h₂ y))
          (hr y)⟩
        rw [← K₀.upper_incl isUpper_rightPart isUpper_standard
          (by norm_num [standard, rightPart]) le_rfl,
          ← K.upper_incl isUpper_rightPart isUpper_standard
          (by norm_num [standard, rightPart]) le_rfl]
        exact hv _ v
  rw [← heq]
  exact e.conjStarAlgEquiv.injective.comp hinj

/-- A representation intertwined with a faithful one by an invertible operator is faithful. -/
theorem injective_of_intertwined {Hq E : Type} [NormedAddCommGroup Hq] [InnerProductSpace ℂ Hq]
    [CompleteSpace Hq] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {Q : VonNeumannAlgebra Hq} {G : Set (Hq →L[ℂ] Hq)} (hG : Q ≤ generated G)
    (Φ Ψ : Q.toStarSubalgebra →⋆ₐ[ℂ] (E →L[ℂ] E)) (hΦ : IsNormalMap fun z => Φ z)
    (hΨ : IsNormalMap fun z => Ψ z) (hi : Function.Injective Ψ) {V V' : E →L[ℂ] E}
    (hVV : V ∘L V' = 1)
    (h : ∀ s ∈ G, ∃ x : Q.toStarSubalgebra, (x : Hq →L[ℂ] Hq) = s ∧ V ∘L Φ x = Ψ x ∘L V ∧
      V ∘L Φ (star x) = Ψ (star x) ∘L V) :
    Function.Injective Φ := by
  refine (injective_iff_map_eq_zero _).2 fun z hz => hi ((?_ : Ψ z = 0).trans (map_zero Ψ).symm)
  have k := IsNormalMap.comp_eq_comp_of_generators hG Φ Ψ hΦ hΨ V h z
  rw [hz, ContinuousLinearMap.comp_zero] at k
  calc Ψ z = Ψ z ∘L (V ∘L V') := by rw [hVV]; rfl
    _ = 0 := by rw [← ContinuousLinearMap.comp_assoc, ← k, ContinuousLinearMap.zero_comp]

section Moved

variable {G : Sector.Gluing H K} {Φ₀ : (F.alg standard).Elements →⋆ₐ[ℂ] (G.space →L[ℂ] G.space)}
  (hn₀ : IsNormalMap fun z => Φ₀ z) (hi₀ : Function.Injective Φ₀)
  (hl₀ : ∀ x, G.ActsOnFirst (H.upper _ (IsUpper.leftPart isUpper_standard) x)
    (Φ₀ (φ.left standard x)))
  (hr₀ : ∀ y, G.ActsOnSecond (K.upper _ (IsUpper.rightPart isUpper_standard) y)
    (Φ₀ (φ.right standard y)))
  {I : BiInterval} (hI : I.IsUpper) {Φ : (F.alg I).Elements →⋆ₐ[ℂ] (G.space →L[ℂ] G.space)}
  (hn : IsNormalMap fun z => Φ z)
  (hl : ∀ x, G.ActsOnFirst (H.upper _ (IsUpper.leftPart hI) x) (Φ (φ.left I x)))
  (hr : ∀ y, G.ActsOnSecond (K.upper _ (IsUpper.rightPart hI) y) (Φ (φ.right I y)))

include hn₀ hi₀ hl₀ hr₀ hn hl hr

/-- Moved inside the black part into the upper half, an interval acts faithfully. -/
theorem injective_fused_moved_black (hC : C.IsConformal) (hD₂ : D₂.IsDefect)
    (f : Emb I standard) (hf : f.IsPreserving) (hhi : 1 ≤ I.hi)
    (hf0 : ∀ t : I.toInterval.carrier, (t : ℝ) ≤ 0 → (f.toFun t : ℝ) = t) :
    Function.Injective Φ := by
  obtain ⟨f₁, hf₁⟩ := f.exists_isLeftContinuation
  obtain ⟨f₂, hf₂⟩ := f.exists_isRightContinuation
  have hlo : standard.leftPart.lo ≤ I.leftPart.lo := by
    have h := (f.toFun ⟨I.lo, I.toInterval.lo_mem⟩).2.1
    rwa [hf0 _ I.lo_neg.le] at h
  let i : Emb I.leftPart standard.leftPart := Emb.incl hlo (le_refl (1 / 3 : ℝ))
  have hi' : f₁ = i := Emb.ext (funext fun t => Subtype.ext (by
    rcases le_total 0 (t : ℝ) with ht | ht
    · exact (hf₁ t).1 ht
    · exact ((hf₁ t).2 ⟨t, t.2.1, ht.trans I.hi_pos.le⟩ rfl ht).trans (hf0 _ ht)))
  let j : Emb standard.rightPart I.rightPart := Emb.incl (le_refl (-(1 / 3) : ℝ)) hhi
  have hW := IsUpper.rightPart hI
  obtain ⟨J, hJ, u, hu, hux⟩ := exists_move_black hC hD₂ K hW.1 hW (Emb.id _) (j.comp f₂)
    fun x hx => ((hf₂ x).1 hx).symm
  have hcomm : ∀ a n, K.black J hJ a ∘L K.secondBimodule.left n =
      K.secondBimodule.left n ∘L K.black J hJ a := fun a n =>
    (K.white_black_comm isWhite_gluingWhite hJ _ a).symm
  let V := G.product.mapSecond G.product (K.black J hJ u) (hcomm u)
  let V' := G.product.mapSecond G.product (K.black J hJ (star u)) (hcomm _)
  have hVV : V ∘L V' = 1 := G.product.ext_tmul fun ξ η => by
    refine (congrArg V (G.product.mapSecond_tmul G.product _ _ ξ η)).trans ?_
    refine (G.product.mapSecond_tmul G.product _ _ ξ _).trans (congrArg (G.product.tmul ξ) ?_)
    exact DFunLike.congr_fun (show K.black J hJ u * K.black J hJ (star u) = 1 by
      rw [← map_mul, Unitary.mul_star_self_of_mem hu, map_one]) η
  have hL : ∀ x, V ∘L Φ (φ.left I x) = Φ₀ (F.map f (φ.left I x)) ∘L V := fun x => by
    rw [← φ.left_natural f f₁ hf₁,
      eq_mapFirst_of_actsOnFirst G (upper_leftPart_comp_right H hI x) (hl x),
      eq_mapFirst_of_actsOnFirst G (upper_leftPart_comp_right H isUpper_standard _)
        (hl₀ (D₁.map f₁ x))]
    refine (mapFirst_comp_mapSecond (F₁ := G.product) (hA :=
      upper_leftPart_comp_right H hI x)).symm.trans
      (congrArg (· ∘L V) ?_)
    refine G.product.mapFirst_congr G.product ?_ _ _
    rw [hi']
    exact (H.upper_incl (IsUpper.leftPart hI) (IsUpper.leftPart isUpper_standard) _ _ x).symm
  have hR : ∀ y, V ∘L Φ (φ.right I y) = Φ₀ (F.map f (φ.right I y)) ∘L V := fun y => by
    rw [← φ.right_natural f f₂ hf₂,
      G.actsOnSecond_unique (hr y) (fun ξ η => G.product.mapSecond_tmul G.product _
        (upper_rightPart_comp_left K hI y) ξ η),
      G.actsOnSecond_unique (hr₀ (D₂.map f₂ y)) (fun ξ η => G.product.mapSecond_tmul G.product _
        (upper_rightPart_comp_left K isUpper_standard (D₂.map f₂ y)) ξ η)]
    refine mapSecond_comp_congr ?_
    have h := hux y
    rw [D₂.map_id, D₂.map_comp] at h
    exact h.trans (congrArg (fun S : K.space →L[ℂ] K.space => S * K.black J hJ u)
      (K.upper_incl (IsUpper.rightPart isUpper_standard) hW _ _ (D₂.map f₂ y)))
  refine injective_of_intertwined ((φ.generate I).2 (subset_generated _)) Φ
    (compHom Φ₀ (F.map f) (F.map_oriented f) hf) hn
    (isNormalMap_comp (φ := fun w => F.map f w) (π := fun w => Φ₀ w) (F.map_oriented f).normal hn₀)
    (hi₀.comp (F.map_injective f)) hVV ?_
  rintro _ (⟨x, rfl⟩ | ⟨y, rfl⟩)
  · exact ⟨φ.left I x, rfl, hL x, by rw [← map_star (φ.left I).toStarAlgHom]; exact hL (star x)⟩
  · exact ⟨φ.right I y, rfl, hR y, by rw [← map_star (φ.right I).toStarAlgHom]; exact hR (star y)⟩

/-- Moved inside the white part into the upper half, an interval acts faithfully. -/
theorem injective_fused_moved_white (hA : A.IsConformal) (hD₁ : D₁.IsDefect)
    (f : Emb I standard) (hf : f.IsPreserving) (hlo : I.lo ≤ -1)
    (hf0 : ∀ t : I.toInterval.carrier, 0 ≤ (t : ℝ) → (f.toFun t : ℝ) = t) :
    Function.Injective Φ := by
  obtain ⟨f₁, hf₁⟩ := f.exists_isLeftContinuation
  obtain ⟨f₂, hf₂⟩ := f.exists_isRightContinuation
  have hhi : I.rightPart.hi ≤ standard.rightPart.hi := by
    have h := (f.toFun ⟨I.hi, I.toInterval.hi_mem⟩).2.2
    rwa [hf0 _ I.hi_pos.le] at h
  let i : Emb I.rightPart standard.rightPart := Emb.incl (le_refl (-(1 / 3) : ℝ)) hhi
  have hi' : f₂ = i := Emb.ext (funext fun t => Subtype.ext (by
    rcases le_total (t : ℝ) 0 with ht | ht
    · exact (hf₂ t).1 ht
    · exact ((hf₂ t).2 ⟨t, I.lo_neg.le.trans ht, t.2.2⟩ rfl ht).trans (hf0 _ ht)))
  let j : Emb standard.leftPart I.leftPart := Emb.incl hlo (le_refl (1 / 3 : ℝ))
  have hW := IsUpper.leftPart hI
  obtain ⟨J, hJ, u, hu, hux⟩ := exists_move_white hA hD₁ H hW.1 hW (Emb.id _) (j.comp f₁)
    fun x hx => ((hf₁ x).1 hx).symm
  have hcomm : ∀ a y, H.white J hJ a ∘L (H.firstBimodule.right y).unop =
      (H.firstBimodule.right y).unop ∘L H.white J hJ a := fun a y =>
    H.white_black_comm hJ isBlack_gluingBlack a _
  let V := G.product.mapFirst G.product (H.white J hJ u) (hcomm u)
  let V' := G.product.mapFirst G.product (H.white J hJ (star u)) (hcomm _)
  have hVV : V ∘L V' = 1 := G.product.ext_tmul fun ξ η => by
    refine (congrArg V (G.product.mapFirst_tmul G.product _ _ ξ η)).trans ?_
    refine (G.product.mapFirst_tmul G.product _ _ _ η).trans ?_
    refine congrArg (fun ζ => G.product.tmul ζ η) (Subtype.ext
      (ContinuousLinearMap.ext fun v => ?_))
    exact DFunLike.congr_fun (show H.white J hJ u * H.white J hJ (star u) = 1 by
      rw [← map_mul, Unitary.mul_star_self_of_mem hu, map_one]) (ξ.1 v)
  have hL : ∀ x, V ∘L Φ (φ.left I x) = Φ₀ (F.map f (φ.left I x)) ∘L V := fun x => by
    rw [← φ.left_natural f f₁ hf₁,
      eq_mapFirst_of_actsOnFirst G (upper_leftPart_comp_right H hI x) (hl x),
      eq_mapFirst_of_actsOnFirst G (upper_leftPart_comp_right H isUpper_standard (D₁.map f₁ x))
        (hl₀ (D₁.map f₁ x))]
    refine mapFirst_comp_congr ?_
    have h := hux x
    rw [D₁.map_id, D₁.map_comp] at h
    exact h.trans (congrArg (fun S : H.space →L[ℂ] H.space => S * H.white J hJ u)
      (H.upper_incl (IsUpper.leftPart isUpper_standard) hW _ _ (D₁.map f₁ x)))
  have hR : ∀ y, V ∘L Φ (φ.right I y) = Φ₀ (F.map f (φ.right I y)) ∘L V := fun y => by
    rw [← φ.right_natural f f₂ hf₂,
      G.actsOnSecond_unique (hr y) (fun ξ η => G.product.mapSecond_tmul G.product _
        (upper_rightPart_comp_left K hI y) ξ η),
      G.actsOnSecond_unique (hr₀ (D₂.map f₂ y)) (fun ξ η => G.product.mapSecond_tmul G.product _
        (upper_rightPart_comp_left K isUpper_standard (D₂.map f₂ y)) ξ η)]
    refine (mapFirst_comp_mapSecond (F₁ := G.product) (hB' :=
      upper_rightPart_comp_left K hI y)).trans
      (congrArg (· ∘L V) ?_)
    refine G.product.ext_tmul fun ξ η => ?_
    rw [hi']
    refine (G.product.mapSecond_tmul G.product _ _ ξ η).trans
      (Eq.trans ?_ (G.product.mapSecond_tmul G.product _ _ ξ η).symm)
    exact congrArg (fun S : K.space →L[ℂ] K.space => G.product.tmul ξ (S η))
      (K.upper_incl (IsUpper.rightPart hI) (IsUpper.rightPart isUpper_standard) _ _ y).symm
  refine injective_of_intertwined ((φ.generate I).2 (subset_generated _)) Φ
    (compHom Φ₀ (F.map f) (F.map_oriented f) hf) hn
    (isNormalMap_comp (φ := fun w => F.map f w) (π := fun w => Φ₀ w) (F.map_oriented f).normal hn₀)
    (hi₀.comp (F.map_injective f)) hVV ?_
  rintro _ (⟨x, rfl⟩ | ⟨y, rfl⟩)
  · exact ⟨φ.left I x, rfl, hL x, by rw [← map_star (φ.left I).toStarAlgHom]; exact hL (star x)⟩
  · exact ⟨φ.right I y, rfl, hR y, by rw [← map_star (φ.right I).toStarAlgHom]; exact hR (star y)⟩

end Moved

theorem isUpper_toBlackEnd_standard : (toBlackEnd standard).IsUpper :=
  ⟨rfl, show (-2 : ℝ) < -1 by norm_num, show (5 / 3 : ℝ) < 2 by norm_num⟩

theorem isUpper_toWhiteEnd_standard : (toWhiteEnd standard).IsUpper :=
  ⟨rfl, show (-2 : ℝ) < -(5 / 3) by norm_num, show (1 : ℝ) < 2 by norm_num⟩

/-- The black continuation of the upper half is moved into it. -/
theorem exists_moving_blackEnd : ∃ f : Emb (toBlackEnd standard) standard, f.IsPreserving ∧
    ∀ t : (toBlackEnd standard).toInterval.carrier, (t : ℝ) ≤ 0 → (f.toFun t : ℝ) = t := by
  obtain ⟨M, hM, hMd, hMp, ε, hε, hfix⟩ :=
    Interval.Emb.exists_moving_fun (a := 1 / 2) (b := 7 / 4) (p := 5 / 3) (q := 1)
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  have hmono : StrictMono M := strictMono_of_deriv_pos hMd
  have hlow : ∀ t, t ≤ 1 / 2 → M t = t := fun t ht => hfix t (.inl (by linarith))
  have hm : ∀ t ∈ (toBlackEnd standard).toInterval.carrier, M t ∈ standard.toInterval.carrier :=
    fun t ht => ⟨(hlow (-1) (by norm_num)).ge.trans (hmono.monotone ht.1),
      (hmono.monotone ht.2).trans_eq hMp⟩
  exact ⟨⟨Interval.Emb.ofFun M hM (fun t _ => (hMd t).ne') hm, 1 / 2, by norm_num,
    fun x hx => hlow _ (abs_lt.1 hx).2.le⟩, rfl, fun t ht => hlow t (ht.trans (by norm_num))⟩

/-- The white continuation of the upper half is moved into it. -/
theorem exists_moving_whiteEnd : ∃ f : Emb (toWhiteEnd standard) standard, f.IsPreserving ∧
    ∀ t : (toWhiteEnd standard).toInterval.carrier, 0 ≤ (t : ℝ) → (f.toFun t : ℝ) = t := by
  obtain ⟨M, hM, hMd, hMp, ε, hε, hfix⟩ :=
    Interval.Emb.exists_moving_fun (a := -(7 / 4)) (b := -(1 / 2)) (p := -(5 / 3)) (q := -1)
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  have hmono : StrictMono M := strictMono_of_deriv_pos hMd
  have hup : ∀ t, -(1 / 2) ≤ t → M t = t := fun t ht => hfix t (.inr (by linarith))
  have hm : ∀ t ∈ (toWhiteEnd standard).toInterval.carrier, M t ∈ standard.toInterval.carrier :=
    fun t ht => ⟨hMp.ge.trans (hmono.monotone ht.1),
      (hmono.monotone ht.2).trans_eq (hup 1 (by norm_num))⟩
  exact ⟨⟨Interval.Emb.ofFun M hM (fun t _ => (hMd t).ne') hm, 1 / 2, by norm_num,
    fun x hx => hup _ (abs_lt.1 hx).1.le⟩, rfl,
    fun t ht => hup t ((show (-(1 / 2) : ℝ) ≤ 0 by norm_num).trans ht)⟩

/-- The action moves from a gluing to a fusion with the middle sector as bimodule. -/
theorem exists_pairAction_of_fused {S : StandardForm (B.alg gluingInterval).alg}
    (R : RelativeTensorProduct S H.firstBimodule (middleBimodule K)) {I : BiInterval}
    (hI : I.IsUpper) (G : Sector.Gluing H K) (hG : G.std = S)
    {Φ : (F.alg I).Elements →⋆ₐ[ℂ] (G.space →L[ℂ] G.space)} (hn : IsNormalMap fun z => Φ z)
    (hi : Function.Injective Φ)
    (hl : ∀ x, G.ActsOnFirst (H.upper _ (IsUpper.leftPart hI) x) (Φ (φ.left I x)))
    (hr : ∀ y, G.ActsOnSecond (K.upper _ (IsUpper.rightPart hI) y) (Φ (φ.right I y))) :
    ∃ Ψ, IsPairAction φ H K R hI Ψ ∧ Function.Injective Ψ := by
  subst hG
  obtain ⟨Ψ, hΨn, hΨi, hΨl, hΨr⟩ := exists_rep_moveSecond (X := H.firstBimodule)
    (Y := middleBimodule K) (Y₀ := K.secondBimodule) (φ.left I) (φ.right I)
    ((φ.generate I).2 (subset_generated _)) R G.product (H.upper _ (IsUpper.leftPart hI))
    (upper_leftPart_comp_right H hI) (K.upper _ (IsUpper.rightPart hI))
    (upper_rightPart_comp_left K hI) (K.upper _ (IsUpper.rightPart hI))
    (upper_rightPart_comp_left K hI) (isResolution_one (E := K.space))
    (isResolution_one (E := K.space)) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) Φ hn hi (fun x => eq_mapFirst_of_actsOnFirst G _ (hl x))
    fun y => G.actsOnSecond_unique (hr y) fun ξ η => G.product.mapSecond_tmul G.product _ _ ξ η
  exact ⟨Ψ, ⟨hΨn, hΨl, hΨr⟩, hΨi⟩

/-- The action moves from a gluing to a fusion with the middle sector as first bimodule. -/
theorem exists_pairAction'_of_fused {S : StandardForm (B.alg gluingInterval).alg}
    (R : RelativeTensorProduct S (middleBimodule H) K.secondBimodule) {I : BiInterval}
    (hI : I.IsUpper) (G : Sector.Gluing H K) (hG : G.std = S)
    {Φ : (F.alg I).Elements →⋆ₐ[ℂ] (G.space →L[ℂ] G.space)} (hn : IsNormalMap fun z => Φ z)
    (hi : Function.Injective Φ)
    (hl : ∀ x, G.ActsOnFirst (H.upper _ (IsUpper.leftPart hI) x) (Φ (φ.left I x)))
    (hr : ∀ y, G.ActsOnSecond (K.upper _ (IsUpper.rightPart hI) y) (Φ (φ.right I y))) :
    ∃ Ψ, IsPairAction' φ H K R hI Ψ ∧ Function.Injective Ψ := by
  subst hG
  obtain ⟨Ψ, hΨn, hΨi, hΨl, hΨr⟩ := exists_rep_moveFirst (X := middleBimodule H)
    (X₀ := H.firstBimodule) (Y := K.secondBimodule) (φ.left I) (φ.right I)
    ((φ.generate I).2 (subset_generated _)) R G.product (H.upper _ (IsUpper.leftPart hI))
    (upper_leftPart_comp_right H hI) (H.upper _ (IsUpper.leftPart hI))
    (upper_leftPart_comp_right H hI) (K.upper _ (IsUpper.rightPart hI))
    (upper_rightPart_comp_left K hI) (isResolution_one (E := H.space))
    (isResolution_one (E := H.space)) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) Φ hn hi (fun x => eq_mapFirst_of_actsOnFirst G _ (hl x))
    fun y => G.actsOnSecond_unique (hr y) fun ξ η => G.product.mapSecond_tmul G.product _ _ ξ η
  exact ⟨Ψ, ⟨hΨn, hΨl, hΨr⟩, hΨi⟩

/-- **Faithful pair actions**: on a fusion of two vacuum sectors the fused defect acts faithfully
on the continuations of the upper half to `5/3` and to `-5/3`. -/
theorem exists_faithful_pairActions (hA : A.IsConformal) (hB : B.IsConformal) (hC : C.IsConformal)
    (hD₁ : D₁.IsDefect) (hD₂ : D₂.IsDefect) (hH : H.IsVacuum) (hK : K.IsVacuum)
    (S : StandardForm (B.alg gluingInterval).alg) :
    (∀ R : RelativeTensorProduct S H.firstBimodule (middleBimodule K),
      ∃ Ψ, IsPairAction φ H K R isUpper_toBlackEnd_standard Ψ ∧ Function.Injective Ψ) ∧
    ∀ R : RelativeTensorProduct S (middleBimodule H) K.secondBimodule,
      ∃ Ψ, IsPairAction' φ H K R isUpper_toWhiteEnd_standard Ψ ∧ Function.Injective Ψ := by
  let G : Sector.Gluing H K :=
    ⟨S, VonNeumannAlgebra.ConnesFusion.fusion S H.firstBimodule K.secondBimodule⟩
  obtain ⟨Φ, hn, hl, hr⟩ := exists_fused_upper φ G hB hD₁ hD₂ isUpper_standard
  obtain ⟨Φb, hnb, hlb, hrb⟩ := exists_fused_upper φ G hB hD₁ hD₂ isUpper_toBlackEnd_standard
  obtain ⟨Φw, hnw, hlw, hrw⟩ := exists_fused_upper φ G hB hD₁ hD₂ isUpper_toWhiteEnd_standard
  have hi := injective_fused_standard φ hB hH hK G hn hl hr
  obtain ⟨fb, hfb, hfb0⟩ := exists_moving_blackEnd
  obtain ⟨fw, hfw, hfw0⟩ := exists_moving_whiteEnd
  exact ⟨fun R => exists_pairAction_of_fused φ R isUpper_toBlackEnd_standard G rfl hnb
      (injective_fused_moved_black φ hn hi hl hr isUpper_toBlackEnd_standard hnb hlb hrb hC hD₂ fb
        hfb (show (1 : ℝ) ≤ 5 / 3 by norm_num) hfb0) hlb hrb,
    fun R => exists_pairAction'_of_fused φ R isUpper_toWhiteEnd_standard G rfl hnw
      (injective_fused_moved_white φ hn hi hl hr isUpper_toWhiteEnd_standard hnw hlw hrw hA hD₁ fw
        hfw (show (-(5 / 3) : ℝ) ≤ -1 by norm_num) hfw0) hlw hrw⟩

end FieldTheoryResults.ConformalNets
