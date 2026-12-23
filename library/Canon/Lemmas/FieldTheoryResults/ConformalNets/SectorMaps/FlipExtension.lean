/-
Flip operators fused with a vacuum sector.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.FusionFlip
import Canon.Lemmas.FieldTheoryResults.ConformalNets.FusionTriangle
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.AssociatorAxioms
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.FlipParts
import Canon.Lemmas.VonNeumann.ConnesFusion.FirstFactorRep
import Canon.Lemmas.VonNeumann.ConnesFusion.SecondFactorRep

/-!
# A flip operator fused with a vacuum sector

The middle interval of a flip reaches neither gluing interval, so its action on the vacuum sector
of two defects extends to the fusion with the vacuum sector of a third. Read through the map of
vacuum sectors of the associator it is the middle action of the flip in which the third defect is
grouped with its neighbour.

## Main results

* `FieldTheoryResults.ConformalNets.exists_flipExtension_right`: the third defect on the right.
* `FieldTheoryResults.ConformalNets.exists_flipExtension_left`: the third defect on the left.
-/

open CategoryTheory VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

open BiInterval (standard isUpper_standard Emb BlackEmb WhiteEmb)

variable {O : Operations} {A B C N : FiniteNet} {D : Defect A B} {E : Defect B C}
  {F : Defect C N}

/-- The first part acts from the continued upper part left of the gluing. -/
theorem firstPartRep_eq_upper (x : (D.net.alg standard.leftPart).Elements) :
    O.firstPartRep D E x = (O.vacuum (O.comp D E)).sector.upper _ BiInterval.isUpper_leftPart
      ((O.fusion D E).left standard.leftPart x) := by
  let f₀ : Emb standard.leftPart standard :=
    Emb.incl le_rfl (show (1 / 3 : ℝ) ≤ 1 by norm_num)
  let f₁ : Emb standard.leftPart.leftPart standard.leftPart := Emb.incl le_rfl le_rfl
  have e : (O.fusion D E).left standard x =
      (O.comp D E).net.map f₀ ((O.fusion D E).left standard.leftPart x) :=
    (congrArg ((O.fusion D E).left standard) ((congrArg (fun k => D.net.map k x)
      (Emb.ext (funext fun _ => rfl) : f₁ = Emb.id _)).trans (D.net.map_id _ x))).symm.trans
      ((O.fusion D E).left_natural f₀ f₁
        (fun _ => ⟨fun _ => rfl, fun _ h _ => h.symm⟩) x)
  rw [← (O.vacuum (O.comp D E)).sector.upper_incl BiInterval.isUpper_leftPart isUpper_standard
    le_rfl (show (1 / 3 : ℝ) ≤ 1 by norm_num)]
  exact congrArg ((O.vacuum (O.comp D E)).sector.upper _ isUpper_standard) e

/-- The second part acts from the continued upper part right of the gluing. -/
theorem secondPartRep_eq_upper (z : (E.net.alg standard.rightPart).Elements) :
    O.secondPartRep D E z = (O.vacuum (O.comp D E)).sector.upper _ BiInterval.isUpper_rightPart
      ((O.fusion D E).right standard.rightPart z) := by
  let f₀ : Emb standard.rightPart standard :=
    Emb.incl (show (-1 : ℝ) ≤ -(1 / 3) by norm_num) le_rfl
  let f₁ : Emb standard.rightPart.rightPart standard.rightPart := Emb.incl le_rfl le_rfl
  have e : (O.fusion D E).right standard z =
      (O.comp D E).net.map f₀ ((O.fusion D E).right standard.rightPart z) :=
    (congrArg ((O.fusion D E).right standard) ((congrArg (fun k => E.net.map k z)
      (Emb.ext (funext fun _ => rfl) : f₁ = Emb.id _)).trans (E.net.map_id _ z))).symm.trans
      ((O.fusion D E).right_natural f₀ f₁
        (fun _ => ⟨fun _ => rfl, fun _ h _ => h.symm⟩) z)
  rw [← (O.vacuum (O.comp D E)).sector.upper_incl BiInterval.isUpper_rightPart isUpper_standard
    (show (-1 : ℝ) ≤ -(1 / 3) by norm_num) le_rfl]
  exact congrArg ((O.vacuum (O.comp D E)).sector.upper _ isUpper_standard) e

/-- A white interval of the second part lies left of the gluing. -/
theorem exists_secondPartRep_white_eq {J : Interval} (g : WhiteEmb J standard.rightPart) :
    ∃ g' : WhiteEmb J standard.leftPart.rightPart, (∀ t, (g'.toFun t : ℝ) = g.toFun t) ∧
      ∀ y, O.secondPartRep D E (E.net.white g y) =
        (O.vacuum (O.comp D E)).sector.upper _ BiInterval.isUpper_leftPart
          ((O.fusion D E).right standard.leftPart (E.net.white g' y)) := by
  let g' : WhiteEmb J standard.leftPart.rightPart :=
    ⟨g.toEmb.corestrict standard.leftPart.rightPart.toInterval (by
      rintro _ ⟨t, rfl⟩
      exact ⟨(g.toFun t).2.1, show (g.toFun t : ℝ) ≤ 1 / 3 by linarith [g.neg t]⟩),
      fun t => g.neg t⟩
  refine ⟨g', fun _ => rfl, fun y => ?_⟩
  let f₀ : Emb standard.leftPart standard :=
    Emb.incl le_rfl (show (1 / 3 : ℝ) ≤ 1 by norm_num)
  let f₁ : Emb standard.leftPart.rightPart standard.rightPart :=
    Emb.incl le_rfl (show (1 / 3 : ℝ) ≤ 1 by norm_num)
  have e : (O.fusion D E).right standard (E.net.white g y) =
      (O.comp D E).net.map f₀ ((O.fusion D E).right standard.leftPart (E.net.white g' y)) :=
    (congrArg ((O.fusion D E).right standard) ((congrArg (fun k => E.net.white k y)
      (WhiteEmb.ext (funext fun _ => rfl) : g = f₁.compWhite g')).trans
      (E.net.map_white f₁ g' y))).trans
      ((O.fusion D E).right_natural f₀ f₁ (fun _ => ⟨fun _ => rfl, fun _ h _ => h.symm⟩) _)
  rw [← (O.vacuum (O.comp D E)).sector.upper_incl BiInterval.isUpper_leftPart isUpper_standard
    le_rfl (show (1 / 3 : ℝ) ≤ 1 by norm_num)]
  exact congrArg ((O.vacuum (O.comp D E)).sector.upper _ isUpper_standard) e

/-- A black interval of the first part lies right of the gluing. -/
theorem exists_firstPartRep_black_eq {J : Interval} (g : BlackEmb J standard.leftPart) :
    ∃ g' : BlackEmb J standard.rightPart.leftPart, (∀ t, (g'.toFun t : ℝ) = g.toFun t) ∧
      ∀ y, O.firstPartRep D E (D.net.black g y) =
        (O.vacuum (O.comp D E)).sector.upper _ BiInterval.isUpper_rightPart
          ((O.fusion D E).left standard.rightPart (D.net.black g' y)) := by
  let g' : BlackEmb J standard.rightPart.leftPart :=
    ⟨g.toEmb.corestrict standard.rightPart.leftPart.toInterval (by
      rintro _ ⟨t, rfl⟩
      exact ⟨show -(1 / 3 : ℝ) ≤ (g.toFun t : ℝ) by linarith [g.pos t], (g.toFun t).2.2⟩),
      fun t => g.pos t⟩
  refine ⟨g', fun _ => rfl, fun y => ?_⟩
  let f₀ : Emb standard.rightPart standard :=
    Emb.incl (show (-1 : ℝ) ≤ -(1 / 3) by norm_num) le_rfl
  let f₁ : Emb standard.rightPart.leftPart standard.leftPart :=
    Emb.incl (show (-1 : ℝ) ≤ -(1 / 3) by norm_num) le_rfl
  have e : (O.fusion D E).left standard (D.net.black g y) =
      (O.comp D E).net.map f₀ ((O.fusion D E).left standard.rightPart (D.net.black g' y)) :=
    (congrArg ((O.fusion D E).left standard) ((congrArg (fun k => D.net.black k y)
      (BlackEmb.ext (funext fun _ => rfl) : g = f₁.compBlack g')).trans
      (D.net.map_black f₁ g' y))).trans
      ((O.fusion D E).left_natural f₀ f₁ (fun _ => ⟨fun _ => rfl, fun _ h _ => h.symm⟩) _)
  rw [← (O.vacuum (O.comp D E)).sector.upper_incl BiInterval.isUpper_rightPart isUpper_standard
    (show (-1 : ℝ) ≤ -(1 / 3) by norm_num) le_rfl]
  exact congrArg ((O.vacuum (O.comp D E)).sector.upper _ isUpper_standard) e

variable {cDE : O.VacuumPresentation D E} {cEF : O.VacuumPresentation E F}
  {c₁ : O.VacuumPresentation (O.comp D E) F} {c₂ : O.VacuumPresentation D (O.comp E F)}

/-- **The middle action respects the black gluing interval.** -/
theorem commute_middleRep_gluingBlack {K : Interval} (hlo' : -(1 / 3) < K.lo) (hlo : K.lo < 0)
    (hhi : 0 < K.hi) (hhi' : K.hi < 1 / 3) {γ : (B.net.alg K).Elements →⋆ₐ[ℂ]
      ((O.vacuum (O.comp D E)).sector.space →L[ℂ] (O.vacuum (O.comp D E)).sector.space)}
    (hγ : IsMiddleRep (O.firstPartRep D E) (O.secondPartRep D E) γ) (m : (B.net.alg K).Elements)
    (n : (C.net.alg gluingInterval).Elements) :
    γ m ∘L ((O.vacuum (O.comp D E)).sector.firstBimodule.right n).unop =
      ((O.vacuum (O.comp D E)).sector.firstBimodule.right n).unop ∘L γ m :=
  ((commute_middleRep B.isConformal hlo' hlo hhi hhi' hγ
    (X := ((O.vacuum (O.comp D E)).sector.firstBimodule.right n).unop)
    (fun J g _ y => by
      rw [firstPartRep_eq_upper]
      exact (upper_leftPart_comp_right (O.vacuum (O.comp D E)).sector isUpper_standard _ n).symm)
    (fun J g _ y => by
      obtain ⟨g', -, e⟩ := exists_secondPartRep_white_eq (O := O) (D := D) (E := E) g
      rw [e y]
      exact (upper_leftPart_comp_right (O.vacuum (O.comp D E)).sector isUpper_standard _ n).symm)
    m).eq).symm

/-- **The middle action respects the white gluing interval.** -/
theorem commute_middleRep_gluingWhite {K : Interval} (hlo' : -(1 / 3) < K.lo) (hlo : K.lo < 0)
    (hhi : 0 < K.hi) (hhi' : K.hi < 1 / 3) {γ : (C.net.alg K).Elements →⋆ₐ[ℂ]
      ((O.vacuum (O.comp E F)).sector.space →L[ℂ] (O.vacuum (O.comp E F)).sector.space)}
    (hγ : IsMiddleRep (O.firstPartRep E F) (O.secondPartRep E F) γ) (m : (C.net.alg K).Elements)
    (n : (B.net.alg gluingInterval).Elements) :
    γ m ∘L (O.vacuum (O.comp E F)).sector.secondBimodule.left n =
      (O.vacuum (O.comp E F)).sector.secondBimodule.left n ∘L γ m :=
  ((commute_middleRep C.isConformal hlo' hlo hhi hhi' hγ
    (X := (O.vacuum (O.comp E F)).sector.secondBimodule.left n)
    (fun J g _ y => by
      obtain ⟨g', -, e⟩ := exists_firstPartRep_black_eq (O := O) (D := E) (E := F) g
      rw [e y]
      exact (upper_rightPart_comp_left (O.vacuum (O.comp E F)).sector isUpper_standard _ n).symm)
    (fun J g _ y => by
      rw [secondPartRep_eq_upper]
      exact (upper_rightPart_comp_left (O.vacuum (O.comp E F)).sector isUpper_standard _ n).symm)
    m).eq).symm

/-- The map of vacuum sectors of the associator carries upper halves along it. -/
theorem vacuumMap_assoc_comm_upper (z : ((O.comp (O.comp D E) F).net.alg standard).Elements) :
    SectorHom.toCLM (O.vacuumFunctor.map (O.compAssociator D E F).hom) ∘L
        (O.vacuum (O.comp (O.comp D E) F)).sector.upper _ isUpper_standard z =
      (O.vacuum (O.comp D (O.comp E F))).sector.upper _ isUpper_standard
          ((O.exists_compAssociator D E F).choose.hom standard z) ∘L
        SectorHom.toCLM (O.vacuumFunctor.map (O.compAssociator D E F).hom) :=
  (SectorHom.comm_upper (O.vacuumFunctor.map (O.compAssociator D E F).hom) _ isUpper_standard
    z).trans (congrArg (fun q : DefectHom _ _ =>
      (O.vacuum (O.comp D (O.comp E F))).sector.upper _ isUpper_standard (q.iso.hom standard z) ∘L
        SectorHom.toCLM (O.vacuumFunctor.map (O.compAssociator D E F).hom))
      (O.vacuumFunctor_map_boundary (O.compAssociator D E F).hom).1)

/-- **A flip fused on the right.** -/
theorem exists_flipExtension_right (G : GapShift) {T : (O.vacuum (O.comp D E)).sector.space →L[ℂ]
      (O.vacuum (O.comp D E)).sector.space}
    (hT : IsFlipOperator G (O.firstPartRep D E) (O.secondPartRep D E) T)
    (c₁ : O.VacuumPresentation (O.comp D E) F) :
    ∃ K, IsConnesFusionMap (NormalStarAlgHom.id (C.net.alg gluingInterval).alg)
        c₁.product c₁.iso c₁.product c₁.iso T (ContinuousLinearMap.id ℂ _) K ∧
      ∀ {T'}, IsFlipOperator G (O.firstPartRep D (O.comp E F)) (O.secondPartRep D (O.comp E F))
          T' → ∀ v, SectorHom.toCLM (O.vacuumFunctor.map (O.compAssociator D E F).hom) (K v) =
        T' (SectorHom.toCLM (O.vacuumFunctor.map (O.compAssociator D E F).hom) v) := by
  obtain ⟨γ, u, hγ, hu, rfl⟩ := hT
  obtain ⟨hlo', hlo, hhi, hhi'⟩ := IsFlipOperator.gap_bounds G
  let H := (O.vacuum (O.comp D E)).sector
  let V := (O.vacuum (O.comp (O.comp D E) F)).sector
  let θ := (O.exists_compAssociator D E F).choose
  have hθ : BicolouredNet.IsAssociator _ _ _ _ θ :=
    (O.exists_compAssociator D E F).choose_spec
  obtain ⟨Φ, hΦ, hΦ'⟩ := c₁.product.exists_rep_first γ hγ.1
    (commute_middleRep_gluingBlack hlo' hlo hhi hhi' hγ)
  let Γ : (B.net.alg G.gap).Elements →⋆ₐ[ℂ] (V.space →L[ℂ] V.space) :=
    c₁.iso.conjStarAlgEquiv.toStarAlgHom.comp Φ
  have hΓ : ∀ m w, γ m = H.upper _ BiInterval.isUpper_leftPart w →
      Γ m = V.upper _ isUpper_standard ((O.fusion (O.comp D E) F).left standard w) :=
    fun m w e => by
    have h := (⟨_, c₁.product⟩ : Sector.Gluing H _).actsOnFirst_unique
      (Sector.upper_comp_mem_boundedVectors _ w)
      (fun ξ ξ' η hξ => hΦ' m ξ ξ' η (hξ.trans (congrArg (· ∘L ξ.1) e.symm)))
      (c₁.isHorizontalFusionUnitary.halves.1 w)
    refine ContinuousLinearMap.ext fun v => ?_
    show c₁.iso (Φ m (c₁.iso.symm v)) = _
    refine (congrArg c₁.iso (DFunLike.congr_fun h (c₁.iso.symm v))).trans ?_
    exact (c₁.iso.apply_symm_apply _).trans (congrArg _ (c₁.iso.apply_symm_apply v))
  let ℓ₁ := (V.upper _ isUpper_standard).comp
    ((θ.symm.hom standard).comp ((O.fusion D (O.comp E F)).left standard)).toStarAlgHom
  let r₁ := (V.upper _ isUpper_standard).comp
    ((θ.symm.hom standard).comp ((O.fusion D (O.comp E F)).right standard)).toStarAlgHom
  have back : ∀ {z z'}, θ.hom standard z = z' → θ.symm.hom standard z' = z := fun h =>
    (congrArg _ h.symm).trans (θ.symm_hom_apply standard _)
  have hmid : IsMiddleRep ℓ₁ r₁ Γ := by
    refine ⟨isNormalMap_conj hΦ c₁.iso, fun J j g hg y => ?_, fun J j g hg y => ?_⟩
    · refine (hΓ _ _ ((hγ.2.1 J j g hg y).trans (firstPartRep_eq_upper _))).trans
        (congrArg (V.upper _ isUpper_standard) ?_)
      exact (back ((hθ standard).1 _)).symm
    · obtain ⟨g', hg', e⟩ := exists_secondPartRep_white_eq (O := O) (D := D) (E := E) g
      refine (hΓ _ _ ((hγ.2.2 J j g hg y).trans (e y))).trans
        (congrArg (V.upper _ isUpper_standard) (Eq.symm ?_))
      refine back (((hθ standard).2.1 _).trans (congrArg
        ((O.fusion D (O.comp E F)).right standard) ?_))
      exact (O.fusion E F).left_white g g' hg' y
  refine ⟨Γ u, ⟨_, isFusedOperator_of_linear
    (commute_middleRep_gluingBlack hlo' hlo hhi hhi' hγ u) (fun _ => rfl) fun ξ ξ' η e => ?_⟩,
    fun {T'} hT' v => ?_⟩
  · show c₁.iso.symm (c₁.iso (Φ u (c₁.iso.symm (c₁.iso (c₁.product.tmul ξ η))))) = _
    rw [c₁.iso.symm_apply_apply, c₁.iso.symm_apply_apply]
    exact hΦ' u ξ ξ' η (ContinuousLinearMap.ext e)
  · exact DFunLike.congr_fun ((IsFlipOperator.natural B.isConformal
      (ℓ := ℓ₁) (r := r₁) ⟨Γ, u, hmid, hu, rfl⟩ hT' (DefectIsoOver.id D.net)
      (DefectIsoOver.id (O.comp E F).net) _
      (fun x => (vacuumMap_assoc_comm_upper _).trans
        (congrArg (fun z => (O.vacuum (O.comp D (O.comp E F))).sector.upper _ isUpper_standard z ∘L
          _) (θ.hom_symm_apply standard _)))
      (fun x => (vacuumMap_assoc_comm_upper _).trans
        (congrArg (fun z => (O.vacuum (O.comp D (O.comp E F))).sector.upper _ isUpper_standard z ∘L
          _) (θ.hom_symm_apply standard _))))) v

/-- **A flip fused on the left.** -/
theorem exists_flipExtension_left (G : GapShift) {T : (O.vacuum (O.comp E F)).sector.space →L[ℂ]
      (O.vacuum (O.comp E F)).sector.space}
    (hT : IsFlipOperator G (O.firstPartRep E F) (O.secondPartRep E F) T)
    (c₂ : O.VacuumPresentation D (O.comp E F)) :
    ∃ K, IsConnesFusionMap (NormalStarAlgHom.id (B.net.alg gluingInterval).alg)
        c₂.product c₂.iso c₂.product c₂.iso (ContinuousLinearMap.id ℂ _) T K ∧
      ∀ {T'}, IsFlipOperator G (O.firstPartRep (O.comp D E) F) (O.secondPartRep (O.comp D E) F)
          T' → ∀ v, SectorHom.toCLM (O.vacuumFunctor.map (O.compAssociator D E F).hom) (T' v) =
        K (SectorHom.toCLM (O.vacuumFunctor.map (O.compAssociator D E F).hom) v) := by
  obtain ⟨γ, u, hγ, hu, rfl⟩ := hT
  obtain ⟨hlo', hlo, hhi, hhi'⟩ := IsFlipOperator.gap_bounds G
  let H := (O.vacuum (O.comp E F)).sector
  let V := (O.vacuum (O.comp D (O.comp E F))).sector
  let θ := (O.exists_compAssociator D E F).choose
  have hθ : BicolouredNet.IsAssociator _ _ _ _ θ :=
    (O.exists_compAssociator D E F).choose_spec
  obtain ⟨Φ, hΦ, hΦ'⟩ := c₂.product.exists_rep_second γ hγ.1
    (commute_middleRep_gluingWhite hlo' hlo hhi hhi' hγ)
  let Γ : (C.net.alg G.gap).Elements →⋆ₐ[ℂ] (V.space →L[ℂ] V.space) :=
    c₂.iso.conjStarAlgEquiv.toStarAlgHom.comp Φ
  have hΓ : ∀ m w, γ m = H.upper _ BiInterval.isUpper_rightPart w →
      Γ m = V.upper _ isUpper_standard ((O.fusion D (O.comp E F)).right standard w) :=
    fun m w e => by
    have h := (⟨_, c₂.product⟩ : Sector.Gluing _ H).actsOnSecond_unique
      (fun ξ η => (hΦ' m ξ η).trans
        (congrArg (fun t : H.space →L[ℂ] H.space => c₂.product.tmul ξ (t η)) e))
      (c₂.isHorizontalFusionUnitary.halves.2.1 w)
    refine ContinuousLinearMap.ext fun v => ?_
    show c₂.iso (Φ m (c₂.iso.symm v)) = _
    refine (congrArg c₂.iso (DFunLike.congr_fun h (c₂.iso.symm v))).trans ?_
    exact (c₂.iso.apply_symm_apply _).trans (congrArg _ (c₂.iso.apply_symm_apply v))
  let ℓ₂ := (V.upper _ isUpper_standard).comp
    ((θ.hom standard).comp ((O.fusion (O.comp D E) F).left standard)).toStarAlgHom
  let r₂ := (V.upper _ isUpper_standard).comp
    ((θ.hom standard).comp ((O.fusion (O.comp D E) F).right standard)).toStarAlgHom
  have hmid : IsMiddleRep ℓ₂ r₂ Γ := by
    refine ⟨isNormalMap_conj hΦ c₂.iso, fun J j g hg y => ?_, fun J j g hg y => ?_⟩
    · obtain ⟨g', hg', e⟩ := exists_firstPartRep_black_eq (O := O) (D := E) (E := F) g
      refine (hΓ _ _ ((hγ.2.1 J j g hg y).trans (e y))).trans
        (congrArg (V.upper _ isUpper_standard) ?_)
      refine ((hθ standard).2.1 (E.net.black g' y)).symm.trans
        (congrArg (θ.hom standard) (congrArg ((O.fusion (O.comp D E) F).left standard) ?_))
      exact (O.fusion D E).right_black g g' hg' y
    · refine (hΓ _ _ ((hγ.2.2 J j g hg y).trans (secondPartRep_eq_upper _))).trans
        (congrArg (V.upper _ isUpper_standard) ?_)
      exact ((hθ standard).2.2 _).symm
  refine ⟨Γ u, ⟨_, isFusedOperator_of_linear (fun _ => rfl)
    (commute_middleRep_gluingWhite hlo' hlo hhi hhi' hγ u) fun ξ ξ' η e => ?_⟩,
    fun {T'} hT' v => ?_⟩
  · obtain rfl : ξ' = ξ := Subtype.ext (ContinuousLinearMap.ext e)
    show c₂.iso.symm (c₂.iso (Φ u (c₂.iso.symm (c₂.iso (c₂.product.tmul ξ' η))))) = _
    rw [c₂.iso.symm_apply_apply, c₂.iso.symm_apply_apply]
    exact hΦ' u ξ' η
  · exact DFunLike.congr_fun ((IsFlipOperator.natural C.isConformal
      hT' (ℓ' := ℓ₂) (r' := r₂) ⟨Γ, u, hmid, hu, rfl⟩ (DefectIsoOver.id (O.comp D E).net)
      (DefectIsoOver.id F.net) _
      (fun x => vacuumMap_assoc_comm_upper _)
      (fun x => vacuumMap_assoc_comm_upper _))) v

end FieldTheoryResults.ConformalNets

end
