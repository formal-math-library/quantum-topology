/-
Resolutions of horizontal and of vertical fusions of sectors.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.HorizontalRealisation
import Canon.Lemmas.FieldTheoryResults.ConformalNets.InterchangeResolution
import Canon.Lemmas.FieldTheoryResults.ConformalNets.VerticalComposition
import Canon.Lemmas.FieldTheoryResults.ConformalNets.VerticalExistence

/-!
# Resolutions of fusions of sectors

Maps of the two factors that commute with the gluing interval have a fused map, and fused maps
compose and have fused adjoints. So resolutions of the two factors of a horizontal fusion resolve
it, and the entries of the lower actions are fused from those of the factors. A resolution of the
second factor of a vertical fusion into a vacuum sector resolves it into the first factor, with
the same entries of the lower action.

## Main results

* `FieldTheoryResults.ConformalNets.exists_resolution_horizontal`: horizontal fusions.
* `FieldTheoryResults.ConformalNets.exists_resolution_vertical`: vertical fusions.
-/

open VonNeumannAlgebra VonNeumannAlgebra.StandardForm ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

open BiInterval

section Pair

universe u

variable {H₁ H₂ H₃ K₁ K₂ K₃ : Type u}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
  [NormedAddCommGroup H₃] [InnerProductSpace ℂ H₃] [CompleteSpace H₃]
  [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
  [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]
  [NormedAddCommGroup K₃] [InnerProductSpace ℂ K₃] [CompleteSpace K₃]
  {M : VonNeumannAlgebra H₁} {M' : VonNeumannAlgebra H₂} {M'' : VonNeumannAlgebra H₃}
  {N : VonNeumannAlgebra K₁} {P : VonNeumannAlgebra K₂} {P' : VonNeumannAlgebra K₃}
  {S : StandardForm N}
  {X : Bimodule M N} {X' : Bimodule M' N} {X'' : Bimodule M'' N}
  {Y : Bimodule N P} {Y' : Bimodule N P'}

/-- Two equal vectors of the first factor give equal tensors. -/
theorem tmul_congr (R : RelativeTensorProduct S X Y) {ξ ξ' : S.boundedVectors X} {η η' : Y.space}
    (h : (ξ.1 : S.space →L[ℂ] X.space) = ξ'.1) (h' : η = η') : R.tmul ξ η = R.tmul ξ' η' := by
  obtain rfl : ξ = ξ' := Subtype.ext h
  rw [h']

/-- The adjoint of a map that commutes with two left actions commutes with them too. -/
theorem adjoint_comp_left {b : Y.space →L[ℂ] Y'.space}
    (hb : ∀ n, b ∘L Y.left n = Y'.left n ∘L b) (n : N.toStarSubalgebra) :
    b.adjoint ∘L Y'.left n = Y.left n ∘L b.adjoint := by
  have h := congrArg ContinuousLinearMap.adjoint (hb (star n))
  simp only [ContinuousLinearMap.adjoint_comp, adjoint_left, star_star] at h
  exact h.symm

/-- Maps that commute with the right actions compose. -/
theorem comp_comp_right {a : X.space →L[ℂ] X'.space} {a' : X'.space →L[ℂ] X''.space}
    (ha : ∀ y, a ∘L (X.right y).unop = (X'.right y).unop ∘L a)
    (ha' : ∀ y, a' ∘L (X'.right y).unop = (X''.right y).unop ∘L a') (y : N.toStarSubalgebra) :
    (a' ∘L a) ∘L (X.right y).unop = (X''.right y).unop ∘L (a' ∘L a) :=
  ContinuousLinearMap.ext fun v => (congrArg a' (DFunLike.congr_fun (ha y) v)).trans
    (DFunLike.congr_fun (ha' y) (a v))

end Pair

variable {A B C : Net} {D₁ E₁ D₁' E₁' D₁'' E₁'' : BicolouredNet A B}
  {D₂ E₂ D₂' E₂' D₂'' E₂'' : BicolouredNet B C}
  {H : Sector D₁ E₁} {K : Sector D₂ E₂} {H' : Sector D₁' E₁'} {K' : Sector D₂' E₂'}
  {H'' : Sector D₁'' E₁''} {K'' : Sector D₂'' E₂''}
  {S : StandardForm (B.alg gluingInterval).alg}
  {R : RelativeTensorProduct S H.firstBimodule K.secondBimodule}
  {R' : RelativeTensorProduct S H'.firstBimodule K'.secondBimodule}
  {R'' : RelativeTensorProduct S H''.firstBimodule K''.secondBimodule}

/-- A map of sectors commutes with the gluing interval seen from the first sector. -/
def CommutesFirst (H : Sector D₁ E₁) (H' : Sector D₁' E₁') (a : H.space →L[ℂ] H'.space) : Prop :=
  ∀ y, a ∘L (H.firstBimodule.right y).unop = (H'.firstBimodule.right y).unop ∘L a

/-- A map of sectors commutes with the gluing interval seen from the second sector. -/
def CommutesSecond (K : Sector D₂ E₂) (K' : Sector D₂' E₂') (b : K.space →L[ℂ] K'.space) : Prop :=
  ∀ n, b ∘L K.secondBimodule.left n = K'.secondBimodule.left n ∘L b

/-- Commuting maps compose. -/
theorem CommutesFirst.comp {a : H.space →L[ℂ] H'.space} {a' : H'.space →L[ℂ] H''.space}
    (ha' : CommutesFirst H' H'' a') (ha : CommutesFirst H H' a) :
    CommutesFirst H H'' (a' ∘L a) :=
  comp_comp_right (X := H.firstBimodule) (X' := H'.firstBimodule) (X'' := H''.firstBimodule) ha ha'

/-- The adjoint of a commuting map commutes. -/
theorem CommutesFirst.adjoint {a : H.space →L[ℂ] H'.space} (ha : CommutesFirst H H' a) :
    CommutesFirst H' H a.adjoint :=
  VonNeumannAlgebra.adjoint_comp_right (X := H.firstBimodule) (X' := H'.firstBimodule) ha

/-- The adjoint of a commuting map of second sectors commutes. -/
theorem CommutesSecond.adjoint {b : K.space →L[ℂ] K'.space} (hb : CommutesSecond K K' b) :
    CommutesSecond K' K b.adjoint :=
  adjoint_comp_left (Y := K.secondBimodule) (Y' := K'.secondBimodule) hb

/-- `T` is the fused map `a ⊠ b`. -/
def IsFusedPair (R : RelativeTensorProduct S H.firstBimodule K.secondBimodule)
    (R' : RelativeTensorProduct S H'.firstBimodule K'.secondBimodule)
    (a : H.space →L[ℂ] H'.space) (b : K.space →L[ℂ] K'.space)
    (T : R.toBimodule.space →L[ℂ] R'.toBimodule.space) : Prop :=
  ∀ (ξ : S.boundedVectors H.firstBimodule) (ξ' : S.boundedVectors H'.firstBimodule) (η : K.space),
    (ξ'.1 : S.space →L[ℂ] H'.space) = a ∘L (ξ.1 : S.space →L[ℂ] H.space) →
      T (R.tmul ξ η) = R'.tmul ξ' (b η)

/-- An operator `a ⊠ 1` is a fused map. -/
theorem isFusedPair_of_actsOnFirst {a : H.space →L[ℂ] H.space}
    {T : R.toBimodule.space →L[ℂ] R.toBimodule.space}
    (h : (⟨S, R⟩ : Sector.Gluing H K).ActsOnFirst a T) : IsFusedPair R R a 1 T :=
  fun ξ ξ' η e => h ξ ξ' η e

/-- An operator `1 ⊠ b` is a fused map. -/
theorem isFusedPair_of_actsOnSecond {b : K.space →L[ℂ] K.space}
    {T : R.toBimodule.space →L[ℂ] R.toBimodule.space}
    (h : (⟨S, R⟩ : Sector.Gluing H K).ActsOnSecond b T) : IsFusedPair R R 1 b T :=
  fun ξ _ η e => (h ξ η).trans (tmul_congr R (e.trans (ContinuousLinearMap.id_comp _)).symm rfl)

/-- The identity is a fused map. -/
theorem isFusedPair_one : IsFusedPair R R 1 1 1 :=
  fun _ _ _ e => tmul_congr R (e.trans (ContinuousLinearMap.id_comp _)).symm rfl

/-- A fused map of a commuting pair is unique. -/
theorem IsFusedPair.unique {a : H.space →L[ℂ] H'.space} {b : K.space →L[ℂ] K'.space}
    {T T' : R.toBimodule.space →L[ℂ] R'.toBimodule.space} (ha : CommutesFirst H H' a)
    (h : IsFusedPair R R' a b T) (h' : IsFusedPair R R' a b T') : T = T' :=
  R.ext_tmul fun ξ η =>
    (h ξ (S.boundedVectorsComp (X := H.firstBimodule) (X' := H'.firstBimodule) a ha ξ) η rfl).trans
      (h' ξ _ η rfl).symm

/-- Fused maps compose. -/
theorem IsFusedPair.comp {a : H.space →L[ℂ] H'.space} {b : K.space →L[ℂ] K'.space}
    {T : R.toBimodule.space →L[ℂ] R'.toBimodule.space} {a' : H'.space →L[ℂ] H''.space}
    {b' : K'.space →L[ℂ] K''.space} {T' : R'.toBimodule.space →L[ℂ] R''.toBimodule.space}
    (h' : IsFusedPair R' R'' a' b' T') (ha : CommutesFirst H H' a) (h : IsFusedPair R R' a b T) :
    IsFusedPair R R'' (a' ∘L a) (b' ∘L b) (T' ∘L T) := fun ξ ξ' η e => by
  let ξ₁ := S.boundedVectorsComp (X := H.firstBimodule) (X' := H'.firstBimodule) a ha ξ
  exact (congrArg T' (h ξ ξ₁ η rfl)).trans
    (h' ξ₁ ξ' (b η) (e.trans (ContinuousLinearMap.comp_assoc _ _ _)))

/-- The adjoint of a fused map is the fused map of the adjoints. -/
theorem IsFusedPair.adjoint {a : H.space →L[ℂ] H'.space} {b : K.space →L[ℂ] K'.space}
    {T : R.toBimodule.space →L[ℂ] R'.toBimodule.space} (h : IsFusedPair R R' a b T)
    (ha : CommutesFirst H H' a) (hb : CommutesSecond K K' b) :
    IsFusedPair R' R a.adjoint b.adjoint T.adjoint := by
  let R₁ := VonNeumannAlgebra.ConnesFusion.fusion S H'.firstBimodule K.secondBimodule
  have hT : T = R₁.mapSecond R' b hb ∘L R.mapFirst R₁ a ha :=
    h.unique ha fun ξ ξ' η e => ((congrArg (R₁.mapSecond R' b hb)
      (R.mapFirst_tmul R₁ a ha ξ η)).trans (R₁.mapSecond_tmul R' b hb _ η)).trans
        (tmul_congr R' e.symm rfl)
  intro ξ ξ' η e
  rw [hT, ContinuousLinearMap.adjoint_comp]
  refine (congrArg (R.mapFirst R₁ a ha).adjoint ((DFunLike.congr_fun
    (adjoint_mapSecond_map R₁ R' b hb hb.adjoint) (R'.tmul ξ η)).trans
      (R'.mapSecond_tmul R₁ _ hb.adjoint ξ η))).trans ?_
  exact ((DFunLike.congr_fun (R.adjoint_mapFirst R₁ a ha) _).trans
    (R₁.mapFirst_tmul R _ _ ξ _)).trans (tmul_congr R e.symm rfl)

/-- **Resolutions of the two factors resolve the fusion**, fused. -/
theorem exists_resolution_fused {ι ι' : Type} {T : ι → (H.space →L[ℂ] H'.space)}
    {T' : ι' → (K.space →L[ℂ] K'.space)} (hT : IsResolution T) (hT' : IsResolution T')
    (ha : ∀ i, CommutesFirst H H' (T i)) (hb : ∀ j, CommutesSecond K K' (T' j)) :
    ∃ m : ι × ι' → (R.toBimodule.space →L[ℂ] R'.toBimodule.space),
      IsResolution m ∧ ∀ p, IsFusedPair R R' (T p.1) (T' p.2) (m p) := by
  let R₁ := VonNeumannAlgebra.ConnesFusion.fusion S H'.firstBimodule K.secondBimodule
  have h₁ := IsResolution.mapFirst (X := H.firstBimodule) (X₀ := H'.firstBimodule) hT ha R R₁
  have h₂ := IsResolution.mapSecond (Y := K.secondBimodule) (Y₀ := K'.secondBimodule) hT' hb R₁ R'
  exact ⟨_, h₁.comp h₂, fun p ξ ξ' η e =>
    ((congrArg (R₁.mapSecond R' _ (hb p.2)) (R.mapFirst_tmul R₁ _ (ha p.1) ξ η)).trans
      (R₁.mapSecond_tmul R' _ (hb p.2) _ η)).trans (tmul_congr R' e.symm rfl)⟩

/-- A resolution read through unitaries is one. -/
theorem IsResolution.conj {ι X X' Z Z' : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [CompleteSpace X] [NormedAddCommGroup X'] [InnerProductSpace ℂ X'] [CompleteSpace X']
    [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [CompleteSpace Z] [NormedAddCommGroup Z']
    [InnerProductSpace ℂ Z'] [CompleteSpace Z'] {T : ι → (X →L[ℂ] Z)} (hT : IsResolution T)
    (U : X' ≃ₗᵢ[ℂ] X) (V : Z ≃ₗᵢ[ℂ] Z') :
    IsResolution fun i => (V.toContinuousLinearEquiv : Z →L[ℂ] Z') ∘L T i ∘L
      (U.toContinuousLinearEquiv : X' →L[ℂ] X) :=
  IsResolution.of_hasSum fun v => by
    rw [← U.norm_map v]
    exact (hT.hasSum_norm_sq (U v)).congr_fun fun i =>
      congrArg (fun r : ℝ => r ^ 2) (V.norm_map (T i (U v)))

/-- The adjoint of a map read through unitaries. -/
theorem adjoint_conj {X X' Z Z' : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [CompleteSpace X] [NormedAddCommGroup X'] [InnerProductSpace ℂ X'] [CompleteSpace X']
    [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [CompleteSpace Z] [NormedAddCommGroup Z']
    [InnerProductSpace ℂ Z'] [CompleteSpace Z'] (T : X →L[ℂ] Z) (U : X' ≃ₗᵢ[ℂ] X)
    (V : Z ≃ₗᵢ[ℂ] Z') (w : Z') :
    ((V.toContinuousLinearEquiv : Z →L[ℂ] Z') ∘L T ∘L
      (U.toContinuousLinearEquiv : X' →L[ℂ] X)).adjoint w = U.symm (T.adjoint (V.symm w)) := by
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    LinearIsometryEquiv.adjoint_eq_symm, LinearIsometryEquiv.adjoint_eq_symm]
  rfl

/-- One composed with a map is that map. -/
theorem one_comp_eq {X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] (f : X →L[ℂ] Y) :
    (1 : Y →L[ℂ] Y) ∘L f = f :=
  ContinuousLinearMap.id_comp f

/-- A map composed with one is that map. -/
theorem comp_one_eq {X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] (f : X →L[ℂ] Y) :
    f ∘L (1 : X →L[ℂ] X) = f :=
  ContinuousLinearMap.comp_id f

section Horizontal

variable {F₁ F₂ F₂' : BicolouredNet A C} {L : Sector F₁ F₂} {L' : Sector F₁ F₂'}

/-- **A horizontal fusion is resolved by resolutions of its factors.** When entries of the two
factors are lower actions, those of the fusion are lower actions of the product of their
images. -/
theorem exists_resolution_horizontal {H : Sector D₁ E₁} {H' : Sector D₁ E₁'} {K : Sector D₂ E₂}
    {K' : Sector D₂ E₂'} {φ : BicolouredNet.Fusion D₁ D₂ F₁}
    {ψ : BicolouredNet.Fusion E₁ E₂ F₂} {ψ' : BicolouredNet.Fusion E₁' E₂' F₂'}
    (S : StandardForm (B.alg gluingInterval).alg) (hL : Sector.IsHorizontalFusion φ ψ H K L)
    (hL' : Sector.IsHorizontalFusion φ ψ' H' K' L') {ι ι' : Type}
    {T : ι → (H'.space →L[ℂ] H.space)} {T' : ι' → (K'.space →L[ℂ] K.space)}
    (hT : IsResolution T) (hT' : IsResolution T') (ha : ∀ i, CommutesFirst H' H (T i))
    (hb : ∀ j, CommutesSecond K' K (T' j))
    (hau : ∀ i x, T i ∘L H'.upper _ isUpper_leftPart x = H.upper _ isUpper_leftPart x ∘L T i)
    (hbu : ∀ j y, T' j ∘L K'.upper _ isUpper_rightPart y =
      K.upper _ isUpper_rightPart y ∘L T' j) :
    ∃ M : ι × ι' → (L'.space →L[ℂ] L.space), IsResolution M ∧
      (∀ p z, M p ∘L L'.upper _ isUpper_standard z = L.upper _ isUpper_standard z ∘L M p) ∧
      ∀ p q : ι × ι', ∀ x y,
        (T p.1 ∘L (T q.1).adjoint = H.lower _ isLower_leftPart x →
          T' p.2 ∘L (T' q.2).adjoint = K.lower _ isLower_rightPart y →
            M p ∘L (M q).adjoint =
              L.lower _ isLower_standard_reverse (ψ.left _ x * ψ.right _ y)) ∧
        (∀ a, T p.1 ∘L H'.lower _ isLower_leftPart a ∘L (T q.1).adjoint =
            H.lower _ isLower_leftPart x →
          T' p.2 ∘L (T' q.2).adjoint = K.lower _ isLower_rightPart y →
            M p ∘L L'.lower _ isLower_standard_reverse (ψ'.left _ a) ∘L (M q).adjoint =
              L.lower _ isLower_standard_reverse (ψ.left _ x * ψ.right _ y)) ∧
        ∀ b, T p.1 ∘L (T q.1).adjoint = H.lower _ isLower_leftPart x →
          T' p.2 ∘L K'.lower _ isLower_rightPart b ∘L (T' q.2).adjoint =
            K.lower _ isLower_rightPart y →
            M p ∘L L'.lower _ isLower_standard_reverse (ψ'.right _ b) ∘L (M q).adjoint =
              L.lower _ isLower_standard_reverse (ψ.left _ x * ψ.right _ y) := by
  let R := VonNeumannAlgebra.ConnesFusion.fusion S H.firstBimodule K.secondBimodule
  let R' := VonNeumannAlgebra.ConnesFusion.fusion S H'.firstBimodule K'.secondBimodule
  obtain ⟨U, hU⟩ := exists_isRealisedBy hL ⟨S, R⟩
  obtain ⟨U', hU'⟩ := exists_isRealisedBy hL' ⟨S, R'⟩
  let U₀ : R.toBimodule.space ≃ₗᵢ[ℂ] L.space := U
  let U₀' : R'.toBimodule.space ≃ₗᵢ[ℂ] L'.space := U'
  obtain ⟨m, hm, hmp⟩ := exists_resolution_fused (R := R') (R' := R) hT hT' ha hb
  let M : ι × ι' → (L'.space →L[ℂ] L.space) := fun p =>
    (U₀.toContinuousLinearEquiv : R.toBimodule.space →L[ℂ] L.space) ∘L m p ∘L
      (U₀'.symm.toContinuousLinearEquiv : L'.space →L[ℂ] R'.toBimodule.space)
  have hcu : ∀ x, CommutesFirst H' H' (H'.upper _ isUpper_leftPart x) := fun x y =>
    (H'.firstBimodule.left_right_comm x y)
  have hcl : ∀ a, CommutesFirst H' H' (H'.lower _ isLower_leftPart a) := fun a y =>
    lower_leftPart_comp_right H' a y
  have hone : CommutesFirst H' H' 1 := fun _ =>
    (one_comp_eq _).trans (comp_one_eq _).symm
  -- reading an operator of the sectors on the fusions
  have read : ∀ p (o' : L'.space →L[ℂ] L'.space) (o : L.space →L[ℂ] L.space),
      m p ∘L U₀'.symm.conjStarAlgEquiv o' = U₀.symm.conjStarAlgEquiv o ∘L m p →
        M p ∘L o' = o ∘L M p := fun p o' o h => ContinuousLinearMap.ext fun v => by
    have h' := congrArg U₀ (DFunLike.congr_fun h (U₀'.symm v))
    simpa [M, LinearIsometryEquiv.conjStarAlgEquiv_apply] using h'
  refine ⟨M, hm.conj U₀'.symm U₀, fun p z => ?_, fun p q x y => ?_⟩
  · refine Sector.comp_eq_of_generated (M := F₁.alg standard)
      (f₁ := φ.left standard)
      (f₂ := φ.right standard)
      (L'.upper_normal _ isUpper_standard) (L.upper_normal _ isUpper_standard)
      (fun x => map_star (φ.left standard).toStarAlgHom x)
      (fun y => map_star (φ.right standard).toStarAlgHom y)
      (φ.generate standard) (M p) (fun x => ?_) (fun y => ?_) z
    · refine read p _ _ ?_
      have h₁ := (hmp p).comp (hcu x) (isFusedPair_of_actsOnFirst (hU'.1 x))
      have h₂ := (isFusedPair_of_actsOnFirst (hU.1 x)).comp (ha p.1) (hmp p)
      rw [(comp_one_eq _), hau] at h₁
      rw [(one_comp_eq _)] at h₂
      exact h₁.unique ((CommutesFirst.comp (fun y => H.firstBimodule.left_right_comm x y) (ha _)))
        h₂
    · refine read p _ _ ?_
      have h₁ := (hmp p).comp hone (isFusedPair_of_actsOnSecond (hU'.2.1 y))
      have h₂ := (isFusedPair_of_actsOnSecond (hU.2.1 y)).comp (ha p.1) (hmp p)
      rw [(comp_one_eq _), hbu] at h₁
      rw [(one_comp_eq _)] at h₂
      exact h₁.unique (ha _) h₂
  · have hprod : IsFusedPair R R (H.lower _ isLower_leftPart x) (K.lower _ isLower_rightPart y)
        (U₀.symm.conjStarAlgEquiv
          (L.lower _ isLower_standard_reverse (ψ.left _ x * ψ.right _ y))) := by
      have h := (isFusedPair_of_actsOnFirst (hU.2.2.1 x)).comp
        (a := (1 : H.space →L[ℂ] H.space))
        (fun _ => (one_comp_eq _).trans (comp_one_eq _).symm)
        (isFusedPair_of_actsOnSecond (hU.2.2.2 y))
      rw [(comp_one_eq _), (one_comp_eq _)] at h
      rw [map_mul, map_mul]
      exact h
    have hcx : CommutesFirst H H (H.lower _ isLower_leftPart x) := lower_leftPart_comp_right H x
    have hadj := (hmp q).adjoint (ha q.1) (hb q.2)
    have key : ∀ (o' : L'.space →L[ℂ] L'.space) (a : H'.space →L[ℂ] H'.space)
        (b : K'.space →L[ℂ] K'.space), CommutesFirst H' H' a →
        IsFusedPair R' R' a b (U₀'.symm.conjStarAlgEquiv o') →
        T p.1 ∘L a ∘L (T q.1).adjoint = H.lower _ isLower_leftPart x →
        T' p.2 ∘L b ∘L (T' q.2).adjoint = K.lower _ isLower_rightPart y →
          M p ∘L o' ∘L (M q).adjoint =
            L.lower _ isLower_standard_reverse (ψ.left _ x * ψ.right _ y) := by
      intro o' a b hca ho hx hy
      have h := (hmp p).comp (hca.comp (ha q.1).adjoint)
        (ho.comp (ha q.1).adjoint hadj)
      rw [hx, hy] at h
      have e := h.unique hcx hprod
      refine ContinuousLinearMap.ext fun v => ?_
      have e' := congrArg U₀ (DFunLike.congr_fun e (U₀.symm v))
      refine (congrArg (fun w => M p (o' w)) (adjoint_conj (m q) U₀'.symm U₀ v)).trans ?_
      simpa [M, LinearIsometryEquiv.conjStarAlgEquiv_apply] using e'
    refine ⟨fun hx hy => ?_, fun a hx hy => ?_, fun b hx hy => ?_⟩
    · have h := key 1 1 1 hone (by rw [map_one]; exact isFusedPair_one)
        ((congrArg (T p.1 ∘L ·) (one_comp_eq _)).trans hx)
        ((congrArg (T' p.2 ∘L ·) (one_comp_eq _)).trans hy)
      exact (congrArg (M p ∘L ·) (one_comp_eq _)).symm.trans h
    · exact key _ _ 1 (hcl a) (isFusedPair_of_actsOnFirst (hU'.2.2.1 a)) hx
        ((congrArg (T' p.2 ∘L ·) (one_comp_eq _)).trans hy)
    · exact key _ 1 _ hone (isFusedPair_of_actsOnSecond (hU'.2.2.2 b))
        ((congrArg (T p.1 ∘L ·) (one_comp_eq _)).trans hx) hy

end Horizontal

/-- **A vertical fusion is resolved by a resolution of its second factor into a vacuum sector.**
Where entries of the lower action of the second factor are lower actions of the vacuum sector,
those of the fusion are the same lower actions of the first factor. -/
theorem exists_resolution_vertical {D E F : BicolouredNet A B} {H : Sector D E} {K : Sector E F}
    {L : Sector D F} (hL : H.IsVerticalFusion K L) {H₀ : Sector E E} (hH₀ : H₀.IsVacuum)
    {ι : Type} {T : ι → (K.space →L[ℂ] H₀.space)} (hT : IsResolution T)
    (hu : ∀ i x, T i ∘L K.upper _ isUpper_standard x = H₀.upper _ isUpper_standard x ∘L T i) :
    ∃ W : ι → (L.space →L[ℂ] H.space), IsResolution W ∧
      (∀ i x, W i ∘L L.upper _ isUpper_standard x = H.upper _ isUpper_standard x ∘L W i) ∧
      (∀ i z z', T i ∘L K.lower _ isLower_standard_reverse z =
          H₀.lower _ isLower_standard_reverse z' ∘L T i →
        W i ∘L L.lower _ isLower_standard_reverse z =
          H.lower _ isLower_standard_reverse z' ∘L W i) ∧
      ∀ i j z z', T i ∘L K.lower _ isLower_standard_reverse z ∘L (T j).adjoint =
          H₀.lower _ isLower_standard_reverse z' →
        W i ∘L L.lower _ isLower_standard_reverse z ∘L (W j).adjoint =
          H.lower _ isLower_standard_reverse z' := by
  obtain ⟨S, hS⟩ := hH₀
  obtain ⟨u, hul, hur⟩ := hS
  obtain ⟨r, hr⟩ := exists_realisation_of_isVerticalFusion hL S
  obtain ⟨Ur, hUr⟩ := exists_unitary_of_iso r.iso hr
  let u' : S.toBimodule.space ≃ₗᵢ[ℂ] H₀.space := u
  let Ur' : r.product.toBimodule.space ≃ₗᵢ[ℂ] L.space := Ur
  let Ts : ι → (K.toBimodule.space →L[ℂ] S.toBimodule.space) := fun i =>
    (u'.symm.toContinuousLinearEquiv : H₀.space →L[ℂ] S.toBimodule.space) ∘L T i
  have hTs : IsResolution Ts := IsResolution.of_hasSum fun v =>
    (hT.hasSum_norm_sq v).congr_fun fun i =>
      congrArg (fun t : ℝ => t ^ 2) (u'.symm.norm_map (T i v))
  have hl : ∀ i n, Ts i ∘L K.toBimodule.left n = S.toBimodule.left n ∘L Ts i := fun i n =>
    ContinuousLinearMap.ext fun v => u'.injective (by
      show u' (u'.symm (T i (K.upper _ isUpper_standard n v))) =
        u' (S.toBimodule.left n (u'.symm (T i v)))
      exact (u'.apply_symm_apply _).trans ((DFunLike.congr_fun (hu i n) v).trans
        ((congrArg (H₀.upper _ isUpper_standard n) (u'.apply_symm_apply (T i v)).symm).trans
          (hul n (u'.symm (T i v))).symm)))
  obtain ⟨W, hW, hWl, hWr, hWg⟩ := exists_gram_first_factor r.product hTs hl
  have hback : ∀ (G : BicolouredNet A B) (z : (G.alg standard.reverse).Elements),
      G.map standard.flip (G.map (BicolouredNet.flipBack standard) z) = z := fun G z =>
    (G.map_comp _ _ z).symm.trans (G.map_id _ z)
  -- an action of the lower half is the right action of its image in the upper half
  have hright : ∀ {D E : BicolouredNet A B} (M : Sector D E) z,
      (M.toBimodule.right (E.map (BicolouredNet.flipBack standard) z)).unop =
        M.lower _ isLower_standard_reverse z := fun {D E} M z =>
    congrArg (M.lower _ isLower_standard_reverse) (hback E z)
  let W' : ι → (L.space →L[ℂ] H.space) := fun i =>
    W i ∘L (Ur'.symm.toContinuousLinearEquiv : L.space →L[ℂ] r.product.toBimodule.space)
  have hUrl : ∀ x v, Ur'.symm (L.upper _ isUpper_standard x v) =
      r.product.toBimodule.left x (Ur'.symm v) := fun x v => Ur'.injective (by
    rw [Ur'.apply_symm_apply]
    refine Eq.trans ?_ ((hUr _).trans (DFunLike.congr_fun (r.iso.hom.comp_left x)
      (Ur'.symm v))).symm
    exact congrArg (L.upper _ isUpper_standard x)
      ((Ur'.apply_symm_apply v).symm.trans (hUr _)))
  have hUrr : ∀ z v, Ur'.symm (L.lower _ isLower_standard_reverse z v) =
      (r.product.toBimodule.right (F.map (BicolouredNet.flipBack standard) z)).unop
        (Ur'.symm v) := fun z v => Ur'.injective (by
    rw [Ur'.apply_symm_apply, ← hright L z]
    refine Eq.trans ?_ ((hUr _).trans (DFunLike.congr_fun (r.iso.hom.comp_right _)
      (Ur'.symm v))).symm
    exact congrArg (L.toBimodule.right _).unop
      ((Ur'.apply_symm_apply v).symm.trans (hUr _)))
  -- reading an operator of `H₀` on the standard form
  have hS₀ : ∀ z v, u' ((S.toBimodule.right (E.map (BicolouredNet.flipBack standard) z)).unop v) =
      H₀.lower _ isLower_standard_reverse z (u' v) := fun z v =>
    (hur _ v).trans (DFunLike.congr_fun (hright H₀ z) (u' v))
  refine ⟨W', IsResolution.of_hasSum fun v => ?_, fun i x => ?_, fun i z z' h => ?_,
    fun i j z z' h => ?_⟩
  · rw [← Ur'.symm.norm_map v]
    exact hW.hasSum_norm_sq (Ur'.symm v)
  · exact ContinuousLinearMap.ext fun v => (congrArg (W i) (hUrl x v)).trans
      (DFunLike.congr_fun (hWl i x) (Ur'.symm v))
  · have h' : Ts i ∘L (K.toBimodule.right (F.map (BicolouredNet.flipBack standard) z)).unop =
        (S.toBimodule.right (E.map (BicolouredNet.flipBack standard) z')).unop ∘L Ts i :=
      ContinuousLinearMap.ext fun v => u'.injective (by
        refine ((u'.apply_symm_apply _).trans ((congrArg (T i) (DFunLike.congr_fun
          (hright K z) v)).trans ((DFunLike.congr_fun h v).trans ?_)))
        exact (congrArg (H₀.lower _ isLower_standard_reverse z')
          (u'.apply_symm_apply (T i v)).symm).trans (hS₀ z' (u'.symm (T i v))).symm)
    exact ContinuousLinearMap.ext fun v => (congrArg (W i) (hUrr z v)).trans
      ((DFunLike.congr_fun (hWr i _ _ h') (Ur'.symm v)).trans
        (DFunLike.congr_fun (hright H z') _))
  · have hadj : ∀ w, (Ts j).adjoint w = (T j).adjoint (u' w) := fun w =>
      ext_inner_right ℂ fun v => (ContinuousLinearMap.adjoint_inner_left (Ts j) v w).trans
        (((u'.inner_map_map w (u'.symm (T j v))).symm.trans
          (congrArg (fun x => inner ℂ (u' w) x) (u'.apply_symm_apply (T j v)))).trans
            (ContinuousLinearMap.adjoint_inner_left (T j) v (u' w)).symm)
    have h' : Ts i ∘L (K.toBimodule.right (F.map (BicolouredNet.flipBack standard) z)).unop ∘L
        (Ts j).adjoint = (S.toBimodule.right (E.map (BicolouredNet.flipBack standard) z')).unop :=
      ContinuousLinearMap.ext fun v => u'.injective (by
        refine (u'.apply_symm_apply _).trans ((congrArg (T i) ((congrArg _ (hadj v)).trans
          (DFunLike.congr_fun (hright K z) _))).trans ((DFunLike.congr_fun h (u' v)).trans
            (hS₀ z' v).symm)))
    have hW'adj : ∀ w, (W' j).adjoint w = Ur' ((W j).adjoint w) := fun w =>
      ext_inner_right ℂ fun v => (ContinuousLinearMap.adjoint_inner_left (W' j) v w).trans
        ((ContinuousLinearMap.adjoint_inner_left (W j) (Ur'.symm v) w).symm.trans
          ((Ur'.inner_map_map ((W j).adjoint w) (Ur'.symm v)).symm.trans
            (congrArg (fun x => inner ℂ (Ur' ((W j).adjoint w)) x) (Ur'.apply_symm_apply v))))
    refine ContinuousLinearMap.ext fun v => ?_
    show W i (Ur'.symm (L.lower _ isLower_standard_reverse z ((W' j).adjoint v))) = _
    rw [hW'adj, hUrr, Ur'.symm_apply_apply]
    exact (DFunLike.congr_fun (hWg i j _ _ h') v).trans (DFunLike.congr_fun (hright H z') v)

end FieldTheoryResults.ConformalNets
