/-
Conjugations transferred along intertwiners and tensor products.
-/
import Canon.Lemmas.ConformalNet.Intertwiners
import Canon.Lemmas.FieldTheoryResults.ConformalNets.InterchangeDuality
import Canon.Lemmas.FieldTheoryResults.ConformalNets.VacuumFusion.ConePositive
import Canon.Lemmas.FieldTheoryResults.ConformalNets.VacuumFusion.Reflection

/-!
# Conjugations and intertwiners of the gluing interval

A map between standard spaces is positive when it is completely positive from one natural cone to
the other. Conjugations of a tensor product move past `1 ⊗ ξ`. On a vacuum sector the conjugation
exchanges the two sides of the black gluing interval and the two left parts, and an operator
commuting with the upper left part and the black gluing interval commutes with `[-1, 5/3]`.

## Main definitions

* `FieldTheoryResults.ConformalNets.IsPositiveMap`: complete positivity between natural cones.
* `FieldTheoryResults.ConformalNets.conjugateMap`: a map between two conjugations.

## Main results

* `FieldTheoryResults.ConformalNets.conjugate_gluing`: intertwiners of the gluing arc conjugate to such.
* `FieldTheoryResults.ConformalNets.commute_blackEnd_of_parts`,
  `FieldTheoryResults.ConformalNets.commute_whiteEnd_of_parts`: the two ends from their parts.
-/

open Set VonNeumannAlgebra ConformalNet TomitaTakesaki
open HilbertTensor (map_tensorVector)
open scoped InnerProductSpace ComplexOrder

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

/-- `f` is completely positive from the natural cone of `h₁` to that of `h₂`. -/
def IsPositiveMap {H₁ H₂ : Type} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {M₁ : VonNeumannAlgebra H₁} {M₂ : VonNeumannAlgebra H₂} {t₁ : H₁} {t₂ : H₂}
    (h₁ : IsCyclicSeparating M₁ t₁) (h₂ : IsCyclicSeparating M₂ t₂) (f : H₁ →L[ℂ] H₂) : Prop :=
  ∀ {P : Type} [Fintype P] (y : P → H₁ →L[ℂ] H₁) (z : P → H₂ →L[ℂ] H₂),
    (∀ p, y p ∈ M₁) → (∀ p, z p ∈ M₂) →
      0 ≤ ∑ p, ∑ q, ⟪z p (h₂.subspace.J (z q t₂)), f (y p (h₁.subspace.J (y q t₁)))⟫_ℂ

/-- `f` between the conjugations of two standard subspaces. -/
def conjugateMap {H₁ H₂ : Type} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (W₁ : StandardSubspace H₁) (W₂ : StandardSubspace H₂) (f : H₁ →L[ℂ] H₂) : H₁ →L[ℂ] H₂ :=
  LinearMap.mkContinuous
    { toFun := fun v => W₂.J (f (W₁.J v))
      map_add' := fun u v => by rw [map_add, map_add, map_add]
      map_smul' := fun c v => by
        rw [StandardSubspace.J_smul, map_smul, StandardSubspace.J_smul, star_star]
        rfl }
    ‖f‖ fun v => by
      show ‖W₂.J (f (W₁.J v))‖ ≤ _
      rw [StandardSubspace.norm_J]
      exact (f.le_opNorm _).trans_eq (by rw [StandardSubspace.norm_J])

/-- The value of the conjugate. -/
@[simp] theorem conjugateMap_apply {H₁ H₂ : Type} [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    [CompleteSpace H₂] (W₁ : StandardSubspace H₁) (W₂ : StandardSubspace H₂) (f : H₁ →L[ℂ] H₂)
    (v : H₁) : conjugateMap W₁ W₂ f v = W₂.J (f (W₁.J v)) := rfl

/-- The conjugation of a tensor product past `1 ⊗ f`. -/
theorem J_map_one {X H₁ H₂ : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [CompleteSpace X] [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {A : VonNeumannAlgebra X} {M₁ : VonNeumannAlgebra H₁} {M₂ : VonNeumannAlgebra H₂} {ξ : X}
    {t₁ : H₁} {t₂ : H₂} (hξ : IsCyclicSeparating A ξ) (h₁ : IsCyclicSeparating M₁ t₁)
    (h₂ : IsCyclicSeparating M₂ t₂)
    (hΩ₁ : IsCyclicSeparating (spatialTensor A M₁) (tensorVector ξ t₁))
    (hΩ₂ : IsCyclicSeparating (spatialTensor A M₂) (tensorVector ξ t₂)) {f f' : H₁ →L[ℂ] H₂}
    (hf : ∀ y, f' (h₁.subspace.J y) = h₂.subspace.J (f y)) (u : HilbertTensor X H₁) :
    hΩ₂.subspace.J (HilbertTensor.map (1 : X →L[ℂ] X) f u) =
      HilbertTensor.map (1 : X →L[ℂ] X) f' (hΩ₁.subspace.J u) := by
  refine HilbertTensor.dense_span.induction (P := fun u =>
    hΩ₂.subspace.J (HilbertTensor.map (1 : X →L[ℂ] X) f u) =
      HilbertTensor.map (1 : X →L[ℂ] X) f' (hΩ₁.subspace.J u)) (fun z hz => ?_)
    (isClosed_eq (hΩ₂.subspace.J.continuous.comp (HilbertTensor.map _ f).continuous)
      ((HilbertTensor.map _ f').continuous.comp hΩ₁.subspace.J.continuous)) u
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨⟨x, y⟩, rfl⟩ := hz
    rw [map_tensorVector, J_tensorVector hξ h₂ hΩ₂, J_tensorVector hξ h₁ hΩ₁, map_tensorVector,
      one_apply_eq_self, one_apply_eq_self, hf]
  | zero => simp
  | add p q _ _ hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | smul c p _ hp =>
    rw [map_smul, StandardSubspace.J_smul, hp, StandardSubspace.J_smul, map_smul]

/-- A conjugation that carries generators into an algebra carries what they generate there. -/
theorem antiConj_mem_of_generated {L : Type} [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    [CompleteSpace L] {N : VonNeumannAlgebra L} {S : Set (L →L[ℂ] L)}
    (j : L ≃ₗᵢ⋆[ℂ] L) (hj : ∀ v, j (j v) = v) (h : ∀ s ∈ S, antiConj j s ∈ N)
    (h' : ∀ s ∈ S, antiConj j (star s) ∈ N) {b : L →L[ℂ] L} (hb : b ∈ generated S) :
    antiConj j b ∈ N := by
  rw [← commutant_commutant N, mem_commutant_iff]
  intro g hg
  have hswap : ∀ s, antiConj j s ∈ N → s * antiConj j g = antiConj j g * s := fun s hs => by
    refine ContinuousLinearMap.ext fun v => j.injective ?_
    have e := congrArg (fun A : L →L[ℂ] L => A (j v)) (mem_commutant_iff.1 hg _ hs)
    simp only [mul_apply_eq_comp, antiConj_apply, hj] at e ⊢
    exact e
  have hgS : antiConj j g ∈ (generated S).commutant :=
    mem_commutant_generated_iff.2 fun s hs => ⟨hswap s (h s hs), hswap _ (h' s hs)⟩
  refine ContinuousLinearMap.ext fun v => j.injective ?_
  have e := congrArg (fun A : L →L[ℂ] L => A (j v)) (mem_commutant_iff.1 hgS b hb)
  simp only [mul_apply_eq_comp, antiConj_apply, hj] at e ⊢
  exact e.symm

variable {A B : Net} {D : BicolouredNet A B} {H : Sector D D}

/-- **Intertwiners of the gluing arc conjugate to intertwiners.** If `f` intertwines the arc
`[1, 3]` with the black gluing interval, so does its conjugate by the reflection of the circle and
the conjugation of the sector. -/
theorem conjugate_gluing (hB : B.IsConformal) {V : B.CircleRep} {W₁ : StandardSubspace V.space}
    {W₂ : StandardSubspace H.space}
    (hW : ∀ y, W₂.conjOp (H.upper _ BiInterval.isUpper_standard y) =
      H.lower _ BiInterval.isLower_standard_reverse (D.map BiInterval.standard.flip (star y)))
    (hW₁ : ∀ {I J : Interval} (hI : I.hi - I.lo < 4) (hJ : J.hi - J.lo < 4), 0 ≤ I.lo →
      I.hi ≤ 2 → ∀ (k : ℤ) (r : Interval.Emb I J), (∀ t, (r t : ℝ) = 4 * k - t) →
        ∀ x, W₁.conjOp (V.act I hI x) = V.act J hJ (B.map r (star x)))
    {G : Interval} (hG : G.hi - G.lo < 4) (hG₀ : G.lo = 1) (hG₁ : G.hi = 3)
    (e : Interval.Emb G gluingBlack) (he : ∀ t, (e t : ℝ) = (2 * (t : ℝ) - 1) / 3)
    {f f' : V.space →L[ℂ] H.space} (hf' : ∀ u, f' (W₁.J u) = W₂.J (f u))
    (hf : ∀ x, H.black _ isBlack_gluingBlack (B.map e x) ∘L f = f ∘L V.act G hG x)
    (x : (B.alg G).Elements) :
    H.black _ isBlack_gluingBlack (B.map e x) ∘L f' = f' ∘L V.act G hG x := by
  let M : Interval := ⟨1, 2, by norm_num⟩
  let M' : Interval := ⟨2, 3, by norm_num⟩
  let P : Interval := ⟨1 / 3, 1, by norm_num⟩
  let P' : Interval := ⟨1, 5 / 3, by norm_num⟩
  have hM : M.hi - M.lo < 4 := by norm_num [M]
  have hM' : M'.hi - M'.lo < 4 := by norm_num [M']
  have hP : P.IsBlack := ⟨by norm_num [P], by norm_num [P]⟩
  have hP' : P'.IsBlack := ⟨by norm_num [P'], by norm_num [P']⟩
  have mG : G.lo ≤ M.lo ∧ M.hi ≤ G.hi := by norm_num [M, hG₀, hG₁]
  have mG' : G.lo ≤ M'.lo ∧ M'.hi ≤ G.hi := by norm_num [M', hG₀, hG₁]
  have pG : gluingBlack.lo ≤ P.lo ∧ P.hi ≤ gluingBlack.hi := by norm_num [P, gluingBlack]
  have pG' : gluingBlack.lo ≤ P'.lo ∧ P'.hi ≤ gluingBlack.hi := by norm_num [P', gluingBlack]
  let eM : Interval.Emb M P := Interval.affine M P
  let eM' : Interval.Emb M' P' := Interval.affine M' P'
  have heM : ∀ t, (eM t : ℝ) = (2 * (t : ℝ) - 1) / 3 := fun t => by
    rw [show (eM t : ℝ) = _ from Interval.coe_affine_apply M P t]
    norm_num [M, P]
    ring
  have heM' : ∀ t, (eM' t : ℝ) = (2 * (t : ℝ) - 1) / 3 := fun t => by
    rw [show (eM' t : ℝ) = _ from Interval.coe_affine_apply M' P' t]
    norm_num [M', P']
    ring
  let r : Interval.Emb M M' := Interval.Emb.reflect 4 (by norm_num [M, M']) (by norm_num [M, M'])
  let r' : Interval.Emb M' M := Interval.Emb.reflect 4 (by norm_num [M, M']) (by norm_num [M, M'])
  let ρ : Interval.Emb P P' := Interval.Emb.reflect 2 (by norm_num [P, P']) (by norm_num [P, P'])
  have hpos : ∀ z : (B.alg M).Elements, B.map e (B.map (Interval.Emb.incl mG.1 mG.2) z) =
      B.map (Interval.Emb.incl pG.1 pG.2) (B.map eM z) := fun z => by
    rw [← B.map_comp, ← B.map_comp]
    refine B.map_congr (fun t => ?_) z
    exact (he _).trans (heM t).symm
  have hpos' : ∀ z : (B.alg M').Elements, B.map e (B.map (Interval.Emb.incl mG'.1 mG'.2) z) =
      B.map (Interval.Emb.incl pG'.1 pG'.2) (B.map eM' z) := fun z => by
    rw [← B.map_comp, ← B.map_comp]
    refine B.map_congr (fun t => ?_) z
    exact (he _).trans (heM' t).symm
  have hhalf : ∀ z, H.black P hP (B.map eM z) ∘L f = f ∘L V.act M hM z := fun z => by
    rw [← V.act_incl hM hG (Interval.Emb.incl mG.1 mG.2) (fun _ => rfl) z, ← hf, hpos,
      H.black_incl hP isBlack_gluingBlack]
  have hhalf' : ∀ z, H.black P' hP' (B.map eM' z) ∘L f = f ∘L V.act M' hM' z := fun z => by
    rw [← V.act_incl hM' hG (Interval.Emb.incl mG'.1 mG'.2) (fun _ => rfl) z, ← hf, hpos',
      H.black_incl hP' isBlack_gluingBlack]
  -- the conjugations exchange the halves
  have hact : ∀ z, W₁.conjOp (V.act M hM z) = V.act M' hM' (B.map r (star z)) :=
    hW₁ hM hM' (by norm_num [M]) (by norm_num [M]) 1 r fun t => by
      show 4 - (t : ℝ) = _
      norm_num
  have hblack : ∀ z, W₂.conjOp (H.black P hP (B.map eM z)) =
      H.black P' hP' (B.map eM' (B.map r (star z))) := fun z => by
    rw [conjOp_black hW hP hP' le_rfl le_rfl ρ (fun _ => rfl), ← B.map_star eM, ← B.map_comp,
      ← B.map_comp]
    refine congrArg (H.black P' hP') (B.map_congr (fun t => ?_) _)
    show 2 - (eM t : ℝ) = eM' (r t)
    rw [heM, heM']
    show _ = (2 * (4 - (t : ℝ)) - 1) / 3
    ring
  have hconj : ∀ (a : V.space →L[ℂ] V.space) (c : H.space →L[ℂ] H.space),
      c ∘L f = f ∘L a → W₂.conjOp c ∘L f' = f' ∘L W₁.conjOp a := fun a c h =>
    ContinuousLinearMap.ext fun w => by
      obtain ⟨u, rfl⟩ : ∃ u, W₁.J u = w := ⟨W₁.J w, W₁.J_J w⟩
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        StandardSubspace.conjOp_apply, StandardSubspace.conjOp_apply, hf',
        StandardSubspace.J_J, StandardSubspace.J_J, hf']
      exact congrArg W₂.J (DFunLike.congr_fun h u)
  have hf₂ : ∀ z, H.black P' hP' (B.map eM' z) ∘L f' = f' ∘L V.act M' hM' z := fun z => by
    obtain ⟨z, rfl⟩ : ∃ y, B.map r (star y) = z := ⟨star (B.map r' z), by
      rw [star_star, ← B.map_comp, B.map_congr (g := Interval.Emb.id M') (fun t => by
        show 4 - (4 - (t : ℝ)) = t
        ring), B.map_id]⟩
    rw [← hblack, ← hact]
    exact hconj _ _ (hhalf z)
  have hf₁ : ∀ z, H.black P hP (B.map eM z) ∘L f' = f' ∘L V.act M hM z := fun z => by
    have h := hconj _ _ (hhalf' (B.map r (star z)))
    rwa [← hblack, ← hact, StandardSubspace.conjOp_conjOp, StandardSubspace.conjOp_conjOp] at h
  have hep : e.IsPreserving := fun a b hab => Subtype.mk_lt_mk.2 <| by
    show (e a : ℝ) < e b
    rw [he, he]
    have : (a : ℝ) < b := hab
    linarith
  refine (Sector.comp_eq_of_generated (M := B.alg G) (π := V.act G hG)
    (π' := (H.black _ isBlack_gluingBlack).comp (B.mapHom e hep)) (V.act_normal G hG)
    (IsNormalMap.comp (H.black_normal _ _) (B.normalMapHom e hep))
    (B.map_star (Interval.Emb.incl mG.1 mG.2)) (B.map_star (Interval.Emb.incl mG'.1 mG'.2))
    (hB.strongAdditivity _ _ ?_) f' (fun z => ?_) (fun z => ?_) x).symm
  · rw [Interval.Emb.range_incl, Interval.Emb.range_incl]
    show Icc M.lo M.hi ∪ Icc M'.lo M'.hi = Icc G.lo G.hi
    rw [hG₀, hG₁]
    exact Icc_union_Icc_eq_Icc (by norm_num [M]) (by norm_num [M'])
  · rw [V.act_incl hM hG _ (fun _ => rfl)]
    show _ = H.black _ _ (B.map e _) ∘L _
    rw [hpos, H.black_incl hP isBlack_gluingBlack]
    exact (hf₁ z).symm
  · rw [V.act_incl hM' hG _ (fun _ => rfl)]
    show _ = H.black _ _ (B.map e _) ∘L _
    rw [hpos', H.black_incl hP' isBlack_gluingBlack]
    exact (hf₂ z).symm

/-- What commutes with the upper left part and the black gluing interval commutes with
`[-1, 5/3]`. -/
theorem commute_blackEnd_of_parts (hD : D.IsDefect)
    (hI : (toBlackEnd BiInterval.standard).IsUpper) {T : H.space →L[ℂ] H.space}
    (h₁ : ∀ x, T * H.upper _ BiInterval.isUpper_leftPart x =
      H.upper _ BiInterval.isUpper_leftPart x * T)
    (h₂ : ∀ x, T * H.black _ isBlack_gluingBlack x = H.black _ isBlack_gluingBlack x * T)
    (z : (D.alg (toBlackEnd BiInterval.standard)).Elements) : Commute T (H.upper _ hI z) := by
  have hL₁ : (toBlackEnd BiInterval.standard).lo ≤ BiInterval.standard.leftPart.lo :=
    le_refl (-1 : ℝ)
  have hL₂ : BiInterval.standard.leftPart.hi ≤ (toBlackEnd BiInterval.standard).hi := by
    show (1 / 3 : ℝ) ≤ 5 / 3
    norm_num
  have hB₂ : gluingBlack.hi ≤ (toBlackEnd BiInterval.standard).hi := le_refl (5 / 3 : ℝ)
  let j : BiInterval.Emb BiInterval.standard.leftPart (toBlackEnd BiInterval.standard) :=
    BiInterval.Emb.incl hL₁ hL₂
  let l : BiInterval.BlackEmb gluingBlack (toBlackEnd BiInterval.standard) :=
    BiInterval.BlackEmb.incl isBlack_gluingBlack.1 hB₂
  refine IsNormalMap.comp_eq_comp_of_generators
    ((hD.additivity_black j l ?_).2 (subset_generated _)) (H.upper _ hI) (H.upper _ hI)
    (H.upper_normal _ _) (H.upper_normal _ _) T ?_ z
  · rw [show j.toEmb.range = Icc (-1 : ℝ) (1 / 3) from Subtype.range_coe,
      show l.toEmb.range = Icc (1 / 3 : ℝ) (5 / 3) from Subtype.range_coe]
    exact Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)
  · rintro _ (⟨w, rfl⟩ | ⟨a, rfl⟩)
    · refine ⟨D.map j w, rfl, ?_, ?_⟩
      · rw [H.upper_incl BiInterval.isUpper_leftPart hI]
        exact h₁ w
      · rw [← (D.map_oriented j).map_star, H.upper_incl BiInterval.isUpper_leftPart hI]
        exact h₁ (star w)
    · refine ⟨D.black l a, rfl, ?_, ?_⟩
      · rw [H.upper_black isBlack_gluingBlack hI]
        exact h₂ a
      · rw [← (D.black_oriented l).map_star, H.upper_black isBlack_gluingBlack hI]
        exact h₂ (star a)

/-- What commutes with the upper right part and the white gluing interval commutes with
`[-5/3, 1]`. -/
theorem commute_whiteEnd_of_parts (hD : D.IsDefect)
    (hI : (toWhiteEnd BiInterval.standard).IsUpper) {T : H.space →L[ℂ] H.space}
    (h₁ : ∀ x, T * H.upper _ BiInterval.isUpper_rightPart x =
      H.upper _ BiInterval.isUpper_rightPart x * T)
    (h₂ : ∀ x, T * H.white _ isWhite_gluingWhite x = H.white _ isWhite_gluingWhite x * T)
    (z : (D.alg (toWhiteEnd BiInterval.standard)).Elements) : Commute T (H.upper _ hI z) := by
  have hL₁ : (toWhiteEnd BiInterval.standard).lo ≤ BiInterval.standard.rightPart.lo := by
    show -(5 / 3) ≤ -(1 / 3 : ℝ)
    norm_num
  have hL₂ : BiInterval.standard.rightPart.hi ≤ (toWhiteEnd BiInterval.standard).hi :=
    le_refl (1 : ℝ)
  have hW₁ : (toWhiteEnd BiInterval.standard).lo ≤ gluingWhite.lo := by
    show -(5 / 3 : ℝ) ≤ -5 / 3
    norm_num
  let j : BiInterval.Emb BiInterval.standard.rightPart (toWhiteEnd BiInterval.standard) :=
    BiInterval.Emb.incl hL₁ hL₂
  let l : BiInterval.WhiteEmb gluingWhite (toWhiteEnd BiInterval.standard) :=
    BiInterval.WhiteEmb.incl hW₁ isWhite_gluingWhite.2
  refine IsNormalMap.comp_eq_comp_of_generators
    ((hD.additivity_white j l ?_).2 (subset_generated _)) (H.upper _ hI) (H.upper _ hI)
    (H.upper_normal _ _) (H.upper_normal _ _) T ?_ z
  · rw [show j.toEmb.range = Icc (-(1 / 3) : ℝ) 1 from Subtype.range_coe,
      show l.toEmb.range = Icc (-5 / 3 : ℝ) (-1 / 3) from Subtype.range_coe, union_comm]
    show _ = Icc (-(5 / 3) : ℝ) 1
    norm_num
  · rintro _ (⟨w, rfl⟩ | ⟨a, rfl⟩)
    · refine ⟨D.map j w, rfl, ?_, ?_⟩
      · rw [H.upper_incl BiInterval.isUpper_rightPart hI]
        exact h₁ w
      · rw [← (D.map_oriented j).map_star, H.upper_incl BiInterval.isUpper_rightPart hI]
        exact h₁ (star w)
    · refine ⟨D.white l a, rfl, ?_, ?_⟩
      · rw [H.upper_white isWhite_gluingWhite hI]
        exact h₂ a
      · rw [← (D.white_oriented l).map_star, H.upper_white isWhite_gluingWhite hI]
        exact h₂ (star a)

end FieldTheoryResults.ConformalNets
