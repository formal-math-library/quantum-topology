/-
Modular conjugations of vacuum representations and sectors as reflections.
-/
import Canon.Lemmas.ConformalNet.Coercions
import Canon.Lemmas.ConformalNet.Dual.CircleCovariance
import Canon.Lemmas.ConformalNet.Dual.CircleMoves
import Canon.Lemmas.FieldTheoryResults.ConformalNets.InterchangeDuality
import Canon.Lemmas.VonNeumann.SpatialTensor.StandardForm
import Canon.FieldTheoryResults.ConformalNets.Composition

/-!
# Modular conjugations that act as reflections

A standard form carried to another space by a unitary has its conjugation there as the modular
conjugation of a cyclic separating vector. For the arc `[0, 2]` of the vacuum circle this
conjugation reflects about the ends of the arc, and for a vacuum sector it exchanges the two
halves, the left and the right parts and the black intervals with their mirror images.

## Main results

* `FieldTheoryResults.ConformalNets.exists_cyclicSeparating_of_standard`: the conjugation carried over.
* `FieldTheoryResults.ConformalNets.exists_cyclicSeparating_arc`: the reflection of the circle.
* `FieldTheoryResults.ConformalNets.exists_cyclicSeparating_vacuum`: the conjugation of a vacuum sector.
-/

open Set VonNeumannAlgebra ConformalNet TomitaTakesaki TopologicalSpace
open scoped InnerProductSpace ComplexOrder

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

variable {H L : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [SeparableSpace H] [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]

/-- **The conjugation of a standard form carried over by a unitary.** -/
theorem exists_cyclicSeparating_of_standard {M : VonNeumannAlgebra H} (S : StandardForm M)
    (U : S.space ≃ₗᵢ[ℂ] L) {N : VonNeumannAlgebra L}
    (hN : ∀ x, ∃ z ∈ N, ∀ v, U (S.rep x v) = z (U v))
    (hN' : ∀ z ∈ N, ∃ x, ∀ v, U (S.rep x v) = z (U v)) :
    ∃ (ζ : L) (hζ : IsCyclicSeparating N ζ), (∀ v, hζ.subspace.J (U v) = U (S.J v)) ∧
      ∀ v, v ∈ S.cone ↔ U v ∈ hζ.naturalCone := by
  obtain ⟨ξ, hξc, hξ⟩ := S.exists_isCyclicSeparating
  have hback : ∀ b ∈ N.commutant,
      ((U.symm.toContinuousLinearEquiv : L →L[ℂ] S.space) ∘L b ∘L
        (U.toContinuousLinearEquiv : S.space →L[ℂ] L)) ∈ S.algebra.commutant := fun b hb => by
    refine mem_commutant_iff.2 fun g hg => ?_
    obtain ⟨x, rfl⟩ := IsNormalMap.mem_range.1 hg
    obtain ⟨z, hz, hzU⟩ := hN x
    refine ContinuousLinearMap.ext fun v => U.injective ?_
    show U (S.rep x (U.symm (b (U v)))) = U (U.symm (b (U (S.rep x v))))
    rw [hzU, hzU, U.apply_symm_apply, U.apply_symm_apply]
    exact DFunLike.congr_fun (mem_commutant_iff.1 hb z hz) _
  have hsep : ∀ z ∈ N, z (U ξ) = 0 → z = 0 := fun z hz h => by
    obtain ⟨x, hx⟩ := hN' z hz
    have h0 : S.rep x = 0 := hξ.eq_zero (S.rep_mem_algebra x)
      (U.injective (by rw [hx, h, map_zero]))
    refine ContinuousLinearMap.ext fun v => ?_
    rw [← U.apply_symm_apply v, ← hx, h0, zero_apply, map_zero, zero_apply]
  have hsep' : ∀ b ∈ N.commutant, b (U ξ) = 0 → b = 0 := fun b hb h => by
    have hξ' : IsCyclicSeparating S.algebra.commutant ξ :=
      ⟨hξ.dense_commutant, by rw [commutant_commutant]; exact hξ.dense⟩
    have h0 := hξ'.eq_zero (hback b hb) (by
      show U.symm (b (U ξ)) = 0
      rw [h, map_zero])
    refine ContinuousLinearMap.ext fun v => ?_
    have h1 := congrArg U (DFunLike.congr_fun h0 (U.symm v))
    simpa using h1
  have hζ := IsCyclicSeparating.of_separating (dense_apply_of_commutant_separating N hsep') hsep
  let j : L ≃ₗᵢ⋆[ℂ] L := (U.symm.trans S.J).trans U
  have hj : ∀ v, j v = U (S.J (U.symm v)) := fun _ => rfl
  have hjj : ∀ v, j (j v) = v := fun v => by
    rw [hj, hj, U.symm_apply_apply, S.J_J, U.apply_symm_apply]
  have hJ : ∀ v, hζ.subspace.J (U v) = U (S.J v) := fun v => by
    rw [← hζ.J_eq_of_positive j hjj (by rw [hj, U.symm_apply_apply, S.J_of_mem_cone ξ hξc])
      (fun a ha => ?_) (fun b hb => ?_) (fun a ha has => ?_) (U v), hj, U.symm_apply_apply]
    · obtain ⟨x, hx⟩ := hN' a ha
      refine mem_commutant_iff.2 fun g hg => ContinuousLinearMap.ext fun w => ?_
      obtain ⟨y, hy⟩ := hN' g hg
      obtain ⟨u, rfl⟩ := U.surjective w
      simp only [mul_apply_eq_comp, antiConj_apply, hj, U.symm_apply_apply, ← hx, ← hy]
      refine congrArg U ?_
      have h := DFunLike.congr_fun (mem_commutant_iff.1
        (S.antiConj_mem_commutant (S.rep_mem_algebra x)) _ (S.rep_mem_algebra y)) u
      simpa only [mul_apply_eq_comp, antiConj_apply] using h
    · obtain ⟨x, hx⟩ := IsNormalMap.mem_range.1 (S.antiConj_mem (hback b hb))
      obtain ⟨z, hz, hzU⟩ := hN x
      convert hz using 1
      refine ContinuousLinearMap.ext fun w => ?_
      obtain ⟨u, rfl⟩ := U.surjective w
      rw [← hzU, hx]
      simp [antiConj_apply, hj]
    · obtain ⟨x, hx⟩ := hN' a ha
      rw [inner_isSelfAdjoint has, hj, ← hx ξ, U.symm_apply_apply]
      obtain ⟨z, -, hzU⟩ := hN x
      rw [← hx, U.inner_map_map]
      have h := S.mul_right_mem_cone x ξ hξc
      rw [S.right_apply, star_star, S.J_of_mem_cone ξ hξc] at h
      have hξ' := hξc
      rw [S.cone_eq] at hξ'
      exact hξ' _ h
  have hC : U.symm ⁻¹' S.cone = hζ.naturalCone := by
    refine hζ.naturalCone_eq_of_selfDual (Set.ext fun v => ?_) fun a ha => ?_
    · show U.symm v ∈ S.cone ↔ ∀ w, U.symm w ∈ S.cone → 0 ≤ ⟪v, w⟫_ℂ
      conv_lhs => rw [S.cone_eq]
      refine ⟨fun h w hw => ?_, fun h w hw => ?_⟩
      · rw [← U.symm.inner_map_map]
        exact h _ hw
      · rw [← U.inner_map_map, U.apply_symm_apply]
        exact h _ (by rwa [U.symm_apply_apply])
    · obtain ⟨x, hx⟩ := hN' a ha
      show U.symm (a (hζ.subspace.J (a (U ξ)))) ∈ S.cone
      rw [← hx, hJ, ← hx, U.symm_apply_apply]
      have h := S.mul_right_mem_cone x ξ hξc
      rwa [S.right_apply, star_star, S.J_of_mem_cone ξ hξc] at h
  refine ⟨U ξ, hζ, hJ, fun v => ?_⟩
  rw [← hC, Set.mem_preimage, U.symm_apply_apply]

/-- **The conjugation of the arc `[0, 2]` reflects about its ends.** -/
theorem exists_cyclicSeparating_arc {B : Net} {V : B.CircleRep} (hB : B.IsConformal)
    (hV : V.IsVacuum) {U₂ : Interval} (hU : U₂.hi - U₂.lo < 4) (h₀ : U₂.lo = 0)
    (h₂ : U₂.hi = 2) :
    ∃ (η : V.space) (hη : IsCyclicSeparating (V.algebra U₂ hU) η),
      ∀ {I K : Interval} (hI : I.hi - I.lo < 4) (hK : K.hi - K.lo < 4), 0 ≤ I.lo → I.hi ≤ 2 →
        ∀ (k : ℤ) (r : Interval.Emb I K), (∀ t, (r t : ℝ) = 4 * k - t) →
          ∀ x, hη.subspace.conjOp (V.act I hI x) = V.act K hK (B.map r (star x)) := by
  obtain ⟨S, U, hl, hr⟩ := hV.exists_unitary_reflected hB (Φ := fun t => t + 1)
    ⟨contDiff_id.add contDiff_const, fun t => by simp, fun t => by ring⟩
  have := hB.separable upperHalf
  let f : Interval.Emb upperHalf U₂ := Interval.Emb.shift 1
    (by norm_num [upperHalf, h₀]) (by norm_num [upperHalf, h₂])
  have hfr : f.range = U₂.carrier := by
    refine Subset.antisymm (by rintro _ ⟨x, rfl⟩; exact (f x).2) fun y hy => ?_
    obtain ⟨h₁, h₃⟩ := hy
    exact ⟨⟨y - 1, ⟨show -1 ≤ y - 1 by linarith, show y - 1 ≤ 1 by linarith⟩⟩,
      sub_add_cancel y 1⟩
  obtain ⟨η, hη, hJ, -⟩ := exists_cyclicSeparating_of_standard S U (N := V.algebra U₂ hU)
    (fun x => ⟨_, V.act_mem_algebra U₂ hU _, hl hU f (fun _ => rfl) x⟩) fun z hz => by
      obtain ⟨y, rfl⟩ := IsNormalMap.mem_range.1 hz
      obtain ⟨x, rfl⟩ := hB.map_surjective_of_range f (Interval.Emb.isPreserving_shift _ _ _) hfr y
      exact ⟨x, hl hU f (fun _ => rfl) x⟩
  refine ⟨η, hη, fun {I K} hI hK hI₀ hI₂ k r hr' x => ContinuousLinearMap.ext fun w => ?_⟩
  obtain ⟨v, rfl⟩ := U.surjective w
  let g : Interval.Emb I upperHalf := Interval.Emb.shift (-1)
    (by show (-1 : ℝ) ≤ _; linarith) (by show _ ≤ (1 : ℝ); linarith)
  let P : Interval := ⟨2, 4, by norm_num⟩
  have hP : P.hi - P.lo < 4 := by norm_num [P]
  let f' : Interval.Emb upperHalf P := Interval.Emb.reflect 3
    (by norm_num [upperHalf, P]) (by norm_num [upperHalf, P])
  have hI' : V.act I hI x (U (S.J v)) = U (S.rep (B.map g x) (S.J v)) := by
    rw [hl hU f (fun _ => rfl), ← B.map_comp]
    refine congrArg (fun a : V.space →L[ℂ] V.space => a (U (S.J v)))
      (V.act_incl hI hU (f.comp g) (fun t => ?_) x).symm
    show (t : ℝ) + -1 + 1 = t
    ring
  rw [StandardSubspace.conjOp_apply, hJ, hI', hJ,
    show S.rep (B.map g x) = S.rep (star (B.map g (star x))) by rw [B.map_star, star_star],
    ← S.right_apply, hr hP f' (fun t => by show (3 : ℝ) - t = 2 - t + 1; ring), ← B.map_comp]
  -- both sides are the action of the exact mirror image
  let I' : Interval := ⟨4 - I.hi, 4 - I.lo, by linarith [I.lt]⟩
  have hI'' : I'.hi - I'.lo < 4 := by show 4 - I.lo - (4 - I.hi) < 4; linarith
  let r₀ : Interval.Emb I I' := Interval.Emb.reflect 4 le_rfl le_rfl
  let i : Interval.Emb I' P := Interval.Emb.incl (I := I') (J := P)
    (show (2 : ℝ) ≤ 4 - I.hi by linarith) (show 4 - I.lo ≤ (4 : ℝ) by linarith)
  rw [B.map_congr (f := f'.comp g) (g := i.comp r₀) (fun t => by
    show (3 : ℝ) - ((t : ℝ) + -1) = 4 - t
    ring), B.map_comp, V.act_incl hI'' hP i (fun _ => rfl)]
  let s : Interval.Emb I' K := Interval.Emb.shift (4 * ((k : ℝ) - 1))
    (by
      have h := (r ⟨I.hi, I.hi_mem⟩).2.1
      rw [hr'] at h
      show K.lo ≤ 4 - I.hi + _
      linarith)
    (by
      have h := (r ⟨I.lo, I.lo_mem⟩).2.2
      rw [hr'] at h
      show 4 - I.lo + _ ≤ K.hi
      linarith)
  rw [B.map_congr (f := r) (g := s.comp r₀) (fun t => by
    rw [hr']
    show _ = 4 - (t : ℝ) + 4 * ((k : ℝ) - 1)
    ring), B.map_comp, V.act_translate_int hI'' hK (k - 1) s (fun t => by
    show (t : ℝ) + 4 * ((k : ℝ) - 1) = _
    push_cast
    ring)]

variable {A B : Net} {D : BicolouredNet A B}

/-- **The conjugation of a vacuum sector** exchanges the two halves, their left and right parts,
and the black intervals with their mirror images. -/
theorem exists_cyclicSeparating_vacuum {K : Sector D D}
    {S : StandardForm (D.alg BiInterval.standard).alg}
    [SeparableSpace (D.alg BiInterval.standard).space]
    (U : S.space ≃ₗᵢ[ℂ] K.space) (hU : IsBimoduleUnitary S.toBimodule K.toBimodule U) :
    ∃ (ζ : K.space) (hζ : IsCyclicSeparating (IsNormalMap.range
        (K.upper _ BiInterval.isUpper_standard) (K.upper_normal _ BiInterval.isUpper_standard)) ζ),
      (∀ v, hζ.subspace.J (U v) = U (S.J v)) ∧
      (∀ v, v ∈ S.cone ↔ U v ∈ hζ.naturalCone) ∧
      (∀ y, hζ.subspace.conjOp (K.upper _ BiInterval.isUpper_standard y) =
        K.lower _ BiInterval.isLower_standard_reverse
          (D.map BiInterval.standard.flip (star y))) := by
  obtain ⟨ζ, hζ, hJ, hC⟩ := exists_cyclicSeparating_of_standard S U
    (fun x => ⟨_, IsNormalMap.mem_range.2 ⟨x, rfl⟩, hU.1 x⟩) fun z hz => by
      obtain ⟨x, rfl⟩ := IsNormalMap.mem_range.1 hz
      exact ⟨x, hU.1 x⟩
  refine ⟨ζ, hζ, hJ, hC, fun y => ContinuousLinearMap.ext fun w => ?_⟩
  obtain ⟨v, rfl⟩ := U.surjective w
  refine Eq.trans ?_ (hU.2 (star y) v)
  refine (StandardSubspace.conjOp_apply _ _ _).trans ?_
  refine (congrArg (fun u => hζ.subspace.J (K.toBimodule.left y u)) (hJ v)).trans ?_
  refine (congrArg hζ.subspace.J (hU.1 y (S.J v)).symm).trans ((hJ _).trans ?_)
  refine congrArg U ?_
  show S.J (S.rep y (S.J v)) = (S.right (star y)).unop v
  rw [S.right_apply, star_star]

variable {K : Sector D D} {W : StandardSubspace K.space}
  (hW : ∀ y, W.conjOp (K.upper _ BiInterval.isUpper_standard y) =
    K.lower _ BiInterval.isLower_standard_reverse (D.map BiInterval.standard.flip (star y)))

include hW

/-- The conjugation carries parts of the upper half to parts of the lower half. -/
theorem conjOp_upper {I J : BiInterval} (hI : I.IsUpper) (hJ : J.IsLower)
    (hI₁ : BiInterval.standard.lo ≤ I.lo) (hI₂ : I.hi ≤ BiInterval.standard.hi)
    (hJ₁ : BiInterval.standard.reverse.lo ≤ J.lo) (hJ₂ : J.hi ≤ BiInterval.standard.reverse.hi)
    (f : BiInterval.Emb I J) (hf : ∀ t, (f.toEmb t : ℝ) = t) (z : (D.alg I).Elements) :
    W.conjOp (K.upper I hI z) = K.lower J hJ (D.map f (star z)) := by
  rw [← K.upper_incl hI BiInterval.isUpper_standard hI₁ hI₂,
    ← K.lower_incl hJ BiInterval.isLower_standard_reverse hJ₁ hJ₂, hW,
    ← (D.map_oriented _).map_star, ← D.map_comp, ← D.map_comp,
    show BiInterval.standard.flip.comp (BiInterval.Emb.incl hI₁ hI₂) =
      (BiInterval.Emb.incl hJ₁ hJ₂).comp f from
        BiInterval.Emb.ext (funext fun t => Subtype.ext (hf t).symm)]

/-- The conjugation reflects the black intervals about `1`. -/
theorem conjOp_black {J J' : Interval} (hJ : J.IsBlack) (hJ' : J'.IsBlack) (h₁ : J.hi ≤ 1)
    (h₂ : 1 ≤ J'.lo) (r : Interval.Emb J J') (hr : ∀ t, (r t : ℝ) = 2 - t)
    (x : (B.alg J).Elements) :
    W.conjOp (K.black J hJ x) = K.black J' hJ' (B.map r (star x)) := by
  have hJ'' : 2 - J'.lo ≤ BiInterval.standard.reverse.hi := by
    show 2 - J'.lo ≤ (1 : ℝ)
    linarith
  rw [← K.upper_black hJ BiInterval.isUpper_standard h₁,
    ← K.lower_black hJ' BiInterval.isLower_standard_reverse hJ'', hW,
    ← (D.black_oriented _).map_star, ← D.map_black, ← D.black_comp]
  refine congrArg (fun f => K.lower _ _ (D.black f (star x))) (BiInterval.BlackEmb.ext
    (funext fun t => Subtype.ext ?_))
  show (t : ℝ) = 2 - (r t : ℝ)
  rw [hr, sub_sub_cancel]

/-- The conjugation reflects the white intervals about `-1`. -/
theorem conjOp_white {J J' : Interval} (hJ : J.IsWhite) (hJ' : J'.IsWhite) (h₁ : -1 ≤ J.lo)
    (h₂ : J'.hi ≤ -1) (r : Interval.Emb J J') (hr : ∀ t, (r t : ℝ) = -2 - t)
    (x : (A.alg J).Elements) :
    W.conjOp (K.white J hJ x) = K.white J' hJ' (A.map r (star x)) := by
  have hJ'' : BiInterval.standard.reverse.lo ≤ -2 - J'.hi := by
    show (-1 : ℝ) ≤ -2 - J'.hi
    linarith
  rw [← K.upper_white hJ BiInterval.isUpper_standard h₁,
    ← K.lower_white hJ' BiInterval.isLower_standard_reverse hJ'', hW,
    ← (D.white_oriented _).map_star, ← D.map_white, ← D.white_comp]
  refine congrArg (fun f => K.lower _ _ (D.white f (star x))) (BiInterval.WhiteEmb.ext
    (funext fun t => Subtype.ext ?_))
  show (t : ℝ) = -2 - (r t : ℝ)
  rw [hr, sub_sub_cancel]

end FieldTheoryResults.ConformalNets
