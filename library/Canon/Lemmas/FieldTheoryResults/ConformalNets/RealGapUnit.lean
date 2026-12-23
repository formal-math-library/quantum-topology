/-
Gap units that carry the reflection of the middle to the modular conjugation of the vacuum.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.RealGapUnit.Boost
import Canon.Lemmas.FieldTheoryResults.ConformalNets.RealGapUnit.Collapse
import Canon.Lemmas.FieldTheoryResults.ConformalNets.RealGapUnit.QuarterTurn

/-!
# The real gap unit

The quarter turn, made real, followed by the canonical unitary of a symmetric squeeze is a gap
unit with the same collapse above and below. It carries the reflection of the gluing interval to
the modular conjugation of the vacuum, and with the mirrored squeeze it is a right gap unit in
which the positive cone of the vacuum has the same preimage.

## Main definitions

* `FieldTheoryResults.ConformalNets.IsRealGapUnit`: the quarter turn followed by a squeeze.

## Main results

* `FieldTheoryResults.ConformalNets.IsRealGapUnit.natural`: these units are natural.
* `FieldTheoryResults.ConformalNets.IsRealGapUnit.exists_reflection`: they carry the reflection to the modular
  conjugation.
-/

open Set VonNeumannAlgebra ConformalNet ConformalNet.BiInterval
open scoped ContDiff

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

variable {A B : Net} {g : ℝ → ℝ} {l : List ((ℝ → ℝ) × (ℝ → ℝ))}

/-- A diffeomorphism of the circle that commutes with the mirror `t ↦ 2 - t` and preserves the
upper half. -/
def IsSqueeze (g : ℝ → ℝ) : Prop :=
  IsCircleDiffeo g ∧ (∀ t, g (2 - t) = 2 - g t) ∧ g 1 = 1 ∧ g (-1) = -1

/-- The squeeze mirrored about `0`. -/
theorem IsSqueeze.mirrored (hg : IsSqueeze g) : IsSqueeze fun u => -g (-u) := by
  obtain ⟨hg, hs, h₁, h₂⟩ := hg
  refine ⟨⟨(hg.contDiff.comp contDiff_neg).neg, fun t => ?_, fun t => ?_⟩, fun t => ?_, ?_, ?_⟩
  · rw [deriv.fun_neg, deriv_comp_neg, neg_neg]
    exact hg.deriv_pos _
  · have e := hg.map_add_four (-(t + 4))
    rw [show -(t + 4) + 4 = -t by ring] at e
    show -g (-(t + 4)) = -g (-t) + 4
    linarith
  · have e := hs (-t)
    have e' := hg.map_add_four (t - 2)
    rw [show t - 2 + 4 = 2 - -t by ring, e] at e'
    show -g (-(2 - t)) = 2 - -g (-t)
    rw [show -(2 - t) = t - 2 by ring]
    linarith
  · show -g (-1) = 1
    rw [h₂, neg_neg]
  · show -g (- -1) = -1
    rw [neg_neg, h₁]

/-- `U` is the unit of the squeeze `g`: the affine identification of the standard forms, the
quarter turn `l` made real, and the canonical unitary of `g`, read in `X` by `u`. -/
def IsRealGapUnit (l : List ((ℝ → ℝ) × (ℝ → ℝ))) (g : ℝ → ℝ)
    (M : StandardForm (A.alg gluingInterval).alg) (S : StandardForm (A.alg upperHalf).alg)
    {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] (u : S.space ≃ₗᵢ[ℂ] X)
    (U : M.space ≃ₗᵢ[ℂ] X) : Prop :=
  ∃ (C : Net.CircleRep A) (R : S.space ≃ₗᵢ[ℂ] C.space)
    (V : unitary (C.space →L[ℂ] C.space))
    (σ : NormalStarAlgHom (A.alg gluingInterval).alg (A.alg upperHalf).alg)
    (Z : M.space ≃ₗᵢ[ℂ] S.space) (f : Interval.Emb upperHalf upperHalf)
    (τ : NormalStarAlgHom (A.alg upperHalf).alg (A.alg upperHalf).alg)
    (G : S.space ≃ₗᵢ[ℂ] S.space),
    IsVacuumCircle C S R ∧ IsQuarterTurn C R l V ∧
      (∀ y, σ y = A.map (Interval.affine gluingInterval upperHalf) y) ∧
      IsCanonicalUnitary M S σ Z ∧ (∀ t, (f t : ℝ) = g t) ∧ (∀ y, τ y = A.map f y) ∧
      Function.Bijective τ.toStarAlgHom ∧ IsCanonicalUnitary S S τ G ∧
      ∀ v, U v = u (G (R.symm ((V : C.space →L[ℂ] C.space) (R (Z v)))))

variable {X X' : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [NormedAddCommGroup X']
  [InnerProductSpace ℂ X'] {M : StandardForm (A.alg gluingInterval).alg}
  {S : StandardForm (A.alg upperHalf).alg} {u : S.space ≃ₗᵢ[ℂ] X} {U : M.space ≃ₗᵢ[ℂ] X}

/-- **These units exist.** -/
theorem exists_isRealGapUnit (hA : A.IsConformal) (hfin : A.IsFinite) (h : IsCircleWord l)
    (hl : ∀ t, wordFun l t = t - 1) (hg : IsSqueeze g)
    (M : StandardForm (A.alg gluingInterval).alg) (u : S.space ≃ₗᵢ[ℂ] X) :
    ∃ U, IsRealGapUnit l g M S u U := by
  obtain ⟨C, R, hR⟩ := exists_isVacuumCircle hA S
  obtain ⟨V, hV⟩ := exists_isQuarterTurn hA hfin hR h hl
  obtain ⟨σ, hσ, hσ'⟩ := exists_gluingHom A
  obtain ⟨Z, hZ⟩ := exists_isCanonicalUnitary M S σ hσ
  obtain ⟨hg, -, h₁, h₂⟩ := hg
  obtain ⟨Ψ, hΨ, hl₁, hr₁⟩ := hg.exists_inverse
  let f : Interval.Emb upperHalf upperHalf := Interval.Emb.ofFun g hg.contDiff
    (fun t _ => (hg.deriv_pos t).ne') fun t ht => ⟨(show (-1 : ℝ) = _ from h₂.symm).le.trans
      (hg.strictMono.monotone ht.1), (hg.strictMono.monotone ht.2).trans_eq h₁⟩
  let f' : Interval.Emb upperHalf upperHalf := Interval.Emb.ofFun Ψ hΨ.contDiff
    (fun t _ => (hΨ.deriv_pos t).ne') fun t ht => by
      obtain ⟨a, b⟩ := ht
      refine ⟨?_, ?_⟩
      · have e := hΨ.strictMono.monotone a
        rwa [show upperHalf.lo = g (-1) from h₂.symm, hl₁] at e
      · have e := hΨ.strictMono.monotone b
        rwa [show upperHalf.hi = g 1 from h₁.symm, hl₁] at e
  have hfp : f.IsPreserving := fun a b hab => hg.strictMono hab
  let τ := A.normalMapHom f hfp
  have hτ : Function.Bijective τ.toStarAlgHom := ⟨A.map_injective _, fun y => ⟨A.map f' y, by
    show A.map f (A.map f' y) = y
    rw [← A.map_comp, A.map_congr (g := Interval.Emb.id _) (fun t => hr₁ t), A.map_id]⟩⟩
  obtain ⟨G, hG⟩ := exists_isCanonicalUnitary S S τ hτ
  exact ⟨Z.trans (R.trans ((Unitary.linearIsometryEquiv V).trans (R.symm.trans (G.trans u)))),
    C, R, V, σ, Z, f, τ, G, hR, hV, hσ', hZ, fun _ => rfl, fun _ => rfl, hτ, hG, fun _ => rfl⟩

/-- **These units are natural.** -/
theorem IsRealGapUnit.natural (hA : A.IsConformal) (h : IsCircleWord l)
    {M' : StandardForm (B.alg gluingInterval).alg} {S' : StandardForm (B.alg upperHalf).alg}
    {u' : S'.space ≃ₗᵢ[ℂ] X'} {U' : M'.space ≃ₗᵢ[ℂ] X'} (hU : IsRealGapUnit l g M S u U)
    (hU' : IsRealGapUnit l g M' S' u' U') {α : NetIso A B} {W₀ : M.space ≃ₗᵢ[ℂ] M'.space}
    (hW₀ : IsCanonicalUnitary M M' (α.hom gluingInterval) W₀) {W : S.space ≃ₗᵢ[ℂ] S'.space}
    (hW : IsCanonicalUnitary S S' (α.hom upperHalf) W) {e : X → X'}
    (he : ∀ w, e (u w) = u' (W w)) (v : M.space) : e (U v) = U' (W₀ v) := by
  obtain ⟨C, R, V, σ, Z, f, τ, G, hR, hV, hσ, hZ, hf, hτ, hτb, hG, hUv⟩ := hU
  obtain ⟨C', R', V', σ', Z', f', τ', G', hR', hV', hσ', hZ', hf', hτ', hτb', hG', hUv'⟩ := hU'
  have hσσ : σ'.comp (α.hom gluingInterval) = (α.hom upperHalf).comp σ :=
    NormalStarAlgHom.ext fun y => by
      show σ' (α.hom gluingInterval y) = α.hom upperHalf (σ y)
      rw [hσ, hσ', α.natural]
  have hττ : τ'.comp (α.hom upperHalf) = (α.hom upperHalf).comp τ :=
    NormalStarAlgHom.ext fun y => by
      show τ' (α.hom upperHalf y) = α.hom upperHalf (τ y)
      rw [hτ, hτ', α.natural, B.map_congr (f := f') (g := f) fun t => by rw [hf, hf']]
  obtain ⟨σ₀, hb₀, hσ₀⟩ := exists_gluingHom A
  obtain rfl : σ = σ₀ := NormalStarAlgHom.ext fun y => (hσ y).trans (hσ₀ y).symm
  have hb : Function.Bijective (σ'.comp (α.hom gluingInterval)).toStarAlgHom :=
    hσσ ▸ (α.bijective upperHalf).comp hb₀
  have hZW : Z.trans W = W₀.trans Z' :=
    (show IsCanonicalUnitary M S' (σ'.comp (α.hom gluingInterval)) (Z.trans W) from
      hσσ ▸ hZ.trans hW).unique hb (hW₀.trans hZ')
  have hGW : G.trans W = W.trans G' :=
    (show IsCanonicalUnitary S S' (τ'.comp (α.hom upperHalf)) (G.trans W) from
      hττ ▸ hG.trans hW).unique (hτb'.comp (α.bijective upperHalf)) (hW.trans hG')
  rw [hUv, hUv', he, show Z' (W₀ v) = W (Z v) from (DFunLike.congr_fun hZW v).symm,
    ← hV.natural hA h hR hR' hW hV' (Z v)]
  exact congrArg u' (DFunLike.congr_fun hGW _)

/-- **These units are unique.** -/
theorem IsRealGapUnit.unique (hA : A.IsConformal) (h : IsCircleWord l) {U₁ : M.space ≃ₗᵢ[ℂ] X}
    (hU : IsRealGapUnit l g M S u U) (hU₁ : IsRealGapUnit l g M S u U₁) : U = U₁ :=
  LinearIsometryEquiv.ext (hU.natural hA h hU₁ (α := NetIso.id A)
    (W₀ := LinearIsometryEquiv.refl ℂ _) (isCanonicalUnitary_id M)
    (W := LinearIsometryEquiv.refl ℂ _) (isCanonicalUnitary_id S) (e := id) fun _ => rfl)

/-- The preimage of the cone does not depend on the squeeze. -/
theorem IsRealGapUnit.cone_iff (hA : A.IsConformal) (h : IsCircleWord l) {g' : ℝ → ℝ}
    {U' : M.space ≃ₗᵢ[ℂ] X} (hU : IsRealGapUnit l g M S u U)
    (hU' : IsRealGapUnit l g' M S u U') (v : M.space) :
    u.symm (U v) ∈ S.cone ↔ u.symm (U' v) ∈ S.cone := by
  obtain ⟨C, R, V, σ, Z, f, τ, G, hR, hV, hσ, hZ, hf, hτ, hτb, hG, hUv⟩ := hU
  obtain ⟨C', R', V', σ', Z', f', τ', G', hR', hV', hσ', hZ', hf', hτ', hτb', hG', hUv'⟩ := hU'
  obtain ⟨σ₀, hb₀, hσ₀⟩ := exists_gluingHom A
  obtain rfl : σ = σ₀ := NormalStarAlgHom.ext fun y => (hσ y).trans (hσ₀ y).symm
  obtain rfl : σ = σ' := NormalStarAlgHom.ext fun y => (hσ y).trans (hσ' y).symm
  obtain rfl : Z = Z' := hZ.unique hb₀ hZ'
  have e : R.symm ((V : C.space →L[ℂ] C.space) (R (Z v))) =
      R'.symm ((V' : C'.space →L[ℂ] C'.space) (R' (Z v))) :=
    hV.natural hA h hR hR' (α := NetIso.id A) (isCanonicalUnitary_id S) hV' (Z v)
  rw [hUv, hUv', u.symm_apply_apply, u.symm_apply_apply, ← hG.2, ← hG'.2, e]

/-- **These units carry the reflection of the gluing interval to the modular conjugation.** -/
theorem IsRealGapUnit.exists_reflection (hA : A.IsConformal) (hfin : A.IsFinite)
    (h : IsCircleWord l) (hl : ∀ t, wordFun l t = t - 1) (hU : IsRealGapUnit l g M S u U)
    {r : Interval.Emb gluingInterval gluingInterval} (hr : ∀ t, (r t : ℝ) = -(t : ℝ)) :
    ∃ Θ, IsReflectionConjugation r M Θ ∧ ∀ v, u.symm (U (Θ v)) = S.J (u.symm (U v)) := by
  obtain ⟨C, R, V, σ, Z, f, τ, G, hR, hV, hσ, hZ, hf, hτ, hτb, hG, hUv⟩ := hU
  let r₀ : Interval.Emb upperHalf upperHalf :=
    Interval.Emb.reflect 0 (by norm_num [upperHalf]) (by norm_num [upperHalf])
  have hr₀ : ∀ t, (r₀ t : ℝ) = -(t : ℝ) := fun t => zero_sub (t : ℝ)
  obtain ⟨j, hj⟩ := exists_reflectionConjugation hA S hr₀
  refine ⟨Z.trans (j.trans Z.symm), ⟨fun v => ?_, fun x v => Z.injective ?_⟩, fun v => ?_⟩
  · show v ∈ M.cone ↔ Z.symm (j (Z v)) ∈ M.cone
    conv_rhs => rw [hZ.2, Z.apply_symm_apply, ← hj.1]
    exact hZ.2 v
  · show Z (Z.symm (j (Z (M.rep x v)))) = Z (M.rep _ (Z.symm (j (Z v))))
    rw [Z.apply_symm_apply, hZ.1, hj.2, hZ.1, Z.apply_symm_apply]
    refine congrArg (fun y => S.rep y (j (Z v))) ?_
    show A.map r₀ (star (σ x)) = σ (A.map r (star x))
    rw [hσ, hσ, ← A.map_star, ← A.map_comp, ← A.map_comp]
    refine A.map_congr (fun t => ?_) _
    show (r₀ (Interval.affine gluingInterval upperHalf t) : ℝ) =
      Interval.affine gluingInterval upperHalf (r t)
    rw [hr₀, Interval.coe_affine_apply, Interval.coe_affine_apply, hr]
    norm_num [gluingInterval, upperHalf]
    ring
  · rw [hUv, hUv, u.symm_apply_apply, u.symm_apply_apply, ← hG.map_J]
    show G (R.symm ((V : C.space →L[ℂ] C.space) (R (Z (Z.symm (j (Z v))))))) = _
    rw [Z.apply_symm_apply, ← hV.map_J hA hfin hR h hl hr₀ hj, R.symm_apply_apply]

/-- A canonical unitary of the upper half that a squeeze induces implements it. -/
theorem exists_implementer_squeeze (hA : A.IsConformal) {C : Net.CircleRep A}
    {R : S.space ≃ₗᵢ[ℂ] C.space} (hR : IsVacuumCircle C S R) (hg : IsSqueeze g)
    {f : Interval.Emb upperHalf upperHalf} (hf : ∀ t, (f t : ℝ) = g t)
    {τ : NormalStarAlgHom (A.alg upperHalf).alg (A.alg upperHalf).alg}
    (hτ : ∀ y, τ y = A.map f y) {G : S.space ≃ₗᵢ[ℂ] S.space} (hG : IsCanonicalUnitary S S τ G) :
    ∃ W : unitary (C.space →L[ℂ] C.space),
      (∀ v, (W : C.space →L[ℂ] C.space) (R v) = R (G v)) ∧ C.Implements W g := by
  obtain ⟨hg, hs, h₁, h₂⟩ := hg
  let W : unitary (C.space →L[ℂ] C.space) :=
    Unitary.linearIsometryEquiv.symm (R.symm.trans (G.trans R))
  have hW : ∀ v, (W : C.space →L[ℂ] C.space) (R v) = R (G v) := fun v =>
    congrArg (fun z => R (G z)) (R.symm_apply_apply v)
  refine ⟨W, hW, ?_⟩
  obtain ⟨V₀, hV₀⟩ := C.exists_implements hA hg
  let f' : Interval.Emb Net.lowerHalf Net.lowerHalf := Interval.Emb.ofFun g hg.contDiff
    (fun t _ => (hg.deriv_pos t).ne') fun t (ht : t ∈ Icc (1 : ℝ) 3) =>
      ⟨show (1 : ℝ) ≤ g t from h₁.symm.le.trans (hg.strictMono.monotone ht.1),
        show g t ≤ (3 : ℝ) by
          have e := hg.map_add_four (-1)
          rw [h₂] at e
          refine (hg.strictMono.monotone ht.2).trans ?_
          rw [show (3 : ℝ) = -1 + 4 by norm_num, e]⟩
  have key : ∀ {H : Interval} (hH : H.hi - H.lo < 4) (k : Interval.Emb H H)
      (_ : ∀ t, (k t : ℝ) = g t) (_ : ∀ x w, (W : C.space →L[ℂ] C.space) (C.act H hH x w) =
        C.act H hH (A.map k x) ((W : C.space →L[ℂ] C.space) w)) (x : (A.alg H).Elements),
      Commute ((star V₀ * W : unitary (C.space →L[ℂ] C.space)) : C.space →L[ℂ] C.space)
        (C.act H hH x) := by
    intro H hH k hk hWk x
    refine ContinuousLinearMap.ext fun w => ?_
    have e : star (V₀ : C.space →L[ℂ] C.space) * C.act H hH (A.map k x) =
        C.act H hH x * star (V₀ : C.space →L[ℂ] C.space) := by
      rw [← hV₀ hH hH k hk x, ← mul_assoc, ← mul_assoc, Unitary.star_mul_self_of_mem V₀.2,
        one_mul]
    exact (congrArg (fun z => star (V₀ : C.space →L[ℂ] C.space) z) (hWk x w)).trans
      (DFunLike.congr_fun e _)
  have hT : CommutesWithArcs C ((star V₀ * W : unitary (C.space →L[ℂ] C.space)) :
      C.space →L[ℂ] C.space) := fun J hJ x => by
    refine Net.CircleRep.commute_act_of_upper_lower hA
      (key Net.upperHalf_length f hf fun x w => ?_)
      (key Net.lowerHalf_length f' (fun _ => rfl) fun y w => ?_) J hJ x
    · obtain ⟨s, rfl⟩ := R.surjective w
      rw [← hR.1, hW, hW, hG.1, hR.1, hτ]
    · obtain ⟨s, rfl⟩ := R.surjective w
      let i : Interval.Emb Net.lowerHalf upperHalf := Interval.Emb.reflect 2
        (by norm_num [upperHalf, Net.lowerHalf]) (by norm_num [upperHalf, Net.lowerHalf])
      have hy : y = A.map Net.toLowerHalf (A.map i y) := by
        rw [← A.map_comp, A.map_congr (g := Interval.Emb.id _)
          (fun t => sub_sub_cancel (2 : ℝ) (t : ℝ)), A.map_id]
      conv_lhs => rw [hy, ← hR.2, hW, hG.right, hR.2, hτ]
      rw [hW, ← A.map_comp, ← A.map_comp]
      refine congrArg (fun P : C.space →L[ℂ] C.space => P (R (G s)))
        (congrArg (C.act _ _) (A.map_congr (fun t => ?_) _))
      show 2 - (f (i t) : ℝ) = g t
      rw [hf, show g (i t : ℝ) = 2 - g t from hs t, sub_sub_cancel]
  have h : C.Implements (V₀ * (star V₀ * W)) g := implements_mul_commutant hV₀ hT
  rwa [← mul_assoc, Unitary.mul_star_self, one_mul] at h

/-- What a unit gives to the criteria for gap units: a map of sectors to the vacuum sector and
the moved standard form. -/
theorem IsRealGapUnit.exists_moved (hA : A.IsConformal) (hfin : A.IsFinite)
    (h : IsCircleWord l) (hl : ∀ t, wordFun l t = t - 1) (hg : IsSqueeze g)
    {H : Sector (BicolouredNet.identity A) (BicolouredNet.identity A)}
    {u : S.space ≃ₗᵢ[ℂ] H.space} {U : M.space ≃ₗᵢ[ℂ] H.space}
    (hul : ∀ x v, u (S.rep x v) = H.toBimodule.left x (u v))
    (hur : ∀ x v, u ((S.right x).unop v) = (H.toBimodule.right x).unop (u v))
    (hU : IsRealGapUnit l g M S u U) :
    ∃ (C : Net.CircleRep A) (W : C.identitySector.space ≃ₗᵢ[ℂ] H.space)
      (k : Sector.Hom C.identitySector H) (U₀ : S.space ≃ₗᵢ[ℂ] C.space)
      (Z : M.space ≃ₗᵢ[ℂ] S.space),
      k.toCLM = (W.toContinuousLinearEquiv : C.identitySector.space →L[ℂ] H.space) ∧
        (∀ {J : Interval} (hJ : J.hi - J.lo < 4) (f : Interval.Emb upperHalf J),
          (∀ t, (f t : ℝ) = g ((t : ℝ) - 1)) → ∀ x v,
            U₀ (S.rep x v) = C.act J hJ (A.map f x) (U₀ v)) ∧
        (∀ {J : Interval} (hJ : J.hi - J.lo < 4) (f : Interval.Emb upperHalf J),
          (∀ t, (f t : ℝ) = g (2 - (t : ℝ) - 1)) → ∀ x v,
            U₀ ((S.right x).unop v) = C.act J hJ (A.map f x) (U₀ v)) ∧
        (∀ y v, Z (M.rep y v) =
          S.rep (A.map (Interval.affine gluingInterval upperHalf) y) (Z v)) ∧
        (∀ y v, Z ((M.right y).unop v) =
          (S.right (A.map (Interval.affine gluingInterval upperHalf) y)).unop (Z v)) ∧
        U = Z.trans (U₀.trans W) := by
  obtain ⟨C, R, V, σ, Z, f, τ, G, hR, hV, hσ, hZ, hf, hτ, hτb, hG, hUv⟩ := hU
  obtain ⟨W, k, hW, hk⟩ := hR.exists_hom hA hul hur
  obtain ⟨G₀, hG₀, hG₀i⟩ := exists_implementer_squeeze hA hR hg hf hτ hG
  have hshift : IsCircleDiffeo fun t : ℝ => t - 1 :=
    ⟨contDiff_id.sub contDiff_const, fun t => by simp, fun t => by ring⟩
  have hi : C.Implements (G₀ * V) (fun t => g (t - 1)) := Net.CircleRep.Implements.comp
    (Φ := fun t => t - 1) hshift hg.1 (hV.implements hA hfin hR h hl) hG₀i
  let U₀ : S.space ≃ₗᵢ[ℂ] C.space := R.trans (Unitary.linearIsometryEquiv (G₀ * V))
  refine ⟨C, W, k, U₀, Z, hk, fun {J} hJ e he x v => ?_, fun {J} hJ e he x v => ?_,
    fun y v => (hZ.1 y v).trans (congrArg (fun z => S.rep z (Z v)) (hσ y)),
    fun y v => (hZ.right y v).trans (congrArg (fun z => (S.right z).unop (Z v)) (hσ y)),
    LinearIsometryEquiv.ext fun v => ?_⟩
  · exact (congrArg ((G₀ * V : unitary _) : C.space →L[ℂ] C.space) (hR.1 x v)).trans
      (DFunLike.congr_fun (implements_mul (Φ := fun t => g (t - 1)) hi _ hJ e he x) (R v))
  · let i : Interval.Emb Net.lowerHalf upperHalf := Interval.Emb.reflect 2
      (by norm_num [upperHalf, Net.lowerHalf]) (by norm_num [upperHalf, Net.lowerHalf])
    refine (congrArg ((G₀ * V : unitary _) : C.space →L[ℂ] C.space) (hR.2 x v)).trans
      ((DFunLike.congr_fun (implements_mul (Φ := fun t => g (t - 1)) hi _ hJ (e.comp i)
        (fun t => (he (i t)).trans
          (congrArg (fun s : ℝ => g (s - 1)) (sub_sub_cancel (2 : ℝ) (t : ℝ)))) _) (R v)).trans ?_)
    have q : ∀ t, (((e.comp i).comp Net.toLowerHalf) t : ℝ) = e t := fun t =>
      congrArg (fun s => (e s : ℝ)) (Subtype.ext (sub_sub_cancel (2 : ℝ) (t : ℝ)))
    rw [← A.map_comp, A.map_congr q]
    rfl
  · show U v = W ((G₀ : C.space →L[ℂ] C.space) ((V : C.space →L[ℂ] C.space) (R (Z v))))
    obtain ⟨s, hs⟩ := R.surjective ((V : C.space →L[ℂ] C.space) (R (Z v)))
    rw [← hs, hG₀]
    refine (hUv v).trans (Eq.trans ?_ (hW _).symm)
    rw [← hs, R.symm_apply_apply, R.symm_apply_apply]

end FieldTheoryResults.ConformalNets
