/-
Gap units that follow the chosen quarter turns.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.QuarterRotation
import Canon.Lemmas.FieldTheoryResults.ConformalNets.VacuumFusion.Chosen

/-!
# Gap units of chosen operations

The quarter turn that belongs to a choice of operations, followed by the canonical unitary of a
squeeze of the upper half circle, is a gap unit.

## Main results

* `FieldTheoryResults.ConformalNets.exists_real_gapUnits`: every choice of operations has natural real gap
  units on both sides, which follow its quarter turns.
-/

open Set VonNeumannAlgebra ConformalNet ConformalNet.BiInterval

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

section Centre

variable {A : Net} {V : Sector (BicolouredNet.identity A) (BicolouredNet.identity A)}
  {S : StandardForm (A.alg gluingInterval).alg} {U : S.space ≃ₗᵢ[ℂ] V.space}
  {R : S.space ≃ₗᵢ[ℂ] S.space} {z : (A.alg gluingInterval).Elements} {c d : ℝ → ℝ}

/-- A central unitary is a unitary of the standard bimodule. -/
theorem isBimoduleUnitary_of_center (hz : ∀ x, z * x = x * z) (hR : ∀ v, R v = S.rep z v) :
    IsBimoduleUnitary S.toBimodule S.toBimodule R := by
  have hl : ∀ x v, R (S.rep x v) = S.rep x (R v) := fun x v => by
    rw [hR, hR, ← S.rep_mul_apply, hz, S.rep_mul_apply]
  have hr : ∀ x v, R ((S.right x).unop v) = (S.right x).unop (R v) := fun x v => by
    rw [hR, hR, S.rep_right_comm]
  exact ⟨hl, hr⟩

/-- A gap unit after a unitary of the standard bimodule is one. -/
theorem IsGapUnit.trans (h : IsGapUnit c d S U)
    (hR : IsBimoduleUnitary S.toBimodule S.toBimodule R) : IsGapUnit c d S (R.trans U) :=
  ⟨fun y v => (congrArg U (hR.2 y v)).trans (h.1 y (R v)),
    fun k hk x v => (congrArg U (hR.1 _ v)).trans (h.2.1 k hk x (R v)),
    fun k hk x v => (congrArg U (hR.1 _ v)).trans (h.2.2 k hk x (R v))⟩

/-- A right gap unit after a unitary of the standard bimodule is one. -/
theorem IsGapUnitRight.trans (h : IsGapUnitRight c d S U)
    (hR : IsBimoduleUnitary S.toBimodule S.toBimodule R) : IsGapUnitRight c d S (R.trans U) :=
  ⟨fun y v => (congrArg U (hR.1 y v)).trans (h.1 y (R v)),
    fun k hk x v => (congrArg U (hR.2 _ v)).trans (h.2.1 k hk x (R v)),
    fun k hk x v => (congrArg U (hR.2 _ v)).trans (h.2.2 k hk x (R v))⟩

end Centre

section Squeeze

variable {A : Net} {g : ℝ → ℝ} {l : List ((ℝ → ℝ) × (ℝ → ℝ))} {X : Type} [NormedAddCommGroup X]
  [InnerProductSpace ℂ X] {M : StandardForm (A.alg gluingInterval).alg}
  {S : StandardForm (A.alg upperHalf).alg} {u : S.space ≃ₗᵢ[ℂ] X} {U W : M.space ≃ₗᵢ[ℂ] X}

/-- A squeezed unit is the one without a squeeze, followed by a canonical unitary. -/
theorem IsRealGapUnit.exists_squeeze (hA : A.IsConformal) (h : IsCircleWord l)
    (hU : IsRealGapUnit l g M S u U) (hW : IsRealGapUnit l id M S u W) :
    ∃ (τ : NormalStarAlgHom (A.alg upperHalf).alg (A.alg upperHalf).alg)
      (G : S.space ≃ₗᵢ[ℂ] S.space),
      Function.Bijective τ.toStarAlgHom ∧ IsCanonicalUnitary S S τ G ∧
        ∀ v, u.symm (U v) = G (u.symm (W v)) := by
  obtain ⟨C, R, V, σ, Z, f, τ, G, hR, hV, hσ, hZ, hf, hτ, hτb, hG, hUv⟩ := hU
  obtain ⟨C', R', V', σ', Z', f', τ', G', hR', hV', hσ', hZ', hf', hτ', hτb', hG', hWv⟩ := hW
  obtain ⟨σ₀, hb₀, hσ₀⟩ := exists_gluingHom A
  obtain rfl : σ = σ₀ := NormalStarAlgHom.ext fun y => (hσ y).trans (hσ₀ y).symm
  obtain rfl : σ = σ' := NormalStarAlgHom.ext fun y => (hσ y).trans (hσ' y).symm
  obtain rfl : Z = Z' := hZ.unique hb₀ hZ'
  have hG₁ : ∀ v, G' v = v := fun v => by
    have e : τ' = NormalStarAlgHom.id _ := NormalStarAlgHom.ext fun y => by
      rw [hτ', A.map_congr (g := Interval.Emb.id _) fun t => hf' t, A.map_id]
      rfl
    subst e
    exact DFunLike.congr_fun (hG'.unique hτb' (isCanonicalUnitary_id S)) v
  have e : ∀ v, R.symm ((V : C.space →L[ℂ] C.space) (R (Z v))) =
      R'.symm ((V' : C'.space →L[ℂ] C'.space) (R' (Z v))) := fun v =>
    hV.natural hA h hR hR' (α := NetIso.id A) (isCanonicalUnitary_id S) hV' (Z v)
  exact ⟨τ, G, hτb, hG, fun v => by
    rw [hUv, hWv, hG₁, u.symm_apply_apply, u.symm_apply_apply, e]⟩

end Squeeze

/-- The identity is a squeeze. -/
theorem isSqueeze_id : IsSqueeze id :=
  ⟨⟨contDiff_id, fun t => by simp, fun _ => rfl⟩, fun _ => rfl, rfl, rfl⟩

/-- **Every choice of operations has real gap units on both sides, natural in isomorphisms of
nets**: each side reads as a given collapse above and below, and both units pull the positive cone
of the vacuum back to the same cone. They are the quarter turns, followed by canonical unitaries. -/
theorem exists_real_gapUnits (O : Operations) {c d : ℝ → ℝ} (hc : IsGapCollapse c)
    (hid : ∀ y, -(2 / 3) ≤ y → c y = y) (hd : IsGapCollapse d)
    (hid' : ∀ y, -(2 / 3) ≤ y → d y = y) :
    ∃ U U' : ∀ A : FiniteNet,
        (O.middle A).space ≃ₗᵢ[ℂ] (O.vacuum (Defect.identity A)).sector.space,
      (∀ A, O.IsRealUnit A (U A) ∧ IsGapUnit c c (O.middle A) (U A) ∧
        IsGapUnitRight d d (O.middle A) (U' A) ∧
        ∀ v, (O.vacuumIso (Defect.identity A)).symm (U A v) ∈
            (O.standard (Defect.identity A)).cone ↔
          (O.vacuumIso (Defect.identity A)).symm (U' A v) ∈
            (O.standard (Defect.identity A)).cone) ∧
        (∀ {A A' : FiniteNet} (α : NetIso A.net A'.net)
          {W₀ : (O.middle A).space ≃ₗᵢ[ℂ] (O.middle A').space}
          {e : (O.vacuum (Defect.identity A)).sector.space →L[ℂ]
            (O.vacuum (Defect.identity A')).sector.space},
          IsCanonicalUnitary (O.middle A) (O.middle A') (α.hom gluingInterval) W₀ →
            IsVacuumMap (X := (O.vacuum (Defect.identity A)).sector.toBimodule)
              (X' := (O.vacuum (Defect.identity A')).sector.toBimodule)
              (α.hom standard.oriented) (O.vacuumIso (Defect.identity A))
              (O.vacuumIso (Defect.identity A')) e →
            (∀ w, e (U A w) = U A' (W₀ w)) ∧ ∀ w, e (U' A w) = U' A' (W₀ w)) ∧
        (∀ A, ∃ (T : (O.middle A).space ≃ₗᵢ[ℂ] (O.standard (Defect.identity A)).space)
          (τ : NormalStarAlgHom ((Defect.identity A).net.alg standard).alg
            ((Defect.identity A).net.alg standard).alg)
          (G : (O.standard (Defect.identity A)).space ≃ₗᵢ[ℂ]
            (O.standard (Defect.identity A)).space),
          IsQuarterRotation (O.middle A) (O.standard (Defect.identity A)) T ∧
            Function.Bijective τ.toStarAlgHom ∧
              IsCanonicalUnitary (O.standard (Defect.identity A))
                (O.standard (Defect.identity A)) τ G ∧
              ∀ v, (O.vacuumIso (Defect.identity A)).symm (U A v) = G (T v)) ∧
        ∀ A, ∃ (T : (O.middle A).space ≃ₗᵢ[ℂ] (O.standard (Defect.identity A)).space)
          (τ : NormalStarAlgHom ((Defect.identity A).net.alg standard).alg
            ((Defect.identity A).net.alg standard).alg)
          (G : (O.standard (Defect.identity A)).space ≃ₗᵢ[ℂ]
            (O.standard (Defect.identity A)).space),
          IsQuarterRotation (O.middle A) (O.standard (Defect.identity A)) T ∧
            Function.Bijective τ.toStarAlgHom ∧
              IsCanonicalUnitary (O.standard (Defect.identity A))
                (O.standard (Defect.identity A)) τ G ∧
              ∀ v, (O.vacuumIso (Defect.identity A)).symm (U' A v) = G (T v) := by
  obtain ⟨l, hl, hw⟩ := exists_quarter_word
  obtain ⟨g, hg, hs, h₁, h₂, hlin, hinv, hinv'⟩ := exists_symmetric_gluing hc hid
  obtain ⟨f, hf, hs', h₁', h₂', hlin', hfinv, hfinv'⟩ := exists_symmetric_gluing hd hid'
  have hsq : IsSqueeze g := ⟨hg, hs, h₁, h₂⟩
  have hsq' : IsSqueeze f := ⟨hf, hs', h₁', h₂'⟩
  choose U hU using fun A : FiniteNet => exists_isRealGapUnit A.isConformal A.isFinite hl hw hsq
    (O.middle A) (S := O.standard (Defect.identity A)) (O.vacuumIso (Defect.identity A))
  choose U' hU' using fun A : FiniteNet => exists_isRealGapUnit A.isConformal A.isFinite hl hw
    hsq'.mirrored (O.middle A) (S := O.standard (Defect.identity A))
    (O.vacuumIso (Defect.identity A))
  choose W hW using fun A : FiniteNet => exists_isRealGapUnit A.isConformal A.isFinite hl hw
    isSqueeze_id (O.middle A) (S := O.standard (Defect.identity A))
    (LinearIsometryEquiv.refl ℂ (O.standard (Defect.identity A)).space)
  have hWr : ∀ A : FiniteNet, IsRealGapUnit l id (O.middle A) (O.standard (Defect.identity A))
      (O.vacuumIso (Defect.identity A))
      ((W A).trans (O.vacuumIso (Defect.identity A))) := fun A => by
    obtain ⟨C, R, V, σ, Z, f, τ, G, hR, hV, hσ, hZ, hf, hτ, hτb, hG, hUv⟩ := hW A
    exact ⟨C, R, V, σ, Z, f, τ, G, hR, hV, hσ, hZ, hf, hτ, hτb, hG, fun v => congrArg _ (hUv v)⟩
  choose T hT using fun A : FiniteNet => exists_isQuarterRotation A.isConformal (O.middle A)
    (O.standard (Defect.identity A))
  -- the central unitaries that carry the quarter turns of the words to the real ones
  let R : ∀ A : FiniteNet, (O.middle A).space ≃ₗᵢ[ℂ] (O.middle A).space := fun A =>
    (T A).trans (W A).symm
  have hWR : ∀ A v, W A (R A v) = T A v := fun A v => (W A).apply_symm_apply _
  choose z hz hzW using fun A : FiniteNet =>
    (hT A).exists_center A.isConformal A.isFinite hl hw (hW A)
  have hR : ∀ A, IsBimoduleUnitary (O.middle A).toBimodule (O.middle A).toBimodule (R A) := fun A =>
    isBimoduleUnitary_of_center (hz A) fun v => (W A).injective ((hWR A v).trans (hzW A v))
  have hturn : IsCircleDiffeo fun t : ℝ => t - 1 :=
    ⟨contDiff_id.sub contDiff_const, fun t => by simp, fun t => by ring⟩
  have hgap : ∀ A, IsGapUnit c c (O.middle A) (U A) := fun A => by
    obtain ⟨C, W, k, U₀, Z, hk, hl', hr', hZl, hZr, hUW⟩ := (hU A).exists_moved A.isConformal
      A.isFinite hl hw hsq (fun x v => (O.isBimoduleUnitary_vacuumIso (Defect.identity A)).1 x v)
      (fun x v => (O.isBimoduleUnitary_vacuumIso (Defect.identity A)).2 x v)
    rw [hUW]
    exact isGapUnit_of_unitary (Φ := fun t => g (t - 1)) (hg.comp hturn) hlin hinv hinv' k hk hl'
      hr' hZl hZr
  refine ⟨fun A => (R A).trans (U A), fun A => (R A).trans (U' A), fun A => ⟨?_,
    (hgap A).trans (hR A), ?_,
    fun v => (hU A).cone_iff A.isConformal hl (hU' A) (R A v)⟩,
    fun {A A'} α W₀ e hW₀ he => ?_, fun A => ?_, fun A => ?_⟩
  · let r : Interval.Emb gluingInterval gluingInterval := Interval.Emb.reflect 0
      (by norm_num [gluingInterval]) (by norm_num [gluingInterval])
    have hr : ∀ t, (r t : ℝ) = -(t : ℝ) := fun t => zero_sub (t : ℝ)
    obtain ⟨Θ, hΘ, hΘJ⟩ := (hU A).exists_reflection A.isConformal A.isFinite hl hw hr
    have hQ : (R A).symm.trans ((R A).trans (U A)) = U A :=
      LinearIsometryEquiv.ext fun v => congrArg (U A) ((R A).apply_symm_apply v)
    refine ⟨(R A).symm, isBimoduleUnitary_symm (hR A), c, c, hc, hid, hQ.symm ▸ hgap A, r, Θ, hr,
      hΘ.1, hΘ.2, fun v => ?_⟩
    exact (congrArg (O.vacuumIso (Defect.identity A)).symm (DFunLike.congr_fun hQ (Θ v))).trans
      ((hΘJ v).trans (congrArg (fun w => (O.standard (Defect.identity A)).J
        ((O.vacuumIso (Defect.identity A)).symm w)) (DFunLike.congr_fun hQ v).symm))
  · refine IsGapUnitRight.trans ?_ (hR A)
    obtain ⟨C, W, k, U₀, Z, hk, hl', hr', hZl, hZr, hUW⟩ := (hU' A).exists_moved A.isConformal
      A.isFinite hl hw hsq'.mirrored
      (fun x v => (O.isBimoduleUnitary_vacuumIso (Defect.identity A)).1 x v)
      (fun x v => (O.isBimoduleUnitary_vacuumIso (Defect.identity A)).2 x v)
    rw [hUW]
    refine isGapUnitRight_of_unitary (Φ := fun t => f (t - 1)) (hf.comp hturn) hlin' hfinv hfinv' k
      hk (fun hJ e he => hl' hJ e fun t => (he t).trans ?_)
      (fun hJ e he => hr' hJ e fun t => (he t).trans ?_) hZl hZr
    all_goals exact congrArg (fun s => -f s) (by ring)
  · obtain ⟨V, hV, heV⟩ := he.exists_isCanonicalUnitary
    have hRn : ∀ v, W₀ (R A v) = R A' (W₀ v) := fun v => (W A').injective (by
      rw [hWR, ← (hT A).natural A.isConformal (hT A') hW₀ hV, ← hWR]
      exact ((hW A).natural A.isConformal hl (hW A') hW₀ hV (e := V) (fun _ => rfl) _).symm)
    exact ⟨fun w => ((hU A).natural A.isConformal hl (hU A') hW₀ hV heV _).trans
        (congrArg (U A') (hRn w)),
      fun w => ((hU' A).natural A.isConformal hl (hU' A') hW₀ hV heV _).trans
        (congrArg (U' A') (hRn w))⟩
  · obtain ⟨τ, G, hτ, hG, hUG⟩ := (hU A).exists_squeeze A.isConformal hl (hWr A)
    refine ⟨T A, τ, G, hT A, hτ, hG, fun v => (hUG _).trans (congrArg G ?_)⟩
    exact ((O.vacuumIso (Defect.identity A)).symm_apply_apply _).trans (hWR A v)
  · obtain ⟨τ, G, hτ, hG, hUG⟩ := (hU' A).exists_squeeze A.isConformal hl (hWr A)
    refine ⟨T A, τ, G, hT A, hτ, hG, fun v => (hUG _).trans (congrArg G ?_)⟩
    exact ((O.vacuumIso (Defect.identity A)).symm_apply_apply _).trans (hWR A v)

end FieldTheoryResults.ConformalNets
