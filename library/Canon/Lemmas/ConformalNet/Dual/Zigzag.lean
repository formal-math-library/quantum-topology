/-
The duality equations of the evaluation and the coevaluation of a conformal net.
-/
import Canon.Lemmas.ConformalNet.Dual.DoubleReverse
import Canon.Lemmas.ConformalNet.Dual.Folded
import Canon.Lemmas.ConformalNet.Dual.FoldedDefectCoevaluation
import Canon.Lemmas.ConformalNet.Dual.FoldedVacuumCoevaluation
import Canon.Lemmas.ConformalNet.Dual.ZigzagGluing
import Canon.Lemmas.ConformalNet.Reverse
import Canon.Lemmas.ConformalNet.TensorAssociated
import Canon.Lemmas.ConformalNet.TensorNet

/-!
# The duality equations

The evaluation tensored with the identity, after the identity tensored with the coevaluation,
is the identity defect with a segment put in at the colour change: the four pieces of a zigzag
are laid out along that segment, by the split property they give maps of the two defects into it,
by strong additivity they fill it, and on the fusion of two vacuum sectors they act as one arc.
The stretched identity defect is equivalent to the identity defect. The second equation is the
first one of the opposite net.

## Main results

* `ConformalNet.Net.IsConformal.satisfiesZigzag`: the first equation.
* `ConformalNet.Net.IsConformal.isDuality`: the opposite net is dual to a conformal net.
* `ConformalNet.Net.IsConformal.exists_isDuality`: such defects exist.
-/

open VonNeumannAlgebra TopologicalSpace

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

namespace Net

variable {A T T' P : Net} {τ : TensorProduct A A.reverse T}
  {τ' : TensorProduct A.reverse A T'} {r : BicolouredNet T trivial} {s : BicolouredNet trivial T'}

/-- The identity beside the coevaluation, read on the two intervals. -/
theorem IsCoevaluation.exists_iso_zigzag (hs : IsCoevaluation τ' s)
    {π' : TensorProduct A T' P} {X : BicolouredNet A P}
    (φX : BicolouredNet.TensorProduct (TensorUnit.unitRight A) π' (BicolouredNet.identity A) s X) :
    ∃ e : ∀ I, NormalStarAlgHom (X.alg I).alg
        (spatialTensor (A.alg I.oriented).alg (A.alg I.mirrorBlack.oriented).alg),
      (∀ I, Function.Bijective (e I).toStarAlgHom) ∧
      (∀ {I J : BiInterval} (f : BiInterval.Emb I J) z x, e I z = leftFactor _ x →
        e J (X.map f z) = leftFactor _ (A.map f.oriented x)) ∧
      (∀ {I J : BiInterval} (f : BiInterval.Emb I J) z y, e I z = rightFactor _ y →
        e J (X.map f z) = rightFactor _ (A.map f.blackDouble.oriented y)) ∧
      (∀ {K : Interval} {I : BiInterval} (g : BiInterval.WhiteEmb K I) x,
        e I (X.white g x) = leftFactor _ (A.map (I.toOriented.comp g.toEmb) x)) ∧
      (∀ I z x, φX.iso I z = leftFactor _ x → e I z = leftFactor _ x) ∧
      ∀ I z y, φX.iso I z = rightFactor _ y → e I z = rightFactor _ (hs.fold I y) := by
  choose Φ hΦ hΦl hΦr using fun I : BiInterval => NormalStarAlgHom.exists_bijective_tensor
    (NormalStarAlgHom.id ((BicolouredNet.identity A).alg I).alg) Function.bijective_id (hs.fold I)
    (hs.fold_bijective I)
  have hl : ∀ I z x, φX.iso I z = leftFactor _ x → Φ I (φX.iso I z) = leftFactor _ x :=
    fun I z x h => (congrArg (Φ I) h).trans (hΦl I x)
  have hr : ∀ I z y, φX.iso I z = rightFactor _ y →
      Φ I (φX.iso I z) = rightFactor _ (hs.fold I y) :=
    fun I z y h => (congrArg (Φ I) h).trans (hΦr I y)
  refine ⟨fun I => (Φ I).comp (φX.iso I), fun I => (hΦ I).comp (φX.bijective I),
    fun {I J} f z x h => hl J _ _
      (φX.map_left f z x ((hΦ I).1 (h.trans (hΦl I x).symm))),
    fun {I J} f z u h => ?_,
    fun {K I} g x => hl I _ _ (φX.white_left g x x rfl), hl, hr⟩
  obtain ⟨y, rfl⟩ := (hs.fold_bijective I).2 u
  exact (hr J _ _ (φX.map_right f z y ((hΦ I).1 (h.trans (hΦr I y).symm)))).trans
    (congrArg (rightFactor _) (hs.fold_map f y))

/-- The evaluation beside the identity, read on the two intervals. -/
theorem IsEvaluation.exists_iso_zigzag (hr : IsEvaluation τ r)
    {π : TensorProduct T A P} {Y : BicolouredNet P A}
    (φY : BicolouredNet.TensorProduct π (TensorUnit.unitLeft A) r (BicolouredNet.identity A) Y) :
    ∃ e : ∀ I, NormalStarAlgHom (Y.alg I).alg
        (spatialTensor (A.alg I.mirrorWhite.oriented).alg (A.alg I.oriented).alg),
      (∀ I, Function.Bijective (e I).toStarAlgHom) ∧
      (∀ {I J : BiInterval} (f : BiInterval.Emb I J) z x, e I z = leftFactor _ x →
        e J (Y.map f z) = leftFactor _ (A.map f.whiteDouble.oriented x)) ∧
      (∀ {I J : BiInterval} (f : BiInterval.Emb I J) z y, e I z = rightFactor _ y →
        e J (Y.map f z) = rightFactor _ (A.map f.oriented y)) ∧
      (∀ {K : Interval} {I : BiInterval} (g : BiInterval.BlackEmb K I) x,
        e I (Y.black g x) = rightFactor _ (A.map (I.toOriented.comp g.toEmb) x)) ∧
      (∀ I z x, φY.iso I z = leftFactor _ x → e I z = leftFactor _ (hr.fold I x)) ∧
      ∀ I z y, φY.iso I z = rightFactor _ y → e I z = rightFactor _ y := by
  choose Φ hΦ hΦl hΦr using fun I : BiInterval => NormalStarAlgHom.exists_bijective_tensor
    (hr.fold I) (hr.fold_bijective I)
    (NormalStarAlgHom.id ((BicolouredNet.identity A).alg I).alg) Function.bijective_id
  have hl : ∀ I z x, φY.iso I z = leftFactor _ x →
      Φ I (φY.iso I z) = leftFactor _ (hr.fold I x) :=
    fun I z x h => (congrArg (Φ I) h).trans (hΦl I x)
  have hr' : ∀ I z y, φY.iso I z = rightFactor _ y → Φ I (φY.iso I z) = rightFactor _ y :=
    fun I z y h => (congrArg (Φ I) h).trans (hΦr I y)
  refine ⟨fun I => (Φ I).comp (φY.iso I), fun I => (hΦ I).comp (φY.bijective I),
    fun {I J} f z u h => ?_,
    fun {I J} f z y h => hr' J _ _
      (φY.map_right f z y ((hΦ I).1 (h.trans (hΦr I y).symm))),
    fun {K I} g x => hr' I _ _ (φY.black_right g x x rfl), hl, hr'⟩
  obtain ⟨x, rfl⟩ := (hr.fold_bijective I).2 u
  exact (hl J _ _ (φY.map_left f z x ((hΦ I).1 (h.trans (hΦl I x).symm)))).trans
    (congrArg (leftFactor _) (hr.fold_map f x))

/-- **The first zigzag equation**: for a conformal net the evaluation and the coevaluation
compose to a defect equivalent to the identity defect. -/
theorem IsConformal.satisfiesZigzag (hA : A.IsConformal) (hr : IsEvaluation τ r)
    (hs : IsCoevaluation τ' s) : SatisfiesZigzag τ τ' r s := by
  obtain ⟨P, ⟨π⟩⟩ := exists_tensorProduct T A
  obtain ⟨π', hτ⟩ := TensorProduct.exists_isAssociated τ τ' π
  obtain ⟨X, ⟨φX⟩⟩ := BicolouredNet.exists_tensorProduct (TensorUnit.unitRight A) π'
      (BicolouredNet.identity A) s
  obtain ⟨Y, ⟨φY⟩⟩ := BicolouredNet.exists_tensorProduct π (TensorUnit.unitLeft A) r
      (BicolouredNet.identity A)
  obtain ⟨eX, heX, hXl, hXr, hXw, hX₁, hX₂⟩ := hs.exists_iso_zigzag φX
  obtain ⟨eY, heY, hYl, hYr, hYb, hY₁, hY₂⟩ := hr.exists_iso_zigzag φY
  obtain ⟨l, hl₁, hl₂, hl, hlw⟩ := hA.exists_zigzagLeft eX heX hXl hXr hXw
  obtain ⟨m, hm₁, hm₂, hm, hmb⟩ := hA.exists_zigzagRight eY heY hYl hYr hYb
  obtain ⟨S₀, -⟩ := hA.vacuumSectorLo upperHalf (m := 0) (by norm_num [upperHalf])
    (by norm_num [upperHalf])
  obtain ⟨C, hC⟩ := hA.exists_vacuum S₀
  obtain ⟨H, UH, hH⟩ := Sector.exists_tensorProduct φX φX C.identitySector (hs.vacuumSector hA C)
  obtain ⟨K, UK, hK⟩ := Sector.exists_tensorProduct φY φY (hr.vacuumSector hA C) C.identitySector
  have := hA.separable BiInterval.standard.oriented
  have := hA.separable BiInterval.standard.mirrorBlack.oriented
  have := hA.separable BiInterval.standard.mirrorWhite.oriented
  have hHv : H.IsVacuum := hH.isVacuum (hC.isVacuum_identitySector hA)
    (hs.isVacuum_vacuumSector hA C hC)
    (NormalStarAlgHom.id (A.alg BiInterval.standard.oriented).alg) Function.bijective_id
    (hs.fold BiInterval.standard) (hs.fold_bijective _)
  have hKv : K.IsVacuum := hK.isVacuum (hr.isVacuum_vacuumSector hA C hC)
    (hC.isVacuum_identitySector hA) (hr.fold BiInterval.standard) (hr.fold_bijective _)
    (NormalStarAlgHom.id (A.alg BiInterval.standard.oriented).alg) Function.bijective_id
  obtain ⟨G, ϖ, hϖ⟩ := hC.exists_zigzagRep hA hτ (LinearIsometryEquiv.refl ℂ C.space)
    (LinearIsometryEquiv.refl ℂ C.space)
    (fun J h hJ z y hz v => by
      obtain rfl : z = τ'.first J y := (τ'.bijective J).1 (hz.trans (τ'.iso_first J y).symm)
      exact congrArg (fun t : C.space →L[ℂ] C.space => t v) (C.tensorAct_first hA τ' _ _ _ y))
    (fun J h hJ z y hz v => by
      obtain rfl : z = τ'.second J y := (τ'.bijective J).1 (hz.trans (τ'.iso_second J y).symm)
      exact congrArg (fun t : C.space →L[ℂ] C.space => t v) (C.tensorAct_second hA τ' _ _ _ y))
    (fun z => hs.fold _ z) (fun _ _ _ => rfl)
    (fun J h hJ z y hz v => by
      obtain rfl : z = τ.first J y := (τ.bijective J).1 (hz.trans (τ.iso_first J y).symm)
      exact congrArg (fun t : C.space →L[ℂ] C.space => t v) (C.tensorAct_first hA τ _ _ _ y))
    (fun J h hJ z y hz v => by
      obtain rfl : z = τ.second J y := (τ.bijective J).1 (hz.trans (τ.iso_second J y).symm)
      exact congrArg (fun t : C.space →L[ℂ] C.space => t v) (C.tensorAct_second hA τ _ _ _ y))
    (fun z => hr.fold _ z) (fun _ _ _ => rfl) hH hK (l BiInterval.standard)
    (fun z x hz => hl₁ _ z x (hX₁ _ z x hz)) (fun z y hz => hl₂ _ z _ (hX₂ _ z y hz))
    (m BiInterval.standard)
    (fun z x hz => hm₁ _ z _ (hY₁ _ z x hz)) (fun z y hz => hm₂ _ z y (hY₂ _ z y hz))
  obtain ⟨N, hN⟩ := hA.exists_isInvertible_stretched
  let fusion : BicolouredNet.Fusion X Y (BicolouredNet.identity A).stretched :=
    { left := l
      right := m
      left_natural := hl
      right_natural := hm
      left_white := hlw
      right_black := hmb
      generate := fun I => hA.isGeneratedBy_zigzag (eX _) (heX _).2 (eY _) (heY _).2 (l I) (m I)
        (hl₁ I) (hl₂ I) (hm₁ I) (hm₂ I)
      realised := ⟨H, K, hHv, hKv, G, ϖ, hϖ⟩ }
  exact ⟨P, TensorUnit.unitRight A, TensorUnit.unitLeft A, π, π', X, Y, φX, φY, _, fusion, N,
    fun _ _ => rfl, fun _ _ => rfl, hτ, hA.isDefect_stretched, hN⟩

/-- **A conformal net and its opposite are dual** by the evaluation and the coevaluation. -/
theorem IsConformal.isDuality (hA : A.IsConformal) (hr : IsEvaluation τ r)
    (hs : IsCoevaluation τ' s) : IsDuality τ τ' r s :=
  ⟨hA.satisfiesZigzag hr hs,
    satisfiesZigzag'_of_reverse hr hs fun _ _ h₁ h₂ => hA.reverse.satisfiesZigzag h₁ h₂,
    hr.isDefect hA, hs.isDefect hA⟩

/-- **Every conformal net has a dual**: the evaluation and the coevaluation exist, are defects and
satisfy the duality equations. -/
theorem IsConformal.exists_isDuality (hA : A.IsConformal) :
    ∃ (T T' : Net) (τ : TensorProduct A A.reverse T) (τ' : TensorProduct A.reverse A T')
      (r : BicolouredNet T trivial) (s : BicolouredNet trivial T'),
      IsEvaluation τ r ∧ IsCoevaluation τ' s ∧ r.IsDefect ∧ s.IsDefect ∧ IsDuality τ τ' r s := by
  obtain ⟨T, ⟨τ⟩⟩ := exists_tensorProduct A A.reverse
  obtain ⟨T', ⟨τ'⟩⟩ := exists_tensorProduct A.reverse A
  obtain ⟨r, hr⟩ := exists_isEvaluation hA τ
  obtain ⟨s, hs⟩ := exists_isCoevaluation hA τ'
  exact ⟨T, T', τ, τ', r, s, hr, hs, hr.isDefect hA, hs.isDefect hA, hA.isDuality hr hs⟩

end Net

end ConformalNet
