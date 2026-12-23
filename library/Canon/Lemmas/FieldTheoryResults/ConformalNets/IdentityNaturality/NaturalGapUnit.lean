/-
Gap units that are natural in isomorphisms of nets.
-/
import Canon.Lemmas.ConformalNet.Dual.StretchedInvertible
import Canon.Lemmas.FieldTheoryResults.ConformalNets.CircleImplementer
import Canon.Lemmas.FieldTheoryResults.ConformalNets.IdentityNaturality.GluingWord
import Canon.Lemmas.FieldTheoryResults.ConformalNets.IdentityNaturality.Realisation
import Canon.Lemmas.FieldTheoryResults.ConformalNets.IdentityNaturality.RightUnit
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.CanonicalUnitary

/-!
# The natural gap unit

When the gluing diffeomorphism is a product of commutators its implementer on a vacuum circle is
unique. So a vacuum sector, given by its unitary from a standard form, has exactly one gap unit
made with it, and isomorphisms of nets carry these units to each other.

## Main definitions

* `FieldTheoryResults.ConformalNets.IsVacuumCircle`: a standard form read as the space of a circle.
* `FieldTheoryResults.ConformalNets.IsWordGapUnit`: gap units made with a product of commutators.

## Main results

* `FieldTheoryResults.ConformalNets.IsWordGapUnit.natural`: they are natural.
* `FieldTheoryResults.ConformalNets.IsWordGapUnit.unique`: they are unique.
* `FieldTheoryResults.ConformalNets.IsWordGapUnit.isGapUnit`,
  `FieldTheoryResults.ConformalNets.IsWordGapUnit.isGapUnitRight`: they are gap units.
-/

open Set VonNeumannAlgebra ConformalNet ConformalNet.BiInterval

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

variable {A B : Net}

/-- `R` reads the standard form `S` of the upper half as the space of the circle representation:
the upper half acts from the left and the lower half, reflected, from the right. -/
def IsVacuumCircle (C : Net.CircleRep A) (S : StandardForm (A.alg upperHalf).alg)
    (R : S.space ≃ₗᵢ[ℂ] C.space) : Prop :=
  (∀ x v, R (S.rep x v) = C.act upperHalf Net.upperHalf_length x (R v)) ∧
    ∀ x v, R ((S.right x).unop v) =
      C.act Net.lowerHalf Net.lowerHalf_length (A.map Net.toLowerHalf x) (R v)

/-- `U` is the gap unit of the product of commutators `l`: the affine identification of the
standard forms, followed by the implementer of `l` on the vacuum circle, read in `X` by `u`. -/
def IsWordGapUnit (l : List ((ℝ → ℝ) × (ℝ → ℝ))) (M : StandardForm (A.alg gluingInterval).alg)
    (S : StandardForm (A.alg upperHalf).alg) {X : Type} [NormedAddCommGroup X]
    [InnerProductSpace ℂ X] (u : S.space ≃ₗᵢ[ℂ] X) (U : M.space ≃ₗᵢ[ℂ] X) : Prop :=
  ∃ (C : Net.CircleRep A) (R : S.space ≃ₗᵢ[ℂ] C.space) (V : unitary (C.space →L[ℂ] C.space))
    (σ : NormalStarAlgHom (A.alg gluingInterval).alg (A.alg upperHalf).alg)
    (Z : M.space ≃ₗᵢ[ℂ] S.space),
    IsVacuumCircle C S R ∧ IsWordImplementer C l V ∧
      (∀ y, σ y = A.map (Interval.affine gluingInterval upperHalf) y) ∧
      IsCanonicalUnitary M S σ Z ∧
      ∀ v, U v = u (R.symm ((V : C.space →L[ℂ] C.space) (R (Z v))))

variable {X X' : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [NormedAddCommGroup X']
  [InnerProductSpace ℂ X'] {l : List ((ℝ → ℝ) × (ℝ → ℝ))}
  {M : StandardForm (A.alg gluingInterval).alg} {S : StandardForm (A.alg upperHalf).alg}
  {u : S.space ≃ₗᵢ[ℂ] X} {U : M.space ≃ₗᵢ[ℂ] X}

/-- A vacuum circle lives on any standard form of the upper half. -/
theorem exists_isVacuumCircle (hA : A.IsConformal) (S : StandardForm (A.alg upperHalf).alg) :
    ∃ C R, IsVacuumCircle C S R := by
  obtain ⟨C, S', R', h₁, h₂⟩ := hA.exists_vacuum S
  obtain ⟨W, hW, -, hWr, -⟩ := S.exists_unitary S'
  exact ⟨C, W.trans R', fun x v => (congrArg R' (hW x v)).trans (h₁ x (W v)),
    fun x v => (congrArg R' (hWr x v)).trans (h₂ x (W v))⟩

/-- A canonical unitary of the upper halves, read on two vacuum circles, intertwines them. -/
theorem IsVacuumCircle.isCircleIntertwiner (hA : A.IsConformal) {C : Net.CircleRep A}
    {R : S.space ≃ₗᵢ[ℂ] C.space} (hR : IsVacuumCircle C S R)
    {S' : StandardForm (B.alg upperHalf).alg} {C' : Net.CircleRep B}
    {R' : S'.space ≃ₗᵢ[ℂ] C'.space} (hR' : IsVacuumCircle C' S' R') {α : NetIso A B}
    {W : S.space ≃ₗᵢ[ℂ] S'.space} (hW : IsCanonicalUnitary S S' (α.hom upperHalf) W) :
    IsCircleIntertwiner α C C' (R.symm.trans (W.trans R')) := by
  let Q : C.space ≃ₗᵢ[ℂ] C'.space := R.symm.trans (W.trans R')
  have hQv : ∀ s, Q (R s) = R' (W s) := fun s => congrArg (fun w => R' (W w)) (R.symm_apply_apply s)
  refine isCircleIntertwiner_of_halves hA α (fun x w => ?_) fun y w => ?_
  · obtain ⟨s, rfl⟩ := R.surjective w
    exact (congrArg Q (hR.1 x s).symm).trans ((hQv _).trans ((congrArg R' (hW.1 x s)).trans
      ((hR'.1 _ _).trans (congrArg _ (hQv s).symm))))
  · obtain ⟨s, rfl⟩ := R.surjective w
    let r : Interval.Emb Net.lowerHalf upperHalf := Interval.Emb.reflect 2
      (by norm_num [upperHalf, Net.lowerHalf]) (by norm_num [upperHalf, Net.lowerHalf])
    have hy : A.map Net.toLowerHalf (A.map r y) = y := by
      rw [← A.map_comp, A.map_congr (g := Interval.Emb.id _) (fun t => sub_sub_cancel _ _),
        A.map_id]
    obtain ⟨x, rfl⟩ : ∃ x, y = A.map Net.toLowerHalf x := ⟨_, hy.symm⟩
    rw [α.natural]
    exact (congrArg Q (hR.2 x s).symm).trans ((hQv _).trans ((congrArg R' (hW.right x s)).trans
      ((hR'.2 _ _).trans (congrArg _ (hQv s).symm))))

/-- A vacuum circle carried to a vacuum sector by a unitary from the standard form: a map of
sectors from the identity sector of the circle. -/
theorem IsVacuumCircle.exists_hom (hA : A.IsConformal) {C : Net.CircleRep A}
    {R : S.space ≃ₗᵢ[ℂ] C.space} (hR : IsVacuumCircle C S R)
    {H : Sector (BicolouredNet.identity A) (BicolouredNet.identity A)}
    {u : S.space ≃ₗᵢ[ℂ] H.space} (hul : ∀ x v, u (S.rep x v) = H.toBimodule.left x (u v))
    (hur : ∀ x v, u ((S.right x).unop v) = (H.toBimodule.right x).unop (u v)) :
    ∃ (W : C.identitySector.space ≃ₗᵢ[ℂ] H.space) (g : Sector.Hom C.identitySector H),
      (∀ v, W v = u (R.symm v)) ∧
        g.toCLM = (W.toContinuousLinearEquiv : C.identitySector.space →L[ℂ] H.space) := by
  let W : C.identitySector.space ≃ₗᵢ[ℂ] H.space := R.symm.trans u
  have hWv : ∀ s, W (R s) = u s := fun s => congrArg u (R.symm_apply_apply s)
  let T : C.identitySector.space →L[ℂ] H.space := W.toContinuousLinearEquiv
  have hI : standard.oriented.hi - standard.oriented.lo < 4 := by
    norm_num [BiInterval.oriented, standard]
  let g' : Interval.Emb (standard.reverse.lowerArc (LowerReading.identity A).width_nonneg)
      Net.lowerHalf := (CircleCoordinate.id.translate (2 + (UpperReading.identity A).width)).embTo
    (by norm_num [CircleCoordinate.id, CircleCoordinate.translate, BiInterval.lowerArc, standard,
      BiInterval.reverse, Net.lowerHalf, UpperReading.identity])
    (by norm_num [CircleCoordinate.id, CircleCoordinate.translate, BiInterval.lowerArc, standard,
      BiInterval.reverse, Net.lowerHalf, UpperReading.identity, LowerReading.identity])
  have hright : ∀ y v, C.act Net.lowerHalf Net.lowerHalf_length (A.map Net.toLowerHalf y) v =
      (C.identitySector.toBimodule.right y).unop v := fun y v => by
    refine congrArg (fun P : C.space →L[ℂ] C.space => P v) (Eq.symm ?_)
    refine (C.readSector_lower_standard _ _ _ _ g' (fun _ => rfl) y).trans
      (congrArg (C.act Net.lowerHalf Net.lowerHalf_length) ?_)
    refine (congrArg (A.map g') (A.map_comp _ _ y).symm).trans ((A.map_comp _ _ y).symm.trans
      (A.map_congr (fun t => ?_) y))
    show standard.reverse.sign * (standard.sign * (t : ℝ)) + (2 + 0) = 2 - (t : ℝ)
    simp only [BiInterval.sign, standard, BiInterval.reverse]
    norm_num
    ring
  have hlow : ∀ y, T ∘L C.identitySector.lower _ isLower_standard_reverse y =
      H.lower _ isLower_standard_reverse y ∘L T := fun y => by
    let back : BiInterval.Emb standard.reverse standard :=
      ⟨Interval.Emb.id _, 1, one_pos, fun _ _ => rfl⟩
    have hy : (BicolouredNet.identity A).map standard.flip
        ((BicolouredNet.identity A).map back y) = y :=
      ((BicolouredNet.identity A).map_comp _ _ y).symm.trans
        ((BicolouredNet.identity A).map_id _ y)
    rw [← hy]
    refine ContinuousLinearMap.ext fun v => ?_
    obtain ⟨s, rfl⟩ := R.surjective v
    refine (congrArg W ((hright _ _).symm.trans (hR.2 _ s).symm)).trans ((hWv _).trans ?_)
    exact (hur _ s).trans (congrArg _ (hWv s).symm)
  obtain ⟨g, hg⟩ := Sector.exists_hom_of_halves hA hA hA.isDefect_identity hA.isDefect_identity
    T (fun x => ContinuousLinearMap.ext fun v => by
      obtain ⟨s, rfl⟩ := R.surjective v
      refine (congrArg (fun P : C.space →L[ℂ] C.space => W (P (R s)))
        (C.identitySector_upper standard isUpper_standard hI x)).trans ?_
      refine (congrArg W (hR.1 x s).symm).trans ((hWv _).trans ?_)
      exact (hul x s).trans (congrArg _ (hWv s).symm))
    hlow
  exact ⟨W, g, fun _ => rfl, hg⟩

/-- **Such gap units exist.** -/
theorem exists_isWordGapUnit (hA : A.IsConformal) (h : IsCircleWord l)
    (M : StandardForm (A.alg gluingInterval).alg) (u : S.space ≃ₗᵢ[ℂ] X) :
    ∃ U, IsWordGapUnit l M S u U := by
  obtain ⟨C, R, hR⟩ := exists_isVacuumCircle hA S
  obtain ⟨V, hV⟩ := exists_isWordImplementer C hA h
  obtain ⟨σ, hσ, hσ'⟩ := exists_gluingHom A
  obtain ⟨Z, hZ⟩ := exists_isCanonicalUnitary M S σ hσ
  exact ⟨Z.trans (R.trans ((Unitary.linearIsometryEquiv V).trans (R.symm.trans u))),
    C, R, V, σ, Z, hR, hV, hσ', hZ, fun _ => rfl⟩

/-- **Isomorphisms of nets carry these units to each other.** -/
theorem IsWordGapUnit.natural (hA : A.IsConformal) (h : IsCircleWord l)
    {M' : StandardForm (B.alg gluingInterval).alg} {S' : StandardForm (B.alg upperHalf).alg}
    {u' : S'.space ≃ₗᵢ[ℂ] X'} {U' : M'.space ≃ₗᵢ[ℂ] X'}
    (hU : IsWordGapUnit l M S u U) (hU' : IsWordGapUnit l M' S' u' U') {α : NetIso A B}
    {W₀ : M.space ≃ₗᵢ[ℂ] M'.space}
    (hW₀ : IsCanonicalUnitary M M' (α.hom gluingInterval) W₀) {W : S.space ≃ₗᵢ[ℂ] S'.space}
    (hW : IsCanonicalUnitary S S' (α.hom upperHalf) W) {e : X → X'}
    (he : ∀ w, e (u w) = u' (W w)) (v : M.space) : e (U v) = U' (W₀ v) := by
  obtain ⟨C, R, V, σ, Z, hR, hV, hσ, hZ, hUv⟩ := hU
  obtain ⟨C', R', V', σ', Z', hR', hV', hσ', hZ', hUv'⟩ := hU'
  let Q : C.space ≃ₗᵢ[ℂ] C'.space := R.symm.trans (W.trans R')
  have hQv : ∀ s, Q (R s) = R' (W s) := fun s => congrArg (fun w => R' (W w)) (R.symm_apply_apply s)
  have hQ : IsCircleIntertwiner α C C' Q := hR.isCircleIntertwiner hA hR' hW
  have hσσ : σ'.comp (α.hom gluingInterval) = (α.hom upperHalf).comp σ :=
    NormalStarAlgHom.ext fun y => by
      show σ' (α.hom gluingInterval y) = α.hom upperHalf (σ y)
      rw [hσ, hσ', α.natural]
  obtain ⟨σ₀, hb₀, hσ₀⟩ := exists_gluingHom A
  obtain rfl : σ = σ₀ := NormalStarAlgHom.ext fun y => (hσ y).trans (hσ₀ y).symm
  have hb : Function.Bijective (σ'.comp (α.hom gluingInterval)).toStarAlgHom :=
    hσσ ▸ (α.bijective upperHalf).comp hb₀
  have hZW : Z.trans W = W₀.trans Z' :=
    (show IsCanonicalUnitary M S' (σ'.comp (α.hom gluingInterval)) (Z.trans W) from
      hσσ ▸ hZ.trans hW).unique hb (hW₀.trans hZ')
  have hN := hV.natural hQ h hV' (R (Z v))
  obtain ⟨s, hs⟩ := R.surjective ((V : C.space →L[ℂ] C.space) (R (Z v)))
  rw [hUv, hUv', ← hs, R.symm_apply_apply, he]
  rw [← hs, hQv, hQv, show W (Z v) = Z' (W₀ v) from DFunLike.congr_fun hZW v] at hN
  rw [← hN, R'.symm_apply_apply]

/-- **These units are unique.** -/
theorem IsWordGapUnit.unique (hA : A.IsConformal) (h : IsCircleWord l) {U₁ : M.space ≃ₗᵢ[ℂ] X}
    (hU : IsWordGapUnit l M S u U) (hU₁ : IsWordGapUnit l M S u U₁) : U = U₁ :=
  LinearIsometryEquiv.ext (hU.natural hA h hU₁ (α := NetIso.id A)
    (W₀ := LinearIsometryEquiv.refl ℂ _) (isCanonicalUnitary_id M)
    (W := LinearIsometryEquiv.refl ℂ _) (isCanonicalUnitary_id S) (e := id) fun _ => rfl)

/-- What an implementer on a vacuum circle gives to a unit made with it: a map of sectors to the
vacuum sector and the moved standard form. -/
theorem IsWordGapUnit.exists_moved (hA : A.IsConformal) (h : IsCircleWord l)
    {H : Sector (BicolouredNet.identity A) (BicolouredNet.identity A)}
    {u : S.space ≃ₗᵢ[ℂ] H.space} {U : M.space ≃ₗᵢ[ℂ] H.space}
    (hul : ∀ x v, u (S.rep x v) = H.toBimodule.left x (u v))
    (hur : ∀ x v, u ((S.right x).unop v) = (H.toBimodule.right x).unop (u v))
    (hU : IsWordGapUnit l M S u U) :
    ∃ (C : Net.CircleRep A) (W : C.identitySector.space ≃ₗᵢ[ℂ] H.space)
      (g : Sector.Hom C.identitySector H) (U₀ : S.space ≃ₗᵢ[ℂ] C.space)
      (Z : M.space ≃ₗᵢ[ℂ] S.space),
      g.toCLM = (W.toContinuousLinearEquiv : C.identitySector.space →L[ℂ] H.space) ∧
        (∀ {J : Interval} (hJ : J.hi - J.lo < 4) (f : Interval.Emb upperHalf J),
          (∀ t, (f t : ℝ) = wordFun l t) → ∀ x v,
            U₀ (S.rep x v) = C.act J hJ (A.map f x) (U₀ v)) ∧
        (∀ {J : Interval} (hJ : J.hi - J.lo < 4) (f : Interval.Emb upperHalf J),
          (∀ t, (f t : ℝ) = wordFun l (2 - t)) → ∀ x v,
            U₀ ((S.right x).unop v) = C.act J hJ (A.map f x) (U₀ v)) ∧
        (∀ y v, Z (M.rep y v) =
          S.rep (A.map (Interval.affine gluingInterval upperHalf) y) (Z v)) ∧
        (∀ y v, Z ((M.right y).unop v) =
          (S.right (A.map (Interval.affine gluingInterval upperHalf) y)).unop (Z v)) ∧
        U = Z.trans (U₀.trans W) := by
  obtain ⟨C, R, V, σ, Z, hR, hV, hσ, hZ, hUv⟩ := hU
  obtain ⟨W, g, hW, hg⟩ := hR.exists_hom hA hul hur
  let U₀ : S.space ≃ₗᵢ[ℂ] C.space := R.trans (Unitary.linearIsometryEquiv V)
  have hi : C.Implements V (wordFun l) := hV.implements h
  have hmove : ∀ {J J' : Interval} (hJ : J.hi - J.lo < 4) (hJ' : J'.hi - J'.lo < 4)
      (f : Interval.Emb J J'), (∀ t, (f t : ℝ) = wordFun l t) → ∀ x w,
        (V : C.space →L[ℂ] C.space) (C.act J hJ x w) =
          C.act J' hJ' (A.map f x) ((V : C.space →L[ℂ] C.space) w) := fun hJ hJ' f hf x w =>
    DFunLike.congr_fun (implements_mul hi hJ hJ' f hf x) w
  refine ⟨C, W, g, U₀, Z, hg, fun {J} hJ f hf x v => ?_, fun {J} hJ f hf x v => ?_,
    fun y v => (hZ.1 y v).trans (congrArg (fun z => S.rep z (Z v)) (hσ y)),
    fun y v => (hZ.right y v).trans (congrArg (fun z => (S.right z).unop (Z v)) (hσ y)),
    LinearIsometryEquiv.ext fun v => (hUv v).trans (hW _).symm⟩
  · exact (congrArg (V : C.space →L[ℂ] C.space) (hR.1 x v)).trans
      (hmove _ hJ f hf x (R v))
  · let r : Interval.Emb Net.lowerHalf upperHalf := Interval.Emb.reflect 2
      (by norm_num [upperHalf, Net.lowerHalf]) (by norm_num [upperHalf, Net.lowerHalf])
    refine (congrArg (V : C.space →L[ℂ] C.space) (hR.2 x v)).trans
      ((hmove _ hJ (f.comp r) (fun t => (hf (r t)).trans
        (congrArg (wordFun l) (sub_sub_cancel (2 : ℝ) (t : ℝ)))) _ (R v)).trans ?_)
    have e : ∀ t, (((f.comp r).comp Net.toLowerHalf) t : ℝ) = f t := fun t =>
      congrArg (fun s => (f s : ℝ)) (Subtype.ext (sub_sub_cancel (2 : ℝ) (t : ℝ)))
    rw [← A.map_comp, A.map_congr e]
    rfl

/-- **They are gap units**, for the collapses that the product of commutators reads as. -/
theorem IsWordGapUnit.isGapUnit (hA : A.IsConformal) (h : IsCircleWord l) {c d : ℝ → ℝ}
    (hlin : ∀ t ∈ Icc (1 : ℝ) 3, wordFun l t = (2 * t - 1) / 3)
    (hinv : ∀ x ∈ Icc (-1 : ℝ) (1 / 3), wordFun l (3 / 2 * (c (x - 2 / 3) + 1)) = x)
    (hinv' : ∀ x ∈ Icc (-(7 / 3) : ℝ) (-1), wordFun l (3 / 2 * (-1 - d (-x - 8 / 3))) = x)
    {H : Sector (BicolouredNet.identity A) (BicolouredNet.identity A)}
    {u : S.space ≃ₗᵢ[ℂ] H.space} {U : M.space ≃ₗᵢ[ℂ] H.space}
    (hul : ∀ x v, u (S.rep x v) = H.toBimodule.left x (u v))
    (hur : ∀ x v, u ((S.right x).unop v) = (H.toBimodule.right x).unop (u v))
    (hU : IsWordGapUnit l M S u U) : IsGapUnit c d M U := by
  obtain ⟨C, W, g, U₀, Z, hg, hl', hr', hZl, hZr, rfl⟩ := hU.exists_moved hA h hul hur
  exact isGapUnit_of_unitary (isCircleDiffeo_wordFun h) hlin hinv hinv' g hg hl' hr' hZl hZr

/-- **They are right gap units**, when the turned product of commutators reads as two collapses. -/
theorem IsWordGapUnit.isGapUnitRight (hA : A.IsConformal) (h : IsCircleWord l) {c d : ℝ → ℝ}
    (hlin : ∀ t ∈ Icc (1 : ℝ) 3, -wordFun l (2 - t) = (2 * t - 1) / 3)
    (hinv : ∀ x ∈ Icc (-1 : ℝ) (1 / 3), -wordFun l (2 - 3 / 2 * (c (x - 2 / 3) + 1)) = x)
    (hinv' : ∀ x ∈ Icc (-(7 / 3) : ℝ) (-1),
      -wordFun l (2 - 3 / 2 * (-1 - d (-x - 8 / 3))) = x)
    {H : Sector (BicolouredNet.identity A) (BicolouredNet.identity A)}
    {u : S.space ≃ₗᵢ[ℂ] H.space} {U : M.space ≃ₗᵢ[ℂ] H.space}
    (hul : ∀ x v, u (S.rep x v) = H.toBimodule.left x (u v))
    (hur : ∀ x v, u ((S.right x).unop v) = (H.toBimodule.right x).unop (u v))
    (hU : IsWordGapUnit l M S u U) : IsGapUnitRight c d M U := by
  obtain ⟨C, W, g, U₀, Z, hg, hl', hr', hZl, hZr, rfl⟩ := hU.exists_moved hA h hul hur
  have e : ∀ t, -(fun t => -wordFun l (2 - t)) (2 - t) = wordFun l t := fun t => by
    simp only [neg_neg, sub_sub_cancel]
  exact isGapUnitRight_of_unitary (Φ := fun t => -wordFun l (2 - t))
    (isCircleDiffeo_turn (isCircleDiffeo_wordFun h)) hlin hinv hinv' g hg
    (fun hJ f hf => hl' hJ f fun t => (hf t).trans (e _))
    (fun hJ f hf => hr' hJ f fun t => (hf t).trans (e _)) hZl hZr

end FieldTheoryResults.ConformalNets
