/-
The corner of the second sector of the triangle identity.
-/
import Canon.Lemmas.ConformalNet.Dual.OuterFusion
import Canon.Lemmas.ConformalNet.Dual.TriangleCoordinate
import Canon.Lemmas.ConformalNet.Dual.TriangleTransport
import Canon.Lemmas.ConformalNet.Dual.TriangleFirst
import Canon.Lemmas.VonNeumann.AdjunctionExpectation

/-!
# The corner of the second sector of the triangle

A projection of the algebra of the two inner arcs that cuts out of the glued folded circles a
copy of the vacuum, the two outer arcs acting as its two halves, cuts out of the second sector of
the triangle identity a copy of the vacuum sector of the evaluation, the lower half read through
a collapse.

## Main results

* `ConformalNet.Net.CircleRep.exists_moves`: arcs moved by a diffeomorphism.
* `ConformalNet.Net.IsEvaluation.exists_triangleCorner`: the copy.
-/

open Set VonNeumannAlgebra
open scoped NNReal

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

open BiInterval (standard isUpper_standard isLower_standard_reverse)

/-- What intertwines two representations on the two factors of an algebra identified with a tensor
product intertwines them. -/
theorem comp_eq_comp_of_factors {R M N : VonNeumannAlgCat.{0}} {G G' : Type}
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    [NormedAddCommGroup G'] [InnerProductSpace ℂ G'] [CompleteSpace G']
    (e : NormalStarAlgHom R.alg (spatialTensor M.alg N.alg))
    (he : Function.Bijective e.toStarAlgHom)
    {f : R.Elements →⋆ₐ[ℂ] (G →L[ℂ] G)} {g : R.Elements →⋆ₐ[ℂ] (G' →L[ℂ] G')}
    (hf : IsNormalMap fun z => f z) (hg : IsNormalMap fun z => g z) (V : G →L[ℂ] G')
    (hl : ∀ z x, e z = leftFactor _ x → V ∘L f z = g z ∘L V)
    (hr : ∀ z y, e z = rightFactor _ y → V ∘L f z = g z ∘L V) (z : R.Elements) :
    V ∘L f z = g z ∘L V := by
  obtain ⟨ι, hι, hι'⟩ := e.exists_inverse he
  have hforth : ∀ w, e (ι w) = w := fun w => congrArg (fun f => f w) hι'
  rw [← (show ι (e z) = z from congrArg (fun f => f z) hι)]
  refine IsNormalMap.comp_eq_comp_of_generators (Q := spatialTensor M.alg N.alg) le_rfl
    (f.comp ι.toStarAlgHom) (g.comp ι.toStarAlgHom) (hf.comp ι) (hg.comp ι) V ?_ (e z)
  rintro _ (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
  · refine ⟨leftFactor N.alg ⟨x, hx⟩, rfl, hl _ ⟨x, hx⟩ (hforth _), ?_⟩
    rw [star_leftFactor]
    exact hl _ (star ⟨x, hx⟩) (hforth _)
  · refine ⟨rightFactor M.alg ⟨y, hy⟩, rfl, hr _ ⟨y, hy⟩ (hforth _), ?_⟩
    rw [star_rightFactor]
    exact hr _ (star ⟨y, hy⟩) (hforth _)

namespace Net

/-- **Arcs moved by a diffeomorphism.** A unitary carries the action along an embedding to that
along any embedding with the moved points, up to one turn. -/
theorem CircleRep.exists_moves {A : Net} (C : CircleRep A) (hA : A.IsConformal) {Ψ : ℝ → ℝ}
    (hΨ : IsCircleDiffeo Ψ) :
    ∃ VI : C.space ≃ₗᵢ[ℂ] C.space,
      ∀ {P₀ P L : Interval} (hP : P.hi - P.lo < 4) (hL : L.hi - L.lo < 4)
        (a : Interval.Emb P₀ P) (g : Interval.Emb P₀ L),
        ((∀ t, Ψ (a t) = g t) ∨ ∀ t, Ψ (a t) = g t + 4) → ∀ x v,
          VI (C.act P hP (A.map a x) v) = C.act L hL (A.map g x) (VI v) := by
  obtain ⟨V, hV⟩ := C.exists_implements hA hΨ
  refine ⟨Unitary.linearIsometryEquiv V, fun {P₀ P L} hP hL a g h x v => ?_⟩
  let P' : Interval := ⟨Ψ P.lo, Ψ P.hi, hΨ.strictMono P.lt⟩
  have hP' : P'.hi - P'.lo < 4 := by
    show Ψ P.hi - Ψ P.lo < 4
    linarith [hΨ.strictMono (show P.hi < P.lo + 4 by linarith), hΨ.map_add_four P.lo]
  let ψ : Interval.Emb P P' := Interval.Emb.ofFun Ψ hΨ.contDiff
    (fun t _ => (hΨ.deriv_pos t).ne')
    fun t ht => ⟨hΨ.strictMono.monotone ht.1, hΨ.strictMono.monotone ht.2⟩
  have e : C.act P' hP' (A.map (ψ.comp a) x) = C.act L hL (A.map g x) := by
    rcases h with h | h
    · exact C.act_map_eq hL hP' g (ψ.comp a) h x
    · exact C.act_map_eq_add_four hL hP' g (ψ.comp a) h x
  rw [← e, A.map_comp, ← hV hP hP' ψ (fun _ => rfl)]
  show (V : C.space →L[ℂ] C.space) (C.act P hP (A.map a x) v) = _
  rw [mul_apply_eq_comp, mul_apply_eq_comp]
  exact congrArg (fun w => (V : C.space →L[ℂ] C.space) (C.act P hP (A.map a x) w))
    (DFunLike.congr_fun (Unitary.star_mul_self_of_mem V.2) v).symm

namespace IsEvaluation

variable {A T : Net} {τ : TensorProduct A A.reverse T} {r : BicolouredNet T trivial}
  {s : BicolouredNet trivial T} (hr : IsEvaluation τ r) (hs : IsCoevaluation τ.swap s)
  {F₁ : BicolouredNet T T}
  (tp : BicolouredNet.TensorProduct (TensorUnit.unitRight T) (TensorUnit.unitLeft T) r s F₁)
  (hA : A.IsConformal) (C : CircleRep A)
  (hu : UnitsStandard (TensorUnit.unitRight T) (TensorUnit.unitLeft T))

/-- **The corner of the second sector.** If `e` cuts out of the glued folded circles a copy `Jc`
of the vacuum, the first outer arc acting as its upper and the second as its lower half, then the
image of `e` cuts out of the second sector of the triangle a copy of the vacuum sector of the
evaluation, its lower half read through the collapse `c`. -/
theorem exists_triangleCorner (hT : T.IsConformal) (hD : r.IsDefect)
    (hV : ∃ K : Sector r r, K.IsVacuum)
    (G₀ : Sector.Gluing (hs.vacuumSector hA C) (hr.vacuumSector hA C))
    {M : VonNeumannAlgebra G₀.space} {Gc : BicolouredNet trivial trivial}
    {θ : ∀ I, M.toStarSubalgebra →ₗ[ℂ] (Gc.alg I).Elements}
    {θ' : ∀ I, (Gc.alg I).Elements →ₗ[ℂ] M.toStarSubalgebra} (φG : BicolouredNet.Fusion s r Gc)
    (hθ : ∀ I, IsOrientedHom (M := ⟨G₀.space, M⟩) (I.positive = true) (θ I))
    (h₁ : ∀ I x, θ' I (θ I x) = x) (h₂ : ∀ I x, θ I (θ' I x) = x)
    (hfirst : ∀ x, G₀.ActsOnFirst
      ((hs.vacuumSector hA C).upper _ BiInterval.isUpper_leftPart x)
      (θ' _ (φG.left standard x)).1)
    (hsecond : ∀ y, G₀.ActsOnSecond
      ((hr.vacuumSector hA C).upper _ BiInterval.isUpper_rightPart y)
      (θ' _ (φG.right standard y)).1)
    (hgen : M.IsGeneratedBy (Set.range (fun x => (θ' _ (φG.left standard x)).1) ∪
      Set.range fun y => (θ' _ (φG.right standard y)).1))
    {Q : BicolouredNet T trivial}
    (tpQ : BicolouredNet.TensorProduct (TensorUnit.unitRight T) (TensorUnit.unitLeft trivial) r Gc
        Q)
    (b : BicolouredNet.Fusion F₁ r Q)
    (hb₁ : ∀ z x, tp.iso standard.leftPart z = leftFactor _ x →
      tpQ.iso standard (b.left standard z) =
        leftFactor _ (r.map (standard.leftPartIncl BiInterval.third_le_standard_hi) x))
    (hb₂ : ∀ z y, tp.iso standard.leftPart z = rightFactor _ y →
      tpQ.iso standard (b.left standard z) = rightFactor _ (φG.left standard y))
    (hb₃ : ∀ y, tpQ.iso standard (b.right standard y) = rightFactor _ (φG.right standard y))
    {U₂ : Sector Q (r.padded unitGap 0)}
    (hU₂ : Sector.HasFusedHalves b (BicolouredNet.leftUnitFusion hT hD hV)
      (counitSector hr hs tp hA C hu) (hr.vacuumSector hA C) U₂)
    {c : ℝ → ℝ} (hc : IsPadCollapse unitGap 0 c)
    (e : M.toStarSubalgebra) (Jc : C.space →ₗᵢ[ℂ] G₀.space)
    (hJc : ∀ v, (e.1 : G₀.space →L[ℂ] G₀.space) v = v ↔ v ∈ Set.range Jc)
    (hW₁ : ∀ g : Interval.Emb outerArc upperHalf, (∀ t, (g t : ℝ) = 3 * ((t : ℝ) - 2)) →
      ∀ y (S : G₀.space →L[ℂ] G₀.space),
        G₀.ActsOnFirst (C.act outerArc outerArc_length y) S →
          ∀ v, S (Jc v) = Jc (C.act upperHalf upperHalf_length (A.map g y) v))
    (hW₂ : ∀ g : Interval.Emb outerArc lowerHalf, (∀ t, (g t : ℝ) = 3 * (t : ℝ) - 4) →
      ∀ y (S : G₀.space →L[ℂ] G₀.space),
        G₀.ActsOnSecond (C.act outerArc outerArc_length y) S →
          ∀ v, S (Jc v) = Jc (C.act lowerHalf lowerHalf_length (A.map g y) v)) :
    ∃ J : C.space →ₗᵢ[ℂ] U₂.space,
      (∀ z, tpQ.iso standard z = rightFactor _ (θ standard e) →
        ∀ v, U₂.upper standard isUpper_standard z v = v ↔ v ∈ Set.range J) ∧
      (∀ z x, tpQ.iso standard z = leftFactor _ x → ∀ v,
        U₂.upper standard isUpper_standard z (J v) =
          J ((hr.vacuumSector hA C).upper standard isUpper_standard x v)) ∧
      ∀ cr : BiInterval.Emb (standard.reverse.pad unitGap 0) standard.reverse,
        (∀ x, (cr.toFun x : ℝ) = c x) → ∀ w v,
          U₂.lower standard.reverse isLower_standard_reverse w (J v) =
            J ((hr.vacuumSector hA C).lower standard.reverse isLower_standard_reverse
              (r.map cr w) v) := by
  obtain ⟨D, Ut, hDd, haff, hx₁, hUl, hUr, hy₁, hy₂, hy₃⟩ :=
    exists_triangleTransport hr hs tp hA C hu hT hD hV G₀ b hU₂
  obtain ⟨Ψ, hΨ, hΨblack, hΨwhite, hΨup, hΨfst, hΨsnd⟩ := exists_triangleCoordinate hDd haff hc
  obtain ⟨VI, hmove⟩ := C.exists_moves hA hΨ
  -- an operator of the sector on a vector of the gluing
  have hop : ∀ (op : U₂.space →L[ℂ] U₂.space) (p : G₀.space),
      op (Ut p) = Ut (Ut.symm.conjStarAlgEquiv op p) := fun op p =>
    (Ut.apply_symm_apply _).symm
  -- the two coordinates of the outer arcs
  let g₁ : Interval.Emb outerArc upperHalf := Interval.Emb.ofFun (fun t => 3 * (t - 2))
    (contDiff_const.mul (contDiff_id.sub contDiff_const)) (fun t _ => by simp) fun t ht => by
      obtain ⟨a₁, a₂⟩ : (5 / 3 : ℝ) ≤ t ∧ t ≤ 7 / 3 := ht
      exact ⟨show (-1 : ℝ) ≤ 3 * (t - 2) by linarith, show 3 * (t - 2) ≤ (1 : ℝ) by linarith⟩
  let g₂ : Interval.Emb outerArc lowerHalf := Interval.Emb.ofFun (fun t => 3 * t - 4)
    ((contDiff_const.mul contDiff_id).sub contDiff_const) (fun t _ => by simp) fun t ht => by
      obtain ⟨a₁, a₂⟩ : (5 / 3 : ℝ) ≤ t ∧ t ≤ 7 / 3 := ht
      exact ⟨show (1 : ℝ) ≤ 3 * t - 4 by linarith, show 3 * t - 4 ≤ (3 : ℝ) by linarith⟩
  -- the straightened halved circle covers the outer arc
  have hD₁ : D (7 / 6) = -5 / 3 := by rw [haff _ le_rfl (by norm_num)]; norm_num
  have hD₂ : D (-7 / 6) = -7 / 3 := by
    have h := hDd.map_add_four (-7 / 6)
    rw [show (-7 / 6 : ℝ) + 4 = 17 / 6 by norm_num, haff _ (by norm_num) le_rfl] at h
    linarith
  let fD : ∀ (J : Interval), -7 / 6 ≤ J.lo → J.hi ≤ 7 / 6 → Interval.Emb J outerArc :=
    fun J a₁ a₂ => Interval.Emb.ofFun (fun t => D t + 4) (hDd.contDiff.add contDiff_const)
      (fun t _ => by rw [deriv_add_const]; exact (hDd.deriv_pos t).ne') fun t ht => by
        have e₁ := hDd.strictMono.monotone (a₁.trans ht.1)
        have e₂ := hDd.strictMono.monotone (ht.2.trans a₂)
        rw [hD₂] at e₁
        rw [hD₁] at e₂
        exact ⟨show (5 / 3 : ℝ) ≤ D t + 4 by linarith, show D t + 4 ≤ (7 / 3 : ℝ) by linarith⟩
  have hfirst' : ∀ (X : (A.alg outerArc).Elements) (op : U₂.space →L[ℂ] U₂.space),
      G₀.ActsOnFirst (C.act outerArc outerArc_length X) (Ut.symm.conjStarAlgEquiv op) →
        ∀ v, op (Ut (Jc v)) = Ut (Jc (C.act upperHalf upperHalf_length (A.map g₁ X) v)) :=
    fun X op h v => by rw [hop, hW₁ g₁ (fun _ => rfl) X _ h v]
  let J : C.space →ₗᵢ[ℂ] U₂.space :=
    Ut.toLinearIsometry.comp (Jc.comp VI.toLinearIsometry)
  refine ⟨J, fun z hz v => ?_, fun z x hz v => ?_, fun cr hcr => ?_⟩
  -- the fixed vectors
  · obtain ⟨p, rfl⟩ : ∃ q, Ut q = v := ⟨Ut.symm v, Ut.apply_symm_apply v⟩
    rw [upper_boundary_eq hr hs tp hA C φG hθ h₁ h₂ hfirst hsecond hgen tpQ b hb₂ hb₃ Ut hUl hUr
      z e hz p, Ut.injective.eq_iff, hJc]
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨VI.symm w, congrArg (fun u => Ut (Jc u)) (VI.apply_symm_apply w)⟩
    · rintro ⟨w, hw⟩
      exact ⟨VI w, Ut.injective hw⟩
  -- the upper half
  · obtain ⟨ιr, hιsur, -, -, hιstd⟩ := hr.exists_leftPart_iso
    obtain ⟨x, rfl⟩ := hιsur standard x
    obtain ⟨w, hw⟩ := (tp.bijective standard.leftPart).2 (leftFactor _ x)
    obtain rfl : z = b.left standard w := (tpQ.bijective standard).1
      (hz.trans ((congrArg (leftFactor _) (hιstd x)).trans (hb₁ w x hw).symm))
    have hlo : standard.leftPart.mirrorWhite.oriented.lo = -1 :=
      BiInterval.mirrorWhite_oriented_lo _
    have hhi : standard.leftPart.mirrorWhite.oriented.hi = 1 :=
      (BiInterval.mirrorWhite_oriented_hi _).trans (neg_neg 1)
    refine (hfirst' _ _ (hx₁ w x hw (fD _ (by rw [Interval.halved_lo, hlo]; norm_num)
        (by rw [Interval.halved_hi, hhi]; norm_num)) fun _ => rfl) (VI v)).trans ?_
    refine Eq.trans ?_ (congrArg (fun X : C.space →L[ℂ] C.space => J (X v))
      ((congrArg ((hr.vacuumSector hA C).upper standard isUpper_standard) (hιstd x)).trans
        ((hr.vacuumSector hA C).upper_incl BiInterval.isUpper_leftPart isUpper_standard _ _
          x))).symm
    refine congrArg (fun u => Ut (Jc u)) ?_
    show _ = VI (C.act _ _ (hr.fold standard.leftPart x) v)
    rw [← A.map_comp, ← A.map_comp]
    refine ((congrArg (fun X => VI (C.act _ _ X v)) (A.map_id _ _).symm).trans
      (hmove _ upperHalf_length (Interval.Emb.id _) _ (Or.inl fun t => ?_) _ v)).symm
    show Ψ t = 3 * (D ((t : ℝ) / 2 + 0) + 4 - 2)
    rw [hΨup t ⟨hlo ▸ t.2.1, hhi ▸ t.2.2⟩, add_zero]
    ring
  -- the lower half
  let dl := BicolouredNet.leftUnitFusion hT hD hV
  let π₁ : ((r.padded unitGap 0).alg standard.reverse).Elements →⋆ₐ[ℂ]
      (C.space →L[ℂ] C.space) :=
    compHom ((hr.vacuumSector hA C).lower standard.reverse isLower_standard_reverse) (r.map cr)
      (r.map_oriented cr) rfl
  have hπ₁ : IsNormalMap fun w => π₁ w := isNormalMap_comp (φ := fun w => r.map cr w)
    (π := fun z => (hr.vacuumSector hA C).lower standard.reverse isLower_standard_reverse z)
    (r.map_oriented cr).normal ((hr.vacuumSector hA C).lower_normal _ _)
  let Jl : C.space →L[ℂ] U₂.space := J.toContinuousLinearMap
  -- the identity of `T`
  have hleft : ∀ x, Jl ∘L π₁ (dl.left standard.reverse x) =
      U₂.lower standard.reverse isLower_standard_reverse (dl.left standard.reverse x) ∘L Jl := by
    have hlo : standard.reverse.leftPart.oriented.lo = -(1 / 3) :=
      BiInterval.isLower_leftPart.oriented_lo
    have hhi : standard.reverse.leftPart.oriented.hi = 1 :=
      BiInterval.isLower_leftPart.oriented_hi.trans (neg_neg 1)
    have hlo' : standard.reverse.leftPart.oriented.reverse.lo = -1 := congrArg Neg.neg hhi
    have hhi' : standard.reverse.leftPart.oriented.reverse.hi = 1 / 3 :=
      (congrArg Neg.neg hlo).trans (neg_neg _)
    have hs₁ : standard.reverse.mirrorWhite.sign = -1 :=
      BiInterval.sign_of_negative (I := standard.reverse.mirrorWhite) rfl
    have hs₂ : standard.reverse.leftPart.sign = -1 :=
      BiInterval.sign_of_negative (I := standard.reverse.leftPart) rfl
    refine comp_eq_comp_of_factors (τ.iso standard.reverse.leftPart.oriented) (τ.bijective _)
      (f := π₁.comp (dl.left standard.reverse).toStarAlgHom)
      (g := (U₂.lower standard.reverse isLower_standard_reverse).comp
        (dl.left standard.reverse).toStarAlgHom)
      (hπ₁.comp (dl.left standard.reverse)) ((U₂.lower_normal _ _).comp (dl.left standard.reverse))
      Jl (fun x u hx => ?_) (fun x u hx => ?_)
    · obtain rfl : x = τ.first _ u := (τ.bijective _).1 (hx.trans (τ.iso_first _ u).symm)
      refine ContinuousLinearMap.ext fun v => Eq.trans ?_ (hfirst' _ _ (hy₁ u
        (fD _ (by rw [Interval.halved_lo, hlo]; norm_num)
          (by rw [Interval.halved_hi, hhi]; norm_num)) fun _ => rfl) (VI v)).symm
      refine congrArg (fun w => Ut (Jc w)) ?_
      show VI ((hr.vacuumSector hA C).lower _ isLower_standard_reverse
        (r.map cr (r.white standard.reverse.leftUnit (τ.first _ u))) v) = _
      rw [← r.map_white]
      show VI (C.act _ _ (A.map (Interval.toShifted _ 2) (hr.fold standard.reverse
        (r.white (cr.compWhite standard.reverse.leftUnit) (τ.first _ u)))) v) = _
      rw [hr.fold_white_first, ← A.map_comp, ← A.map_comp, ← A.map_comp]
      refine hmove _ upperHalf_length _ _ (Or.inr fun t => ?_) u v
      show Ψ (standard.reverse.mirrorWhite.sign *
        (cr.toFun (standard.reverse.leftUnit.toFun t) : ℝ) + 2) =
          3 * (D ((t : ℝ) / 2 + -1) + 4 - 2) + 4
      rw [hcr]
      show Ψ (standard.reverse.mirrorWhite.sign *
        c (standard.reverse.leftPart.sign * (t : ℝ) + -(unitGap : ℝ)) + 2) = _
      rw [hs₁, hs₂, coe_unitGap, show -1 * (t : ℝ) + -(2 / 3) = -t - 2 / 3 by ring,
        show -1 * c (-(t : ℝ) - 2 / 3) + 2 = 2 - c (-t - 2 / 3) by ring,
        hΨfst t ⟨hlo ▸ t.2.1, hhi ▸ t.2.2⟩, ← sub_eq_add_neg]
      ring
    · obtain rfl : x = τ.second _ u := (τ.bijective _).1 (hx.trans (τ.iso_second _ u).symm)
      refine ContinuousLinearMap.ext fun v => Eq.trans ?_ (hfirst' _ _ (hy₂ u
        (fD _ (by rw [Interval.halved_lo, hlo']; norm_num)
          (by rw [Interval.halved_hi, hhi']; norm_num)) fun _ => rfl) (VI v)).symm
      refine congrArg (fun w => Ut (Jc w)) ?_
      show VI ((hr.vacuumSector hA C).lower _ isLower_standard_reverse
        (r.map cr (r.white standard.reverse.leftUnit (τ.second _ u))) v) = _
      rw [← r.map_white]
      show VI (C.act _ _ (A.map (Interval.toShifted _ 2) (hr.fold standard.reverse
        (r.white (cr.compWhite standard.reverse.leftUnit) (τ.second _ u)))) v) = _
      refine (congrArg (fun X => VI (C.act _ _ (A.map (Interval.toShifted _ 2) X) v))
        (hr.fold_white_second _ u)).trans ?_
      refine (congrArg (fun X => VI (C.act _ _ X v)) (A.map_comp _ _ u).symm).trans ?_
      refine Eq.trans ?_ (congrArg (fun X => C.act upperHalf upperHalf_length X (VI v))
        ((congrArg (A.map g₁) (A.map_comp _ _ u).symm).trans (A.map_comp g₁ _ u).symm)).symm
      refine hmove _ upperHalf_length _ _ (Or.inl fun t => ?_) u v
      show Ψ (standard.reverse.mirrorWhite.sign *
        -(cr.toFun (standard.reverse.leftUnit.toFun ⟨-(t : ℝ), _⟩) : ℝ) + 2) =
          3 * (D ((t : ℝ) / 2 + 1) + 4 - 2)
      rw [hcr]
      show Ψ (standard.reverse.mirrorWhite.sign *
        -c (standard.reverse.leftPart.sign * -(t : ℝ) + -(unitGap : ℝ)) + 2) = _
      rw [hs₁, hs₂, coe_unitGap, show -1 * -(t : ℝ) + -(2 / 3) = t - 2 / 3 by ring,
        show -1 * -c ((t : ℝ) - 2 / 3) + 2 = 2 + c (t - 2 / 3) by ring,
        hΨsnd t ⟨hlo' ▸ t.2.1, hhi' ▸ t.2.2⟩]
      ring
  -- the rest of the evaluation
  have hright : ∀ y, Jl ∘L π₁ (dl.right standard.reverse y) =
      U₂.lower standard.reverse isLower_standard_reverse (dl.right standard.reverse y) ∘L Jl :=
    fun y => ContinuousLinearMap.ext fun v => by
    have hlo : standard.reverse.rightPart.mirrorWhite.oriented.lo = -(1 / 3) :=
      BiInterval.mirrorWhite_oriented_lo _
    have hhi : standard.reverse.rightPart.mirrorWhite.oriented.hi = 1 / 3 :=
      (BiInterval.mirrorWhite_oriented_hi _).trans (neg_neg _)
    let i : Interval.Emb (standard.reverse.rightPart.mirrorWhite.oriented.shifted 2) outerArc :=
      Interval.Emb.incl
        (show (5 / 3 : ℝ) ≤ standard.reverse.rightPart.mirrorWhite.oriented.lo + 2 by
          rw [hlo]; norm_num)
        (show standard.reverse.rightPart.mirrorWhite.oriented.hi + 2 ≤ (7 / 3 : ℝ) by
          rw [hhi]; norm_num)
    have hlen : (standard.reverse.rightPart.mirrorWhite.oriented.shifted 2).hi -
        (standard.reverse.rightPart.mirrorWhite.oriented.shifted 2).lo < 4 :=
      Interval.shifted_length (by rw [hlo, hhi]; norm_num)
    have hK : (hr.vacuumSector hA C).lower _ BiInterval.isLower_rightPart y =
        C.act outerArc outerArc_length (A.map i
          (A.map (Interval.toShifted _ 2) (hr.fold standard.reverse.rightPart y))) :=
      (C.act_incl hlen outerArc_length i (fun _ => rfl) _).symm
    have h := hy₃ y
    rw [hK] at h
    refine Eq.trans ?_ ((hop _ _).trans (congrArg Ut (hW₂ g₂ (fun _ => rfl) _ _ h (VI v)))).symm
    refine congrArg (fun w => Ut (Jc w)) ?_
    show VI ((hr.vacuumSector hA C).lower _ isLower_standard_reverse
      (r.map cr (r.map standard.reverse.rightIncl y)) v) = _
    show VI (C.act _ _ (A.map (Interval.toShifted _ 2) (hr.fold standard.reverse _)) v) = _
    rw [← r.map_comp, hr.fold_map, ← A.map_comp, ← A.map_comp, ← A.map_comp]
    refine hmove _ lowerHalf_length _ _ (Or.inl fun t => ?_) _ v
    show Ψ (standard.reverse.mirrorWhite.sign *
      ((cr.comp standard.reverse.rightIncl).whiteDouble.toFun
        (standard.reverse.rightPart.mirrorWhite.ofOriented t) : ℝ) + 2) =
        3 * ((t : ℝ) + 2) - 4
    rw [BiInterval.sign_of_negative (I := standard.reverse.mirrorWhite) rfl,
      show 3 * ((t : ℝ) + 2) - 4 = 3 * (t : ℝ) + 2 by ring]
    have ht : (standard.reverse.rightPart.mirrorWhite.ofOriented t : ℝ) = -t := by
      show standard.reverse.rightPart.mirrorWhite.sign * (t : ℝ) = -t
      rw [BiInterval.sign_of_negative (I := standard.reverse.rightPart.mirrorWhite) rfl,
        neg_one_mul]
    show Ψ (-1 * (ite ((standard.reverse.rightPart.mirrorWhite.ofOriented t : ℝ) ≤ 0)
      (cr.toFun _ : ℝ) (-(cr.toFun _ : ℝ))) + 2) = _
    rw [hcr]
    show Ψ (-1 * (ite ((standard.reverse.rightPart.mirrorWhite.ofOriented t : ℝ) ≤ 0)
      (c (-|(standard.reverse.rightPart.mirrorWhite.ofOriented t : ℝ)|))
      (-c (-|(standard.reverse.rightPart.mirrorWhite.ofOriented t : ℝ)|))) + 2) = _
    rw [ht, abs_neg]
    split_ifs with h
    · rw [abs_of_nonneg (neg_nonpos.1 h),
        show -1 * c (-(t : ℝ)) + 2 = 2 - c (-(t : ℝ)) by ring]
      exact hΨblack _ ⟨neg_nonpos.1 h, hhi ▸ t.2.2⟩
    · have h' : (t : ℝ) < 0 := by linarith [not_le.1 h]
      rw [abs_of_neg h', neg_neg, show -1 * -c (t : ℝ) + 2 = 2 + c (t : ℝ) by ring]
      exact hΨwhite _ ⟨hlo ▸ t.2.1, h'.le⟩
  intro w v
  have key := IsNormalMap.comp_eq_comp_of_generators
    (Q := ((r.padded unitGap 0).alg standard.reverse).alg)
    ((dl.generate standard.reverse).2 (subset_generated _))
    π₁ (U₂.lower standard.reverse isLower_standard_reverse) hπ₁ (U₂.lower_normal _ _) Jl ?_ w
  · exact (DFunLike.congr_fun key v).symm
  rintro _ (⟨x, rfl⟩ | ⟨y, rfl⟩)
  · refine ⟨dl.left standard.reverse x, rfl, hleft x, ?_⟩
    rw [← StarHomClass.map_star (dl.left standard.reverse).toStarAlgHom]
    exact hleft (star x)
  · refine ⟨dl.right standard.reverse y, rfl, hright y, ?_⟩
    rw [← StarHomClass.map_star (dl.right standard.reverse).toStarAlgHom]
    exact hright (star y)

end IsEvaluation

end Net

end ConformalNet
