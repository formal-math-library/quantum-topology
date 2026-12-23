/-
A Spin^c structure has one restriction to a piece of the boundary.
-/
import Canon.FloerAnalysis.SpinCFour
import Canon.Lemmas.FloerAnalysis.SpinCFour.NormalSide
import Canon.Lemmas.FloerAnalysis.SpinClass.HomotopyOffFinite
import Canon.Lemmas.Manifold.TangentPullback
import Canon.Lemmas.Manifold.TangentSection
import Canon.Lemmas.NegativeDefiniteFilling.ChernClass.TangentPlanes

/-!
# Restrictions are unique

Along a piece of the boundary of a four-manifold let `N` be a field of vectors of the manifold on
the positive side of the piece.  For every almost complex structure the component along the piece
of minus the image of `N` is a positive normal of the complex tangencies, it depends continuously
on the structure, and every other positive normal is joined to it by a segment.  The one-manifold
off which homologous pairs are isotopic meets the boundary in finitely many points, so the class of
the positive normal depends only on the `Spin^c` structure.

## Main results

* `Manifold.continuousWithinAt_snd_inverse_coprod`: continuity of the component along an
  immersion.
* `FloerAnalysis.RestrictsTo.eq_of_restrictsTo`: the restriction is unique.
-/

open scoped Manifold ContDiff Topology Bundle
open Module Set Filter ContinuousLinearMap

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']
  {f : M → M'} {X : Type*} [TopologicalSpace X] {s : Set X} {γ : X → M}
  {N : ∀ x, TangentSpace I' (f x)} {σ : ∀ a, TangentSpace I' (f (γ a))}

omit [FiniteDimensional ℝ E'] in
/-- If the differential of `f` and the field `N` along `f` together give an isomorphism, the
component along `f` of a continuous family of tangent vectors is continuous. -/
theorem continuousWithinAt_snd_inverse_coprod {a₀ : X} (hf : ContMDiffAt I I' 1 f (γ a₀))
    (hN : ContinuousAt (fun x => (⟨f x, N x⟩ : TangentBundle I' M')) (γ a₀))
    (hinv : ∀ x, ((toSpanSingleton ℝ (N x)).coprod (mfderiv I I' f x)).IsInvertible)
    (hγ : ContinuousWithinAt γ s a₀)
    (hσ : ContinuousWithinAt (fun a => (⟨f (γ a), σ a⟩ : TangentBundle I' M')) s a₀) :
    ContinuousWithinAt (fun a => (⟨γ a, (((toSpanSingleton ℝ (N (γ a))).coprod
      (mfderiv I I' f (γ a))).inverse (σ a)).2⟩ : TangentBundle I M)) s a₀ := by
  rw [FiberBundle.continuousWithinAt_totalSpace] at hσ ⊢
  rw [FiberBundle.continuousAt_totalSpace] at hN
  refine ⟨hγ, ?_⟩
  obtain ⟨hfγ, hσ2⟩ := hσ
  let eX := trivializationAt E' (TangentSpace I') (f (γ a₀))
  let eY := trivializationAt E (TangentSpace I) (γ a₀)
  let D : M → ℝ × E →L[ℝ] E' := fun x =>
    (smulRightL ℝ ℝ E' (ContinuousLinearMap.id ℝ ℝ) (eX ⟨f x, N x⟩).2).comp
        (ContinuousLinearMap.fst ℝ ℝ E) +
      (inCoordinates E (TangentSpace I) E' (TangentSpace I')
        (γ a₀) x (f (γ a₀)) (f x) (mfderiv I I' f x)).comp (ContinuousLinearMap.snd ℝ ℝ E)
  have hD : ContinuousAt D (γ a₀) :=
    (((smulRightL ℝ ℝ E' (ContinuousLinearMap.id ℝ ℝ)).continuous.continuousAt.comp
      hN.2).clm_comp continuousAt_const).add
      ((hf.mfderiv_const (m := 0) (by simp)).continuousAt.clm_comp continuousAt_const)
  have hDeq : ∀ x, x ∈ eY.baseSet → f x ∈ eX.baseSet → ∀ w : TangentSpace I' (f x),
      (D x).IsInvertible ∧ ((D x).inverse (eX ⟨f x, w⟩).2).2 =
        (eY ⟨x, (((toSpanSingleton ℝ (N x)).coprod (mfderiv I I' f x)).inverse w).2⟩).2 := by
    intro x hx hx' w
    obtain ⟨A, hA⟩ := hinv x
    let u := eY.continuousLinearEquivAt ℝ x hx
    let u' := eX.continuousLinearEquivAt ℝ (f x) hx'
    let P : (ℝ × E) ≃L[ℝ] E' :=
      (((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr u.symm).trans A).trans u'
    have hP : D x = P := by
      refine ContinuousLinearMap.ext fun p => ?_
      have hAp : ∀ q, A q = q.1 • N x + mfderiv I I' f x q.2 := fun q => by
        rw [← ContinuousLinearEquiv.coe_coe, hA]
        simp
      change (p.1 • (eX ⟨f x, N x⟩).2) + inCoordinates E (TangentSpace I) E' (TangentSpace I')
          (γ a₀) x (f (γ a₀)) (f x) (mfderiv I I' f x) p.2 = u' (A (p.1, u.symm p.2))
      rw [hAp, map_add, map_smul, inCoordinates_eq hx hx']
      rfl
    refine ⟨⟨P, hP.symm⟩, ?_⟩
    rw [hP, inverse_equiv, ← hA, inverse_equiv]
    change (P.symm (eX ⟨f x, w⟩).2).2 = u (A.symm w).2
    have : (eX ⟨f x, w⟩).2 = u' w := rfl
    rw [this]
    simp [P]
  have hb := FiberBundle.mem_baseSet_trivializationAt' (F := E) (E := TangentSpace I) (γ a₀)
  have hb' := FiberBundle.mem_baseSet_trivializationAt' (F := E') (E := TangentSpace I')
    (f (γ a₀))
  have hI : ContinuousWithinAt (fun a => ContinuousLinearMap.inverse (D (γ a))) s a₀ :=
    (((hDeq _ hb hb' 0).1.contDiffAt_map_inverse (n := 0)).continuousAt.comp
      hD).comp_continuousWithinAt hγ
  refine (continuous_snd.continuousAt.comp_continuousWithinAt
    (hI.clm_apply hσ2)).congr_of_eventuallyEq ?_ (hDeq _ hb hb' _).2.symm
  filter_upwards [hγ (eY.open_baseSet.mem_nhds hb), hfγ (eX.open_baseSet.mem_nhds hb')]
    with a ha ha'
  exact (hDeq _ ha ha' _).2.symm

end Manifold

namespace FloerAnalysis

variable {X Y : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] (oX : Manifold.Orientation (𝓡∂ 4) X)
  (oY : Manifold.Orientation (𝓡 3) Y) (j : Y → X)

/-- The orientation of a tangent space of `Y`, indexed by `Fin 3`. -/
def orientationThree (y : Y) : Orientation ℝ (EuclideanSpace ℝ (Fin 3)) (Fin 3) :=
  (Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 3))
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)).symm (oY.toFun y)

/-- The orientation of a tangent space of `X`, indexed by `Fin 4`. -/
def orientationFour (x : X) : Orientation ℝ (EuclideanSpace ℝ (Fin 4)) (Fin 4) :=
  (Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 4))
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)).symm)).symm (oX.toFun x)

/-- A frame with an orientation read after renumbering. -/
private theorem orientation_eq_symm_iff {V : Type} [AddCommGroup V] [Module ℝ V] {ι κ : Type}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) (b : Basis ι ℝ V)
    (o : Orientation ℝ V κ) :
    (b.reindex e).orientation = o ↔ b.orientation = (Orientation.reindex ℝ V e).symm o := by
  rw [Equiv.eq_symm_apply, Basis.orientation_reindex]

/-- The side of the tangent space of the piece at `y`. -/
def normalSide (y : Y) : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] ℝ :=
  NormalSide.side (mfderiv (𝓡 3) (𝓡∂ 4) j y).toLinearMap
    ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.adjustToOrientation (orientationThree oY y))
    ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.adjustToOrientation (orientationFour oX (j y)))

variable {oX oY j}

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The points of a pair are off the pieces of the boundary. -/
theorem IsBoundaryPiece.notMem_punctures (hj : IsBoundaryPiece j) (S : AlmostComplexPair oX)
    (y : Y) : j y ∉ S.punctures := fun hy => by
  have h := hj.2.2.2 y
  rw [← ModelWithCorners.compl_interior] at h
  exact h (S.isInterior _ hy)

/-- Positive normals, by the side to which they are turned. -/
theorem isPositiveNormal_iff (hj : IsBoundaryPiece j) (S : AlmostComplexPair oX)
    {v : ∀ y : Y, TangentSpace (𝓡 3) y} :
    IsPositiveNormal oY j S.J v ↔
      ∀ y, 0 < normalSide oX oY j y (S.J (j y) (mfderiv (𝓡 3) (𝓡∂ 4) j y (v y))) := by
  refine forall_congr' fun y => ?_
  have h := S.isAlmostComplex.2 0 (left_mem_Icc.2 zero_le_one) (j y) (hj.notMem_punctures S y)
  let J : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) := (S.J (j y)).toLinearMap
  refine Iff.trans ?_ (NormalSide.isNormal_iff
    (D := (mfderiv (𝓡 3) (𝓡∂ 4) j y).toLinearMap)
    (c := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.adjustToOrientation (orientationThree oY y))
    (B := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.adjustToOrientation
      (orientationFour oX (j y))) (hj.2.2.1 y) (J := J) h.1 (fun b h1 h3 => ?_) (v y))
  · refine and_congr Iff.rfl (forall_congr' fun b => imp_congr Iff.rfl (imp_congr Iff.rfl ?_))
    rw [Basis.orientation_adjustToOrientation]
    exact orientation_eq_symm_iff _ b _
  · rw [Basis.orientation_adjustToOrientation]
    exact (orientation_eq_symm_iff _ b _).1 (h.2 b h1 h3)

/-- A vector on the positive side of the piece is transverse to it. -/
theorem isInvertible_coprod (hj : IsBoundaryPiece j) {N : ∀ y, TangentSpace (𝓡∂ 4) (j y)}
    (hN : ∀ y, 0 < normalSide oX oY j y (N y)) (y : Y) :
    ((toSpanSingleton ℝ (N y)).coprod (mfderiv (𝓡 3) (𝓡∂ 4) j y)).IsInvertible := by
  let A : ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (toSpanSingleton ℝ (N y)).coprod (mfderiv (𝓡 3) (𝓡∂ 4) j y)
  have hi : Function.Injective A := (injective_iff_map_eq_zero A).2 fun p hp => by
    let Nv : EuclideanSpace ℝ (Fin 4) := N y
    let Dy : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
      mfderiv (𝓡 3) (𝓡∂ 4) j y
    have e : p.1 • Nv + Dy p.2 = 0 := hp
    have h1 := congrArg (normalSide oX oY j y) e
    rw [map_add, map_smul, map_zero,
      show normalSide oX oY j y (Dy p.2) = 0 from NormalSide.side_map p.2,
      add_zero, smul_eq_mul] at h1
    have h2 : p.1 = 0 := (mul_eq_zero.1 h1).resolve_right (hN y).ne'
    rw [h2, zero_smul, zero_add] at e
    exact Prod.ext h2 (hj.2.2.1 y (e.trans (map_zero _).symm))
  have hd : finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 3)) = finrank ℝ (EuclideanSpace ℝ (Fin 4)) := by
    simp
  exact ⟨(LinearEquiv.ofBijective A.toLinearMap ⟨hi,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).1 hi⟩).toContinuousLinearEquiv,
    ContinuousLinearMap.ext fun _ => rfl⟩

/-- The component along the piece of minus the image of `N` by the structure `J`. -/
def normalOf (N : ∀ y, TangentSpace (𝓡∂ 4) (j y))
    (J : ∀ x : X, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x) (y : Y) :
    TangentSpace (𝓡 3) y :=
  -(((toSpanSingleton ℝ (N y)).coprod (mfderiv (𝓡 3) (𝓡∂ 4) j y)).inverse (J (j y) (N y))).2

/-- It is turned to the positive side. -/
theorem normalSide_normalOf (hj : IsBoundaryPiece j)
    {N : ∀ y, TangentSpace (𝓡∂ 4) (j y)} (hN : ∀ y, 0 < normalSide oX oY j y (N y))
    {J : ∀ x : X, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x} {y : Y}
    (hJ : ∀ w, J (j y) (J (j y) w) = -w) :
    0 < normalSide oX oY j y (J (j y) (mfderiv (𝓡 3) (𝓡∂ 4) j y (normalOf N J y))) := by
  have e := (isInvertible_coprod hj hN y).self_apply_inverse (J (j y) (N y))
  rw [ContinuousLinearMap.coprod_apply, toSpanSingleton_apply] at e
  exact NormalSide.side_apply_neg_snd (J := (J (j y)).toLinearMap) hJ (hN y) e.symm

/-- A field turned to the positive side has no zeros. -/
theorem ne_zero_of_normalSide
    {J : ∀ x : X, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x}
    {y : Y} {u : TangentSpace (𝓡 3) y}
    (h : 0 < normalSide oX oY j y (J (j y) (mfderiv (𝓡 3) (𝓡∂ 4) j y u))) : u ≠ 0 := by
  rintro rfl
  rw [map_zero, map_zero] at h
  exact lt_irrefl _ (h.trans_eq (map_zero (normalSide oX oY j y)))

/-- Normals in a family are continuous. -/
theorem continuousOn_normalOf (hj : IsBoundaryPiece j) {N : ∀ y, TangentSpace (𝓡∂ 4) (j y)}
    (hNc : Continuous fun y => (⟨j y, N y⟩ : TangentBundle (𝓡∂ 4) X))
    (hN : ∀ y, 0 < normalSide oX oY j y (N y)) {T : Set Y}
    {H : ℝ → ∀ x : X, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x} {U : Set X}
    (hT : MapsTo j T U) (hH : IsAlmostComplexFamilyOn oX U H) :
    ContinuousOn (fun p : ℝ × Y => (⟨p.2, normalOf N (H p.1) p.2⟩ : TangentBundle (𝓡 3) Y))
      (Icc 0 1 ×ˢ T) := by
  refine Manifold.continuousOn_tangent_neg fun p hp => ?_
  refine Manifold.continuousWithinAt_snd_inverse_coprod (hj.1.contMDiffAt.of_le (by simp))
    hNc.continuousAt (isInvertible_coprod hj hN) continuous_snd.continuousWithinAt ?_
  exact (hH.1.comp (continuous_fst.prodMk (hNc.comp continuous_snd)).continuousOn
    fun q hq => ⟨hq.1, hT hq.2⟩) p hp

/-- The normal found from a field on the positive side has no zeros and is continuous. -/
theorem isRelativeVectorField_normalOf (hj : IsBoundaryPiece j)
    {N : ∀ y, TangentSpace (𝓡∂ 4) (j y)}
    (hNc : Continuous fun y => (⟨j y, N y⟩ : TangentBundle (𝓡∂ 4) X))
    (hN : ∀ y, 0 < normalSide oX oY j y (N y)) (S : AlmostComplexPair oX) :
    SmoothEulerStructure.IsRelativeVectorField (𝓡 3) (normalOf N S.J) := by
  refine ⟨?_, fun y => ?_, fun y hy => ?_⟩
  · exact continuousOn_univ.1 ((continuousOn_normalOf (T := univ) hj hNc hN
      (fun y _ => hj.notMem_punctures S y) S.isAlmostComplex).comp
        (continuous_const.prodMk continuous_id).continuousOn
          fun y _ => ⟨left_mem_Icc.2 zero_le_one, trivial⟩)
  · exact ne_zero_of_normalSide (normalSide_normalOf hj hN (S.J_J (hj.notMem_punctures S y)))
  · rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hy
    exact hy.elim

omit [IsManifold (𝓡∂ 4) ∞ X] [IsManifold (𝓡 3) ∞ Y] in
/-- An embedded one-manifold meets a boundary piece in a finite set. -/
private theorem finite_preimage (hj : IsBoundaryPiece j) {C : Set X}
    (hC : IsEmbeddedOneManifold C) : (j ⁻¹' C).Finite := by
  obtain ⟨m, n, a, c, -, -, ha, hc, -, rfl⟩ := hC
  refine Set.Finite.subset ((Set.finite_range fun p : Fin m × Bool =>
    a p.1 (if p.2 then 1 else 0)).preimage hj.2.1.injective.injOn) fun y hy => ?_
  have hb : ¬ (𝓡∂ 4).IsInteriorPoint (j y) := by
    have := hj.2.2.2 y
    rwa [← ModelWithCorners.compl_interior] at this
  obtain ⟨⟨i, t, ht⟩ | ⟨i, z⟩, hi⟩ := hy
  · change a i t = j y at hi
    rcases ht.1.eq_or_lt with h0 | h0
    · exact ⟨(i, false), by simp [h0, hi]⟩
    rcases ht.2.eq_or_lt with h1 | h1
    · exact ⟨(i, true), by simp [← hi, h1]⟩
    exact absurd (hi ▸ ha i t ⟨h0, h1⟩) hb
  · exact absurd ((show c i z = j y from hi) ▸ hc i z) hb

/-- **A `Spin^c` structure restricts to one class.** -/
theorem RestrictsTo.eq_of_restrictsTo [T2Space X] [CompactSpace X] {s : SpinCStructure oX}
    {t t' : Manifold.VectorFieldClass (𝓡 3) Y} (h : RestrictsTo oY j s t)
    (h' : RestrictsTo oY j s t') : t = t' := by
  obtain ⟨hj, S, rfl, v, hv, hn, rfl⟩ := h
  obtain ⟨-, S', hS, v', hv', hn', rfl⟩ := h'
  have : T2Space Y := hj.2.1.isEmbedding.t2Space
  have : CompactSpace Y := hj.2.1.compactSpace
  have hP := hj.notMem_punctures (oX := oX)
  let N : ∀ y, TangentSpace (𝓡∂ 4) (j y) :=
    fun y => S.J (j y) (mfderiv (𝓡 3) (𝓡∂ 4) j y (v y))
  have hNc : Continuous fun y => (⟨j y, N y⟩ : TangentBundle (𝓡∂ 4) X) :=
    continuous_iff_continuousAt.2 fun y => S.continuousAt_J (hP S)
      ((hj.1.continuous_tangentMap (by simp)).comp hv.1).continuousAt
  have hN : ∀ y, 0 < normalSide oX oY j y (N y) := (isPositiveNormal_iff hj S).1 hn
  have hrel := fun T : AlmostComplexPair oX => isRelativeVectorField_normalOf hj hNc hN T
  -- homologous pairs have homologous normals
  let cls : SpinCStructure oX → Manifold.VectorFieldClass (𝓡 3) Y :=
    Quot.lift (fun T => Manifold.VectorFieldClass.mk (normalOf N T.J) (hrel T)) <| by
      rintro T T' ⟨C, H, hC, -, hH, he⟩
      refine Quotient.sound (SpinClass.homologous_of_homotopy_off_finite
        (H := fun t => normalOf N (H t)) (hrel T) (hrel T')
        (finite_preimage hj hC) (continuousOn_normalOf (T := (j ⁻¹' C)ᶜ) hj hNc hN
          (fun y hy => hy) hH) (fun t ht y hy => ?_) fun y hy => ?_)
      · exact ne_zero_of_normalSide (normalSide_normalOf hj hN (hH.2 t ht _ hy).1)
      · exact ⟨by simp only [normalOf, (he _ hy).1], by simp only [normalOf, (he _ hy).2]⟩
  -- positive normals of one pair are homologous
  have hseg : ∀ (T : AlmostComplexPair oX) (u : ∀ y : Y, TangentSpace (𝓡 3) y)
      (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u), IsPositiveNormal oY j T.J u →
      Manifold.VectorFieldClass.mk u hu = cls T.spinC := fun T u hu hpos => by
    refine Quotient.sound (SpinClass.homologous_of_homotopy_off_finite hu (hrel T) finite_empty
      (H := fun t y => (1 - t) • u y + t • normalOf N T.J y) ?_ (fun t ht y _ => ?_)
      fun y _ => by simp)
    · exact Manifold.continuousOn_tangent_smul_add_smul (hu.1.comp continuous_snd).continuousOn
        ((hrel T).1.comp continuous_snd).continuousOn (by fun_prop) (by fun_prop)
    · refine ne_zero_of_normalSide (J := T.J) (oX := oX) (oY := oY) (j := j) ?_
      let l : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ := normalSide oX oY j y ∘ₗ
        (T.J (j y)).toLinearMap ∘ₗ (mfderiv (𝓡 3) (𝓡∂ 4) j y).toLinearMap
      let a : EuclideanSpace ℝ (Fin 3) := u y
      let b : EuclideanSpace ℝ (Fin 3) := normalOf N T.J y
      change 0 < l ((1 - t) • a + t • b)
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      have h1 : 0 < l a := (isPositiveNormal_iff hj T).1 hpos y
      have h2 : 0 < l b := normalSide_normalOf hj hN (T.J_J (hP T y))
      rcases ht.1.eq_or_lt with h0 | h0
      · rw [← h0, sub_zero, one_mul, zero_mul, add_zero]
        exact h1
      · have := mul_nonneg (sub_nonneg.2 ht.2) h1.le
        have := mul_pos h0 h2
        linarith
  rw [hseg S v hv hn, hseg S' v' hv' hn', hS]

end FloerAnalysis
