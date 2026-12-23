/-
Perturbations restrict to open parts of a symplectic manifold.
-/
import Canon.Lemmas.BareCurves.Value.Basic
import Canon.Lemmas.BareCurves.Value.OpenPush
import Canon.Lemmas.BareCurves.Value.OpenSign
import Canon.Lemmas.StatementNotions.OpenModuli.EndomorphismFields

/-!
# Perturbations of open parts

A perturbation of an almost complex structure restricts to an open part of the manifold, with its
solutions and their weights.

## Main definition

* `BareCurves.pullField φ B`: fields of endomorphisms are pulled back by local diffeomorphisms.

## Main result

* `BareCurves.IsOpenPart.exists_family`: the restriction of a perturbation.
-/

open Filter Function Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {X' : Type}
  [TopologicalSpace X'] [ChartedSpace E' X'] {φ : X' → X}

/-- The field `B` of endomorphisms of the tangent spaces of `X`, pulled back by `φ`. -/
def pullField (φ : X' → X) (B : EndoField E X) : EndoField E' X' := fun x =>
  (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) φ x).inverse ∘L B (φ x) ∘L mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) φ x

theorem pullField_congr {A B : EndoField E X} {x : X'} (h : A (φ x) = B (φ x)) :
    (pullField φ A : EndoField E' X') x = pullField φ B x := by
  rw [pullField, h, pullField]

/-- The derivatives of a local diffeomorphism are invertible. -/
theorem _root_.IsLocalDiffeomorph.isInvertible_mfderiv
    (hφ : IsLocalDiffeomorph 𝓘(ℝ, E') 𝓘(ℝ, E) ∞ φ) (x : X') :
    (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) φ x).IsInvertible :=
  ⟨(hφ x).mfderivToContinuousLinearEquiv (by simp), rfl⟩

theorem mfderiv_pullField (hφ : IsLocalDiffeomorph 𝓘(ℝ, E') 𝓘(ℝ, E) ∞ φ) (B : EndoField E X)
    (x : X') (v : TangentSpace 𝓘(ℝ, E') x) : mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) φ x (pullField φ B x v) =
      B (φ x) (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) φ x v) :=
  (hφ.isInvertible_mfderiv x).self_apply_inverse _

/-- A field of endomorphisms that corresponds to `B` by `φ` is its pull back. -/
theorem eq_pullField (hφ : IsLocalDiffeomorph 𝓘(ℝ, E') 𝓘(ℝ, E) ∞ φ) {B : EndoField E X} {x : X'}
    {A : TangentSpace 𝓘(ℝ, E') x →L[ℝ] TangentSpace 𝓘(ℝ, E') x}
    (h : ∀ v, mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) φ x (A v) = B (φ x) (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) φ x v)) :
    A = pullField φ B x :=
  ContinuousLinearMap.ext fun v => (hφ.isInvertible_mfderiv x).injective
    ((h v).trans (mfderiv_pullField hφ B x v).symm)

theorem pullField_comp_self (hφ : IsLocalDiffeomorph 𝓘(ℝ, E') 𝓘(ℝ, E) ∞ φ) {B : EndoField E X}
    {x : X'}
    (h : (B (φ x)).comp (B (φ x)) = -ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) (φ x))) :
    (pullField φ B x).comp (pullField φ B x) =
      -ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E') x) := by
  refine ContinuousLinearMap.ext fun v => (hφ.isInvertible_mfderiv x).injective ?_
  refine ((mfderiv_pullField hφ B x _).trans
    (congrArg (B (φ x)) (mfderiv_pullField hφ B x v))).trans ((DFunLike.congr_fun h _).trans ?_)
  exact (map_neg (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) φ x) v).symm

variable [IsManifold 𝓘(ℝ, E) ∞ X] [CompleteSpace E'] [IsManifold 𝓘(ℝ, E') ∞ X']

theorem isAlmostComplexStructure_pullField (hφ : IsLocalDiffeomorph 𝓘(ℝ, E') 𝓘(ℝ, E) ∞ φ)
    {B : EndoField E X} (hB : IsAlmostComplexStructure B) :
    IsAlmostComplexStructure (pullField φ B : EndoField E' X') where
  comp_self _ := pullField_comp_self hφ (hB.comp_self _)
  contMDiff x := StatementNotions.OpenModuli.contMDiffAt_conj_mfderiv (f := fun _ : X' => φ) (g := id)
    (σ := fun x => B (φ x)) (hφ.contMDiff.comp contMDiff_snd).contMDiffAt contMDiffAt_id
    (hφ.isInvertible_mfderiv x) (hB.contMDiff.comp hφ.contMDiff).contMDiffAt

theorem contMDiff_pullField {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] (hφ : IsLocalDiffeomorph 𝓘(ℝ, E') 𝓘(ℝ, E) ∞ φ) {B : S → EndoField E X}
    (hB : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      fun q : S × X => Bundle.TotalSpace.mk'
        (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E) q.2
        (B q.1 q.2)) :
    ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, E')) (𝓘(ℝ, E').prod 𝓘(ℝ, E' →L[ℝ] E')) ∞
      fun q : S × X' => Bundle.TotalSpace.mk'
        (E := fun x : X' => TangentSpace 𝓘(ℝ, E') x →L[ℝ] TangentSpace 𝓘(ℝ, E') x) (E' →L[ℝ] E') q.2
        (pullField φ (B q.1) q.2) := fun q =>
  StatementNotions.OpenModuli.contMDiffAt_conj_mfderiv (f := fun _ : S × X' => φ) (g := Prod.snd)
    (σ := fun q => B q.1 (φ q.2)) (hφ.contMDiff.comp contMDiff_snd).contMDiffAt contMDiffAt_snd
    (hφ.isInvertible_mfderiv q.2)
    (hB.comp (contMDiff_fst.prodMk (hφ.contMDiff.comp contMDiff_snd))).contMDiffAt

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {M' : Type} [TopologicalSpace M']
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M'] {o' : Orientation (𝓡 3) M'}
  {o : Orientation (𝓡 3) M}
  {closes' : C(Circle, OrientedFrameBundle o') → Prop} {σ' : SymplecticForm 𝓘(ℝ, E') X'}
  {J' : EndoField E' X'} {i' : M' → X'} {closes : C(Circle, OrientedFrameBundle o) → Prop}
  {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X} {i : M → X} {ψ : M' → M}

namespace IsOpenPart

variable (h : IsOpenPart closes' σ' J' i' closes σ J i φ ψ)

include h

omit [CompleteSpace E'] in
theorem eq_pullField_structure (x : X') : J' x = pullField φ J x :=
  eq_pullField h.isLocalDiffeomorph (h.structure_eq x)

/-- The form of an open part tames its structure. -/
theorem isTamed (hσ : σ.IsTamed J) : σ'.IsTamed J' where
  toIsAlmostComplexStructure := funext h.eq_pullField_structure ▸
    isAlmostComplexStructure_pullField h.isLocalDiffeomorph hσ.toIsAlmostComplexStructure
  pos x v hv := by
    rw [h.form_eq, h.structure_eq]
    exact hσ (φ x) _ fun h0 => hv (((h.isLocalDiffeomorph x).mfderivToContinuousLinearEquiv
      (by simp)).injective (h0.trans (map_zero _).symm))

omit [CompleteSpace E'] in
theorem isWithin_pullField {ε : ℝ} {x : X'} {A B : EndoField E X}
    (hAB : IsWithin σ J ε (φ x) (A (φ x)) (B (φ x))) :
    IsWithin σ' J' ε x (pullField φ A x) (pullField φ B x) := fun v => by
  have h1 : mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) φ x ((pullField φ A x - pullField φ B x :
      TangentSpace 𝓘(ℝ, E') x →L[ℝ] TangentSpace 𝓘(ℝ, E') x) v) =
      (A (φ x) - B (φ x)) (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) φ x v) :=
    (map_sub (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) φ x) _ _).trans (congrArg₂ (· - ·)
      (mfderiv_pullField h.isLocalDiffeomorph A x v) (mfderiv_pullField h.isLocalDiffeomorph B x v))
  rw [h.form_eq, h.form_eq, h.structure_eq, h.structure_eq, h1]
  exact hAB _

omit [CompleteSpace E'] in
theorem isNearlyHolomorphic_push_iff {u : BareMap (range i')} :
    IsNearlyHolomorphic σ J (h.push u) ↔ IsNearlyHolomorphic σ' J' u := by
  have hs : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ (h.push u).toFun ↔ ContMDiff (𝓡∂ 2) 𝓘(ℝ, E') ∞ u.toFun :=
    h.isLocalDiffeomorph.contMDiff_comp_iff_left u.continuous_toFun
  refine (and_congr_left' hs).trans (and_congr_right fun hu => forall₂_congr fun p v => ?_)
  let a' : TangentSpace 𝓘(ℝ, E') (u.toFun p) :=
    mfderiv (𝓡∂ 2) 𝓘(ℝ, E') u.toFun p !₂[v 1, -v 0]
  let b' : TangentSpace 𝓘(ℝ, E') (u.toFun p) := mfderiv (𝓡∂ 2) 𝓘(ℝ, E') u.toFun p v
  have key (a b : TangentSpace 𝓘(ℝ, E) (φ (u.toFun p)))
      (ha : a = mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) φ (u.toFun p) a')
      (hb : b = mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) φ (u.toFun p) b') :
      (4 * σ.toFun (φ (u.toFun p)) ![a - J _ b, J _ (a - J _ b)] ≤
          σ.toFun (φ (u.toFun p)) ![b, J _ b] ∧
        σ.toFun (φ (u.toFun p)) ![b, J _ b] ≤ 4 * σ.toFun (φ (u.toFun p)) ![b, a]) ↔
      4 * σ'.toFun (u.toFun p) ![a' - J' _ b', J' _ (a' - J' _ b')] ≤
          σ'.toFun (u.toFun p) ![b', J' _ b'] ∧
        σ'.toFun (u.toFun p) ![b', J' _ b'] ≤ 4 * σ'.toFun (u.toFun p) ![b', a'] := by
    rw [ha, hb, ← h.structure_eq, ← map_sub, ← h.structure_eq, ← h.form_eq, ← h.form_eq,
      ← h.form_eq]
  exact key _ _ (h.mfderiv_push hu p _) (h.mfderiv_push hu p _)

omit [CompleteSpace E'] in
theorem isHolomorphic_push_iff {u : BareMap (range i')} {B : u.carrier → EndoField E X} :
    (h.push u).IsHolomorphic B ↔
      u.IsHolomorphic fun p => (pullField φ (B p) : EndoField E' X') := by
  have hs : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ (h.push u).toFun ↔ ContMDiff (𝓡∂ 2) 𝓘(ℝ, E') ∞ u.toFun :=
    h.isLocalDiffeomorph.contMDiff_comp_iff_left u.continuous_toFun
  refine (and_congr_left' hs).trans (and_congr_right fun hu => forall_congr' fun p => ?_)
  refine Iff.trans ?_ (h.isLocalDiffeomorph.isInvertible_mfderiv (u.toFun p)).injective.eq_iff
  refine Eq.congr (h.mfderiv_push hu p _) ((congrArg (B p (φ (u.toFun p)))
    (h.mfderiv_push hu p _)).trans (mfderiv_pullField h.isLocalDiffeomorph (B p) _ _).symm)

omit [CompleteSpace E'] in
theorem tendsto_push (u : BareMap (range i')) (P : Finset u.carrier) :
    Tendsto (fun q : Σ v : BareMap (range i'), u.carrier → v.carrier =>
      (⟨h.push q.1, q.2⟩ : Σ v : BareMap (range i), (h.push u).carrier → v.carrier))
      (nearly σ' J' u P) (nearly σ J (h.push u) P) := by
  refine Tendsto.inf ?_ (tendsto_principal_principal.2 fun q hq =>
    h.isNearlyHolomorphic_push_iff.2 hq)
  refine tendsto_iInf.2 fun W => tendsto_iInf.2 fun hW => tendsto_iInf.2 fun U =>
    tendsto_iInf.2 fun hU => tendsto_principal.2 ?_
  let U' : Set (u.carrier × X') := Prod.map id φ ⁻¹' U
  have hU' : IsOpen U' := hU.1.preimage (continuous_id.prodMap
    h.isLocalDiffeomorph.contMDiff.continuous)
  refine mem_iInf_of_mem W (mem_iInf_of_mem hW (mem_iInf_of_mem U' (mem_iInf_of_mem ⟨hU', hU.2⟩
    fun q hq => hq)))

omit [CompleteSpace E'] in
theorem isWithin_structure {ε : ℝ} {x : X'} {A : EndoField E X}
    (hA : IsWithin σ J ε (φ x) (A (φ x)) (J (φ x))) :
    IsWithin σ' J' ε x (pullField φ A x) (J' x) :=
  (h.eq_pullField_structure x).symm ▸ h.isWithin_pullField hA

/-- A perturbation restricts to an open part. -/
def restrict (Λ : StaticFamily σ J (range i)) : StaticFamily σ' J' (range i') where
  number := Λ.number
  number_pos := Λ.number_pos
  branch t u k p := pullField φ (Λ.branch t (h.push u) k p)
  comp_self t u k p _ := pullField_comp_self h.isLocalDiffeomorph (Λ.comp_self t (h.push u) k p _)
  contMDiff t u k := contMDiff_pullField h.isLocalDiffeomorph (Λ.contMDiff t (h.push u) k)
  exists_support := by
    obtain ⟨K, hK, hKL, h1⟩ := Λ.exists_support
    refine ⟨φ ⁻¹' K, hK.preimage h.isLocalDiffeomorph.contMDiff.continuous, ?_,
      fun t u k p x hx => ?_⟩
    · rw [disjoint_left] at hKL ⊢
      rintro _ hx ⟨m, rfl⟩
      exact hKL hx ⟨ψ m, (h.comm m).symm⟩
    · exact (pullField_congr (h1 t (h.push u) k p _ hx)).trans (h.eq_pullField_structure x).symm
  continuity t u P O hO hPO K hK ε hε := by
    have h1 := Λ.continuity t (h.push u) P O hO hPO (φ '' K)
      (hK.image h.isLocalDiffeomorph.contMDiff.continuous) ε hε
    refine ((tendsto_id.prodMap (h.tendsto_push u P)).eventually h1).mono fun q ⟨π, hπ⟩ =>
      ⟨π, fun k p hp x hx => h.isWithin_pullField (hπ k p hp _ (mem_image_of_mem φ hx))⟩

/-- **A perturbation restricts to an open part**, with its solutions and their weights. -/
theorem exists_family (Λ : StaticFamily σ J (range i)) : ∃ Λ' : StaticFamily σ' J' (range i'),
    (∀ ε, Λ.IsSmall ε → Λ'.IsSmall ε) ∧ ∀ u : BareMap (range i'),
      ((∃ k, u.IsHolomorphic (Λ'.branch () u k)) ↔
        ∃ k, (h.push u).IsHolomorphic (Λ.branch () (h.push u) k)) ∧
      ∀ w, HasWeight closes Λ () (h.push u) w → HasWeight closes' Λ' () u w := by
  refine ⟨h.restrict Λ, fun ε hε t u k p x => h.isWithin_structure (hε t (h.push u) k p (φ x)),
    fun u => ⟨exists_congr fun k => h.isHolomorphic_push_iff.symm, ?_⟩⟩
  rintro w ⟨B, ε, hB, ⟨k₀, h3⟩, h4, rfl⟩
  obtain ⟨h1, O, huO, hO, h2⟩ := isFrozenNear_iff.1 hB
  refine ⟨fun k s => pullField φ (B k s), ε, isFrozenNear_iff.2
    ⟨fun k hk => isAlmostComplexStructure_pullField h.isLocalDiffeomorph
      (h1 k (h.isHolomorphic_push_iff.2 hk)), {v | h.push v ∈ O}, huO,
    fun v hv P => (h.tendsto_push v P).eventually (hO _ hv P), fun v hv => ?_⟩,
    ⟨k₀, h.isHolomorphic_push_iff.1 h3⟩, fun k hk => ?_, ?_⟩
  · obtain ⟨π, hπ⟩ := h2 _ hv
    exact ⟨π, fun k hk p x hx => pullField_congr (hπ k (h.isHolomorphic_push_iff.2 hk) p _
      (h.isLocalDiffeomorph.contMDiff.continuous.image_connectedComponent_subset _
        (mem_image_of_mem φ hx)))⟩
  · have hk := h.isHolomorphic_push_iff.2 hk
    exact (h.hasSignFor_comp_iff (isAlmostComplexStructure_pullField h.isLocalDiffeomorph (h1 k hk))
      (h1 k hk) (mfderiv_pullField h.isLocalDiffeomorph _)).1 (h4 k hk)
  · exact congrArg (fun s : ℤ => (s : ℚ) / Λ.number) (finsum_congr fun k =>
      finsum_congr_Prop (propext h.isHolomorphic_push_iff) fun _ => rfl)

end IsOpenPart

end BareCurves
