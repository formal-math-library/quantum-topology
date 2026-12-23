/-
Lemmas only: closed curves and perturbations in local copies of a symplectic manifold.
-/
import Canon.Lemmas.BareCurves.Value.OpenFamily

/-!
# Local copies of a symplectic manifold

A local diffeomorphism pulls back the symplectic form, the almost complex structure and its
perturbations.  Closed curves in the copy are closed curves in the manifold, with the same weights.

## Main definitions

* `BareCurves.IsLocalCopy`: the local diffeomorphism carries the form and the structure.
* `BareCurves.IsLocalCopy.push`: a closed curve in the copy, as a curve in the manifold.

## Main result

* `BareCurves.IsLocalCopy.exists_family`: the perturbation that is pulled back.
-/

open Filter Function Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {X' : Type}
  [TopologicalSpace X'] [ChartedSpace E' X'] {φ : X' → X}

/-- Local diffeomorphisms do not send bare maps to constants. -/
theorem exists_apply_ne [T2Space X'] (hφ : IsLocalDiffeomorph 𝓘(ℝ, E') 𝓘(ℝ, E) ∞ φ) {L : Set X'}
    (u : BareMap L) (p : u.carrier) :
    ∃ q ∈ connectedComponent p, φ (u.toFun q) ≠ φ (u.toFun p) := by
  by_contra! h
  obtain ⟨q, hq, hne⟩ := u.isBare p
  exact hne ((T2Space.isSeparatedMap φ).constOn_of_comp hφ.isLocalHomeomorph.isLocallyInjective
    isPreconnected_connectedComponent u.continuous_toFun.continuousOn
    (fun a ha b hb => (h a ha).trans (h b hb).symm) hq mem_connectedComponent)

variable [IsManifold 𝓘(ℝ, E) ∞ X] [IsManifold 𝓘(ℝ, E') ∞ X']

/-- The map `φ` is a local diffeomorphism that carries the symplectic form `σ'` and the almost
complex structure `J'` to `σ` and `J`. -/
structure IsLocalCopy (σ' : SymplecticForm 𝓘(ℝ, E') X') (J' : EndoField E' X')
    (σ : SymplecticForm 𝓘(ℝ, E) X) (J : EndoField E X) (φ : X' → X) : Prop where
  isLocalDiffeomorph : IsLocalDiffeomorph 𝓘(ℝ, E') 𝓘(ℝ, E) ∞ φ
  form_eq : ∀ x, ∀ v w : TangentSpace 𝓘(ℝ, E') x, σ'.toFun x ![v, w] =
    σ.toFun (φ x) ![mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) φ x v, mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) φ x w]
  structure_eq : ∀ x v, mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) φ x (J' x v) =
    J (φ x) (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) φ x v)

variable {σ' : SymplecticForm 𝓘(ℝ, E') X'} {J' : EndoField E' X'} {σ : SymplecticForm 𝓘(ℝ, E) X}
  {J : EndoField E X} {M M' : Type} [IsEmpty M'] {i : M → X} {i' : M' → X'}

namespace IsLocalCopy

variable (h : IsLocalCopy σ' J' σ J φ)

section

include h

theorem eq_pullField (x : X') : J' x = pullField φ J x :=
  BareCurves.eq_pullField h.isLocalDiffeomorph (h.structure_eq x)

/-- The form of a local copy tames its structure. -/
theorem isTamed [CompleteSpace E'] (hσ : σ.IsTamed J) : σ'.IsTamed J' where
  toIsAlmostComplexStructure := funext h.eq_pullField ▸
    isAlmostComplexStructure_pullField h.isLocalDiffeomorph hσ.toIsAlmostComplexStructure
  pos x v hv := by
    rw [h.form_eq, h.structure_eq]
    exact hσ (φ x) _ fun h0 => hv ((h.isLocalDiffeomorph.isInvertible_mfderiv x).injective
      (h0.trans (map_zero _).symm))

/-- The distance of structures in a local copy is that of the structures that are pulled back. -/
theorem isWithin_pullField_iff {ε : ℝ} {x : X'} {A B : EndoField E X} :
    IsWithin σ' J' ε x (pullField φ A x) (pullField φ B x) ↔
      IsWithin σ J ε (φ x) (A (φ x)) (B (φ x)) := by
  refine Iff.trans (forall_congr' fun v => ?_)
    (h.isLocalDiffeomorph.isInvertible_mfderiv x).bijective.surjective.forall.symm
  have h1 : mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) φ x ((pullField φ A x - pullField φ B x :
      TangentSpace 𝓘(ℝ, E') x →L[ℝ] TangentSpace 𝓘(ℝ, E') x) v) =
      (A (φ x) - B (φ x)) (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) φ x v) :=
    (map_sub (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) φ x) _ _).trans (congrArg₂ (· - ·)
      (mfderiv_pullField h.isLocalDiffeomorph A x v) (mfderiv_pullField h.isLocalDiffeomorph B x v))
  rw [h.form_eq, h.form_eq, h.structure_eq, h.structure_eq, h1]

end

variable [T2Space X']

/-- A closed curve in a local copy, as a curve in the manifold. -/
def push (u : BareMap (range i')) : BareMap (range i) where
  carrier := u.carrier
  toFun := φ ∘ u.toFun
  continuous_toFun := h.isLocalDiffeomorph.contMDiff.continuous.comp u.continuous_toFun
  mapsTo_boundary p hp := by
    obtain ⟨m, -⟩ := u.mapsTo_boundary hp
    exact isEmptyElim m
  isBare := exists_apply_ne h.isLocalDiffeomorph u

variable {u : BareMap (range i')}

/-- The differential of a map to a local copy. -/
theorem mfderiv_push (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E') ∞ u.toFun) (p : u.carrier)
    (v : TangentSpace (𝓡∂ 2) p) : mfderiv (𝓡∂ 2) 𝓘(ℝ, E) (h.push (i := i) u).toFun p v =
      mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) φ (u.toFun p) (mfderiv (𝓡∂ 2) 𝓘(ℝ, E') u.toFun p v) :=
  DFunLike.congr_fun (mfderiv_comp p (h.isLocalDiffeomorph.contMDiff.mdifferentiableAt (by simp))
    (hu.mdifferentiableAt (by simp))) v

/-- The area of a map to a local copy. -/
theorem area_push (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E') ∞ u.toFun) :
    area (h.push (i := i) u) σ = area u σ' := by
  refine congrArg (integral (𝓡∂ 2) (BorderedRiemannSurface.orientation u.carrier))
    (funext fun p => ContinuousAlternatingMap.ext fun v => ?_)
  refine Eq.trans (congrArg (σ.toFun (φ (u.toFun p))) (funext fun k => ?_)) ((h.form_eq (u.toFun p)
    (mfderiv (𝓡∂ 2) 𝓘(ℝ, E') u.toFun p (v 0)) (mfderiv (𝓡∂ 2) 𝓘(ℝ, E') u.toFun p (v 1))).symm.trans
      (congrArg (σ'.toFun (u.toFun p)) (funext fun k => ?_)))
  · fin_cases k
    · exact h.mfderiv_push (i := i) hu p (v 0)
    · exact h.mfderiv_push (i := i) hu p (v 1)
  · fin_cases k <;> rfl

theorem contMDiff_push_iff : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ (h.push (i := i) u).toFun ↔
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, E') ∞ u.toFun :=
  h.isLocalDiffeomorph.contMDiff_comp_iff_left u.continuous_toFun

/-- Curves in a local copy are clean if their images are. -/
theorem isClean_of_push (hu : IsClean E (h.push (i := i) u)) : IsClean E' u := by
  have h1 := h.contMDiff_push_iff.1 hu.1
  refine ⟨h1, .of_comp (f := φ) hu.2.1, fun p v w hvw => hu.2.2.1 p ?_, fun p _ ⟨m, _⟩ =>
    isEmptyElim m⟩
  exact (h.mfderiv_push h1 p v).trans ((congrArg _ hvw).trans (h.mfderiv_push h1 p w).symm)

theorem isHolomorphic_push_iff {B : u.carrier → EndoField E X} :
    (h.push (i := i) u).IsHolomorphic B ↔
      u.IsHolomorphic fun p => (pullField φ (B p) : EndoField E' X') := by
  refine (and_congr_left' h.contMDiff_push_iff).trans
    (and_congr_right fun hu => forall_congr' fun p => ?_)
  refine Iff.trans ?_ (h.isLocalDiffeomorph.isInvertible_mfderiv (u.toFun p)).injective.eq_iff
  refine Eq.congr (h.mfderiv_push (i := i) hu p _) ((congrArg (B p (φ (u.toFun p)))
    (h.mfderiv_push (i := i) hu p _)).trans
      (mfderiv_pullField h.isLocalDiffeomorph (B p) _ _).symm)

theorem isNearlyHolomorphic_push_iff :
    IsNearlyHolomorphic σ J (h.push (i := i) u) ↔ IsNearlyHolomorphic σ' J' u := by
  refine (and_congr_left' h.contMDiff_push_iff).trans
    (and_congr_right fun hu => forall₂_congr fun p v => ?_)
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
  exact key _ _ (h.mfderiv_push (i := i) hu p _) (h.mfderiv_push (i := i) hu p _)

theorem tendsto_push (u : BareMap (range i')) (P : Finset u.carrier) :
    Tendsto (fun q : Σ v : BareMap (range i'), u.carrier → v.carrier =>
      (⟨h.push q.1, q.2⟩ : Σ v : BareMap (range i), (h.push (i := i) u).carrier → v.carrier))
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

variable [CompleteSpace E']

/-- A perturbation is pulled back to a local copy. -/
def pull (Λ : StaticFamily σ J (range i)) : StaticFamily σ' J' (range i') where
  number := Λ.number
  number_pos := Λ.number_pos
  branch t u k p := pullField φ (Λ.branch t (h.push u) k p)
  comp_self t u k p _ := pullField_comp_self h.isLocalDiffeomorph (Λ.comp_self t (h.push u) k p _)
  contMDiff t u k := contMDiff_pullField h.isLocalDiffeomorph (Λ.contMDiff t (h.push u) k)
  exists_support := by
    obtain ⟨K, hK, -, h1⟩ := Λ.exists_support
    refine ⟨φ ⁻¹' K, hK.preimage h.isLocalDiffeomorph.contMDiff.continuous, ?_,
      fun t u k p x hx => (pullField_congr (h1 t (h.push u) k p _ hx)).trans
        (h.eq_pullField x).symm⟩
    rw [range_eq_empty]
    exact disjoint_empty _
  continuity t u P O hO hPO K hK ε hε := by
    have h1 := Λ.continuity t (h.push u) P O hO hPO (φ '' K)
      (hK.image h.isLocalDiffeomorph.contMDiff.continuous) ε hε
    refine ((tendsto_id.prodMap (h.tendsto_push u P)).eventually h1).mono fun q ⟨π, hπ⟩ =>
      ⟨π, fun k p hp x hx => h.isWithin_pullField_iff.2 (hπ k p hp _ (mem_image_of_mem φ hx))⟩

variable [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [IsEmpty M] {o : Orientation (𝓡 3) M} {closes : C(Circle, OrientedFrameBundle o) → Prop}
  [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M']
  {o' : Orientation (𝓡 3) M'} {closes' : C(Circle, OrientedFrameBundle o') → Prop}

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] {u : S → X'} {J₁' : EndoField E' X'} {J₁ : EndoField E X}

omit [CompleteSpace E'] [T2Space X'] in
include h in
private theorem isCurveEquiv (hJ' : IsAlmostComplexStructure J₁') (hJ : IsAlmostComplexStructure J₁)
    (h₁ : ∀ x v, mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) φ x (J₁' x v) =
      J₁ (φ x) (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) φ x v)) (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E') ∞ u)
    (hu' : ∀ p v, curveDeriv (E := E') u p (turn v) = structureAt J₁' (u p) (curveDeriv u p v)) :
    IsCurveEquiv J₁' i' closes' u J₁ i closes (φ ∘ u) fun p =>
      (h.isLocalDiffeomorph (u p)).mfderivToContinuousLinearEquiv (by simp) where
  isSmoothAlong_iff w := contMDiff_mfderiv_field_iff h.isLocalDiffeomorph hu.continuous
  contMDiff_iff f := contMDiff_mfderiv_field_iff h.isLocalDiffeomorph
    (hu.continuous.comp (FiberBundle.continuous_proj _ _))
  curveDeriv_eq p v := DFunLike.congr_fun (mfderiv_comp p
    (h.isLocalDiffeomorph.mdifferentiable (by simp) _) (hu.mdifferentiable (by simp) p)) v
  structure_eq p e := (h₁ (u p) e).symm
  linearisedEquation_eq w hw p v := (mfderiv_linearisedEquation h.isLocalDiffeomorph.contMDiff hJ'
    hJ h₁ hu' hw p v).symm
  threefold_iff p e := ⟨fun ⟨m, _⟩ => isEmptyElim m, fun ⟨m, _⟩ => isEmptyElim m⟩
  exists_frame f _ := ⟨⟨fun p => isEmptyElim (f p).1.1, continuous_iff_continuousAt.2
    fun p => isEmptyElim (f p).1.1⟩, fun p => isEmptyElim (f p).1.1,
      fun p => isEmptyElim (f p).1.1, fun γ => isEmptyElim (f (γ 1)).1.1⟩
  exists_frame_symm f _ := ⟨⟨fun p => isEmptyElim (f p).1.1, continuous_iff_continuousAt.2
    fun p => isEmptyElim (f p).1.1⟩, fun p => isEmptyElim (f p).1.1,
      fun p => isEmptyElim (f p).1.1, fun γ => isEmptyElim (f (γ 1)).1.1⟩

omit [CompleteSpace E'] [T2Space X'] in
include h in
/-- **Closed curves in a local copy** have the same sign in the manifold. -/
theorem hasSignFor_comp_iff (hJ' : IsAlmostComplexStructure J₁') (hJ : IsAlmostComplexStructure J₁)
    (h₁ : ∀ x v, mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) φ x (J₁' x v) =
      J₁ (φ x) (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) φ x v)) (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E') ∞ u) {ε : ℤˣ} :
    HasSignFor J₁ i closes (φ ∘ u) ε ↔ HasSignFor J₁' i' closes' u ε := by
  refine ⟨fun hs => ?_, fun hs => (h.isCurveEquiv hJ' hJ h₁ hu hs.1).hasSignFor_iff.2 hs⟩
  have h2 (p) (v : EuclideanSpace ℝ (Fin 2)) : curveDeriv (E := E) (φ ∘ u) p v =
      mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) φ (u p) (curveDeriv (E := E') u p v) :=
    DFunLike.congr_fun (mfderiv_comp p (h.isLocalDiffeomorph.mdifferentiable (by simp) _)
      (hu.mdifferentiable (by simp) p)) v
  refine (h.isCurveEquiv hJ' hJ h₁ hu fun p v =>
    (h.isLocalDiffeomorph.isInvertible_mfderiv (u p)).injective ?_).hasSignFor_iff.1 hs
  refine (h2 p _).symm.trans ((hs.1 p v).trans ?_)
  rw [h2]
  exact (h₁ (u p) _).symm

/-- **A perturbation is pulled back to a local copy**, with its solutions and their weights. -/
theorem exists_family (Λ : StaticFamily σ J (range i)) : ∃ Λ' : StaticFamily σ' J' (range i'),
    (∀ ε, Λ.IsSmall ε → Λ'.IsSmall ε) ∧ ∀ u : BareMap (range i'),
      ((∃ k, u.IsHolomorphic (Λ'.branch () u k)) ↔
        ∃ k, (h.push u).IsHolomorphic (Λ.branch () (h.push u) k)) ∧
      ∀ w, HasWeight closes Λ () (h.push u) w → HasWeight closes' Λ' () u w := by
  refine ⟨h.pull Λ, fun ε hε t u k p x => ?_,
    fun u => ⟨exists_congr fun k => h.isHolomorphic_push_iff.symm, ?_⟩⟩
  · exact (congrArg (IsWithin σ' J' ε x _) (h.eq_pullField x)).mpr
      (h.isWithin_pullField_iff.2 (hε t (h.push u) k p (φ x)))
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
  · have hk' := (h.isHolomorphic_push_iff (i := i)).2 hk
    exact (h.hasSignFor_comp_iff (isAlmostComplexStructure_pullField h.isLocalDiffeomorph
      (h1 k hk')) (h1 k hk') (mfderiv_pullField h.isLocalDiffeomorph _) hk.1).1 (h4 k hk')
  · exact congrArg (fun s : ℤ => (s : ℚ) / Λ.number) (finsum_congr fun k =>
      finsum_congr_Prop (propext h.isHolomorphic_push_iff) fun _ => rfl)

end IsLocalCopy

end BareCurves
