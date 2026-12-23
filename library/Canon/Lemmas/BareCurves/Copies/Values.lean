/-
Lemmas only: values of closed curves in local copies of a symplectic manifold.
-/
import Canon.Lemmas.BareCurves.Copies.Family
import Canon.Lemmas.BareCurves.Value.LocalValue
import Canon.Lemmas.SingularHomology.EulerOpenUnion

/-!
# Values of closed curves

Functions of the Euler characteristic have values for the closed curves of a given area if these
curves are confined.  In a local copy they are confined if they are so in the manifold.

## Main results

* `BareCurves.IsLocalCopy.exists_isHolomorphic_push`: curves in local copies.
* `BareCurves.IsLocalCopy.isConfined`: they are confined.
* `BareCurves.IsAdmissiblePath.exists_isValue_eulerCharacteristic`: the value exists.
-/

open AlgebraicTopology Filter Function Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

section Confined

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {X' : Type} [TopologicalSpace X']
  [ChartedSpace E' X'] [IsManifold 𝓘(ℝ, E') ∞ X'] [T2Space X'] {φ : X' → X}
  {σ' : SymplecticForm 𝓘(ℝ, E') X'} {J' : EndoField E' X'} {σ : SymplecticForm 𝓘(ℝ, E) X}
  {J : EndoField E X} {M M' : Type} [IsEmpty M'] {i : M → X} {i' : M' → X'}

/-- Curves in a local copy are holomorphic for structures of the manifold, at the same distance. -/
theorem IsLocalCopy.exists_isHolomorphic_push (h : IsLocalCopy σ' J' σ J φ)
    {u : BareMap (range i')} {J₁ : u.carrier → EndoField E' X'} {ε : ℝ}
    (hJ₁ : ∀ p, IsWithin σ' J' ε (u.toFun p) (J₁ p (u.toFun p)) (J' (u.toFun p)))
    (hu : u.IsHolomorphic J₁) : ∃ J₂ : u.carrier → EndoField E X,
      (∀ p, IsWithin σ J ε (φ (u.toFun p)) (J₂ p (φ (u.toFun p))) (J (φ (u.toFun p)))) ∧
        (h.push (i := i) u).IsHolomorphic J₂ := by
  classical
  let e (x : X') := (h.isLocalDiffeomorph x).mfderivToContinuousLinearEquiv (by simp)
  let J₂ (p : u.carrier) : EndoField E X := update J (φ (u.toFun p))
    ((e (u.toFun p)).toContinuousLinearMap ∘L J₁ p (u.toFun p) ∘L
      (e (u.toFun p)).symm.toContinuousLinearMap)
  have h1 (p) : J₁ p (u.toFun p) = pullField φ (J₂ p) (u.toFun p) :=
    BareCurves.eq_pullField h.isLocalDiffeomorph fun v => by
      have h2 : J₂ p (φ (u.toFun p)) = (e (u.toFun p)).toContinuousLinearMap ∘L
        J₁ p (u.toFun p) ∘L (e (u.toFun p)).symm.toContinuousLinearMap := update_self ..
      rw [h2]
      exact congrArg (fun x => e (u.toFun p) (J₁ p (u.toFun p) x))
        ((e (u.toFun p)).symm_apply_apply v).symm
  refine ⟨J₂, fun p => h.isWithin_pullField_iff.1 ?_, h.isHolomorphic_push_iff.2
    ⟨hu.1, fun p => (hu.2 p).trans (DFunLike.congr_fun (h1 p) _)⟩⟩
  rw [← h1, ← h.eq_pullField]
  exact hJ₁ p

/-- **Confined curves** in a local copy. -/
theorem IsLocalCopy.isConfined (h : IsLocalCopy σ' J' σ J φ)
    {𝒜 : Set (relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2)}
    {𝒜' : Set (relativeHomology ℤ (univ : Set X') (range i') (subset_univ _) 2)} {n : ℤ} {K : Set X}
    {a ε : ℝ} (hA : IsConfined σ J 𝒜 n K a ε)
    (h𝒜 : ∀ u : BareMap (range i'), ContMDiff (𝓡∂ 2) 𝓘(ℝ, E') ∞ u.toFun →
      (∃ A ∈ 𝒜', HasClass (range i') u.toFun A) →
        ∃ A ∈ 𝒜, HasClass (range i) (h.push (i := i) u).toFun A) :
    IsConfined σ' J' 𝒜' n (φ ⁻¹' K) a ε := by
  intro u J₁ h1 h2 h3 h4
  obtain ⟨J₂, h5, h6⟩ := h.exists_isHolomorphic_push (i := i) h1 h2
  obtain ⟨h7, h8⟩ := hA (h.push u) J₂ h5 h6 h3 (h𝒜 u h2.1 h4)
  exact ⟨h7, (h.area_push h2.1).symm.trans_le h8⟩

end Confined

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [IsEmpty M] {o : Orientation (𝓡 3) M}
  {closes : C(Circle, OrientedFrameBundle o) → Prop} {i : M → X} {V : Type*} [AddCommGroup V]

/-- The functions of the Euler characteristic are values of closed curves. -/
theorem isCurveValue_eulerCharacteristic (J : ℝ → EndoField E X) (g : ℤ → V) :
    IsCurveValue J i o fun q => g (eulerCharacteristic q.2.carrier) where
  clean t u hu hu' l hl hl' _ := hl'.mono fun q ⟨_, ⟨Φ, _⟩, _⟩ =>
    congrArg g (eulerCharacteristic_eq_of_homeomorph Φ.toHomeomorph).symm
  band t₀ u w c _ hh _ := by
    obtain ⟨-, p, hp, -⟩ := hh
    obtain ⟨m, -⟩ := u.mapsTo_boundary hp
    exact isEmptyElim m
  hole t₀ u w c _ hh _ := by
    obtain ⟨-, p, hp, h, -⟩ := hh
    obtain ⟨m, -⟩ := (h p hp).2 rfl
    exact isEmptyElim m

/-- **Functions of the Euler characteristic** have values for confined closed curves. -/
theorem IsAdmissiblePath.exists_isValue_eulerCharacteristic [FiniteDimensional ℝ E] [Module ℚ V]
    {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X}
    (h : IsAdmissiblePath closes σ (fun _ => J) i)
    {𝒜 : Set (relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2)} {n : ℤ} {K : Set X}
    (hK : IsCompact K) {a ε : ℝ} (hε : 0 < ε) (hA : IsConfined σ J 𝒜 n K a ε) {g : ℤ → V}
    (hg : ∀ m < n, g m = 0) :
    ∃ x, IsValue closes 𝒜 n σ J (fun u => g (eulerCharacteristic u.carrier)) x := by
  obtain ⟨W, _, _, _, w, hw⟩ := h.exists_isSmoothEmbedding
  obtain ⟨d, hd⟩ := h.exists_isLocalDiffeomorph
  choose Ω hΩ using h.exists_isRealVolumeForm
  obtain ⟨x, hx⟩ := BareCurves.exists_isValue h.isSpinTest h.isSmoothFamily h.isTamed
    (isContinuousFamily_const h.isTamed) (fun _ => h.isLagrangianEmbedding) h.isClosed_range hd hΩ
    hw hK hε (fun _ _ => hA) (T := fun q => g (eulerCharacteristic q.2.carrier))
    (fun _ _ => isCurveValue_eulerCharacteristic _ g) fun q hq => hg _ hq
  exact ⟨x, hx 0 ⟨le_rfl, zero_le_one⟩⟩

end BareCurves
