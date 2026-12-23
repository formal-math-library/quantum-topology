/-
Frames of the fibre BV integral in residual coordinates.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.FibreIntegral.Quadratic
import Canon.Lemmas.FieldTheory.BVBFV.Identification
import Canon.Lemmas.FieldTheory.BVBFV.Gaussian.AdaptedBasis
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Frames of the fibre BV integral

A Lagrangian of the orthogonal of the image of a compatible identification on which the form of
the seam is nondegenerate, with an adapted basis, gives on every component the vectors and the
matrix that the fibre BV integral asks for.

## Main results

* `BVBFV.BoundaryGluing.exists_frame_of_isCompatibleIdentification`: frames exist for every
  compatible identification.
* `BVBFV.BoundaryGluing.exists_residualFrame`: some compatible identification has a frame.
-/

open Module
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

/-- A form read on a vector moved to one degree. -/
theorem componentMap_pairing {V : ℤ → Type} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]
    (B : ∀ g, V g →ₗ[ℝ] ℝ) (k h : ℤ) (x : V h) :
    B k (componentMap k h x) = if h = k then B h x else 0 := by
  by_cases hh : h = k
  · subst hh
    rw [componentMap_self, if_pos rfl]
    rfl
  · simp [componentMap, hh]

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)
  {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} {gf : GaugeFixing P}
  (c₁ : ResidualBases gf₁) (c₂ : ResidualBases gf₂) (c : ResidualBases gf)
  (ι : Type) [Fintype ι]

namespace BoundaryGluing

/-- **Frames of the fibre BV integral** for a given Lagrangian `L` of the orthogonal of a compatible
identification, if the form of the seam is nondegenerate on it: homogeneous vectors as the integral
asks for, the first of them a basis of `L` on every component, and the matrix that of the form of
the seam on these. -/
theorem _root_.Supplements.exists_frame_of_isLagrangianIn
    {b₁ : ∀ g h, ResidualFields P₁ g →ₗ[ℝ] ResidualFields P₁ h →ₗ[ℝ] ℝ}
    {b₂ : ∀ g h, ResidualFields P₂ g →ₗ[ℝ] ResidualFields P₂ h →ₗ[ℝ] ℝ}
    {b : ∀ g h, ResidualFields P g →ₗ[ℝ] ResidualFields P h →ₗ[ℝ] ℝ}
    {Φ : ∀ g, ResidualFields P g →ₗ[ℝ] PairResidual P₁ P₂ g} (hb₁ : IsResidualPairing P₁ b₁)
    (hb₂ : IsResidualPairing P₂ b₂) (hb : IsResidualPairing P b)
    (hΦ : IsCompatibleIdentification G b₁ b₂ b Φ)
    {L : ∀ g, Submodule ℝ (PairResidual P₁ P₂ g)}
    (hL : IsLagrangianIn (pairForm b₁ b₂) L
      (orthogonal (pairForm b₁ b₂) fun g => LinearMap.range (Φ g)))
    (hLnd : ∀ g, ∀ v ∈ L g, (∀ h, ∀ w ∈ L h, seamForm G gf₁ gf₂ g h v w = 0) → v = 0) :
    ∃ (m : ℕ) (de : Fin m → ℤ)
      (e f : Fin m → Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → ℝ)
      (q : Matrix (Fin m) (Fin m) ℝ),
      let deg := Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg
      let M := identificationMatrix c₁ c₂ c ι Φ
      Submodule.span ℝ (Set.range e) =
        ⨆ (i : ι) (g : ℤ), (L g).map (componentCoordinates b₁ b₂ i g) ∧
      (∀ r y, (coordinateDegree deg y ≠ de r → e r y = 0) ∧
        (coordinateDegree deg y ≠ -1 - de r → f r y = 0)) ∧
      (∀ r x, coordinatePairing n deg (e r) (M x) = 0 ∧
        coordinatePairing n deg (f r) (M x) = 0) ∧
      (∀ r s, coordinatePairing n deg (e r) (e s) = 0 ∧
        coordinatePairing n deg (e r) (f s) = if r = s then 1 else 0) ∧
      Submodule.span ℝ (Set.range M ∪ Set.range e ∪ Set.range f) = ⊤ ∧
      (∀ r s, q r s = koszulSign ℝ (de r) (de s) * q s r ∧ (de r + de s ≠ 0 → q r s = 0)) ∧
      q.det ≠ 0 ∧
      ∀ r s, q r s = ∑ y, ∑ y', e r y * e s y' * seamMatrix G c₁ c₂ y y' := by
  classical
  have hS := isOddSymplectic_pairForm hb₁.isOddSymplectic hb₂.isOddSymplectic
  have : ∀ g, FiniteDimensional ℝ (ResidualFields P g) := hb.isOddSymplectic.1
  obtain ⟨m₀, e₀, f₀, v, ad⟩ := hS.exists_adapted_basis hb.isOddSymplectic hΦ.1 hL
    fun g => finBasis ℝ (ResidualFields P g)
  -- the degree of a dual vector
  have hdeg : ∀ r, (f₀ r).1 = -1 - (e₀ r).1 := fun r => by
    by_contra hne
    have h := ad.dual r r
    rw [hS.2.2.1 _ _ (by omega), if_pos rfl] at h
    exact zero_ne_one h
  have hperp : ∀ g, ∀ x ∈ L g, ∀ h y, pairForm _ _ g h x (Φ h y) = 0 := fun g x hx h y =>
    mem_orthogonal.1 ((hL g).1 hx) h _ ⟨y, rfl⟩
  have hiso : ∀ g, ∀ x ∈ L g, ∀ h, ∀ y ∈ L h, pairForm _ _ g h x y = 0 := fun g x hx =>
    mem_orthogonal.1 ((hL g).2.symm.le hx).1
  let η := Fintype.equivFin (Fin m₀ × ι)
  let cc := componentCoordinates (c₁ := c₁) (c₂ := c₂) (ι := ι) b₁ b₂
  refine ⟨_, fun r => (e₀ (η.symm r).1).1,
    fun r => cc (η.symm r).2 _ (e₀ (η.symm r).1).2,
    fun r => cc (η.symm r).2 _ (f₀ (η.symm r).1).2,
    fun r s => if (η.symm r).2 = (η.symm s).2 then
      G.seamBilin _ _ (e₀ (η.symm r).1).2 (e₀ (η.symm s).1).2 else 0, ?_⟩
  intro deg M
  have hM : ∀ x, M x = cc x.2.1 _ (Φ _ (c.coordinateVector (x.1, x.2.2)).2) :=
    identificationMatrix_eq hb₁ hb₂ hΦ
  refine ⟨?_, fun r y => ⟨componentCoordinates_eq_zero hb₁ hb₂ _ _ y,
    fun h => componentCoordinates_eq_zero hb₁ hb₂ _ _ y (by rw [hdeg]; exact h)⟩,
    fun r x => ⟨?_, ?_⟩, fun r s => ⟨?_, ?_⟩, ?_, fun r s => ⟨?_, fun h => ?_⟩, ?_, fun r s => ?_⟩
  · refine le_antisymm (Submodule.span_le.2 ?_) (iSup_le fun i => iSup_le fun g => ?_)
    · rintro _ ⟨r, rfl⟩
      exact Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem _ ⟨_, ad.mem _, rfl⟩)
    · rw [← ad.span_eq g, Submodule.map_span]
      refine Submodule.span_mono ?_
      rintro _ ⟨z, ⟨r, hr⟩, rfl⟩
      refine ⟨η (r, i), ?_⟩
      show cc (η.symm (η (r, i))).2 _ (e₀ (η.symm (η (r, i))).1).2 = _
      rw [Equiv.symm_apply_apply]
      exact congrArg (fun p : Σ g, PairResidual P₁ P₂ g => cc i p.1 p.2) hr
  · show coordinatePairing n deg (cc _ _ _) (M x) = 0
    rw [hM, coordinatePairing_componentCoordinates hb₁ hb₂, hperp _ _ (ad.mem _)]
    exact ite_self 0
  · show coordinatePairing n deg (cc _ _ _) (M x) = 0
    rw [hM, coordinatePairing_componentCoordinates hb₁ hb₂,
      mem_orthogonal.1 (ad.orth _) _ _ ⟨_, rfl⟩]
    exact ite_self 0
  · show coordinatePairing n deg (cc _ _ _) (cc _ _ _) = 0
    rw [coordinatePairing_componentCoordinates hb₁ hb₂,
      hiso _ _ (ad.mem _) _ _ (ad.mem _)]
    exact ite_self 0
  · show coordinatePairing n deg (cc _ _ _) (cc _ _ _) = _
    rw [coordinatePairing_componentCoordinates hb₁ hb₂, ad.dual, ← ite_and]
    exact if_congr (by rw [and_comm, ← Prod.ext_iff, η.symm.injective.eq_iff]) rfl rfl
  · set S := Submodule.span ℝ (Set.range M ∪ Set.range (fun r => cc (η.symm r).2 _
      (e₀ (η.symm r).1).2) ∪ Set.range fun r => cc (η.symm r).2 _ (f₀ (η.symm r).1).2) with hSdef
    have hSu : ∀ i k j, cc i k (Φ k (finBasis ℝ (ResidualFields P k) j)) ∈ S := by
      intro i k j
      rw [show cc i k (Φ k (finBasis ℝ (ResidualFields P k) j)) = _ from
        ResidualBases.sum_coordinateRead_smul (c := c) hb (fun g => (cc i g).comp (Φ g)) _]
      refine Submodule.sum_mem _ fun y _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      exact Or.inl (Or.inl ⟨(y.1, i, y.2), hM _⟩)
    have hall : ∀ i k x, cc i k x ∈ S := by
      intro i k x
      have hx : x ∈ Submodule.span ℝ (Set.range (v k)) := (v k).mem_span x
      have hle : Submodule.span ℝ (Set.range (v k)) ≤ S.comap (cc i k) := Submodule.span_le.2 (by
        intro z hz
        rcases (ad.range_iff k z).1 hz with ⟨j, rfl⟩ | ⟨r, hr⟩ | ⟨r, hr⟩
        · exact hSu i k j
        · refine Submodule.subset_span (Or.inl (Or.inr ⟨η (r, i), ?_⟩))
          show cc (η.symm (η (r, i))).2 _ (e₀ (η.symm (η (r, i))).1).2 = _
          rw [Equiv.symm_apply_apply]
          exact congrArg (fun p : Σ g, PairResidual P₁ P₂ g => cc i p.1 p.2) hr
        · refine Submodule.subset_span (Or.inr ⟨η (r, i), ?_⟩)
          show cc (η.symm (η (r, i))).2 _ (f₀ (η.symm (η (r, i))).1).2 = _
          rw [Equiv.symm_apply_apply]
          exact congrArg (fun p : Σ g, PairResidual P₁ P₂ g => cc i p.1 p.2) hr)
      exact hle hx
    refine eq_top_iff.2 ((Pi.basisFun ℝ _).span_eq.ge.trans (Submodule.span_le.2 ?_))
    rintro _ ⟨y, rfl⟩
    rw [Pi.basisFun_apply, show Pi.single y (1 : ℝ) = cc y.2.1 _
      (pairVector c₁ c₂ (y.1, y.2.2)).2 from
      (componentCoordinates_pairVector hb₁ hb₂ y.2.1 (y.1, y.2.2)).symm]
    exact hall _ _ _
  · by_cases h : (η.symm r).2 = (η.symm s).2
    · simp only [if_pos h, if_pos h.symm]
      exact G.seamBilin_symm _ _ _ _
    · simp [h, Ne.symm h]
  · show (if _ then _ else 0) = (0 : ℝ)
    rw [G.seamBilin_eq_zero_of_add_ne (g := (e₀ (η.symm r).1).1) (h := (e₀ (η.symm s).1).1) h]
    simp
  · intro hdet
    obtain ⟨a, ha, haq⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hdet
    refine ha (funext fun r => ?_)
    obtain ⟨⟨s, i⟩, rfl⟩ := η.surjective r
    -- the combination of the vectors of component `i` in one degree
    set k := (e₀ s).1
    set x := ∑ t, a (η (t, i)) • componentMap k (e₀ t).1 (e₀ t).2 with hx
    have hxL : x ∈ L k := Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (by
      by_cases hh : (e₀ t).1 = k
      · have key : ∀ (p : Σ g, PairResidual P₁ P₂ g), p.1 = k → p.2 ∈ L p.1 →
            componentMap k p.1 p.2 ∈ L k := by
          rintro ⟨g, z⟩ rfl hz
          simpa using hz
        exact key _ hh (ad.mem t)
      · simp [componentMap, hh])
    have hq : ∀ s', ∑ t, a (η (t, i)) *
        G.seamBilin _ _ (e₀ t).2 (e₀ s').2 = 0 := fun s' => by
      let B : Fin m₀ × ι → Fin m₀ × ι → ℝ := fun p p' =>
        if p.2 = p'.2 then G.seamBilin _ _ (e₀ p.1).2 (e₀ p'.1).2 else 0
      have h : ∑ p, a (η p) * B (η.symm (η p)) (η.symm (η (s', i))) = 0 :=
        (η.sum_comp fun r => a r * B (η.symm r) (η.symm (η (s', i)))).trans
          (congrFun haq (η (s', i)))
      simpa [B, Fintype.sum_prod_type] using h
    have hx0 : x = 0 := hLnd k x hxL fun h w hw => by
      rw [G.seamForm_eq gf₁ gf₂]
      have hle : Submodule.span ℝ {z : PairResidual P₁ P₂ h | ∃ s', e₀ s' = ⟨h, z⟩} ≤
          LinearMap.ker (G.seamBilin k h x) := Submodule.span_le.2 (by
        rintro z ⟨s', hs'⟩
        have hterm : ∀ t, G.seamBilin k (e₀ s').1 (componentMap k (e₀ t).1 (e₀ t).2) (e₀ s').2 =
            if k + (e₀ s').1 = 0 then G.seamBilin _ _ (e₀ t).2 (e₀ s').2 else 0 := fun t => by
          refine (componentMap_pairing
            (fun g => (G.seamBilin g (e₀ s').1).flip (e₀ s').2) k _ _).trans ?_
          by_cases hh : (e₀ t).1 + (e₀ s').1 = 0
          · exact if_congr (by omega) rfl rfl
          · simp [G.seamBilin_eq_zero_of_add_ne hh]
        have hval : G.seamBilin k (e₀ s').1 x (e₀ s').2 = 0 := by
          simp only [hx, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
            smul_eq_mul, hterm]
          by_cases hh : k + (e₀ s').1 = 0 <;> simp [hh, hq]
        rw [hs'] at hval
        exact hval)
      exact hle ((ad.span_eq h).ge hw)
    have hfs : pairForm b₁ b₂ k (f₀ s).1 x (f₀ s).2 = a (η (s, i)) := by
      have hterm : ∀ t, pairForm b₁ b₂ k (f₀ s).1 (componentMap k (e₀ t).1 (e₀ t).2) (f₀ s).2 =
          if t = s then 1 else 0 := fun t => by
        refine (componentMap_pairing (fun g => (pairForm b₁ b₂ g (f₀ s).1).flip (f₀ s).2)
          k _ _).trans ?_
        rw [LinearMap.flip_apply, ad.dual]
        by_cases ht : t = s <;> simp [ht, k]
      simp [hx, hterm]
    simpa [hx0] using hfs.symm
  · exact (sum_componentCoordinates hb₁ hb₂ G.seamBilin _ _ _ _).symm

/-- **Frames of the fibre BV integral exist** for every compatible identification: homogeneous
vectors as the integral asks for, the matrix being that of the form of the seam on the first
family. -/
theorem exists_frame_of_isCompatibleIdentification
    {b₁ : ∀ g h, ResidualFields P₁ g →ₗ[ℝ] ResidualFields P₁ h →ₗ[ℝ] ℝ}
    {b₂ : ∀ g h, ResidualFields P₂ g →ₗ[ℝ] ResidualFields P₂ h →ₗ[ℝ] ℝ}
    {b : ∀ g h, ResidualFields P g →ₗ[ℝ] ResidualFields P h →ₗ[ℝ] ℝ}
    {Φ : ∀ g, ResidualFields P g →ₗ[ℝ] PairResidual P₁ P₂ g} (hb₁ : IsResidualPairing P₁ b₁)
    (hb₂ : IsResidualPairing P₂ b₂) (hb : IsResidualPairing P b)
    (hΦ : IsCompatibleIdentification G b₁ b₂ b Φ) :
    ∃ (m : ℕ) (de : Fin m → ℤ)
      (e f : Fin m → Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → ℝ)
      (q : Matrix (Fin m) (Fin m) ℝ),
      let deg := Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg
      let M := identificationMatrix c₁ c₂ c ι Φ
      (∀ r y, (coordinateDegree deg y ≠ de r → e r y = 0) ∧
        (coordinateDegree deg y ≠ -1 - de r → f r y = 0)) ∧
      (∀ r x, coordinatePairing n deg (e r) (M x) = 0 ∧
        coordinatePairing n deg (f r) (M x) = 0) ∧
      (∀ r s, coordinatePairing n deg (e r) (e s) = 0 ∧
        coordinatePairing n deg (e r) (f s) = if r = s then 1 else 0) ∧
      Submodule.span ℝ (Set.range M ∪ Set.range e ∪ Set.range f) = ⊤ ∧
      (∀ r s, q r s = koszulSign ℝ (de r) (de s) * q s r ∧ (de r + de s ≠ 0 → q r s = 0)) ∧
      q.det ≠ 0 ∧
      ∀ r s, q r s = ∑ y, ∑ y', e r y * e s y' * seamMatrix G c₁ c₂ y y' := by
  obtain ⟨D, hD, -⟩ := G.exists_unique_seamDifferential hb₁ hb₂ gf₁ gf₂
  obtain ⟨L, hL, hLnd⟩ := G.exists_seamLagrangian gf₁ gf₂ hb₁ hb₂ hb hD hΦ
  obtain ⟨m, de, e, f, q, -, h⟩ :=
    Supplements.exists_frame_of_isLagrangianIn G c₁ c₂ c ι hb₁ hb₂ hb hΦ hL hLnd
  exact ⟨m, de, e, f, q, h⟩

/-- Some compatible identification has a frame. -/
theorem exists_residualFrame :
    ∃ b₁ b₂ b Φ, IsResidualPairing P₁ b₁ ∧ IsResidualPairing P₂ b₂ ∧ IsResidualPairing P b ∧
      IsCompatibleIdentification G b₁ b₂ b Φ ∧
      ∃ (m : ℕ) (de : Fin m → ℤ)
        (e f : Fin m → Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → ℝ)
        (q : Matrix (Fin m) (Fin m) ℝ),
        let deg := Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg
        let M := identificationMatrix c₁ c₂ c ι Φ
        (∀ r y, (coordinateDegree deg y ≠ de r → e r y = 0) ∧
          (coordinateDegree deg y ≠ -1 - de r → f r y = 0)) ∧
        (∀ r x, coordinatePairing n deg (e r) (M x) = 0 ∧
          coordinatePairing n deg (f r) (M x) = 0) ∧
        (∀ r s, coordinatePairing n deg (e r) (e s) = 0 ∧
          coordinatePairing n deg (e r) (f s) = if r = s then 1 else 0) ∧
        Submodule.span ℝ (Set.range M ∪ Set.range e ∪ Set.range f) = ⊤ ∧
        (∀ r s, q r s = koszulSign ℝ (de r) (de s) * q s r ∧ (de r + de s ≠ 0 → q r s = 0)) ∧
        q.det ≠ 0 ∧
        ∀ r s, q r s = ∑ y, ∑ y', e r y * e s y' * seamMatrix G c₁ c₂ y y' := by
  have hb₁ := isResidualPairing_residualPairing P₁
  have hb₂ := isResidualPairing_residualPairing P₂
  have hb := isResidualPairing_residualPairing P
  obtain ⟨Φ, hΦ⟩ := G.exists_compatibleIdentification hb₁ hb₂ hb
  exact ⟨_, _, _, Φ, hb₁, hb₂, hb, hΦ,
    G.exists_frame_of_isCompatibleIdentification c₁ c₂ c ι hb₁ hb₂ hb hΦ⟩

end BoundaryGluing

end BVBFV
