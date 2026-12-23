/-
Holomorphic curves with boundary on a Lagrangian of Maslov class zero have signs.
-/
import Canon.Lemmas.BareCurves.MaslovZero
import Canon.Lemmas.BareCurves.RealVolumes
import Canon.Lemmas.BareCurves.SignFacts
import Canon.Lemmas.BareCurves.VolumePhase

/-!
# Signs for Lagrangians of Maslov class zero

Let `L` be a closed Lagrangian of Maslov class zero in a Calabi–Yau threefold.  An immersed
holomorphic curve with boundary on `L` has a sign exactly when it is rigid, and then it has one sign
only.

## Main results

* `BareCurves.exists_isRealVolumeForm_iff`: Maslov class zero by real volume forms.
* `SkeinCount.existsUnique_hasSign_iff`: **the curves with a sign are the rigid ones**.
-/

open BareCurves Function Manifold Set SkeinCount SingularInstanton Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- A complex volume form does not vanish on a complex basis. -/
theorem apply_ne_zero_of_injective {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {j : V →L[ℝ] V} {Ω : V [⋀^Fin 3]→L[ℝ] ℂ}
    (hΩ : ∀ v, Ω (update v 0 (j (v 0))) = Complex.I * Ω v) (h0 : Ω ≠ 0)
    (hV : Module.finrank ℝ V = 6) {v : Fin 3 → V} (hv : Injective (coordMap v fun l => j (v l))) :
    Ω v ≠ 0 := by
  have := Module.finite_of_finrank_pos (R := ℝ) (M := V) (by omega)
  have h1 : Module.finrank ℝ (Fin 3 → ℂ) = Module.finrank ℝ V := by
    rw [hV, Module.finrank_pi_fintype]
    simp
  have hs : Surjective (coordMap v fun l => j (v l)) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (coordMap v fun l => j (v l)).toLinearMap) h1).1 hv
  intro h
  have key (s : Finset (Fin 3)) : ∀ w : Fin 3 → V, (∀ k ∉ s, ∃ l, w k = v l) → Ω w = 0 := by
    induction s using Finset.induction_on with
    | empty =>
      intro w hw
      choose k hk using fun l => hw l (Finset.notMem_empty l)
      obtain rfl : w = v ∘ k := funext hk
      by_cases hk' : Injective k
      · have h2 := Ω.toAlternatingMap.map_perm v (Equiv.ofBijective k hk'.bijective_of_finite)
        exact h2.trans (by rw [show Ω.toAlternatingMap v = 0 from h, smul_zero])
      · exact Ω.toAlternatingMap.map_eq_zero_of_not_injective _ fun h => hk' h.of_comp
    | insert a s _ ih =>
      intro w hw
      obtain ⟨z, hz⟩ := hs (w a)
      rw [← update_eq_self a w, ← hz, apply_update_coordMap hΩ]
      refine Finset.sum_eq_zero fun l _ => mul_eq_zero_of_right _ (ih _ fun k hk => ?_)
      rcases eq_or_ne k a with rfl | hka
      · exact ⟨l, update_self _ _ _⟩
      · rw [update_of_ne hka]
        exact hw k (by simp [hka, hk])
  exact h0 (ContinuousAlternatingMap.ext fun w => key Finset.univ w (by simp))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {σ : SymplecticForm 𝓘(ℝ, E) X}
  {J : EndoField E X}

/-- **Maslov class zero**: a closed Lagrangian has Maslov class zero exactly when a complex volume
form is real on it. -/
theorem exists_isRealVolumeForm_iff [T2Space X] [SigmaCompactSpace X] {F : Set ℂ}
    {i : thickening F → X} (hJ : IsAlmostComplexStructure J) (hσ : σ.IsTamed J)
    (hi : σ.IsLagrangianEmbedding (𝓡 3) i) (hc : IsClosed (range i)) :
    (∃ Ω, IsRealVolumeForm J i Ω) ↔ IsMaslovZero σ J i := by
  refine ⟨fun ⟨Ω, hΩ⟩ => hΩ.isMaslovZero hσ hi, fun ⟨_, _, Ω, ⟨h1, h2, h3⟩, θ, hθ, hΩ⟩ => ?_⟩
  refine exists_isRealVolumeForm_of_angle (Ω := Ω)
    (fun a x ha => contMDiffAt_form_apply h1 contMDiffAt_id ha) h2 h3
    (FurtherNotions.MathlibLinks.isEmbeddedSubmanifold_iff.1 hi.1) hc hθ fun m => ?_
  let e (k : Fin 3) : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single k 1
  have h4 := hΩ m e
  have h5 : (Ω (i m) fun k => threefoldDeriv (E := E) i m (e k)) ≠ 0 := by
    refine apply_ne_zero_of_injective (V := E) (j := structureAt J (i m)) (h2 (i m)) (h3 (i m))
      (by rw [hi.2.1, finrank_euclideanSpace_fin]) ((injective_iff_map_eq_zero _).2 fun z hz => ?_)
    let a : EuclideanSpace ℝ (Fin 3) := ∑ k, (z k).re • e k
    let b : EuclideanSpace ℝ (Fin 3) := ∑ k, (z k).im • e k
    have h6 : threefoldDeriv (E := E) i m a + structureAt J (i m) (threefoldDeriv i m b) = 0 := by
      rw [← hz, coordMap_apply]
      simp [a, b, map_sum, Finset.sum_add_distrib]
    have h7 : a = 0 := eq_zero_of_threefoldDeriv_eq hi hσ (w := -b) (by
      rw [map_neg, map_neg, ← sub_eq_zero, sub_neg_eq_add, h6])
    have h8 : b = 0 := by
      rw [h7, map_zero, zero_add] at h6
      refine hi.1.injective_mfderiv m (Eq.trans ?_ (map_zero _).symm)
      have h9 : structureAt J (i m) (structureAt J (i m) (threefoldDeriv i m b)) =
        -threefoldDeriv (E := E) i m b := DFunLike.congr_fun (hJ.comp_self (i m)) _
      rwa [h6, map_zero, eq_comm, neg_eq_zero] at h9
    refine funext fun k => Complex.ext ?_ ?_
    · simpa [a, e, Pi.single_apply] using congrFun (congrArg WithLp.ofLp h7) k
    · simpa [b, e, Pi.single_apply] using congrFun (congrArg WithLp.ofLp h8) k
  set y : ℂ := Ω (i m) fun k => threefoldDeriv (E := E) i m (e k)
  refine ⟨e, (Complex.exp (-θ m * Complex.I) * y).re, fun h => h5 ?_, ?_⟩
  · have h6 : Complex.exp (-θ m * Complex.I) * y = 0 := Complex.ext h h4
    exact (mul_eq_zero.1 h6).resolve_left (Complex.exp_ne_zero _)
  · have h6 : ((Complex.exp (-θ m * Complex.I) * y).re : ℂ) = Complex.exp (-θ m * Complex.I) * y :=
      Complex.ext rfl h4.symm
    rw [h6, mul_right_comm, ← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero, one_mul]

end BareCurves

namespace SkeinCount

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {J : EndoField E X} {M : Type}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {i : M → X}

/-- A curve whose normal operator has no kernel is rigid. -/
theorem isRigid_of_hasRotationSign {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S] {u : S → X}
    (hu : IsBorderedCurve J i u) {I : S → E →L[ℝ] E} (hI : IsNormalRotation J u I) {ε : ℤˣ}
    (h : HasRotationSign J i u I ε) : IsRigid J i u := by
  intro w hw hb hD p
  have h1 (p : S) (e : E) : e ∈ range (curveDeriv (E := E) u p) ↔ I p (I p e) = 0 := by
    rw [← (hI.2 p e).1]
    refine ⟨fun h => by rw [h, map_zero], fun h => ?_⟩
    rw [← neg_eq_zero, ← (hI.2 p e).2.1, h, map_zero]
  have hI' (p : S) (e : E) : I p (I p (I p e)) = -I p e := (hI.2 p e).2.1
  let n (p : S) : E := (-1 : ℝ) • I p (I p (w p))
  have hns : IsSmoothAlong u n := contMDiff_field_smul _ (hI.1 _ (hI.1 w hw))
  have hn : n ∈ normalSections u i I := by
    refine ⟨hns, fun p => by simp [n, hI'], fun p hp => ?_⟩
    obtain ⟨m, hm, v, hv⟩ := hb p hp
    exact ⟨m, hm, v, by simp [n, hv]⟩
  have hDn : normalOperator J u I 0 n = 0 := by
    funext p
    ext1 v
    have h2 : IsSmoothAlong u (w + (-1 : ℝ) • n) :=
      contMDiff_field_add hw (contMDiff_field_smul _ hns)
    have h3 := (h1 p _).1 (linearisedEquation_mem_range hu.isAlmostComplexStructure
      hu.isHolomorphic hu.injective h2 (fun q => (h1 q _).2 (by simp [n, hI'])) p v)
    have h4 := (h1 p _).1 (hD p v)
    have h5 : w = n + (w + (-1 : ℝ) • n) := by module
    rw [h5, linearisedEquation_add hns h2, add_apply, map_add, map_add, h3, add_zero] at h4
    simp [normalOperator, h4]
  obtain ⟨-, -, -, -, hf⟩ := h.isFraming
  obtain ⟨c, -, h⟩ := h
  obtain ⟨⟨U0, hU, hl⟩, T0, hT⟩ := h.1 0 (left_mem_Icc.2 zero_le_one)
  have h2 : n = 0 := by
    have h4 := (hf 0 (hT ▸ T0.zero_mem) 0).unique (y₁ := (n, 0)) (y₂ := (0, 0))
      ⟨hn, Prod.ext (by simpa [Border.extend] using hDn) (Subsingleton.elim _ _)⟩
      ⟨hU ▸ U0.zero_mem, Prod.ext (by simpa [Border.extend] using hl.map_zero)
        (Subsingleton.elim _ _)⟩
    exact congrArg Prod.fst h4
  rw [h1]
  simpa [n] using congrFun h2 p

/-- **The signs of holomorphic curves.**  Let `L` be a closed Lagrangian of Maslov class zero in a
Calabi–Yau threefold, with a spin structure.  An immersed holomorphic curve with boundary on `L` has
a sign, and one only, exactly when it is cut out transversally: the fields along the curve that are
tangent to `L` at the boundary and solve the linearised equation up to tangent vectors of the curve
are tangent to the curve. -/
theorem existsUnique_hasSign_iff [T2Space X] [SigmaCompactSpace X] {F : Set ℂ}
    [ConnectedSpace (thickening F)] {i : thickening F → X} {σ : SymplecticForm 𝓘(ℝ, E) X}
    {p₀ : OrientedFrameBundle (thickeningOrientation F)} (hJ : IsAlmostComplexStructure J)
    (hM : IsMaslovZero σ J i) (hc : IsClosed (range i))
    (s : SpinStructureB (thickeningOrientation F) p₀) {u : BareMap (range i)}
    (hu : u.IsHolomorphic fun _ => J)
    (hu' : ∀ p, Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p)) :
    (∃! ε : ℤˣ, HasSign J u.toFun i s ε) ↔ ∀ w : u.carrier → E, IsSmoothAlong u.toFun w →
      (∀ p ∈ (𝓡∂ 2).boundary u.carrier, ∃ m, i m = u.toFun p ∧ ∃ v, w p = threefoldDeriv i m v) →
      (∀ p v, linearisedEquation J u.toFun w p v ∈ range (curveDeriv (E := E) u.toFun p)) →
        ∀ p, w p ∈ range (curveDeriv (E := E) u.toFun p) := by
  obtain ⟨hσ, hi, -⟩ := id hM
  obtain ⟨Ω, hΩ⟩ := (exists_isRealVolumeForm_iff hJ hσ hi hc).2 hM
  refine ⟨fun ⟨ε, h, _⟩ => ?_, fun hr => Supplements.existsUnique_hasSign hJ hσ hi s hu hu'
    (hΩ.isRealVolume hu.1) hr⟩
  have h := ((hasSign_iff_hasSignFor J i u.toFun s ε).1 h).2.2.2
  obtain ⟨-, I, f, hI, -, -, h⟩ := hasSignFor_iff.1 h
  exact isRigid_of_hasRotationSign (isBorderedCurve_of_isHolomorphic hi hJ hσ hu hu') hI h

end SkeinCount

end
