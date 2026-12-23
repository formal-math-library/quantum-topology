/-
A connected compact regular zero set in a surface is a simple closed curve.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CircleLevel

/-!
# Rims as curves

The compact connected zero set, in an open set of a closed oriented surface, of a smooth function
that is regular on it is the range of a simple closed curve, and so of an injective closed curve.

## Main results

* `CyclicSurgery.exists_curve_of_zeroSet`
-/

open Set Function Topology Module Canon
open scoped Manifold ContDiff Real

noncomputable section

namespace CyclicSurgery

/-- A connected compact regular zero set is a simple closed curve. -/
theorem exists_curve_of_zeroSet (S : ClosedOrientedManifold 2) {O : Set S.carrier} (hO : IsOpen O)
    {g : S.carrier → ℝ} (hg : ContMDiffOn (𝓡 2) 𝓘(ℝ) ∞ g O)
    (hK : IsCompact {x | x ∈ O ∧ g x = 0}) (hKc : IsConnected {x | x ∈ O ∧ g x = 0})
    (hreg : ∀ x ∈ O, g x = 0 → mfderiv (𝓡 2) 𝓘(ℝ) g x ≠ 0) :
    ∃ (γ : SimpleClosedCurve (𝓡 2) S.carrier) (c : C(Circle, S.carrier)),
      (∀ t : ℝ, c (Circle.exp (2 * π * t)) = γ t) ∧ Injective c ∧
      γ.range = {x | x ∈ O ∧ g x = 0} ∧ range c = {x | x ∈ O ∧ g x = 0} := by
  let M : TopologicalSpace.Opens S.carrier := ⟨O, hO⟩
  have hu : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ fun y : M => g y :=
    hg.comp_contMDiff contMDiff_subtype_val fun y => y.2
  have hregM : ∀ x : M, g x = 0 → ¬IsCriticalPoint (𝓡 2) (fun y : M => g y) x := by
    rintro x hx ⟨-, h0⟩
    refine hreg x x.2 hx (ContinuousLinearMap.ext fun v => ?_)
    obtain ⟨u, rfl⟩ := (ManifoldOrientation.bijective_differential_val (I := 𝓡 2) M x).2 v
    have hd : differential (𝓡 2) 𝓘(ℝ) (fun y : M => g y) x =
        (differential (𝓡 2) 𝓘(ℝ) g x).comp
          (differential (𝓡 2) (𝓡 2) (Subtype.val : M → S.carrier) x) :=
      differential_comp (g := g) (f := (Subtype.val : M → S.carrier))
        ((hg.contMDiffAt (hO.mem_nhds x.2)).mdifferentiableAt (by simp))
        ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp) x)
    exact DFunLike.congr_fun (hd.symm.trans h0) u
  have hcomp : IsCompact ((fun y : M => g y) ⁻¹' {(0 : ℝ)}) := by
    rw [IsInducing.subtypeVal.isCompact_iff]
    convert hK using 1
    refine Set.ext fun y => ⟨?_, fun hy => ⟨⟨y, hy.1⟩, hy.2, rfl⟩⟩
    rintro ⟨x, hx, rfl⟩
    exact ⟨x.2, hx⟩
  have : LocallyCompactSpace S.carrier :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 2)) S.carrier
  have : LocallyCompactSpace M := hO.locallyCompactSpace
  obtain ⟨n, j, hj, hjinj, hjc, hjsurj, hjor⟩ :=
    TQFT.exists_levelCircles finrank_euclideanSpace_fin (S.orientation.restrict M)
      hu hcomp (fun _ _ => BoundarylessManifold.isInteriorPoint) hregM
  let L : Fin n → Set S.carrier := fun k => range fun z => (j k z : S.carrier)
  have hLc : ∀ k, IsClosed (L k) := fun k =>
    (isCompact_range (continuous_subtype_val.comp (hj k).continuous)).isClosed
  obtain ⟨x₀, hx₀⟩ := hKc.nonempty
  obtain ⟨i, z₀, hiz⟩ := hjsurj ⟨x₀, hx₀.1⟩ hx₀.2
  have hLi : L i = {x | x ∈ O ∧ g x = 0} := by
    refine Subset.antisymm ?_ fun x hx => ?_
    · rintro _ ⟨z, rfl⟩
      exact ⟨(j i z).2, hjc i z⟩
    by_contra hxi
    let rest : Set S.carrier := ⋃ k ∈ ({i}ᶜ : Set (Fin n)), L k
    obtain ⟨y, -, hy, hy'⟩ := isPreconnected_closed_iff.1 hKc.isPreconnected (L i) rest
      (hLc i) ((toFinite _).isClosed_biUnion fun k _ => hLc k) (fun y hy => by
        obtain ⟨k, z, hk⟩ := hjsurj ⟨y, hy.1⟩ hy.2
        by_cases hki : k = i
        · exact .inl ⟨z, by subst hki; exact congrArg Subtype.val hk⟩
        · exact .inr (mem_biUnion (show k ∈ ({i}ᶜ : Set (Fin n)) from hki)
            ⟨z, congrArg Subtype.val hk⟩))
      ⟨x₀, hx₀, z₀, congrArg Subtype.val hiz⟩ (by
        obtain ⟨k, z, hk⟩ := hjsurj ⟨x, hx.1⟩ hx.2
        refine ⟨x, hx, mem_biUnion (show k ∈ ({i}ᶜ : Set (Fin n)) from fun hki => hxi ?_)
          ⟨z, congrArg Subtype.val hk⟩⟩
        obtain rfl : k = i := hki
        exact ⟨z, congrArg Subtype.val hk⟩)
    obtain ⟨z, rfl⟩ := hy
    obtain ⟨k, hk, z', hz'⟩ := mem_iUnion₂.1 hy'
    exact hk (congrArg Prod.fst (hjinj (a₁ := (k, z')) (a₂ := (i, z)) (Subtype.ext hz')))
  have hscale : ContMDiff 𝓘(ℝ) (𝓡 1) ∞ fun t : ℝ => Circle.exp (2 * π * t) :=
    contMDiff_circleExp.comp (contDiff_const.mul contDiff_id).contMDiff
  let γ : SimpleClosedCurve (𝓡 2) S.carrier :=
    { toFun := fun t => (j i (Circle.exp (2 * π * t))).1
      contMDiff_toFun := contMDiff_subtype_val.comp ((hj i).comp hscale)
      periodic := fun t => by
        show (j i (Circle.exp (2 * π * (t + 1)))).1 = (j i (Circle.exp (2 * π * t))).1
        rw [mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi, mul_one]
      injective_mod := fun s t h => by
        obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1
          (congrArg Prod.snd (hjinj (a₁ := (i, _)) (a₂ := (i, _)) (Subtype.ext h)))
        refine ⟨-k, ?_⟩
        have : 2 * π * (t + k - s) = 0 := by rw [mul_sub, mul_add, hk]; ring
        push_cast
        linarith [(mul_eq_zero.1 this).resolve_left Real.two_pi_pos.ne']
      immersion := fun t => by
        set s := 2 * π * t
        have hz : g (j i (Circle.exp s)) = 0 := hjc i _
        obtain ⟨u, hu0⟩ : ∃ u, 0 < differential (𝓡 2) 𝓘(ℝ) (fun y : M => g y)
            (j i (Circle.exp s)) u := by
          by_contra! hle
          refine hregM _ hz ⟨hu.mdifferentiable (by simp) _, ?_⟩
          show differential (𝓡 2) 𝓘(ℝ) (fun y : M => g y) (j i (Circle.exp s)) = 0
          refine ContinuousLinearMap.ext fun v => ?_
          have h1 := hle v
          have h2 := hle (-v)
          rw [map_neg] at h2
          exact le_antisymm h1 (neg_nonpos.1 h2)
        have hbij := (hjor i s u hu0).bijective
        set v : EuclideanSpace ℝ (Fin 2) :=
          differential 𝓘(ℝ, ℝ) (𝓡 2) (fun t => j i (Circle.exp t)) s 1
        have hv : v ≠ 0 := fun h0 => one_ne_zero (congrArg Prod.fst
          (hbij.1 (a₁ := ((1, 0) : ℝ × ℝ)) (a₂ := 0)
            (show TQFT.planeMap v u (1, 0) = TQFT.planeMap v u 0 by simp [h0])))
        have hsc : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => 2 * π * t) t
            ((2 * π) • ContinuousLinearMap.id ℝ ℝ) :=
          ((hasFDerivAt_id t).const_mul (2 * π)).hasMFDerivAt
        have hj' : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 2) (fun t => j i (Circle.exp t)) s :=
          ((hj i).comp contMDiff_circleExp).mdifferentiable (by simp) s
        have hd := ((contMDiff_subtype_val (I := 𝓡 2) (U := M)).mdifferentiable (n := ∞)
          (by simp) (j i (Circle.exp s))).hasMFDerivAt.comp t (hj'.hasMFDerivAt.comp t hsc)
        show mfderiv 𝓘(ℝ, ℝ) (𝓡 2)
          (Subtype.val ∘ (fun t => j i (Circle.exp t)) ∘ fun t : ℝ => 2 * π * t) t 1 ≠ 0
        rw [show mfderiv 𝓘(ℝ, ℝ) (𝓡 2)
          (Subtype.val ∘ (fun t => j i (Circle.exp t)) ∘ fun t : ℝ => 2 * π * t) t = _
            from hd.mfderiv]
        intro h0
        have h1 : differential (𝓡 2) (𝓡 2) (Subtype.val : M → S.carrier) (j i (Circle.exp s))
            ((2 * π) • v) = 0 := by
          rw [show (2 * π) • v = differential 𝓘(ℝ, ℝ) (𝓡 2) (fun t => j i (Circle.exp t)) s
            ((2 * π) • (1 : ℝ)) from (map_smul _ _ _).symm]
          exact h0
        exact smul_ne_zero Real.two_pi_pos.ne' hv
          ((ManifoldOrientation.bijective_differential_val (I := 𝓡 2) M _).1
            (h1.trans (map_zero _).symm)) }
  refine ⟨γ, ⟨fun z => (j i z : S.carrier), continuous_subtype_val.comp (hj i).continuous⟩,
    fun t => rfl, fun a b h => congrArg Prod.snd (hjinj (a₁ := (i, a)) (a₂ := (i, b))
      (Subtype.ext h)), ?_, hLi⟩
  rw [← hLi]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨t, rfl⟩
    exact mem_range_self _
  · rintro _ ⟨z, rfl⟩
    obtain ⟨s, rfl⟩ := Circle.exp_surjective z
    refine ⟨s / (2 * π), ?_⟩
    show (j i (Circle.exp (2 * π * (s / (2 * π))))).1 = _
    rw [mul_div_cancel₀ _ Real.two_pi_pos.ne']

end CyclicSurgery

end
