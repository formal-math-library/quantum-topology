import Canon.Lemmas.BordismPresentation.Markings.Decomposition.Circles
import Canon.Lemmas.FundamentalGroup.FreeLoopReparam
import Canon.Lemmas.Skein.ChebyshevFrobenius.Generators
import Canon.Skein.ClassicalShadow
import Canon.Skein.VerticalFraming

/-!
# Classical shadows, tested on framed knots at any height

A classical shadow of a representation of the skein algebra is defined by a relation for the knots
that stand upright over the simple closed curves of the surface, at height zero.  Theorem 1 of
Bonahon and Wong has more knots: those may rise and fall above their curves, as long as the framing
stays upright.  Each of them has the class of its curve, so the two relations are equivalent.

## Main results

* `Checks.ClassicalShadow.mk_eq_curveClass`: the class of an upright framed link that meets every
  vertical line at most once is the class of the curves below it.
* `Checks.ClassicalShadow.isClassicalShadow_iff`: the two relations are equivalent.
-/

open scoped Manifold ContDiff
open Set

namespace Checks.ClassicalShadow

open Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- The curves under a family of vertical bands are smooth. -/
theorem contMDiff_curve {n : ℕ} {γ : Fin n → ℝ → S} {h : Fin n → ℝ → ℝ} {r : ℝ}
    (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) fun i => verticalBand (γ i) (h i) r) (i : Fin n) :
    ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ i) :=
  (contMDiff_fst.comp (hb.1 i)).comp
    (contMDiff_iff_contDiff.2 (contDiff_id.prodMk contDiff_const) :
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun t : ℝ => (t, (0 : ℝ)))

/-- The heights of a family of vertical bands are smooth. -/
theorem contDiff_height {n : ℕ} {γ : Fin n → ℝ → S} {h : Fin n → ℝ → ℝ} {r : ℝ}
    (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) fun i => verticalBand (γ i) (h i) r) (i : Fin n) :
    ContDiff ℝ ∞ (h i) := by
  have h1 := (contMDiff_snd.comp (hb.1 i)).comp
    (contMDiff_iff_contDiff.2 (contDiff_id.prodMk contDiff_const) :
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun t : ℝ => (t, (0 : ℝ)))
  have e : h i = (Prod.snd ∘ verticalBand (γ i) (h i) r) ∘ fun t => (t, 0) :=
    funext fun t => by simp
  rw [e]
  exact contMDiff_iff_contDiff.1 h1

/-- The curves under a family of vertical bands are immersed. -/
theorem mfderiv_curve_ne_zero {n : ℕ} {γ : Fin n → ℝ → S} {h : Fin n → ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) fun i => verticalBand (γ i) (h i) r) (i : Fin n) (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) I (γ i) t ≠ 0 := fun h0 => by
  have h1 := hb.2.2.1 i t 0 (by simp)
  rw [mfderiv_verticalBand r ((contMDiff_curve hb i).mdifferentiableAt (by simp))
    ((contDiff_height hb i).differentiable (by simp) _)] at h1
  have h2 := @h1 (r, -deriv (h i) t) 0 (Prod.ext ?_ ?_)
  · exact hr.ne' (congrArg Prod.fst h2)
  · have h3 : (mfderiv 𝓘(ℝ, ℝ) I (γ i) t r : E) = mfderiv 𝓘(ℝ, ℝ) I (γ i) t 0 := by
      rw [h0]; rfl
    exact h3
  · show deriv (h i) t * r + r * -deriv (h i) t = deriv (h i) t * 0 + r * 0
    ring

/-- Let `κ` be an upright framed knot that meets every vertical line at most once.  Then the curve
below it has a smooth regular parametrisation by the circle, and it lies in the interior of the
surface. -/
theorem exists_smooth_circle [T2Space S] {L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    {κ : C(Circle, S × ℝ)} (hL : L.IsVerticalFramingOf (range κ))
    (hκ : Function.Injective (ContinuousMap.fst.comp κ)) :
    ∃ c : C(Circle, S), Function.Injective c ∧
      ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun t : ℝ => c (Circle.exp t)) ∧
      (∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => c (Circle.exp t)) t ≠ 0) ∧
      (∀ z, I.IsInteriorPoint (c z)) ∧ range c = range (ContinuousMap.fst.comp κ) := by
  obtain ⟨n, γ, h, r, hr, hb, -, hKs⟩ := hL
  obtain ⟨i, -⟩ := mem_iUnion.1 (hKs ▸ mem_range_self 1 : κ 1 ∈ _)
  have hmem (t) : ∃ z, κ z = (γ i t, h i t) := by
    have h1 : (γ i t, h i t) ∈ range κ := hKs ▸ mem_iUnion.2 ⟨i, t, rfl⟩
    exact h1
  obtain ⟨c, hci, hcs, hcr, hc, -⟩ := exists_circle_apply_eq_of_periodic (contMDiff_curve hb i)
    (fun t => congrArg Prod.fst (hb.2.1 i t 0)) (mfderiv_curve_ne_zero hr hb i) fun t t' e => by
      obtain ⟨z, hz⟩ := hmem t
      obtain ⟨z', hz'⟩ := hmem t'
      obtain rfl : z = z' := hκ (by simpa [hz, hz'] using e)
      exact (hb.2.2.2.1 i i t 0 t' 0 (by simp) (by simp) (by simpa using hz.symm.trans hz')).2.2
  have hsub : range c ⊆ range (ContinuousMap.fst.comp κ) := by
    rw [hc]
    rintro _ ⟨t, rfl⟩
    obtain ⟨z, hz⟩ := hmem t
    exact ⟨z, congrArg Prod.fst hz⟩
  refine ⟨c, hci, hcs, hcr, fun z => ?_, BordismPresentation.Markings.range_eq_of_subset
    (ContinuousMap.continuous _) hκ c.continuous hci hsub⟩
  obtain ⟨t, ht⟩ := hc ▸ mem_range_self z
  rw [← ht]
  exact isInteriorPoint_prod_real_iff.1 (hb.2.2.2.2 i t 0 (by simp))

section Class

variable [FiniteDimensional ℝ E] [IsManifold I ∞ S] [T2Space S]

/-- The class of an upright framed link `K` that meets every vertical line at most once is the class
of the curves below it: lowering all points of `K` to height zero is an isotopy. -/
theorem mk_eq_curveClass (o : Manifold.Orientation I S) (R : Type*) [CommRing R] (A : Rˣ)
    {L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)} {K : Set (S × ℝ)} (hL : L.IsVerticalFramingOf K)
    (hK : InjOn Prod.fst K) :
    SkeinModule.mk (thickenedOrientation o) R A L = curveClass o R A (Prod.fst '' K) := by
  obtain ⟨n, γ, h, r, hr, hb, hLs, hKs⟩ := hL
  have hmem (i t) : (γ i t, h i t) ∈ K := hKs ▸ mem_iUnion.2 ⟨i, t, rfl⟩
  have hsimple (i j t t') (e : γ i t = γ j t') : i = j ∧ ∃ k : ℤ, t' = t + k := by
    have h1 := hK (hmem i t) (hmem j t') e
    obtain ⟨hij, -, hk⟩ := hb.2.2.2.1 i j t 0 t' 0 (by simp) (by simp) (by simpa using h1)
    exact ⟨hij, hk⟩
  have hrad {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : 0 < (1 - u) * r + u := by
    rcases hu.2.eq_or_lt with rfl | h1
    · simp
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 h1) hr) hu.1
  have hF (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) fun i =>
      verticalBand (γ i) (fun t => (1 - u) * h i t) ((1 - u) * r + u) :=
    isBandFamily_verticalBand (fun _ => hrad hu) (contMDiff_curve hb)
      (fun i => contDiff_const.mul (contDiff_height hb i))
      (fun i t => congrArg Prod.fst (hb.2.1 i t 0))
      (fun i t => by
        have h1 := congrArg Prod.snd (hb.2.1 i t 0)
        simp only [verticalBand_apply, mul_zero, add_zero] at h1
        rw [h1])
      (mfderiv_curve_ne_zero hr hb) (fun i j t t' e => Or.inl (hsimple i j t t' e))
      fun i t => isInteriorPoint_prod_real_iff.1 (hb.2.2.2.2 i t 0 (by simp))
  have hC : Prod.fst '' K = ⋃ i, range (γ i) := by
    rw [hKs, image_iUnion]
    exact iUnion_congr fun i => (range_comp Prod.fst _).symm
  let L' : FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ) := ⟨_, n, _, hF 1 (by simp), rfl⟩
  have hL' : (L' : Set (S × ℝ)) = (Prod.fst '' K) ×ˢ Icc (-1 : ℝ) 1 := by
    have h1 := bandSet_verticalBand_const_const γ 0 one_pos
    rw [zero_sub, zero_add, ← hC] at h1
    rw [← h1]
    show bandSet _ = _
    simp
  rw [curveClass_eq_mk_of_coe_eq o R A hL']
  refine SkeinModule.mk_eq_of_isotopic _ R A (FramedLink.BandIsotopic.isotopic
    ⟨n, _, fun i => ?_, hF, ?_, rfl⟩)
  · exact contMDiff_verticalBand_family (γ := fun q => γ i q.2) (h := fun q => (1 - q.1) * h i q.2)
      (r := fun u => (1 - u) * r + u)
      ((contMDiff_curve hb i).comp (contMDiff_iff_contDiff.2 contDiff_snd))
      ((contDiff_const.sub contDiff_fst).mul ((contDiff_height hb i).comp contDiff_snd))
      (by fun_prop)
  · simpa using hLs

/-- A character in `SL₂(ℂ)` takes the same value on a group element and its inverse. -/
theorem character_inv {G : Type*} [Group G] (r : CharacterVariety.characterSet G) (g : G) :
    r.1 g⁻¹ = r.1 g := by
  obtain ⟨_, ρ, rfl⟩ := r
  simp [CharacterVariety.character, Matrix.trace_fin_two, Matrix.adjugate_fin_two, add_comm]

/-- The relation of a classical shadow may be tested on all upright framed knots that meet every
vertical line at most once: if `L` is the band of such a knot `κ`, then `T_N` of the operator of `L`
is minus the trace of `r` along `κ`. -/
theorem isClassicalShadow_iff (o : Manifold.Orientation I S) (A : ℂˣ) {V : Type*}
    [AddCommGroup V] [Module ℂ V]
    (ρ : SkeinModule (thickenedOrientation o) ℂ A →ₐ[ℂ] Module.End ℂ V) {x₀ : S}
    (r : CharacterVariety.characterSet (FundamentalGroup S x₀)) :
    IsClassicalShadow o A ρ r ↔ Module.finrank ℝ E = 2 ∧ PathConnectedSpace S ∧
      ∀ (L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) (κ : C(Circle, S × ℝ)),
        L.IsVerticalFramingOf (range κ) → Function.Injective (ContinuousMap.fst.comp κ) →
        ∀ g : FundamentalGroup S x₀, FundamentalGroup.RepresentsLoop g (ContinuousMap.fst.comp κ) →
          Polynomial.aeval (ρ (SkeinModule.mk (thickenedOrientation o) ℂ A L))
              (Polynomial.Chebyshev.C ℂ (orderOf ((A : ℂ) ^ 2))) =
            -(r.1 g) • (1 : Module.End ℂ V) := by
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h L κ hL hκ g hg => ?_,
    fun h γ hγi hγ hreg hint g hg => ?_⟩
  · obtain ⟨c, hci, hcs, hcr, hcint, hc⟩ := exists_smooth_circle hL hκ
    have hK : InjOn Prod.fst (range κ) := by
      rintro _ ⟨z, rfl⟩ _ ⟨w, rfl⟩ e
      exact congrArg κ (hκ e)
    rw [mk_eq_curveClass o ℂ A hL hK, ← range_comp]
    change Polynomial.aeval (ρ (curveClass o ℂ A (range (ContinuousMap.fst.comp κ)))) _ = _
    rw [← hc]
    rcases hg.of_range_eq hκ hci hc.symm with h1 | h1
    · exact h c hci hcs hcr hcint g h1
    · rw [← character_inv r g]
      exact h c hci hcs hcr hcint g⁻¹ h1
  · obtain ⟨c, hc, hcp, hcr, hci, hcγ⟩ := exists_periodic_of_circle γ hγi hγ hreg
    have hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) fun _ : Fin 1 => verticalBand c (fun _ => 0) 1 :=
      isBandFamily_verticalBand_const (m := fun _ => 0) (r := fun _ => 1) (fun _ => one_pos)
        (fun _ => hc) (fun _ => hcp) (fun _ => hcr) (fun _ => hci)
        (fun i j hij => absurd (Subsingleton.elim i j) hij) fun _ t => by
          obtain ⟨z, hz⟩ := hcγ ▸ mem_range_self t
          exact hz ▸ hint z
    have hL : ((⟨_, 1, _, hb, rfl⟩ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) : Set (S × ℝ)) =
        range γ ×ˢ Icc (-1 : ℝ) 1 := by
      have h1 := bandSet_verticalBand_const_const (fun _ : Fin 1 => c) 0 one_pos
      rwa [zero_sub, zero_add, iUnion_const, hcγ] at h1
    rw [curveClass_eq_mk_of_coe_eq o ℂ A hL]
    refine h _ (γ.prodMk (ContinuousMap.const _ 0))
      ⟨1, fun _ => c, fun _ _ => 0, 1, one_pos, hb, rfl, ?_⟩ hγi g hg
    rw [iUnion_const]
    change range ((fun x => (x, (0 : ℝ))) ∘ γ) = range ((fun x => (x, (0 : ℝ))) ∘ c)
    rw [range_comp, range_comp, hcγ]

end Class

end Checks.ClassicalShadow
