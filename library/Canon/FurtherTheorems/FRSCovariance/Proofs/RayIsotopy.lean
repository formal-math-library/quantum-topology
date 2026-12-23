/-
Isotopies of isomorphisms of world sheets which keep the rays above the bulk insertions.
-/
import Canon.DefectTQFT.Proofs.FRS.Representative
import Canon.Lemmas.FurtherTheorems.FRSCovariance.ShearFamily

/-!
# Isotopies which keep rays

Let an isotopy of isomorphisms of world sheets start and end at isomorphisms which carry certain
rays at the bulk insertions to certain rays.  Sheared along the germs it carries them at every
time, with the same ends.

## Main results

* `FurtherTheorems.FRSCovariance.contDiff_mfderiv_apply`: the differentials of a family at a
  point which goes to one point.
* `FurtherTheorems.FRSCovariance.bulkEquiv_eq`: an isotopy keeps the map of the bulk
  insertions.
* `FurtherTheorems.FRSCovariance.exists_rayIsotopy`: the sheared isotopy.
-/

open CategoryTheory MonoidalCategory MonObj Set Function Filter
open DefectTQFT.FRS
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace FurtherTheorems.FRSCovariance

section Differential

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M' : Type*}
  [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']

/-- The differentials at a point of a smooth family of maps which carry it to one point depend
smoothly on the parameter. -/
theorem contDiff_mfderiv_apply {F : ℝ → M → M'}
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod I) I' ∞ (uncurry F)) {x : M} {y : M'} (hy : ∀ t, F t x = y)
    (u : E) : ContDiff ℝ ∞ fun t => (mfderiv I I' (F t) x u : E') := by
  refine contMDiff_iff_contDiff.1 fun t₀ => ?_
  have : IsManifold I (∞ + 1) M := by simpa using ‹IsManifold I ∞ M›
  have : IsManifold I' (∞ + 1) M' := by simpa using ‹IsManifold I' ∞ M'›
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I' 1 M' := IsManifold.of_le (n := ∞) (by simp)
  have h := ContMDiffAt.mfderiv (J := 𝓘(ℝ, ℝ)) (m := ∞) (n := ∞) (x₀ := t₀) F (fun _ => x)
    (hF (t₀, x)) contMDiffAt_const (by simp)
  have h2 := h.clm_apply (contMDiffAt_const (c := u))
  refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  have key : ∀ (z z₀ : M') (v : E'), z = y → z₀ = y →
      (tangentBundleCore I' M').coordChange (achart H' z) (achart H' z₀) z v = v := by
    rintro z z₀ v rfl rfl
    exact (tangentBundleCore I' M').coordChange_self _ _ (mem_chart_source H' z₀) v
  refine Eq.trans ?_ (congrArg (fun L : E →L[ℝ] E' => L u)
    (inTangentCoordinates_eq (I := I) (I' := I') (fun _ => x) (fun t => F t x)
      (fun t => mfderiv I I' (F t) x) (x₀ := t₀) (x := t) (mem_chart_source H x)
      (by rw [hy t, hy t₀]; exact mem_chart_source H' y))).symm
  have e : ∀ v : E, (tangentBundleCore I M).coordChange (achart H x) (achart H x) x v = v :=
    fun v => (tangentBundleCore I M).coordChange_self _ _ (mem_chart_source H x) v
  refine (Eq.trans ?_ (key _ _ _ (hy t) (hy t₀))).symm
  exact congrArg (fun v : E => (tangentBundleCore I' M').coordChange (achart H' (F t x))
    (achart H' (F t₀ x)) (F t x) (mfderiv I I' (F t) x v)) (e u)

end Differential

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [FrobeniusObj A] {X Y : WorldSheet k A}

/-- **An isotopy keeps the map of the bulk insertions.** -/
theorem bulkEquiv_eq {F : ℝ → WorldSheet.Iso X Y}
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞
      fun p : ℝ × X.carrier => (F p.1).toDiffeomorph p.2) (t : ℝ) :
    (F t).bulkEquiv = (F 0).bulkEquiv := by
  refine Equiv.ext fun b => Y.bulkPt_injective ?_
  have hc : Continuous fun s : ℝ => (F s).toDiffeomorph (X.bulkPt b) :=
    hF.continuous.comp (Continuous.prodMk_left (X.bulkPt b))
  have hfin : (range fun s : ℝ => (F s).toDiffeomorph (X.bulkPt b)).Finite :=
    (finite_range Y.bulkPt).subset (by
      rintro _ ⟨s, rfl⟩
      exact ⟨_, ((F s).map_bulkPt b).symm⟩)
  have hsub : (range fun s : ℝ => (F s).toDiffeomorph (X.bulkPt b)).Subsingleton :=
    not_nontrivial_iff.1 fun h => (isPreconnected_range hc).infinite_of_nontrivial h hfin
  rw [← (F t).map_bulkPt, ← (F 0).map_bulkPt]
  exact hsub (mem_range_self t) (mem_range_self 0)

/-- A function which is constant on both sides of an interval is bounded when it is continuous. -/
theorem exists_abs_le_of_eq_zero {σ : ℝ → ℝ} (hσ : Continuous σ)
    (h0 : ∀ t, t ∉ Icc (0 : ℝ) 1 → σ t = 0) : ∃ S, ∀ t, |σ t| ≤ S := by
  obtain ⟨S, hS⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1) hσ.continuousOn
  refine ⟨S, fun t => ?_⟩
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · exact hS t ht
  · rw [h0 t ht, abs_zero]
    exact (abs_nonneg _).trans (hS 0 ⟨le_rfl, zero_le_one⟩)

/-- **The sheared isotopy.**  An isotopy which rests outside the unit interval and whose ends carry
the vectors `u b` at the bulk insertions to positive multiples of the vectors `v b` may be changed,
between its ends, so that every stage does. -/
theorem exists_rayIsotopy (D' : Double Y) {F : ℝ → WorldSheet.Iso X Y}
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞
      fun p : ℝ × X.carrier => (F p.1).toDiffeomorph p.2)
    (hrest : ∀ t, t ∉ Ioo (0 : ℝ) 1 → F t = F 0 ∨ F t = F 1)
    {u v : X.Bulk → EuclideanSpace ℝ (Fin 2)}
    (hu : ∀ b, IsPositivePair X.orientation (X.bulkPt b) (u b) (X.bulkVec b))
    (hv : ∀ b, IsPositivePair Y.orientation (Y.bulkPt ((F 0).bulkEquiv b)) (v b)
      (Y.bulkVec ((F 0).bulkEquiv b)))
    (h0 : ∀ b, ∃ c > (0 : ℝ), (mfderiv (𝓡∂ 2) (𝓡∂ 2) (F 0).toDiffeomorph (X.bulkPt b) (u b) :
      EuclideanSpace ℝ (Fin 2)) = c • v b)
    (h1 : ∀ b, ∃ c > (0 : ℝ), (mfderiv (𝓡∂ 2) (𝓡∂ 2) (F 1).toDiffeomorph (X.bulkPt b) (u b) :
      EuclideanSpace ℝ (Fin 2)) = c • v b) :
    ∃ F' : ℝ → WorldSheet.Iso X Y, F' 0 = F 0 ∧ F' 1 = F 1 ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞
        (fun p : ℝ × X.carrier => (F' p.1).toDiffeomorph p.2) ∧
      ∀ t b, ∃ c > (0 : ℝ), (mfderiv (𝓡∂ 2) (𝓡∂ 2) (F' t).toDiffeomorph (X.bulkPt b) (u b) :
        EuclideanSpace ℝ (Fin 2)) = c • v b := by
  classical
  have hend : ∀ t, t ∉ Ioo (0 : ℝ) 1 → ∀ b, ∃ c > (0 : ℝ),
      (mfderiv (𝓡∂ 2) (𝓡∂ 2) (F t).toDiffeomorph (X.bulkPt b) (u b) :
        EuclideanSpace ℝ (Fin 2)) = c • v b := fun t ht b => by
    rcases hrest t ht with h | h
    · rw [h]
      exact h0 b
    · rw [h]
      exact h1 b
  have step : ∀ s : Finset X.Bulk, ∃ F' : ℝ → WorldSheet.Iso X Y,
      (∀ t, t ∉ Ioo (0 : ℝ) 1 → F' t = F t) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞
        (fun p : ℝ × X.carrier => (F' p.1).toDiffeomorph p.2) ∧
      ∀ t, ∀ b ∈ s, ∃ c > (0 : ℝ),
        (mfderiv (𝓡∂ 2) (𝓡∂ 2) (F' t).toDiffeomorph (X.bulkPt b) (u b) :
          EuclideanSpace ℝ (Fin 2)) = c • v b := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨F, fun _ _ => rfl, hF, fun t b hb => absurd hb (Finset.notMem_empty b)⟩
    | insert a s ha ih =>
      obtain ⟨F', hF'e, hF's, hF'⟩ := ih
      have hF'0 : F' 0 = F 0 := hF'e 0 (by simp)
      have hF'b : ∀ t, (F' t).bulkEquiv = (F 0).bulkEquiv := fun t => by
        rw [bulkEquiv_eq hF's t, hF'0]
      set y := Y.bulkPt ((F 0).bulkEquiv a) with hy
      set germ : EuclideanSpace ℝ (Fin 2) := tangentCoord (Y.bulkVec ((F 0).bulkEquiv a))
        with hgerm
      have hFy : ∀ t b, (F' t).toDiffeomorph (X.bulkPt b) = Y.bulkPt ((F 0).bulkEquiv b) :=
        fun t b => by rw [(F' t).map_bulkPt, hF'b]
      let uu : ℝ → EuclideanSpace ℝ (Fin 2) := fun t =>
        mfderiv (𝓡∂ 2) (𝓡∂ 2) (F' t).toDiffeomorph (X.bulkPt a) (u a)
      have huu : ContDiff ℝ ∞ uu := contDiff_mfderiv_apply hF's (fun t => hFy t a) (u a)
      -- all pairs are positive
      obtain ⟨σ₀, -, hσ₀⟩ := exists_sign_isPositivePair Y.orientation y
      have hva : 0 < σ₀ * area (v a) germ := (hσ₀ _ _).1 (hv a)
      have hut : ∀ t, 0 < σ₀ * area (uu t) germ := fun t => by
        obtain ⟨c, hc, hbv⟩ := (F' t).map_bulkVec a
        rw [hF'b] at hbv
        have h := (isPositivePair_map_iff (F' t).preserves).2 (hu a)
        have key : ∀ (z : Y.carrier) (x₁ x₂ : EuclideanSpace ℝ (Fin 2)), z = y →
            IsPositivePair Y.orientation z x₁ x₂ → 0 < σ₀ * area x₁ x₂ := by
          rintro z x₁ x₂ rfl hz
          exact (hσ₀ _ _).1 hz
        have h' : 0 < σ₀ * area (uu t) (c • germ) := by
          have e := key _ _ _ (hFy t a) h
          rwa [show (mfderiv (𝓡∂ 2) (𝓡∂ 2) (F' t).toDiffeomorph (X.bulkPt a) (X.bulkVec a) :
            EuclideanSpace ℝ (Fin 2)) = c • germ from hbv] at e
        have e : area (uu t) (c • germ) = c * area (uu t) germ := by
          simp [area]
          ring
        rw [e, mul_left_comm] at h'
        exact pos_of_mul_pos_right h' hc.le
      have hσne : σ₀ ≠ 0 := fun h => by simp [h] at hva
      have hvw : area (v a) germ ≠ 0 := fun h => by simp [h] at hva
      let α : ℝ → ℝ := fun t => area (uu t) germ / area (v a) germ
      let β : ℝ → ℝ := fun t => area (v a) (uu t) / area (v a) germ
      have hα : ∀ t, 0 < α t := fun t => by
        rw [show α t = area (uu t) germ / area (v a) germ from rfl,
          ← mul_div_mul_left (area (uu t) germ) _ hσne]
        exact div_pos (hut t) hva
      have hcoord : ∀ i : Fin 2, ContDiff ℝ ∞ fun t => uu t i := fun i =>
        (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp huu
      have hαs : ContDiff ℝ ∞ α := by
        refine ContDiff.div_const ?_ _
        show ContDiff ℝ ∞ fun t => area (uu t) germ
        unfold area
        exact (((hcoord 0).mul contDiff_const).sub ((hcoord 1).mul contDiff_const))
      have hβs : ContDiff ℝ ∞ β := by
        refine ContDiff.div_const ?_ _
        show ContDiff ℝ ∞ fun t => area (v a) (uu t)
        unfold area
        exact ((contDiff_const.mul (hcoord 1)).sub (contDiff_const.mul (hcoord 0)))
      let σ : ℝ → ℝ := fun t => -(β t / α t)
      have hσs : ContDiff ℝ ∞ σ := (hβs.div hαs fun t => (hα t).ne').neg
      have hσ0 : ∀ t, t ∉ Ioo (0 : ℝ) 1 → σ t = 0 := fun t ht => by
        obtain ⟨c, -, e⟩ := hend t ht a
        have e' : uu t = c • v a := by
          simp only [uu]
          rw [hF'e t ht]
          exact e
        have e'' : area (v a) (uu t) = 0 := by
          rw [e']
          simp [area]
          ring
        simp only [σ, β, e'', zero_div, neg_zero]
      obtain ⟨S, hS⟩ := exists_abs_le_of_eq_zero hσs.continuous fun t ht =>
        hσ0 t fun h => ht (Ioo_subset_Icc_self h)
      let ℓ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := (area (v a) germ)⁻¹ •
        (germ 1 • EuclideanSpace.proj 0 - germ 0 • EuclideanSpace.proj 1)
      have hℓ : ∀ x, ℓ x = area x germ / area (v a) germ := fun x => by
        simp [ℓ, area]
        ring
      -- the shears
      have hcl : IsClosed (range Y.bulkPt \ {y}) := ((finite_range Y.bulkPt).sdiff).isClosed
      obtain ⟨ψ, hψs, hψ0, hψo, hψid, hψfix, hψd⟩ := exists_shear_family
        (p := y) Y.orientation (Y.bulkPt_interior _)
        (U := {z | 0 < D'.height z} ∩ (range Y.bulkPt \ {y})ᶜ)
        ((isOpen_lt continuous_const D'.isBoundaryDefining.contMDiff.continuous).inter
          hcl.isOpen_compl)
        ⟨D'.height_bulkPt_pos _, fun h => h.2 rfl⟩ ℓ (w := germ)
        (by rw [hℓ, area_self, zero_div]) hσs (hσ0 0 (by simp)) hS
      have hid : ∀ t b, Y.bulkPt b ≠ y → ψ t =ᶠ[𝓝 (Y.bulkPt b)] id := fun t b hb =>
        hψid t _ fun h => h.2 ⟨mem_range_self b, hb⟩
      have hbd : ∀ t, ∀ z ∈ (𝓡∂ 2).boundary Y.carrier, ψ t =ᶠ[𝓝 z] id := fun t z hz =>
        hψid t z fun h => h.1.ne' ((D'.isBoundaryDefining.eq_zero_iff z).2 hz)
      have hfixb : ∀ t b, ψ t (Y.bulkPt b) = Y.bulkPt b := fun t b => by
        by_cases hb : Y.bulkPt b = y
        · rw [hb, hψfix]
        · exact (hid t b hb).self_of_nhds
      have hvecb : ∀ t b, tangentCoord (mfderiv (𝓡∂ 2) (𝓡∂ 2) (ψ t) (Y.bulkPt b) (Y.bulkVec b)) =
          tangentCoord (Y.bulkVec b) := fun t b => by
        by_cases hb : Y.bulkPt b = y
        · obtain rfl : b = (F 0).bulkEquiv a := Y.bulkPt_injective hb
          refine (hψd t germ).trans ?_
          rw [hℓ, area_self, zero_div, mul_zero, zero_smul, add_zero]
        · exact Double.mfderiv_of_eventuallyEq_id (hid t b hb) _
      refine ⟨fun t => Double.postcompose (F' t) (ψ t) (hψo t) (hfixb t) (hvecb t) (hbd t),
        fun t ht => (Double.postcompose_eq_self (F' t) (ψ t) _ _ _ _ (hψ0 t (hσ0 t ht))).trans
          (hF'e t ht),
        hψs.comp (contMDiff_fst.prodMk hF's), fun t b hb => ?_⟩
      have hchain : (mfderiv (𝓡∂ 2) (𝓡∂ 2) (Double.postcompose (F' t) (ψ t) (hψo t) (hfixb t)
          (hvecb t) (hbd t)).toDiffeomorph (X.bulkPt b) (u b) : EuclideanSpace ℝ (Fin 2)) =
          mfderiv (𝓡∂ 2) (𝓡∂ 2) (ψ t) (Y.bulkPt ((F 0).bulkEquiv b))
            (show EuclideanSpace ℝ (Fin 2) from
              mfderiv (𝓡∂ 2) (𝓡∂ 2) (F' t).toDiffeomorph (X.bulkPt b) (u b)) := by
        have key : ∀ (z : Y.carrier) (x : EuclideanSpace ℝ (Fin 2)),
            z = Y.bulkPt ((F 0).bulkEquiv b) →
            (mfderiv (𝓡∂ 2) (𝓡∂ 2) (ψ t) z x : EuclideanSpace ℝ (Fin 2)) =
              mfderiv (𝓡∂ 2) (𝓡∂ 2) (ψ t) (Y.bulkPt ((F 0).bulkEquiv b)) x := by
          rintro z x rfl
          rfl
        exact (mfderiv_comp_apply _ ((ψ t).mdifferentiable (by simp) _)
          ((F' t).toDiffeomorph.mdifferentiable (by simp) _) _).trans (key _ _ (hFy t b))
      rcases Finset.mem_insert.1 hb with rfl | hb'
      · refine ⟨α t, hα t, hchain.trans ((hψd t (uu t)).trans ?_)⟩
        have hσα : σ t * ℓ (uu t) = -β t := by
          rw [hℓ]
          show -(β t / α t) * α t = -β t
          rw [neg_mul, div_mul_cancel₀ _ (hα t).ne']
        rw [hσα]
        have hframe : α t • v b + β t • germ = uu t := Double.area_smul_add_area_smul hvw (uu t)
        nth_rw 1 [← hframe]
        rw [add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero]
      · obtain ⟨c, hc, e⟩ := hF' t b hb'
        refine ⟨c, hc, hchain.trans ?_⟩
        exact (Double.mfderiv_of_eventuallyEq_id (hid t _ fun h =>
          ha ((F 0).bulkEquiv.injective (Y.bulkPt_injective h) ▸ hb')) _).trans e
  obtain ⟨F', hF'e, hF's, hF'⟩ := step Finset.univ
  exact ⟨F', hF'e 0 (by simp), hF'e 1 (by simp), hF's, fun t b => hF' t b (Finset.mem_univ b)⟩

end FurtherTheorems.FRSCovariance

end
