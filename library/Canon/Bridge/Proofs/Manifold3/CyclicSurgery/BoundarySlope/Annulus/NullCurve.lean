/-
The null curve of a side torus of an annulus whose arcs are homotopic into it.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Annulus.Halves
import Canon.Lemmas.Topology.CircleDegree
import Canon.Other.Proofs.Lemmas.Topology.CircleMapLoop

/-!
# A null curve on a side torus

A torus is made of the side of a band over an annulus and of a part of a set `A`.  When the paths
of `A` with ends on the annulus are homotopic with their ends fixed into the annulus, some curve
of the torus that winds once across both parts is null-homotopic in the space.

## Main results

* `CyclicSurgery.exists_null_curve`
-/

open Set Function Topology Real
open scoped unitInterval
open Path.Homotopic.Quotient renaming mk → qmk

noncomputable section

namespace CyclicSurgery

/-- The cancellation in the curve: two arcs with the two crossings of the band. -/
theorem homotopic_refl_cancel {X : Type*} [TopologicalSpace X] {a b x y : X}
    {ξ : Path x y} {η : Path y x} {u : Path a x} {v : Path b y} {ρ : Path b a}
    (hσ : (ρ.symm.trans v).Homotopic (u.trans ξ))
    (hη : ((v.trans η).trans u.symm).Homotopic ρ) :
    (ξ.trans η).Homotopic (Path.refl x) := by
  refine Path.Homotopic.Quotient.eq.1 ?_
  have h1 := Path.Homotopic.Quotient.eq.2 hσ
  have h2 := Path.Homotopic.Quotient.eq.2 hη
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.mk_refl] at h1 h2 ⊢
  calc (qmk ξ).trans (qmk η)
      = ((qmk u).symm.trans ((qmk u).trans (qmk ξ))).trans (qmk η) := by
        rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
          Path.Homotopic.Quotient.refl_trans]
    _ = (qmk u).symm.trans ((qmk ρ).symm.trans
          (((qmk v).trans (qmk η)).trans ((qmk u).symm.trans (qmk u)))) := by
        rw [← h1, Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.trans_refl]
        simp only [Path.Homotopic.Quotient.trans_assoc]
    _ = Path.Homotopic.Quotient.refl x := by
        rw [← Path.Homotopic.Quotient.trans_assoc ((qmk v).trans (qmk η)), h2,
          ← Path.Homotopic.Quotient.trans_assoc (qmk ρ).symm, Path.Homotopic.Quotient.symm_trans,
          Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.symm_trans]

/-- **The null curve.** -/
theorem exists_null_curve {X : Type*} [TopologicalSpace X]
    {c : (Circle × I) × ℝ → X} (hc : IsOpenEmbedding c) (s : ℝ) (Φ : C(Circle × Circle, X))
    (hΦ : IsEmbedding Φ) (hside : (range fun p => c (p, s)) = Φ '' {q | 0 ≤ (q.1 : ℂ).im})
    {x₀ x₁ : Circle} (hx₀ : Φ (1, 1) = c ((x₀, 0), s))
    (hx₁ : Φ (Circle.exp π, 1) = c ((x₁, 1), s)) {A : Set X}
    (hlow : ∀ q : Circle × Circle, (q.1 : ℂ).im ≤ 0 → Φ q ∈ A)
    (hrim : ∀ z e, (e = (0 : I) ∨ e = 1) → ∀ r : I, c ((z, e), (r : ℝ) * s) ∈ A)
    (harc : ∀ {a b : X} (η : Path a b), a ∈ range (fun p => c (p, 0)) →
      b ∈ range (fun p => c (p, 0)) → (∀ t, η t ∈ A) →
      ∃ ρ : Path a b, (∀ t, ρ t ∈ range fun p => c (p, 0)) ∧ η.Homotopic ρ) :
    ∃ γ : C(Circle, Circle × Circle), Circle.degree (ContinuousMap.fst.comp γ) = 1 ∧
      (Φ.comp γ).Nullhomotopic := by
  let ηT : Path ((Circle.exp π, 1) : Circle × Circle) (1, 1) :=
    { toFun := fun t => (Circle.exp (π * (1 + (t : ℝ))), 1)
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by
        refine Prod.ext ?_ rfl
        show Circle.exp (π * (1 + ((1 : I) : ℝ))) = 1
        rw [Icc.coe_one, show π * (1 + 1) = 2 * π by ring, Circle.exp_two_pi] }
  have hηlow : ∀ t : I, ((ηT t).1 : ℂ).im ≤ 0 := fun t => by
    show (Circle.exp (π * (1 + (t : ℝ))) : ℂ).im ≤ 0
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im,
      show π * (1 + (t : ℝ)) = π * t + π by ring, sin_add_pi, neg_nonpos]
    exact sin_nonneg_of_nonneg_of_le_pi (mul_nonneg pi_pos.le t.2.1)
      (mul_le_of_le_one_right pi_pos.le t.2.2)
  let cross : ∀ p : Circle × I, Path (c (p, 0)) (c (p, s)) := fun p =>
    { toFun := fun r => c (p, (r : ℝ) * s)
      continuous_toFun := hc.continuous.comp (by fun_prop)
      source' := by simp
      target' := by simp }
  let ηM : Path (c ((x₁, 1), s)) (c ((x₀, 0), s)) := (ηT.map Φ.continuous).cast hx₁.symm hx₀.symm
  let η' := ((cross (x₁, 1)).trans ηM).trans (cross (x₀, 0)).symm
  obtain ⟨ρ, hρG, hρ⟩ := harc η' ⟨_, rfl⟩ ⟨_, rfl⟩ (by
    have : range η' ⊆ A := by
      rw [Path.trans_range, Path.trans_range, Path.symm_range]
      refine union_subset (union_subset ?_ ?_) ?_
      · rintro _ ⟨r, rfl⟩; exact hrim _ _ (.inr rfl) r
      · rintro _ ⟨t, rfl⟩; exact hlow _ (hηlow t)
      · rintro _ ⟨r, rfl⟩; exact hrim _ _ (.inl rfl) r
    exact fun t => this (mem_range_self t))
  -- the path in the annulus, and the same one on the side
  have he : IsEmbedding fun p : Circle × I => c (p, 0) :=
    hc.isEmbedding.comp (isEmbedding_prodMkLeft 0)
  choose q hq using fun t => hρG (unitInterval.symm t)
  have hqc : Continuous q := he.continuous_iff.2
    ((ρ.continuous.comp unitInterval.continuous_symm).congr fun t => (hq t).symm)
  have hq0 : q 0 = (x₀, 0) := he.injective ((hq 0).trans (by simp))
  have hq1 : q 1 = (x₁, 1) := he.injective ((hq 1).trans (by simp))
  choose σ₀ hσim hσΦ using fun t => hside.subset ⟨q t, rfl⟩
  have hσc : Continuous σ₀ := hΦ.continuous_iff.2
    ((hc.continuous.comp (hqc.prodMk continuous_const)).congr fun t => (hσΦ t).symm)
  let σT : Path ((1, 1) : Circle × Circle) (Circle.exp π, 1) :=
    { toFun := σ₀
      continuous_toFun := hσc
      source' := hΦ.injective (by rw [hσΦ, hq0, hx₀])
      target' := hΦ.injective (by rw [hσΦ, hq1, hx₁]) }
  let σM : Path (c ((x₀, 0), s)) (c ((x₁, 1), s)) := (σT.map Φ.continuous).cast hx₀.symm hx₁.symm
  have hσ : (ρ.symm.trans (cross (x₁, 1))).Homotopic ((cross (x₀, 0)).trans σM) := by
    let F : (⟨fun t => c (q t, 0), hc.continuous.comp (by fun_prop)⟩ : C(I, X)).Homotopy
        ⟨fun t => c (q t, s), hc.continuous.comp (by fun_prop)⟩ :=
      { toFun := fun p => c (q p.2, (p.1 : ℝ) * s)
        continuous_toFun := hc.continuous.comp (by fun_prop)
        map_zero_left := fun t => by simp
        map_one_left := fun t => by simp }
    let idp : Path (0 : I) 1 := ⟨ContinuousMap.id I, rfl, rfl⟩
    have h := (Path.Homotopic.map_trans_evalAt F idp).pathCast
      (congrArg (fun p => c (p, (0 : ℝ))) hq0).symm (congrArg (fun p => c (p, s)) hq1).symm
    convert h using 1
    · ext t
      simp only [Path.cast_coe, Path.trans_apply]
      split_ifs
      · exact (hq _).symm
      · show c ((x₁, 1), _) = c (q 1, _)
        rw [hq1]
    · ext t
      simp only [Path.cast_coe, Path.trans_apply]
      split_ifs
      · show c ((x₀, 0), _) = c (q 0, _)
        rw [hq0]
      · exact hσΦ _
  have hloop : ((σT.trans ηT).map Φ.continuous).Homotopic (Path.refl _) := by
    have h := (homotopic_refl_cancel hσ hρ).pathCast hx₀ hx₀
    convert h using 1
    · rw [Path.map_trans]
      ext t
      simp only [Path.cast_coe, Path.trans_apply]
      split_ifs <;> rfl
    · ext t
      exact hx₀
  let γ := (σT.trans ηT).circleCurve
  refine ⟨γ, ?_, ?_⟩
  · have hγ : ∀ t : I, γ (Circle.exp (2 * π * t)) = (σT.trans ηT) t :=
      Path.circleCurve_exp _
    have hfirst : ∀ t : I, (t : ℝ) ≤ 1 / 2 →
        0 ≤ ((γ (Circle.exp (2 * π * t))).1 : ℂ).im := fun t ht => by
      rw [hγ, Path.trans_apply, dif_pos ht]
      exact hσim _
    have hsecond : ∀ t : I, 1 / 2 ≤ (t : ℝ) →
        ((γ (Circle.exp (2 * π * t))).1 : ℂ).im ≤ 0 := fun t ht => by
      rw [hγ, Path.trans_apply]
      split_ifs with h
      · rw [show (⟨2 * (t : ℝ), _⟩ : I) = 1 from Subtype.ext (by
          show 2 * (t : ℝ) = 1; linarith), σT.target]
        simp [Circle.coe_exp, Complex.exp_pi_mul_I]
      · exact hηlow _
    have him : ∀ t : I, (Circle.exp (2 * π * t) : ℂ).im = sin (2 * π * t) := fun t => by
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    refine degree_eq_one_of_halves _ ?_ ?_ (fun z hz => ?_) fun z hz => ?_
    · show (γ 1).1 = 1
      rw [Path.circleCurve_one]
    · show (γ (Circle.exp π)).1 = Circle.exp π
      rw [show π = 2 * π * ((⟨1 / 2, by norm_num⟩ : I) : ℝ) by
        show π = 2 * π * (1 / 2); ring, hγ, Path.trans_apply, dif_pos le_rfl,
        show (⟨2 * ((⟨1 / 2, _⟩ : I) : ℝ), _⟩ : I) = 1 from Subtype.ext (by
          show (2 : ℝ) * (1 / 2) = 1; norm_num), σT.target]
      show Circle.exp π = Circle.exp (2 * π * (1 / 2))
      ring_nf
    · obtain ⟨t, rfl⟩ := Canon.surjective_exp_two_pi z
      show 0 ≤ ((γ _).1 : ℂ).im
      rcases le_or_gt (t : ℝ) (1 / 2) with h | h
      · exact hfirst t h
      rcases t.2.2.lt_or_eq with h1 | h1
      · rw [him] at hz
        have : sin (2 * π * t - π) ≤ 0 := by rw [sin_sub_pi]; linarith
        have := sin_pos_of_pos_of_lt_pi (show 0 < 2 * π * t - π by nlinarith [pi_pos])
          (by nlinarith [pi_pos])
        linarith
      · rw [hγ, show t = 1 from Subtype.ext h1, Path.target]
        simp
    · obtain ⟨t, rfl⟩ := Canon.surjective_exp_two_pi z
      show ((γ _).1 : ℂ).im ≤ 0
      rcases le_or_gt (1 / 2) (t : ℝ) with h | h
      · exact hsecond t h
      rcases t.2.1.eq_or_lt with h0 | h0
      · rw [hγ, show t = 0 from Subtype.ext h0.symm, Path.source]
        simp
      · rw [him] at hz
        have := sin_pos_of_pos_of_lt_pi (show 0 < 2 * π * (t : ℝ) by positivity)
          (by nlinarith [pi_pos])
        linarith
  · have h2 : Φ.comp γ = ((σT.trans ηT).map Φ.continuous).circleCurve :=
      ContinuousMap.ext fun z => by
        obtain ⟨t, rfl⟩ := Canon.surjective_exp_two_pi z
        show Φ (γ _) = _
        rw [Path.circleCurve_exp, Path.circleCurve_exp]
        rfl
    have h3 : (Path.refl (Φ (1, 1))).circleCurve = ContinuousMap.const Circle (Φ (1, 1)) :=
      ContinuousMap.ext fun z => by
        obtain ⟨t, rfl⟩ := Canon.surjective_exp_two_pi z
        simp [Path.circleCurve_exp]
    exact ⟨Φ (1, 1), h2 ▸ h3 ▸ Canon.homotopic_circleCurve hloop⟩

end CyclicSurgery
