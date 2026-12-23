/-
The exponent of the dual knot of a surgery that is two solid tori.
-/
import Canon.Knot.DoublyPrimitive.Proofs.LensRecognition
import Canon.Lemmas.FloerAnalysis.SURG.SurfaceCircleMap
import Canon.Lemmas.FloerLinks.Greene.Recognition.Exponent
import Canon.Lemmas.FloerLinks.Greene.Recognition.Setting
import Canon.Lemmas.Manifold3.SurgeryHomology

/-!
# The exponent of the dual knot

Let the `p`-surgery of a knot along a zero-framed tube be two solid tori, and let a loop off the
knot, of linking number `w` with it, be a core of the first.  Then the surgery is `L(p, a)` for
some `a` and the dual knot has an exponent `b` with `b w ≡ ± 1` modulo `p`.

## Main results

* `FloerLinks.Greene.exists_circleMap_of_meridian_eq_zero`: if the meridian of the second
  torus does not run along the first, the first carries a map to the circle of the whole space.
* `FloerLinks.Greene.exists_lensSpace_dualClass`: the lens space and the exponent.
-/

open Metric Set Topology FundamentalGroup
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerLinks.Greene

open Manifold3 SolidTorusExtension

/-- A closed path of length `2π` is a map of the circle. -/
theorem exists_circleMap_eqOn {Z : Type*} [TopologicalSpace Z] {δ : ℝ → Z} (hc : Continuous δ)
    (hper : δ (2 * π) = δ 0) :
    ∃ c : C(Circle, Z), ∀ t ∈ Icc 0 (2 * π), c (Circle.exp t) = δ t := by
  obtain ⟨c, hc'⟩ := exists_circleMap
    ({ toFun := fun s : unitInterval => δ (2 * π * s)
       continuous_toFun := hc.comp (by fun_prop)
       source' := by simp
       target' := by simp [hper] } : Path (δ 0) (δ 0))
  refine ⟨c, fun t ht => ?_⟩
  have h := hc' ⟨t / (2 * π), div_nonneg ht.1 Real.two_pi_pos.le,
    (div_le_one Real.two_pi_pos).2 ht.2⟩
  simp only [Path.coe_mk_mk] at h
  convert h using 2 <;> field_simp

/-- A periodic closed path is a map of the circle everywhere. -/
theorem exists_circleMap_of_periodic {Z : Type*} [TopologicalSpace Z] {δ : ℝ → Z}
    (hc : Continuous δ) (hper : Function.Periodic δ (2 * π)) :
    ∃ c : C(Circle, Z), ∀ t, c (Circle.exp t) = δ t := by
  obtain ⟨c, hc'⟩ := exists_circleMap_eqOn hc (by simpa using hper 0)
  have h2 : Function.Periodic (fun t => (δ t, Circle.exp t)) (2 * π) := fun t => by
    simp [hper t]
  refine ⟨c, fun t => ?_⟩
  obtain ⟨y, hy, hty⟩ := h2.exists_mem_Ico₀ Real.two_pi_pos t
  simp only [Prod.mk.injEq] at hty
  rw [hty.1, hty.2, hc' y (Ico_subset_Icc_self hy)]

/-- The winding number by lifts is the degree. -/
theorem HasWinding.degree_eq {h : ℝ → Circle} {d : ℤ} (hw : HasWinding h d)
    {g : C(Circle, Circle)} (heq : ∀ t ∈ Icc 0 (2 * π), g (Circle.exp t) = h t) :
    Circle.degree g = d := by
  obtain ⟨l, hl, hlh, hld⟩ := hw
  obtain ⟨G, hG⟩ := Circle.exists_lift g
  have : Fact ((0 : ℝ) ≤ 2 * π) := ⟨Real.two_pi_pos.le⟩
  have : PreconnectedSpace (Icc (0 : ℝ) (2 * π)) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
  have : Nonempty (Icc (0 : ℝ) (2 * π)) := ⟨⟨0, left_mem_Icc.2 Real.two_pi_pos.le⟩⟩
  obtain ⟨m, hm⟩ := Circle.exists_int_of_exp_eq (F := fun t : Icc (0 : ℝ) (2 * π) => G t)
    (G := fun t => l t) (by fun_prop) (by fun_prop) fun t => by rw [hG, heq t t.2, hlh]
  refine Circle.degree_eq_of_lift G.continuous hG (t := 0) ?_
  have h1 := hm ⟨2 * π, right_mem_Icc.2 Real.two_pi_pos.le⟩
  have h0 := hm ⟨0, left_mem_Icc.2 Real.two_pi_pos.le⟩
  simp only at h0 h1
  rw [zero_add, h1, h0, hld]
  ring

section

variable {X : Type*} [TopologicalSpace X] {j g : closedBall (0 : ℂ) 1 × Circle → X}

/-- If the meridian of the second solid torus does not run along the first, the coordinate along
the first extends to a map of the whole space to the circle. -/
theorem exists_circleMap_of_meridian_eq_zero (hj : IsClosedEmbedding j) (hg : IsClosedEmbedding g)
    (hcov : range j ∪ range g = univ)
    (hint : range j ∩ range g = j '' {x | ‖(x.1 : ℂ)‖ = 1})
    (hbd : g '' {x | ‖(x.1 : ℂ)‖ = 1} = j '' {x | ‖(x.1 : ℂ)‖ = 1})
    (γ : C(Circle, Circle × Circle))
    (hγ : ∀ u, g (solidTorusMeridian u) = j (torusToSolidTorus (γ u)))
    (h0 : Torus.loopClass γ 1 = 0) : ∃ F : C(X, Circle), ∀ x, F (j x) = x.2 := by
  classical
  obtain ⟨U, g', hg', hr, hint', hbd', hglue, hU⟩ := exists_linear_gluing hj hg hint hbd γ hγ
  have h10 : (U : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0 := by
    simpa [hU, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0
  have : Nonempty (closedBall (0 : ℂ) 1 × Circle) :=
    ⟨(⟨0, mem_closedBall_self zero_le_one⟩, 1)⟩
  set d := (U : Matrix (Fin 2) (Fin 2) ℤ) 1 1
  let F : X → Circle := fun x =>
    if x ∈ range j then (Function.invFun j x).2 else (Function.invFun g' x).2 ^ d
  have hFj : ∀ x, F (j x) = x.2 := fun x => by
    simp only [F, if_pos (mem_range_self x), Function.leftInverse_invFun hj.injective x]
  have hFg : ∀ y, F (g' y) = y.2 ^ d := fun y => by
    by_cases hy : g' y ∈ range j
    · obtain ⟨x, hx, hxy⟩ : g' y ∈ g' '' {x | ‖(x.1 : ℂ)‖ = 1} := by
        rw [hbd', ← hint']
        exact ⟨hy, mem_range_self y⟩
      obtain rfl := hg'.injective hxy
      rw [← range_torusToSolidTorus] at hx
      obtain ⟨q, rfl⟩ := hx
      rw [hglue, hFj]
      simp [torusToSolidTorus, Torus.monomialMap_apply, h10, d]
    · simp only [F, if_neg hy, Function.leftInverse_invFun hg'.injective y]
  have hFc : ContinuousOn F (range j ∪ range g') := by
    refine ContinuousOn.union_of_isClosed ?_ ?_ hj.isClosed_range hg'.isClosed_range
    · rw [← image_univ, hj.isInducing.continuousOn_image_iff]
      exact (continuous_snd.congr fun x => (hFj x).symm).continuousOn
    · rw [← image_univ, hg'.isInducing.continuousOn_image_iff]
      exact ((continuous_snd.zpow d).congr fun x => (hFg x).symm).continuousOn
  rw [hr, hcov, continuousOn_univ] at hFc
  exact ⟨⟨F, hFc⟩, hFj⟩

end

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {k : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {T : Knot.Tube k}

/-- **The class of the dual knot.** If the `p`-surgery along a zero-framed tube is two solid tori
and a loop off the knot of linking number `w` goes once along the first, the surgery is a lens
space of order `p` in which the dual knot has an exponent `b` with `b w ≡ ± 1`. -/
theorem exists_lensSpace_dualClass (hT : T.IsZeroFramed) {p : ℕ} (hp : 2 ≤ p)
    {oM : Manifold.Orientation (𝓡 3) M}
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![(p : ℤ)] ![1] oM)
    {C : Knot.Link (𝓡 3) M 1} {V : Knot.Tube C} {r s : ℤ}
    {Φ : k.complement ≃ₜ (C.carrierᶜ : Set M)} (hdet : s * p - r = 1)
    (hglue : ∀ (y : k.complement) (t u θ : ℝ),
      (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = T 0 (θ + (s : ℝ) * t,
        Complex.exp ((u : ℂ) + (((p : ℤ) : ℝ) * θ + (r : ℝ) * t : ℝ) * Complex.I)) →
      (Φ y : M) = V 0 (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)))
    {τ₁ τ₂ : closedBall (0 : ℂ) 1 × Circle → M} (h₁ : IsClosedEmbedding τ₁)
    (h₂ : IsClosedEmbedding τ₂) (hcov : range τ₁ ∪ range τ₂ = univ)
    (hint : range τ₁ ∩ range τ₂ = τ₁ '' {x | ‖(x.1 : ℂ)‖ = 1})
    (hbd : τ₂ '' {x | ‖(x.1 : ℂ)‖ = 1} = τ₁ '' {x | ‖(x.1 : ℂ)‖ = 1})
    {δ : ℝ → k.complement} (hδc : Continuous δ) (hδper : δ (2 * π) = δ 0) {w : ℤ}
    (hlink : HasLinking k (fun t => (δ t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) w)
    (hδ : ∀ t, (Φ (δ t) : M) ∈ range τ₁) {φ : C(↥(range τ₁), Circle)}
    (hφ : HasWinding (fun t => φ ⟨(Φ (δ t) : M), hδ t⟩) 1) :
    ∃ (a b : ℤ) (e : M ≃ₜ Manifold3.LensSpace p a), IsCoprime (p : ℤ) a ∧
      ((p : ℤ) ∣ b * w - 1 ∨ (p : ℤ) ∣ b * w + 1) ∧
      HasExponent (Manifold3.LensSpace.mk p a) p a (fun t => e (C 0 t)) b := by
  -- the curve of the meridian of the second torus
  obtain ⟨γ, hγ⟩ : ∃ γ : C(Circle, Circle × Circle),
      ∀ v, τ₂ (solidTorusMeridian v) = τ₁ (torusToSolidTorus (γ v)) := by
    obtain ⟨h, hh⟩ := exists_homeomorph_of_range_eq_image
      (h₂.isEmbedding.comp isEmbedding_torusToSolidTorus)
      (h₁.isEmbedding.comp isEmbedding_torusToSolidTorus) (T := univ) (by
        rw [range_comp, range_torusToSolidTorus, hbd, image_univ, range_comp,
          range_torusToSolidTorus])
    refine ⟨⟨fun v => ((h (v, 1)) : Circle × Circle), by fun_prop⟩, fun v => ?_⟩
    exact (congrArg τ₂ (torusToSolidTorus_one v).symm).trans (hh (v, 1)).symm
  -- the loop `δ` in the first torus, and its winding number
  obtain ⟨cδ, hcδ⟩ := exists_circleMap_eqOn hδc hδper
  have hmem : ∀ v, (Φ (cδ v) : M) ∈ range τ₁ := fun v => by
    obtain ⟨t, rfl⟩ := exists_unitInterval_exp_eq v
    rw [hcδ _ ⟨mul_nonneg Real.two_pi_pos.le t.2.1,
      mul_le_of_le_one_right Real.two_pi_pos.le t.2.2⟩]
    exact hδ _
  let E := h₁.isEmbedding.toHomeomorph
  let δ₁ : C(Circle, closedBall (0 : ℂ) 1 × Circle) :=
    ⟨fun v => E.symm ⟨(Φ (cδ v) : M), hmem v⟩, by fun_prop⟩
  have hδ₁ : ∀ v, τ₁ (δ₁ v) = Φ (cδ v) := fun v =>
    congrArg Subtype.val (E.apply_symm_apply ⟨(Φ (cδ v) : M), hmem v⟩)
  let φ₁ : C(closedBall (0 : ℂ) 1 × Circle, Circle) := φ.comp ⟨E, E.continuous⟩
  have hwind : winding δ₁ = 1 ∨ winding δ₁ = -1 := by
    have hd : Circle.degree (φ₁.comp δ₁) = 1 := hφ.degree_eq fun t ht => by
      show φ (E (E.symm _)) = _
      rw [E.apply_symm_apply]
      congr 3
      exact congrArg Φ (hcδ t ht)
    have hh : φ₁.comp (corePower (winding δ₁)) =
        (φ₁.comp (corePower 1)).comp ⟨fun v : Circle => v ^ winding δ₁, continuous_zpow _⟩ := by
      ext v : 1
      simp [corePower]
    rw [Circle.degree_eq_of_homotopic
      ((ContinuousMap.Homotopic.refl φ₁).comp (exists_homotopic_corePower δ₁)), hh,
      Circle.degree_comp, Circle.degree_zpow] at hd
    exact Int.eq_one_or_neg_one_of_mul_eq_one (v := Circle.degree (φ₁.comp (corePower 1)))
      (by linarith)
  -- the first homology has order `p`
  have hcard : ∀ P : M, Nat.card (Abelianization (FundamentalGroup M P)) = p := fun P => by
    simpa using hM.card_abelianization (T.isZeroFramed_iff_forall_hasFraming_zero.1 hT 0) P
  have hc1 : Torus.loopClass γ 1 ≠ 0 := fun h0 => by
    obtain ⟨F, hF⟩ := exists_circleMap_of_meridian_eq_zero h₁ h₂ hcov hint hbd γ hγ h0
    let c : C(Circle, M) := ⟨fun v => τ₁ (corePower 1 v),
      h₁.continuous.comp (corePower 1).continuous⟩
    let W : FundamentalGroup M (c 1) →* Multiplicative ℤ :=
      (Circle.fundamentalGroupEquiv (F (c 1))).toMonoidHom.comp (FundamentalGroup.map F (c 1))
    have hW : W (circleClass c) = Multiplicative.ofAdd 1 := by
      refine ((Circle.representsLoop_iff _ _).1 ((representsLoop_circleClass c).map F)).trans ?_
      congr 1
      rw [← Circle.degree_id]
      congr 1
      ext v
      simp [c, hF, corePower]
    have : Finite (Abelianization (FundamentalGroup M (c 1))) :=
      Nat.finite_of_card_ne_zero (by rw [hcard]; omega)
    have h1 := congrArg (Abelianization.lift W)
      (pow_card_eq_one' (x := Abelianization.of (circleClass c)))
    rw [map_pow, Abelianization.lift_apply_of, hW, map_one (Abelianization.lift W), hcard] at h1
    have h2 : (p : ℤ) • (1 : ℤ) = 0 := by
      simpa using congrArg Multiplicative.toAdd h1
    simp at h2
    omega
  have key := exists_homeomorph_lensSpace h₁ h₂ hcov hint hbd γ hγ hc1
  have hn0 : 0 < (Torus.loopClass γ 1).natAbs := Int.natAbs_pos.2 hc1
  generalize (Torus.loopClass γ 1).natAbs = n at key hn0
  generalize Torus.loopClass γ 0 = a at key
  obtain ⟨hco, e, ε, hε, hexp⟩ := key
  have hf : IsQuotientMap (LensSpace.mk n a) := isQuotientMap_quotient_mk'
  obtain rfl : p = n := by
    let P : M := τ₁ (⟨0, mem_closedBall_self zero_le_one⟩, 1)
    obtain ⟨E₂⟩ := ComplexSphere.nonempty_fundamentalGroup_mulEquiv_of_cyclic hf
      (Circle.isPrimitiveRoot_exp_two_pi_div n hn0.ne') hn0 hco (LensSpace.mk_eq_mk_iff n a) (e P)
    let E₃ : FundamentalGroup M P ≃* FundamentalGroup (LensSpace n a) (e P) :=
      MulEquiv.ofBijective _ (FundamentalGroup.map_homeomorph_bijective e P)
    rw [← hcard P, Nat.card_congr ((E₃.trans E₂).abelianizationCongr.trans
      Abelianization.equivOfComm.symm).toEquiv, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  -- exponents through a map to the circle
  obtain ⟨u, hu⟩ := FloerAnalysis.Surgery.exists_circleMap_degree_tube k T hM.2.1 hT
  let μ : C(Circle, k.complement) := ⟨fun v => ⟨T 0 (0, (v : ℂ)),
    T.mem_complement 0 0 v.coe_ne_zero⟩,
      ((T.contMDiff 0).continuous.comp (by fun_prop)).subtype_mk _⟩
  have huμ : Circle.degree (u.comp μ) = 1 :=
    hu μ (fun _ => 0) (fun t => t) (fun _ => 1) 1 0 continuous_const continuous_id continuous_const
      (fun _ => one_pos) (fun _ => rfl) (fun _ => by simp) (fun _ => by simp) fun t => by
        simp [μ, Circle.coe_exp]
  let i : C((C.carrierᶜ : Set M), M) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨x, hx⟩ := exists_hasExponent_degree_mul hf hn0 hco (LensSpace.mk_eq_mk_iff p a)
    (fun _ => rfl) huμ (((e : C(M, LensSpace p a)).comp i).comp (Φ : C(_, _)))
  -- the loop `δ`
  have hw : Circle.degree (u.comp cδ) = w := by
    refine (hlink T hM.2.1 u (fun m hm => ?_) δ fun _ => rfl).degree_eq fun t ht => by
      simp [hcδ t ht]
    obtain ⟨l, hl⟩ := Circle.exists_lift (u.comp μ)
    refine ⟨l, l.continuous, fun t => (hl t).trans (congrArg u (Subtype.ext ?_)), ?_⟩
    · rw [hm]
      simp [μ, Circle.coe_exp]
    · have := Circle.lift_add_two_pi l.continuous hl 0
      rwa [zero_add, huμ] at this
  have hxw : ε * winding δ₁ ≡ w * x [ZMOD p] := by
    refine HasExponent.modEq hf hn0 hco (LensSpace.mk_eq_mk_iff p a)
      (γ := fun t => e (τ₁ (δ₁ (Circle.exp t)))) (e.continuous.comp (h₁.continuous.comp
        (δ₁.continuous.comp Circle.exp.continuous))) (by simp) (hexp δ₁) ?_
    simp only [hδ₁]
    rw [← hw]
    exact hx cδ
  -- the loop next to the dual knot
  obtain ⟨cC, hcC⟩ := exists_circleMap_of_periodic (δ := fun t : ℝ => (⟨T 0 (0 + (s : ℝ) * t,
      Complex.exp ((((0 : ℝ) : ℂ)) + (((p : ℤ) : ℝ) * 0 + (r : ℝ) * t : ℝ) * Complex.I)),
      T.mem_complement 0 _ (Complex.exp_ne_zero _)⟩ : k.complement))
    (((T.contMDiff 0).continuous.comp (by fun_prop)).subtype_mk _) fun t => Subtype.ext (by
      have h := (show Function.Periodic (fun x : ℝ => T 0 (x, Complex.exp ((((0 : ℝ) : ℂ)) +
          (((p : ℤ) : ℝ) * 0 + (r : ℝ) * (t + 2 * π) : ℝ) * Complex.I))) (2 * π)
          from fun x => T.periodic 0 x _).int_mul s (0 + s * t)
      simp only at h ⊢
      rw [show (0 : ℝ) + s * (t + 2 * π) = 0 + s * t + s * (2 * π) by ring]
      refine h.trans ?_
      congr 2
      rw [← mul_one
          (Complex.exp (((0 : ℝ) : ℂ) + (((p : ℤ) : ℝ) * 0 + (r : ℝ) * t : ℝ) * Complex.I)),
        ← Complex.exp_int_mul_two_pi_mul_I r, ← Complex.exp_add]
      congr 1
      push_cast
      ring)
  have hCr : Circle.degree (u.comp cC) = r :=
    hu cC (fun t => 0 + (s : ℝ) * t) (fun t => (r : ℝ) * t) (fun _ => 1) r s (by fun_prop)
      (by fun_prop) continuous_const (fun _ => one_pos) (fun _ => rfl) (fun _ => by ring)
      (fun _ => by ring) fun t => by
        rw [hcC]
        simp
  refine ⟨a, r * x, e, hco, ?_, ?_⟩
  · -- `r ≡ -1` and `w x ≡ ± 1`
    have hr : (p : ℤ) ∣ r + 1 := ⟨s, by linarith⟩
    obtain ⟨c₁, hc₁⟩ := Int.modEq_iff_dvd.1 hxw
    obtain ⟨c₂, hc₂⟩ := hr
    have hr' : r = p * c₂ - 1 := by linarith
    rcases hε with rfl | rfl <;> rcases hwind with hδw | hδw <;> rw [hδw] at hc₁
    · exact Or.inr ⟨c₂ * (w * x) - c₁, by rw [hr']; linear_combination (-1 : ℤ) * hc₁⟩
    · exact Or.inl ⟨c₂ * (w * x) - c₁, by rw [hr']; linear_combination (-1 : ℤ) * hc₁⟩
    · exact Or.inl ⟨c₂ * (w * x) - c₁, by rw [hr']; linear_combination (-1 : ℤ) * hc₁⟩
    · exact Or.inr ⟨c₂ * (w * x) - c₁, by rw [hr']; linear_combination (-1 : ℤ) * hc₁⟩
  · have hG : ∀ (σ : ℝ) (t : ℝ), V 0 (t + 2 * π, (σ : ℂ)) = V 0 (t, (σ : ℂ)) := fun σ t =>
      V.periodic 0 t _
    have hCc : Continuous fun t => e (C 0 t) := e.continuous.comp (C.contMDiff 0).continuous
    obtain ⟨b, hb⟩ := exists_hasExponent hf hn0 hco (LensSpace.mk_eq_mk_iff p a) hCc
      (by simpa using congrArg e (C.periodic 0 0))
    refine hb.congr ?_
    have hx' := hx cC
    rw [hCr] at hx'
    refine HasExponent.modEq_of_homotopy hf hn0 hco (LensSpace.mk_eq_mk_iff p a)
      (fun y => e (V 0 (y.2, ((y.1 : ℝ) : ℂ))))
      (e.continuous.comp ((V.contMDiff 0).continuous.comp (by fun_prop)))
      (fun σ => by simpa using congrArg e (V.periodic 0 0 ((σ : ℝ) : ℂ))) ?_ ?_
    · simpa [V.core] using hb
    · obtain ⟨Γ, hΓ, hend⟩ := hx'
      refine ⟨Γ, fun t ht => (hΓ t ht).trans (congrArg e ?_), hend⟩
      refine (hglue (cC (Circle.exp t)) t 0 0 (by rw [hcC])).trans ?_
      simp

end FloerLinks.Greene

end
