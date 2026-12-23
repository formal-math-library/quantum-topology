/-
Nonseparating spheres in oriented three-manifolds whose separating spheres bound balls.
-/
import Canon.Bridge.Proofs.KneserMilnor.DoubleCap
import Canon.Bridge.Proofs.KneserMilnor.Standard

/-!
# Nonseparating spheres

* `KneserMilnor.eq_of_glued_polarChart`: orientability fixes the twist of a glued shell.
* `KneserMilnor.nonempty_homeomorph_circle_prod_sphere_of_nonseparating`: when separating spheres
  bound balls, a nonseparating sphere which bounds no ball makes the manifold the product of a
  circle and a sphere.
-/

open Set Metric Filter Function Topology TopManifold

noncomputable section

universe u

namespace KneserMilnor

open Canon Canon.SphereThree

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private abbrev S2 := sphere (0 : E3) 1

private theorem one_lt_rank : 1 < Module.rank ℝ E3 := by
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num

private theorem norm_sign {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (x : E3) : ‖σ • x‖ = ‖x‖ := by
  rcases hσ with rfl | rfl <;> simp

/-- The antipodal map or the identity of the sphere. -/
def signSphere {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (v : S2) : S2 :=
  ⟨σ • (v : E3), mem_sphere_zero_iff_norm.2
    ((norm_sign hσ _).trans (mem_sphere_zero_iff_norm.1 v.2))⟩

/-- The antipodal map is an involution of the sphere. -/
theorem signSphere_signSphere {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (v : S2) :
    signSphere hσ (signSphere hσ v) = v :=
  Subtype.ext (by rcases hσ with rfl | rfl <;> simp [signSphere])

/-- In an oriented manifold a punctured chart which is near one point a positive homothety of
another one is near no point a negative one. -/
theorem not_lt_zero_of_polarCharts {N : OrientedManifold.{u} 3} {T κ : E3 → N.carrier}
    (hT : IsOpenEmbedding (({0}ᶜ : Set E3).domRestrict T))
    (hκ : IsOpenEmbedding (({0}ᶜ : Set E3).domRestrict κ)) {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) {x₁ x₂ : E3}
    (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0) (h₁ : ∀ᶠ y in 𝓝 x₁, T y = κ (a₁ • y))
    (h₂ : ∀ᶠ y in 𝓝 x₂, T y = κ (a₂ • y)) : ¬a₂ < 0 := by
  intro ha₂
  have hN := N.isTopologicalManifold
  have := hN.t2Space
  have := regularSpace_of_manifold hN
  let V : Set Space3.{u} := ULift.down ⁻¹' ({0}ᶜ : Set E3)
  have hV : IsOpen V := isOpen_compl_singleton.preimage continuous_uliftDown
  have hfam := isFamilyOn_localClass N.orientation hN
  have hint : ∀ {f : E3 → N.carrier}, IsOpenEmbedding (({0}ᶜ : Set E3).domRestrict f) →
      ∀ x ∈ ({0}ᶜ : Set E3), f x ∈ TopManifold.manifoldInterior 3 N.carrier := fun {f} hf x hx =>
    (mem_manifoldInterior_iff_of_embedding hV (isOpenEmbedding_domRestrict_down hf)
      (x := (⟨x⟩ : Space3.{u})) hx).2
      (fun {_} hb => notMem_boundary_of_mem_source
        Homeomorph.ulift.toOpenPartialHomeomorph (mem_univ _) hb)
  -- the family which the second chart carries
  obtain ⟨ν, hν, hκν⟩ : ∃ ν : ClassFamily 3 N.carrier,
      IsFamilyOn ν (TopManifold.manifoldInterior 3 N.carrier) ∧
        ∀ x ∈ V, Carries stdClass ν (κ ∘ ULift.down) x := by
    rcases carries_or_carries_neg (isFamilyOn_stdClass_of_isOpen hV) hfam
      (isPreconnected_compl_point 0) (isOpenEmbedding_domRestrict_down hκ)
      (fun x hx => hint hκ _ hx) with h | h
    · exact ⟨_, hfam, h⟩
    · exact ⟨_, hfam.neg, h⟩
  have hev : ∀ (a : ℝ) (x : E3), (∀ᶠ y in 𝓝 x, T y = κ (a • y)) →
      (κ ∘ ULift.down) ∘ liftMap (fun v => a • v) =ᶠ[𝓝 (⟨x⟩ : Space3.{u})] T ∘ ULift.down :=
    fun a x h => ((continuous_uliftDown.tendsto (⟨x⟩ : Space3.{u})).eventually h).mono
      fun _ hy => hy.symm
  have hpos : Carries stdClass ν (T ∘ ULift.down) (⟨x₁⟩ : Space3.{u}) :=
    ((carries_smul ha₁ _).comp (hκν _ (smul_ne_zero ha₁.ne' hx₁))).congr (hev a₁ x₁ h₁)
  have hneg : Carries stdClass (-ν) (T ∘ ULift.down) (⟨x₂⟩ : Space3.{u}) := by
    refine ((carries_smul_of_neg ha₂ _).comp ?_).congr (hev a₂ x₂ h₂)
    exact (hκν _ (smul_ne_zero ha₂.ne hx₂)).neg
  exact hν.ne_neg (hint hT x₂ hx₂) ((carries_of_carries (isFamilyOn_stdClass_of_isOpen hV) hν
    (isPreconnected_compl_point 0) (isOpenEmbedding_domRestrict_down hT)
    (fun x hx => hint hT _ hx) hx₁ hpos hx₂).unique hneg)

/-- Orientability fixes the twist: two signs agree if a punctured chart is near two points
positive homotheties of another one, up to these signs. -/
theorem eq_of_glued_polarChart {N : OrientedManifold.{u} 3} {T κ : E3 → N.carrier}
    (hT : IsOpenEmbedding (({0}ᶜ : Set E3).domRestrict T))
    (hκ : IsOpenEmbedding (({0}ᶜ : Set E3).domRestrict κ)) {b₁ b₂ σ₁ σ₂ : ℝ} (hb₁ : 0 < b₁)
    (hb₂ : 0 < b₂) (hσ₁ : σ₁ = 1 ∨ σ₁ = -1) (hσ₂ : σ₂ = 1 ∨ σ₂ = -1) {x₁ x₂ : E3} (hx₁ : x₁ ≠ 0)
    (hx₂ : x₂ ≠ 0) (h₁ : ∀ᶠ y in 𝓝 x₁, T y = κ ((b₁ * σ₁) • y))
    (h₂ : ∀ᶠ y in 𝓝 x₂, T y = κ ((b₂ * σ₂) • y)) : σ₁ = σ₂ := by
  rcases hσ₁ with rfl | rfl <;> rcases hσ₂ with rfl | rfl
  · rfl
  · exact absurd (by linarith) (not_lt_zero_of_polarCharts hT hκ (by linarith) hx₁ hx₂ h₁ h₂)
  · exact absurd (by linarith) (not_lt_zero_of_polarCharts hT hκ (by linarith) hx₂ hx₁ h₂ h₁)
  · rfl

/-- The chart at the pole in exponential polar coordinates. -/
theorem inversionDisc_four_exp_smul (v : S2) (t : ℝ) :
    inversionDisc 4 (Real.exp (Real.log 4 - t) • (v : E3)) =
      toSphereThree (Real.exp t • (v : E3)) := by
  rw [inversionDisc_apply (by norm_num) (exp_smul_ne_zero v _), norm_exp_smul, smul_smul]
  congr 2
  rw [Real.exp_sub, Real.exp_log (by norm_num)]
  field_simp

variable {N : OrientedManifold.{u} 3} {c : S2 × ℝ → N.carrier}

/-- When separating spheres bound balls, a nonseparating sphere which bounds no ball makes the
manifold the product of a circle and a sphere. -/
theorem nonempty_homeomorph_circle_prod_sphere_of_nonseparating [CompactSpace N.carrier]
    [ConnectedSpace N.carrier]
    (hN : ∀ d : S2 × ℝ → N.carrier, IsOpenEmbedding d →
      ¬IsPreconnected (range fun v : S2 => d (v, 0))ᶜ →
      Manifold3.BoundsBall (range fun v : S2 => d (v, 0)))
    (hc : IsOpenEmbedding c)
    (hcon : IsPreconnected (range fun v : S2 => c (v, 0))ᶜ)
    (hball : ¬Manifold3.BoundsBall (range fun v : S2 => c (v, 0))) :
    Nonempty (N.carrier ≃ₜ Circle × S2) := by
  have := N.isTopologicalManifold.t2Space
  obtain ⟨A, p, q, J, -, hA, hp, hq, hJ, hJW, hpq, hJp, hJq⟩ := exists_doubleCap hc hcon
  obtain ⟨e⟩ := nonempty_homeomorph_sphere_doubleCap hN hc hball hp hq hJ hJW hpq hJp hJq
  obtain ⟨g, -, σ₁, σ₂, hσ₁, hσ₂, hgp, hgq⟩ := exists_isMove_two_balls
    (e.isOpenEmbedding.comp hp) (e.isOpenEmbedding.comp hq)
    (disjoint_left.2 fun a ⟨x, _, hx⟩ ⟨y, _, hy⟩ =>
      disjoint_left.1 hpq (mem_range_self x) ⟨y, e.injective (hy.trans hx.symm)⟩)
  have := A.isTopologicalManifold.t2Space
  set G := e.trans g
  have hG0 : G (p 0) = toSphereThree 0 := by simpa [G] using hgp 0 (by simp)
  have hGinf : G (q 0) = northPole := by
    simpa [G, inversionDisc_zero] using hgq 0 (by simp)
  have hne : ∀ x : E3, toSphereThree x ≠ northPole := fun x h =>
    range_toSphereThree.le (mem_range_self x) (mem_singleton_iff.2 h)
  -- the manifold less the sphere as punctured space
  let τ : E3 → A.carrier := fun x => G.symm (toSphereThree x)
  have hτ : ∀ x : E3, x ≠ 0 → τ x ∈ ({p 0, q 0}ᶜ : Set A.carrier) := fun x hx h => by
    rcases h with h | h
    · exact hx (isOpenEmbedding_toSphereThree.injective ((G.symm_apply_eq.1 h).trans hG0))
    · exact hne x ((G.symm_apply_eq.1 (mem_singleton_iff.1 h)).trans hGinf)
  set T : E3 → N.carrier := J ∘ τ
  have hT : IsOpenEmbedding (({0}ᶜ : Set E3).domRestrict T) :=
    hJ.comp (f := fun x : ({0}ᶜ : Set E3) => (⟨τ x, hτ x x.2⟩ : ({p 0, q 0}ᶜ : Set A.carrier)))
      (IsOpenEmbedding.of_comp _ (toFinite _).isClosed.isOpen_compl.isOpenEmbedding_subtypeVal
        ((G.symm.isOpenEmbedding.comp isOpenEmbedding_toSphereThree).comp
          isOpen_compl_singleton.isOpenEmbedding_subtypeVal))
  have hTW : T '' {0}ᶜ = (range fun v : S2 => c (v, 0))ᶜ := by
    rw [← hJW, show T = J ∘ τ from rfl, image_comp]
    refine congrArg _ (subset_antisymm (image_subset_iff.2 hτ) fun a ha => ?_)
    obtain ⟨x, hx⟩ := range_toSphereThree.ge (fun h : G a = northPole =>
      ha (.inr (G.injective (h.trans hGinf.symm))))
    refine ⟨x, fun h0 => ha (.inl (G.injective ?_)), G.symm_apply_eq.2 hx⟩
    rw [← hx, hG0, mem_singleton_iff.1 h0]
  have hTc : ContinuousOn T {0}ᶜ := continuousOn_iff_continuous_domRestrict.2 hT.continuous
  have hTinj : InjOn T {0}ᶜ := injOn_iff_injective.2 hT.injective
  have hlow : ∀ (v : S2) t, t ≤ 0 →
      T (Real.exp t • (v : E3)) = c (signSphere hσ₁ v, endLevel t) := fun v t ht => by
    have hx : Real.exp t • (signSphere hσ₁ v : E3) ∈ closedBall (0 : E3) 1 := by
      rw [mem_closedBall_zero_iff, norm_exp_smul, Real.exp_le_one_iff]
      exact ht
    rw [← hJp (signSphere hσ₁ v) t]
    refine congrArg J (G.symm_apply_eq.2 ?_)
    show toSphereThree _ = g (e (p _))
    rw [show g (e (p _)) = _ from hgp _ hx]
    congr 1
    show _ = σ₁ • Real.exp t • (σ₁ • (v : E3))
    rcases hσ₁ with rfl | rfl <;> simp
  have hhigh : ∀ (v : S2) t, Real.log 4 ≤ t →
      T (Real.exp t • (v : E3)) = c (signSphere hσ₂ v, -endLevel (Real.log 4 - t)) :=
      fun v t ht => by
    have hx : Real.exp (Real.log 4 - t) • (signSphere hσ₂ v : E3) ∈ closedBall (0 : E3) 1 := by
      rw [mem_closedBall_zero_iff, norm_exp_smul, Real.exp_le_one_iff]
      linarith
    rw [← hJq (signSphere hσ₂ v) (Real.log 4 - t)]
    refine congrArg J (G.symm_apply_eq.2 ?_)
    show toSphereThree _ = g (e (q _))
    rw [show g (e (q _)) = _ from hgq _ hx, ← inversionDisc_four_exp_smul]
    congr 1
    show _ = σ₂ • Real.exp (Real.log 4 - t) • (σ₂ • (v : E3))
    rcases hσ₂ with rfl | rfl <;> simp
  obtain ⟨κ, hκ, hκc⟩ := exists_polarChart hc
  -- a signed homothety of polar coordinates
  have hκσ : ∀ {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (v : S2) (s t : ℝ),
      κ ((Real.exp s * σ) • Real.exp t • (v : E3)) = c (signSphere hσ v, s + t) :=
    fun {σ} hσ v s t => by
      rw [← hκc (signSphere hσ v), signSphere, smul_smul, smul_smul, Real.exp_add]
      congr 2
      ring
  obtain ⟨v₀⟩ : Nonempty S2 := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  have hnear : ∀ (lo hi t₀ : ℝ) (P : E3 → Prop), t₀ ∈ Ioo lo hi →
      (∀ (v : S2) t, t ∈ Ioo lo hi → P (Real.exp t • (v : E3))) →
      ∀ᶠ y in 𝓝 (Real.exp t₀ • (v₀ : E3)), P y := fun lo hi t₀ P ht₀ hP => by
    have h0 : ContinuousAt (fun y : E3 => Real.log ‖y‖) (Real.exp t₀ • (v₀ : E3)) :=
      continuous_norm.continuousAt.log (norm_ne_zero_iff.2 (exp_smul_ne_zero _ _))
    filter_upwards [h0.preimage_mem_nhds (Ioo_mem_nhds (by simpa [norm_exp_smul] using ht₀.1)
        (by simpa [norm_exp_smul] using ht₀.2)),
      isOpen_compl_singleton.mem_nhds (exp_smul_ne_zero v₀ t₀)] with y hy hy0
    obtain ⟨v, hv⟩ := Schoenflies.exists_eq_exp_log_norm_smul hy0
    rw [hv]
    exact hP v _ hy
  have hσeq : σ₁ = σ₂ := by
    refine eq_of_glued_polarChart (b₁ := Real.exp 2) (b₂ := Real.exp (-2 - Real.log 4)) hT hκ
      (Real.exp_pos _) (Real.exp_pos _) hσ₁ hσ₂ (exp_smul_ne_zero v₀ (-1 / 2))
      (exp_smul_ne_zero v₀ (Real.log 4 + 1 / 2))
      (hnear (-1) 0 _ _ (by constructor <;> norm_num) fun v t ht => ?_)
      (hnear (Real.log 4) (Real.log 4 + 1) _ _ (by constructor <;> linarith) fun v t ht => ?_)
    · rw [hlow v t ht.2.le, hκσ hσ₁, endLevel_eq ht.1.le, add_comm]
    · rw [hhigh v t ht.1.le, hκσ hσ₂, endLevel_eq (by linarith [ht.2])]
      congr 2
      ring
  subst hσeq
  -- the shell
  let π : E3 → N.carrier := fun x =>
    if ‖x‖ ≤ 4 then T x else κ ((Real.exp (4 * ‖x‖ - 18) * σ₁ / ‖x‖) • x)
  have hone : ∀ v : S2, ‖(v : E3)‖ = 1 := fun v => mem_sphere_zero_iff_norm.1 v.2
  have hκv : ∀ (v : S2) (r : ℝ), 0 < r → κ ((Real.exp (4 * r - 18) * σ₁ / r) • r • (v : E3)) =
      c (signSphere hσ₁ v, 4 * r - 18) := fun v r hr => by
    rw [← hκc (signSphere hσ₁ v), signSphere, smul_smul, smul_smul]
    congr 2
    field_simp
  have hnorm : ∀ (v : S2) (r : ℝ), 0 < r → ‖r • (v : E3)‖ = r := fun v r hr => by
    rw [norm_smul, hone, mul_one, Real.norm_of_nonneg hr.le]
  have hπlow : ∀ x, ‖x‖ ≤ 4 → π x = T x := fun x hx => if_pos hx
  have hπ4 : ∀ v : S2, T ((4 : ℝ) • (v : E3)) = c (signSphere hσ₁ v, -2) := fun v => by
    have h := hhigh v (Real.log 4) le_rfl
    rwa [Real.exp_log (by norm_num), sub_self, endLevel_eq (by norm_num), zero_add] at h
  have hπhigh : ∀ (v : S2) r, 4 ≤ r → π (r • (v : E3)) = c (signSphere hσ₁ v, 4 * r - 18) :=
    fun v r hr => by
      rcases hr.eq_or_lt with rfl | hr'
      · rw [hπlow _ (hnorm v 4 (by norm_num)).le, hπ4]
        norm_num
      · simp only [π, hnorm v r (by linarith), if_neg (not_le.2 hr')]
        exact hκv v r (by linarith)
  have hpolar : ∀ x : E3, x ≠ 0 → ∃ v : S2, ‖x‖ • (v : E3) = x := fun x hx =>
    let ⟨v, hv⟩ := Schoenflies.exists_eq_exp_log_norm_smul hx
    ⟨v, by rw [Real.exp_log (norm_pos_iff.2 hx)] at hv; exact hv.symm⟩
  refine nonempty_homeomorph_circle_prod_sphere (π := π) one_pos (by norm_num : (1 : ℝ) < 5)
    ?_ ?_ ?_ fun v => ?_
  · have hs : {x : E3 | ‖x‖ ∈ Icc 1 5} =
        {x : E3 | ‖x‖ ∈ Icc 1 4} ∪ {x : E3 | ‖x‖ ∈ Icc 4 5} := by
      rw [← preimage_ofPred_eq, ← Icc_union_Icc_eq_Icc (by norm_num : (1 : ℝ) ≤ 4) (by norm_num)]
      rfl
    rw [hs]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_Icc.preimage continuous_norm)
      (isClosed_Icc.preimage continuous_norm)
    · exact (hTc.mono fun x hx h => by
        have := hx.1
        rw [mem_singleton_iff.1 h, norm_zero] at this
        linarith).congr
        fun x hx => hπlow x hx.2
    · have hcont : ContinuousOn (fun x : E3 => κ ((Real.exp (4 * ‖x‖ - 18) * σ₁ / ‖x‖) • x))
          {x : E3 | ‖x‖ ∈ Icc 4 5} := by
        refine (continuousOn_iff_continuous_domRestrict.2 hκ.continuous).comp ?_ fun x hx => ?_
        · refine Continuous.comp_continuousOn (g := fun w : ℝ × E3 => w.1 • w.2) continuous_smul
            (ContinuousOn.prodMk ?_ continuousOn_id)
          exact ContinuousOn.div (by fun_prop) continuous_norm.continuousOn
            fun x (hx : ‖x‖ ∈ Icc 4 5) =>
            (by linarith [hx.1] : (0 : ℝ) < ‖x‖).ne'
        · have hx0 : (0 : ℝ) < ‖x‖ := by linarith [hx.1]
          exact smul_ne_zero (div_ne_zero (mul_ne_zero (Real.exp_pos _).ne'
            (by rcases hσ₁ with rfl | rfl <;> norm_num)) hx0.ne') (norm_pos_iff.1 hx0)
      refine hcont.congr fun x hx => ?_
      obtain ⟨v, hv⟩ := hpolar x (norm_pos_iff.1 (by linarith [hx.1]))
      show π x = κ _
      rw [← hv, hπhigh v _ hx.1, hnorm v _ (by linarith [hx.1]), hκv v _ (by linarith [hx.1])]
  · refine eq_univ_of_forall fun y => ?_
    have hband : ∀ v s, s ∈ Icc (-2 : ℝ) 2 → c (v, s) ∈ π '' {x | ‖x‖ ∈ Icc 1 5} :=
      fun v s hs => ⟨((s + 18) / 4) • (signSphere hσ₁ v : E3),
        by rw [mem_ofPred, hnorm _ _ (by linarith [hs.1])]; constructor <;> linarith [hs.1, hs.2],
        by rw [hπhigh _ _ (by linarith [hs.1]), signSphere_signSphere]; congr 2; ring⟩
    by_cases hy : y ∈ range fun v : S2 => c (v, 0)
    · obtain ⟨v, rfl⟩ := hy
      exact hband v 0 (by norm_num)
    · obtain ⟨x, hx, rfl⟩ := hTW.ge hy
      by_cases h4 : ‖x‖ ∈ Icc (1 : ℝ) 4
      · exact ⟨x, ⟨h4.1, h4.2.trans (by norm_num)⟩, hπlow x h4.2⟩
      obtain ⟨v, hv⟩ := Schoenflies.exists_eq_exp_log_norm_smul hx
      rcases not_and_or.1 h4 with h | h
      · rw [hv, hlow v _ (Real.log_nonpos (norm_nonneg x) (not_le.1 h).le)]
        refine hband _ _ ⟨?_, endLevel_le_two (Real.log_nonpos (norm_nonneg x) (not_le.1 h).le)⟩
        linarith [endLevel_pos (Real.log ‖x‖)]
      · have hlog : Real.log 4 ≤ Real.log ‖x‖ :=
          Real.log_le_log (by norm_num) (not_le.1 h).le
        rw [hv, hhigh v _ hlog]
        refine hband _ _ ⟨?_, ?_⟩
        · linarith [endLevel_le_two (show Real.log 4 - Real.log ‖x‖ ≤ 0 by linarith)]
        · linarith [endLevel_pos (Real.log 4 - Real.log ‖x‖)]
  · -- a value on the seam is no other value
    have hcross : ∀ x y : E3, ‖x‖ ∈ Icc (1 : ℝ) 4 → ‖y‖ ∈ Ioo (4 : ℝ) 5 → π x ≠ π y := by
      intro x y hx hy h
      have hx0 : x ≠ 0 := norm_pos_iff.1 (by linarith [hx.1])
      obtain ⟨v, hv⟩ := hpolar y (norm_pos_iff.1 (by linarith [hy.1]))
      rw [hπlow x hx.2, ← hv, hπhigh v _ hy.1.le] at h
      set s := 4 * ‖y‖ - 18 with hsdef
      rcases lt_trichotomy s 0 with hs | hs | hs
      · have hneg : endLevelInv (-s) < 0 :=
          endLevelInv_neg (by linarith) (by rw [hsdef]; linarith [hy.1])
        have := hhigh v (Real.log 4 - endLevelInv (-s)) (by linarith)
        rw [sub_sub_cancel, endLevel_endLevelInv (by linarith), neg_neg] at this
        have hxe := hTinj hx0 (exp_smul_ne_zero _ _) (h.trans this.symm)
        rw [hxe, norm_exp_smul] at hx
        have : Real.exp (Real.log 4) < Real.exp (Real.log 4 - endLevelInv (-s)) :=
          Real.exp_lt_exp.2 (by linarith)
        rw [Real.exp_log (by norm_num)] at this
        linarith [hx.2]
      · exact hTW.le (mem_image_of_mem T hx0) ⟨signSphere hσ₁ v, by rw [h, hs]⟩
      · have hneg : endLevelInv s < 0 := endLevelInv_neg hs (by rw [hsdef]; linarith [hy.2])
        have := hlow v (endLevelInv s) hneg.le
        rw [endLevel_endLevelInv hs] at this
        have hxe := hTinj hx0 (exp_smul_ne_zero _ _) (h.trans this.symm)
        rw [hxe, norm_exp_smul] at hx
        linarith [hx.1, Real.exp_lt_one_iff.2 hneg]
    intro x hx y hy h
    have hxy : ∀ {z : E3}, ‖z‖ ∈ Ico (1 : ℝ) 5 → z ≠ 0 := fun hz h0 => by
      rw [h0, norm_zero] at hz
      linarith [hz.1]
    rcases le_or_gt ‖x‖ 4 with hx4 | hx4 <;> rcases le_or_gt ‖y‖ 4 with hy4 | hy4
    · rw [hπlow x hx4, hπlow y hy4] at h
      exact hTinj (hxy hx) (hxy hy) h
    · exact absurd h (hcross x y ⟨hx.1, hx4⟩ ⟨hy4, hy.2⟩)
    · exact absurd h.symm (hcross y x ⟨hy.1, hy4⟩ ⟨hx4, hx.2⟩)
    · obtain ⟨v, hv⟩ := hpolar x (hxy hx)
      obtain ⟨w, hw⟩ := hpolar y (hxy hy)
      rw [← hv, ← hw, hπhigh v _ hx4.le, hπhigh w _ hy4.le] at h
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hc.injective h)
      dsimp only at h1
      rw [← hv, ← hw, show v = w by rw [← signSphere_signSphere hσ₁ v, h1, signSphere_signSphere],
        show ‖x‖ = ‖y‖ by simpa using h2]
  · rw [hπhigh v 5 (by norm_num), one_smul, hπlow _ (by rw [hone]; norm_num)]
    have h := hlow v 0 le_rfl
    rw [Real.exp_zero, one_smul, endLevel_eq (by norm_num), zero_add] at h
    rw [h]
    norm_num

end KneserMilnor
