/-
Pushes of a cylinder at a marked point in a chart.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.GluingMarks
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.GluingUnique.Quotient
import Canon.Lemmas.DefectTQFT.Manifold.SlabPush
import Canon.Lemmas.Manifold.MorseGeneric

/-!
# Pushes at a marked point

A diffeomorphism of the half space near a point of a chart gives one of the cylinder.  When the
first keeps the line over the point with a framing, so does the second, and it moves that line with
positive speed.

## Main results

* `DefectTQFT.FRS.exists_chart_push`: the push.
* `DefectTQFT.FRS.ArcPairs.exists_line_motion`: its effect on the line over the point.
-/

open CategoryTheory BordismB DGGPR Set Filter
  Topology Manifold Function
open scoped ContDiff

noncomputable section

universe v u

namespace DefectTQFT.FRS

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : DecoratedSurface C}

/-- The centres lie in the closed caps. -/
theorem ArcPairs.centres_subset_closedCaps (P : ArcPairs S) : P.centres ⊆ P.closedCaps := by
  rintro _ ⟨⟨i, b⟩, rfl⟩
  exact mem_iUnion₂.2 ⟨i, b, pole b, pole_mem b, rfl⟩

/-- The inverse of a chart has differential the identity at the centre. -/
theorem mfderiv_chart_symm_self {F : ClosedOrientedManifold 2} (m : F.carrier)
    (v : EuclideanSpace ℝ (Fin 2)) :
    (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2) (extChartAt (𝓡 2) m).symm
      (extChartAt (𝓡 2) m m) v : EuclideanSpace ℝ (Fin 2)) = v := by
  have h := mfderivWithin_range_extChartAt_symm (I := 𝓡 2) (x := m)
  rw [ModelWithCorners.Boundaryless.range_eq_univ, mfderivWithin_univ] at h
  exact DFunLike.congr_fun h v

/-- The coupons see a map at the heights from `3 / 4` over the closed caps only. -/
theorem ArcPairs.couponSquare_congr (P : ArcPairs S) {X : Type}
    {q q' : Icc (0 : ℝ) 1 × S.surface.carrier → X} {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1)
    (i : Fin P.num) (hq : ∀ (t : Icc (0 : ℝ) 1) (y : S.surface.carrier), 3 / 4 ≤ (t : ℝ) →
      y ∈ P.closedCaps → q' (t, y) = q (t, y)) :
    P.couponSquare q' δ i = P.couponSquare q δ i := by
  funext a
  have hx := meridian_mem (sq_width_mul_le hδ a)
  have hf := hx false
  have ht := hx true
  simp only [Bool.false_eq_true, if_false, if_true, neg_one_mul, one_mul] at hf ht
  unfold ArcPairs.couponSquare
  dsimp only
  split_ifs with hle
  · refine hq _ _ ?_ (mem_iUnion₂.2 ⟨i, false, _, hf, rfl⟩)
    rw [projIcc_of_mem zero_le_one ⟨by linarith [a.2.2.1], by linarith⟩]
    show (3 / 4 : ℝ) ≤ _
    linarith [a.2.2.1]
  · refine hq _ _ ?_ (mem_iUnion₂.2 ⟨i, true, _, ht, rfl⟩)
    rw [projIcc_of_mem zero_le_one ⟨by linarith [a.2.2.2], by linarith⟩]
    show (3 / 4 : ℝ) ≤ _
    linarith [a.2.2.2]

/-- An increasing function fixing the ends, and `3 / 4` over a centre, keeps the heights. -/
theorem ArcPairs.bijOn_heights (P : ArcPairs S) {y : S.surface.carrier} {f : ℝ → ℝ}
    (hfc : Continuous f) (hfm : StrictMonoOn f (Icc 0 1)) (hf0 : f 0 = 0) (hf1 : f 1 = 1)
    (h34 : y ∈ P.centres → f (3 / 4) = 3 / 4) : BijOn f (P.heights y) (P.heights y) := by
  have hI : (3 / 4 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  refine ⟨fun v hv => ⟨⟨?_, ?_⟩, fun hlt hc => ?_⟩,
    hfm.injOn.mono fun v hv => Ioo_subset_Icc_self hv.1, fun u hu => ?_⟩
  · rw [← hf0]
    exact hfm (left_mem_Icc.2 zero_le_one) (Ioo_subset_Icc_self hv.1) hv.1.1
  · rw [← hf1]
    exact hfm (Ioo_subset_Icc_self hv.1) (right_mem_Icc.2 zero_le_one) hv.1.2
  · rw [← h34 hc] at hlt
    exact hv.2 ((hfm.lt_iff_lt hI (Ioo_subset_Icc_self hv.1)).1 hlt) hc
  · obtain ⟨v, hv, rfl⟩ := intermediate_value_Icc zero_le_one hfc.continuousOn
      (show u ∈ Icc (f 0) (f 1) by rw [hf0, hf1]; exact Ioo_subset_Icc_self hu.1)
    refine ⟨v, ⟨⟨lt_of_le_of_ne hv.1 fun e' => hu.1.1.ne' (e' ▸ hf0),
      lt_of_le_of_ne hv.2 fun e' => hu.1.2.ne (e' ▸ hf1)⟩, fun hlt hc => hu.2 ?_ hc⟩, rfl⟩
    rw [← h34 hc]
    exact hfm hI hv hlt

/-- A diffeomorphism which keeps a segment with its ends moves it with positive speed. -/
theorem exists_pos_hasDerivAt_of_line {F : ClosedOrientedManifold 2}
    (Φ : (ℝ × F.carrier) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 2), 𝓘(ℝ, ℝ).prod (𝓡 2)⟯ (ℝ × F.carrier))
    {m : F.carrier} (hline : ∀ t ∈ Icc (0 : ℝ) 1, (Φ (t, m)).2 = m)
    (h0 : Φ (0, m) = (0, m)) (h1 : Φ (1, m) = (1, m)) :
    Continuous (fun t => (Φ (t, m)).1) ∧ StrictMonoOn (fun t => (Φ (t, m)).1) (Icc 0 1) ∧
      ∀ v ∈ Ioo (0 : ℝ) 1, ∃ d > (0 : ℝ), HasDerivAt (fun t => (Φ (t, m)).1) d v := by
  have hfc : Continuous fun t => (Φ (t, m)).1 :=
    (Φ.continuous.comp (continuous_id.prodMk continuous_const)).fst
  have hfm : StrictMonoOn (fun t => (Φ (t, m)).1) (Icc 0 1) :=
    hfc.continuousOn.strictMonoOn_of_injOn_Icc zero_le_one (by simp [h0, h1]) fun a ha b hb hab =>
      congrArg Prod.fst (Φ.injective (Prod.ext hab ((hline a ha).trans (hline b hb).symm)))
  refine ⟨hfc, hfm, fun v hv => ?_⟩
  have hd : ∀ (G : (ℝ × F.carrier) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 2), 𝓘(ℝ, ℝ).prod (𝓡 2)⟯
      (ℝ × F.carrier)) t, DifferentiableAt ℝ (fun t => (G (t, m)).1) t := fun G t =>
    mdifferentiableAt_iff_differentiableAt.1 (mdifferentiableAt_fst.comp t
      ((G.mdifferentiable (by simp) _).comp t
        (mdifferentiableAt_id.prodMk mdifferentiableAt_const)))
  refine ⟨deriv (fun t => (Φ (t, m)).1) v, lt_of_le_of_ne ?_ fun h0' => ?_,
    (hd Φ v).hasDerivAt⟩
  · rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hv.1 hv.2)]
    exact hfm.monotoneOn.derivWithin_nonneg
  · have hinv : (fun t => (Φ.symm (t, m)).1) ∘ (fun t => (Φ (t, m)).1) =ᶠ[𝓝 v] id := by
      filter_upwards [Icc_mem_nhds hv.1 hv.2] with t ht'
      show (Φ.symm ((Φ (t, m)).1, m)).1 = t
      conv_lhs => enter [1, 2, 2]; rw [← hline t ht']
      rw [Prod.mk.eta, Φ.symm_apply_apply]
    have h := ((hd Φ.symm _).hasDerivAt.comp v (hd Φ v).hasDerivAt).unique
      ((hasDerivAt_id v).congr_of_eventuallyEq hinv)
    rw [← h0', mul_zero] at h
    exact zero_ne_one h

/-- A mean of the identity and a map which fixes a point and scales a vector there positively
does the same. -/
theorem exists_pos_hasFDerivAt_mix {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {G g : V → V} {w v : V} {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hev : G =ᶠ[𝓝 w] fun x => x + a • (g x - x))
    (hg : a = 0 ∨ g w = w ∧ ∃ (L : V →L[ℝ] V) (b : ℝ), 0 < b ∧ HasFDerivAt g L w ∧ L v = b • v) :
    G w = w ∧ ∃ (A : V →L[ℝ] V) (b : ℝ), 0 < b ∧ HasFDerivAt G A w ∧ A v = b • v := by
  rcases hg with rfl | ⟨hgw, L, b, hb, hL, hLv⟩
  · have he : G =ᶠ[𝓝 w] id := hev.mono fun x hx => by simp [hx]
    exact ⟨he.self_of_nhds, ContinuousLinearMap.id ℝ V, 1, one_pos,
      (hasFDerivAt_id w).congr_of_eventuallyEq he, (one_smul ℝ v).symm⟩
  · refine ⟨by simp [hev.self_of_nhds, hgw], ContinuousLinearMap.id ℝ V +
      a • (L - ContinuousLinearMap.id ℝ V), 1 + a * (b - 1), by
        nlinarith [mul_nonneg hb.le ha.1, ha.2, mul_le_mul_of_nonneg_left ha.2 hb.le],
      ((hasFDerivAt_id w).add ((hL.sub (hasFDerivAt_id w)).const_smul a)).congr_of_eventuallyEq
        hev, ?_⟩
    simp only [add_apply, smul_apply, sub_apply, ContinuousLinearMap.id_apply, hLv]
    module

/-- The differential along a surface of a map given in a chart at a fixed point. -/
theorem mfderiv_chart_conj {F : ClosedOrientedManifold 2} {m : F.carrier}
    {Ξ : F.carrier → F.carrier} {G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hG : HasFDerivAt G A (extChartAt (𝓡 2) m m))
    (hG0 : G (extChartAt (𝓡 2) m m) = extChartAt (𝓡 2) m m)
    (hev : Ξ =ᶠ[𝓝 m] ((extChartAt (𝓡 2) m).symm ∘ G) ∘ extChartAt (𝓡 2) m)
    (v : TangentSpace (𝓡 2) m) :
    (mfderiv (𝓡 2) (𝓡 2) Ξ m v : EuclideanSpace ℝ (Fin 2)) = A v := by
  have hcd : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2) (extChartAt (𝓡 2) m).symm
      (G (extChartAt (𝓡 2) m m)) := by
    rw [hG0]
    exact ((contMDiffOn_extChartAt_symm (n := ∞) m).contMDiffAt
      ((isOpen_extChartAt_target m).mem_nhds (mem_extChartAt_target m))).mdifferentiableAt (by simp)
  have hGd := hG.differentiableAt.mdifferentiableAt
  refine (congrArg (fun M : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => M v)
    hev.mfderiv_eq).trans ?_
  refine (mfderiv_comp_apply m (hcd.comp _ hGd)
    (mdifferentiableAt_extChartAt (mem_chart_source _ _)) v).trans ?_
  rw [mfderiv_extChartAt_self]
  refine (mfderiv_comp_apply _ hcd hGd v).trans ?_
  rw [hG0, mfderiv_eq_fderiv, hG.fderiv]
  exact mfderiv_chart_symm_self m _

/-- A diffeomorphism of the half space near a part of a chart, as one of the cylinder near one of
its ends. -/
theorem exists_chart_push {F : ClosedOrientedManifold 2} {t₀ σ : ℝ}
    (ht : t₀ = 0 ∧ σ = 1 ∨ t₀ = 1 ∧ σ = -1) {m : F.carrier}
    {O : Set (EuclideanSpace ℝ (Fin 2))} (hO : IsOpen O) (hOt : O ⊆ (extChartAt (𝓡 2) m).target)
    (Γ : (ℝ × EuclideanSpace ℝ (Fin 2)) ≃ₘ⟮𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)),
      𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2))⟯ (ℝ × EuclideanSpace ℝ (Fin 2)))
    {C' : Set (ℝ × EuclideanSpace ℝ (Fin 2))} (hC' : IsCompact C')
    (hC'O : C' ⊆ Ioo (-(1 / 4 : ℝ)) (1 / 4) ×ˢ O) (hfar : ∀ z ∉ C', Γ z = z)
    (hΓ0 : ∀ w, Γ (0, w) = (0, w)) (hsign : ∀ z, SignType.sign (Γ z).1 = SignType.sign z.1) :
    ∃ (Φ : (ℝ × F.carrier) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 2), 𝓘(ℝ, ℝ).prod (𝓡 2)⟯ (ℝ × F.carrier))
      (Ψ : (Icc (0 : ℝ) 1 × F.carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 2), (𝓡∂ 1).prod (𝓡 2)⟯
        (Icc (0 : ℝ) 1 × F.carrier)) (L : Set F.carrier),
      (∀ a, ((Ψ a).1 : ℝ) = (Φ (a.1, a.2)).1 ∧ (Ψ a).2 = (Φ (a.1, a.2)).2) ∧
      (∀ o : Manifold.Orientation ((𝓡∂ 1).prod (𝓡 2)) (Icc (0 : ℝ) 1 × F.carrier),
        o.Preserves o Ψ) ∧
      (∀ z, z.2 ∈ O → Φ (slabParam t₀ σ (extChartAt (𝓡 2) m).symm z) =
        slabParam t₀ σ (extChartAt (𝓡 2) m).symm (Γ z)) ∧
      IsClosed L ∧ L ⊆ (extChartAt (𝓡 2) m).symm '' O ∧
      ∀ x : ℝ × F.carrier,
        (1 / 4 ≤ |x.1 - t₀| ∨ x.1 = 0 ∨ x.1 = 1 ∨ x.2 ∉ L) → Φ x = x := by
  set e := extChartAt (𝓡 2) m
  have hetgt : IsOpen e.target := isOpen_extChartAt_target m
  have hcl : ∀ w ∈ O, IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2) ∞ e.symm w :=
    fun w hw => isLocalDiffeomorphAt_extChartAt_symm m (by rw [hetgt.interior_eq]; exact hOt hw)
  obtain ⟨Φ, Ψ, hΨ, hΦ, hΦfar, hor⟩ := exists_slab_push ht hO hcl (e.symm.injOn.mono hOt) Γ
    (show (1 / 4 : ℝ) < 1 / 2 by norm_num) hC' hC'O hfar hsign
  have hsub : Prod.snd '' C' ⊆ O := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hC'O hz).2
  refine ⟨Φ, Ψ, e.symm '' (Prod.snd '' C'), hΨ, hor, hΦ, ((hC'.image continuous_snd
    ).image_of_continuousOn ((continuousOn_extChartAt_symm m).mono (hsub.trans hOt))).isClosed,
    image_mono hsub, fun x hx => ?_⟩
  by_cases hxC : x ∈ slabParam t₀ σ e.symm '' C'
  · obtain ⟨z, hz, rfl⟩ := hxC
    rw [hΦ z (hC'O hz).2]
    have h1 := (hC'O hz).1
    have hz0 : z.1 = 0 := by
      simp only [slabParam] at hx
      rcases hx with h' | h' | h' | h'
      · rcases ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          · simp at h'
            exact absurd (abs_lt.2 h1) (not_lt.2 (by simpa using h'))
      · rcases ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith [h1.1, h1.2]
      · rcases ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith [h1.1, h1.2]
      · exact absurd ⟨z.2, ⟨z, hz, rfl⟩, rfl⟩ h'
    rw [show z = ((0 : ℝ), z.2) from Prod.ext hz0 rfl, hΓ0]
  · exact hΦfar x hxC

/-- A push of the cylinder at a point given in a chart. -/
theorem push_apply {F : ClosedOrientedManifold 2} {t₀ σ : ℝ} {m y : F.carrier}
    {Φ : ℝ × F.carrier → ℝ × F.carrier} {Ψ : Icc (0 : ℝ) 1 × F.carrier → Icc (0 : ℝ) 1 × F.carrier}
    (hΨ : ∀ a, ((Ψ a).1 : ℝ) = (Φ (a.1, a.2)).1 ∧ (Ψ a).2 = (Φ (a.1, a.2)).2)
    (hy : y ∈ (extChartAt (𝓡 2) m).source) {s : ℝ} (hs : t₀ + σ * s ∈ Icc (0 : ℝ) 1)
    {z : ℝ × EuclideanSpace ℝ (Fin 2)}
    (hz : Φ (slabParam t₀ σ (extChartAt (𝓡 2) m).symm (s, extChartAt (𝓡 2) m y)) =
      slabParam t₀ σ (extChartAt (𝓡 2) m).symm z) :
    Ψ (projIcc (0 : ℝ) 1 zero_le_one (t₀ + σ * s), y) =
      (projIcc (0 : ℝ) 1 zero_le_one (t₀ + σ * z.1), (extChartAt (𝓡 2) m).symm z.2) := by
  simp only [slabParam, (extChartAt (𝓡 2) m).left_inv hy] at hz
  obtain ⟨e1, e2⟩ := hΨ (projIcc (0 : ℝ) 1 zero_le_one (t₀ + σ * s), y)
  rw [projIcc_of_mem zero_le_one hs] at e1 e2 ⊢
  dsimp only at e1 e2
  rw [hz] at e1 e2
  refine Prod.ext ?_ e2
  rw [← projIcc_val zero_le_one (Ψ _).1, e1]

/-- The motion of the line over the centre of a chart by a push which keeps it with a framing. -/
theorem ArcPairs.exists_line_motion (P : ArcPairs S) {t₀ σ : ℝ}
    (ht : t₀ = 0 ∧ σ = 1 ∨ t₀ = 1 ∧ σ = -1) {m : S.surface.carrier}
    {vec : EuclideanSpace ℝ (Fin 2)} {O : Set (EuclideanSpace ℝ (Fin 2))} (hO : IsOpen O)
    (hw₀O : extChartAt (𝓡 2) m m ∈ O)
    {Γ : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ × EuclideanSpace ℝ (Fin 2)}
    (hΓ0 : (Γ (0, extChartAt (𝓡 2) m m)).2 = extChartAt (𝓡 2) m m)
    (hmix : ∀ s, 0 < s → (Γ (s, extChartAt (𝓡 2) m m)).2 = extChartAt (𝓡 2) m m ∧
      ∃ (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) (b : ℝ), 0 < b ∧
        HasFDerivAt (fun w => (Γ (s, w)).2) A (extChartAt (𝓡 2) m m) ∧ A vec = b • vec)
    (Φ : (ℝ × S.surface.carrier) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 2), 𝓘(ℝ, ℝ).prod (𝓡 2)⟯
      (ℝ × S.surface.carrier))
    (hΦ : ∀ z, z.2 ∈ O → Φ (slabParam t₀ σ (extChartAt (𝓡 2) m).symm z) =
      slabParam t₀ σ (extChartAt (𝓡 2) m).symm (Γ z))
    (h0 : Φ (0, m) = (0, m)) (h1 : Φ (1, m) = (1, m))
    (h34 : m ∈ P.centres → Φ (3 / 4, m) = (3 / 4, m)) :
    ∃ f : ℝ → ℝ, BijOn f (P.heights m) (P.heights m) ∧ ∀ v ∈ P.heights m,
      (∀ᶠ t in 𝓝 v, Φ (t, m) = (f t, m)) ∧ (∃ d > (0 : ℝ), HasDerivAt f d v) ∧
      ∃ b > (0 : ℝ), (mfderiv (𝓡 2) (𝓡 2) (fun y => (Φ (v, y)).2) m vec :
        EuclideanSpace ℝ (Fin 2)) = b • vec := by
  set e := extChartAt (𝓡 2) m
  have htback : ∀ t : ℝ, t₀ + σ * (σ * (t - t₀)) = t := fun t => by
    rcases ht with ⟨-, e2⟩ | ⟨-, e2⟩ <;> rw [e2] <;> ring
  have hrev : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ σ * (t - t₀) := fun t h => by
    rcases ht with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2] <;> linarith [h.1, h.2]
  have hcw₀ : e.symm (e m) = m := extChartAt_to_inv m
  have hfline : ∀ t ∈ Icc (0 : ℝ) 1, (Φ (t, m)).2 = m := fun t ht' => by
    rw [show ((t, m) : ℝ × S.surface.carrier) = slabParam t₀ σ e.symm (σ * (t - t₀), e m) by
      simp only [slabParam, htback, hcw₀], hΦ _ hw₀O]
    show e.symm (Γ (σ * (t - t₀), e m)).2 = m
    rcases eq_or_lt_of_le (hrev t ht') with h' | h'
    · rw [← h', hΓ0, hcw₀]
    · rw [(hmix _ h').1, hcw₀]
  obtain ⟨hfc, hfm, hfd⟩ := exists_pos_hasDerivAt_of_line Φ (m := m) hfline h0 h1
  refine ⟨fun t => (Φ (t, m)).1, P.bijOn_heights hfc hfm (by simp [h0]) (by simp [h1])
    (fun hc => by simp [h34 hc]), fun v hv => ⟨?_, hfd v hv.1, ?_⟩⟩
  · exact eventually_of_mem (Icc_mem_nhds hv.1.1 hv.1.2) fun t ht' =>
      Prod.ext rfl (hfline t ht')
  · have hs0 : 0 < σ * (v - t₀) := by
      rcases ht with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2] <;> linarith [hv.1.1, hv.1.2]
    obtain ⟨hfix, A, b, hb, hA, hAv⟩ := hmix _ hs0
    refine ⟨b, hb, (mfderiv_chart_conj hA hfix ?_ vec).trans hAv⟩
    filter_upwards [extChartAt_source_mem_nhds (I := 𝓡 2) m,
      (continuousAt_extChartAt m).preimage_mem_nhds (hO.mem_nhds hw₀O)] with y hy hyO
    rw [show ((v, y) : ℝ × S.surface.carrier) = slabParam t₀ σ e.symm (σ * (v - t₀), e y) by
      simp only [slabParam, htback, e.left_inv hy], hΦ (σ * (v - t₀), e y) hyO]
    rfl

end DefectTQFT.FRS

end
