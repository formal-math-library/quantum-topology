/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Model.Flip

/-!
# The binding in the straight model

A monodromy followed by an isotopy fixed on the boundary keeps the boundary, and two times over
one of its points give one point of the open book only through the monodromy.  The triangles of
any triangulation of the page at a point of the boundary are joined through points inside: near
such a point the inside is connected, so it cannot be parted between two classes of triangles.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.Model.IsNear`: points of two triangles joined through points
  inside.

## Main results

* `DefectTQFT.SurgeryHQFT.OpenBook.Model.eqvGen_isNear`: the fans are connected.
* `DefectTQFT.SurgeryHQFT.OpenBook.Model.eqvGen_boundary`: the classes over the binding.
-/

open Set Function Filter Topology
open Complex (I)

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Model

variable {n N : ℕ} {w : List (Fin (n - 1) × Bool)}

/-- A stage is injective on each triangle. -/
theorem eq_of_stage_eq {tri : Fin N → Fin 3 → Vertex n} {s : ℝ}
    (h : Triangulates (centres w s) tri) {i : Fin N} {q q' : stdSimplex ℝ (Fin 3)}
    (e : stage h i q = stage h i q') : q = q' :=
  stdSimplex.ext (funext fun l => by
    have hw := congrFun ((stage_eq_iff h i i q q').1 e).1 (tri i l)
    rwa [Triangulates.weight_corner (h.tri_injective i),
      Triangulates.weight_corner (h.tri_injective i)] at hw)

/-- The monodromy keeps the boundary. -/
theorem pageMonodromy_mem_innerPage_iff (w : List (Fin (n - 1) × Bool)) (p : page n) :
    pageMonodromy w p ∈ innerPage n ↔ p ∈ innerPage n :=
  monodromy_mem_pageInterior_iff w

variable {H : C(Icc (0 : ℝ) 1 × page n, page n)}

/-- **The boundary goes to itself.** -/
theorem mapsTo_boundary (hH : IsFixedIsotopy H) :
    MapsTo (fun p => pageMonodromy w (H (1, p))) (innerPage n)ᶜ (innerPage n)ᶜ := fun p hp => by
  show pageMonodromy w (H (1, p)) ∉ innerPage n
  rwa [pageMonodromy_mem_innerPage_iff, hH.mem_innerPage_iff]

/-- **Over the boundary the open book identifies along the monodromy alone.** -/
theorem eqvGen_boundary {M : Type} [TopologicalSpace M] {Q : C(page n × Icc (0 : ℝ) 1, M)}
    (hfib : ∀ a b, Q a = Q b ↔ Relation.EqvGen (Glue w) a b) (hH : IsFixedIsotopy H)
    {p : page n} (hp : p ∉ innerPage n) (p' : page n) (t t' : Icc (0 : ℝ) 1)
    (e : (Q.comp ⟨fun x => (H (x.2, x.1), x.2), by fun_prop⟩) (p, t) =
      (Q.comp ⟨fun x => (H (x.2, x.1), x.2), by fun_prop⟩) (p', t')) :
    Relation.EqvGen (fun a b => a ∉ innerPage n ∧ pageMonodromy w (H (1, a)) = b) p p' := by
  have key : ∀ {x y : page n × Icc (0 : ℝ) 1}, Relation.EqvGen (Glue w) x y →
      x.1 ∉ innerPage n → y.1 ∉ innerPage n ∧
        Relation.EqvGen (fun a b => a ∉ innerPage n ∧ pageMonodromy w (H (1, a)) = b) x.1 y.1 := by
    intro x y h
    induction h with
    | rel a b hab =>
      intro ha
      rcases hab with ⟨-, -, h3⟩ | ⟨h1, -⟩
      · have e' : pageMonodromy w a.1 = b.1 := Subtype.ext h3.symm
        exact ⟨e' ▸ fun hb => ha ((pageMonodromy_mem_innerPage_iff w _).1 hb),
          .rel _ _ ⟨ha, by rw [hH.fixed 1 _ ha, e']⟩⟩
      · exact ⟨h1 ▸ ha, h1 ▸ .refl _⟩
    | refl a => exact fun ha => ⟨ha, .refl _⟩
    | symm a b hab ih =>
      intro hb
      have ha : a.1 ∉ innerPage n := fun ha => hb ((eqvGen_glue_inner w hab).1.1 ha)
      exact ⟨ha, (ih ha).2.symm _ _⟩
    | trans a b c _ _ ih₁ ih₂ =>
      intro ha
      exact ⟨(ih₂ (ih₁ ha).1).1, (ih₁ ha).2.trans _ _ _ (ih₂ (ih₁ ha).1).2⟩
  obtain ⟨h', h⟩ := key ((hfib _ _).1 e)
    (show H (t, p) ∉ innerPage n by rwa [hH.mem_innerPage_iff])
  change H (t', p') ∉ innerPage n at h'
  change Relation.EqvGen _ (H (t, p)) (H (t', p')) at h
  rwa [hH.fixed t p hp, hH.fixed t' p' ((hH.mem_innerPage_iff t' p').not.1 h')] at h

/-! ### Fans -/

/-- Near a point of the boundary the inside of the page is connected. -/
theorem exists_connected_inside {x : ℂ} (hx : x ∈ page n) (hx' : x ∉ pageInterior n) {V : Set ℂ}
    (hV : IsOpen V) (hxV : x ∈ V) :
    ∃ S W, IsPreconnected S ∧ S ⊆ V ∩ pageInterior n ∧ IsOpen W ∧ x ∈ W ∧
      W ∩ pageInterior n ⊆ S := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hV x hxV
  by_cases hk : ∃ k : Fin n, ‖x - k.val‖ ≤ 1 / 20
  · obtain ⟨k, hk⟩ := hk
    have hk' : ‖x - k.val‖ = 1 / 20 := le_antisymm hk (hx.2 k)
    set u : ℂ := (x - k.val) * 20
    have hu : ‖u‖ = 1 := by
      rw [norm_mul, hk', Complex.norm_ofNat]
      norm_num
    have hu0 : u ≠ 0 := norm_ne_zero_iff.1 (by rw [hu]; norm_num)
    let P : ℝ × ℝ → ℂ := fun z => k.val + z.1 * Complex.exp (z.2 * I) * u
    have hP : Continuous P := by fun_prop
    have hP₀ : P (1 / 20, 0) = x := by simp [P, u]; ring
    obtain ⟨δ, hδ, hδV⟩ := Metric.isOpen_iff.1 (hV.preimage hP) (1 / 20, 0)
      (show P _ ∈ V by rw [hP₀]; exact hxV)
    set η := min δ (1 / 20)
    have hη : 0 < η := lt_min hδ (by norm_num)
    let R : ℂ → ℝ × ℝ := fun z => (‖z - k.val‖, Complex.arg ((z - k.val) / u))
    have hR : ContinuousAt R x := by
      refine ContinuousAt.prodMk (by fun_prop) (ContinuousAt.comp (g := Complex.arg)
        (f := fun z : ℂ => (z - k.val) / u) (Complex.continuousAt_arg ?_) (by fun_prop))
      rw [show (x - k.val) / u = ((1 / 20 : ℝ) : ℂ) by
        rw [div_eq_iff hu0]; simp [u]; ring, Complex.ofReal_mem_slitPlane]
      norm_num
    obtain ⟨W, hW, hWo, hxW⟩ := eventually_nhds_iff.1
      (hR.preimage_mem_nhds (Metric.ball_mem_nhds (R x) hη))
    refine ⟨P '' (Ioo (1 / 20) (1 / 20 + η) ×ˢ Ioo (-η) η), W,
      (isPreconnected_Ioo.prod isPreconnected_Ioo).image _ hP.continuousOn, ?_, hWo, hxW,
      fun z hz => ?_⟩
    · rintro _ ⟨⟨r, θ⟩, ⟨hr, hθ⟩, rfl⟩
      refine ⟨hδV ?_, ?_⟩
      · rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero]
        exact ⟨abs_lt.2 ⟨by linarith [hr.1], by linarith [hr.2, min_le_left δ (1 / 20)]⟩,
          abs_lt.2 ⟨by linarith [hθ.1, min_le_left δ (1 / 20)],
            by linarith [hθ.2, min_le_left δ (1 / 20)]⟩⟩
      have hn : ‖P (r, θ) - k.val‖ = r := by
        simp only [P, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_exp_ofReal_mul_I, hu, mul_one]
        exact abs_of_pos (by linarith [hr.1])
      have hr' : r ≤ 1 / 10 := by linarith [hr.2, min_le_right δ (1 / 20 : ℝ)]
      refine ⟨norm_add_nine_lt_of_near (k := k) (by rw [hn]; linarith), fun j => ?_⟩
      rcases eq_or_ne j k with rfl | hj
      · rw [hn]; exact hr.1
      · have := norm_sub_slot_ge (p := P (r, θ)) (k := k.val) (δ := r) hn.le (j := j.val)
          fun e => hj (Fin.ext e)
        linarith
    · have hmem := hW z hz.1
      have hx0 : R x = (1 / 20, 0) := by
        simp only [R, hk', Prod.mk.injEq, true_and]
        rw [show (x - k.val) / u = ((1 / 20 : ℝ) : ℂ) by rw [div_eq_iff hu0]; simp [u]; ring,
          Complex.arg_ofReal_of_nonneg (by norm_num)]
      rw [hx0, Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq,
        Real.dist_eq, sub_zero] at hmem
      refine ⟨R z, ⟨⟨hz.2.2 k, by linarith [(abs_lt.1 hmem.1).2]⟩, abs_lt.1 hmem.2⟩, ?_⟩
      show (k.val : ℂ) + _ * _ * u = z
      simp only [R]
      rw [show ‖z - k.val‖ = ‖(z - k.val) / u‖ by rw [norm_div, hu, div_one],
        Complex.norm_mul_exp_arg_mul_I, div_mul_cancel₀ _ hu0, add_sub_cancel]
  · push Not at hk
    have hout : ‖x + 9‖ = (n : ℝ) + 9 :=
      le_antisymm hx.1 (not_lt.1 fun hlt => hx' ⟨hlt, hk⟩)
    set η := min ε (1 / 4)
    refine ⟨Metric.ball x η ∩ Metric.ball (-9) ((n : ℝ) + 9), Metric.ball x η,
      ((convex_ball x η).inter (convex_ball _ _)).isPreconnected, ?_, Metric.isOpen_ball,
      Metric.mem_ball_self (lt_min hε (by norm_num)), fun z hz => ⟨hz.1, ?_⟩⟩
    · rintro z ⟨hz₁, hz₂⟩
      rw [Metric.mem_ball, dist_eq_norm, sub_neg_eq_add] at hz₂
      refine ⟨hball (Metric.ball_subset_ball (min_le_left _ _) hz₁), hz₂, fun k => ?_⟩
      have h₁ : 1 / 2 < ‖x - k.val‖ :=
        not_le.1 fun hle => (norm_add_nine_lt_of_near (k := k) hle).ne hout
      rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hz₁
      linarith [norm_sub_le_norm_sub_add_norm_sub x z (k.val : ℂ), min_le_right ε (1 / 4 : ℝ)]
    · rw [Metric.mem_ball, dist_eq_norm, sub_neg_eq_add]
      exact hz.2.1

/-- Points of two triangles are near points of both with one image inside. -/
def IsNear (T : Fin N → C(stdSimplex ℝ (Fin 3), page n))
    (a b : Fin N × stdSimplex ℝ (Fin 3)) : Prop :=
  (a.2, b.2) ∈ closure {r : stdSimplex ℝ (Fin 3) × stdSimplex ℝ (Fin 3) |
    T a.1 r.1 = T b.1 r.2 ∧ T a.1 r.1 ∈ innerPage n}

/-- **Fans are connected**: the triangles at a point of the boundary are joined through points
inside. -/
theorem eqvGen_isNear (T : Fin N → C(stdSimplex ℝ (Fin 3), page n))
    (hcover : ∀ p, ∃ i q, T i q = p) (hinj : ∀ i q q', T i q = T i q' → q = q')
    (hpos : ∀ (i : Fin N) (q : stdSimplex ℝ (Fin 3)), (∀ l, 0 < q l) → T i q ∈ innerPage n)
    {i i' : Fin N} {q q' : stdSimplex ℝ (Fin 3)} (e : T i q = T i' q')
    (hp : T i q ∉ innerPage n) : Relation.EqvGen (IsNear T) (i, q) (i', q') := by
  classical
  set p := T i q
  let T' : Fin N × stdSimplex ℝ (Fin 3) → page n := fun z => T z.1 z.2
  have hT' : Continuous T' := continuous_prod_of_discrete_left.2 fun j => (T j).continuous
  set F : Set (Fin N × stdSimplex ℝ (Fin 3)) := T' ⁻¹' {p}
  have hF : F.Finite := by
    refine Set.Finite.of_finite_image (f := Prod.fst) (Set.toFinite _) ?_
    rintro ⟨j, r⟩ hr ⟨j', r'⟩ hr' (rfl : j = j')
    exact Prod.ext rfl (hinj j r r' ((hr : T j r = p).trans (hr' : T j r' = p).symm))
  by_contra hne
  set A := {z ∈ F | Relation.EqvGen (IsNear T) (i, q) z}
  set B := {z ∈ F | ¬ Relation.EqvGen (IsNear T) (i, q) z}
  set D := {z : (Fin N × stdSimplex ℝ (Fin 3)) × Fin N × stdSimplex ℝ (Fin 3) |
    T' z.1 = T' z.2 ∧ T' z.1 ∈ innerPage n}
  have hAB : A ×ˢ B ⊆ (closure D)ᶜ := by
    rintro ⟨⟨a, r⟩, ⟨b, r'⟩⟩ ⟨ha, hb⟩ hcl
    refine hb.2 (ha.2.trans _ _ _ (.rel _ _ ?_))
    rw [IsNear, mem_closure_iff]
    intro O hO hrO
    obtain ⟨⟨⟨a', s⟩, b', s'⟩, ⟨⟨ea, eb⟩, hsO⟩, hD⟩ := mem_closure_iff.1 hcl
      ({z | z.1.1 = a ∧ z.2.1 = b} ∩ (fun z => (z.1.2, z.2.2)) ⁻¹' O)
      ((((isOpen_discrete {a}).preimage (continuous_fst.comp continuous_fst)).inter
        ((isOpen_discrete {b}).preimage (continuous_fst.comp continuous_snd))).inter
          (hO.preimage (by fun_prop))) ⟨⟨rfl, rfl⟩, hrO⟩
    obtain rfl : a' = a := ea
    obtain rfl : b' = b := eb
    exact ⟨(s, s'), hsO, hD⟩
  obtain ⟨OA, OB, hOA, hOB, hAsub, hBsub, hOAB⟩ := generalized_tube_lemma
    (hF.subset fun z hz => hz.1).isCompact (hF.subset fun z hz => hz.1).isCompact
    isClosed_closure.isOpen_compl hAB
  have hnoPair : ∀ z ∈ OA, ∀ z' ∈ OB, T' z = T' z' → T' z ∉ innerPage n :=
    fun z hz z' hz' e' hin => hOAB (mk_mem_prod hz hz') (subset_closure ⟨e', hin⟩)
  have hrest : IsClosed (T' '' (OA ∪ OB)ᶜ) :=
    ((hOA.union hOB).isClosed_compl.isCompact.image hT').isClosed
  obtain ⟨V, hV, hVeq⟩ := isOpen_induced_iff.1 hrest.isOpen_compl
  have hpV : (p : ℂ) ∈ V := by
    show p ∈ Subtype.val ⁻¹' V
    rw [hVeq]
    rintro ⟨z, hz, ez⟩
    refine hz ?_
    rcases Classical.em (Relation.EqvGen (IsNear T) (i, q) z) with h | h
    · exact Or.inl (hAsub ⟨ez, h⟩)
    · exact Or.inr (hBsub ⟨ez, h⟩)
  obtain ⟨S, W, hS, hSV, hW, hxW, hWS⟩ := exists_connected_inside p.2 hp hV hpV
  set S' : Set (page n) := Subtype.val ⁻¹' S
  have hS' : IsPreconnected S' := by
    rw [← (IsInducing.subtypeVal).isPreconnected_image, image_preimage_eq_of_subset]
    · exact hS
    · exact fun z hz => ⟨⟨z, pageInterior_subset_page n (hSV hz).2⟩, rfl⟩
  set PA : Set (page n) := (T' '' OAᶜ)ᶜ
  set PB : Set (page n) := (T' '' OBᶜ)ᶜ
  have hPA : IsOpen PA := (hOA.isClosed_compl.isCompact.image hT').isClosed.isOpen_compl
  have hPB : IsOpen PB := (hOB.isClosed_compl.isCompact.image hT').isClosed.isOpen_compl
  have hin : ∀ s ∈ S', s ∈ innerPage n := fun s hs => (hSV hs).2
  have hpre : ∀ s ∈ S', ∀ z, T' z = s → z ∈ OA ∪ OB := fun s hs z hz => by
    by_contra hnot
    have : s ∈ Subtype.val ⁻¹' V := (hSV hs).1
    rw [hVeq] at this
    exact this ⟨z, hnot, hz⟩
  have side : ∀ s ∈ S', ∀ z, T' z = s → (z ∈ OA → s ∈ PA) ∧ (z ∈ OB → s ∈ PB) :=
    fun s hs z hz => by
    refine ⟨fun hzA => ?_, fun hzB => ?_⟩
    · rintro ⟨z', hz', ez'⟩
      exact hnoPair z hzA z' ((hpre s hs z' ez').resolve_left hz') (hz.trans ez'.symm)
        (hz.symm ▸ hin s hs)
    · rintro ⟨z', hz', ez'⟩
      exact hnoPair z' ((hpre s hs z' ez').resolve_right hz') z hzB (ez'.trans hz.symm)
        (ez'.symm ▸ hin s hs)
  have hnear : ∀ (z : Fin N × stdSimplex ℝ (Fin 3)) (O : Set _), IsOpen O → z ∈ O → T' z = p →
      ∃ z' ∈ O, T' z' ∈ S' := fun z O hO hzO hz => by
    obtain ⟨r, ⟨hrO, hrW⟩, hr⟩ := mem_closure_iff.1 (dense_simplex_pos z.2)
      ((fun r => (z.1, r)) ⁻¹' (O ∩ (fun y => (T' y : ℂ)) ⁻¹' W))
      ((hO.inter (hW.preimage (continuous_subtype_val.comp hT'))).preimage
        (Continuous.prodMk_right z.1))
      ⟨hzO, show (T' z : ℂ) ∈ W by rw [hz]; exact hxW⟩
    exact ⟨(z.1, r), hrO, hWS ⟨hrW, hpos z.1 r hr⟩⟩
  obtain ⟨za, hza, hsa⟩ := hnear (i, q) OA hOA (hAsub ⟨rfl, .refl _⟩) rfl
  obtain ⟨zb, hzb, hsb⟩ := hnear (i', q') OB hOB (hBsub ⟨e.symm, hne⟩) e.symm
  obtain ⟨s, hs, hsA, hsB⟩ := hS' PA PB hPA hPB
    (fun s hs => by
      obtain ⟨j, r, hjr⟩ := hcover s
      rcases hpre s hs (j, r) hjr with h | h
      · exact Or.inl ((side s hs _ hjr).1 h)
      · exact Or.inr ((side s hs _ hjr).2 h))
    ⟨_, hsa, (side _ hsa za rfl).1 hza⟩ ⟨_, hsb, (side _ hsb zb rfl).2 hzb⟩
  obtain ⟨j, r, hjr⟩ := hcover s
  have hA : (j, r) ∈ OA := by_contra fun h => hsA ⟨_, h, hjr⟩
  have hB : (j, r) ∈ OB := by_contra fun h => hsB ⟨_, h, hjr⟩
  refine hnoPair _ hA _ hB rfl ?_
  show T j r ∈ innerPage n
  rw [hjr]
  exact hin s hs

end DefectTQFT.SurgeryHQFT.OpenBook.Model

end
