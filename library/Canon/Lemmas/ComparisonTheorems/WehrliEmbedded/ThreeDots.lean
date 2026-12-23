/-
A sphere with three dots may be added anywhere.
-/
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.AddSphere
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Upper

/-!
# Spheres with three dots

In a local theory of dotted surfaces on a connected open set, a sphere with three dots that is added
to a surface gives the same class wherever it is put, and it may be exchanged for two more dots on
any component of the surface.

## Main results

* `ComparisonTheorems.WehrliEmbedded.LocalTheory.AddsSphere.cls_eq_of_isPreconnected`: the place does not
  matter.
* `ComparisonTheorems.WehrliEmbedded.LocalTheory.AddsSphere.cls_eq_of_two_dots`: two dots and a sphere.
-/

open Set Function Metric Topology Filter FurtherNotions FurtherNotions.AnnularCobordism
open scoped ContDiff

noncomputable section

namespace ComparisonTheorems.WehrliEmbedded.LocalTheory

variable {Ω : Set (ℂ × ℝ)} {S V : Type*} [AddCommGroup V] {L : LocalTheory Ω S V} {W W' W'' X : S}
  {e f : ℂ × ℝ → ℂ × ℝ}

/-- The upper half of a window in which a surface is a plane is a window off this surface. -/
theorem exists_upper (he : IsWindow Ω e) (hW : ∀ q, e q ∈ L.carrier W ↔ q.2 = 0) :
    IsWindow Ω (fun q => e (q.1, Real.exp q.2)) ∧
      Disjoint (L.carrier W) (range fun q : ℂ × ℝ => e (q.1, Real.exp q.2)) ∧
      ∀ q : ℂ × ℝ, 0 < q.2 → e q ∈ range fun q : ℂ × ℝ => e (q.1, Real.exp q.2) := by
  refine ⟨isWindow_exp he, disjoint_right.2 (forall_mem_range.2 fun q hq => ?_), fun q hq => ?_⟩
  · exact (Real.exp_pos q.2).ne' ((hW _).1 hq)
  · exact ⟨(q.1, Real.log q.2), by simp [Real.exp_log hq]⟩

/-- Where a surface is a plane, a sphere with three dots beside it may be exchanged for two dots on
it. -/
theorem AddsSphere.cls_eq_of_plane (h : L.AddsSphere W f 3 W') (he : IsWindow Ω e)
    (hW : L.LooksLike e {q | q.2 = 0} ∅ W) (hX : L.carrier X = L.carrier W) {P : Set (ℂ × ℝ)}
    (hP : P ⊆ {q | q.2 = 0}) (hn : P.ncard = 2) (hXd : L.dots X = L.dots W ∪ e '' P)
    (hef : (range e ∩ range f).Nonempty) : L.cls W' = L.cls X := by
  have key : ∀ {e P}, IsWindow Ω e → L.LooksLike e {q | q.2 = 0} ∅ W → P ⊆ {q | q.2 = 0} →
      P.ncard = 2 → L.dots X = L.dots W ∪ e '' P → (∃ q : ℂ × ℝ, 0 < q.2 ∧ e q ∈ range f) →
        L.cls W' = L.cls X := fun {e P} he hW hP hn hXd ⟨q, hq, hqf⟩ => by
    obtain ⟨g, hg, hgX⟩ := exists_cls_eq_of_plane he hW hX hP hn hXd
    obtain ⟨hu, hud, hur⟩ := exists_upper he fun q => Set.ext_iff.1 hW.1 q
    obtain ⟨Z, hZ⟩ := exists_addsSphere hu hud 3
    have hgr : range (e ∘ g) ⊆ range fun q : ℂ × ℝ => e (q.1, Real.exp q.2) := by
      rintro _ ⟨p, rfl⟩
      exact hur _ (hg.range_subset (mem_range_self p))
    obtain ⟨Y, hY⟩ := exists_addsSphere (L := L) (W := W) (he.precomp ⟨hg.contDiff, hg.injective,
      hg.bijective_fderiv, subset_univ _⟩) (hud.mono_right hgr) 3
    rw [h.cls_eq_of_inter hZ ⟨e q, hqf, hur q hq⟩, hZ.cls_eq_of_range_subset hY hgr, hgX Y hY]
  obtain ⟨_, ⟨q, rfl⟩, hqf⟩ := hef
  have h0 : q.2 ≠ 0 := fun h0 => disjoint_left.1 h.disjoint (hW.1.superset h0) hqf
  rcases lt_or_gt_of_ne h0 with h0 | h0
  · refine key (e := e ∘ Neg.neg) (P := Neg.neg '' P)
      (he.comp_of_inverse contDiff_neg contDiff_neg neg_neg neg_neg) ⟨?_, ?_⟩ ?_
      ((ncard_image_of_injective _ neg_injective).trans hn) ?_
      ⟨-q, neg_pos.2 h0, by rwa [comp_apply, neg_neg]⟩
    · rw [preimage_comp, hW.1]
      ext p
      simp
    · rw [preimage_comp, hW.2, preimage_empty]
    · rintro _ ⟨p, hp, rfl⟩
      simpa using hP hp
    · rw [hXd, ← image_comp]
      simp
  · exact key he hW hP hn hXd ⟨q, h0, hqf⟩

/-- Near each point there is a window off a surface. -/
theorem exists_window_off (L : LocalTheory Ω S V) (W : S) {a : ℂ × ℝ} (ha : a ∈ Ω)
    {N : Set (ℂ × ℝ)} (hN : N ∈ 𝓝 a) :
    ∃ e, IsWindow Ω e ∧ range e ⊆ N ∧ Disjoint (L.carrier W) (range e) := by
  obtain ⟨O, hON, hO, haO⟩ := _root_.mem_nhds_iff.1 (inter_mem hN (L.isOpen.mem_nhds ha))
  by_cases haW : a ∈ L.carrier W
  · obtain ⟨e, he, -, heW⟩ := exists_planeWindow (L.isSurfaceAt W a haW ha) haW hO haO
    obtain ⟨hu, hud, -⟩ := exists_upper (L := L) ⟨he.contDiff, he.injective, he.bijective_fderiv,
      he.range_subset.trans fun x hx => (hON hx).2⟩ heW
    refine ⟨_, hu, ?_, hud⟩
    rintro _ ⟨q, rfl⟩
    exact (hON (he.range_subset (mem_range_self _))).1
  · obtain ⟨e, he, -⟩ := exists_smallWindow (hO.sdiff (L.isClosed W)) ⟨haO, haW⟩
    exact ⟨e, ⟨he.contDiff, he.injective, he.bijective_fderiv,
      he.range_subset.trans fun x hx => (hON hx.1).2⟩,
      he.range_subset.trans fun x hx => (hON hx.1).1,
      disjoint_right.2 fun x hx => (he.range_subset hx).2⟩

/-- Near each point a sphere with three dots may be put anywhere. -/
theorem exists_cls_eq_near (L : LocalTheory Ω S V) (W : S) {a : ℂ × ℝ} (ha : a ∈ Ω) :
    ∃ v, ∃ N ∈ 𝓝 a, ∀ f W', L.AddsSphere W f 3 W' → range f ⊆ N → L.cls W' = v := by
  by_cases haW : a ∈ L.carrier W
  · obtain ⟨e, he, he0, heW⟩ := exists_planeWindow (L.isSurfaceAt W a haW ha) haW
      (L.isOpen.sdiff ((L.finite_dots W).subset (t := L.dots W \ {a}) sdiff_subset).isClosed)
      ⟨ha, fun h => h.2 rfl⟩
    have he' : IsWindow Ω e := ⟨he.contDiff, he.injective, he.bijective_fderiv,
      he.range_subset.trans sdiff_subset⟩
    -- a smaller window off the point, where there are no dots
    obtain ⟨σ, hσ, hσi, hσd, hσr, -⟩ := exists_embedding_ball (1 : ℂ)
      (show (0 : ℝ) < 1 / 4 by norm_num) (show (1 / 4 : ℝ) < 1 / 2 by norm_num)
    have h₁ : IsWindow Ω (e ∘ Prod.map σ id) := by
      have := isWindow_prodMap hσ contDiff_id hσi injective_id hσd
        (fun t : ℝ => by rw [fderiv_id]; exact bijective_id) (subset_univ _) (subset_univ _)
      rw [univ_prod_univ] at this
      exact he'.precomp this
    have hW₁ : L.LooksLike (e ∘ Prod.map σ id) {q | q.2 = 0} ∅ W := by
      refine ⟨Set.ext fun q => heW _, eq_empty_of_forall_notMem fun q hq => ?_⟩
      have h1 : e (Prod.map σ id q) = a := by
        by_contra h1
        exact (he.range_subset (mem_range_self _)).2 ⟨hq, h1⟩
      have h2 : σ q.1 = 0 := congrArg Prod.fst (he.injective (h1.trans he0.symm))
      have h3 := mem_ball.1 (hσr (mem_range_self q.1))
      rw [h2] at h3
      norm_num at h3
    obtain ⟨X, hX, hXd⟩ := L.exists_dots W
      (P := L.dots W ∪ (e ∘ Prod.map σ id) '' {(0, 0), (1, 0)})
      ((L.finite_dots W).union ((toFinite _).image _)) (union_subset (L.dots_subset W) (by
        rintro _ ⟨q, hq, rfl⟩
        refine ⟨hW₁.1.superset ?_, h₁.range_subset (mem_range_self _)⟩
        rcases hq with rfl | rfl <;> rfl))
    have key : ∀ {e' f W'}, IsWindow Ω e' → (∀ q, e' q ∈ L.carrier W ↔ q.2 = 0) →
        L.AddsSphere W f 3 W' → (∃ q : ℂ × ℝ, 0 < q.2 ∧ e' q ∈ range f) →
          (∃ q : ℂ × ℝ, 0 < q.2 ∧ e' q ∈ range (e ∘ Prod.map σ id)) → L.cls W' = L.cls X :=
      fun he' heW' hf ⟨q, hq, hqf⟩ ⟨p, hp, hpe⟩ => by
        obtain ⟨hu, hud, hur⟩ := exists_upper he' heW'
        obtain ⟨Z, hZ⟩ := exists_addsSphere hu hud 3
        rw [hf.cls_eq_of_inter hZ ⟨_, hqf, hur q hq⟩]
        refine hZ.cls_eq_of_plane h₁ hW₁ hX (P := {(0, 0), (1, 0)}) ?_
          (ncard_pair fun h => by norm_num at h) hXd ⟨_, hpe, hur p hp⟩
        rintro q (rfl | rfl) <;> rfl
    refine ⟨L.cls X, range e, he.isOpenEmbedding.isOpen_range.mem_nhds ⟨0, he0⟩,
      fun f W' hf hfe => ?_⟩
    obtain ⟨q, hq⟩ := hfe (mem_range_self 0)
    have h0 : q.2 ≠ 0 := fun h0 =>
      disjoint_left.1 hf.disjoint ((heW q).2 h0) (hq ▸ mem_range_self 0)
    rcases lt_or_gt_of_ne h0 with h0 | h0
    · refine key (e' := e ∘ Neg.neg) (he'.comp_of_inverse contDiff_neg contDiff_neg neg_neg neg_neg)
        (fun q => (heW _).trans neg_eq_zero) hf ⟨-q, neg_pos.2 h0, 0, ?_⟩
        ⟨(-σ 0, 1), one_pos, (0, -1), ?_⟩
      · rw [comp_apply, neg_neg, hq]
      · simp
    · exact key he' heW hf ⟨q, h0, 0, hq.symm⟩ ⟨(σ 0, 1), one_pos, (0, 1), rfl⟩
  · obtain ⟨e, he, he0⟩ := exists_smallWindow (L.isOpen.sdiff (L.isClosed W)) ⟨ha, haW⟩
    obtain ⟨Z, hZ⟩ := exists_addsSphere (L := L) (W := W) ⟨he.contDiff, he.injective,
      he.bijective_fderiv, he.range_subset.trans sdiff_subset⟩
      (disjoint_right.2 fun x hx => (he.range_subset hx).2) 3
    exact ⟨L.cls Z, range e, he.isOpenEmbedding.isOpen_range.mem_nhds ⟨0, he0⟩,
      fun f W' hf hfe => (hZ.cls_eq_of_range_subset hf hfe).symm⟩

/-- **The place of a sphere with three dots does not matter.** -/
theorem AddsSphere.cls_eq_of_isPreconnected (hΩ : IsPreconnected Ω) (h : L.AddsSphere W e 3 W')
    (h' : L.AddsSphere W f 3 W'') : L.cls W' = L.cls W'' := by
  let F : ℂ × ℝ → V → Prop := fun a v =>
    ∃ N ∈ 𝓝 a, ∀ f W', L.AddsSphere W f 3 W' → range f ⊆ N → L.cls W' = v
  have hF : ∀ {a v}, F a v → ∀ᶠ b in 𝓝 a, F b v := fun {a v} ⟨N, hN, hv⟩ => by
    filter_upwards [eventually_mem_nhds_iff.2 hN] with b hb using ⟨N, hb, hv⟩
  have huniq : ∀ {a v v'}, a ∈ Ω → F a v → F a v' → v = v' := by
    intro a v v' ha ⟨N, hN, hv⟩ ⟨N', hN', hv'⟩
    obtain ⟨g, hg, hgN, hgW⟩ := L.exists_window_off W ha (inter_mem hN hN')
    obtain ⟨Z, hZ⟩ := exists_addsSphere hg hgW 3
    rw [← hv g Z hZ (hgN.trans inter_subset_left), hv' g Z hZ (hgN.trans inter_subset_right)]
  have key : ∀ {e W' v}, L.AddsSphere W e 3 W' → F (e 0) v → L.cls W' = v :=
    fun {e W' v} h ⟨N, hN, hv⟩ => by
      obtain ⟨O, hON, hO, h0⟩ := _root_.mem_nhds_iff.1 (inter_mem hN
        (h.isWindow.isOpenEmbedding.isOpen_range.mem_nhds (mem_range_self 0)))
      obtain ⟨g, hg, -⟩ := exists_smallWindow hO h0
      have hge : range g ⊆ range e := hg.range_subset.trans fun x hx => (hON hx).2
      obtain ⟨Z, hZ⟩ := exists_addsSphere (L := L) (W := W) ⟨hg.contDiff, hg.injective,
        hg.bijective_fderiv, hge.trans h.isWindow.range_subset⟩ (h.disjoint.mono_right hge) 3
      rw [h.cls_eq_of_range_subset hZ hge]
      exact hv g Z hZ (hg.range_subset.trans fun x hx => (hON hx).1)
  obtain ⟨v, hv, hv'⟩ := hΩ.induction₂' (fun a b => ∃ v, F a v ∧ F b v)
    (fun a ha => by
      obtain ⟨v, hv⟩ := L.exists_cls_eq_near W ha
      filter_upwards [nhdsWithin_le_nhds (hF hv)] with b hb using ⟨⟨v, hv, hb⟩, v, hb, hv⟩)
    (fun a b c _ hb _ ⟨v, hav, hbv⟩ ⟨v', hbv', hcv'⟩ => ⟨v, hav, huniq hb hbv hbv' ▸ hcv'⟩)
    (h.isWindow.range_subset (mem_range_self 0)) (h'.isWindow.range_subset (mem_range_self 0))
  rw [key h hv, key h' hv']

/-- **Two dots are a sphere with three dots.**  Two dots on a component of a surface may be
exchanged for a sphere with three dots anywhere. -/
theorem AddsSphere.cls_eq_of_two_dots (hΩ : IsPreconnected Ω) (h : L.AddsSphere W f 3 W')
    (hX : L.carrier X = L.carrier W) {T : Set (ℂ × ℝ)} (hT : IsPreconnected T)
    (hTW : T ⊆ L.carrier W ∩ Ω) {x y : ℂ × ℝ} (hx : x ∈ T) (hy : y ∈ T) (hxy : x ≠ y)
    (hxW : x ∉ L.dots W) (hyW : y ∉ L.dots W)
    (hXd : L.dots X = insert y (insert x (L.dots W))) : L.cls W' = L.cls X := by
  obtain ⟨e, he, he0, heW⟩ := exists_planeWindow (L.isSurfaceAt W x (hTW hx).1 (hTW hx).2)
    (hTW hx).1 (L.isOpen.sdiff (L.finite_dots W).isClosed) ⟨(hTW hx).2, hxW⟩
  have hd : ∀ q, e q ∉ L.dots W := fun q => (he.range_subset (mem_range_self q)).2
  have he : IsWindow Ω e := ⟨he.contDiff, he.injective, he.bijective_fderiv,
    he.range_subset.trans sdiff_subset⟩
  have hW : L.LooksLike e {q | q.2 = 0} ∅ W :=
    ⟨Set.ext heW, eq_empty_of_forall_notMem hd⟩
  have h1 : ((1 : ℂ), (0 : ℝ)) ≠ 0 := fun h => by norm_num at h
  -- the second dot moves into the window
  obtain ⟨Y, hY, hYd⟩ := L.exists_dots W
    (P := insert (e (1, 0)) (insert x (L.dots W))) (((L.finite_dots W).insert _).insert _)
    (insert_subset ⟨(heW _).2 rfl, he.range_subset (mem_range_self _)⟩
      (insert_subset (hTW hx) (L.dots_subset W)))
  obtain ⟨hu, hud, hur⟩ := exists_upper he heW
  obtain ⟨Z, hZ⟩ := exists_addsSphere hu hud 3
  have h2 : L.cls Z = L.cls Y := by
    refine hZ.cls_eq_of_plane he hW hY (P := {0, (1, 0)}) ?_ (ncard_pair h1.symm) ?_
      ⟨_, mem_range_self (0, 1), hur _ one_pos⟩
    · rintro q (rfl | rfl) <;> rfl
    · rw [hYd, image_pair, he0, union_comm, insert_union, singleton_union, insert_comm]
  have hpl : IsPreconnected {q : ℂ × ℝ | q.2 = 0} :=
    (convex_hyperplane (LinearMap.snd ℝ ℂ ℝ).isLinear 0).isPreconnected
  rw [h.cls_eq_of_isPreconnected hΩ hZ, h2]
  refine L.cls_eq_of_dots_eq_insert (hY.trans hX.symm) (T := T ∪ e '' {q | q.2 = 0})
    (hT.union x hx ⟨0, rfl, he0⟩ (hpl.image e he.contDiff.continuous.continuousOn))
    (union_subset (hY ▸ hTW) ?_) (Or.inr ⟨_, rfl, rfl⟩) (Or.inl hy) ?_ ?_ hYd hXd
  · rintro _ ⟨q, hq, rfl⟩
    exact ⟨hY ▸ (heW q).2 hq, he.range_subset (mem_range_self q)⟩
  · exact fun h => h.elim (fun h3 => h1 (he.injective (h3.trans he0.symm))) (hd _)
  · exact fun h => h.elim (fun h3 => hxy h3.symm) hyW

end ComparisonTheorems.WehrliEmbedded.LocalTheory
