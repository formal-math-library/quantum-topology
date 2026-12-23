import Canon.CobordismProgram.CobordismCategory.CollaredLifts
import Canon.Lemmas.ComparisonTheorems.CobordismCategory.CompactFamilies
import Canon.Lemmas.ComparisonTheorems.CobordismCategory.Cylinder

/-!
# Tests of the cobordisms whose lift is constant near the walls

* A cylinder belongs to them exactly when its structure is constant in time near both walls. So a
  point labelled by the time, which is a morphism of `C_θ`, does not.
* If the fibres of `θ` are totally disconnected, all morphisms of `C_θ` belong to them.
* They form a subcategory.
-/

noncomputable section

namespace ComparisonTheorems.CobordismCategory.CollaredSanity

open CategoryTheory Set HigherBord

variable {d N : ℕ} {B : Type} [TopologicalSpace B] {θ : C(B, TopCat.infiniteGrassmannian d)}

/-- The identities and the composites of morphisms with collared lifts have collared lifts. -/
theorem isMultiplicative_collaredLifts : (collaredLifts θ).IsMultiplicative :=
  inferInstance

/-! ### Cylinders -/

/-- A cylinder is collared exactly when its lift is constant in time near both walls. -/
theorem isCollared_cylinder_iff (c : Cylinder θ N) {a₀ a₁ : ℝ} (h : a₀ < a₁) :
    collaredLifts θ (Hom.cobordism (c.cobordism h) : c.slice a₀ ⟶ c.slice a₁) ↔
      ∃ ε > 0, ∀ p, ∀ t ∈ Icc a₀ a₁,
        (t < a₀ + ε → c.lift (t, p) = c.lift (a₀, p)) ∧
        (a₁ - ε < t → c.lift (t, p) = c.lift (a₁, p)) := by
  rw [collaredLifts_cobordism_iff]
  have key (t t' : ℝ) (ht : t ∈ Icc a₀ a₁) : (∀ v b, (atTime t v, b) ∈ (c.cobordism h).graph ↔
      (atTime t' v, b) ∈ (c.slice t').graph) ↔ ∀ p, c.lift (t, p) = c.lift (t', p) := by
    constructor
    · intro h' p
      obtain ⟨q, hq, hq'⟩ := c.mem_slice_iff.1 ((h' _ _).1 (c.mem_slab_iff.2 ⟨ht, p, rfl⟩))
      obtain rfl : q = p := Subtype.ext (TopCat.finiteCoordinates_injective N hq)
      exact hq'.symm
    · intro h' v b
      refine c.mem_slab_iff.trans ((and_iff_right ht).trans ?_)
      simp only [c.mem_slice_iff, h']
  constructor
  · rintro ⟨ε, hε, h'⟩
    refine ⟨ε, hε, fun p t ht ↦ ⟨fun ht' ↦ ?_, fun ht' ↦ ?_⟩⟩
    · exact (key t a₀ ht).1 (fun v b ↦ (h' v b).1 t ⟨ht.1, ht'⟩) p
    · exact (key t a₁ ht).1 (fun v b ↦ (h' v b).2 t ⟨ht', ht.2⟩) p
  · rintro ⟨ε, hε, h'⟩
    refine ⟨min ε (a₁ - a₀), lt_min hε (sub_pos.2 h), fun v b ↦
      ⟨fun t (ht : t ∈ Ico a₀ (a₀ + min ε (a₁ - a₀))) ↦ ?_,
        fun t (ht : t ∈ Ioc (a₁ - min ε (a₁ - a₀)) a₁) ↦ ?_⟩⟩
    · have h₂ := lt_min_iff.1 (sub_lt_iff_lt_add'.2 ht.2)
      have ht' : t ∈ Icc a₀ a₁ := ⟨ht.1, by linarith [h₂.2]⟩
      exact (key t a₀ ht').2 (fun p ↦ (h' p t ht').1 (by linarith [h₂.1])) v b
    · have h₂ := lt_min_iff.1 (sub_lt_comm.1 ht.1)
      have ht' : t ∈ Icc a₀ a₁ := ⟨by linarith [h₂.2], ht.2⟩
      exact (key t a₁ ht').2 (fun p ↦ (h' p t ht').2 (by linarith [h₂.1])) v b

/-- **Lifts may move near the walls.** The interval whose points carry their time as a structure is
a morphism of the cobordism category, but its structure does not restrict to constant ones on
collars. -/
theorem not_isCollared_labelledPoint :
    ¬ collaredLifts _ (Hom.cobordism ((labelledPoint (.id ℝ)).cobordism one_pos) :
      (labelledPoint (.id ℝ)).slice 0 ⟶ (labelledPoint (.id ℝ)).slice 1) := by
  rw [isCollared_cylinder_iff]
  rintro ⟨ε, hε, h⟩
  have h₁ := ((h ⟨0, trivial⟩ (min (ε / 2) 1) ⟨by positivity, min_le_right _ _⟩).1
    (by linarith [min_le_left (ε / 2) 1]))
  have h₂ : min (ε / 2) 1 = 0 := congrArg Prod.snd h₁
  exact (lt_min (half_pos hε) one_pos).ne' h₂

/-- If the label is constant, so is the structure. -/
theorem isCollared_labelledPoint (r : ℝ) {a₀ a₁ : ℝ} (h : a₀ < a₁) :
    collaredLifts _ (Hom.cobordism ((labelledPoint (.const ℝ r)).cobordism h) :
      (labelledPoint (.const ℝ r)).slice a₀ ⟶ (labelledPoint (.const ℝ r)).slice a₁) :=
  (isCollared_cylinder_iff _ h).2 ⟨1, one_pos, fun _ _ _ ↦ ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩⟩

/-! ### Structures without paths in the fibres -/

/-- Where a cobordism is a product with the manifold of an object, it has the same tangent
planes. -/
theorem plane_eq {x y z : Obj θ} (f : Cobordism x y) {I : Set ℝ} (hI : IsOpen I)
    (hxy : I ⊆ Ioo x.time y.time)
    (hz : ∀ t ∈ I, ∀ v, atTime t v ∈ Prod.fst '' f.graph ↔ atTime z.time v ∈ Prod.fst '' z.graph)
    {t : ℝ} (ht : t ∈ I) {v : ℕ →₀ ℝ} {b b' : B} (hb : (atTime t v, b) ∈ f.graph)
    (hb' : (atTime z.time v, b') ∈ z.graph) : θ b = θ b' := by
  obtain ⟨N₁, h₁⟩ := f.exists_stage
  obtain ⟨N₂, h₂⟩ := z.exists_stage
  obtain ⟨W, l, -, hs, hG⟩ := h₁ (N₁ + N₂) (by omega)
  obtain ⟨M, l', hs', hG'⟩ := h₂ (N₁ + N₂) (by omega)
  obtain ⟨p, hp⟩ := hG.le hb
  obtain ⟨q, hq⟩ := hG'.le hb'
  obtain ⟨hp, rfl⟩ := Prod.ext_iff.1 hp
  obtain ⟨hq, rfl⟩ := Prod.ext_iff.1 hq
  obtain rfl : TopCat.finiteCoordinates _ q.1 = v := atTime_injective _ hq
  have hpt : p.1 0 = t := by
    rw [← finiteCoordinates_succ_zero]
    exact (DFunLike.congr_fun hp 0).trans (atTime_zero _ _)
  have hpq : forgetTime _ p.1 = q := TopCat.finiteCoordinates_injective _
    (atTime_injective t ((atTime_forgetTime hpt).trans hp))
  have hW : W ∩ {p | p 0 ∈ I} = forgetTime _ ⁻¹' M ∩ {p | p 0 ∈ I} := by
    refine Set.ext fun r ↦ and_congr_left fun hr ↦ ?_
    have hr' := hz _ hr (TopCat.finiteCoordinates _ (forgetTime _ r))
    rw [atTime_forgetTime rfl, hG, hG', ← range_comp, ← range_comp] at hr'
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨m, hm⟩ := hr'.1 ⟨⟨r, h⟩, rfl⟩
      exact mem_preimage.2 (TopCat.finiteCoordinates_injective _ (atTime_injective _ hm) ▸ m.2)
    · obtain ⟨m, hm⟩ := hr'.2 ⟨⟨_, h⟩, rfl⟩
      exact mem_of_eq_of_mem (TopCat.finiteCoordinates_injective _ hm).symm m.2
  have hp' : p.1 ∈ {p : EuclideanSpace ℝ (Fin (N₁ + N₂ + 1)) | p 0 ∈ I} := by
    rwa [mem_ofPred, hpt]
  have h₃ := (hs p (hxy hp')).congr_inter (hI.preimage (by fun_prop)) hp' hW
  have h₄ := hs' p (hpq ▸ q.2)
  exact Subtype.ext (((isSubmersiveOnAt_iff_map_tangentSpace h₃.mem).1 h₃).2.symm.trans
    (((isSubmersiveOnAt_iff_map_tangentSpace h₃.mem).1 h₄).2.trans
      (congrArg (fun m ↦ (θ (l' m)).1) (Subtype.ext hpq))))

/-- Over an interval of times that ends in a wall and where the manifold is a product, a structure
that lifts the same planes as the one in the wall is constant in time, if the fibres of `θ` are
totally disconnected. -/
theorem mem_graph_iff_of_isTotallyDisconnected {x y z : Obj θ} (f : Cobordism x y) {J : Set ℝ}
    (hJ : J.OrdConnected) (hzJ : z.time ∈ J) (hfz : f.graph ∩ {q | q.1 0 = z.time} = z.graph)
    (hz : ∀ t ∈ J, ∀ v, atTime t v ∈ Prod.fst '' f.graph ↔ atTime z.time v ∈ Prod.fst '' z.graph)
    (hP : ∀ t ∈ J, ∀ v b b', (atTime t v, b) ∈ f.graph →
      (atTime z.time v, b') ∈ z.graph → θ b = θ b')
    (hθ : ∀ P, IsTotallyDisconnected (θ ⁻¹' {P})) {t : ℝ} (ht : t ∈ J) (v : ℕ →₀ ℝ) (b : B) :
    (atTime t v, b) ∈ f.graph ↔ (atTime z.time v, b) ∈ z.graph := by
  have key {b b'} (hb : (atTime t v, b) ∈ f.graph) (hb' : (atTime z.time v, b') ∈ z.graph) :
      b = b' := by
    obtain ⟨N, h⟩ := f.exists_stage
    obtain ⟨W, l, -, -, hG⟩ := h N le_rfl
    have hb₀ := (hfz.ge hb').1
    obtain ⟨p, hp⟩ := hG.le hb₀
    obtain ⟨hp, -⟩ := Prod.ext_iff.1 hp
    let P (s : ℝ) : EuclideanSpace ℝ (Fin (N + 1)) :=
      WithLp.toLp 2 (Fin.cons s (forgetTime N p.1).ofLp)
    have hP₀ : Continuous P := by
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
      cases i using Fin.cases with
      | zero => exact continuous_id
      | succ i => exact continuous_const
    have hp₀ : p.1 0 = z.time := (finiteCoordinates_succ_zero _).symm.trans
      ((DFunLike.congr_fun hp 0).trans (atTime_zero _ _))
    have hP₁ (s : ℝ) : TopCat.finiteCoordinates (N + 1) (P s) = atTime s v :=
      (atTime_forgetTime (p := P s) rfl).symm.trans
        (congrArg _ (atTime_injective _ ((atTime_forgetTime hp₀).trans hp)))
    have hPW (s : J) : P s ∈ W := by
      obtain ⟨⟨_, c⟩, hc, hc'⟩ := (hz s s.2 v).2 ⟨_, hb', rfl⟩
      obtain ⟨m, hm⟩ := hG.le hc
      exact mem_of_eq_of_mem (TopCat.finiteCoordinates_injective _
        ((hP₁ s).trans (hc'.symm.trans (congrArg Prod.fst hm).symm))) m.2
    have hγ (s : J) : (atTime s v, l ⟨P s, hPW s⟩) ∈ f.graph :=
      hG.ge ⟨⟨P s, hPW s⟩, Prod.ext (hP₁ s) rfl⟩
    have := Subtype.preconnectedSpace hJ.isPreconnected
    have h₁ := hθ (θ b') (range fun s : J ↦ l ⟨P s, hPW s⟩)
      (range_subset_iff.2 fun s ↦ hP s s.2 v _ _ (hγ s) hb')
      (isPreconnected_range (l.continuous.comp ((hP₀.comp continuous_subtype_val).subtype_mk _)))
    exact (f.eq_of_mem hb (hγ ⟨t, ht⟩)).trans
      ((h₁ ⟨⟨t, ht⟩, rfl⟩ ⟨⟨_, hzJ⟩, rfl⟩).trans (f.eq_of_mem (hγ ⟨_, hzJ⟩) hb₀))
  constructor
  · intro hb
    obtain ⟨⟨_, b'⟩, hb', rfl⟩ := (hz t ht v).1 ⟨_, hb, rfl⟩
    exact key hb hb' ▸ hb'
  · intro hb'
    obtain ⟨⟨_, b⟩, hb, rfl⟩ := (hz t ht v).2 ⟨_, hb', rfl⟩
    exact key hb hb' ▸ hb

/-- If the fibres of `θ` are totally disconnected, the structure of a cobordism is constant on its
collars. -/
theorem mem_graph_iff_of_hasCollars {x y : Obj θ} (f : Cobordism x y) {δ : ℝ} (hδ : 0 < δ)
    (hδ' : δ ≤ y.time - x.time) (hc : HasCollars x.time y.time δ (Prod.fst '' f.graph))
    (hθ : ∀ P, IsTotallyDisconnected (θ ⁻¹' {P})) (v : ℕ →₀ ℝ) (b : B) :
    (∀ t ∈ Ico x.time (x.time + δ), (atTime t v, b) ∈ f.graph ↔ (atTime x.time v, b) ∈ x.graph) ∧
      ∀ t ∈ Ioc (y.time - δ) y.time,
        (atTime t v, b) ∈ f.graph ↔ (atTime y.time v, b) ∈ y.graph := by
  have hx : ∀ t ∈ Ico x.time (x.time + δ), ∀ v,
      atTime t v ∈ Prod.fst '' f.graph ↔ atTime x.time v ∈ Prod.fst '' x.graph := fun t ht v ↦
    ((hc v).1 t ht).trans (f.mem_source_iff v)
  have hy : ∀ t ∈ Ioc (y.time - δ) y.time, ∀ v,
      atTime t v ∈ Prod.fst '' f.graph ↔ atTime y.time v ∈ Prod.fst '' y.graph := fun t ht v ↦
    ((hc v).2 t ht).trans (f.mem_target_iff v)
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · refine mem_graph_iff_of_isTotallyDisconnected f ordConnected_Ico
      (left_mem_Ico.2 (lt_add_of_pos_right _ hδ)) f.graph_source hx (fun t ht v b b' hb hb' ↦ ?_)
      hθ ht v b
    rcases ht.1.eq_or_lt with rfl | h
    · exact congrArg θ (f.eq_of_mem hb (f.graph_source.ge hb').1)
    · exact plane_eq f isOpen_Ioo (fun s hs ↦ ⟨hs.1, by linarith [hs.2]⟩)
        (fun s hs ↦ hx s (Ioo_subset_Ico_self hs)) ⟨h, ht.2⟩ hb hb'
  · refine mem_graph_iff_of_isTotallyDisconnected f ordConnected_Ioc
      (right_mem_Ioc.2 (sub_lt_self _ hδ)) f.graph_target hy (fun t ht v b b' hb hb' ↦ ?_)
      hθ ht v b
    rcases ht.2.eq_or_lt with rfl | h
    · exact congrArg θ (f.eq_of_mem hb (f.graph_target.ge hb').1)
    · exact plane_eq f isOpen_Ioo (fun s hs ↦ ⟨by linarith [hs.1], hs.2⟩)
        (fun s hs ↦ hy s (Ioo_subset_Ioc_self hs)) ⟨ht.1, h⟩ hb hb'

/-- **If the fibres of `θ` are totally disconnected, every lift is constant near the walls.** So for
the cobordism category without structures, `θ = id`, and the one of oriented manifolds, where `θ` is
a double covering, nothing is left out. -/
theorem collaredLifts_eq_top (hθ : ∀ P, IsTotallyDisconnected (θ ⁻¹' {P})) :
    collaredLifts θ = ⊤ := by
  refine top_le_iff.1 fun x y f _ ↦ ?_
  cases f with
  | id => exact .id _
  | cobordism f =>
    obtain ⟨ε, hε, hc⟩ := f.exists_collars
    have hδ := lt_min hε (sub_pos.2 f.time_lt)
    exact .cobordism ⟨_, hδ, mem_graph_iff_of_hasCollars f hδ (min_le_right _ _)
      (HasCollars.anti hc (min_le_left _ _)) hθ⟩

/-- In particular this is so for `θ = id`. -/
theorem collaredLifts_id : collaredLifts (.id (TopCat.infiniteGrassmannian d)) = ⊤ :=
  collaredLifts_eq_top fun _ ↦ isTotallyDisconnected_singleton

end ComparisonTheorems.CobordismCategory.CollaredSanity

end
