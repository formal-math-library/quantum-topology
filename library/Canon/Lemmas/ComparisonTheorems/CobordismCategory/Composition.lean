import Canon.Lemmas.ComparisonTheorems.CobordismCategory.Limits
import Mathlib.Topology.Compactness.CompactlyCoherentSpace

/-!
# Composition in the cobordism category is continuous

The composites of morphisms of `C_θ` that vary continuously with a parameter vary continuously, if
the parameters form a compactly generated space, for example a locally compact or a metric space.
Near the middle wall a composite is a product with a line, so its manifold varies continuously with
all derivatives there, too.

## Main results

* `ComparisonTheorems.CobordismCategory.continuous_comp`
-/

open CategoryTheory CobordismProgram.Topological Filter HigherBord Set Topology
open Published2.ManifoldSpace

noncomputable section

namespace ComparisonTheorems.CobordismCategory

variable {d N : ℕ} {B : Type} [TopologicalSpace B] {θ : C(B, TopCat.infiniteGrassmannian d)}

section Comp

variable {x y z : Obj θ} {f : x ⟶ y} {g : y ⟶ z} {ε : ℝ}

/-- A composite whose first part takes no time is its second part. -/
theorem mk_comp_of_time_eq_left (h : x.time = y.time) : Arrow.mk (f ≫ g) = Arrow.mk g := by
  change Hom x y at f
  cases f with
  | id => exact congrArg Arrow.mk (Category.id_comp g)
  | cobordism f => exact absurd h f.time_lt.ne

/-- A composite whose second part takes no time is its first part. -/
theorem mk_comp_of_time_eq_right (h : y.time = z.time) : Arrow.mk (f ≫ g) = Arrow.mk f := by
  change Hom y z at g
  cases g with
  | id => exact congrArg Arrow.mk (Category.comp_id f)
  | cobordism g => exact absurd h g.time_lt.ne

/-- Before the middle wall a composite is its first part. -/
theorem mem_image_comp_left {p : ℕ →₀ ℝ} (hp : p 0 ≤ y.time) :
    p ∈ Prod.fst '' Hom.graph (f ≫ g) ↔ p ∈ Prod.fst '' Hom.graph f := by
  rw [Hom.graph_comp, image_union]
  refine or_iff_left_of_imp ?_
  rintro ⟨q, hq, rfl⟩
  exact ⟨q, ((Hom.graph_target f).ge ((Hom.graph_source g).le
    ⟨hq, le_antisymm hp (Hom.time_mem g hq).1⟩)).1, rfl⟩

/-- After the middle wall a composite is its second part. -/
theorem mem_image_comp_right {p : ℕ →₀ ℝ} (hp : y.time ≤ p 0) :
    p ∈ Prod.fst '' Hom.graph (f ≫ g) ↔ p ∈ Prod.fst '' Hom.graph g := by
  rw [Hom.graph_comp, image_union]
  refine or_iff_right_of_imp ?_
  rintro ⟨q, hq, rfl⟩
  exact ⟨q, ((Hom.graph_source g).ge ((Hom.graph_target f).le
    ⟨hq, le_antisymm (Hom.time_mem f hq).2 hp⟩)).1, rfl⟩

/-- Before the middle wall the prolongation of a composite is that of its first part. -/
theorem mem_prolongation_comp_left {e : EuclideanSpace ℝ (Fin (N + 1))} (he : e 0 ≤ y.time) :
    e ∈ prolongation N (Arrow.mk (f ≫ g)) ↔ e ∈ prolongation N (Arrow.mk f) := by
  have h : e 0 ≤ z.time := he.trans (Hom.time_le g)
  change atTime (max x.time (min z.time (e 0))) _ ∈ Prod.fst '' Hom.graph (f ≫ g) ↔
    atTime (max x.time (min y.time (e 0))) _ ∈ Prod.fst '' Hom.graph f
  rw [min_eq_right h, min_eq_right he, mem_image_comp_left]
  rw [atTime_zero]
  exact max_le (Hom.time_le f) he

/-- After the middle wall the prolongation of a composite is that of its second part. -/
theorem mem_prolongation_comp_right {e : EuclideanSpace ℝ (Fin (N + 1))} (he : y.time ≤ e 0) :
    e ∈ prolongation N (Arrow.mk (f ≫ g)) ↔ e ∈ prolongation N (Arrow.mk g) := by
  have h : y.time ≤ min z.time (e 0) := le_min (Hom.time_le g) he
  change atTime (max x.time (min z.time (e 0))) _ ∈ Prod.fst '' Hom.graph (f ≫ g) ↔
    atTime (max y.time (min z.time (e 0))) _ ∈ Prod.fst '' Hom.graph g
  rw [max_eq_right h, max_eq_right ((Hom.time_le f).trans h), mem_image_comp_right]
  rwa [atTime_zero]

/-- The collars of a composite. -/
theorem hasCollars_comp (hf : HasCollars x.time y.time ε (Prod.fst '' Hom.graph f))
    (hg : HasCollars y.time z.time ε (Prod.fst '' Hom.graph g)) (hx : x.time + ε ≤ y.time)
    (hz : y.time ≤ z.time - ε) :
    HasCollars x.time z.time ε (Prod.fst '' Hom.graph (f ≫ g)) := by
  refine fun v ↦ ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [mem_image_comp_left (by rw [atTime_zero]; exact ht.2.le.trans hx),
      mem_image_comp_left (by rw [atTime_zero]; exact Hom.time_le f)]
    exact (hf v).1 t ht
  · rw [mem_image_comp_right (by rw [atTime_zero]; exact hz.trans ht.1.le),
      mem_image_comp_right (by rw [atTime_zero]; exact Hom.time_le g)]
    exact (hg v).2 t ht

/-- Near the middle wall the prolongation of a composite is a product. -/
theorem mem_prolongation_comp_iff (hε : 0 < ε)
    (hf : HasCollars x.time y.time ε (Prod.fst '' Hom.graph f))
    (hg : HasCollars y.time z.time ε (Prod.fst '' Hom.graph g))
    {e : EuclideanSpace ℝ (Fin (N + 1))} (he : e 0 ∈ Ioo (y.time - ε) (y.time + ε)) :
    e ∈ prolongation N (Arrow.mk (f ≫ g)) ↔
      atTime y.time (TopCat.finiteCoordinates N (forgetTime N e)) ∈
        Prod.fst '' Hom.graph (f ≫ g) := by
  rcases le_total (e 0) y.time with h | h
  · rw [mem_prolongation_comp_left h, mem_image_comp_left (atTime_zero _ _).le]
    exact mem_prolongation_iff_right hf hε he.1
  · rw [mem_prolongation_comp_right h, mem_image_comp_right (atTime_zero _ _).ge]
    exact mem_prolongation_iff_left hg hε he.2

end Comp

variable {P : Type*} [TopologicalSpace P] {x y z : P → Obj θ} {f : ∀ s, x s ⟶ y s}
  {g : ∀ s, y s ⟶ z s}

/-- The composites of morphisms that vary continuously with a parameter in a compact space. -/
theorem continuous_comp_of_compactSpace [CompactSpace P]
    (hf : Continuous[_, arrowTopology θ] fun s ↦ Arrow.mk (f s))
    (hg : Continuous[_, arrowTopology θ] fun s ↦ Arrow.mk (g s)) :
    Continuous[_, arrowTopology θ] fun s ↦ Arrow.mk (f s ≫ g s) := by
  let _ := arrowTopology θ
  refine continuous_iff_continuousAt.2 fun s₀ ↦ ?_
  have hx : Continuous fun s ↦ (x s).time := continuous_time_left.comp hf
  have hy : Continuous fun s ↦ (y s).time := continuous_time_right.comp hf
  have hz : Continuous fun s ↦ (z s).time := continuous_time_right.comp hg
  rcases (Hom.time_le (f s₀)).eq_or_lt with h₁ | h₁
  · refine hg.continuousAt.congr ?_
    filter_upwards [(isOpen_identities.preimage hf).mem_nhds h₁] with s hs
    exact (mk_comp_of_time_eq_left hs).symm
  rcases (Hom.time_le (g s₀)).eq_or_lt with h₂ | h₂
  · refine hf.continuousAt.congr ?_
    filter_upwards [(isOpen_identities.preimage hg).mem_nhds h₂] with s hs
    exact (mk_comp_of_time_eq_right hs).symm
  obtain ⟨N₁, hN₁⟩ := exists_forall_mem_range hf
  obtain ⟨N₂, hN₂⟩ := exists_forall_mem_range hg
  obtain ⟨N₃, hN₃⟩ := exists_isSubmanifold_prolongation (f := Arrow.mk (f s₀)) h₁
  obtain ⟨N₄, hN₄⟩ := exists_isSubmanifold_prolongation (f := Arrow.mk (g s₀)) h₂
  obtain ⟨N₅, hN₅⟩ := exists_isSubmanifold_prolongation (f := Arrow.mk (f s₀ ≫ g s₀)) (h₁.trans h₂)
  obtain ⟨ε₁, hε₁, hc₁⟩ := exists_forall_hasCollars hf
  obtain ⟨ε₂, hε₂, hc₂⟩ := exists_forall_hasCollars hg
  let N := N₁ + N₂ + N₃ + N₄ + N₅ + d
  have hle {K : ℕ} (hK : K ≤ N) {p : ℕ →₀ ℝ}
      (h : p ∈ LinearMap.range (TopCat.finiteCoordinates (K + 1))) :
      p ∈ LinearMap.range (TopCat.finiteCoordinates (N + 1)) :=
    mem_range_finiteCoordinates_iff.2 fun i hi ↦ mem_range_finiteCoordinates_iff.1 h i (by omega)
  have hfN (s : P) (p) (hp : p ∈ Hom.graph (f s)) := hle (by omega) (hN₁ s p hp)
  have hgN (s : P) (p) (hp : p ∈ Hom.graph (g s)) := hle (by omega) (hN₂ s p hp)
  obtain ⟨ε, hε, hε'⟩ := exists_between
    (lt_min (lt_min hε₁ hε₂) (lt_min (sub_pos.2 h₁) (sub_pos.2 h₂)))
  rw [lt_min_iff, lt_min_iff, lt_min_iff, lt_sub_iff_add_lt', lt_sub_comm] at hε'
  have hc : ∀ᶠ s in 𝓝 s₀, HasCollars (x s).time (y s).time ε (Prod.fst '' Hom.graph (f s)) ∧
      HasCollars (y s).time (z s).time ε (Prod.fst '' Hom.graph (g s)) ∧
        (x s).time + ε ≤ (y s).time ∧ (y s).time ≤ (z s).time - ε := by
    filter_upwards [(hx.add continuous_const).continuousAt.eventually_lt hy.continuousAt hε'.2.1,
      hy.continuousAt.eventually_lt (hz.sub continuous_const).continuousAt hε'.2.2] with s h₃ h₄
    exact ⟨(hc₁ s ((lt_add_of_pos_right _ hε).trans h₃)).anti hε'.1.1.le,
      (hc₂ s (h₄.trans (sub_lt_self _ hε))).anti hε'.1.2.le, h₃.le, h₄.le⟩
  have hd : d ≤ N + 1 := by omega
  have hfp {e : EuclideanSpace ℝ (Fin (N + 1))} (he : e 0 ∈ Ioo (x s₀).time (y s₀).time) :=
    tendstoAt_prolongation (φ := fun s ↦ Arrow.mk (f s)) hd hf.continuousAt (.of_forall hfN)
      (hfN s₀) (hN₃ N (by omega)) he
  have hgp {e : EuclideanSpace ℝ (Fin (N + 1))} (he : e 0 ∈ Ioo (y s₀).time (z s₀).time) :=
    tendstoAt_prolongation (φ := fun s ↦ Arrow.mk (g s)) hd hg.continuousAt (.of_forall hgN)
      (hgN s₀) (hN₄ N (by omega)) he
  obtain ⟨R₁, hR₁⟩ := exists_eventually_mem_closedBall (f := Arrow.mk (f s₀)) hd h₁ (hfN s₀)
  obtain ⟨R₂, hR₂⟩ := exists_eventually_mem_closedBall (f := Arrow.mk (g s₀)) hd h₂ (hgN s₀)
  refine continuousAt_arrow (R := max R₁ R₂) hd (h₁.trans h₂) (hx.prodMk hz).continuousAt hε ?_ ?_
    (hN₅ N (by omega)) ?_ ?_
  · filter_upwards [hf.continuousAt.eventually hR₁, hg.continuousAt.eventually hR₂]
      with s h₃ h₄ p hp
    rcases (Hom.graph_comp (f s) (g s)).le hp with hp | hp
    · exact image_mono (Metric.closedBall_subset_closedBall (le_max_left _ _)) (h₃ (hfN s) p hp)
    · exact image_mono (Metric.closedBall_subset_closedBall (le_max_right _ _)) (h₄ (hgN s) p hp)
  · exact hc.mono fun s h ↦ hasCollars_comp h.1 h.2.1 h.2.2.1 h.2.2.2
  · have h₀ (e : EuclideanSpace ℝ (Fin (N + 1))) :
        Tendsto (fun q : P × EuclideanSpace ℝ (Fin (N + 1)) ↦ q.2 0) (𝓝 s₀ ×ˢ 𝓝 e) (𝓝 (e 0)) :=
      ((PiLp.continuous_apply 2 _ 0).tendsto e).comp tendsto_snd
    have hy' (e : EuclideanSpace ℝ (Fin (N + 1))) := (hy.tendsto s₀).comp (tendsto_fst (g := 𝓝 e))
    have hl {e : EuclideanSpace ℝ (Fin (N + 1))} (he : e 0 ∈ Ioo (x s₀).time (y s₀).time) :
        TendstoAt (𝓝 s₀) (fun s ↦ prolongation N (Arrow.mk (f s ≫ g s)))
          (prolongation N (Arrow.mk (f s₀ ≫ g s₀))) e := by
      have h := ((h₀ e).eventually_lt (hy' e) he.2).mono fun q hq ↦
        mem_prolongation_comp_left (f := f q.1) (g := g q.1) hq.le
      exact tendstoAt_congr (hfp he) h
        ((eventually_of_eventually_prod h).mono fun e' he' ↦ he'.symm)
    intro e he
    rcases lt_trichotomy (e 0) (y s₀).time with h | h | h
    · exact hl ⟨he.1, h⟩
    · let v : EuclideanSpace ℝ (Fin (N + 1)) := EuclideanSpace.single 0 (-(ε / 2))
      have hv (e' : EuclideanSpace ℝ (Fin (N + 1))) : (e' + v) 0 = e' 0 - ε / 2 := by
        simp [v, sub_eq_add_neg]
      have h' : ∀ᶠ q : P × EuclideanSpace ℝ (Fin (N + 1)) in 𝓝 s₀ ×ˢ 𝓝 e,
          q.2 ∈ prolongation N (Arrow.mk (f q.1 ≫ g q.1)) ↔
            q.2 + v ∈ prolongation N (Arrow.mk (f q.1 ≫ g q.1)) := by
        filter_upwards [((h₀ e).sub (hy' e)).eventually (Ioo_mem_nhds (a := -(ε / 2)) (b := ε / 2)
          (by linarith) (by linarith)), tendsto_fst.eventually hc] with q hq hq'
        have h₃ : -(ε / 2) < q.2 0 - (y q.1).time := hq.1
        have h₄ : q.2 0 - (y q.1).time < ε / 2 := hq.2
        rw [mem_prolongation_comp_iff hε hq'.1 hq'.2.1 ⟨by linarith, by linarith⟩,
          mem_prolongation_comp_iff hε hq'.1 hq'.2.1 ⟨by linarith [hv q.2], by linarith [hv q.2]⟩,
          forgetTime_add_single]
      exact tendstoAt_of_translate (hl ⟨by linarith [hv e], by linarith [hv e]⟩) h'
        (eventually_of_eventually_prod h')
    · have h := ((hy' e).eventually_lt (h₀ e) h).mono fun q hq ↦
        mem_prolongation_comp_right (f := f q.1) (g := g q.1) hq.le
      exact tendstoAt_congr (hgp ⟨‹_›, he.2⟩) h
        ((eventually_of_eventually_prod h).mono fun e' he' ↦ he'.symm)
  · intro C hC
    refine (congrArg IsClosed (Set.ext fun q ↦ ?_)).mp
      ((isClosed_graph (N := N + 1) hC hf).union (isClosed_graph hC hg))
    change (∃ y ∈ C, _ ∈ Hom.graph (f q.2)) ∨ (∃ y ∈ C, _ ∈ Hom.graph (g q.2)) ↔
      ∃ y ∈ C, _ ∈ Hom.graph (f q.2 ≫ g q.2)
    simp only [Hom.graph_comp, mem_union, and_or_left, exists_or]

/-- **Composition in the cobordism category is continuous**: the composites of morphisms that vary
continuously with a parameter in a compactly generated space do so as well. -/
theorem continuous_comp [CompactlyCoherentSpace P]
    (hf : Continuous[_, arrowTopology θ] fun s ↦ Arrow.mk (f s))
    (hg : Continuous[_, arrowTopology θ] fun s ↦ Arrow.mk (g s)) :
    Continuous[_, arrowTopology θ] fun s ↦ Arrow.mk (f s ≫ g s) := by
  let _ := arrowTopology θ
  refine CompactlyCoherentSpace.isCoherentWith.continuous_iff.2 fun K hK ↦
    continuousOn_iff_continuous_domRestrict.2 ?_
  have := isCompact_iff_compactSpace.1 hK
  exact continuous_comp_of_compactSpace (f := fun s : K ↦ f s) (hf.comp continuous_subtype_val)
    (hg.comp continuous_subtype_val)

end ComparisonTheorems.CobordismCategory
