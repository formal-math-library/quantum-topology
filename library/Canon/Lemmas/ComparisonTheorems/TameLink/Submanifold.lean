/-
One-dimensional closed submanifolds made of simplices of a triangulation.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDimension
import Canon.Lemmas.TopManifold.Closed
import Canon.Lemmas.Triangulation.EdgePoint

/-!
# Closed 1-manifolds made of simplices

A union of simplices of a triangulation is a closed 1-manifold exactly when it is a union of edges,
two of them at each of their vertices.  The part of such a union near a vertex is a path through the
vertex; and in a closed 1-manifold, by invariance of domain, there is no triangle, no vertex without
an edge, no end of a single edge and no branching.

## Main definitions

* `ComparisonTheorems.TameLink.bentPath`: the path along two edges with a common vertex.

## Main results

* `ComparisonTheorems.TameLink.isClosedManifold_iUnion_edges`,
  `ComparisonTheorems.TameLink.exists_edges_of_isClosedManifold`: for faces of the standard simplex.
* `ComparisonTheorems.TameLink.isClosedManifold_one_iff`: for simplices of a triangulation.
-/

open Set AbstractSimplicialComplex TopManifold

namespace ComparisonTheorems.TameLink

section Line

variable {A : Type*} [TopologicalSpace A]

/-- Invariance of domain in a closed 1-manifold. -/
theorem isOpen_image_of_injOn_real (hA : IsClosedManifold 1 A) {U : Set ℝ} (hU : IsOpen U)
    {f : ℝ → A} (hf : ContinuousOn f U) (hinj : InjOn f U) : IsOpen (f '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨Φ, hΦ⟩ := hA.exists_chart (f t)
  have hV : IsOpen (U ∩ f ⁻¹' Φ.source) := hf.isOpen_inter_preimage hU Φ.open_source
  have himg : IsOpen ((Φ ∘ f) '' (U ∩ f ⁻¹' Φ.source)) :=
    Brouwer.isOpen_image_of_injOn_of_finrank_eq (by simp) hV
      (Φ.continuousOn.comp (hf.mono inter_subset_left) fun _ h => h.2)
      (Φ.injOn.comp (hinj.mono inter_subset_left) fun _ h => h.2)
  refine Filter.mem_of_superset
    ((Φ.isOpen_inter_preimage himg).mem_nhds ⟨hΦ, mem_image_of_mem _ ⟨ht, hΦ⟩⟩) ?_
  rintro y ⟨hy, s, ⟨hs, hs'⟩, hsy⟩
  exact ⟨s, hs, Φ.injOn hs' hy hsy⟩

/-- An injective continuous function on an open part of a closed 1-manifold is open. -/
theorem isOpen_image_of_injOn_to_real (hA : IsClosedManifold 1 A) {V : Set A} (hV : IsOpen V)
    {g : A → ℝ} (hg : ContinuousOn g V) (hinj : InjOn g V) : IsOpen (g '' V) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨Φ, hΦ⟩ := hA.exists_chart x
  have himg : IsOpen ((g ∘ Φ.symm) '' (Φ.target ∩ Φ.symm ⁻¹' V)) :=
    Brouwer.isOpen_image_of_injOn_of_finrank_eq (by simp) (Φ.isOpen_inter_preimage_symm hV)
      (hg.comp (Φ.continuousOn_symm.mono inter_subset_left) fun _ h => h.2)
      (hinj.comp (Φ.symm.injOn.mono inter_subset_left) fun _ h => h.2)
  refine Filter.mem_of_superset (himg.mem_nhds ⟨Φ x, ⟨Φ.map_source hΦ, ?_⟩, ?_⟩) ?_
  · rwa [mem_preimage, Φ.left_inv hΦ]
  · rw [Function.comp_apply, Φ.left_inv hΦ]
  · rintro _ ⟨t, ht, rfl⟩
    exact ⟨_, ht.2, rfl⟩

/-- A closed 1-manifold has no isolated point. -/
theorem not_isOpen_singleton_of_isClosedManifold (hA : IsClosedManifold 1 A) (x : A) :
    ¬ IsOpen {x} := fun h => by
  obtain ⟨Φ, hΦ⟩ := hA.exists_chart x
  have := Φ.isOpen_image_of_subset_source h (singleton_subset_iff.2 hΦ)
  rw [image_singleton] at this
  exact not_isOpen_singleton _ this

/-- A closed 1-manifold contains no open piece of a plane. -/
theorem not_injOn_plane (hA : IsClosedManifold 1 A) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hne : U.Nonempty) {f : ℝ × ℝ → A} (hf : ContinuousOn f U) : ¬ InjOn f U := fun hinj => by
  obtain ⟨p, hp⟩ := hne
  obtain ⟨Φ, hΦ⟩ := hA.exists_chart (f p)
  have := Brouwer.finrank_le_of_continuousOn_injOn
    (hf.isOpen_inter_preimage hU Φ.open_source) ⟨p, hp, hΦ⟩
    (Φ.continuousOn.comp (hf.mono inter_subset_left) fun _ h => h.2)
    (Φ.injOn.comp (hinj.mono inter_subset_left) fun _ h => h.2)
  simp at this

end Line

section Edges

variable {n : ℕ} {v a b : Fin n} {t : ℝ}

/-- The path of the standard simplex from the vertex `b` through `v`, reached at the time `0`, to
the vertex `a`. -/
def bentPath (v a b : Fin n) (t : ℝ) : Fin n → ℝ :=
  edgePoint v a (max t 0) + edgePoint v b (max (-t) 0) - Pi.single v 1

/-- The bent path is continuous. -/
theorem continuous_bentPath (v a b : Fin n) : Continuous (bentPath v a b) := by
  unfold bentPath edgePoint
  fun_prop

/-- At positive times the bent path runs along the edge from `v` to `a`. -/
theorem bentPath_of_nonneg (ht : 0 ≤ t) : bentPath v a b t = edgePoint v a t := by
  simp [bentPath, edgePoint, ht]

/-- At negative times the bent path runs along the edge from `v` to `b`. -/
theorem bentPath_of_nonpos (ht : t ≤ 0) : bentPath v a b t = edgePoint v b (-t) := by
  simp [bentPath, edgePoint, ht]

/-- The time is read off from two coordinates. -/
theorem bentPath_sub (hav : a ≠ v) (hbv : b ≠ v) (hab : a ≠ b) :
    bentPath v a b t a - bentPath v a b t b = t := by
  rcases le_total 0 t with ht | ht
  · simp [bentPath_of_nonneg ht, edgePoint, hav, hbv, hab.symm]
  · simp [bentPath_of_nonpos ht, edgePoint, hav, hbv, hab]

/-- The path runs along two edges. -/
theorem bentPath_mem (ht : t ∈ Icc (-1 : ℝ) 1) :
    bentPath v a b t ∈ closedFace {v, a} ∪ closedFace {v, b} := by
  rcases le_total 0 t with h | h
  · exact Or.inl (bentPath_of_nonneg h ▸ edgePoint_mem_closedFace v a ⟨h, ht.2⟩)
  · exact Or.inr (bentPath_of_nonpos h ▸
      edgePoint_mem_closedFace v b ⟨neg_nonneg.2 h, neg_le.1 ht.1⟩)

/-- An edge with an end `v` has another end. -/
theorem exists_eq_pair {e : Finset (Fin n)} (he : e.card = 2) (hv : v ∈ e) :
    ∃ a ≠ v, e = {v, a} := by
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 he
  rcases Finset.mem_insert.1 hv with rfl | hv
  · exact ⟨y, hxy.symm, rfl⟩
  · obtain rfl := Finset.mem_singleton.1 hv
    exact ⟨x, hxy, Finset.pair_comm _ _⟩

/-- Edges of the standard simplex, two of them at each of their vertices, form a closed
1-manifold. -/
theorem isClosedManifold_iUnion_edges {P : Finset (Finset (Fin n))} (hcard : ∀ e ∈ P, e.card = 2)
    (hdeg : ∀ e ∈ P, ∀ v ∈ e, {e' ∈ P | v ∈ e'}.card = 2) :
    IsClosedManifold 1 (⋃ e ∈ P, closedFace e : Set (Fin n → ℝ)) := by
  have : CompactSpace (⋃ e ∈ P, closedFace e : Set (Fin n → ℝ)) :=
    isCompact_iff_compactSpace.1 (P.isCompact_biUnion fun e _ => isCompact_closedFace e)
  refine isClosedManifold_of_compactSpace fun x => ?_
  obtain ⟨e, he, hx⟩ := mem_iUnion₂.1 x.2
  obtain ⟨v, hv⟩ : ∃ v, 0 < x.1 v := by
    by_contra! h
    have := hx.1.2
    linarith [Finset.sum_nonpos fun v (_ : v ∈ Finset.univ) => h v]
  have hmem : ∀ {y : Fin n → ℝ} {s : Finset (Fin n)}, y ∈ closedFace s → 0 < y v → v ∈ s :=
    fun hy hpos => mem_of_mem_closedFace_of_ne_zero hy hpos.ne'
  obtain ⟨e₁, e₂, hne, h12⟩ := Finset.card_eq_two.1 (hdeg e he v (hmem hx hv))
  have h1 : e₁ ∈ P ∧ v ∈ e₁ := Finset.mem_filter.1 (h12 ▸ Finset.mem_insert_self _ _)
  have h2 : e₂ ∈ P ∧ v ∈ e₂ :=
    Finset.mem_filter.1 (h12 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  obtain ⟨a, hav, rfl⟩ := exists_eq_pair (hcard e₁ h1.1) h1.2
  obtain ⟨b, hbv, rfl⟩ := exists_eq_pair (hcard e₂ h2.1) h2.2
  have hab : a ≠ b := fun h => hne (h ▸ rfl)
  have hA (t : Icc (-1 : ℝ) 1) : bentPath v a b t ∈ ⋃ e ∈ P, closedFace e :=
    union_subset (subset_biUnion_of_mem (u := closedFace) h1.1)
      (subset_biUnion_of_mem (u := closedFace) h2.1) (bentPath_mem t.2)
  have hback : ∀ y ∈ ⋃ e ∈ P, closedFace e, 0 < y v →
      y a - y b ∈ Ioo (-1 : ℝ) 1 ∧ bentPath v a b (y a - y b) = y := fun y hy hyv => by
    obtain ⟨e', he', hy⟩ := mem_iUnion₂.1 hy
    have h := h12.subset (Finset.mem_filter.2 ⟨he', hmem hy hyv⟩)
    rcases Finset.mem_insert.1 h with rfl | h
    · obtain ⟨hy', h0, -⟩ := eq_edgePoint_of_mem_closedFace hav.symm hy
      have hb : y b = 0 := hy.2 b (by simp [hbv, hab.symm])
      have h1 : y v = 1 - y a := by
        conv_lhs => rw [hy']
        simp [edgePoint, hav.symm]
      rw [hb, sub_zero, bentPath_of_nonneg h0]
      exact ⟨⟨by linarith, by linarith⟩, hy'.symm⟩
    · obtain rfl := Finset.mem_singleton.1 h
      obtain ⟨hy', h0, -⟩ := eq_edgePoint_of_mem_closedFace hbv.symm hy
      have ha : y a = 0 := hy.2 a (by simp [hav, hab])
      have h1 : y v = 1 - y b := by
        conv_lhs => rw [hy']
        simp [edgePoint, hbv.symm]
      rw [ha, zero_sub, bentPath_of_nonpos (neg_nonpos.2 h0), neg_neg]
      exact ⟨⟨by linarith, by linarith⟩, hy'.symm⟩
  have hcoord (i : Fin n) : Continuous fun y : (⋃ e ∈ P, closedFace e : Set (Fin n → ℝ)) => y.1 i :=
    (continuous_apply i).comp continuous_subtype_val
  have hI : (-1 : ℝ) ≤ 1 := by norm_num
  let φ : OpenPartialHomeomorph (⋃ e ∈ P, closedFace e : Set (Fin n → ℝ)) ℝ :=
    { toFun y := y.1 a - y.1 b
      invFun t := ⟨_, hA (projIcc (-1) 1 hI t)⟩
      source := {y | 0 < y.1 v}
      target := Ioo (-1) 1
      map_source' y hy := (hback y y.2 hy).1
      map_target' t ht := by
        change 0 < bentPath v a b (projIcc (-1 : ℝ) 1 hI t) v
        rw [projIcc_of_mem hI (Ioo_subset_Icc_self ht)]
        rcases le_total 0 t with h | h
        · simpa [bentPath_of_nonneg h, edgePoint, hav.symm] using ht.2
        · simpa [bentPath_of_nonpos h, edgePoint, hbv.symm, neg_lt_iff_pos_add'] using ht.1
      left_inv' y hy := Subtype.ext <| by
        obtain ⟨h, hy'⟩ := hback y y.2 hy
        change bentPath v a b (projIcc (-1 : ℝ) 1 hI _) = y
        rw [projIcc_of_mem hI (Ioo_subset_Icc_self h), hy']
      right_inv' t ht := by
        change bentPath v a b (projIcc (-1 : ℝ) 1 hI t) a -
          bentPath v a b (projIcc (-1 : ℝ) 1 hI t) b = t
        rw [bentPath_sub hav hbv hab, projIcc_of_mem hI (Ioo_subset_Icc_self ht)]
      open_source := isOpen_lt continuous_const (hcoord v)
      open_target := isOpen_Ioo
      continuousOn_toFun := ((hcoord a).sub (hcoord b)).continuousOn
      continuousOn_invFun := (((continuous_bentPath v a b).comp
        (continuous_subtype_val.comp continuous_projIcc)).subtype_mk _).continuousOn }
  exact ⟨φ.transHomeomorph ((Homeomorph.funUnique (Fin 1) ℝ).symm.trans
    (EuclideanSpace.equiv (Fin 1) ℝ).symm.toHomeomorph), hv⟩

/-- A closed 1-manifold contains no triangle of the standard simplex. -/
theorem card_le_two_of_isClosedManifold {A : Set (Fin n → ℝ)} (hA : IsClosedManifold 1 A)
    {s : Finset (Fin n)} (hs : closedFace s ⊆ A) : s.card ≤ 2 := by
  by_contra! h
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.1 h
  let τ (t : ℝ) : ℝ := projIcc (0 : ℝ) 1 zero_le_one t
  have hτ (t : ℝ) : τ t ∈ Icc (0 : ℝ) 1 := (projIcc (0 : ℝ) 1 zero_le_one t).2
  have hτc : Continuous τ := continuous_subtype_val.comp continuous_projIcc
  let f (p : ℝ × ℝ) : Fin n → ℝ := (1 - τ p.2) • edgePoint a b (τ p.1) + τ p.2 • Pi.single c 1
  have hf (p : ℝ × ℝ) : f p ∈ A := hs (convex_closedFace s
    (closedFace_mono (by simp [Finset.insert_subset_iff, ha, hb])
      (edgePoint_mem_closedFace a b (hτ p.1)))
    (single_mem_closedFace hc) (sub_nonneg.2 (hτ p.2).2) (hτ p.2).1 (by ring))
  have hfc : Continuous f := by
    simp only [f, edgePoint]
    fun_prop
  refine not_injOn_plane hA (isOpen_Ioo.prod isOpen_Ioo) (U := Ioo 0 1 ×ˢ Ioo 0 1)
    ⟨(1 / 2, 1 / 2), by norm_num⟩ (f := fun p => ⟨f p, hf p⟩) (hfc.subtype_mk _).continuousOn ?_
  have hτ' : ∀ t ∈ Ioo (0 : ℝ) 1, τ t = t := fun t ht =>
    congrArg Subtype.val (projIcc_of_mem zero_le_one (Ioo_subset_Icc_self ht))
  rintro ⟨x, y⟩ ⟨hx, hy⟩ ⟨x', y'⟩ ⟨hx', hy'⟩ h
  have hcoord := congrFun (congrArg Subtype.val h)
  obtain rfl : y = y' := by
    simpa [f, edgePoint, hac.symm, hbc.symm, hτ' y hy, hτ' y' hy'] using hcoord c
  have h1 : (1 - y) * x = (1 - y) * x' := by
    simpa [f, edgePoint, hab.symm, hbc, hτ' y hy, hτ' x hx, hτ' x' hx'] using hcoord b
  rw [mul_left_cancel₀ (sub_pos.2 hy.2).ne' h1]

/-- The face of one vertex is this vertex. -/
theorem eq_single_of_mem_closedFace {x : Fin n → ℝ} (hx : x ∈ closedFace {v}) :
    x = Pi.single v 1 := by
  have h (i : Fin n) (hi : i ≠ v) : x i = 0 := hx.2 i (by simpa using hi)
  have h1 : x v = 1 := by rw [← hx.1.2, Fintype.sum_eq_single v h]
  ext i
  rcases eq_or_ne i v with rfl | hi
  · rw [h1, Pi.single_eq_same]
  · rw [h i hi, Pi.single_eq_of_ne hi]

/-- A union of faces of the standard simplex that is a closed 1-manifold consists of edges, two of
them at each of their vertices. -/
theorem exists_edges_of_isClosedManifold {S : Set (Finset (Fin n))}
    (hA : IsClosedManifold 1 (⋃ s ∈ S, closedFace s : Set (Fin n → ℝ))) :
    ∃ P : Finset (Finset (Fin n)), (∀ e ∈ P, e ∈ S ∧ e.card = 2) ∧
      (∀ e ∈ P, ∀ v ∈ e, {e' ∈ P | v ∈ e'}.card = 2) ∧
      ⋃ e ∈ P, closedFace e = ⋃ s ∈ S, closedFace s := by
  classical
  set A : Set (Fin n → ℝ) := ⋃ s ∈ S, closedFace s
  have hS : ∀ s ∈ S, closedFace s ⊆ A := fun s hs => subset_biUnion_of_mem hs
  have h2 : ∀ s ∈ S, s.card ≤ 2 := fun s hs => card_le_two_of_isClosedManifold hA (hS s hs)
  have hcoord (i : Fin n) : Continuous fun y : A => y.1 i :=
    (continuous_apply i).comp continuous_subtype_val
  -- a vertex with a nearby point has an edge
  have hedge : ∀ s ∈ S, ∀ v ∈ s, s ≠ {v} → s.card = 2 := fun s hs v hv hne => by
    have h1 : s.card ≠ 1 := fun h => hne (by
      obtain ⟨w, rfl⟩ := Finset.card_eq_one.1 h
      rw [Finset.mem_singleton.1 hv])
    have := h2 s hs
    have := Finset.card_pos.2 ⟨v, hv⟩
    omega
  let P : Finset (Finset (Fin n)) := {e | e ∈ S ∧ e.card = 2}
  have hP {e : Finset (Fin n)} : e ∈ P ↔ e ∈ S ∧ e.card = 2 := by simp [P]
  refine ⟨P, fun e => hP.1, fun e he v hv => ?_, subset_antisymm ?_ ?_⟩
  · have hpos : 0 < {e' ∈ P | v ∈ e'}.card := Finset.card_pos.2 ⟨e, Finset.mem_filter.2 ⟨he, hv⟩⟩
    have hmem : ∀ e ∈ {e' ∈ P | v ∈ e'}, ∃ a ≠ v, e = {v, a} ∧ {v, a} ∈ S := fun e he => by
      obtain ⟨heS, he2⟩ := hP.1 (Finset.mem_filter.1 he).1
      obtain ⟨a, hav, rfl⟩ := exists_eq_pair he2 (Finset.mem_filter.1 he).2
      exact ⟨a, hav, rfl, heS⟩
    -- a single edge would end at its vertex
    have h1 : {e' ∈ P | v ∈ e'}.card ≠ 1 := fun h => by
      obtain ⟨e₁, he₁⟩ := Finset.card_eq_one.1 h
      obtain ⟨a, hav, rfl, haS⟩ := hmem e₁ (he₁ ▸ Finset.mem_singleton_self _)
      have hV : ∀ y : A, 0 < y.1 v → y.1 = edgePoint v a (y.1 a) ∧ 0 ≤ y.1 a := fun y hy => by
        obtain ⟨s, hs, hys⟩ := mem_iUnion₂.1 y.2
        have hvs : v ∈ s := mem_of_mem_closedFace_of_ne_zero hys hy.ne'
        have hys' : y.1 ∈ closedFace {v, a} := by
          by_cases hsv : s = {v}
          · exact closedFace_mono (by simp) (hsv ▸ hys)
          · have hs' : s ∈ {e' ∈ P | v ∈ e'} :=
              Finset.mem_filter.2 ⟨hP.2 ⟨hs, hedge s hs v hvs hsv⟩, hvs⟩
            rw [he₁] at hs'
            exact Finset.mem_singleton.1 hs' ▸ hys
        exact (eq_edgePoint_of_mem_closedFace hav.symm hys').imp_right And.left
      have hopen := isOpen_image_of_injOn_to_real hA (isOpen_lt continuous_const (hcoord v))
        (hcoord a).continuousOn fun y hy y' hy' h => Subtype.ext <| by
          rw [(hV y hy).1, (hV y' hy').1, h]
      have h0 : (0 : ℝ) ∈ (fun y : A => y.1 a) '' {y | 0 < y.1 v} :=
        ⟨⟨Pi.single v 1, hS _ haS (single_mem_closedFace (by simp))⟩, by simp, by simp [hav]⟩
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen 0 h0
      obtain ⟨y, hy, hyε⟩ := hball (show -(ε / 2) ∈ Metric.ball 0 ε by
        rw [Real.ball_eq_Ioo]
        constructor <;> linarith)
      have := (hV y hy).2
      linarith
    -- a third edge would not meet the path along two others
    have h3 : ¬ 2 < {e' ∈ P | v ∈ e'}.card := fun h => by
      obtain ⟨e₁, he₁, e₂, he₂, e₃, he₃, h12, h13, h23⟩ := Finset.two_lt_card.1 h
      obtain ⟨a, hav, rfl, haS⟩ := hmem e₁ he₁
      obtain ⟨b, hbv, rfl, hbS⟩ := hmem e₂ he₂
      obtain ⟨c, hcv, rfl, hcS⟩ := hmem e₃ he₃
      have hab : a ≠ b := fun h => h12 (h ▸ rfl)
      have hac : a ≠ c := fun h => h13 (h ▸ rfl)
      have hbc : b ≠ c := fun h => h23 (h ▸ rfl)
      have hI : (-1 : ℝ) ≤ 1 := by norm_num
      have hbent (t : Icc (-1 : ℝ) 1) : bentPath v a b t ∈ A :=
        union_subset (hS _ haS) (hS _ hbS) (bentPath_mem t.2)
      have hopen := isOpen_image_of_injOn_real hA isOpen_Ioo (U := Ioo (-1) 1)
        (f := fun t => ⟨_, hbent (projIcc (-1) 1 hI t)⟩)
        (((continuous_bentPath v a b).comp
          (continuous_subtype_val.comp continuous_projIcc)).subtype_mk _).continuousOn
        fun t ht t' ht' h => by
          have h' := congrArg (fun y : A => y.1 a - y.1 b) h
          simp only [bentPath_sub hav hbv hab] at h'
          rwa [projIcc_of_mem hI (Ioo_subset_Icc_self ht),
            projIcc_of_mem hI (Ioo_subset_Icc_self ht')] at h'
      let q (t : ℝ) : A := ⟨edgePoint v c (projIcc 0 1 zero_le_one t), hS _ hcS
        (edgePoint_mem_closedFace v c (projIcc (0 : ℝ) 1 zero_le_one t).2)⟩
      have hq : Continuous q := by
        refine Continuous.subtype_mk ?_ _
        have : Continuous fun t => (projIcc (0 : ℝ) 1 zero_le_one t : ℝ) :=
          continuous_subtype_val.comp continuous_projIcc
        unfold edgePoint
        fun_prop
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hopen.preimage hq) 0 ⟨0, by norm_num, by
        refine Subtype.ext ?_
        simp [q, projIcc_of_mem hI (show (0 : ℝ) ∈ Icc (-1) 1 by norm_num), bentPath, edgePoint]⟩
      have hδ : 0 < min (ε / 2) 1 := lt_min (half_pos hε) one_pos
      obtain ⟨t, -, h⟩ := hball (show min (ε / 2) 1 ∈ Metric.ball 0 ε by
        rw [mem_ball_zero_iff, Real.norm_of_nonneg hδ.le]
        exact (min_le_left _ _).trans_lt (half_lt_self hε))
      have h' : (0 : ℝ) = min (ε / 2) 1 := by
        simpa [q, projIcc_of_mem zero_le_one (show min (ε / 2) 1 ∈ Icc (0 : ℝ) 1 from
          ⟨hδ.le, min_le_right _ _⟩), bentPath, edgePoint, hcv, hac.symm, hbc.symm] using
          congrArg (fun y : A => y.1 c) h
      exact hδ.ne h'
    omega
  · exact iUnion₂_subset fun e he => hS e (hP.1 he).1
  · intro x hx
    obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 hx
    obtain ⟨v, hv⟩ : s.Nonempty := Finset.nonempty_iff_ne_empty.2 fun h => by
      have := hxs.1.2
      simp [hxs.2 _ (h ▸ Finset.notMem_empty _)] at this
    by_cases hsv : s = {v}
    · subst hsv
      obtain rfl := eq_single_of_mem_closedFace hxs
      obtain ⟨y, hyv, hyx⟩ : ∃ y : A, 0 < y.1 v ∧ y.1 ≠ Pi.single v 1 := by
        by_contra! h
        refine not_isOpen_singleton_of_isClosedManifold hA ⟨_, hx⟩ ?_
        convert isOpen_lt continuous_const (hcoord v) using 1
        ext y
        refine ⟨fun h' => ?_, fun h' => Subtype.ext (h y h')⟩
        obtain rfl := mem_singleton_iff.1 h'
        simp
      obtain ⟨t, ht, hyt⟩ := mem_iUnion₂.1 y.2
      have hvt : v ∈ t := mem_of_mem_closedFace_of_ne_zero hyt hyv.ne'
      exact mem_biUnion (hP.2 ⟨ht, hedge t ht v hvt fun h =>
        hyx (eq_single_of_mem_closedFace (h ▸ hyt))⟩) (single_mem_closedFace hvt)
    · exact mem_biUnion (hP.2 ⟨hs, hedge s hs v hv hsv⟩) hxs

end Edges

variable {X : Type*} [TopologicalSpace X] (T : TriangulationB X)

/-- A union of simplices of a triangulation is homeomorphic to the union of the corresponding faces
of the standard simplex. -/
theorem nonempty_homeomorph_iUnion_simplex {S : Set (Finset (Fin T.numVertices))}
    (hS : S ⊆ T.faces) : Nonempty ((⋃ s ∈ S, closedFace s : Set (Fin T.numVertices → ℝ)) ≃ₜ
      (⋃ s ∈ S, T.simplex s : Set X)) := by
  let A : Set (Fin T.numVertices → ℝ) := ⋃ s ∈ S, closedFace s
  have hA : Subtype.val '' (Subtype.val ⁻¹' A : Set T.complex.stdRealization) = A := by
    rw [Subtype.image_preimage_coe]
    exact inter_eq_right.2 (biUnion_mono hS fun _ _ => subset_rfl)
  have hL : T.toHomeomorph '' (Subtype.val ⁻¹' A) = ⋃ s ∈ S, T.simplex s := by
    simp only [A, preimage_iUnion, image_iUnion]
    rfl
  exact ⟨((Homeomorph.setCongr hA).symm.trans
    (Topology.IsEmbedding.subtypeVal.homeomorphImage _).symm).trans
      ((T.toHomeomorph.image _).trans (Homeomorph.setCongr hL))⟩

/-- **Closed 1-manifolds in a triangulation.** A subset of a triangulated space is a union of
simplices and a closed 1-manifold exactly when it is a union of edges, two of them at each of their
vertices. -/
theorem isClosedManifold_one_iff {L : Set X} :
    (∃ S ⊆ T.faces, ⋃ s ∈ S, T.simplex s = L) ∧ IsClosedManifold 1 L ↔
      ∃ P : Finset (Finset (Fin T.numVertices)), (∀ e ∈ P, e ∈ T.faces ∧ e.card = 2) ∧
        (∀ e ∈ P, ∀ v ∈ e, {e' ∈ P | v ∈ e'}.card = 2) ∧ ⋃ e ∈ P, T.simplex e = L := by
  constructor
  · rintro ⟨⟨S, hS, rfl⟩, hL⟩
    obtain ⟨e⟩ := nonempty_homeomorph_iUnion_simplex T hS
    obtain ⟨P, hP, hdeg, hPS⟩ := exists_edges_of_isClosedManifold (hL.of_homeomorph e.symm)
    refine ⟨P, fun e he => ⟨hS (hP e he).1, (hP e he).2⟩, hdeg, ?_⟩
    have := congrArg (fun A => T.toHomeomorph '' (Subtype.val ⁻¹' A)) hPS
    simp only [preimage_iUnion, image_iUnion] at this
    exact this
  · rintro ⟨P, hP, hdeg, rfl⟩
    have hPS : (P : Set (Finset (Fin T.numVertices))) ⊆ T.faces := fun e he => (hP e he).1
    obtain ⟨e⟩ := nonempty_homeomorph_iUnion_simplex T hPS
    exact ⟨⟨P, hPS, rfl⟩,
      (isClosedManifold_iUnion_edges (fun e he => (hP e he).2) hdeg).of_homeomorph e⟩

end ComparisonTheorems.TameLink
