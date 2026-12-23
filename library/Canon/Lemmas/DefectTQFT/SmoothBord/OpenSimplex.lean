/-
The open simplices that are top in their stratum.
-/
import Canon.Lemmas.DefectTQFT.SmoothBord.OrientedCharts

/-!
# Open simplices in a triangulated manifold

In a stratified manifold that is triangulated by a labelled complex the open simplices that are top
in their stratum are open in it.

## Main results

* `SignedModel.image_mem_nhds_of_chart`: invariance of domain in a chart.
* `DefectTQFT.StratifiedComplex.IsLabelledTriangulation.eventually_support_eq`
-/

open Set Topology OrientedStratified

universe u v

/-- A sum over a finite set of numbers is one over its ordered elements. -/
theorem Finset.sum_orderEmbOfFin {V : Type*} [AddCommMonoid V] {k : ℕ} {s : Finset ℕ}
    (hs : s.card = k) (f : ℕ → V) : ∑ i, f (s.orderEmbOfFin hs i) = ∑ v ∈ s, f v :=
  (Finset.sum_map Finset.univ (s.orderEmbOfFin hs).toEmbedding f).symm.trans
    (congrArg (fun t => ∑ v ∈ t, f v) (Finset.map_orderEmbOfFin_univ s hs))

namespace SignedModel

variable {i j : ℕ} {C : Set (Fin j → ℝ)} {Z : Type*} [TopologicalSpace Z]
  {e : OpenPartialHomeomorph Z (SignedModel C)}

/-- Near a point an injective continuous map of an open set of `ℝ^i` is one to the chart. -/
theorem exists_injOn_chart {U : Set (Fin i → ℝ)} {γ : (Fin i → ℝ) → Z} {p : Fin i → ℝ}
    (hU : IsOpen U) (hc : ContinuousOn γ U) (hi : InjOn γ U) (hz : γ p ∈ e.source) :
    ∃ V ∈ 𝓝 (γ p), (∀ y ∈ V, y ∈ e.source ∧ (e y).1 = (e (γ p)).1) ∧ IsOpen (U ∩ γ ⁻¹' V) ∧
      ContinuousOn (fun v => ((e (γ v)).2 : Fin j → ℝ)) (U ∩ γ ⁻¹' V) ∧
        InjOn (fun v => ((e (γ v)).2 : Fin j → ℝ)) (U ∩ γ ⁻¹' V) := by
  obtain ⟨V, hVe, hV, hpV⟩ := eventually_nhds_iff.1 (eventually_fst_eq hz)
  exact ⟨V, hV.mem_nhds hpV, hVe, hc.isOpen_inter_preimage hU hV,
    continuous_subtype_val.comp_continuousOn (continuous_snd.comp_continuousOn
      (e.continuousOn.comp (hc.mono inter_subset_left) fun v hv => (hVe _ hv.2).1)),
    fun v hv w hw h => hi hv.1 hw.1 (e.injOn (hVe _ hv.2).1 (hVe _ hw.2).1
      (Prod.ext ((hVe _ hv.2).2.trans (hVe _ hw.2).2.symm) (Subtype.ext h)))⟩

variable {U : Set (Fin j → ℝ)} {γ : (Fin j → ℝ) → Z} {p : Fin j → ℝ}

/-- An injective continuous map of an open set of `ℝ^j` to a space with a chart in a subset of `ℝ^j`
covers a neighbourhood of its values. -/
theorem image_mem_nhds_of_chart (hU : IsOpen U) (hc : ContinuousOn γ U) (hi : InjOn γ U)
    (hp : p ∈ U) (hz : γ p ∈ e.source) : γ '' U ∈ 𝓝 (γ p) := by
  obtain ⟨V, hV, hVe, ho, hf, hfi⟩ := exists_injOn_chart hU hc hi hz
  have hpV : γ p ∈ V := mem_of_mem_nhds hV
  filter_upwards [hV, (continuous_subtype_val.comp continuous_snd).continuousAt.comp
    (e.continuousAt hz) ((Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl ho hf hfi).mem_nhds
      ⟨p, ⟨hp, hpV⟩, rfl⟩)] with y hy ⟨v, hv, hvy⟩
  exact ⟨v, hv.1, e.injOn (hVe _ hv.2).1 (hVe _ hy).1
    (Prod.ext ((hVe _ hv.2).2.trans (hVe _ hy).2.symm) (Subtype.ext hvy))⟩

/-- Its values are interior points of the chart. -/
theorem mem_interior_of_chart (hU : IsOpen U) (hc : ContinuousOn γ U) (hi : InjOn γ U)
    (hp : p ∈ U) (hz : γ p ∈ e.source) : ((e (γ p)).2 : Fin j → ℝ) ∈ interior C := by
  obtain ⟨V, hV, -, ho, hf, hfi⟩ := exists_injOn_chart hU hc hi hz
  exact interior_maximal (image_subset_iff.2 fun v _ => (e (γ v)).2.2)
    (Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl ho hf hfi)
    ⟨p, ⟨hp, show γ p ∈ V from mem_of_mem_nhds hV⟩, rfl⟩

end SignedModel

namespace DefectTQFT.StratifiedComplex

variable {n c j : ℕ} {L : Fin (n + 1) → Type v} {K : StratifiedComplex L c}

/-- The coordinates identify the inside of a simplex with an open set of `ℝ^j`. -/
theorem exists_simplexPoint {s : Finset ℕ} (hs : s.card = j + 1) (hsK : s ∈ K.faces) :
    ∃ (U : Set (Fin j → ℝ)) (γ : (Fin j → ℝ) → K.Space), IsOpen U ∧ ContinuousOn γ U ∧
      (∀ p ∈ U, K.support (γ p).1 = s ∧ simplexCoords hs (γ p).1 = p) ∧
        ∀ x : K.Space, K.support x.1 = s → simplexCoords hs x.1 ∈ U := by
  let q (p : Fin j → ℝ) : Fin (j + 1) → ℝ := Fin.cons (1 - ∑ i, p i) p
  let w (p : Fin j → ℝ) (v : ℕ) : ℝ := ∑ i, if s.orderEmbOfFin hs i = v then q p i else 0
  have hq : Continuous q := continuous_pi (Fin.cases
    (continuous_const.sub (continuous_finsetSum _ fun i _ => continuous_apply i)) continuous_apply)
  have hw : Continuous w := continuous_pi fun v => continuous_finsetSum _ fun i _ => by
    split_ifs
    exacts [(continuous_apply i).comp hq, continuous_const]
  have hwq (p) (i) : w p (s.orderEmbOfFin hs i) = q p i :=
    (Finset.sum_eq_single i (fun b _ hb => if_neg fun h => hb ((s.orderEmbOfFin hs).injective h))
      (by simp)).trans (if_pos rfl)
  have hw0 (p) {v : ℕ} (hv : v ∉ s) : w p v = 0 := Finset.sum_eq_zero fun i _ =>
    if_neg fun h : s.orderEmbOfFin hs i = v => hv (h ▸ Finset.orderEmbOfFin_mem s hs i)
  have hγ : ∀ p ∈ {p | ∀ i, 0 < q p i}, ∃ x : K.Space, x.1 = w p ∧ K.support x.1 = s := by
    intro p hp
    have hpos : ∀ v ∈ s, 0 < w p v := fun v hv => by
      obtain ⟨i, rfl⟩ := (Finset.range_orderEmbOfFin s hs).ge hv
      exact (hp i).trans_eq (hwq p i).symm
    refine ⟨⟨w p, mem_points_of_mem_faces hsK (fun v => ?_) (fun v => hw0 p) ?_⟩, rfl, ?_⟩
    · by_cases h : v ∈ s
      exacts [(hpos v h).le, (hw0 p h).ge]
    · simp [← Finset.sum_orderEmbOfFin hs, hwq, q, Fin.sum_univ_succ]
    · ext v
      rw [mem_support]
      exact ⟨fun h => by_contra fun hv => h.2 (hw0 p hv), fun h =>
        ⟨subset_vertexFinset hsK h, (hpos v h).ne'⟩⟩
  have : Nonempty K.Space := ⟨(exists_support_eq hsK).choose⟩
  choose! γ hγw hγs using hγ
  refine ⟨{p | ∀ i, 0 < q p i}, γ, ?_, IsInducing.subtypeVal.continuousOn_iff.2
    (hw.continuousOn.congr hγw), fun p hp => ⟨hγs p hp, funext fun i => ?_⟩, fun x hx => ?_⟩
  · simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const ((continuous_apply i).comp hq)
  · exact (congrFun (hγw p hp) _).trans ((hwq p i.succ).trans (Fin.cons_succ _ _ _))
  · have hpos (i) : 0 < x.1 (s.orderEmbOfFin hs i) := (x.2.1 _).lt_of_ne
      ((ne_zero_iff_mem_support x _).2 (hx.symm ▸ Finset.orderEmbOfFin_mem s hs i)).symm
    refine Fin.cases ?_ fun i => hpos i.succ
    have h1 := sum_eq_one K x (subset_vertexFinset hsK) hx.le
    rw [← Finset.sum_orderEmbOfFin hs, Fin.sum_univ_succ] at h1
    exact (hpos 0).trans_eq (eq_sub_of_add_eq h1)

/-- Points inside simplices that are top in their stratum are interior points of all charts. -/
theorem IsPart.mem_interior {Z : Type*} [TopologicalSpace Z] {f : Z → K.Space}
    {C : Set (Fin j → ℝ)} {e : OpenPartialHomeomorph Z (SignedModel C)} {z : Z}
    (hf : K.IsPart (j + c) f) (hT : K.IsTop (K.support (f z).1)) (hz : z ∈ e.source) :
    ((e z).2 : Fin j → ℝ) ∈ interior C := by
  obtain ⟨U, w, hU, hw, hwU, hUs⟩ := exists_simplexPoint (hf.card_eq hT) (f z).2.2.2.1
  have hmem (p : U) : w p ∈ K.indexSet (j + c) := by
    obtain ⟨y, hy, hyj⟩ := hf.mem_indexSet z
    exact ⟨y, (congrArg K.label (hwU p p.2).1).trans hy, hyj⟩
  let V : Set (Fin j → ℝ) := {p | p ∈ U ∧ ∃ y, f y = w p}
  have hV : IsOpen V := by
    convert hU.isOpenMap_subtype_val _ (hf.isOpenEmbedding.isOpen_range.preimage
      ((continuousOn_iff_continuous_domRestrict.1 hw).subtype_mk hmem)) using 1
    ext p
    exact ⟨fun ⟨hp, y, hy⟩ => ⟨⟨p, hp⟩, ⟨y, Subtype.ext hy⟩, rfl⟩, fun ⟨q, ⟨y, hy⟩, hq⟩ =>
      hq ▸ ⟨q.2, y, congrArg Subtype.val hy⟩⟩
  have : Nonempty Z := ⟨z⟩
  choose! γ hγ using fun p (hp : p ∈ V) => hp.2
  have hzU := hUs (f z) rfl
  have hwz : w (simplexCoords (hf.card_eq hT) (f z).1) = f z :=
    eq_of_simplexCoords_eq _ (hwU _ hzU).1.le subset_rfl (f z).2.2.2.1 (hwU _ hzU).2
  have hzV : simplexCoords (hf.card_eq hT) (f z).1 ∈ V := ⟨hzU, z, hwz.symm⟩
  have hγz := hf.injective ((hγ _ hzV).trans hwz)
  rw [← hγz] at hz ⊢
  refine SignedModel.mem_interior_of_chart hV ((IsInducing.subtypeVal.comp
    hf.isOpenEmbedding.isInducing).continuousOn_iff.2 ((hw.mono fun p hp => hp.1).congr hγ))
    (fun p hp q hq h => ?_) hzV hz
  rw [← (hwU p hp.1).2, ← (hwU q hq.1).2, ← hγ p hp, ← hγ q hq, h]

/-- Inside a simplex that is top in its stratum the stratum lies in the simplex. -/
theorem IsLabelledTriangulation.eventually_support_eq {d : ℕ} {X : Type u} [TopologicalSpace X]
    {C : ∀ j, Set (Fin j → ℝ)} {S : Stratification C d X} {k : X → Σ i, L i} {h : K.Space ≃ₜ X}
    (hh : K.IsLabelledTriangulation S k h) {s : Finset ℕ} (hs : s.card = j + 1) (hT : K.IsTop s)
    {x : K.Space} (hx : K.support x.1 = s) :
    ∀ᶠ y in 𝓝 (h x), y ∈ S.stratum j → K.support (h.symm y).1 = s := by
  have hsK : s ∈ K.faces := hx ▸ x.2.2.2.1
  obtain ⟨U, w, hU, hw, hwU, hUs⟩ := exists_simplexPoint hs hsK
  have hγ : ∀ p ∈ U, ∃ z : S.stratum j, h.symm z = w p := fun p hp =>
    ⟨⟨h (w p), (hh.hasTopCoordinates hs hT (hwU p hp).1).1⟩, h.symm_apply_apply _⟩
  obtain ⟨hxj, c, -, hxc, -⟩ := hh.hasTopCoordinates hs hT hx
  have : Nonempty (S.stratum j) := ⟨⟨h x, hxj⟩⟩
  choose! γ hγ using hγ
  have hxU := hUs x hx
  have hγx : γ (simplexCoords hs x.1) = ⟨h x, hxj⟩ := Subtype.ext (h.symm.injective (by
    rw [hγ _ hxU, h.symm_apply_apply]
    exact eq_of_simplexCoords_eq hs (hwU _ hxU).1.le hx.le hsK (hwU _ hxU).2))
  have h1 := SignedModel.image_mem_nhds_of_chart (e := c) (γ := γ) hU
    ((h.symm.isInducing.comp IsInducing.subtypeVal).continuousOn_iff.2 (hw.congr hγ))
    (fun p hp q hq e => by rw [← (hwU p hp).2, ← (hwU q hq).2, ← hγ p hp, ← hγ q hq, e]) hxU
    (hγx ▸ hxc)
  rw [hγx, mem_nhds_subtype_iff_nhdsWithin, mem_nhdsWithin_iff_eventually] at h1
  filter_upwards [h1] with y hy hyj
  obtain ⟨_, ⟨p, hp, rfl⟩, hpy⟩ := hy hyj
  rw [← hpy, hγ p hp, (hwU p hp).1]

end DefectTQFT.StratifiedComplex
