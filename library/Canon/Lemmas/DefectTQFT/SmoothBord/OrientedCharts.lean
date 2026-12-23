/-
Oriented topological charts of the strata of a complex.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDimension
import Canon.Lemmas.DefectTQFT.Bord.IsoCofaces
import Canon.Lemmas.DefectTQFT.Bord.NearbyPoints
import Canon.Lemmas.DefectTQFT.SmoothSphere.Labelled
import Canon.Lemmas.OrientedStratified.LocalDegreeSign

/-!
# Oriented charts of the strata of a complex

A chart of a stratum of a labelled complex with signs is oriented if the coordinates of the top
simplices have in it the local degree that their signs ask for.  Two such charts are compatible: the
interiors of the top simplices are dense in a stratum wherever it has charts.

## Main definitions and results

* `DefectTQFT.StratifiedComplex.indexSet`: the points of the strata of a given index.
* `DefectTQFT.StratifiedComplex.IsPart`: a space identified with an open part of a stratum.
* `DefectTQFT.StratifiedComplex.IsOriented`: oriented charts.
* `DefectTQFT.StratifiedComplex.IsOriented.symm_trans_mem`: two of them are compatible.
-/

open Filter Topology SignedModel OrientedStratified
open scoped Manifold

universe u

namespace DefectTQFT.StratifiedComplex

variable {n c k : ℕ} {L : Fin (n + 1) → Type u} {P Q : StratifiedComplex L c}
  {Z : Type*} [TopologicalSpace Z] {f : Z → P.Space} {C : Set (Fin k → ℝ)} {z : Z}

variable (P) in
/-- The points in strata of index `i`. -/
def indexSet (i : ℕ) : Set P.Space :=
  {x | ∃ y, P.labelAt x = some y ∧ (y.1 : ℕ) = i}

variable (P) in
/-- The map `f` identifies the space `Z` with an open part of the strata of index `i`. -/
structure IsPart (i : ℕ) (f : Z → P.Space) : Prop where
  mem_indexSet : ∀ z, f z ∈ P.indexSet i
  isOpenEmbedding : IsOpenEmbedding fun z => (⟨f z, mem_indexSet z⟩ : P.indexSet i)

variable (P) in
/-- A chart of a part of the strata of dimension `k` is oriented if near every point inside a top
simplex the coordinates of this simplex have in the chart the local degree given by its sign. -/
def IsOriented (f : Z → P.Space) (e : OpenPartialHomeomorph Z (SignedModel C)) : Prop :=
  ∀ ⦃s : Finset ℕ⦄ (hs : s.card = k + 1), P.IsTop s → ∀ z ∈ e.source, P.support (f z).1 = s →
    ((e z).2 : Fin k → ℝ) ∈ interior C →
    ∃ g, HasLocalDegree (P.orient s * (e z).1) g (e z).2 ∧
      ∀ᶠ y in 𝓝 z, simplexCoords hs (f y).1 = g (e y).2

/-- The strata of one index are a part. -/
theorem isPart_subtype {i j : ℕ} (h : j = i) : P.IsPart j (Subtype.val : P.indexSet i → P.Space) :=
  h ▸ ⟨fun z => z.2, .id⟩

/-- A point inside a simplex is determined by its coordinates. -/
theorem eq_of_simplexCoords_eq {m : ℕ} {s : Finset ℕ} (hs : s.card = m + 1) {x y : P.Space}
    (hx : P.support x.1 ⊆ s) (hy : P.support y.1 ⊆ s) (hsP : s ∈ P.faces)
    (h : simplexCoords hs x.1 = simplexCoords hs y.1) : x = y := by
  have hsucc : ∀ i : Fin m, x.1 (s.orderEmbOfFin hs i.succ) = y.1 (s.orderEmbOfFin hs i.succ) :=
    congrFun h
  have hsum : ∀ z : P.Space, P.support z.1 ⊆ s → z.1 (s.orderEmbOfFin hs 0) +
      ∑ i : Fin m, z.1 (s.orderEmbOfFin hs i.succ) = 1 := fun z hz => by
    rw [← Fin.sum_univ_succ fun i => z.1 (s.orderEmbOfFin hs i),
      ← sum_eq_one P z (subset_vertexFinset hsP) hz]
    conv_rhs => rw [← Finset.map_orderEmbOfFin_univ s hs, Finset.sum_map]
    rfl
  have hall : ∀ i : Fin (m + 1), x.1 (s.orderEmbOfFin hs i) = y.1 (s.orderEmbOfFin hs i) := by
    refine Fin.cases ?_ hsucc
    have h1 := (hsum x hx).trans (hsum y hy).symm
    rwa [Finset.sum_congr rfl fun i _ => hsucc i, add_left_inj] at h1
  refine Subtype.ext (funext fun v => ?_)
  by_cases hv : v ∈ s
  · obtain ⟨i, rfl⟩ : v ∈ Set.range (s.orderEmbOfFin hs) := by
      rwa [Finset.range_orderEmbOfFin, Finset.mem_coe]
    exact hall i
  · rw [eq_zero_of_support_subset x hx hv, eq_zero_of_support_subset y hy hv]

namespace IsPart

variable {i : ℕ}

theorem continuous (hf : P.IsPart i f) : Continuous f :=
  continuous_subtype_val.comp hf.isOpenEmbedding.continuous

theorem injective (hf : P.IsPart i f) : Function.Injective f :=
  fun _ _ h => hf.isOpenEmbedding.injective (Subtype.ext h)

theorem card_eq (hf : P.IsPart (k + c) f) (h : P.IsTop (P.support (f z).1)) :
    (P.support (f z).1).card = k + 1 := by
  obtain ⟨x, hx, hc⟩ := h
  obtain ⟨x', hx', hxk⟩ := hf.mem_indexSet z
  obtain rfl : x = x' := Option.some_inj.1 (hx.symm.trans hx')
  omega

/-- Near a point inside a top simplex a part lies in this simplex. -/
theorem eventually_support_eq (hf : P.IsPart (k + c) f) (h : P.IsTop (P.support (f z).1)) :
    ∀ᶠ y in 𝓝 z, P.support (f y).1 = P.support (f z).1 := by
  filter_upwards [hf.continuous.continuousAt.eventually (eventually_support_subset (f z))] with y hy
  obtain ⟨x, hx, hxk⟩ := hf.mem_indexSet y
  have h1 := P.card_le hx
  have h2 := hf.card_eq h
  exact (Finset.eq_of_subset_of_card_le hy (by omega)).symm

/-- Where a chart of a part lies inside one simplex, its change to the coordinates of the simplex
is an injective continuous map. -/
theorem exists_injOn_simplexCoords {m : ℕ} (hf : P.IsPart i f)
    {e : OpenPartialHomeomorph Z (SignedModel C)} (hz : z ∈ e.source)
    (hi : ((e z).2 : Fin k → ℝ) ∈ interior C) {s : Finset ℕ} (hs : s.card = m + 1)
    (h : ∀ᶠ y in 𝓝 z, P.support (f y).1 = s) :
    ∃ (U : Set (Fin k → ℝ)) (q : (Fin k → ℝ) → Fin m → ℝ), IsOpen U ∧
      ((e z).2 : Fin k → ℝ) ∈ U ∧ ContinuousOn q U ∧ Set.InjOn q U ∧
        ∀ᶠ y in 𝓝 z, simplexCoords hs (f y).1 = q (e y).2 := by
  have hsP : s ∈ P.faces := h.self_of_nhds ▸ (f z).2.2.2.1
  obtain ⟨U, γ, hU, hzU, hc, hγ, hγe⟩ := exists_localInverse hz hi
  obtain ⟨V, hVs, hV, hzV⟩ := eventually_nhds_iff.1 h
  refine ⟨U ∩ γ ⁻¹' V, fun v => simplexCoords hs (f (γ v)).1, hc.isOpen_inter_preimage hU hV,
    ⟨hzU, by rwa [Set.mem_preimage, hγe z hz rfl]⟩, ?_, fun v hv w hw hvw => ?_, ?_⟩
  · exact continuousOn_pi.2 fun i => ((continuous_apply _).comp (continuous_subtype_val.comp
      hf.continuous)).comp_continuousOn (hc.mono Set.inter_subset_left)
  · rw [← (hγ v hv.1).2, ← (hγ w hw.1).2, hf.injective (eq_of_simplexCoords_eq hs
      (hVs _ hv.2).subset (hVs _ hw.2).subset hsP hvw)]
  · filter_upwards [eventually_fst_eq hz] with y hy
    rw [hγe y hy.1 hy.2]

/-- The points inside top simplices are dense in a part that has charts. -/
theorem frequently_isTop (hf : P.IsPart (k + c) f)
    {e : OpenPartialHomeomorph Z (SignedModel C)} (hz : z ∈ e.source)
    (hi : ((e z).2 : Fin k → ℝ) ∈ interior C) : ∃ᶠ y in 𝓝 z, P.IsTop (P.support (f y).1) := by
  refine frequently_iff.2 fun {V} hV => ?_
  obtain ⟨O, hOV, hO, hzO⟩ := mem_nhds_iff.1 (inter_mem hV ((e.open_source.eventually_mem hz).and
    ((e.continuousAt hz).eventually ((continuous_subtype_val.comp continuous_snd).continuousAt
      |>.eventually (isOpen_interior.eventually_mem hi)))))
  have hb : BddAbove ((fun y => (P.support (f y).1).card) '' O) := ⟨P.vertexFinset.card, by
    rintro _ ⟨y, -, rfl⟩
    exact Finset.card_le_card (Finset.filter_subset _ _)⟩
  obtain ⟨y, hyO, hy⟩ := Nat.sSup_mem ⟨_, Set.mem_image_of_mem _ hzO⟩ hb
  have hmax : ∀ w ∈ O, (P.support (f w).1).card ≤ (P.support (f y).1).card := fun w hw =>
    (le_csSup hb (Set.mem_image_of_mem _ hw)).trans hy.ge
  have hconst : ∀ᶠ w in 𝓝 y, P.support (f w).1 = P.support (f y).1 := by
    filter_upwards [hf.continuous.continuousAt.eventually (eventually_support_subset (f y)),
      hO.mem_nhds hyO] with w hw hwO
    exact (Finset.eq_of_subset_of_card_le hw (hmax w hwO)).symm
  obtain ⟨m, hm⟩ : ∃ m, (P.support (f y).1).card = m + 1 :=
    Nat.exists_eq_succ_of_ne_zero (nonempty_of_mem_faces (f y).2.2.2.1).card_pos.ne'
  obtain ⟨U, q, hU, hyU, hc, hi, -⟩ :=
    hf.exists_injOn_simplexCoords (hOV hyO).2.1 (hOV hyO).2.2 hm hconst
  have hkm := Brouwer.finrank_le_of_continuousOn_injOn hU ⟨_, hyU⟩ hc hi
  obtain ⟨x, hx, hxk⟩ := hf.mem_indexSet y
  have := P.card_le hx
  simp only [Module.finrank_fin_fun] at hkm
  exact ⟨y, (hOV hyO).1, x, hx, by omega⟩

end IsPart

/-- The local degree of the coordinates of a top simplex in an oriented chart. -/
theorem IsOriented.hasLocalDegree {e : OpenPartialHomeomorph Z (SignedModel C)}
    (he : P.IsOriented f e) {s : Finset ℕ} (hs : s.card = k + 1) (hsP : P.IsTop s)
    (hz : z ∈ e.source) (hi : ((e z).2 : Fin k → ℝ) ∈ interior C) (hzs : P.support (f z).1 = s)
    {q : (Fin k → ℝ) → Fin k → ℝ} (hq : ∀ᶠ y in 𝓝 z, simplexCoords hs (f y).1 = q (e y).2) :
    HasLocalDegree (P.orient s * (e z).1) q (e z).2 := by
  obtain ⟨g, hg, hgy⟩ := he hs hsP z hz hzs hi
  exact hg.congr (eventuallyEq_of_chart hz hi (by
    filter_upwards [hq, hgy] with y hy hy'
    exact hy'.symm.trans hy))

/-- The change between two oriented charts of one part has at interior points the local degree that
their signs ask for. -/
theorem IsOriented.hasLocalDegree_change {C' : Set (Fin k → ℝ)} (hf : P.IsPart (k + c) f)
    {e : OpenPartialHomeomorph Z (SignedModel C)} {e' : OpenPartialHomeomorph Z (SignedModel C')}
    (he : P.IsOriented f e) (he' : P.IsOriented f e') (hz : z ∈ e.source) (hz' : z ∈ e'.source)
    (hi : ((e z).2 : Fin k → ℝ) ∈ interior C) (hi' : ((e' z).2 : Fin k → ℝ) ∈ interior C')
    {g : (Fin k → ℝ) → Fin k → ℝ} (hg : ∀ᶠ y in 𝓝 z, ((e' y).2 : Fin k → ℝ) = g (e y).2) :
    HasLocalDegree ((e z).1 * (e' z).1) g (e z).2 := by
  obtain ⟨U, h, hU, hzU, hc, hinj, hh⟩ := exists_injOn_change hz hz' hi
  refine HasLocalDegree.congr ?_ (eventuallyEq_of_chart hz hi (by
    filter_upwards [hg, hh] with y hy hy'
    exact hy'.symm.trans hy))
  have hsnd {D : Set (Fin k → ℝ)} {d : OpenPartialHomeomorph Z (SignedModel D)}
      (hd : z ∈ d.source) : Tendsto (fun y => ((d y).2 : Fin k → ℝ)) (𝓝 z) (𝓝 (d z).2) :=
    (continuous_subtype_val.comp continuous_snd).continuousAt.comp (d.continuousAt hd)
  refine .of_frequently hU hc hinj hzU ((hsnd hz).frequently (((hf.frequently_isTop hz hi
    ).and_eventually ((eventually_fst_eq hz).and ((eventually_fst_eq hz').and (((hsnd hz).eventually
      ((hU.inter isOpen_interior).eventually_mem ⟨hzU, hi⟩)).and (((hsnd hz').eventually
        (isOpen_interior.eventually_mem hi')).and (eventually_eventually_nhds.2 hh)))))).mono ?_))
  rintro y ⟨hy, ⟨hye, hyz⟩, ⟨hye', hyz'⟩, ⟨hyU, hyi⟩, hyi', hhy⟩
  obtain ⟨τ, hτ⟩ := exists_hasLocalDegree hU hc hinj hyU
  obtain ⟨q, hq, hqy⟩ := he (hf.card_eq hy) hy y hye rfl hyi
  obtain ⟨q', hq', hqy'⟩ := he' (hf.card_eq hy) hy y hye' rfl hyi'
  rw [hhy.self_of_nhds] at hq'
  have hu := hq.unique ((hτ.comp hq').congr (eventuallyEq_of_chart hye hyi (by
    filter_upwards [hqy, hqy', hhy] with w h1 h2 h3
    rw [Function.comp_apply, ← h3, ← h2, h1])))
  convert hτ using 1
  have h1 : τ * (e' y).1 = (e y).1 := mul_left_cancel (a := P.orient (P.support (f y).1)) (by
    rw [hu]; ac_rfl)
  rw [← hyz, ← hyz', ← h1, mul_assoc, Int.units_mul_self, mul_one]

/-- Oriented charts of one part are compatible. -/
theorem IsOriented.symm_trans_mem (hf : P.IsPart (k + c) f)
    {e e' : OpenPartialHomeomorph Z (SignedModel C)} (he : P.IsOriented f e)
    (he' : P.IsOriented f e') (hk : ∀ p ∈ (e.symm ≫ₕ e').source, KeepsInterior (e.symm ≫ₕ e') p) :
    e.symm ≫ₕ e' ∈ degreeGroupoid C := by
  refine mem_degreeGroupoid fun p hp => ⟨hk p hp, fun hi => ?_⟩
  obtain ⟨U, g, hU, hpU, hc, hinj, hg⟩ := exists_isExtendedBy hp hi
  have hz : e.symm p ∈ e.source := e.map_target hp.1
  have h := he.hasLocalDegree_change hf he' hz hp.2 (by rwa [e.right_inv hp.1])
    ((hk p hp).1 hi) (g := g) (by
      filter_upwards [(e.continuousAt hz).eventually (by rwa [e.right_inv hp.1]),
        e.open_source.eventually_mem hz] with y hy hye
      rw [← hy.2]
      exact congrArg (fun w => ((e' w).2 : Fin k → ℝ)) (e.left_inv hye).symm)
  rw [e.right_inv hp.1] at h
  exact ⟨g, hg, by rwa [one_mul]⟩

end DefectTQFT.StratifiedComplex
