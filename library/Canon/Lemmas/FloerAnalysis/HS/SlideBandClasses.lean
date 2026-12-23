/-
The null domain of two graphs in a band of a handleslide.
-/
import Canon.Lemmas.FloerAnalysis.HS.BandPiece
import Canon.Lemmas.FloerAnalysis.HS.ClassTransfer
import Canon.Lemmas.FloerAnalysis.HS.LocalPicture
import Canon.Lemmas.FloerAnalysis.HS.PantsRegions
import Canon.Lemmas.FloerAnalysis.HS.PlaneEmbedding
import Canon.Lemmas.FloerAnalysis.HS.SideDomains
import Canon.Lemmas.FloerAnalysis.HS.SlideModel
import Canon.Lemmas.FloerAnalysis.ISO.MultiSplit
import Canon.Lemmas.FloerAnalysis.Stab.CrossingCharts

/-!
# The pair of the first two model families: the bands

In the model of a handleslide the second and third family are, in every band, two graphs, and on
the pants the kept, old and slid circle.  When two graphs change their order twice in a period
the part between them is two lenses of opposite sign: a periodic domain of index zero that jumps
by one across both graphs.

## Main results

* `FloerAnalysis.HS.mem_regions_image`: regions given in coordinates.
* `FloerAnalysis.HS.SlideModel.pointMeasure_eq`: the point measure of a function whose
  mean is known at every crossing.
* `FloerAnalysis.HS.SlideModel.exists_isNullDomain_band`: the domain of a band.
-/

noncomputable section

open Set Filter Topology Metric Manifold3 HeegaardFloer Function
open FloerAnalysis.Isotopy AlgebraicTopology
open scoped Manifold ContDiff

namespace FloerAnalysis.HS

section Coordinates

variable {E : Type} [TopologicalSpace E] {S : Type} [TopologicalSpace S] {F : E → S} {O R : Set E}

/-- Under an injective open continuous map of an open set an open part is homeomorphic to its
image. -/
theorem nonempty_homeomorph_image (hF : ContinuousOn F O) (hinj : InjOn F O)
    (hopen : ∀ U : Set E, IsOpen U → U ⊆ O → IsOpen (F '' U)) (hR : IsOpen R) (hRO : R ⊆ O) :
    Nonempty (R ≃ₜ F '' R) := by
  have h : IsOpenEmbedding (R.domRestrict F) := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap (hF.mono hRO).domRestrict
      (fun x y e => Subtype.ext (hinj (hRO x.2) (hRO y.2) e)) fun U hU => ?_
    have he : R.domRestrict F '' U = F '' (Subtype.val '' U) := by
      rw [image_image]; rfl
    rw [he]
    exact hopen _ (hR.isOpenMap_subtype_val _ hU) ((Subtype.coe_image_subset R U).trans hRO)
  refine ⟨h.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr (Set.ext fun x => ?_))⟩
  exact ⟨fun ⟨⟨y, hy⟩, e⟩ => ⟨y, hy, e⟩, fun ⟨y, hy, e⟩ => ⟨⟨y, hy⟩, e⟩⟩

/-- **A region in coordinates.**  The image of an open connected part that lies in a compact part
of the domain, the rest of which goes to the curves, is a region; it has the same Euler
characteristic. -/
theorem mem_regions_image [T2Space S] {d : ℕ} {a b : Fin d → Set S} (hF : ContinuousOn F O)
    (hinj : InjOn F O) (hopen : ∀ U : Set E, IsOpen U → U ⊆ O → IsOpen (F '' U))
    (hR : IsOpen R) (hne : R.Nonempty) (hconn : IsPreconnected R) {K : Set E} (hK : IsCompact K)
    (hRK : R ⊆ K) (hKO : K ⊆ O) (hoff : ∀ q ∈ R, F q ∈ offCurves a b)
    (hbd : ∀ q ∈ K, q ∉ R → F q ∉ offCurves a b) :
    F '' R ∈ regions a b ∧ eulerCharacteristic ↥(F '' R) = eulerCharacteristic ↥R := by
  refine ⟨mem_regions_of_closure_subset (hopen R hR (hRK.trans hKO))
    (hconn.image F (hF.mono (hRK.trans hKO))) (hne.image F) (image_subset_iff.2 hoff)
      fun x hx => ?_,
    (eulerCharacteristic_eq_of_homeomorph
      (nonempty_homeomorph_image hF hinj hopen hR (hRK.trans hKO)).some).symm⟩
  obtain ⟨q, hq, rfl⟩ :=
    closure_minimal (image_mono hRK) (hK.image_of_continuousOn (hF.mono hKO)).isClosed hx
  by_cases h : q ∈ R
  · exact Or.inl ⟨q, h, rfl⟩
  · exact Or.inr (hbd q hq h)

/-- A function that is locally constant in an open set off some curves and zero off a closed part
of it is locally constant off the curves. -/
theorem eventually_eq_of_support {f : S → ℤ} {C T K : Set S} (hC : IsClosed C) (hT : IsOpen T)
    (hK : IsClosed K) (hKT : K ⊆ T) (hcont : ContinuousOn f (T \ C))
    (hzero : ∀ x ∉ K, x ∉ C → f x = 0) {z : S} (hz : z ∉ C) : ∀ᶠ w in 𝓝 z, f w = f z := by
  by_cases hzT : z ∈ T
  · exact (hcont.continuousAt ((hT.sdiff hC).mem_nhds ⟨hzT, hz⟩)).eventually_mem
      ((isOpen_discrete {f z}).mem_nhds rfl)
  · have hzK : z ∉ K := fun h => hzT (hKT h)
    filter_upwards [(hK.union hC).isOpen_compl.mem_nhds fun h => h.elim hzK hz] with w hw
    rw [hzero w (fun h => hw (Or.inl h)) (fun h => hw (Or.inr h)), hzero z hzK hz]

/-- The open part between two graphs over an interval is connected with Euler characteristic
one. -/
theorem euler_between {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) {a b : ℝ}
    (hab : a < b) (hlt : ∀ t ∈ Ioo a b, f t < g t) :
    IsPreconnected {q : ℝ × ℝ | q.1 ∈ Ioo a b ∧ f q.1 < q.2 ∧ q.2 < g q.1} ∧
      eulerCharacteristic {q : ℝ × ℝ | q.1 ∈ Ioo a b ∧ f q.1 < q.2 ∧ q.2 < g q.1} = 1 := by
  set R := {q : ℝ × ℝ | q.1 ∈ Ioo a b ∧ f q.1 < q.2 ∧ q.2 < g q.1}
  set Q : Set (ℝ × ℝ) := Ioo a b ×ˢ Ioo (0 : ℝ) 1
  have hd : ∀ q ∈ R, 0 < g q.1 - f q.1 := fun q hq => sub_pos.2 (hlt _ hq.1)
  let e : R ≃ₜ Q :=
    { toFun := fun q => ⟨((q : ℝ × ℝ).1,
        ((q : ℝ × ℝ).2 - f (q : ℝ × ℝ).1) / (g (q : ℝ × ℝ).1 - f (q : ℝ × ℝ).1)), q.2.1,
          div_pos (sub_pos.2 q.2.2.1) (hd _ q.2), (div_lt_one (hd _ q.2)).2 (by linarith [q.2.2.2])⟩
      invFun := fun u => ⟨((u : ℝ × ℝ).1,
        f (u : ℝ × ℝ).1 + (u : ℝ × ℝ).2 * (g (u : ℝ × ℝ).1 - f (u : ℝ × ℝ).1)), u.2.1,
          by simp only; nlinarith [hlt _ u.2.1, u.2.2.1],
          by simp only; nlinarith [hlt _ u.2.1, u.2.2.2]⟩
      left_inv := fun q => Subtype.ext (Prod.ext rfl (by
        have := (hd _ q.2).ne'
        simp only
        field_simp
        ring))
      right_inv := fun u => Subtype.ext (Prod.ext rfl (by
        have := (sub_pos.2 (hlt _ u.2.1)).ne'
        simp only
        field_simp
        ring))
      continuous_toFun := Continuous.subtype_mk (Continuous.prodMk (by fun_prop)
        (Continuous.div (by fun_prop) (by fun_prop) fun q => (hd _ q.2).ne')) _
      continuous_invFun := Continuous.subtype_mk (Continuous.prodMk (by fun_prop) (by fun_prop)) _ }
  have hconv : Convex ℝ Q := (convex_Ioo a b).prod (convex_Ioo 0 1)
  have : ContractibleSpace Q :=
    hconv.contractibleSpace ((nonempty_Ioo.2 hab).prod (nonempty_Ioo.2 one_pos))
  have : PreconnectedSpace Q := isPreconnected_iff_preconnectedSpace.1 hconv.isPreconnected
  exact ⟨isPreconnected_iff_preconnectedSpace.2
      (e.symm.surjective.denseRange.preconnectedSpace e.symm.continuous),
    (eulerCharacteristic_eq_of_homeomorph e).trans (MorseCount.euler_contractible Q).2⟩

end Coordinates

/-! ### The circles of the two families -/

namespace SlideModel

variable {M : MultiDiagram 4} (h : SlideModel M)

/-- The circles of the kept and slid index of the two families are round circles of the
window. -/
theorem circle_spec {a : Fin 4} (ha : a = 1 ∨ a = 2) {c : Fin M.d}
    (hc : c = h.kept ∨ c = h.slid) :
    range (M.curve a c) = h.chart '' roundCircle (h.leftEnd a c) (h.rightEnd a c) ∧
      roundCircle (h.leftEnd a c) (h.rightEnd a c) ⊆ h.window ∧
      h.leftEnd a c < h.rightEnd a c := by
  obtain ⟨s, hs⟩ : ∃ s, pantsIndex h.kept h.slid s = (a, c) := by
    rcases ha with rfl | rfl <;> rcases hc with rfl | rfl
    exacts [⟨Sum.inl 0, rfl⟩, ⟨Sum.inr (Sum.inl 0), rfl⟩, ⟨Sum.inl 1, rfl⟩,
      ⟨Sum.inr (Sum.inr ()), rfl⟩]
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hs
  have e1 := h.range_circle s
  have e2 := h.circle_subset s
  have e3 := h.left_lt_right s
  rw [show (pantsIndex h.kept h.slid s).1 = a from h1,
    show (pantsIndex h.kept h.slid s).2 = c from h2] at e1 e2 e3
  exact ⟨e1, e2, e3⟩

/-- The heights lie in the strip. -/
theorem height_mem (l : {l : Fin M.d // l ≠ h.kept ∧ l ≠ h.slid}) (c : Fin 3) (θ : ℝ) :
    h.height l c θ ∈ Ioo (-1 : ℝ) 1 :=
  ⟨by linarith [(abs_lt.1 (h.abs_height l c θ)).1], by linarith [(abs_lt.1 (h.abs_height l c θ)).2]⟩

/-- A circle of one of the two families meets a band only when it is the graph in it. -/
theorem eq_of_mem_band {a : Fin 4} (ha : a = 1 ∨ a = 2) {c : Fin M.d}
    {l : {l : Fin M.d // l ≠ h.kept ∧ l ≠ h.slid}} {p : M.Surface} (hp : p ∈ range (M.curve a c))
    (hl : p ∈ h.band l '' bandStrip) : c = l.1 := by
  by_cases hc : c = h.kept ∨ c = h.slid
  · obtain ⟨he, hsub, -⟩ := h.circle_spec ha hc
    exact absurd (image_mono hsub (he ▸ hp)) (disjoint_left.1 (h.disjoint l) hl)
  · obtain ⟨h1, h2⟩ := not_or.1 hc
    obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 (show a ≠ 0 by rcases ha with rfl | rfl <;> decide)
    rw [h.range_graph ⟨c, h1, h2⟩ k] at hp
    obtain ⟨θ, rfl⟩ := hp
    obtain ⟨q, hq, he⟩ := hl
    exact congrArg Subtype.val (h.isBandSystem.eq_of_apply_eq ⟨c, h1, h2⟩ l _ q
      ⟨mem_univ _, h.height_mem _ k θ⟩ hq he.symm).1

/-- A circle of one of the two families off the pants misses the window. -/
theorem notMem_window {a : Fin 4} (ha : a = 1 ∨ a = 2) {c : Fin M.d}
    (h1 : c ≠ h.kept) (h2 : c ≠ h.slid) {p : M.Surface} (hp : p ∈ range (M.curve a c)) :
    p ∉ h.chart '' h.window := by
  obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 (show a ≠ 0 by rcases ha with rfl | rfl <;> decide)
  rw [h.range_graph ⟨c, h1, h2⟩ k] at hp
  obtain ⟨θ, rfl⟩ := hp
  exact disjoint_left.1 (h.disjoint _)
    (mem_image_of_mem _ (show (θ, h.height _ k θ) ∈ bandStrip from
      ⟨mem_univ _, h.height_mem _ k θ⟩))

/-- The kept circles lie inside the slid one and outside the old one. -/
theorem kept_nested {a : Fin 4} (ha : a = 1 ∨ a = 2) {z : ℂ}
    (hz : roundForm (h.leftEnd a h.kept) (h.rightEnd a h.kept) z ≤ 0) :
    roundForm (h.leftEnd 2 h.slid) (h.rightEnd 2 h.slid) z < 0 ∧
      0 < roundForm (h.leftEnd 1 h.slid) (h.rightEnd 1 h.slid) z := by
  have ha0 : a ≠ 0 := by rcases ha with rfl | rfl <;> decide
  obtain ⟨-, m1, m2, m3, m4⟩ := h.mark_lt
  obtain ⟨-, s1, s2⟩ := h.mark_slid
  have hlt := (h.circle_spec ha (Or.inl rfl)).2.2
  exact ⟨roundForm_neg_of_nested (by linarith [(h.left_kept a ha0).1]) hlt.le
      (by linarith [(h.right_kept a ha0).2]) hz,
    roundForm_pos_of_lt (h.circle_spec (Or.inl rfl) (Or.inr rfl)).2.2.le
      (by linarith [(h.right_old 1 (Or.inl rfl)).2, (h.left_kept a ha0).1]) hlt.le hz⟩

include h in
/-- A crossing of the two families is one of circles of the same index. -/
theorem eq_of_mem_of_mem {i j : Fin M.d} {p : M.Surface} (hi : p ∈ range (M.curve 1 i))
    (hj : p ∈ range (M.curve 2 j)) : i = j := by
  have hcases : ∀ a, a = (1 : Fin 4) ∨ a = 2 → ∀ c, p ∈ range (M.curve a c) →
      ((c = h.kept ∨ c = h.slid) ∧ p ∈ h.chart '' h.window) ∨
        ∃ l : {l : Fin M.d // l ≠ h.kept ∧ l ≠ h.slid}, c = l.1 ∧ p ∈ h.band l '' bandStrip := by
    intro a ha c hc
    by_cases hcp : c = h.kept ∨ c = h.slid
    · obtain ⟨he, hsub, -⟩ := h.circle_spec ha hcp
      exact Or.inl ⟨hcp, image_mono hsub (he ▸ hc)⟩
    · obtain ⟨h1, h2⟩ := not_or.1 hcp
      obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 (show a ≠ 0 by rcases ha with rfl | rfl <;> decide)
      rw [h.range_graph ⟨c, h1, h2⟩ k] at hc
      obtain ⟨θ, rfl⟩ := hc
      exact Or.inr ⟨⟨c, h1, h2⟩, rfl, mem_image_of_mem _ ⟨mem_univ _, h.height_mem _ k θ⟩⟩
  rcases hcases 1 (Or.inl rfl) i hi with ⟨hci, hwi⟩ | ⟨l, rfl, hl⟩
  swap
  · exact (h.eq_of_mem_band (Or.inr rfl) hj hl).symm
  rcases hcases 2 (Or.inr rfl) j hj with ⟨hcj, -⟩ | ⟨l, rfl, hl⟩
  swap
  · exact h.eq_of_mem_band (Or.inl rfl) hi hl
  obtain ⟨ei, hsi, -⟩ := h.circle_spec (Or.inl rfl) hci
  obtain ⟨ej, hsj, -⟩ := h.circle_spec (Or.inr rfl) hcj
  obtain ⟨z, hz, rfl⟩ := (ei ▸ hi : p ∈ _)
  obtain ⟨w, hw, he⟩ := (ej ▸ hj : h.chart z ∈ _)
  obtain rfl := h.isDisc.injOn (h.window_subset (hsj hw)) (h.window_subset (hsi hz)) he
  rcases hci with rfl | rfl <;> rcases hcj with rfl | rfl
  · rfl
  · have := (h.kept_nested (Or.inl rfl) (le_of_eq (hz : roundForm _ _ w = 0))).1
    linarith [show roundForm _ _ w = 0 from hw]
  · have := (h.kept_nested (Or.inr rfl) (le_of_eq (hw : roundForm _ _ w = 0))).2
    linarith [show roundForm _ _ w = 0 from hz]
  · rfl

/-- The pointed diagram of the first two model families. -/
abbrev modelPair (M : MultiDiagram 4) : PointedDiagram :=
  M.pair 1 2 (by decide)

/-- The crossings of the two families. -/
def crossings (M : MultiDiagram 4) : Finset M.Surface :=
  (M.finite_inter (show (1 : Fin 4) ≠ 2 by decide)).toFinset

/-- The crossings are the common points. -/
theorem mem_crossings {p : M.Surface} :
    p ∈ crossings M ↔ IsCrossing (range ∘ M.curve 1) (range ∘ M.curve 2) p := by
  rw [crossings, Set.Finite.mem_toFinset]
  refine ⟨fun hp => ?_, ?_⟩
  · exact (modelPair M).exists_isCrossingChart hp
  · rintro ⟨c, -, hp, hax⟩
    have h0 := hax 0 (by simp)
    rw [hp] at h0
    exact ⟨h0.1.2 Complex.zero_im, h0.2.2 Complex.zero_re⟩

include h in
/-- **The index from the means.**  If the mean is `ν i` at every crossing on the circle `i`, the
point measure at every generator is the sum of the `ν i`. -/
theorem pointMeasure_eq (θ : M.Generator 1 2) {f : M.Surface → ℤ} {ν : Fin M.d → ℚ}
    (hν : ∀ i p, p ∈ range (M.curve 1 i) → p ∈ range (M.curve 2 i) →
      pointMeasureAt (range ∘ M.curve 1) (range ∘ M.curve 2) f p = ν i) :
    pointMeasure (range ∘ M.curve 1) (range ∘ M.curve 2) f θ.1 = ∑ i, ν i := by
  obtain ⟨⟨P, hP, hPx⟩, Q, hQ, hQx⟩ := θ.2
  rw [pointMeasure, ← hPx, SymmetricProductSpace.points_mk, ← Fin.univ_val_map, Multiset.map_map,
    Finset.sum_eq_multiset_sum]
  refine congrArg _ (Multiset.map_congr rfl fun i _ => ?_)
  obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 (hQx.trans hPx.symm)
  have hi : P i ∈ range (M.curve 2 (σ i)) := by
    have e : P i = Q (σ i) := by simpa using congrFun hσ i
    exact e ▸ hQ (σ i)
  exact hν i _ (hP i) (by rwa [← h.eq_of_mem_of_mem (hP i) hi] at hi)

/-- A side of one of the two circles in the window. -/
theorem isSideIndicator_window {a : Fin 4} (ha : a = 1 ∨ a = 2) {c : Fin M.d}
    (hc : c = h.kept ∨ c = h.slid) {T : Set ℂ} (hT : IsOpen T) (hTw : T ⊆ h.window) :
    IsSideIndicator (h.chart '' T) (range (M.curve a c))
      (insideIndicator h.chart h.window (h.leftEnd a c) (h.rightEnd a c)) := by
  obtain ⟨he, hsub, hlt⟩ := h.circle_spec ha hc
  have := isSideIndicator_insideIndicator (h.isDisc.mono h.isOpen_window h.window_subset) hT hTw hlt
  rwa [inter_eq_left.2 hsub, ← he] at this

/-- A side of one of the two graphs in its band. -/
theorem isSideIndicator_band (l : {l : Fin M.d // l ≠ h.kept ∧ l ≠ h.slid}) (k : Fin 3) :
    IsSideIndicator (h.band l '' bandStrip) (range (M.curve k.succ l.1))
      (belowGraph h.band l (h.height l k)) := by
  rw [h.range_graph]
  exact isSideIndicator_belowGraph h.isBandSystem (h.periodic_height l k) (h.continuous_height l k)
    (h.height_mem l k)

/-- The domain between the two graphs of a band. -/
def bandDomain (l : {l : Fin M.d // l ≠ h.kept ∧ l ≠ h.slid}) : M.Surface → ℤ :=
  belowGraph h.band l (h.height l 0) - belowGraph h.band l (h.height l 1)

/-- The domain of a band is zero outside it. -/
theorem bandDomain_eq_zero (l : {l : Fin M.d // l ≠ h.kept ∧ l ≠ h.slid}) {p : M.Surface}
    (hp : p ∉ h.band l '' bandStrip) : h.bandDomain l p = 0 := by
  have hz : ∀ k : Fin 3, belowGraph h.band l (h.height l k) p = 0 := fun k =>
    indicator_of_notMem (fun hmem => hp (image_mono (fun q hq => hq.1) hmem)) _
  rw [bandDomain, Pi.sub_apply, hz, hz, sub_self]

/-- **The domain of a band.**  If the graphs change their order twice in a period it is periodic
of index zero and jumps by one across each of them. -/
theorem exists_isNullDomain_band (θ : M.Generator 1 2)
    (hw : ∀ m, M.w m ∉ h.chart '' h.window ∧ ∀ l, M.w m ∉ h.band l '' bandStrip)
    (l : {l : Fin M.d // l ≠ h.kept ∧ l ≠ h.slid}) {φ : ℝ}
    (hlt : ∀ t, h.height l 0 t < h.height l 1 t ↔ 0 < Real.sin (t - φ))
    (heq : ∀ t, h.height l 0 t = h.height l 1 t ↔ Real.sin (t - φ) = 0) :
    ∃ n m : Fin M.d → ℤ, (∀ k, n k = (Pi.single l.1 1 : Fin M.d → ℤ) k ∨
        n k = -(Pi.single l.1 1 : Fin M.d → ℤ) k) ∧
      (∀ k, m k = (Pi.single l.1 (-1) : Fin M.d → ℤ) k ∨
        m k = -(Pi.single l.1 (-1) : Fin M.d → ℤ) k) ∧
      IsNullDomain (M.curve 1) (M.curve 2) (range M.w) θ.1 (h.bandDomain l) n m := by
  classical
  set f := h.bandDomain l
  set T := h.band l '' bandStrip
  have hT : IsOpen T :=
    h.isBandSystem.isOpen_image l bandStrip (isOpen_univ.prod isOpen_Ioo) subset_rfl
  have hg := fun k => h.isSideIndicator_band l k
  -- the curves in the band
  have hcurves : ∀ x ∈ T, x ∈ offCurves (range ∘ M.curve 1) (range ∘ M.curve 2) →
      x ∉ range (M.curve 1 l.1) ∧ x ∉ range (M.curve 2 l.1) := fun x _ hx =>
    ⟨fun e => hx (Or.inl (mem_iUnion.2 ⟨_, e⟩)), fun e => hx (Or.inr (mem_iUnion.2 ⟨_, e⟩))⟩
  -- the support
  set K := h.band l '' (Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2)) with hKdef
  have hKT : K ⊆ T := image_mono fun q hq =>
    ⟨mem_univ _, by linarith [hq.2.1], by linarith [hq.2.2]⟩
  have hK : IsClosed K :=
    ((isCompact_Icc.prod isCompact_Icc).image (h.isBandSystem.continuous l)).isClosed
  have hzero : ∀ x ∉ K, f x = 0 := by
    intro x hxK
    by_cases hxT : x ∈ T
    swap
    · exact h.bandDomain_eq_zero l hxT
    obtain ⟨⟨t, y⟩, hp, rfl⟩ := hxT
    have hy : ¬|y| ≤ 1 / 2 := fun hy => hxK ⟨(toIcoMod Real.two_pi_pos 0 t, y),
      ⟨Ico_subset_Icc_self (by simpa using toIcoMod_mem_Ico Real.two_pi_pos 0 t), abs_le.1 hy⟩, by
        have hper := (h.isBandSystem.periodic l y).sub_zsmul_eq (x := t)
          (toIcoDiv Real.two_pi_pos 0 t)
        simpa only [toIcoMod] using hper⟩
    simp only [f, bandDomain, Pi.sub_apply,
      belowGraph_apply h.isBandSystem (h.periodic_height l _) hp]
    have h1 := abs_lt.1 (h.abs_height l 0 t)
    have h2 := abs_lt.1 (h.abs_height l 1 t)
    rcases lt_abs.1 (not_le.1 hy) with hy | hy
    · rw [if_neg (by linarith [h1.2] : ¬y < h.height l 0 t),
        if_neg (by linarith [h2.2] : ¬y < h.height l 1 t), sub_self]
    · rw [if_pos (by linarith [h1.1] : y < h.height l 0 t),
        if_pos (by linarith [h2.1] : y < h.height l 1 t), sub_self]
  have hC : IsClosed (curveUnion (range ∘ M.curve 1) ∪ curveUnion (range ∘ M.curve 2)) :=
    ((isClosed_iUnion_of_finite fun k => (M.isCurveFamily_curve 1).isClosed_range k).union
      (isClosed_iUnion_of_finite fun k => (M.isCurveFamily_curve 2).isClosed_range k))
  have hloc : ∀ z ∈ offCurves (range ∘ M.curve 1) (range ∘ M.curve 2),
      ∀ᶠ w in 𝓝 z, f w = f z := fun z hz =>
    eventually_eq_of_support hC hT hK hKT (((hg 0).continuousOn.mono fun x hx =>
      ⟨hx.1, (hcurves x hx.1 hx.2).1⟩).sub ((hg 1).continuousOn.mono fun x hx =>
      ⟨hx.1, (hcurves x hx.1 hx.2).2⟩)) (fun x hx _ => hzero x hx) hz
  -- the crossings
  have hside : ∀ i j p, p ∈ range (M.curve 1 i) → p ∈ range (M.curve 2 j) →
      IsSideSum (M.curve 1) (M.curve 2) f i j p 0 ((Pi.single l.1 (1 : ℤ) : Fin M.d → ℤ) i)
        ((Pi.single l.1 (-1 : ℤ) : Fin M.d → ℤ) j) := by
    intro i j p hi hj
    obtain rfl := h.eq_of_mem_of_mem hi hj
    by_cases hc : i = h.kept ∨ i = h.slid
    · obtain ⟨e1, hs, -⟩ := h.circle_spec (Or.inl rfl) hc
      refine ⟨_, _, _, h.isDisc.isOpen_image h.isOpen_window h.window_subset,
        image_mono hs (e1 ▸ hi), hi, hj,
        h.isSideIndicator_window (Or.inl rfl) hc h.isOpen_window subset_rfl,
        h.isSideIndicator_window (Or.inr rfl) hc h.isOpen_window subset_rfl, fun z hz _ _ => ?_⟩
      have hne : i ≠ l.1 := fun e => hc.elim (fun e' => l.2.1 (e.symm.trans e'))
        fun e' => l.2.2 (e.symm.trans e')
      rw [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hne,
        show f z = 0 from h.bandDomain_eq_zero l fun e => disjoint_left.1 (h.disjoint l) e hz]
      ring
    · obtain ⟨h1, h2⟩ := not_or.1 hc
      have hpT : p ∈ h.band ⟨i, h1, h2⟩ '' bandStrip := by
        have hi' : p ∈ range (M.curve (Fin.succ 0) i) := hi
        rw [h.range_graph ⟨i, h1, h2⟩] at hi'
        obtain ⟨t, rfl⟩ := hi'
        exact mem_image_of_mem _ ⟨mem_univ _, h.height_mem _ _ t⟩
      refine ⟨_, _, _, h.isBandSystem.isOpen_image ⟨i, h1, h2⟩ bandStrip
        (isOpen_univ.prod isOpen_Ioo) subset_rfl, hpT, hi, hj,
        h.isSideIndicator_band ⟨i, h1, h2⟩ 0, h.isSideIndicator_band ⟨i, h1, h2⟩ 1,
        fun z hz _ _ => ?_⟩
      by_cases he : (⟨i, h1, h2⟩ : {l // l ≠ h.kept ∧ l ≠ h.slid}) = l
      · subst he
        simp only [f, bandDomain, Pi.sub_apply, Pi.single_eq_same]
        ring
      · have hne : i ≠ l.1 := fun e => he (Subtype.ext e)
        rw [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hne,
          show f z = 0 from h.bandDomain_eq_zero l fun e => ?_]
        · ring
        · obtain ⟨q, hq, rfl⟩ := hz
          obtain ⟨q', hq', e'⟩ := e
          exact he (h.isBandSystem.eq_of_apply_eq _ _ q q' hq hq' e'.symm).1
  -- the two lenses
  have hπ := Real.pi_pos
  have hlens : ∀ s : Bool, ∃ R : Set M.Surface,
      R ∈ regions (range ∘ M.curve 1) (range ∘ M.curve 2) ∧ eulerCharacteristic R = 1 ∧
      (∀ x ∈ R, f x = bif s then 1 else -1) ∧
      ∀ t y, (t, y) ∈ bandStrip → t - φ ∈ Ioo (bif s then Real.pi else 0)
          ((bif s then Real.pi else 0) + Real.pi) →
        h.height l (bif s then 1 else 0) t < y → y < h.height l (bif s then 0 else 1) t →
          h.band l (t, y) ∈ R := by
    intro s
    set lo : Fin 3 := bif s then 1 else 0 with hlo
    set hi : Fin 3 := bif s then 0 else 1 with hhi
    set a := φ + bif s then Real.pi else 0 with hadef
    set b := a + Real.pi with hbdef
    have hord : ∀ t ∈ Ioo a b, h.height l lo t < h.height l hi t := by
      intro t ht
      cases s
      · simp only [hlo, hhi, cond_false]
        simp only [hadef, hbdef, cond_false, add_zero] at ht
        exact (hlt t).2 (Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2]))
      · simp only [hlo, hhi, cond_true]
        simp only [hadef, hbdef, cond_true] at ht
        have hs : Real.sin (t - φ) < 0 := by
          have := Real.sin_pos_of_pos_of_lt_pi
            (show 0 < t - φ - Real.pi by linarith [ht.1]) (by linarith [ht.2])
          rw [Real.sin_sub_pi] at this
          linarith
        refine lt_of_le_of_ne (not_lt.1 fun e => ?_) fun e => ?_
        · linarith [(hlt t).1 e]
        · linarith [(heq t).1 e.symm]
    have hend : ∀ t, t = a ∨ t = b → h.height l 0 t = h.height l 1 t := by
      intro t ht
      refine (heq t).2 ?_
      cases s <;> rcases ht with rfl | rfl <;>
        simp [hadef, hbdef, cond_false, cond_true, add_comm φ, ← two_mul,
          add_sub_cancel_right, add_sub_assoc]
    set R := {q : ℝ × ℝ | q.1 ∈ Ioo a b ∧ h.height l lo q.1 < q.2 ∧ q.2 < h.height l hi q.1}
    set O : Set (ℝ × ℝ) := Ioo ((a + b) / 2 - Real.pi) ((a + b) / 2 + Real.pi) ×ˢ Ioo (-1 : ℝ) 1
    have hOs : O ⊆ bandStrip := fun q hq => ⟨mem_univ _, hq.2⟩
    have hinj : InjOn (h.band l) O := by
      intro q hq q' hq' e
      obtain ⟨-, h2, m, hm⟩ := h.isBandSystem.eq_of_apply_eq l l q q' (hOs hq) (hOs hq') e
      have hm0 : m = 0 := by
        have h3 : |(m : ℝ)| * (2 * Real.pi) < 1 * (2 * Real.pi) := by
          rw [← abs_of_pos (show 0 < 2 * Real.pi by positivity), ← abs_mul,
            abs_of_pos (show 0 < 2 * Real.pi by positivity), one_mul, abs_lt]
          constructor <;> linarith [hm, hq.1.1, hq.1.2, hq'.1.1, hq'.1.2]
        have h4 : |(m : ℝ)| < 1 := lt_of_mul_lt_mul_right h3 (by positivity)
        exact Int.abs_lt_one_iff.1 (by exact_mod_cast h4)
      refine Prod.ext ?_ h2
      rw [hm0] at hm
      simpa [sub_eq_zero] using hm
    obtain ⟨hconn, hχ⟩ := euler_between (h.continuous_height l lo) (h.continuous_height l hi)
      (show a < b by linarith) hord
    set K' : Set (ℝ × ℝ) := (Icc a b ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2)) ∩
      {q | h.height l lo q.1 ≤ q.2 ∧ q.2 ≤ h.height l hi q.1}
    have hfst : ∀ k, Continuous fun q : ℝ × ℝ => h.height l k q.1 := fun k =>
      (h.continuous_height l k).comp continuous_fst
    have hcurve : ∀ q ∈ bandStrip, h.band l q ∈ offCurves (range ∘ M.curve 1) (range ∘ M.curve 2) ↔
        q.2 ≠ h.height l 0 q.1 ∧ q.2 ≠ h.height l 1 q.1 := by
      intro q hq
      have hgr : ∀ k : Fin 3, h.band l q ∈ range (M.curve k.succ l.1) ↔
          q.2 = h.height l k q.1 := by
        intro k
        rw [h.range_graph]
        refine ⟨fun ⟨t, ht⟩ => ?_, fun e => ⟨q.1, by
          show h.band l (q.1, h.height l k q.1) = h.band l q
          rw [← e]⟩⟩
        obtain ⟨e1, e2⟩ := h.isBandSystem.apply_eq_of_apply_eq (h.periodic_height l k) (p := q)
          (q := (t, h.height l k t)) hq ⟨mem_univ _, h.height_mem l k t⟩ ht.symm
        exact e2.trans e1.symm
      refine ⟨fun hoff => ⟨fun e => hoff (Or.inl (mem_iUnion.2 ⟨_, (hgr 0).2 e⟩)),
        fun e => hoff (Or.inr (mem_iUnion.2 ⟨_, (hgr 1).2 e⟩))⟩, fun hne => ?_⟩
      rintro (hm | hm) <;> obtain ⟨c, hc⟩ := mem_iUnion.1 hm
      · obtain rfl := h.eq_of_mem_band (Or.inl rfl) hc (mem_image_of_mem _ hq)
        exact hne.1 ((hgr 0).1 hc)
      · obtain rfl := h.eq_of_mem_band (Or.inr rfl) hc (mem_image_of_mem _ hq)
        exact hne.2 ((hgr 1).1 hc)
    have hRstrip : ∀ q ∈ R, q ∈ bandStrip := fun q hq =>
      ⟨mem_univ _, (h.height_mem l lo q.1).1.trans hq.2.1, hq.2.2.trans (h.height_mem l hi q.1).2⟩
    have hpair : ∀ q : ℝ × ℝ, h.height l lo q.1 < q.2 → q.2 < h.height l hi q.1 →
        q.2 ≠ h.height l 0 q.1 ∧ q.2 ≠ h.height l 1 q.1 ∧
          ((if q.2 < h.height l 0 q.1 then (1 : ℤ) else 0) -
            if q.2 < h.height l 1 q.1 then 1 else 0) = bif s then 1 else -1 := by
      intro q h1 h2
      cases s
      · simp only [hlo, hhi, cond_false] at h1 h2 ⊢
        exact ⟨h1.ne', h2.ne, by rw [if_neg (lt_asymm h1), if_pos h2]; norm_num⟩
      · simp only [hlo, hhi, cond_true] at h1 h2 ⊢
        exact ⟨h2.ne, h1.ne', by rw [if_pos h2, if_neg (lt_asymm h1)]; norm_num⟩
    obtain ⟨hreg, hχ'⟩ := mem_regions_image (h.isBandSystem.continuous l).continuousOn hinj
      (fun U hU hUO => h.isBandSystem.isOpen_image l U hU (hUO.trans hOs))
      (a := range ∘ M.curve 1) (b := range ∘ M.curve 2)
      (R := R) (((isOpen_Ioo.preimage continuous_fst).inter
        ((isOpen_lt (hfst lo) continuous_snd).inter (isOpen_lt continuous_snd (hfst hi)))))
      ⟨((a + b) / 2, (h.height l lo ((a + b) / 2) + h.height l hi ((a + b) / 2)) / 2),
        ⟨by simp only; linarith, by simp only; linarith⟩,
        by simp only; linarith [hord ((a + b) / 2) ⟨by linarith, by linarith⟩],
        by simp only; linarith [hord ((a + b) / 2) ⟨by linarith, by linarith⟩]⟩ hconn
      (K := K') ((isCompact_Icc.prod isCompact_Icc).inter_right
        ((isClosed_le (hfst lo) continuous_snd).inter (isClosed_le continuous_snd (hfst hi))))
      (fun q hq => ⟨⟨Ioo_subset_Icc_self hq.1,
        by linarith [hq.2.1, (abs_lt.1 (h.abs_height l lo q.1)).1],
        by linarith [hq.2.2, (abs_lt.1 (h.abs_height l hi q.1)).2]⟩, hq.2.1.le, hq.2.2.le⟩)
      (fun q hq => ⟨⟨by linarith [hq.1.1.1], by linarith [hq.1.1.2]⟩,
        by linarith [hq.1.2.1], by linarith [hq.1.2.2]⟩)
      (fun q hq => (hcurve q (hRstrip q hq)).2
        ⟨(hpair q hq.2.1 hq.2.2).1, (hpair q hq.2.1 hq.2.2).2.1⟩)
      fun q hq hqR hoff => by
        obtain ⟨⟨ht, hy⟩, h1, h2⟩ := hq
        have hne := (hcurve q ⟨mem_univ _, by linarith [hy.1], by linarith [hy.2]⟩).1 hoff
        by_cases hin : q.1 ∈ Ioo a b
        · refine hqR ⟨hin, lt_of_le_of_ne h1 fun e => ?_, lt_of_le_of_ne h2 fun e => ?_⟩ <;>
            cases s <;> simp only [hlo, hhi, cond_false, cond_true] at e
          exacts [hne.1 e.symm, hne.2 e.symm, hne.2 e, hne.1 e]
        · have he := hend q.1 (by
            by_contra hh
            obtain ⟨ha', hb'⟩ := not_or.1 hh
            exact hin ⟨lt_of_le_of_ne ht.1 (Ne.symm ha'), lt_of_le_of_ne ht.2 hb'⟩)
          cases s <;> simp only [hlo, hhi, cond_false, cond_true] at h1 h2 <;>
            exact hne.1 (le_antisymm (by linarith) (by linarith))
    refine ⟨h.band l '' R, hreg, hχ'.trans hχ, ?_, fun t y hty hta h1 h2 =>
      mem_image_of_mem _ ⟨⟨by rw [hadef]; linarith [hta.1], by rw [hbdef, hadef]; linarith [hta.2]⟩,
        h1, h2⟩⟩
    rintro _ ⟨q, hq, rfl⟩
    simp only [f, bandDomain, Pi.sub_apply,
      belowGraph_apply h.isBandSystem (h.periodic_height l _) (hRstrip q hq)]
    exact (hpair q hq.2.1 hq.2.2).2.2
  choose R hRreg hRχ hRv hRmem using hlens
  have hRne : R true ≠ R false := by
    intro e
    obtain ⟨x, hx, he⟩ := hRreg true
    have hxR : x ∈ R true := he ▸ mem_connectedComponentIn hx
    have h1 := hRv true x hxR
    rw [hRv false x (e ▸ hxR)] at h1
    simp at h1
  have hcover : ∀ x ∈ offCurves (range ∘ M.curve 1) (range ∘ M.curve 2), f x ≠ 0 →
      ∃ s, x ∈ R s := by
    intro x hx hfx
    have hxT : x ∈ T := by
      by_contra e
      exact hfx (h.bandDomain_eq_zero l e)
    obtain ⟨⟨t, y⟩, hq, rfl⟩ := hxT
    set t' := toIcoMod Real.two_pi_pos φ t
    have hper : h.band l (t', y) = h.band l (t, y) := by
      have := (h.isBandSystem.periodic l y).sub_zsmul_eq (x := t) (toIcoDiv Real.two_pi_pos φ t)
      simpa only [t', toIcoMod] using this
    have ht' := toIcoMod_mem_Ico Real.two_pi_pos φ t
    rw [← hper] at hfx ⊢
    have hq' : (t', y) ∈ bandStrip := ⟨mem_univ _, hq.2⟩
    simp only [f, bandDomain, Pi.sub_apply,
      belowGraph_apply h.isBandSystem (h.periodic_height l _) hq'] at hfx
    rw [← hper] at hx
    have hx0 : y ≠ h.height l 0 t' := fun e => (hcurves _ (mem_image_of_mem _ hq') hx).1 (by
      show h.band l (t', y) ∈ range (M.curve (Fin.succ 0) l.1)
      rw [h.range_graph, e]
      exact ⟨t', rfl⟩)
    have hx1 : y ≠ h.height l 1 t' := fun e => (hcurves _ (mem_image_of_mem _ hq') hx).2 (by
      show h.band l (t', y) ∈ range (M.curve (Fin.succ 1) l.1)
      rw [h.range_graph, e]
      exact ⟨t', rfl⟩)
    rcases hx0.lt_or_gt with a0 | a0 <;> rcases hx1.lt_or_gt with a1 | a1
    · rw [if_pos a0, if_pos a1, sub_self] at hfx
      exact absurd rfl hfx
    · -- below the first graph and above the second
      refine ⟨true, hRmem true t' y hq' ⟨?_, by simp only [cond_true]; linarith [ht'.2]⟩ a1 a0⟩
      simp only [cond_true]
      by_contra hc
      rcases (not_lt.1 hc).eq_or_lt with e | e
      · exact absurd ((heq t').2 (by rw [e, Real.sin_pi])) (by linarith)
      rcases ht'.1.eq_or_lt with e' | e'
      · exact absurd ((heq t').2 (by
          rw [show t' - φ = 0 from sub_eq_zero.2 e'.symm, Real.sin_zero])) (by linarith)
      · linarith [(hlt t').2 (Real.sin_pos_of_pos_of_lt_pi (sub_pos.2 e') e)]
    · refine ⟨false, hRmem false t' y hq' ?_ a0 a1⟩
      have hpos := (hlt t').1 (a0.trans a1)
      simp only [cond_false, zero_add]
      refine ⟨lt_of_le_of_ne (sub_nonneg.2 ht'.1) fun e => ?_, ?_⟩
      · rw [show t' - φ = 0 from e.symm, Real.sin_zero] at hpos
        exact lt_irrefl _ hpos
      · by_contra hc
        have : Real.sin (t' - φ - Real.pi) ≥ 0 :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [not_lt.1 hc]) (by linarith [ht'.2])
        rw [Real.sin_sub_pi] at this
        linarith
    · rw [if_neg (lt_asymm a0), if_neg (lt_asymm a1), sub_self] at hfx
      exact absurd rfl hfx
  have hO : ∀ y ∈ range M.w, f y = 0 := by
    rintro _ ⟨m, rfl⟩
    exact h.bandDomain_eq_zero l ((hw m).2 l)
  have hconst : ∀ z ∉ (⋃ k, range (M.curve 1 k)) ∪ ⋃ k, range (M.curve 2 k),
      ∀ w ∈ connectedComponentIn ((⋃ k, range (M.curve 1 k)) ∪ ⋃ k, range (M.curve 2 k))ᶜ z,
        f w = f z := fun z hz w hw' =>
    isPreconnected_connectedComponentIn.constant
      (fun y hy => (continuousWithinAt_const (b := f y)).congr_of_eventuallyEq
        (nhdsWithin_le_nhds (hloc y (connectedComponentIn_subset _ _ hy))) rfl) hw'
      (mem_connectedComponentIn hz)
  have hmean : ∀ i j p, p ∈ range (M.curve 1 i) → p ∈ range (M.curve 2 j) →
      pointMeasureAt (range ∘ M.curve 1) (range ∘ M.curve 2) f p = 0 := by
    intro i j p hi hj
    obtain rfl := h.eq_of_mem_of_mem hi hj
    rw [(hside i i p hi hj).pointMeasureAt_eq (M.isCurveFamily_curve 1) (M.isCurveFamily_curve 2)
      hconst (mem_crossings.1 ((M.finite_inter (show (1 : Fin 4) ≠ 2 by decide)).mem_toFinset.2
        ⟨mem_iUnion.2 ⟨i, hi⟩, mem_iUnion.2 ⟨i, hj⟩⟩))]
    by_cases he : i = l.1
    · subst he; simp
    · simp [he]
  refine exists_isNullDomain (M.isCurveFamily_curve 1) (M.isCurveFamily_curve 2)
    (crosses_curve (by decide)) (crosses_curve (by decide)) hloc hO
    (fun i j p hi hj => ⟨_, hside i j p hi hj⟩) θ.2 (R := R) hRreg
    (fun s s' e => by cases s <;> cases s' <;> first | rfl | exact absurd e hRne |
      exact absurd e.symm hRne)
    (v := fun s => bif s then 1 else -1) hRv hcover (X := crossings M) (fun p => mem_crossings) ?_
  rw [h.pointMeasure_eq θ (ν := fun _ => 0) fun i p hi hj => hmean i i p hi hj,
    Finset.sum_eq_zero (f := fun p => pointMeasureAt (range ∘ M.curve 1) (range ∘ M.curve 2) f p)
      fun p hp => ?_]
  · simp [hRχ]
  · obtain ⟨hp1, hp2⟩ := (M.finite_inter (show (1 : Fin 4) ≠ 2 by decide)).mem_toFinset.1 hp
    obtain ⟨i, hi⟩ := mem_iUnion.1 hp1
    obtain ⟨j, hj⟩ := mem_iUnion.1 hp2
    exact hmean i j p hi hj

end SlideModel

end FloerAnalysis.HS
