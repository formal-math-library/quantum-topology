/-
Orientations of the strata of a complex along isotopies.
-/
import Canon.Lemmas.DecompositionSpace.BingWhitehead.Isotopy
import Canon.Lemmas.DefectTQFT.Bord.TopIso
import Canon.Lemmas.DefectTQFT.SmoothBord.IsoOrientation

/-!
# Orientations along isotopies

A homeomorphism of labelled complexes that keeps labels and orientations does so after an isotopy
that keeps the labels, if the strata have oriented charts where the isotopy moves.

## Main results

* `DefectTQFT.StratifiedComplex.IsTopIso.isOriented`: such a homeomorphism carries oriented charts
  to oriented charts.
* `DefectTQFT.StratifiedComplex.IsTopIso.trans_slice`: isotopies.
-/

open Set Filter Topology SignedModel DecompositionSpace OrientedStratified
open scoped Manifold unitInterval

universe u

namespace DefectTQFT.StratifiedComplex

variable {n c k : ℕ} {L : Fin (n + 1) → Type u} {P Q : StratifiedComplex L c}
  {Z : Type*} [TopologicalSpace Z] {f : Z → P.Space}
  {e : OpenPartialHomeomorph Z (SignedModel (fullSpace k))} {z : Z}

/-- A homeomorphism that keeps labels and orientations carries oriented charts to oriented
charts. -/
theorem IsTopIso.isOriented {g : P.Space ≃ₜ Q.Space} (hg : IsTopIso g) (hf : P.IsPart (k + c) f)
    (he : P.IsOriented f e) : Q.IsOriented (g ∘ f) e := by
  intro t ht htQ z hz hzt hi
  have hfQ := hf.comp g hg.labelAt_eq
  have hev : ∀ᶠ y in 𝓝 z, Q.support ((g ∘ f) y).1 = t := by
    filter_upwards [hfQ.eventually_support_eq (hzt ▸ htQ)] with y hy
    exact hy.trans hzt
  obtain ⟨U, q, hU, hzU, hc, hinj, hq⟩ := hfQ.exists_injOn_simplexCoords hz hi ht hev
  have hsnd : Tendsto (fun y => ((e y).2 : Fin k → ℝ)) (𝓝 z) (𝓝 (e z).2) :=
    (continuous_subtype_val.comp continuous_snd).continuousAt.comp (e.continuousAt hz)
  refine ⟨q, .of_frequently hU hc hinj hzU (hsnd.frequently ((((hf.frequently_isTop hz hi
    ).and_eventually ((eventually_fst_eq hz).and ((hsnd.eventually
      (isOpen_interior.eventually_mem hi)).and (hev.and (eventually_eventually_nhds.2 hq)))))).mono
        ?_)), hq⟩
  rintro y ⟨hy, ⟨hye, hyz⟩, hyi, hyt, hqy⟩
  obtain ⟨F, hF, hFw⟩ := hg.orientation (hf.card_eq hy) ht hy htQ (f y) rfl hyt
  obtain ⟨G, hG, hGw⟩ := he (hf.card_eq hy) hy y hye rfl hyi
  rw [hGw.self_of_nhds] at hF
  have h := (hG.comp hF).congr (eventuallyEq_of_chart hye hyi (g' := q) (by
    filter_upwards [hGw, hqy, hf.continuous.continuousAt.eventually hFw,
      hf.eventually_support_eq hy] with w h1 h2 h3 h4
    rw [Function.comp_apply, ← h1, ← h3 h4]
    exact h2))
  convert h using 1
  rw [← hyz, mul_comm (P.orient _) (e y).1, mul_assoc, ← mul_assoc (P.orient _),
    Int.units_mul_self, one_mul, mul_comm]

/-- Its inverse does so too. -/
theorem IsTopIso.isOriented_symm {g : P.Space ≃ₜ Q.Space} (hg : IsTopIso g) {f : Z → Q.Space}
    (hf : Q.IsPart (k + c) f) (he : Q.IsOriented f e) : P.IsOriented (g.symm ∘ f) e := by
  intro s hs hsP z hz hzs hi
  have hfP := hf.comp g.symm fun y => (hg.labelAt_eq _).symm.trans (by rw [g.apply_symm_apply])
  have hev : ∀ᶠ y in 𝓝 z, P.support ((g.symm ∘ f) y).1 = s := by
    filter_upwards [hfP.eventually_support_eq (hzs ▸ hsP)] with y hy
    exact hy.trans hzs
  obtain ⟨U, q, hU, hzU, hc, hinj, hq⟩ := hfP.exists_injOn_simplexCoords hz hi hs hev
  have hsnd : Tendsto (fun y => ((e y).2 : Fin k → ℝ)) (𝓝 z) (𝓝 (e z).2) :=
    (continuous_subtype_val.comp continuous_snd).continuousAt.comp (e.continuousAt hz)
  refine ⟨q, .of_frequently hU hc hinj hzU (hsnd.frequently ((((hf.frequently_isTop hz hi
    ).and_eventually ((eventually_fst_eq hz).and ((hsnd.eventually ((hU.inter
      isOpen_interior).eventually_mem ⟨hzU, hi⟩)).and ((eventually_eventually_nhds.2 hev).and
        (eventually_eventually_nhds.2 hq)))))).mono ?_)), hq⟩
  rintro y ⟨hy, ⟨hye, hyz⟩, ⟨hyU, hyi⟩, hys, hqy⟩
  obtain ⟨τ, hτ⟩ := exists_hasLocalDegree hU hc hinj hyU
  have hgf : g ((g.symm ∘ f) y) = f y := g.apply_symm_apply _
  obtain ⟨F, hF, hFw⟩ := hg.orientation hs (hf.card_eq hy) hsP hy ((g.symm ∘ f) y)
    hys.self_of_nhds (by rw [hgf])
  obtain ⟨G, hG, hGw⟩ := he (hf.card_eq hy) hy y hye rfl hyi
  rw [hqy.self_of_nhds] at hF
  have h := hG.unique ((hτ.comp hF).congr (eventuallyEq_of_chart hye hyi (by
    filter_upwards [hGw, hqy, hfP.continuous.continuousAt.eventually hFw, hys] with w h1 h2 h3 h4
    rw [Function.comp_apply, ← h2, ← h3 h4, ← h1]
    exact congrArg (fun v : Q.Space => simplexCoords _ v.1) (g.apply_symm_apply _))))
  have key : ∀ a b c d : ℤˣ, a * b = d * (c * a) → c * b = d := by decide
  rwa [← hyz, key _ _ _ _ h]

/-- A map that carries an oriented chart to an oriented chart keeps the orientation. -/
theorem exists_hasLocalDegree_of_isOriented (hf : P.IsPart (k + c) f) (he : P.IsOriented f e)
    {g : P.Space → Q.Space} (hg : Q.IsOriented (g ∘ f) e) (hz : z ∈ e.source) {s t : Finset ℕ}
    (hs : s.card = k + 1) (ht : t.card = k + 1) (hsP : P.IsTop s) (htQ : Q.IsTop t)
    (hzs : P.support (f z).1 = s) (hzt : Q.support (g (f z)).1 = t) :
    ∃ F, HasLocalDegree (P.orient s * Q.orient t) F (simplexCoords hs (f z).1) ∧
      ∀ᶠ y in 𝓝 (f z), P.support y.1 = s → simplexCoords ht (g y).1 = F (simplexCoords hs y.1) := by
  have hi : ((e z).2 : Fin k → ℝ) ∈ interior (fullSpace k) := by simp [fullSpace]
  obtain ⟨U, q, hU, hzU, hc, hinj, hq⟩ := hf.exists_injOn_simplexCoords hz hi hs (by
    filter_upwards [hf.eventually_support_eq (hzs ▸ hsP)] with y hy
    exact hy.trans hzs)
  have h1 := he.hasLocalDegree hs hsP hz hi hzs hq
  obtain ⟨G, hG, hGw⟩ := hg ht htQ z hz hzt hi
  obtain ⟨K, hKU, rfl⟩ := exists_openPartialHomeomorph hU hc hinj
  have hzK : ((e z).2 : Fin k → ℝ) ∈ K.source := hKU ▸ hzU
  have h2 := h1.of_leftInverse (k := K.symm) (K.left_inv hzK)
    (by
      filter_upwards [K.open_target.mem_nhds (K.map_source hzK)] with v hv
      exact K.symm.continuousAt hv)
    (by
      filter_upwards [K.open_target.mem_nhds (K.map_source hzK)] with v hv
      exact K.right_inv hv)
  rw [← hq.self_of_nhds] at h2
  refine ⟨G ∘ K.symm, ?_, ?_⟩
  · rw [← K.left_inv hzK, ← hq.self_of_nhds] at hG
    convert h2.comp hG using 1
    rw [mul_comm (Q.orient t), mul_assoc, ← mul_assoc (e z).1, Int.units_mul_self, one_mul]
  · have h3 : ∀ᶠ w in 𝓝 z, simplexCoords ht (g (f w)).1 =
        (G ∘ K.symm) (simplexCoords hs (f w).1) := by
      filter_upwards [hq, hGw, ((continuous_subtype_val.comp continuous_snd).continuousAt.comp
        (e.continuousAt hz)).eventually (K.open_source.mem_nhds hzK)] with w h4 h5 h6
      exact h5.trans (congrArg G ((congrArg K.symm h4).trans (K.left_inv h6)).symm)
    have h4 := hf.isOpenEmbedding.isOpenMap.image_mem_nhds h3
    rw [nhds_induced, mem_comap] at h4
    obtain ⟨V, hV, hVs⟩ := h4
    filter_upwards [hV] with y hy hys
    obtain ⟨x, hx, hxc⟩ := hsP
    have hyi : y ∈ P.indexSet (k + c) := ⟨x, by rw [labelAt, hys, hx], by omega⟩
    obtain ⟨w, hw, hwy⟩ := hVs (show (⟨y, hyi⟩ : P.indexSet (k + c)) ∈ _ from hy)
    obtain rfl : f w = y := congrArg Subtype.val hwy
    exact hw

/-- A chart restricted to an open part is oriented. -/
theorem IsOriented.comp_isOpenEmbedding (he : P.IsOriented f e) {Y : Type*} [TopologicalSpace Y]
    [Nonempty Y] {ι : Y → Z} (hι : IsOpenEmbedding ι) :
    P.IsOriented (f ∘ ι) (hι.toOpenPartialHomeomorph ι ≫ₕ e) := by
  intro s hs hsP y hy hys hi
  obtain ⟨g, hg, hgw⟩ := he hs hsP (ι y) hy.2 hys hi
  exact ⟨g, hg, hι.continuous.continuousAt.eventually hgw⟩

/-- An isotopy that keeps the labels carries oriented charts to oriented charts. -/
theorem isOriented_slice {U : Set Q.Space} (Φ : SupportedIsotopy Q.Space U)
    (hΦ : ∀ t y, Q.labelAt (Φ.slice t y) = Q.labelAt y)
    (hQ : ∀ y : Q.indexSet (k + c), y.1 ∈ closure U →
      ∃ e : OpenPartialHomeomorph (Q.indexSet (k + c)) (SignedModel (fullSpace k)),
        y ∈ e.source ∧ Q.IsOriented Subtype.val e)
    {e : OpenPartialHomeomorph (Q.indexSet (k + c)) (SignedModel (fullSpace k))}
    (he : Q.IsOriented Subtype.val e) (t : I) :
    Q.IsOriented (fun y : Q.indexSet (k + c) => Φ.slice t y) e := by
  let O : Set (Q.indexSet (k + c)) :=
    {y | ∃ e : OpenPartialHomeomorph (Q.indexSet (k + c)) (SignedModel (fullSpace k)),
      y ∈ e.source ∧ Q.IsOriented Subtype.val e}
  have hO : IsOpen O := isOpen_iff_mem_nhds.2 fun y ⟨d, hy, hd⟩ =>
    mem_of_superset (d.open_source.mem_nhds hy) fun z hz => ⟨d, hz, hd⟩
  have hpart : Q.IsPart (k + c) fun y : O => y.1.1 :=
    ⟨fun y => y.1.2, hO.isOpenEmbedding_subtypeVal⟩
  have hidx : ∀ s (y : Q.indexSet (k + c)), Φ.slice s y ∈ Q.indexSet (k + c) := fun s y => by
    simpa only [indexSet, mem_ofPred_eq, hΦ] using y.2
  have hfix : ∀ s (y : Q.indexSet (k + c)), y ∈ O → (⟨_, hidx s y⟩ : Q.indexSet (k + c)) ∈ O := by
    intro s y hy
    by_cases hyU : y.1 ∈ U
    · refine hQ _ (subset_closure (by_contra fun h => h ?_))
      have h' : Φ.slice s y = y.1 := (Φ.slice s).injective (Φ.slice_of_notMem s h)
      exact (congrArg (· ∈ U) h').mpr hyU
    · have h : (⟨_, hidx s y⟩ : Q.indexSet (k + c)) = y := Subtype.ext (Φ.slice_of_notMem s hyU)
      rwa [h]
  let T : I → O → O := fun s y => ⟨⟨_, hidx s y.1⟩, hfix s y.1 y.2⟩
  have hT : Continuous fun p : I × O => T p.1 p.2 :=
    ((Φ.track.continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp
      (continuous_subtype_val.comp continuous_snd)))).snd.subtype_mk _).subtype_mk _
  let a : MaximalAtlas (degreeGroupoid (fullSpace k)) O := .generate
    {d | Q.IsOriented (fun y : O => y.1.1) d}
    (fun y => by
      obtain ⟨d, hy, hd⟩ := y.2
      have : Nonempty O := ⟨y⟩
      exact ⟨_, IsOriented.comp_isOpenEmbedding hd hO.isOpenEmbedding_subtypeVal, trivial, hy⟩)
    fun d hd d' hd' => IsOriented.symm_trans_mem hpart hd hd' fun p _ =>
      iff_of_true (by simp [fullSpace]) (by simp [fullSpace])
  have hiso := MaximalAtlas.isIsoAt_isotopy a hT (fun s y y' h => Subtype.ext (Subtype.ext
    ((Φ.slice s).injective (congrArg (fun z : O => z.1.1) h)))) fun y => Subtype.ext (Subtype.ext
      (Φ.slice_zero _))
  intro s hs hsQ y hy hys hi
  have hyO : y ∈ O := ⟨e, hy, he⟩
  have : Nonempty O := ⟨⟨y, hyO⟩⟩
  have hι := hO.isOpenEmbedding_subtypeVal
  obtain ⟨d, hyd, hd⟩ := (T t ⟨y, hyO⟩).2
  have hmem : ∀ {d : OpenPartialHomeomorph (Q.indexSet (k + c)) (SignedModel (fullSpace k))},
      Q.IsOriented Subtype.val d → (hι.toOpenPartialHomeomorph _ ≫ₕ d) ∈ a.charts := fun hd =>
    MaximalAtlas.subset_generate (G := degreeGroupoid (fullSpace k)) _ _
      (IsOriented.comp_isOpenEmbedding hd hι)
  obtain ⟨g, hg, hgw⟩ := hd hs hsQ _ hyd hys (by simp [fullSpace])
  let R := MaximalAtlas.readIn (hι.toOpenPartialHomeomorph _ ≫ₕ e)
    (hι.toOpenPartialHomeomorph _ ≫ₕ d) (e y).1 (T t)
  have h : HasLocalDegree ((e y).1 * (d (T t ⟨y, hyO⟩).1).1) R (e y).2 :=
    (hiso t ⟨y, hyO⟩).hasLocalDegree (hmem he) ⟨trivial, hy⟩ (hmem hd) ⟨trivial, hyd⟩
  have hRw : ∀ w (hw : w ∈ O), w ∈ e.source → (e w).1 = (e y).1 →
      R (e w).2 = (d (T t ⟨w, hw⟩).1).2 := by
    intro w hw hwe hwy
    have h1 : (hι.toOpenPartialHomeomorph _ ≫ₕ e).symm ((e y).1, ⟨(e w).2, trivial⟩) = ⟨w, hw⟩ := by
      rw [← hwy]
      exact (hι.toOpenPartialHomeomorph _ ≫ₕ e).left_inv (x := ⟨w, hw⟩) ⟨trivial, hwe⟩
    exact congrArg (fun z : O => ((d (T t z).1).2 : Fin k → ℝ)) h1
  refine ⟨g ∘ R, ?_, ?_⟩
  · rw [← hRw y hyO hy rfl] at hg
    convert h.comp hg using 1
    rw [mul_mul_mul_comm, Int.units_mul_self, mul_one, mul_comm]
  · have hcont : ContinuousAt (fun w => (⟨_, hidx t w⟩ : Q.indexSet (k + c))) y :=
      (((Φ.slice t).continuous.comp continuous_subtype_val).subtype_mk _).continuousAt
    filter_upwards [hcont.eventually hgw, hO.mem_nhds hyO, eventually_fst_eq hy] with w hw hwO hwe
    rw [Function.comp_apply, hRw w hwO hwe.1 hwe.2]
    exact hw

/-- **Orientations along isotopies.**  A homeomorphism that keeps labels and orientations does so
after an isotopy that keeps the labels and moves only points with oriented charts. -/
theorem IsTopIso.trans_slice {g : P.Space ≃ₜ Q.Space} (hg : IsTopIso g) {U : Set Q.Space}
    (hQ : ∀ k, ∀ y : Q.indexSet (k + c), y.1 ∈ closure U →
      ∃ e : OpenPartialHomeomorph (Q.indexSet (k + c)) (SignedModel (fullSpace k)),
        y ∈ e.source ∧ Q.IsOriented Subtype.val e) (Φ : SupportedIsotopy Q.Space U)
    (hΦ : ∀ t y, Q.labelAt (Φ.slice t y) = Q.labelAt y) (t : I) :
    IsTopIso (g.trans (Φ.slice t)) where
  labelAt_eq x := (hΦ t _).trans (hg.labelAt_eq x)
  orientation {k s t'} hs ht hsP htQ x hx hy := by
    by_cases hU : g x ∈ closure U
    · obtain ⟨y, hy', hyk⟩ := id hsP
      have hgx : g x ∈ Q.indexSet (k + c) := ⟨y, by rw [hg.labelAt_eq, labelAt, hx, hy'], by omega⟩
      obtain ⟨e, he, heo⟩ := hQ k ⟨g x, hgx⟩ hU
      have hpart : Q.IsPart (k + c) (Subtype.val : Q.indexSet (k + c) → Q.Space) :=
        ⟨fun y => y.2, (Homeomorph.refl _).isOpenEmbedding⟩
      have hgf : (g.trans (Φ.slice t)) ∘ (g.symm ∘ (Subtype.val : Q.indexSet (k + c) → Q.Space)) =
          fun y => Φ.slice t y.1 := funext fun y => congrArg (Φ.slice t) (g.apply_symm_apply _)
      have hx' : (g.symm ∘ (Subtype.val : Q.indexSet (k + c) → Q.Space)) ⟨g x, hgx⟩ = x :=
        g.symm_apply_apply x
      have h := exists_hasLocalDegree_of_isOriented (s := s) (t := t') (z := ⟨g x, hgx⟩)
        (hpart.comp g.symm fun y => (hg.labelAt_eq _).symm.trans (by rw [g.apply_symm_apply]))
        (hg.isOriented_symm hpart heo) (g := g.trans (Φ.slice t))
        (hgf ▸ isOriented_slice Φ hΦ (hQ k) heo t) he hs ht hsP htQ (by rw [hx', hx])
        (by rw [hx', hy])
      rwa [hx'] at h
    · have hfix : ∀ᶠ y in 𝓝 (g x), Φ.slice t y = y := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hU] with y hyU
        exact Φ.slice_of_notMem t fun h => hyU (subset_closure h)
      obtain ⟨F, hF, hFy⟩ := hg.orientation hs ht hsP htQ x hx
        ((congrArg (fun y : Q.Space => Q.support y.1) hfix.self_of_nhds).symm.trans hy)
      refine ⟨F, hF, ?_⟩
      filter_upwards [hFy, g.continuous.continuousAt.eventually hfix] with y h1 h2 h3
      rw [← h1 h3]
      exact congrArg (fun y : Q.Space => simplexCoords ht y.1) h2

end DefectTQFT.StratifiedComplex
