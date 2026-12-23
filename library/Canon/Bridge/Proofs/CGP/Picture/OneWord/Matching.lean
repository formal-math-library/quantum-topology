import Canon.Bridge.Proofs.CGP.Picture.OneWord.Agreement
import Canon.Other.Proofs.Lemmas.Skein.CircleLift
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Incidence
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.Replace
import Canon.Other.Proofs.Manifold.EmbeddedRibbonGraph.Isotopy

/-!
# Matching the pieces of two graphs with agreeing pictures

When the pictures of two closed graphs in space agree, the correspondence of points carries
strands onto strands, as it is a homeomorphism between the two sets of points of ribbons and
takes places of coupons to places of coupons, and it does so along continuous increasing changes
of parameter, as corresponding points run in one vertical direction.

## Main definitions

* `Canon.Skein.OneWord.Matching`

## Main results

* `Canon.Skein.OneWord.Agrees.exists_matching`
-/

noncomputable section

open Set Function Filter
open scoped Manifold Topology ContDiff

namespace Canon.Skein.OneWord

open RibbonTangle (Space Tangle speed contDiffOn_curve periodic_curve sameParam_of_curve_eq
  speed_eq_derivWithin)

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {G G' : Tangle κ Coupon} {g : ℝ → ℝ} {a b a' b' : ℝ} {R : Set (Space × Space)}
  {C : Set (CouponPair κ Coupon)}

/-- Strands, coupons and increasing parameters of `G'` for those of `G`, with corresponding
points. -/
structure Matching (G G' : Tangle κ Coupon) (R : Set (Space × Space))
    (C : Set (CouponPair κ Coupon)) where
  /-- The circles. -/
  eL : Fin G.numLoops ≃ Fin G'.numLoops
  /-- The arcs. -/
  eE : Fin G.numEdges ≃ Fin G'.numEdges
  /-- The coupons. -/
  eC : Fin G.numCoupons ≃ Fin G'.numCoupons
  loopColour : ∀ i, G'.loopColour (eL i) = G.loopColour i
  edgeColour : ∀ i, G'.edgeColour (eE i) = G.edgeColour i
  label : ∀ c, G'.label (eC c) = G.label c
  /-- The parameters. -/
  param : G.Strand → ℝ → ℝ
  continuousOn : ∀ e, ContinuousOn (param e) (G.domain e)
  strictMonoOn : ∀ e, StrictMonoOn (param e) (G.domain e)
  mapsTo : ∀ e, MapsTo (param e) (G.domain e) (G'.domain (Sum.map eL eE e))
  add_one : ∀ i t, param (.inl i) (t + 1) = param (.inl i) t + 1
  param_zero : ∀ i, param (.inr i) 0 = 0
  param_one : ∀ i, param (.inr i) 1 = 1
  pairs : ∀ e, ∀ t ∈ G.domain e,
    (G.curve e t, G'.curve (Sum.map eL eE e) (param e t)) ∈ R
  coupon : ∀ c, ∃ d ∈ C, d.label = G.label c ∧ EqOn (G.coupon c) d.point (Icc 0 1) ∧
    EqOn (G'.coupon (eC c)) d.point' (Icc 0 1)

section Analysis

/-- Where the derivative is positive a function is larger just after and smaller just before. -/
lemma eventually_lt_of_deriv_pos {f : ℝ → ℝ} {v x : ℝ} (hf : HasDerivAt f v x) (hv : 0 < v) :
    (∀ᶠ u in 𝓝[>] x, f x < f u) ∧ ∀ᶠ u in 𝓝[<] x, f u < f x := by
  have h := (hasDerivAt_iff_tendsto_slope.1 hf).eventually (lt_mem_nhds hv)
  have h1 : ∀ᶠ u in 𝓝[>] x, 0 < slope f x u := h.filter_mono (nhdsGT_le_nhdsNE x)
  have h2 : ∀ᶠ u in 𝓝[<] x, 0 < slope f x u := h.filter_mono (nhdsLT_le_nhdsNE x)
  constructor
  · filter_upwards [h1, self_mem_nhdsWithin] with u hu hxu
    rw [slope_def_field] at hu
    exact sub_pos.1 ((div_pos_iff_of_pos_right (sub_pos.2 hxu)).1 hu)
  · filter_upwards [h2, self_mem_nhdsWithin] with u hu hxu
    rw [slope_def_field] at hu
    rcases div_pos_iff.1 hu with ⟨-, h⟩ | ⟨h, -⟩
    · exact absurd h (not_lt.2 (sub_nonpos.2 hxu.le))
    · exact sub_neg.1 h

/-- A function given on each point through a parameter in a compact set, where the parametrisation
separates its values, is continuous when the points are. -/
lemma continuousOn_of_factor {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [T2Space Y] {K : Set ℝ} (hK : IsCompact K) {γ : ℝ → Y} {q : ℝ → Z}
    (hγ : ContinuousOn γ K) (hq : ContinuousOn q K)
    (hsep : ∀ u ∈ K, ∀ v ∈ K, γ u = γ v → q u = q v) {S : Set X} {h : X → Y} {G : X → Z}
    (hh : ContinuousOn h S) (hS : ∀ s ∈ S, ∃ u ∈ K, γ u = h s ∧ q u = G s) :
    ContinuousOn G S := by
  refine continuousOn_iff_isClosed.2 fun F hF => ?_
  obtain ⟨W, hW, hWK⟩ := continuousOn_iff_isClosed.1 hq F hF
  have hcl : IsClosed (γ '' (K ∩ q ⁻¹' F)) := by
    rw [inter_comm, hWK, inter_comm]
    exact ((hK.inter_right hW).image_of_continuousOn (hγ.mono inter_subset_left)).isClosed
  obtain ⟨V, hV, hVS⟩ := continuousOn_iff_isClosed.1 hh _ hcl
  refine ⟨V, hV, ?_⟩
  rw [← hVS]
  ext s
  simp only [mem_inter_iff, mem_preimage, mem_image]
  constructor
  · rintro ⟨hs, hsS⟩
    obtain ⟨u, hu, hγu, hqu⟩ := hS s hsS
    exact ⟨⟨u, ⟨hu, hqu ▸ hs⟩, hγu⟩, hsS⟩
  · rintro ⟨⟨v, ⟨hv, hvF⟩, hγv⟩, hsS⟩
    obtain ⟨u, hu, hγu, hqu⟩ := hS s hsS
    rw [hsep v hv u hu (hγv.trans hγu.symm), hqu] at hvF
    exact ⟨hvF, hsS⟩

end Analysis

section Strands

variable (G) in
/-- The points of a strand. -/
def strandSet (e : G.Strand) : Set Space := G.curve e '' G.domain e

lemma mem_ribbonSet_ofGraph {z : Space} :
    z ∈ (RibbonPicture.ofGraph G).ribbonSet ↔ ∃ e, z ∈ strandSet G e := by
  constructor
  · rintro ⟨d, ⟨e, t, ht, r, -, rfl⟩, rfl⟩
    exact ⟨e, t, ht, rfl⟩
  · rintro ⟨e, t, ht, rfl⟩
    exact ⟨_, ⟨e, t, ht, 1, one_pos, rfl⟩, rfl⟩

lemma strandSet_loop (i : Fin G.numLoops) :
    strandSet G (.inl i) = G.curve (.inl i) '' Icc 0 1 := by
  have := (periodic_curve G i).image_Icc one_pos 0
  rw [zero_add] at this
  exact image_univ.trans this.symm

lemma isCompact_strandSet (e : G.Strand) : IsCompact (strandSet G e) := by
  rcases e with i | i
  · rw [strandSet_loop]
    exact isCompact_Icc.image_of_continuousOn
      ((contDiffOn_curve G (.inl i)).continuousOn.mono (subset_univ _))
  · exact isCompact_Icc.image_of_continuousOn (contDiffOn_curve G (.inr i)).continuousOn

lemma strand_eq_of_mem {z : Space} {e e' : G.Strand} (h : z ∈ strandSet G e)
    (h' : z ∈ strandSet G e') : e = e' := by
  obtain ⟨t, ht, rfl⟩ := h
  obtain ⟨u, hu, he⟩ := h'
  exact (sameParam_of_curve_eq G (a := (e, t)) (b := (e', u)) ht hu he.symm).1

lemma isPreconnected_domain (e : G.Strand) : IsPreconnected (G.domain e) := by
  rcases e with i | i
  · exact isPreconnected_univ
  · exact isPreconnected_Icc

/-- A continuous image of a strand in the points of the strands of a graph lies on one strand. -/
lemma exists_strand_mapsTo {e : G.Strand} {h : ℝ → Space} (hh : ContinuousOn h (G.domain e))
    (hmem : ∀ t ∈ G.domain e, ∃ e', h t ∈ strandSet G' e') :
    ∃ e', MapsTo h (G.domain e) (strandSet G' e') := by
  have h0 : (0 : ℝ) ∈ G.domain e := by
    rcases e with i | i <;> simp [EmbeddedRibbonGraph.domain]
  obtain ⟨e', he'⟩ := hmem 0 h0
  refine ⟨e', mapsTo_iff_image_subset.2 ?_⟩
  refine (isPreconnected_iff_subset_of_disjoint_closed.1 ((isPreconnected_domain e).image h hh)
    (strandSet G' e') (⋃ e'' ∈ ({e'}ᶜ : Set G'.Strand), strandSet G' e'')
    (isCompact_strandSet e').isClosed
    ((toFinite _).isClosed_biUnion fun e'' _ => (isCompact_strandSet e'').isClosed)
    ?_ ?_).resolve_right
      fun hs => ?_
  · rintro _ ⟨t, ht, rfl⟩
    obtain ⟨e'', he''⟩ := hmem t ht
    by_cases hee : e'' = e'
    · exact .inl (hee ▸ he'')
    · exact .inr (mem_biUnion hee he'')
  · refine eq_empty_of_forall_notMem fun z ⟨_, hz, hz'⟩ => ?_
    obtain ⟨e'', hne, hz''⟩ := mem_iUnion₂.1 hz'
    exact hne (strand_eq_of_mem hz'' hz)
  · obtain ⟨e'', hne, he''⟩ := mem_iUnion₂.1 (hs (mem_image_of_mem h h0))
    exact hne (strand_eq_of_mem he'' he')

/-- The points of the places of the coupons of a graph. -/
def placeSet (G : Tangle κ Coupon) : Set Space :=
  ⋃ c, G.coupon c '' range (G.label c).portPoint

/-- In a graph without free ends the ends of arcs are the places of coupons. -/
lemma mem_placeSet_iff (h : G.numEnds = 0) {z : Space} :
    z ∈ placeSet G ↔ ∃ (i : Fin G.numEdges) (b : Fin 2),
      z = G.curve (.inr i) ((b : ℕ) : ℝ) := by
  simp only [placeSet, mem_iUnion, mem_image, exists_range_iff]
  constructor
  · rintro ⟨c, q, rfl⟩
    obtain ⟨⟨i, b⟩, hq⟩ := G.endpoint.surjective (Sum.inl ⟨c, q⟩)
    exact ⟨i, b, (G.attached i b c q hq).2.2.1.symm⟩
  · rintro ⟨i, b, rfl⟩
    obtain ⟨⟨c, q⟩, hx⟩ := G.exists_endpoint_eq_inl h (i, b)
    exact ⟨c, q, (G.attached i b c q hx).2.2.1.symm⟩

/-- A closed graph's arc reaches a place, a circle none. -/
lemma exists_mem_placeSet_iff (h : G.numEnds = 0) (e : G.Strand) :
    (∃ z ∈ strandSet G e, z ∈ placeSet G) ↔ ∃ i, e = .inr i := by
  simp only [mem_placeSet_iff h]
  constructor
  · rintro ⟨z, hz, i, b, rfl⟩
    exact ⟨i, strand_eq_of_mem hz ⟨_, arcEnd_mem_Icc b, rfl⟩⟩
  · rintro ⟨i, rfl⟩
    exact ⟨_, ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩, i, 0, by simp⟩

/-- The height of a strand has the vertical velocity as derivative inside its parameters. -/
lemma hasDerivAt_height {e : G.Strand} {t : ℝ} (ht : t ∈ interior (G.domain e)) :
    HasDerivAt (fun u => G.curve e u 1) (speed G e t 1) t := by
  have hn : G.domain e ∈ 𝓝 t := mem_interior_iff_mem_nhds.1 ht
  have hd : HasDerivAt (G.curve e) (speed G e t) t := by
    rw [speed_eq_derivWithin, derivWithin_of_mem_nhds hn]
    exact (((contDiffOn_curve G e).contDiffAt hn).differentiableAt (by simp)).hasDerivAt
  exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt t hd

end Strands

section Correspondence

variable (hA : Agrees (RibbonPicture.ofGraph G) (RibbonPicture.ofGraph G') g a b a' b' R C)
include hA

lemma Agrees.right_unique {z w w' : Space} (h : (z, w) ∈ R) (h' : (z, w') ∈ R) : w = w' :=
  by_contra fun hne =>
    (hA.order _ h _ h' (fun e => hne (Prod.ext_iff.1 e).2) rfl).ne_left rfl

lemma Agrees.left_unique {z z' w : Space} (h : (z, w) ∈ R) (h' : (z', w) ∈ R) : z = z' :=
  by_contra fun hne => (hA.order _ h _ h' (fun e => hne (Prod.ext_iff.1 e).1)
    (hA.strictMonoOn.injOn (hA.mem _ h).2.2.1 (hA.mem _ h').2.2.1
      ((hA.mem _ h).2.2.2.symm.trans (hA.mem _ h').2.2.2))).ne_right rfl

omit hA in
/-- A compact relation that is single-valued is continuous on the set where it is defined. -/
lemma exists_continuous_selection {Q : Set (Space × Space)} (hQ : IsCompact Q) {K : Set Space}
    (hdef : ∀ z ∈ K, ∃ w, (z, w) ∈ Q)
    (huniq : ∀ z w w', (z, w) ∈ Q → (z, w') ∈ Q → w = w') :
    ∃ f : Space → Space, ContinuousOn f K ∧ ∀ z ∈ K, (z, f z) ∈ Q := by
  classical
  let f : Space → Space := fun z => if h : ∃ w, (z, w) ∈ Q then h.choose else 0
  have hf : ∀ z ∈ K, (z, f z) ∈ Q := fun z hz => by
    simp only [f, dif_pos (hdef z hz)]
    exact (hdef z hz).choose_spec
  refine ⟨f, continuousOn_iff_isClosed.2 fun F hF => ⟨Prod.fst '' (Q ∩ univ ×ˢ F),
    ((hQ.inter_right (isClosed_univ.prod hF)).image continuous_fst).isClosed, ?_⟩, hf⟩
  ext z
  constructor
  · rintro ⟨hz, hzK⟩
    exact ⟨⟨(z, f z), ⟨hf z hzK, trivial, hz⟩, rfl⟩, hzK⟩
  · rintro ⟨⟨⟨z', w⟩, ⟨hQw, -, hw⟩, rfl⟩, hzK⟩
    refine ⟨?_, hzK⟩
    show f z' ∈ F
    rw [huniq _ _ _ (hf z' hzK) hQw]
    exact hw

/-- The correspondence carries each strand into one strand, in both directions. -/
lemma Agrees.exists_strandEquiv :
    ∃ σ : G.Strand ≃ G'.Strand, ∀ e,
      (∀ z ∈ strandSet G e, ∃ w ∈ strandSet G' (σ e), (z, w) ∈ R) ∧
      ∀ w ∈ strandSet G' (σ e), ∃ z ∈ strandSet G e, (z, w) ∈ R := by
  obtain ⟨f, hf, hfR⟩ := exists_continuous_selection hA.isCompact (hA.covered)
    fun _ _ _ => hA.right_unique
  obtain ⟨f', hf', hfR'⟩ := exists_continuous_selection (Q := Prod.swap '' R)
    (K := (RibbonPicture.ofGraph G').ribbonSet) (hA.isCompact.image continuous_swap)
    (fun w hw => by
      obtain ⟨z, hz⟩ := hA.covered' w hw
      exact ⟨z, (z, w), hz, rfl⟩)
    (by
      rintro w z z' ⟨⟨p, q⟩, hp, e⟩ ⟨⟨p', q'⟩, hp', e'⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
      obtain ⟨e1, rfl⟩ := Prod.ext_iff.1 e'
      simp only [Prod.swap_prod_mk] at e1
      subst e1
      exact hA.left_unique hp hp')
  have mem : ∀ {H : Tangle κ Coupon} (e : H.Strand) {t}, t ∈ H.domain e →
      H.curve e t ∈ (RibbonPicture.ofGraph H).ribbonSet :=
    fun e t ht => mem_ribbonSet_ofGraph.2 ⟨e, t, ht, rfl⟩
  have hswap : ∀ w ∈ (RibbonPicture.ofGraph G').ribbonSet, (f' w, w) ∈ R := fun w hw => by
    obtain ⟨⟨p, q⟩, hp, e⟩ := hfR' w hw
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    rwa [← (show q = w from e1), ← (show p = f' q from e2.trans (congrArg f' e1.symm))]
  choose σ hσ using fun e => exists_strand_mapsTo (G := G) (G' := G') (e := e)
    (h := fun t => f (G.curve e t))
    (hf.comp (contDiffOn_curve G e).continuousOn fun t ht => mem e ht)
    fun t ht => mem_ribbonSet_ofGraph.1 (hA.mem _ (hfR _ (mem e ht))).2.1
  choose τ hτ using fun e => exists_strand_mapsTo (G := G') (G' := G) (e := e)
    (h := fun t => f' (G'.curve e t))
    (hf'.comp (contDiffOn_curve G' e).continuousOn fun t ht => mem e ht)
    fun t ht => mem_ribbonSet_ofGraph.1 (hA.mem _ (hswap _ (mem e ht))).1
  have fwd : ∀ e, ∀ z ∈ strandSet G e, ∃ w ∈ strandSet G' (σ e), (z, w) ∈ R := by
    rintro e _ ⟨t, ht, rfl⟩
    exact ⟨_, hσ e ht, hfR _ (mem e ht)⟩
  have bwd : ∀ e, ∀ w ∈ strandSet G' e, ∃ z ∈ strandSet G (τ e), (z, w) ∈ R := by
    rintro e _ ⟨t, ht, rfl⟩
    exact ⟨_, hτ e ht, hswap _ (mem e ht)⟩
  have h0 : ∀ {H : Tangle κ Coupon} (e : H.Strand), (0 : ℝ) ∈ H.domain e := fun e => by
    rcases e with i | i <;> simp [EmbeddedRibbonGraph.domain]
  have inv : ∀ e, τ (σ e) = e := fun e => by
    obtain ⟨w, hw, hR⟩ := fwd e _ ⟨0, h0 e, rfl⟩
    obtain ⟨z, hz, hR'⟩ := bwd _ w hw
    exact strand_eq_of_mem (hA.left_unique hR hR' ▸ hz) ⟨0, h0 e, rfl⟩
  have inv' : ∀ e, σ (τ e) = e := fun e => by
    obtain ⟨z, hz, hR⟩ := bwd e _ ⟨0, h0 e, rfl⟩
    obtain ⟨w, hw, hR'⟩ := fwd _ z hz
    exact strand_eq_of_mem (hA.right_unique hR hR' ▸ hw) ⟨0, h0 e, rfl⟩
  exact ⟨⟨σ, τ, inv, inv'⟩, fun e => ⟨fwd e, fun w hw => inv e ▸ bwd (σ e) w hw⟩⟩

/-- The coupons of agreeing pictures of graphs correspond. -/
lemma Agrees.exists_couponEquiv :
    ∃ (eC : Fin G.numCoupons ≃ Fin G'.numCoupons),
      (∀ c, G'.label (eC c) = G.label c) ∧ ∀ c, ∃ d ∈ C, d.label = G.label c ∧
        EqOn (G.coupon c) d.point (Icc 0 1) ∧ EqOn (G'.coupon (eC c)) d.point' (Icc 0 1) := by
  have h1 : ∀ c, ∃ d ∈ C, d.label = G.label c ∧ EqOn (G.coupon c) d.point (Icc 0 1) := fun c => by
    obtain ⟨d, hd, e⟩ := hA.coupons.subset (⟨c, rfl⟩ :
      ((fun p : Icc (0 : ℝ × ℝ) 1 => G.coupon c p), G.label c) ∈
        (RibbonPicture.ofGraph G).coupons)
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    exact ⟨d, hd, e2, fun p hp => (congrFun e1 ⟨p, hp⟩).symm⟩
  have h2 : ∀ c, ∃ d ∈ C, d.label = G'.label c ∧ EqOn (G'.coupon c) d.point' (Icc 0 1) :=
    fun c => by
      obtain ⟨d, hd, e⟩ := hA.coupons'.subset (⟨c, rfl⟩ :
        ((fun p : Icc (0 : ℝ × ℝ) 1 => G'.coupon c p), G'.label c) ∈
          (RibbonPicture.ofGraph G').coupons)
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
      exact ⟨d, hd, e2, fun p hp => (congrFun e1 ⟨p, hp⟩).symm⟩
  have i1 : ∀ d ∈ C, ∃! c, EqOn (G.coupon c) d.point (Icc 0 1) := fun d hd => by
    obtain ⟨c, e⟩ := (hA.coupons.symm ▸ mem_image_of_mem _ hd :
      d.src ∈ (RibbonPicture.ofGraph G).coupons)
    have e' : EqOn (G.coupon c) d.point (Icc 0 1) :=
      fun p hp => congrFun (Prod.ext_iff.1 e).1 ⟨p, hp⟩
    refine ⟨c, e', fun c' h => ?_⟩
    have h0 : (0 : ℝ × ℝ) ∈ Icc (0 : ℝ × ℝ) 1 := left_mem_Icc.2 zero_le_one
    exact congrArg Prod.fst
      (G.injOn_coupon (x₁ := (c', 0)) (x₂ := (c, 0)) h0 h0 ((h h0).trans (e' h0).symm))
  have i2 : ∀ d ∈ C, ∃! c, EqOn (G'.coupon c) d.point' (Icc 0 1) := fun d hd => by
    obtain ⟨c, e⟩ := (hA.coupons'.symm ▸ mem_image_of_mem _ hd :
      d.tgt ∈ (RibbonPicture.ofGraph G').coupons)
    have e' : EqOn (G'.coupon c) d.point' (Icc 0 1) :=
      fun p hp => congrFun (Prod.ext_iff.1 e).1 ⟨p, hp⟩
    refine ⟨c, e', fun c' h => ?_⟩
    have h0 : (0 : ℝ × ℝ) ∈ Icc (0 : ℝ × ℝ) 1 := left_mem_Icc.2 zero_le_one
    exact congrArg Prod.fst
      (G'.injOn_coupon (x₁ := (c', 0)) (x₂ := (c, 0)) h0 h0 ((h h0).trans (e' h0).symm))
  have corner : ∀ {d d'}, d ∈ C → d' ∈ C →
      (d.corner 1 = d'.corner 1 ∨ d.corner' 1 = d'.corner' 1) → d = d' := fun {d d'} hd hd' h => by
    have F := hA.fits d hd
    have F' := hA.fits d' hd'
    have hb : ∀ {x}, x ∈ C → x.corner 1 ∈ Icc a b := fun hx =>
      ⟨(hA.fits _ hx).lt_left.le,
        by linarith [(hA.fits _ hx).lt_right, (hA.fits _ hx).height_pos]⟩
    have e : d.corner 1 = d'.corner 1 := h.elim id fun h => by
      have q := F.map_height 0 (left_mem_Icc.2 zero_le_one)
      have q' := F'.map_height 0 (left_mem_Icc.2 zero_le_one)
      simp only [mul_zero, add_zero] at q q'
      exact hA.strictMonoOn.injOn (hb hd) (hb hd') (q.trans (h.trans q'.symm))
    by_contra hne
    exact disjoint_left.1 (hA.disjoint hd hd' hne)
      ⟨le_rfl, by linarith [F.height_pos]⟩ ⟨e.ge, by linarith [F'.height_pos]⟩
  choose D hDC hDl hDe using h1
  choose D' hDC' hDl' hDe' using h2
  choose k hk _ using i1
  choose k' hk' _ using i2
  have zero : ∀ (d : CouponPair κ Coupon), d.point 0 1 = d.corner 1 ∧ d.point' 0 1 = d.corner' 1 :=
    fun d => by simp [flatCoupon]
  have h0 : (0 : ℝ × ℝ) ∈ Icc (0 : ℝ × ℝ) 1 := left_mem_Icc.2 zero_le_one
  have same : ∀ c, D (k (D' c) (hDC' c)) = D' c := fun c => corner (hDC _) (hDC' c) <| .inl <| by
    rw [← (zero _).1, ← (zero _).1, ← hDe _ h0, hk (D' c) (hDC' c) h0]
  have same' : ∀ c, D' (k' (D c) (hDC c)) = D c := fun c => corner (hDC' _) (hDC c) <| .inr <| by
    rw [← (zero _).2, ← (zero _).2, ← hDe' _ h0, hk' (D c) (hDC c) h0]
  refine ⟨⟨fun c => k' (D c) (hDC c), fun c => k (D' c) (hDC' c), fun c => ?_, fun c => ?_⟩,
    fun c => ?_, fun c => ⟨D c, hDC c, hDl c, hDe c, hk' _ _⟩⟩
  · refine congrArg Prod.fst (G.injOn_coupon (x₁ := (_, 0)) (x₂ := (c, 0)) h0 h0 ?_)
    dsimp only
    rw [hk _ _ h0, same' c, hDe c h0]
  · refine congrArg Prod.fst (G'.injOn_coupon (x₁ := (_, 0)) (x₂ := (c, 0)) h0 h0 ?_)
    dsimp only
    rw [hk' _ _ h0, same c, hDe' c h0]
  · show G'.label (k' (D c) (hDC c)) = _
    rw [← hDl c, ← hDl', same' c]

/-- Only finitely many parameters of a strand, in one period, have a given height. -/
lemma Agrees.finite_param_height (e : G.Strand) (y : ℝ) :
    {t ∈ G.domain e ∩ Ico 0 1 | G.curve e t 1 = y}.Finite := by
  refine Finite.of_finite_image (f := G.curve e) ?_ ?_
  · refine ((hA.finite_level y).image Prod.fst).subset ?_
    rintro _ ⟨t, ⟨⟨ht, -⟩, hy⟩, rfl⟩
    obtain ⟨w, hw⟩ := hA.covered _ (mem_ribbonSet_ofGraph.2 ⟨e, t, ht, rfl⟩)
    exact ⟨_, ⟨hw, hy⟩, rfl⟩
  · intro t ht u hu h
    obtain ⟨-, h⟩ := sameParam_of_curve_eq G (a := (e, t)) (b := (e, u)) ht.1.1 hu.1.1 h
    rcases h with h | ⟨-, -, k, hk⟩
    · exact h
    · have e1 : (k : ℝ) < 1 := by linarith [hu.1.2.2, ht.1.2.1]
      have e2 : -1 < (k : ℝ) := by linarith [hu.1.2.1, ht.1.2.2]
      have : k = 0 := by
        have : k < 1 := by exact_mod_cast e1
        have : -1 < k := by exact_mod_cast e2
        omega
      simp [this] at hk
      exact hk.symm

/-- A parameter of a strand at which corresponding points run in one vertical direction. -/
lemma Agrees.exists_regular (e : G.Strand) : ∃ t ∈ Ioo (0 : ℝ) 1,
    ∀ e' u, u ∈ G'.domain e' → (G.curve e t, G'.curve e' u) ∈ R →
      G.strandColour e = G'.strandColour e' ∧ 0 < speed G e t 1 * speed G' e' u 1 := by
  obtain ⟨E, hE, hdir⟩ := hA.directed
  have hdom : Ioo (0 : ℝ) 1 ⊆ G.domain e := by
    rcases e with i | i
    exacts [subset_univ _, Ioo_subset_Icc_self]
  obtain ⟨t, ht, hbad⟩ : ∃ t ∈ Ioo (0 : ℝ) 1,
      t ∉ ⋃ y ∈ E, {t ∈ G.domain e ∩ Ico 0 1 | G.curve e t 1 = y} :=
    ((Ioo_infinite zero_lt_one).sdiff (hE.biUnion fun y _ => hA.finite_param_height e y)).nonempty
  refine ⟨t, ht, fun e' u hu hR => ?_⟩
  exact hdir _ hR (fun h => hbad (mem_biUnion h ⟨⟨hdom ht, ht.1.le, ht.2⟩, rfl⟩))
    _ ⟨e, t, hdom ht, 1, one_pos, by rw [one_smul]⟩ rfl
    _ ⟨e', u, hu, 1, one_pos, by rw [one_smul]⟩ rfl

/-- A change of parameter along corresponding points does not reverse a strand. -/
lemma Agrees.not_strictAntiOn {e : G.Strand} {e' : G'.Strand} {ψ : ℝ → ℝ}
    (hψ : ContinuousOn ψ (G.domain e)) (hmaps : MapsTo ψ (G.domain e) (G'.domain e'))
    (hmapsi : MapsTo ψ (Ioo 0 1) (interior (G'.domain e')))
    (hpair : ∀ t ∈ G.domain e, (G.curve e t, G'.curve e' (ψ t)) ∈ R) :
    ¬StrictAntiOn ψ (G.domain e) := by
  intro hanti
  obtain ⟨t, ht, hreg⟩ := hA.exists_regular e
  have hi : t ∈ interior (G.domain e) := by
    rcases e with i | i <;> simp [EmbeddedRibbonGraph.domain, ht.1, ht.2]
  have hdn : G.domain e ∈ 𝓝 t := mem_interior_iff_mem_nhds.1 hi
  obtain ⟨-, hpos⟩ := hreg e' (ψ t) (hmaps (mem_of_mem_nhds hdn))
    (hpair t (mem_of_mem_nhds hdn))
  have hf := hasDerivAt_height hi
  have hf' := hasDerivAt_height (hmapsi ht)
  have hg : ∀ᶠ u in 𝓝 t, u ∈ G.domain e ∧ G'.curve e' (ψ u) 1 = g (G.curve e u 1) ∧
      G.curve e u 1 ∈ Icc a b := by
    filter_upwards [hdn] with u hu
    obtain ⟨-, -, h1, h2⟩ := hA.mem _ (hpair u hu)
    exact ⟨hu, h2, h1⟩
  obtain ⟨-, -, hy, e0⟩ := hA.mem _ (hpair t (mem_of_mem_nhds hdn))
  have htend : Tendsto ψ (𝓝[>] t) (𝓝[<] ψ t) := by
    refine tendsto_nhdsWithin_iff.2 ⟨((hψ.continuousAt hdn).tendsto).mono_left nhdsWithin_le_nhds,
      ?_⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds hdn, self_mem_nhdsWithin] with u hu htu
    exact hanti (mem_of_mem_nhds hdn) hu htu
  rcases lt_or_gt_of_ne (left_ne_zero_of_mul hpos.ne') with hs | hs
  · -- downwards
    have hs' : speed G' e' (ψ t) 1 < 0 := by nlinarith
    obtain ⟨u, h1, ⟨-, e1, hu⟩, h3⟩ := ((eventually_lt_of_deriv_pos hf.neg (neg_pos.2 hs)).1.and
      ((hg.filter_mono nhdsWithin_le_nhds).and
        (htend.eventually (eventually_lt_of_deriv_pos hf'.neg (neg_pos.2 hs')).2))).exists
    change -G.curve e t 1 < -G.curve e u 1 at h1
    change -G'.curve e' (ψ u) 1 < -G'.curve e' (ψ t) 1 at h3
    have := hA.strictMonoOn hu hy (neg_lt_neg_iff.1 h1)
    linarith [neg_lt_neg_iff.1 h3]
  · have hs' : 0 < speed G' e' (ψ t) 1 := by nlinarith
    obtain ⟨u, h1, ⟨-, e1, hu⟩, h3⟩ := ((eventually_lt_of_deriv_pos hf hs).1.and
      ((hg.filter_mono nhdsWithin_le_nhds).and
        (htend.eventually (eventually_lt_of_deriv_pos hf' hs').2))).exists
    have := hA.strictMonoOn hy hu h1
    linarith

/-- The correspondence takes places to places. -/
lemma Agrees.mem_placeSet_iff_of_mem {z w : Space} (h : (z, w) ∈ R) :
    z ∈ placeSet G ↔ w ∈ placeSet G' := by
  obtain ⟨eC, hlab, hC⟩ := hA.exists_couponEquiv
  have key : ∀ c, ∀ q ∈ range (G.label c).portPoint,
      (G.coupon c q, G'.coupon (eC c) q) ∈ R := fun c q hq => by
    obtain ⟨d, hd, hl, h1, h2⟩ := hC c
    rw [← hl] at hq
    obtain ⟨j, rfl⟩ := hq
    rw [h1 (d.label.portPoint_mem j), h2 (d.label.portPoint_mem j)]
    exact (hA.fits d hd).port j
  simp only [placeSet, mem_iUnion, mem_image]
  constructor
  · rintro ⟨c, q, hq, rfl⟩
    exact ⟨eC c, q, (hlab c).symm ▸ hq, hA.right_unique (key c q hq) h⟩
  · rintro ⟨c', q, hq, rfl⟩
    obtain ⟨c, rfl⟩ := eC.surjective c'
    rw [hlab] at hq
    exact ⟨c, q, hq, hA.left_unique (key c q hq) h⟩

/-- Parameters of an arc along an arc of the second graph. -/
lemma Agrees.exists_arcParam (hG : G.numEnds = 0) (hG' : G'.numEnds = 0) {i : Fin G.numEdges}
    {j : Fin G'.numEdges}
    (hij : ∀ z ∈ strandSet G (.inr i), ∃ w ∈ strandSet G' (.inr j), (z, w) ∈ R) :
    ∃ ψ : ℝ → ℝ, ContinuousOn ψ (Icc 0 1) ∧ StrictMonoOn ψ (Icc 0 1) ∧
      MapsTo ψ (Icc 0 1) (Icc 0 1) ∧ ψ 0 = 0 ∧ ψ 1 = 1 ∧
      ∀ t ∈ Icc (0 : ℝ) 1, (G.curve (.inr i) t, G'.curve (.inr j) (ψ t)) ∈ R := by
  have h : ∀ t : ℝ, ∃ u, t ∈ Icc (0 : ℝ) 1 →
      u ∈ Icc (0 : ℝ) 1 ∧ (G.curve (.inr i) t, G'.curve (.inr j) u) ∈ R := fun t => by
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · obtain ⟨_, ⟨u, hu, rfl⟩, hR⟩ := hij _ ⟨t, ht, rfl⟩
      exact ⟨u, fun _ => ⟨hu, hR⟩⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose ψ hψ using h
  have hinj' : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
      G'.curve (.inr j) u = G'.curve (.inr j) v → u = v := fun u hu v hv e => by
    obtain ⟨-, h | ⟨_, h, -⟩⟩ :=
      sameParam_of_curve_eq G' (a := (.inr j, u)) (b := (.inr j, v)) hu hv e
    exacts [h, absurd h (by simp)]
  have hinjOn : InjOn ψ (Icc 0 1) := fun s hs t ht e => by
    have := hA.left_unique (hψ s hs).2 (e ▸ (hψ t ht).2)
    obtain ⟨-, h | ⟨_, h, -⟩⟩ :=
      sameParam_of_curve_eq G (a := (.inr i, s)) (b := (.inr i, t)) hs ht this
    exacts [h, absurd h (by simp)]
  obtain ⟨f, hf, hfR⟩ := exists_continuous_selection hA.isCompact hA.covered
    fun _ _ _ => hA.right_unique
  have hc : ContinuousOn ψ (Icc 0 1) := by
    refine continuousOn_of_factor isCompact_Icc (contDiffOn_curve G' (.inr j)).continuousOn
      continuousOn_id hinj' (h := fun t => f (G.curve (.inr i) t)) ?_ fun t ht =>
        ⟨ψ t, (hψ t ht).1, hA.right_unique (hψ t ht).2
          (hfR _ (mem_ribbonSet_ofGraph.2 ⟨.inr i, t, ht, rfl⟩)), rfl⟩
    exact hf.comp (contDiffOn_curve G (.inr i)).continuousOn
      fun t ht => mem_ribbonSet_ofGraph.2 ⟨.inr i, t, ht, rfl⟩
  have hend : ∀ b : Fin 2, ∃ b' : Fin 2, ψ ((b : ℕ) : ℝ) = ((b' : ℕ) : ℝ) := fun b => by
    have hb := arcEnd_mem_Icc b
    obtain ⟨i', b', e⟩ := (mem_placeSet_iff hG').1
      ((hA.mem_placeSet_iff_of_mem (hψ _ hb).2).1 ((mem_placeSet_iff hG).2 ⟨i, b, rfl⟩))
    obtain ⟨-, h | ⟨_, h, -⟩⟩ := sameParam_of_curve_eq G'
      (a := (.inr j, ψ ((b : ℕ) : ℝ))) (b := (.inr i', ((b' : ℕ) : ℝ))) (hψ _ hb).1
      (arcEnd_mem_Icc b') e
    exacts [⟨b', h⟩, absurd h (by simp)]
  have hne : ψ 0 ≠ ψ 1 := fun e =>
    zero_ne_one (hinjOn (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) e)
  obtain ⟨b0, e0⟩ := hend 0
  obtain ⟨b1, e1⟩ := hend 1
  simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one] at e0 e1
  have h01 : (ψ 0 = 0 ∧ ψ 1 = 1) ∨ (ψ 0 = 1 ∧ ψ 1 = 0) := by
    rw [e0, e1] at hne ⊢
    fin_cases b0 <;> fin_cases b1 <;> simp_all
  rcases h01 with ⟨p0, p1⟩ | ⟨p0, p1⟩
  · exact ⟨ψ, hc, ContinuousOn.strictMonoOn_of_injOn_Icc zero_le_one (by simp [p0, p1]) hc hinjOn,
      fun t ht => (hψ t ht).1, p0, p1, fun t ht => (hψ t ht).2⟩
  · have hanti : StrictAntiOn ψ (Icc 0 1) :=
      ContinuousOn.strictAntiOn_of_injOn_Icc zero_le_one (by simp [p0, p1]) hc hinjOn
    refine absurd hanti (hA.not_strictAntiOn (e := .inr i) (e' := .inr j) hc
      (fun t ht => (hψ t ht).1) (fun t ht => ?_) fun t ht => (hψ t ht).2)
    rw [show G'.domain (.inr j) = Icc (0 : ℝ) 1 from rfl, interior_Icc]
    exact ⟨p1 ▸ hanti (Ioo_subset_Icc_self ht) (right_mem_Icc.2 zero_le_one) ht.2,
      p0 ▸ hanti (left_mem_Icc.2 zero_le_one) (Ioo_subset_Icc_self ht) ht.1⟩

/-- Parameters of a circle along a circle of the second graph. -/
lemma Agrees.exists_loopParam {i : Fin G.numLoops} {j : Fin G'.numLoops}
    (hij : ∀ z ∈ strandSet G (.inl i), ∃ w ∈ strandSet G' (.inl j), (z, w) ∈ R) :
    ∃ ψ : ℝ → ℝ, Continuous ψ ∧ StrictMono ψ ∧ (∀ t, ψ (t + 1) = ψ t + 1) ∧
      ∀ t, (G.curve (.inl i) t, G'.curve (.inl j) (ψ t)) ∈ R := by
  set q : ℝ → Circle := fun u => Circle.exp (2 * Real.pi * u)
  have h : ∀ t, ∃ u ∈ Icc (0 : ℝ) 1, (G.curve (.inl i) t, G'.curve (.inl j) u) ∈ R := fun t => by
    obtain ⟨w, hw, hR⟩ := hij _ ⟨t, trivial, rfl⟩
    rw [strandSet_loop] at hw
    obtain ⟨u, hu, rfl⟩ := hw
    exact ⟨u, hu, hR⟩
  choose u hu huR using h
  have hq : ∀ x y, q x = q y ↔ ∃ k : ℤ, x = y + k := fun x y => by
    simp only [q, Circle.exp_eq_exp]
    refine exists_congr fun k => ⟨fun e => ?_, fun e => by rw [e]; ring⟩
    exact mul_left_cancel₀ Real.two_pi_pos.ne' (by linear_combination e)
  have hsame : ∀ {H : Tangle κ Coupon} (k : Fin H.numLoops) x y,
      H.curve (.inl k) x = H.curve (.inl k) y ↔ ∃ m : ℤ, x = y + m := fun {H} k x y => by
    refine ⟨fun e => ?_, fun ⟨m, e⟩ => ?_⟩
    · obtain ⟨-, h | ⟨_, -, m, hm⟩⟩ :=
        sameParam_of_curve_eq H (a := (.inl k, x)) (b := (.inl k, y)) trivial trivial e
      exacts [⟨0, by simpa using h⟩, ⟨-m, by dsimp only at hm; rw [hm]; push_cast; ring⟩]
    · rw [e]
      simpa using (periodic_curve H k).int_mul m y
  obtain ⟨f, hf, hfR⟩ := exists_continuous_selection hA.isCompact hA.covered
    fun _ _ _ => hA.right_unique
  have hmem : ∀ t, G.curve (.inl i) t ∈ (RibbonPicture.ofGraph G).ribbonSet :=
    fun t => mem_ribbonSet_ofGraph.2 ⟨.inl i, t, trivial, rfl⟩
  have hGc : Continuous fun t => q (u t) := by
    rw [← continuousOn_univ]
    refine continuousOn_of_factor isCompact_Icc
      ((contDiffOn_curve G' (.inl j)).continuousOn.mono (subset_univ _))
      (by fun_prop : ContinuousOn q (Icc 0 1))
      (fun x _ y _ e => (hq x y).2 ((hsame j x y).1 e))
      (h := fun t => f (G.curve (.inl i) t)) ?_ fun t _ =>
        ⟨u t, hu t, hA.right_unique (huR t) (hfR _ (hmem t)), rfl⟩
    exact hf.comp (contDiffOn_curve G (.inl i)).continuousOn fun t _ => hmem t
  have hinj : ∀ s t, q (u s) = q (u t) → ∃ n : ℤ, t = s + n := fun s t e => by
    have e' := (hsame j _ _).2 ((hq _ _).1 e)
    obtain ⟨m, hm⟩ := (hsame i s t).1 (hA.left_unique (huR s) (e' ▸ huR t))
    exact ⟨-m, by rw [hm]; push_cast; ring⟩
  have hperu : ∀ t, q (u (t + 1)) = q (u t) := fun t => (hq _ _).2 ((hsame j _ _).1
    (hA.right_unique ((periodic_curve G i t) ▸ huR (t + 1)) (huR t)))
  obtain ⟨θ, hθ, hlift⟩ := exists_continuous_circleExp_lift hGc
  have hπ := Real.two_pi_pos
  obtain ⟨n, hn⟩ : ∃ n : ℤ, ∀ t, θ (t + 1) = θ t + n * (2 * Real.pi) := by
    have hd : ∀ t, ∃ k : ℤ, θ (t + 1) - θ t = k * (2 * Real.pi) := fun t => by
      obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 ((hlift (t + 1)).trans ((hperu t).trans (hlift t).symm))
      exact ⟨k, by linarith⟩
    obtain ⟨n, hn⟩ := hd 0
    exact ⟨n, fun t => by
      have := eq_of_forall_mem_two_pi_multiples (by fun_prop) hd t 0
      linarith⟩
  set ψ : ℝ → ℝ := fun t => θ t / (2 * Real.pi) with hψdef
  have hψc : Continuous ψ := hθ.div_const _
  have hψq : ∀ t, q (ψ t) = q (u t) := fun t => by
    rw [← hlift t]
    show Circle.exp _ = _
    rw [hψdef]; congr 1; field_simp
  have hψR : ∀ t, (G.curve (.inl i) t, G'.curve (.inl j) (ψ t)) ∈ R := fun t => by
    rw [(hsame j _ _).2 ((hq _ _).1 (hψq t))]
    exact huR t
  have hψn : ∀ t (k : ℤ), ψ (t + k) = ψ t + k * n := fun t k => by
    have hper : Periodic (fun t => ψ t - t * n) 1 := fun t => by
      simp only [hψdef, hn]; field_simp; ring
    have := hper.int_mul k t
    simp only [mul_one] at this
    linarith
  have hn0 : n ≠ 0 := fun h0 => not_periodic_lift_of_injective_mod hinj
    ⟨θ, hθ, fun t => by rw [hn, h0]; simp, hlift⟩
  have hψinj : Injective ψ := fun s t e => by
    obtain ⟨k, hk⟩ := hinj s t (by rw [← hψq, ← hψq, e])
    rw [hk, hψn] at e
    have : (k : ℝ) * n = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · rw [hk, h, add_zero]
    · exact absurd (by exact_mod_cast h) hn0
  have hmono : StrictMono ψ := (hψc.strictMono_of_inj hψinj).resolve_right fun hanti =>
    hA.not_strictAntiOn (e := .inl i) (e' := .inl j) hψc.continuousOn (fun _ _ => trivial)
      (fun t _ => by simp [EmbeddedRibbonGraph.domain]) (fun t _ => hψR t)
      (hanti.strictAntiOn _)
  have hn1 : n = 1 := by
    have hpos : 0 < n := by
      have := hmono (show (0 : ℝ) < 0 + ((1 : ℤ) : ℝ) by norm_num)
      rw [hψn] at this
      have h0 : (0 : ℝ) < n := by simpa using this
      exact_mod_cast h0
    by_contra hne
    have h2 : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : (2 : ℤ) ≤ n)
    have e1 : ψ 1 = ψ 0 + n := by simpa using hψn 0 1
    obtain ⟨t, ht, het⟩ := intermediate_value_Ioo zero_le_one hψc.continuousOn
      (show ψ 0 + 1 ∈ Ioo (ψ 0) (ψ 1) from ⟨by linarith, by linarith⟩)
    obtain ⟨k, hk⟩ := hinj 0 t (by
      rw [← hψq, ← hψq]
      exact (hq _ _).2 ⟨-1, by rw [het]; push_cast; ring⟩)
    rw [zero_add] at hk
    have h0 : (0 : ℝ) < k := hk ▸ ht.1
    have h1 : (k : ℝ) < 1 := hk ▸ ht.2
    have a0 : (0 : ℤ) < k := by exact_mod_cast h0
    have a1 : k < 1 := by exact_mod_cast h1
    omega
  refine ⟨ψ, hψc, hmono, fun t => ?_, hψR⟩
  simpa [hn1] using hψn t 1

/-- **Graphs with agreeing pictures have matching pieces.** -/
theorem Agrees.exists_matching (hG : G.numEnds = 0) (hG' : G'.numEnds = 0) :
    Nonempty (Matching G G' R C) := by
  obtain ⟨σ, hσ⟩ := hA.exists_strandEquiv
  obtain ⟨eC, hlab, hC⟩ := hA.exists_couponEquiv
  have harc : ∀ e, (∃ i, e = Sum.inr i) ↔ ∃ j, σ e = Sum.inr j := fun e => by
    rw [← exists_mem_placeSet_iff hG, ← exists_mem_placeSet_iff hG']
    constructor
    · rintro ⟨z, hz, hp⟩
      obtain ⟨w, hw, hR⟩ := (hσ e).1 z hz
      exact ⟨w, hw, (hA.mem_placeSet_iff_of_mem hR).1 hp⟩
    · rintro ⟨w, hw, hp⟩
      obtain ⟨z, hz, hR⟩ := (hσ e).2 w hw
      exact ⟨z, hz, (hA.mem_placeSet_iff_of_mem hR).2 hp⟩
  obtain ⟨eL, eE, rfl⟩ : ∃ (eL : Fin G.numLoops ≃ Fin G'.numLoops)
      (eE : Fin G.numEdges ≃ Fin G'.numEdges), σ = eL.sumCongr eE := by
    have hl : ∀ i, ∃ j, σ (.inl i) = Sum.inl j := fun i => by
      rcases hs : σ (.inl i) with j | j
      · exact ⟨j, rfl⟩
      · obtain ⟨k, hk⟩ := (harc (.inl i)).2 ⟨j, hs⟩
        cases hk
    have hr : ∀ i, ∃ j, σ (.inr i) = Sum.inr j := fun i => (harc (.inr i)).1 ⟨i, rfl⟩
    choose l hl using hl
    choose r hr using hr
    have bl : Bijective l := by
      refine ⟨fun x y e => Sum.inl_injective (σ.injective (by rw [hl, hl, e])), fun j => ?_⟩
      obtain ⟨x | x, hx⟩ := σ.surjective (.inl j)
      · exact ⟨x, Sum.inl_injective ((hl x).symm.trans hx)⟩
      · rw [hr] at hx; cases hx
    have br : Bijective r := by
      refine ⟨fun x y e => Sum.inr_injective (σ.injective (by rw [hr, hr, e])), fun j => ?_⟩
      obtain ⟨x | x, hx⟩ := σ.surjective (.inr j)
      · rw [hl] at hx; cases hx
      · exact ⟨x, Sum.inr_injective ((hr x).symm.trans hx)⟩
    refine ⟨.ofBijective l bl, .ofBijective r br, Equiv.ext ?_⟩
    rintro (x | x)
    exacts [hl x, hr x]
  choose ψL hcL hmL hsL hRL using fun i => hA.exists_loopParam (hσ (.inl i)).1
  choose ψE hcE hmE hdE h0E h1E hRE using fun i => hA.exists_arcParam hG hG' (hσ (.inr i)).1
  let ψ : G.Strand → ℝ → ℝ := Sum.elim ψL ψE
  have hpairs : ∀ e, ∀ t ∈ G.domain e,
      (G.curve e t, G'.curve (Sum.map eL eE e) (ψ e t)) ∈ R := by
    rintro (i | i) t ht
    exacts [hRL i t, hRE i t ht]
  have hmaps : ∀ e, MapsTo (ψ e) (G.domain e) (G'.domain (Sum.map eL eE e)) := by
    rintro (i | i) t ht
    exacts [trivial, hdE i ht]
  have hcol : ∀ e, G'.strandColour (Sum.map eL eE e) = G.strandColour e := fun e => by
    obtain ⟨t, ht, hreg⟩ := hA.exists_regular e
    have hd : t ∈ G.domain e := by
      rcases e with i | i
      exacts [trivial, Ioo_subset_Icc_self ht]
    exact (hreg _ _ (hmaps e hd) (hpairs e t hd)).1.symm
  exact ⟨
    { eL := eL, eE := eE, eC := eC
      loopColour := fun i => hcol (.inl i), edgeColour := fun i => hcol (.inr i), label := hlab
      param := ψ
      continuousOn := fun e => by
        rcases e with i | i
        exacts [(hcL i).continuousOn, hcE i]
      strictMonoOn := fun e => by
        rcases e with i | i
        exacts [(hmL i).strictMonoOn _, hmE i]
      mapsTo := hmaps, add_one := hsL, param_zero := h0E, param_one := h1E, pairs := hpairs
      coupon := hC }⟩

end Correspondence

end Canon.Skein.OneWord

end
