import Canon.Lemmas.ComplementaryLemmas.InstantonCategory.SheetChart
import Canon.Lemmas.Covering.PullbackAlong
import Canon.Lemmas.InstantonFloer.DoubledPoints
import Canon.Lemmas.Topology.FiberBundle.PrincipalPullback

/-!
# Singular bundle data along a map

A map of spaces with a map of the coverings of two subsets over it gives a map of the doubled
spaces.  Along a continuous map `f` into a space with a double cover of a subset `K`, the cover
pulls back to one of `f⁻¹(K)`, and bundles with the standard form at points of `K` pull back to
bundles with the standard form.

## Main definitions

* `ComplementaryLemmas.doubledMap`: maps of doubled spaces.
* `ComplementaryLemmas.pullbackCover`: the cover of the preimage of a subset.
* `ComplementaryLemmas.liftDouble`: lifts of maps of doubled spaces to the doubled space of a preimage.

## Main results

* `ComplementaryLemmas.continuous_doubledMap`: maps of doubled spaces are continuous.
* `ComplementaryLemmas.IsBundleDataMap.exists_lift`: maps of singular bundle data lift to the pulled-back
  data.
* `ComplementaryLemmas.HasStandardForm.pullback`: the standard form pulls back.
-/

open Set Topology MulOpposite InstantonFloer

namespace ComplementaryLemmas

section Map

variable {X X' E E' : Type} {K : Set X} {K' : Set X'} {p : E → K} {p' : E' → K'} {f : X → X'}
  {k : E → E'}

/-- The map of doubled spaces given by a map `f` of the spaces and a map `k` of the coverings. -/
def doubledMap (p : E → K) (p' : E' → K') (f : X → X') (k : E → E') (hf : ∀ x, f x ∈ K' → x ∈ K)
    (q : NonHausdorffDouble K p) : NonHausdorffDouble K' p' :=
  ⟨Sum.map f k q.toSum, fun y hy hyK => by
    obtain ⟨x | e, hq⟩ := q
    · obtain rfl := Sum.inl_injective hy
      exact hq x rfl (hf x hyK)
    · exact Sum.inr_ne_inl hy⟩

theorem doubledMap_id (q : NonHausdorffDouble K p) : doubledMap p p id id (fun _ => id) q = q := by
  obtain ⟨x | e, hq⟩ := q <;> rfl

/-- The map of doubled spaces is continuous if `k` is onto over each point of `K`. -/
theorem continuous_doubledMap [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace E]
    [TopologicalSpace E'] (hfc : Continuous f) (hk : Continuous k) (hf : ∀ x, f x ∈ K' ↔ x ∈ K)
    (h : ∀ e, (p' (k e) : X') = f (p e))
    (hs : ∀ (x : K) e', (p' e' : X') = f x → ∃ e, p e = x ∧ k e = e') :
    Continuous (doubledMap p p' f k fun x => (hf x).1) := by
  refine continuous_generateFrom_iff.2 ?_
  rintro _ ⟨U, V, hU, hV, hpV, rfl⟩
  refine TopologicalSpace.isOpen_generateFrom_of_mem ⟨f ⁻¹' U, k ⁻¹' V, hU.preimage hfc,
    hV.preimage hk, ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨e, he, rfl⟩
      have h1 : p' (k e) ∈ Subtype.val ⁻¹' U := hpV ▸ mem_image_of_mem p' he
      rwa [mem_preimage, h] at h1
    · intro hx
      obtain ⟨e', he', hx'⟩ : (⟨f x, (hf x).2 x.2⟩ : K') ∈ p' '' V := hpV ▸ hx
      obtain ⟨e, rfl, rfl⟩ := hs x e' (congrArg Subtype.val hx')
      exact ⟨e, he', rfl⟩
  · ext ⟨x | e, hq⟩ <;> rfl

end Map

/-- The pull-back of an open embedding that lies over a chart of the base. -/
theorem isOpenEmbedding_pullback {A A' B B' F G : Type} [TopologicalSpace A] [TopologicalSpace A']
    [TopologicalSpace B] [TopologicalSpace B'] [TopologicalSpace F] [TopologicalSpace G]
    {π : F → B} {f : B' → B} {c : A → B} {c' : A' → B'} {g : A' → A} {τ : A × G → F}
    (hc : Function.Injective c) (hc' : IsOpenEmbedding c') (hg : Continuous g)
    (hτ : IsOpenEmbedding τ) (hπ : ∀ a x, π (τ (a, x)) = c a) (hf : ∀ a, f (c' a) = c (g a)) :
    IsOpenEmbedding fun q : A' × G => (⟨(c' q.1, τ (g q.1, q.2)), (hπ _ _).trans (hf _).symm⟩ :
      {q : B' × F // π q.2 = f q.1}) := by
  have h1 : IsEmbedding fun q : A' × G => (q.1, (g q.1, q.2)) :=
    .of_leftInverse (f := fun q => (q.1, q.2.2)) (fun _ => rfl) (by fun_prop) (by fun_prop)
  refine ⟨((hc'.isEmbedding.prodMap hτ.isEmbedding).comp h1).codRestrict
    {q : B' × F | π q.2 = f q.1} fun q => (hπ _ _).trans (hf _).symm, ?_⟩
  convert ((hc'.isOpen_range.preimage continuous_fst).inter
    (hτ.isOpen_range.preimage continuous_snd)).preimage continuous_subtype_val using 1
  ext ⟨⟨b, y⟩, hy⟩
  constructor
  · rintro ⟨q, hq⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.injEq _ _ _ _ ▸ congrArg Subtype.val hq
    exact ⟨mem_range_self _, mem_range_self _⟩
  · rintro ⟨⟨a', rfl⟩, ⟨a, x⟩, rfl⟩
    obtain rfl : a = g a' := hc ((hπ _ _).symm.trans (hy.trans (hf _)))
    exact ⟨(a', x), rfl⟩

section Pullback

variable {X X' E : Type} {K : Set X} {p : E → K} {f : X' → X}

variable (p f) in
/-- The cover of the preimage of `K` under `f` by the points of the cover `p` of `K`. -/
def pullbackCover (z : {z : (f ⁻¹' K) × E // K.restrictPreimage f z.1 = p z.2}) : f ⁻¹' K := z.1.1

variable (p f) in
/-- The map of doubled spaces over `f`. -/
def pullbackDouble : NonHausdorffDouble (f ⁻¹' K) (pullbackCover p f) → NonHausdorffDouble K p :=
  doubledMap _ p f (fun z => z.1.2) fun _ => id

theorem proj_pullbackDouble (q : NonHausdorffDouble (f ⁻¹' K) (pullbackCover p f)) :
    (pullbackDouble p f q).proj = f q.proj := by
  obtain ⟨x | z, hq⟩ := q
  · rfl
  · exact congrArg Subtype.val z.2.symm

/-- Lifted charts are mapped to lifted charts. -/
theorem pullbackDouble_sheetChart {D D' : Type} {φ : D × ℂ → X} {φ' : D' × ℂ → X'} {g : D' → D}
    {hφ : ∀ q, φ q ∈ K ↔ q.2 = 0} {hφ' : ∀ q, φ' q ∈ f ⁻¹' K ↔ q.2 = 0}
    (h : ∀ q, f (φ' q) = φ (g q.1, q.2)) {s : D → E}
    {s' : D' → {z : (f ⁻¹' K) × E // K.restrictPreimage f z.1 = p z.2}}
    (hs : ∀ d, (s' d).1.2 = s (g d)) (q : D' × ℂ) :
    pullbackDouble p f (sheetChart (pullbackCover p f) φ' hφ' s' q) =
      sheetChart p φ hφ s (g q.1, q.2) := by
  refine NonHausdorffDouble.ext_toSum ?_
  change Sum.map f _ (sheetChart _ _ _ _ q).toSum = _
  by_cases hq : q.2 = 0
  · rw [sheetChart_toSum_of_eq hq, sheetChart_toSum_of_eq (q := (g q.1, q.2)) hq, Sum.map_inr, hs]
  · rw [sheetChart_toSum_of_ne hq, sheetChart_toSum_of_ne (q := (g q.1, q.2)) hq, Sum.map_inl, h]

section Lift

variable {A Z : Type} {L : Set A} {c : Z → L} {g : A → X} {k : Z → E} {j : A → X'}

/-- The map of doubled spaces given by `g` and `k` lifts along `f` if the map `g` does. -/
def liftDouble (hL : ∀ a, g a ∈ K ↔ a ∈ L) (hk : ∀ z, (p (k z) : X) = g (c z))
    (hj : ∀ a, f (j a) = g a) :
    NonHausdorffDouble L c → NonHausdorffDouble (f ⁻¹' K) (pullbackCover p f) :=
  doubledMap c _ j (fun z => ⟨(⟨j (c z), by rw [mem_preimage, hj, hL]; exact (c z).2⟩, k z),
    Subtype.ext ((hj _).trans (hk z).symm)⟩) fun a ha => by rwa [mem_preimage, hj, hL] at ha

theorem proj_liftDouble (hL : ∀ a, g a ∈ K ↔ a ∈ L) (hk : ∀ z, (p (k z) : X) = g (c z))
    (hj : ∀ a, f (j a) = g a) (q : NonHausdorffDouble L c) :
    (liftDouble hL hk hj q).proj = j q.proj := by
  obtain ⟨a | z, hq⟩ := q <;> rfl

theorem pullbackDouble_liftDouble (hL : ∀ a, g a ∈ K ↔ a ∈ L) (hk : ∀ z, (p (k z) : X) = g (c z))
    (hj : ∀ a, f (j a) = g a) (q : NonHausdorffDouble L c) :
    pullbackDouble p f (liftDouble hL hk hj q) = doubledMap c p g k (fun a => (hL a).1) q := by
  obtain ⟨a | z, hq⟩ := q
  · exact NonHausdorffDouble.ext_toSum (congrArg Sum.inl (hj a))
  · rfl

/-- The lift is continuous if `k` is onto over each point of `L`. -/
theorem continuous_liftDouble [TopologicalSpace X'] [TopologicalSpace E] [TopologicalSpace A]
    [TopologicalSpace Z] (hL : ∀ a, g a ∈ K ↔ a ∈ L) (hk : ∀ z, (p (k z) : X) = g (c z))
    (hj : ∀ a, f (j a) = g a) (hjc : Continuous j) (hkc : Continuous k) (hc : Continuous c)
    (hs : ∀ (a : L) e, (p e : X) = g a → ∃ z, c z = a ∧ k z = e) :
    Continuous (liftDouble hL hk hj) := by
  refine continuous_doubledMap hjc (by fun_prop) (fun a => by rw [mem_preimage, hj, hL])
    (fun _ => rfl) fun a z hz => ?_
  obtain ⟨y, rfl, hy⟩ := hs a z.1.2 ((congrArg Subtype.val z.2.symm).trans
    ((congrArg f hz).trans (hj a)))
  exact ⟨y, rfl, Subtype.ext (Prod.ext (Subtype.ext hz.symm) hy)⟩

end Lift

/-- Points of the pulled-back doubled space are determined by their images in the two spaces. -/
theorem eq_of_pullbackDouble_eq {q q' : NonHausdorffDouble (f ⁻¹' K) (pullbackCover p f)}
    (h : q.proj = q'.proj) (h' : pullbackDouble p f q = pullbackDouble p f q') : q = q' := by
  have h1 := congrArg NonHausdorffDouble.toSum h'
  obtain ⟨x | z, hq⟩ := q <;> obtain ⟨x' | z', hq'⟩ := q'
  · exact NonHausdorffDouble.ext_toSum (congrArg Sum.inl h)
  · exact absurd h1 Sum.inl_ne_inr
  · exact absurd h1 Sum.inr_ne_inl
  · exact NonHausdorffDouble.ext_toSum (congrArg Sum.inr (Subtype.ext (Prod.ext (Subtype.ext h)
      (Sum.inr_injective h1))))

variable [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace E]

theorem continuous_pullbackDouble (hf : Continuous f) : Continuous (pullbackDouble p f) :=
  continuous_doubledMap hf (by fun_prop) (fun _ => .rfl) (fun z => congrArg Subtype.val z.2.symm)
    fun x e h => ⟨⟨(x, e), Subtype.ext h.symm⟩, rfl, rfl⟩

/-- **Maps of singular bundle data lift** to the pulled-back data. -/
theorem IsBundleDataMap.exists_lift {A Z : Type} [TopologicalSpace A] [TopologicalSpace Z]
    {L : Set A} {c : Z → L} {g : A → X} {k : Z → E} {j : A → X'}
    {P : SO3Bundle (NonHausdorffDouble K p)} {Q : Set P.E}
    {P' : SO3Bundle (NonHausdorffDouble L c)} {Q' : Set P'.E} {b : P'.E → P.E}
    (hb : IsBundleDataMap P' Q' P Q univ g b) (hL : ∀ a, g a ∈ K ↔ a ∈ L)
    (hbk : ∀ q, P.proj (b q) = doubledMap c p g k (fun a => (hL a).1) (P'.proj q))
    (hk : ∀ z, (p (k z) : X) = g (c z)) (hkc : Continuous k) (hc : Continuous c)
    (hs : ∀ (a : L) e, (p e : X) = g a → ∃ z, c z = a ∧ k z = e) (hf : Continuous f)
    (hjc : Continuous j) (hj : ∀ a, f (j a) = g a) :
    ∃ J, IsBundleDataMap P' Q' (P.pullback ⟨pullbackDouble p f, continuous_pullbackDouble hf⟩)
      {q | q.1.2 ∈ Q} univ j J ∧ ∀ q, (J q).1.2 = b q := by
  obtain ⟨h1, h2, -, h4, h5⟩ := hb
  refine ⟨fun q => ⟨(liftDouble hL hk hj (P'.proj q), b q),
    (hbk q).trans (pullbackDouble_liftDouble hL hk hj _).symm⟩, ⟨?_, fun g q hq => Subtype.ext
      (Prod.ext (congrArg (liftDouble hL hk hj) (P'.proj_smul _ _)) (h2 g q hq)),
      fun q _ => proj_liftDouble hL hk hj _,
      fun q q' hq hq' h => h4 q q' hq hq' (congrArg (fun z => z.1.2) h), h5⟩, fun _ => rfl⟩
  exact ((((continuous_liftDouble hL hk hj hjc hkc hc hs).comp P'.continuous_proj).prodMk
    (continuousOn_univ.1 h1)).subtype_mk _).continuousOn

theorem isDoubleCover_pullbackCover (hp : IsDoubleCover p) (hf : Continuous f) :
    IsDoubleCover (pullbackCover p f) := by
  refine ⟨hp.isCoveringMap.pullback_fst hf.restrictPreimage, fun b => ?_⟩
  rw [← hp.card_fiber (K.restrictPreimage f b)]
  exact Nat.card_congr
    { toFun := fun z => ⟨z.1.1.2, by rw [mem_preimage, ← z.1.2]; exact congrArg _ z.2⟩
      invFun := fun e => ⟨⟨(b, e), e.2.symm⟩, rfl⟩
      left_inv := fun z => Subtype.ext (Subtype.ext (Prod.ext z.2.symm rfl))
      right_inv := fun _ => rfl }

/-- **The standard form pulls back** along maps that are projections in suitable charts. -/
theorem HasStandardForm.pullback {D D' : Type} [TopologicalSpace D] [TopologicalSpace D']
    {P : SO3Bundle (NonHausdorffDouble K p)} {Q : Set P.E} (hp : IsDoubleCover p)
    (hf : Continuous f) {x : X'} (h : HasStandardForm D P Q (f x))
    (H : ∀ φ : D × ℂ → X, IsOpenEmbedding φ → (∃ t, φ (t, 0) = f x) →
      ∃ (φ' : D' × ℂ → X') (g : D' → D), IsOpenEmbedding φ' ∧ Continuous g ∧
        (∀ q, f (φ' q) = φ (g q.1, q.2)) ∧ ∃ d, φ' (d, 0) = x) :
    HasStandardForm D' (P.pullback ⟨pullbackDouble p f, continuous_pullbackDouble hf⟩)
      {q | q.1.2 ∈ Q} x := by
  obtain ⟨φ, hφ, ht, hφK, s, hs, hne, hps, τ, hτ, hτP, hτe, hτQ, hτc⟩ := h
  obtain ⟨φ', g, hφ', hg, hφφ', hd⟩ := H φ hφ ht
  have hK (q : D' × ℂ) : φ' q ∈ f ⁻¹' K ↔ q.2 = 0 := by rw [mem_preimage, hφφ', hφK]
  let s' (b : Bool) (d : D') : {z : (f ⁻¹' K) × E // K.restrictPreimage f z.1 = p z.2} :=
    ⟨(⟨φ' (d, 0), (hK _).2 rfl⟩, s b (g d)), Subtype.ext ((hφφ' _).trans (hps b (g d)).symm)⟩
  have hs' (b : Bool) : Continuous (s' b) := by
    have := hs b
    have := hφ'.continuous
    fun_prop
  have hc' (b : Bool) : IsOpenEmbedding (sheetChart (pullbackCover p f) φ' hK (s' b)) :=
    isOpenEmbedding_sheetChart (isDoubleCover_pullbackCover hp hf).isCoveringMap.isLocalHomeomorph
      hφ' (hs' b) fun _ => rfl
  have hcc (b : Bool) := pullbackDouble_sheetChart (hφ := hφK) (hφ' := hK) hφφ' (s := s b)
    (s' := s' b) fun _ => rfl
  refine ⟨φ', hφ', hd, hK, s', hs', fun d h => hne (g d) (congrArg (fun z => z.1.2) h),
    fun _ _ => rfl, fun b q => ⟨(sheetChart _ φ' hK (s' b) q.1, τ b ((g q.1.1, q.1.2), q.2)),
      (hτP _ _ _).trans (hcc b _).symm⟩, fun b => ?_, fun _ _ _ => rfl, fun b q g k => ?_,
    fun b q g => hτQ b _ g, fun q g hq => ?_⟩
  · exact isOpenEmbedding_pullback (c := sheetChart p φ hφK (s b)) (g := fun q => (g q.1, q.2))
      (isOpenEmbedding_sheetChart hp.isCoveringMap.isLocalHomeomorph hφ (hs b) (hps b)).injective
      (hc' b) (by fun_prop) (hτ b) (hτP b) (hcc b)
  · exact Subtype.ext (Prod.ext rfl (hτe b _ g k))
  · refine Subtype.ext (Prod.ext (NonHausdorffDouble.ext_toSum ?_) (hτc _ _ hq))
    exact (sheetChart_toSum_of_ne (hφ := hK) hq).trans (sheetChart_toSum_of_ne (hφ := hK) hq).symm

end Pullback

end ComplementaryLemmas
