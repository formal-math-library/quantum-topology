/-
Two levels turned away from each other, and the region between parallel copies of them.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Extension.Levels

/-!
# Between two parallel copies

When the far side of each of two levels lies outside the near side of the other, a copy of each,
moved into its far side along the bicollar, is disjoint from the other one.  Together they bound
one closed region, which retracts to the common part of the two near sides by a deformation that
takes each copy back to its level.

## Main results

* `CyclicSurgery.Compress.HasLevelCharts.exists_between`: the two copies and the region.
-/

open Set Function Topology
open scoped Manifold unitInterval

noncomputable section

namespace CyclicSurgery.Compress

variable {M : Type} [TopologicalSpace M]

/-- Moved along a bicollar to height one, a level without boundary has charts between two sets
that are above and below that height there. -/
theorem exists_chart_of_band {A C₁ C₂ : Set M} (hA : Canon.manifoldInterior 2 A = univ)
    {e : A × ℝ → M} (he : IsOpenEmbedding e)
    (h₁ : ∀ z, ∀ t, 0 < t → (e (z, t) ∈ C₁ ↔ 1 ≤ t))
    (h₂ : ∀ z, ∀ t, 0 < t → (e (z, t) ∈ C₂ ↔ t ≤ 1)) (z : A) :
    ∃ Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2) × ℝ), e (z, 1) ∈ Φ.source ∧
      ∀ y ∈ Φ.source, (y ∈ C₁ ↔ 0 ≤ (Φ y).2) ∧ (y ∈ C₂ ↔ (Φ y).2 ≤ 0) := by
  obtain ⟨ψ, hψ⟩ := (hA ▸ mem_univ z : z ∈ Canon.manifoldInterior 2 A)
  have : Nonempty (A × ℝ) := ⟨(z, 0)⟩
  let E := he.toOpenPartialHomeomorph e
  let G : OpenPartialHomeomorph (A × ℝ) (EuclideanSpace ℝ (Fin 2) × ℝ) :=
    (ψ.prod (Homeomorph.addRight (-1 : ℝ)).toOpenPartialHomeomorph).restrOpen {p | 0 < p.2}
      (isOpen_lt continuous_const continuous_snd)
  refine ⟨E.symm.trans G, ⟨E.map_source (by simp [E]), ?_⟩, fun y hy => ?_⟩
  · show E.symm (E (z, 1)) ∈ G.source
    rw [E.left_inv (by simp [E])]
    exact ⟨⟨hψ, trivial⟩, show (0 : ℝ) < 1 from one_pos⟩
  · obtain ⟨hyE, -, ht⟩ := hy
    have hey : e (E.symm y) = y := E.right_inv hyE
    have ht' : 0 < (E.symm y).2 := ht
    show (_ ↔ 0 ≤ (E.symm y).2 + -1) ∧ (_ ↔ (E.symm y).2 + -1 ≤ 0)
    rw [← sub_eq_add_neg, sub_nonneg, sub_nonpos, ← h₁ _ _ ht', ← h₂ _ _ ht', Prod.mk.eta, hey]
    exact ⟨Iff.rfl, Iff.rfl⟩

namespace HasLevelCharts

variable [T2Space M] [CompactSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  {X₁ X₂ Y₁ Y₂ : Set M}

/-- **Between two parallel copies.** -/
theorem exists_between (hX : HasLevelCharts X₁ X₂) (hX₁ : IsClosed X₁) (hX₂ : IsClosed X₂)
    (hXc : X₁ ∪ X₂ = univ) (hY : HasLevelCharts Y₁ Y₂) (hY₁ : IsClosed Y₁) (hY₂ : IsClosed Y₂)
    (hYc : Y₁ ∪ Y₂ = univ) (hp : X₂ᶜ ⊆ Y₁ᶜ) (hq : Y₂ᶜ ⊆ X₁ᶜ) :
    ∃ C₁ C₂ Tp Tm : Set M, HasLevelCharts C₁ C₂ ∧ IsClosed C₁ ∧ IsClosed C₂ ∧
      C₁ ∪ C₂ = univ ∧ C₁ ∩ C₂ = Tp ∪ Tm ∧ IsClosed Tp ∧ IsClosed Tm ∧ Disjoint Tp Tm ∧
      X₂ ∩ Y₂ ⊆ C₁ᶜ ∧
      ∃ (g : C(C₂, M)) (F : (⟨Subtype.val, continuous_subtype_val⟩ : C(C₂, M)).Homotopy g),
        (∀ x, g x ∈ X₂ ∩ Y₂) ∧ (∀ x : C₂, (x : M) ∈ X₂ ∩ Y₂ → ∀ s, F (s, x) = x) ∧
        (∀ x : C₂, (x : M) ∈ Tp → g x ∈ X₁ ∩ X₂) ∧ ∀ x : C₂, (x : M) ∈ Tm → g x ∈ Y₁ ∩ Y₂ := by
  classical
  obtain ⟨e, he, he0, hep, hem⟩ := hX.exists_bicollar hX₁ hX₂ hXc
  obtain ⟨d, hd, hd0, hdp, hdm⟩ := hY.exists_bicollar hY₁ hY₂ hYc
  have : CompactSpace ↥(X₁ ∩ X₂) := isCompact_iff_compactSpace.1 (hX₁.inter hX₂).isCompact
  have : CompactSpace ↥(Y₁ ∩ Y₂) := isCompact_iff_compactSpace.1 (hY₁.inter hY₂).isCompact
  have hX' : ∀ y, y ∉ X₂ → y ∈ X₁ := fun y hy => (hXc.ge (mem_univ y)).resolve_right hy
  have hY' : ∀ y, y ∉ Y₂ → y ∈ Y₁ := fun y hy => (hYc.ge (mem_univ y)).resolve_right hy
  -- the bands, the far halves and the open near sides
  have heX : ∀ z t, 0 ≤ t → e (z, t) ∈ X₁ ∧ e (z, t) ∈ Y₂ := fun z t ht => by
    rcases ht.eq_or_lt with rfl | ht
    · rw [he0]
      exact ⟨z.2.1, by_contra fun h => hq h z.2.1⟩
    · exact ⟨hX' _ (hep z t ht), by_contra fun h => hp (hep z t ht) (hY' _ h)⟩
  have hdY : ∀ z t, 0 ≤ t → d (z, t) ∈ Y₁ ∧ d (z, t) ∈ X₂ := fun z t ht => by
    rcases ht.eq_or_lt with rfl | ht
    · rw [hd0]
      exact ⟨z.2.1, by_contra fun h => hp h z.2.1⟩
    · exact ⟨hY' _ (hdp z t ht), by_contra fun h => hq (hdp z t ht) (hX' _ h)⟩
  let Bp : Set M := e '' (univ ×ˢ Icc 0 1)
  let Bm : Set M := d '' (univ ×ˢ Icc 0 1)
  let Dp : Set M := X₁ᶜ ∪ e '' (univ ×ˢ Iio 1)
  let Dm : Set M := Y₁ᶜ ∪ d '' (univ ×ˢ Iio 1)
  have hBp : IsClosed Bp := ((isCompact_univ.prod isCompact_Icc).image he.continuous).isClosed
  have hBm : IsClosed Bm := ((isCompact_univ.prod isCompact_Icc).image hd.continuous).isClosed
  have hDp : ∀ z t, 0 < t → (e (z, t) ∈ Dp ↔ t < 1) := fun z t ht => by
    refine ⟨fun h => h.elim (fun h => absurd (heX z t ht.le).1 h) ?_,
      fun h => .inr ⟨(z, t), ⟨trivial, h⟩, rfl⟩⟩
    rintro ⟨⟨z', t'⟩, ⟨-, ht'⟩, heq⟩
    obtain ⟨-, rfl⟩ := Prod.mk.inj (he.injective heq)
    exact ht'
  have hDm : ∀ z t, 0 < t → (d (z, t) ∈ Dm ↔ t < 1) := fun z t ht => by
    refine ⟨fun h => h.elim (fun h => absurd (hdY z t ht.le).1 h) ?_,
      fun h => .inr ⟨(z, t), ⟨trivial, h⟩, rfl⟩⟩
    rintro ⟨⟨z', t'⟩, ⟨-, ht'⟩, heq⟩
    obtain ⟨-, rfl⟩ := Prod.mk.inj (hd.injective heq)
    exact ht'
  have hXD : X₂ ⊆ Dp := fun y hy => by
    by_cases h : y ∈ X₁
    · exact .inr ⟨(⟨y, h, hy⟩, 0), ⟨trivial, show (0 : ℝ) < 1 from one_pos⟩, he0 _⟩
    · exact .inl h
  have hYD : Y₂ ⊆ Dm := fun y hy => by
    by_cases h : y ∈ Y₁
    · exact .inr ⟨(⟨y, h, hy⟩, 0), ⟨trivial, show (0 : ℝ) < 1 from one_pos⟩, hd0 _⟩
    · exact .inl h
  let C₁ : Set M := (Dp ∩ Dm)ᶜ
  let C₂ : Set M := (X₂ ∩ Y₂) ∪ Bp ∪ Bm
  have he₁ : ∀ z t, 0 < t → (e (z, t) ∈ C₁ ↔ 1 ≤ t) := fun z t ht => by
    rw [mem_compl_iff, mem_inter_iff, hDp z t ht,
      and_iff_left (hYD (heX z t ht.le).2), not_lt]
  have hd₁ : ∀ z t, 0 < t → (d (z, t) ∈ C₁ ↔ 1 ≤ t) := fun z t ht => by
    rw [mem_compl_iff, mem_inter_iff, hDm z t ht,
      and_iff_right (hXD (hdY z t ht.le).2), not_lt]
  have he₂ : ∀ z t, 0 < t → (e (z, t) ∈ C₂ ↔ t ≤ 1) := fun z t ht => by
    refine ⟨?_, fun h => .inl (.inr ⟨(z, t), ⟨trivial, ht.le, h⟩, rfl⟩)⟩
    rintro ((⟨h, -⟩ | ⟨⟨z', t'⟩, ⟨-, -, ht'⟩, heq⟩) | ⟨⟨z', t'⟩, ⟨-, ht', -⟩, heq⟩)
    · exact absurd h (hep z t ht)
    · obtain ⟨-, rfl⟩ := Prod.mk.inj (he.injective heq)
      exact ht'
    · exact absurd (heq ▸ (hdY z' t' ht').2) (hep z t ht)
  have hd₂ : ∀ z t, 0 < t → (d (z, t) ∈ C₂ ↔ t ≤ 1) := fun z t ht => by
    refine ⟨?_, fun h => .inr ⟨(z, t), ⟨trivial, ht.le, h⟩, rfl⟩⟩
    rintro ((⟨-, h⟩ | ⟨⟨z', t'⟩, ⟨-, ht', -⟩, heq⟩) | ⟨⟨z', t'⟩, ⟨-, -, ht'⟩, heq⟩)
    · exact absurd h (hdp z t ht)
    · exact absurd (heq ▸ (heX z' t' ht').2) (hdp z t ht)
    · obtain ⟨-, rfl⟩ := Prod.mk.inj (hd.injective heq)
      exact ht'
  let Tp : Set M := range fun z => e (z, 1)
  let Tm : Set M := range fun z => d (z, 1)
  have hK : X₂ ∩ Y₂ ⊆ C₁ᶜ := fun y hy h => h ⟨hXD hy.1, hYD hy.2⟩
  have hlev : C₁ ∩ C₂ = Tp ∪ Tm := by
    refine subset_antisymm ?_ (union_subset ?_ ?_)
    · rintro y ⟨h₁, (hy | ⟨⟨z, t⟩, ⟨-, ht0, ht1⟩, rfl⟩) | ⟨⟨z, t⟩, ⟨-, ht0, ht1⟩, rfl⟩⟩
      · exact absurd h₁ (hK hy)
      · rcases ht0.eq_or_lt with rfl | ht
        · exact absurd h₁ (hK ⟨(he0 z).symm ▸ z.2.2, (heX z 0 le_rfl).2⟩)
        · exact .inl ⟨z, show e (z, 1) = e (z, t) by
            rw [le_antisymm (show t ≤ 1 from ht1) ((he₁ z t ht).1 h₁)]⟩
      · rcases ht0.eq_or_lt with rfl | ht
        · exact absurd h₁ (hK ⟨(hdY z 0 le_rfl).2, (hd0 z).symm ▸ z.2.2⟩)
        · exact .inr ⟨z, show d (z, 1) = d (z, t) by
            rw [le_antisymm (show t ≤ 1 from ht1) ((hd₁ z t ht).1 h₁)]⟩
    · rintro _ ⟨z, rfl⟩
      exact ⟨(he₁ z 1 one_pos).2 le_rfl, (he₂ z 1 one_pos).2 le_rfl⟩
    · rintro _ ⟨z, rfl⟩
      exact ⟨(hd₁ z 1 one_pos).2 le_rfl, (hd₂ z 1 one_pos).2 le_rfl⟩
  -- the deformation
  have hBB : ∀ z t z' t', 0 ≤ t → 0 ≤ t' → e (z, t) = d (z', t') → t = 0 ∧ t' = 0 := by
    intro z t z' t' ht ht' heq
    constructor
    · exact (ht.eq_or_lt.resolve_right fun h => hep z t h (heq ▸ (hdY z' t' ht').2)).symm
    · exact (ht'.eq_or_lt.resolve_right fun h => hdp z' t' h (heq ▸ (heX z t ht).2)).symm
  let move : I × M → M := fun p =>
    if h : p.2 ∈ Bp then e (h.choose.1, (1 - (p.1 : ℝ)) * h.choose.2)
    else if h : p.2 ∈ Bm then d (h.choose.1, (1 - (p.1 : ℝ)) * h.choose.2) else p.2
  have hmp : ∀ s z t, t ∈ Icc (0 : ℝ) 1 → move (s, e (z, t)) = e (z, (1 - (s : ℝ)) * t) := by
    intro s z t ht
    have h : e (z, t) ∈ Bp := ⟨(z, t), ⟨trivial, ht⟩, rfl⟩
    simp only [move, dif_pos h]
    rw [he.injective h.choose_spec.2]
  have hmm : ∀ s z t, t ∈ Icc (0 : ℝ) 1 → move (s, d (z, t)) = d (z, (1 - (s : ℝ)) * t) := by
    intro s z t ht
    by_cases h : d (z, t) ∈ Bp
    · obtain ⟨⟨z', t'⟩, ⟨-, ht'⟩, heq⟩ := h
      obtain ⟨rfl, rfl⟩ := hBB z' t' z t ht'.1 ht.1 heq
      rw [← heq, hmp s z' 0 ht', mul_zero, heq]
    · have h' : d (z, t) ∈ Bm := ⟨(z, t), ⟨trivial, ht⟩, rfl⟩
      simp only [move, dif_neg h, dif_pos h']
      rw [hd.injective h'.choose_spec.2]
  have hmk : ∀ s, ∀ y ∈ X₂ ∩ Y₂, move (s, y) = y := by
    intro s y hy
    by_cases hb : y ∈ Bp
    · obtain ⟨⟨z, t⟩, ⟨-, ht⟩, rfl⟩ := hb
      obtain rfl : 0 = t := ht.1.eq_or_lt.resolve_right fun h => hep z t h hy.1
      rw [hmp s z 0 ht, mul_zero]
    by_cases hb' : y ∈ Bm
    · obtain ⟨⟨z, t⟩, ⟨-, ht⟩, rfl⟩ := hb'
      obtain rfl : 0 = t := ht.1.eq_or_lt.resolve_right fun h => hdp z t h hy.2
      rw [hmm s z 0 ht, mul_zero]
    simp only [move, dif_neg hb, dif_neg hb']
  have hcp : ContinuousOn move (univ ×ˢ Bp) := by
    rcases isEmpty_or_nonempty (↥(X₁ ∩ X₂) × ℝ) with hP | hP
    · rintro q ⟨-, p, -⟩
      exact hP.elim p
    let P := he.toOpenPartialHomeomorph e
    have hs : ContinuousOn (fun p : I × M => P.symm p.2) (univ ×ˢ Bp) :=
      P.continuousOn_symm.comp continuous_snd.continuousOn fun p hp => by
        obtain ⟨q, -, hq⟩ := hp.2
        rw [← hq]
        exact P.map_source (by simp [P])
    refine (he.continuous.comp_continuousOn ((show Continuous fun q : I × (↥(X₁ ∩ X₂) × ℝ) =>
      (q.2.1, (1 - (q.1 : ℝ)) * q.2.2) by fun_prop).comp_continuousOn
        (continuous_fst.continuousOn.prodMk hs))).congr ?_
    rintro ⟨s, _⟩ ⟨-, ⟨z, t⟩, ⟨-, ht⟩, rfl⟩
    have hinv : P.symm (e (z, t)) = (z, t) := he.toOpenPartialHomeomorph_left_inv e
    simp only [Function.comp_apply, hinv, hmp s z t ht]
  have hcm : ContinuousOn move (univ ×ˢ Bm) := by
    rcases isEmpty_or_nonempty (↥(Y₁ ∩ Y₂) × ℝ) with hP | hP
    · rintro q ⟨-, p, -⟩
      exact hP.elim p
    let P := hd.toOpenPartialHomeomorph d
    have hs : ContinuousOn (fun p : I × M => P.symm p.2) (univ ×ˢ Bm) :=
      P.continuousOn_symm.comp continuous_snd.continuousOn fun p hp => by
        obtain ⟨q, -, hq⟩ := hp.2
        rw [← hq]
        exact P.map_source (by simp [P])
    refine (hd.continuous.comp_continuousOn ((show Continuous fun q : I × (↥(Y₁ ∩ Y₂) × ℝ) =>
      (q.2.1, (1 - (q.1 : ℝ)) * q.2.2) by fun_prop).comp_continuousOn
        (continuous_fst.continuousOn.prodMk hs))).congr ?_
    rintro ⟨s, _⟩ ⟨-, ⟨z, t⟩, ⟨-, ht⟩, rfl⟩
    have hinv : P.symm (d (z, t)) = (z, t) := hd.toOpenPartialHomeomorph_left_inv d
    simp only [Function.comp_apply, hinv, hmm s z t ht]
  have hck : ContinuousOn move (univ ×ˢ (X₂ ∩ Y₂)) :=
    continuous_snd.continuousOn.congr fun p hp => hmk p.1 p.2 hp.2
  have hcont : Continuous fun p : I × C₂ => move (p.1, p.2) :=
    ((hck.union_of_isClosed hcp (isClosed_univ.prod (hX₂.inter hY₂))
      (isClosed_univ.prod hBp)).union_of_isClosed hcm
      ((isClosed_univ.prod (hX₂.inter hY₂)).union (isClosed_univ.prod hBp))
      (isClosed_univ.prod hBm)).comp_continuous (by fun_prop) fun p => by
      rw [← prod_union, ← prod_union]
      exact ⟨trivial, p.2.2⟩
  refine ⟨C₁, C₂, Tp, Tm, fun y hy => ?_, ?_, ((hX₂.inter hY₂).union hBp).union hBm, ?_, hlev,
    (isCompact_range (he.continuous.comp (by fun_prop))).isClosed,
    (isCompact_range (hd.continuous.comp (by fun_prop))).isClosed, ?_, hK,
    ⟨fun x => move (1, x), hcont.comp (Continuous.prodMk_right 1)⟩,
    { toFun := fun p => move (p.1, p.2)
      continuous_toFun := hcont
      map_zero_left := fun x => ?_
      map_one_left := fun x => rfl }, fun x => ?_, fun x hx s => hmk s x hx, fun x hx => ?_,
    fun x hx => ?_⟩
  · rw [hlev] at hy
    rcases hy with ⟨z, rfl⟩ | ⟨z, rfl⟩
    · exact exists_chart_of_band hX.manifoldInterior_level he he₁ he₂ z
    · exact exists_chart_of_band hY.manifoldInterior_level hd hd₁ hd₂ z
  · exact ((hX₁.isOpen_compl.union (he.isOpenMap _ (isOpen_univ.prod isOpen_Iio))).inter
      (hY₁.isOpen_compl.union (hd.isOpenMap _ (isOpen_univ.prod isOpen_Iio)))).isClosed_compl
  · refine eq_univ_of_forall fun y => ?_
    by_cases h : y ∈ Dp ∩ Dm
    swap
    · exact .inl h
    right
    by_cases hy : y ∈ X₂
    · by_cases hy' : y ∈ Y₂
      · exact .inl (.inl ⟨hy, hy'⟩)
      · obtain ⟨⟨z, t⟩, ⟨-, ht⟩, rfl⟩ := h.2.resolve_left fun h => h (hY' y hy')
        refine .inr ⟨(z, t), ⟨trivial, ?_, le_of_lt ht⟩, rfl⟩
        exact le_of_not_gt fun h => hdm z t h (hY' _ hy')
    · obtain ⟨⟨z, t⟩, ⟨-, ht⟩, rfl⟩ := h.1.resolve_left fun h => h (hX' y hy)
      refine .inl (.inr ⟨(z, t), ⟨trivial, ?_, le_of_lt ht⟩, rfl⟩)
      exact le_of_not_gt fun h => hem z t h (hX' _ hy)
  · rw [disjoint_left]
    rintro _ ⟨z, rfl⟩ ⟨z', (h : d (z', 1) = e (z, 1))⟩
    exact one_ne_zero (hBB z 1 z' 1 zero_le_one zero_le_one h.symm).1
  · show move (0, (x : M)) = x
    rcases x.2 with (h | ⟨⟨z, t⟩, ⟨-, ht⟩, he'⟩) | ⟨⟨z, t⟩, ⟨-, ht⟩, hd'⟩
    · exact hmk 0 _ h
    · simp only [← he', hmp 0 z t ht]
      simp
    · simp only [← hd', hmm 0 z t ht]
      simp
  · show move (1, (x : M)) ∈ _
    rcases x.2 with (h | ⟨⟨z, t⟩, ⟨-, ht⟩, he'⟩) | ⟨⟨z, t⟩, ⟨-, ht⟩, hd'⟩
    · rwa [hmk 1 _ h]
    · rw [← he', hmp 1 z t ht]
      simp only [Icc.coe_one, sub_self, zero_mul]
      exact ⟨(he0 z).symm ▸ z.2.2, (heX z 0 le_rfl).2⟩
    · rw [← hd', hmm 1 z t ht]
      simp only [Icc.coe_one, sub_self, zero_mul]
      exact ⟨(hdY z 0 le_rfl).2, (hd0 z).symm ▸ z.2.2⟩
  · obtain ⟨z, hz⟩ := hx
    show move (1, (x : M)) ∈ _
    rw [← hz, hmp 1 z 1 (right_mem_Icc.2 zero_le_one)]
    simp only [Icc.coe_one, sub_self, zero_mul, he0]
    exact z.2
  · obtain ⟨z, hz⟩ := hx
    show move (1, (x : M)) ∈ _
    rw [← hz, hmm 1 z 1 (right_mem_Icc.2 zero_le_one)]
    simp only [Icc.coe_one, sub_self, zero_mul, hd0]
    exact z.2

end HasLevelCharts

end CyclicSurgery.Compress

end
