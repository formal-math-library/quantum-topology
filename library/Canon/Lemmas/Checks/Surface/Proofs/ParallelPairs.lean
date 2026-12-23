/-
Parallel curves as bounding pairs of genus one.
-/
import Canon.Lemmas.BordismPresentation.Markings.Nerve.Parallel
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Taming.Proofs.SurfaceBand
import Canon.Lemmas.SingularHomology.LoopSimplex
import Canon.Lemmas.Surface.PlanarType
import Canon.Lemmas.Surface.TypeEuler
import Canon.Surface.Torelli

/-!
# Parallel curves as bounding pairs

Two parallel curves of a closed surface bound the annulus between them and the rest of the
surface, and nothing else.  So they form a bounding pair of genus one only if the rest has genus
one, that is on a surface of genus two; and there they do, unless they separate.

* `Checks.ParallelPairs.genus_eq_two`: the surface has genus two.
* `Checks.ParallelPairs.isGenusOneBoundingPair_iff`: the parallel curves that form such a pair.
-/

open Set Topology Surface BordismPresentation.Markings AlgebraicTopology

noncomputable section

namespace Checks.ParallelPairs

variable {X : Type} [TopologicalSpace X] {g : ℕ} {a b : Set X} {φ : Circle × ℝ → X}

/-- The levels of a cylinder separate the surface all or none. -/
theorem isConnected_compl_level [T2Space X] (h : IsParallelChart univ a b φ) {s : ℝ}
    (hs : IsConnected (φ '' (univ ×ˢ {s}))ᶜ) (t : ℝ) : IsConnected (φ '' (univ ×ˢ {t}))ᶜ := by
  obtain ⟨τ, -, hst, hτ⟩ := exists_levelChange (a := min s t - 1) (b := max s t + 1) (p := s)
    (q := t) ⟨by linarith [min_le_left s t], by linarith [le_max_left s t]⟩
    ⟨by linarith [min_le_right s t], by linarith [le_max_right s t]⟩
  obtain ⟨e, he, -⟩ := h.exists_extend τ hτ
  have key : e '' (φ '' (univ ×ˢ {s})) = φ '' (univ ×ˢ {t}) := by
    rw [← image_comp, show (e : X → X) ∘ φ = φ ∘ levelMap τ from funext he, image_comp,
      show (levelMap τ : Circle × ℝ → _) = Prod.map id τ from rfl, prodMap_image_prod]
    simp [hst]
  rw [← key, ← image_compl_eq e.bijective]
  exact hs.image e e.continuous.continuousOn

/-- Outside the open annulus between parallel curves that do not separate lies a surface of genus
one less. -/
theorem isOfType_outside (hX : IsOfType X g 0 0) (h : IsParallelChart univ a b φ) {s : ℝ}
    (hs : IsConnected (φ '' (univ ×ˢ {s}))ᶜ) :
    ∃ k, k + 1 = g ∧ IsOfType ↥(openStrip φ)ᶜ k 2 0 := by
  have := hX.t2Space
  let f : ℝ ≃ₜ ℝ := (Homeomorph.addRight 1).trans (Homeomorph.mulRight₀ (2⁻¹ : ℝ) (by norm_num))
  have hf : ∀ t, f t = (t + 1) * 2⁻¹ := fun _ => rfl
  obtain ⟨k, hk, hQ⟩ := FloerTheory.BorderedUniqueness.isOfType_compl_band hX
    (β := φ ∘ levelMap f) (h.isOpenEmbedding.comp (levelMap f).isOpenEmbedding) (by
      have h2 := isConnected_compl_level h hs 2⁻¹
      convert h2 using 2
      ext x
      constructor
      · rintro ⟨u, rfl⟩
        exact ⟨(u, f 0), ⟨mem_univ _, by simp [hf]⟩, rfl⟩
      · rintro ⟨⟨u, r⟩, ⟨-, hr⟩, rfl⟩
        exact ⟨u, congrArg φ (Prod.ext rfl
          ((show f 0 = 2⁻¹ by simp [hf]).trans (mem_singleton_iff.1 hr).symm))⟩)
  refine ⟨k, hk, ?_⟩
  have key : (φ ∘ levelMap f) '' (univ ×ˢ Ioo (-1 : ℝ) 1) = openStrip φ := by
    rw [image_comp, show (levelMap f : Circle × ℝ → _) = Prod.map id f from rfl,
      prodMap_image_prod, image_id, openStrip]
    congr 2
    ext t
    constructor
    · rintro ⟨r, hr, rfl⟩
      rw [hf]
      constructor <;> linarith [hr.1, hr.2]
    · intro ht
      refine ⟨2 * t - 1, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
      rw [hf]
      ring
  rwa [key] at hQ

/-- A connected closed set with two parallel curves as its frontier is the annulus between them or
the rest of the surface. -/
theorem eq_closedStrip_or_eq_compl [T2Space X] [PreconnectedSpace X]
    (h : IsParallelChart univ a b φ) {R : Set X} (hR : IsClosed R) (hRc : IsPreconnected R)
    (hfr : frontier R = a ∪ b) : R = closedStrip φ ∨ R = (openStrip φ)ᶜ := by
  have hφ := h.isOpenEmbedding
  have hopen : ∀ I : Set ℝ, IsOpen I → IsOpen (φ '' (univ ×ˢ I)) := fun I hI =>
    hφ.isOpenMap _ (isOpen_univ.prod hI)
  have hA : closedStrip φ = openStrip φ ∪ frontier R := by rw [hfr, h.closedStrip_eq]
  have hfrR : frontier R ⊆ R := hR.frontier_subset
  have h0 : φ (1, 0) ∈ frontier R := hfr ▸ Or.inl (h.image_zero ▸ ⟨(1, 0), by simp, rfl⟩)
  have h1 : φ (1, 1) ∈ frontier R := hfr ▸ Or.inr (h.image_one ▸ ⟨(1, 1), by simp, rfl⟩)
  have hmem : ∀ p : Circle × ℝ, φ p ∈ frontier R ↔ p.2 = 0 ∨ p.2 = 1 := fun p => by
    rw [hfr, ← h.image_zero, ← h.image_one, mem_union, hφ.injective.mem_set_image,
      hφ.injective.mem_set_image]
    simp
  -- each side of the curves lies in the set or misses it
  have side : ∀ I : Set ℝ, I.OrdConnected → 0 ∉ I → 1 ∉ I →
      φ '' (univ ×ˢ I) ⊆ R ∨ Disjoint (φ '' (univ ×ˢ I)) R := by
    intro I hI hI0 hI1
    refine (((isPreconnected_univ.prod hI.isPreconnected).image φ
      hφ.continuous.continuousOn).subset_or_subset isOpen_interior hR.isOpen_compl
      (disjoint_compl_right.mono_left interior_subset) ?_).imp (·.trans interior_subset)
      fun hs => disjoint_left.2 hs
    rintro _ ⟨p, ⟨-, hp⟩, rfl⟩
    by_cases hpR : φ p ∈ R
    · refine Or.inl (by_contra fun hi => ?_)
      rcases (hmem p).1 ⟨subset_closure hpR, hi⟩ with e | e <;> rw [e] at hp
      exacts [hI0 hp, hI1 hp]
    · exact Or.inr hpR
  have hfront : ∀ I : Set ℝ, IsOpen I → φ '' (univ ×ˢ I) ⊆ R → 0 ∉ I ∧ 1 ∉ I := fun I hI hs =>
    ⟨fun hm => h0.2 (interior_maximal hs (hopen I hI) ⟨(1, 0), ⟨mem_univ _, hm⟩, rfl⟩),
      fun hm => h1.2 (interior_maximal hs (hopen I hI) ⟨(1, 1), ⟨mem_univ _, hm⟩, rfl⟩)⟩
  have hspan : ∀ x ∈ range φ, x ∈ φ '' (univ ×ˢ Iio 0) ∨ x ∈ openStrip φ ∨
      x ∈ φ '' (univ ×ˢ Ioi 1) ∨ x ∈ frontier R := by
    rintro _ ⟨p, rfl⟩
    rcases lt_trichotomy p.2 0 with k | k | k
    · exact Or.inl ⟨p, ⟨mem_univ _, k⟩, rfl⟩
    · exact Or.inr (Or.inr (Or.inr ((hmem p).2 (Or.inl k))))
    · rcases lt_trichotomy p.2 1 with l | l | l
      · exact Or.inr (Or.inl ⟨p, ⟨mem_univ _, k, l⟩, rfl⟩)
      · exact Or.inr (Or.inr (Or.inr ((hmem p).2 (Or.inr l))))
      · exact Or.inr (Or.inr (Or.inl ⟨p, ⟨mem_univ _, l⟩, rfl⟩))
  have hfrr : frontier R ⊆ range φ := by
    rw [hfr, ← h.image_zero, ← h.image_one]
    exact union_subset (image_subset_range _ _) (image_subset_range _ _)
  rcases side (Ioo 0 1) ordConnected_Ioo (by simp) (by simp) with hO | hO
  · -- the annulus lies in the set
    have hl : Disjoint (φ '' (univ ×ˢ Iio 0)) R := by
      refine (side (Iio 0) ordConnected_Iio (by simp) (by simp)).resolve_left fun hl => ?_
      refine (hfront (Iio 1) isOpen_Iio ?_).1 (by simp)
      rintro _ ⟨p, ⟨-, hp⟩, rfl⟩
      rcases hspan _ (mem_range_self p) with k | k | ⟨q, ⟨-, hq⟩, e⟩ | k
      exacts [hl k, hO k, absurd (show 1 < p.2 from hφ.injective e ▸ hq) (lt_asymm hp), hfrR k]
    have hr : Disjoint (φ '' (univ ×ˢ Ioi 1)) R := by
      refine (side (Ioi 1) ordConnected_Ioi (by simp) (by simp)).resolve_left fun hr => ?_
      refine (hfront (Ioi 0) isOpen_Ioi ?_).2 (by simp)
      rintro _ ⟨p, ⟨-, hp⟩, rfl⟩
      rcases hspan _ (mem_range_self p) with ⟨q, ⟨-, hq⟩, e⟩ | k | k | k
      exacts [absurd (show p.2 < 0 from hφ.injective e ▸ hq) (lt_asymm hp), hO k, hr k, hfrR k]
    have hV : R \ range φ = R \ closedStrip φ := by
      ext x
      refine and_congr_right fun hx => not_congr
        ⟨fun hxr => ?_, fun hxA => image_subset_range _ _ hxA⟩
      rcases hspan x hxr with k | k | k | k
      exacts [absurd hx (disjoint_left.1 hl k), hA ▸ Or.inl k, absurd hx (disjoint_left.1 hr k),
        hA ▸ Or.inr k]
    have hclopen : IsClopen (R \ range φ) := by
      refine ⟨hR.sdiff hφ.isOpen_range, ?_⟩
      have e : R \ range φ = interior R ∩ (closedStrip φ)ᶜ := by
        rw [hV]
        ext x
        refine and_congr_left fun hx =>
          ⟨fun hxR => by_contra fun hi => ?_, fun hi => interior_subset hi⟩
        exact hx (hA ▸ Or.inr ⟨subset_closure hxR, hi⟩)
      rw [e]
      exact isOpen_interior.inter h.isCompact_closedStrip.isClosed.isOpen_compl
    rcases isClopen_iff.1 hclopen with k | k
    · refine Or.inl (Subset.antisymm ?_ (hA ▸ union_subset hO hfrR))
      rw [hV] at k
      exact sdiff_eq_empty.1 k
    · exact absurd (k.symm ▸ mem_univ (φ (1, 0)) : φ (1, 0) ∈ R \ range φ).2
        fun hn => hn (mem_range_self _)
  · -- the annulus misses the set, which is connected and so lies on both sides
    have hne : ∀ (N : Set X) (x y : X), IsOpen N → x ∈ frontier R → x ∈ N → y ∈ frontier R →
        y ∉ frontier R ∩ N → IsClosed (frontier R ∩ N) → ¬ R ∩ N ⊆ frontier R :=
      fun N x y hN hx hxN hy hyN hc hs => by
        obtain ⟨z, hzR, hzN, hz⟩ := hRc N (frontier R ∩ N)ᶜ hN hc.isOpen_compl
          (fun z hz => by
            by_cases hzN : z ∈ N
            exacts [Or.inl hzN, Or.inr fun k => hzN k.2]) ⟨x, hfrR hx, hxN⟩ ⟨y, hfrR hy, hyN⟩
        exact hz ⟨hs ⟨hzR, hzN⟩, hzN⟩
    have hlev : ∀ t : ℝ, IsClosed (φ '' (univ ×ˢ {t})) := fun t =>
      ((isCompact_univ.prod isCompact_singleton).image hφ.continuous).isClosed
    have hl : φ '' (univ ×ˢ Iio 0) ⊆ R := by
      refine (side (Iio 0) ordConnected_Iio (by simp) (by simp)).resolve_right fun hl => ?_
      have e : frontier R ∩ φ '' (univ ×ˢ Iio 1) = φ '' (univ ×ˢ {0}) := by
        ext x
        constructor
        · rintro ⟨hx, p, ⟨-, hp⟩, rfl⟩
          exact ⟨p, ⟨mem_univ _, ((hmem p).1 hx).resolve_right (ne_of_lt hp)⟩, rfl⟩
        · rintro ⟨p, ⟨-, hp⟩, rfl⟩
          exact ⟨(hmem p).2 (Or.inl hp), p, ⟨mem_univ _, by simp [mem_singleton_iff.1 hp]⟩, rfl⟩
      refine hne (φ '' (univ ×ˢ Iio 1)) (φ (1, 0)) (φ (1, 1)) (hopen _ isOpen_Iio) h0
        ⟨(1, 0), by simp, rfl⟩ h1 ?_ (e ▸ hlev 0) ?_
      · rw [e, hφ.injective.mem_set_image]
        simp
      · rintro _ ⟨hpR, p, ⟨-, hp⟩, rfl⟩
        rcases hspan _ (mem_range_self p) with k | k | ⟨q, ⟨-, hq⟩, e⟩ | k
        exacts [absurd hpR (disjoint_left.1 hl k), absurd hpR (disjoint_left.1 hO k),
          absurd (show 1 < p.2 from hφ.injective e ▸ hq) (lt_asymm hp), k]
    have hr : φ '' (univ ×ˢ Ioi 1) ⊆ R := by
      refine (side (Ioi 1) ordConnected_Ioi (by simp) (by simp)).resolve_right fun hr => ?_
      have e : frontier R ∩ φ '' (univ ×ˢ Ioi 0) = φ '' (univ ×ˢ {1}) := by
        ext x
        constructor
        · rintro ⟨hx, p, ⟨-, hp⟩, rfl⟩
          exact ⟨p, ⟨mem_univ _, ((hmem p).1 hx).resolve_left (ne_of_gt hp)⟩, rfl⟩
        · rintro ⟨p, ⟨-, hp⟩, rfl⟩
          exact ⟨(hmem p).2 (Or.inr hp), p, ⟨mem_univ _, by simp [mem_singleton_iff.1 hp]⟩, rfl⟩
      refine hne (φ '' (univ ×ˢ Ioi 0)) (φ (1, 1)) (φ (1, 0)) (hopen _ isOpen_Ioi) h1
        ⟨(1, 1), by simp, rfl⟩ h0 ?_ (e ▸ hlev 1) ?_
      · rw [e, hφ.injective.mem_set_image]
        simp
      · rintro _ ⟨hpR, p, ⟨-, hp⟩, rfl⟩
        rcases hspan _ (mem_range_self p) with ⟨q, ⟨-, hq⟩, e⟩ | k | k | k
        exacts [absurd (show p.2 < 0 from hφ.injective e ▸ hq) (lt_asymm hp),
          absurd hpR (disjoint_left.1 hO k), absurd hpR (disjoint_left.1 hr k), k]
    have hcov : range φ ⊆ openStrip φ ∪ R := fun x hx => by
      rcases hspan x hx with k | k | k | k
      exacts [Or.inr (hl k), Or.inl k, Or.inr (hr k), Or.inr (hfrR k)]
    have hclopen : IsClopen (openStrip φ ∪ R) := by
      constructor
      · have e : openStrip φ ∪ R = closedStrip φ ∪ R := by
          rw [hA, union_assoc, union_eq_right.2 hfrR]
        exact e ▸ h.isCompact_closedStrip.isClosed.union hR
      · have e : openStrip φ ∪ R = range φ ∪ interior R := by
          refine Subset.antisymm (union_subset ((image_subset_range _ _).trans subset_union_left)
            fun x hx => ?_) (union_subset hcov (interior_subset.trans subset_union_right))
          by_cases hi : x ∈ interior R
          exacts [Or.inr hi, Or.inl (hfrr ⟨subset_closure hx, hi⟩)]
        exact e ▸ hφ.isOpen_range.union isOpen_interior
    refine Or.inr (Subset.antisymm (fun x hx hxO => disjoint_left.1 hO hxO hx) fun x hx => ?_)
    rcases isClopen_iff.1 hclopen with k | k
    · exact absurd (k ▸ Or.inr (hfrR h0) : φ (1, 0) ∈ (∅ : Set X)) (notMem_empty _)
    · exact (k.symm ▸ mem_univ x : x ∈ openStrip φ ∪ R).resolve_left hx

/-- The frontier of the outside of the annulus consists of the two curves. -/
theorem frontier_compl_openStrip [T2Space X] (h : IsParallelChart univ a b φ) :
    frontier (openStrip φ)ᶜ = a ∪ b := by
  have hcl : closure (openStrip φ) = closedStrip φ := by
    refine Subset.antisymm (closure_minimal (image_mono (prod_mono_right Ioo_subset_Icc_self))
      h.isCompact_closedStrip.isClosed) ?_
    have := image_closure_subset_closure_image h.isOpenEmbedding.continuous
      (s := (univ : Set Circle) ×ˢ Ioo (0 : ℝ) 1)
    rwa [closure_prod_eq, closure_univ, closure_Ioo zero_ne_one] at this
  rw [frontier_compl, frontier, hcl, h.isOpen_openStrip.interior_eq, h.closedStrip_eq,
    union_sdiff_left, h.disjoint_openStrip.symm.sdiff_eq_left]

/-- The closed annulus between two parallel curves has genus zero and two boundary circles. -/
theorem isOfType_closedStrip (h : IsParallelChart univ a b φ) :
    IsOfType ↥(closedStrip φ) 0 2 0 := by
  have hf : IsEmbedding (φ ∘ Prod.map id Subtype.val : Circle × unitInterval → X) :=
    h.isOpenEmbedding.isEmbedding.comp (IsEmbedding.id.prodMap IsEmbedding.subtypeVal)
  have hr : range (φ ∘ Prod.map id Subtype.val : Circle × unitInterval → X) = closedStrip φ := by
    rw [range_comp, range_prodMap, range_id, Subtype.range_val]
    rfl
  exact isOfType_cylinder.of_homeomorph (hf.toHomeomorph.trans (Homeomorph.setCongr hr))

/-- If what lies outside the open annulus is connected, no level of the cylinder separates. -/
theorem isConnected_compl_middle (h : IsParallelChart univ a b φ)
    (hc : IsConnected (openStrip φ)ᶜ) : IsConnected (φ '' (univ ×ˢ {2⁻¹}))ᶜ := by
  have hφ := h.isOpenEmbedding
  have hmem : ∀ t : ℝ, t ∉ Ioo (0 : ℝ) 1 → φ (1, t) ∈ (openStrip φ)ᶜ := fun t ht k =>
    ht ((hφ.injective.mem_set_image.1 k).2)
  have hside : ∀ I : Set ℝ, I.OrdConnected → I.Nonempty → IsConnected (φ '' (univ ×ˢ I)) :=
    fun I hI hne => (isConnected_univ.prod ⟨hne, hI.isPreconnected⟩).image φ
      hφ.continuous.continuousOn
  have e : (φ '' (univ ×ˢ {2⁻¹}))ᶜ =
      (openStrip φ)ᶜ ∪ φ '' (univ ×ˢ Ico 0 2⁻¹) ∪ φ '' (univ ×ˢ Ioc 2⁻¹ 1) := by
    ext x
    by_cases hx : x ∈ openStrip φ
    · obtain ⟨p, ⟨-, hp⟩, rfl⟩ := hx
      simp only [mem_compl_iff, mem_union, hφ.injective.mem_set_image, openStrip, mem_prod,
        mem_univ, true_and, mem_singleton_iff, hp, not_true_eq_false, false_or, mem_Ico, mem_Ioc,
        hp.1.le, hp.2.le, and_true]
      exact ne_iff_lt_or_gt
    · have h2 : (2⁻¹ : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
      exact iff_of_true (fun hx' => hx (image_mono (prod_mono_right
        (singleton_subset_iff.2 h2)) hx')) (Or.inl (Or.inl hx))
  have h1 : IsConnected ((openStrip φ)ᶜ ∪ φ '' (univ ×ˢ Ico 0 2⁻¹)) :=
    .union ⟨φ (1, 0), hmem 0 (by simp), (1, 0), by simp, rfl⟩ hc
      (hside _ ordConnected_Ico ⟨0, by simp⟩)
  rw [e]
  exact .union ⟨φ (1, 1), Or.inl (hmem 1 (by simp)), (1, 1), by norm_num, rfl⟩ h1
    (hside _ ordConnected_Ioc ⟨1, by norm_num⟩)

/-- Two parallel curves of a closed surface that form a bounding pair of genus one, whatever the
marked points, lie on a surface of genus two. -/
theorem genus_eq_two (hX : IsOfType X g 0 0) (h : IsParallelIn univ a b) {P : Set X}
    (hP : IsGenusOneBoundingPair P a b) : g = 2 := by
  obtain ⟨φ, h⟩ := h
  obtain ⟨-, -, -, -, -, -, -, -, R, hR, hfr, hT⟩ := hP
  have := hX.t2Space
  have := hX.connectedSpace
  have := hT.connectedSpace
  have hχ := hT.eulerCharacteristic_eq_of_compact.2
  rcases eq_closedStrip_or_eq_compl h hR.isClosed
    (isPreconnected_iff_preconnectedSpace.2 inferInstance) hfr with rfl | rfl
  · rw [(isOfType_closedStrip h).eulerCharacteristic_eq_of_compact.2] at hχ
    norm_num at hχ
  · obtain ⟨k, rfl, hk⟩ := isOfType_outside hX h (isConnected_compl_middle h
      (isConnected_iff_connectedSpace.2 inferInstance))
    rw [hk.eulerCharacteristic_eq_of_compact.2] at hχ
    push_cast at hχ
    omega

/-- Two parallel curves of a closed surface form a bounding pair of genus one exactly if the
surface has genus two and they do not separate it. -/
theorem isGenusOneBoundingPair_iff (hX : IsOfType X g 0 0) (h : IsParallelIn univ a b) :
    IsGenusOneBoundingPair ∅ a b ↔ g = 2 ∧ IsConnected aᶜ := by
  refine ⟨fun hP => ⟨genus_eq_two hX h hP, by simpa using hP.2.2.2.2.2.1⟩, fun ⟨hg, ha⟩ => ?_⟩
  obtain ⟨φ, h⟩ := h
  have := hX.t2Space
  have := hX.compactSpace
  have hφ := h.isOpenEmbedding
  rw [← h.image_zero] at ha
  have hb := isConnected_compl_level h ha 1
  obtain ⟨k, hk, hQ⟩ := isOfType_outside hX h ha
  obtain rfl : k = 1 := by omega
  let c : ℝ → C(Circle, ↥(∅ : Set X)ᶜ) := fun t =>
    ⟨fun u => ⟨φ (u, t), notMem_empty _⟩, (hφ.continuous.comp (by fun_prop)).subtype_mk _⟩
  have hci : ∀ t, Function.Injective (c t) := fun t u v huv =>
    congrArg Prod.fst (hφ.injective (congrArg Subtype.val huv))
  have hcr : ∀ t, range (c t) = Subtype.val ⁻¹' (φ '' (univ ×ˢ {t})) := fun t => by
    ext x
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨(u, t), by simp, rfl⟩
    · rintro ⟨⟨u, r⟩, ⟨-, hr⟩, e⟩
      obtain rfl : r = t := hr
      exact ⟨u, Subtype.ext e⟩
  have hsc : ∀ t, IsSimpleClosedCurve (φ '' (univ ×ˢ {t})) := fun t => by
    refine ⟨fun u => φ (u, t), hφ.isEmbedding.comp (isEmbedding_prodMkLeft t), ?_⟩
    rw [prod_singleton, image_univ, ← range_comp]
    rfl
  have hh : (c 0).Homotopic (c 1) := ⟨⟨⟨fun p => ⟨φ (p.2, p.1), notMem_empty _⟩,
    (hφ.continuous.comp (by fun_prop)).subtype_mk _⟩, fun u => rfl, fun u => rfl⟩⟩
  have hloop : ∀ t, IsSimpleLoopAround ((c t).comp Circle.loopSimplex)
      (Subtype.val ⁻¹' (φ '' (univ ×ˢ {t}))) := fun t =>
    hcr t ▸ Circle.loopSimplex_comp_spec _ (hci t)
  rw [← h.image_zero, ← h.image_one]
  refine ⟨hsc 0, hsc 1, ?_, disjoint_empty _, disjoint_empty _, by rwa [union_empty],
    by rwa [union_empty], ⟨_, _, hloop 0, hloop 1,
      Circle.cycleClass_comp_loopSimplex_eq_of_homotopic ℤ hh⟩, (openStrip φ)ᶜ,
    h.isOpen_openStrip.isClosed_compl.isCompact, ?_, hQ⟩
  · rw [disjoint_image_iff hφ.injective]
    exact disjoint_left.2 fun p hp hp' => zero_ne_one (hp.2.symm.trans hp'.2)
  · rw [frontier_compl_openStrip h, h.image_zero, h.image_one]

end Checks.ParallelPairs
