/-
Which punctured surfaces are locally planar.
-/
import Canon.Lemmas.Checks.Surface.EdgeEnds
import Canon.Lemmas.FurtherNotions.LocallyPlanar.Torus
import Canon.Lemmas.Surface.IdealRealization.LoopPattern
import Canon.Lemmas.Surface.LocallyPlanarSphere

/-!
# Which punctured surfaces are locally planar

Moon and Wong define locally planar surfaces by triangulations without cycles of one or two edges
(p. 12), and describe them in the introduction (p. 3) by ideal triangulations without self-folded
edges and triangles.  Here are the exact numbers of punctures for both in genus zero and one.

* `Checks.LocallyPlanar.isWeaklyLocallyPlanar`: the surfaces of p. 12 are among those of p. 3.
* `Checks.LocallyPlanar.exists_superset_isLocallyPlanar`: the removal of finitely many more points
  makes every surface locally planar (pp. 3 and 13).
* `Checks.LocallyPlanar.three_le`: at least three punctures are needed.
* `Checks.LocallyPlanar.three_le_ncard_star`: at least three triangles meet at every puncture
  (p. 13).
* `Checks.LocallyPlanar.six_mul_add_le`: without cycles of one or two edges there are no more edges
  than pairs of punctures, so `6 g + 3 n - 6 ≤ n (n - 1) / 2`.
* `Checks.LocallyPlanar.isLocallyPlanar_sphere_iff`,
  `Checks.LocallyPlanar.isLocallyPlanar_torus_iff`: spheres are locally planar from four punctures
  on, tori from seven.
* `Checks.LocallyPlanar.isWeaklyLocallyPlanar_sphere_iff`,
  `Checks.LocallyPlanar.isWeaklyLocallyPlanar_torus_iff`: in the wider sense from four and three on.
-/

open Set Topology Surface FurtherNotions.LocallyPlanar

namespace Checks.LocallyPlanar

variable {S Sbar F E : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar} {g n : ℕ}

/-- When no edge has both ends at one puncture, the two ends of each side of the closed triangles
differ. -/
theorem corner_ne_corner_add_one {T : IdealTriangulation S F E}
    {T' : PuncturedIdealTriangulation Sbar (range ι)ᶜ F E}
    (hc : ∀ f k, T.ends ι (T.side f k) = sideEnds T' f k)
    (hT : ∀ e, ¬ (T.ends ι e).Subsingleton) (f : F) (k : Fin 3) :
    T'.faceMap f (triangleCorner k) ≠ T'.faceMap f (triangleCorner (k + 1)) := fun e =>
  hT (T.side f k) (by rw [hc, sideEnds, e, pair_eq_singleton]; exact subsingleton_singleton)

/-- **The condition on the triangles is superfluous**: when no edge of an ideal triangulation has
both ends at one puncture, no triangle is self-folded. -/
theorem isWeaklyLocallyPlanar_iff :
    IsWeaklyLocallyPlanar ι ↔ (∃ g n, IsPuncturedSurface ι g n ∧ ¬ (g = 0 ∧ n = 3)) ∧
      ∃ (F E : Type) (T : IdealTriangulation S F E), ∀ e, ¬ (T.ends ι e).Subsingleton := by
  refine ⟨fun ⟨h, F, E, T, _, hT⟩ => ⟨h, F, E, T, hT⟩, ?_⟩
  rintro ⟨⟨g, n, h, hne⟩, F, E, T, hT⟩
  obtain ⟨T', hs, hc⟩ := exists_closedTriangles h T
  exact ⟨⟨g, n, h, hne⟩, F, E, T, hs ▸ side_injective (corner_ne_corner_add_one hc hT), hT⟩

/-- **Comparison of the two notions.**  A triangulation without cycles of one or two edges has no
self-folded edge and no self-folded triangle. -/
theorem isWeaklyLocallyPlanar (hι : IsLocallyPlanar ι) : IsWeaklyLocallyPlanar ι :=
  let ⟨h, F, E, T, hT, _⟩ := hι
  isWeaklyLocallyPlanar_iff.2 ⟨h, F, E, T, hT⟩

/-- **Drilling.**  For every finite set `M` of points of a punctured surface there is a finite set
`W` containing `M` such that the surface without the points of `W` is locally planar. -/
theorem exists_superset_isLocallyPlanar (h : IsPuncturedSurface ι g n) {M : Set S}
    (hM : M.Finite) :
    ∃ W : Set S, W.Finite ∧ M ⊆ W ∧ IsLocallyPlanar fun x : ↥Wᶜ => ι x := by
  classical
  have := h.1.t2Space
  have := h.isOfType.infinite
  -- drill at least four points
  obtain ⟨A, hMA, hA⟩ := Infinite.exists_superset_card_eq hM.toFinset (max hM.toFinset.card 4)
    (le_max_left _ _)
  set P : Set Sbar := (range ι)ᶜ ∪ ι '' A
  have hP : P.Finite := h.2.2.1.union (A.finite_toSet.image ι)
  have hPc : 4 ≤ P.ncard := by
    refine le_trans ?_ (ncard_le_ncard subset_union_right hP)
    rw [ncard_image_of_injective _ h.2.1.injective, ncard_coe_finset, hA]
    exact le_max_right _ _
  have hPr : (range (Subtype.val : ↥Pᶜ → Sbar))ᶜ = P := by rw [Subtype.range_coe, compl_compl]
  have hS : IsPuncturedSurface (Subtype.val : ↥Pᶜ → Sbar) g P.ncard :=
    ⟨h.1, hP.isClosed.isOpen_compl.isOpenEmbedding_subtypeVal, by rwa [hPr], by rw [hPr]⟩
  obtain ⟨E, T₀, -⟩ := hS.isOfType.exists_idealTriangulation_glued (by omega) (by omega)
  -- subdivide twice
  obtain ⟨T₁, -, -⟩ := exists_closedTriangles hS T₀
  obtain ⟨V₂, T₂, hV₂, hT₂⟩ := T₁.exists_distinct_ends
  obtain ⟨V, T, hV₂V, hT, hT'⟩ := exists_simple T₂ hT₂
  have hPV : P ⊆ V := hPr ▸ hV₂.trans hV₂V
  have hV := T.finite_punctures
  have hr : range (fun x : ↥(ι ⁻¹' V)ᶜ => ι x) = Vᶜ := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact x.2
    · intro hy
      obtain ⟨x, rfl⟩ := not_not.1 fun hy' => hy (hPV (Or.inl hy'))
      exact ⟨⟨x, hy⟩, rfl⟩
  have ho : IsOpenEmbedding fun x : ↥(ι ⁻¹' V)ᶜ => ι x :=
    h.2.1.comp ((hV.isClosed.preimage h.2.1.continuous).isOpen_compl.isOpenEmbedding_subtypeVal)
  let e := ho.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr)
  refine ⟨ι ⁻¹' V, hV.preimage h.2.1.injective.injOn, fun x hx =>
    hPV (Or.inr ⟨x, hMA (hM.mem_toFinset.2 hx), rfl⟩),
    isLocallyPlanar_of_corners (g := g) ⟨h.1, ho, by rwa [hr, compl_compl], rfl⟩ (fun h3 => ?_)
      (T.toIdealTriangulation.congr e.symm) (c := fun q l => T.faceMap q (triangleCorner l))
      (closure_edgeSet_inter _ T.continuous_faceMap (fun q x => ?_) fun q l => ?_) hT hT'⟩
  · have := ncard_le_ncard hPV hV
    rw [hr, compl_compl] at h3
    omega
  · exact (congrArg Subtype.val (e.apply_symm_apply (T.toIdealTriangulation.faceMap q x))).symm
  · rw [hr, notMem_compl_iff, T.faceMap_mem_iff]
    exact ⟨l, Pi.single_eq_same l 1⟩

/-! ### The number of punctures -/

/-- At least three punctures are needed, the corners of a triangle. -/
theorem three_le (h : IsPuncturedSurface ι g n) (hι : IsWeaklyLocallyPlanar ι) : 3 ≤ n := by
  obtain ⟨-, F, E, T, -, hT⟩ := hι
  have := h.isOfType.connectedSpace
  obtain ⟨f, -, -⟩ := T.exists_faceMap_eq (Classical.arbitrary S)
  obtain ⟨T', -, hc⟩ := exists_closedTriangles h T
  have hinj : Function.Injective fun k => T'.faceMap f (triangleCorner k) := fun k l hkl =>
    by_contra fun hne => corner_ne (corner_ne_corner_add_one hc hT) f hne hkl
  have h3 := ncard_le_ncard (range_subset_iff.2 fun k => (T'.faceMap_mem_iff f _).2
    ⟨k, Pi.single_eq_same k 1⟩ : range (fun k => T'.faceMap f (triangleCorner k)) ⊆ _) h.2.2.1
  rwa [← Nat.card_coe_set_eq, Nat.card_range_of_injective hinj, Nat.card_fin, h.2.2.2] at h3

/-- The ends of the third side of a triangle with three corners are those points that are an end of
exactly one of the other two sides. -/
theorem sideEnds_eq_symmDiff {P : Set Sbar} {T : PuncturedIdealTriangulation Sbar P F E}
    (hT : ∀ f k, T.faceMap f (triangleCorner k) ≠ T.faceMap f (triangleCorner (k + 1))) (f : F)
    {i j l : Fin 3} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    sideEnds T f l = symmDiff (sideEnds T f i) (sideEnds T f j) := by
  have h01 := corner_ne hT f (show (0 : Fin 3) ≠ 1 by decide)
  have h02 := corner_ne hT f (show (0 : Fin 3) ≠ 2 by decide)
  have h12 := corner_ne hT f (show (1 : Fin 3) ≠ 2 by decide)
  ext z
  fin_cases i <;> fin_cases j <;> fin_cases l <;>
    simp [sideEnds, Set.mem_symmDiff] at hij hil hjl ⊢ <;> grind

/-- **The star of a puncture** (p. 13): when no edge of an ideal triangulation has both ends at one
puncture and no two edges have the same ends, at least three triangles meet at every puncture,
unless the surface is the sphere with three punctures. -/
theorem three_le_ncard_star (h : IsPuncturedSurface ι g n) (hgn : ¬ (g = 0 ∧ n = 3)) {F E : Type}
    (T : IdealTriangulation S F E) (h1 : ∀ e, ¬ (T.ends ι e).Subsingleton)
    (h2 : Function.Injective (T.ends ι)) {v : Sbar} (hv : v ∉ range ι) :
    3 ≤ {f | ∃ k, v ∈ T.ends ι (T.side f k)}.ncard := by
  obtain ⟨T', hs, hc⟩ : ∃ T' : PuncturedIdealTriangulation Sbar (range ι)ᶜ F E, T'.side = T.side ∧
      ∀ f k, T.ends ι (T.side f k) = sideEnds T' f k := exists_closedTriangles h T
  have hcor := corner_ne_corner_add_one hc h1
  have hinj : ∀ f, Function.Injective (T.side f) := hs ▸ side_injective hcor
  have hends : ∀ {f f' k k'}, T.side f k = T.side f' k' → sideEnds T' f k = sideEnds T' f' k' :=
    fun e => sideEnds_eq T' (by rwa [hs])
  -- every side is glued to a side of another triangle
  have hpartner : ∀ f k, ∃ f' k', f' ≠ f ∧ T.side f' k' = T.side f k := fun f k => by
    have hb := T.not_isBoundarySide_of_isOfType h.isOfType f k
    unfold IdealRealization.IsBoundarySide at hb
    push Not at hb
    obtain ⟨⟨f', k'⟩, he, hne⟩ := hb
    refine ⟨f', k', ?_, he⟩
    rintro rfl
    exact hne (congrArg _ (hinj _ he))
  obtain ⟨⟨f, k⟩, rfl⟩ := T'.range_corner.symm ▸ (show v ∈ (range ι)ᶜ from hv)
  obtain ⟨f₁, k₁, hf₁, e₁⟩ := hpartner f k
  obtain ⟨f₂, k₂, hf₂, e₂⟩ := hpartner f (k + 2)
  have h3 : ∀ k : Fin 3, k ≠ k + 2 ∧ k ≠ k + 1 ∧ k + 2 ≠ k + 1 ∧ k + 2 + 1 = k ∧
      ∀ l, l = k ∨ l = k + 2 ∨ l = k + 1 := by decide
  obtain ⟨h02, h01, h21, hk, hl⟩ := h3 k
  -- if the two triangles at `v` next to `f` were one, it would have the edges of `f`
  have hne : f₁ ≠ f₂ := by
    rintro rfl
    have h12 : k₁ ≠ k₂ := fun e => h02 (hinj f (e₁.symm.trans (e ▸ e₂)))
    have h3' : ∀ a b : Fin 3, a ≠ b → ∃ c, a ≠ c ∧ b ≠ c ∧ ∀ l, l = a ∨ l = b ∨ l = c := by decide
    obtain ⟨k₃, h13, h23, hl'⟩ := h3' k₁ k₂ h12
    have e₃ : T.side f₁ k₃ = T.side f (k + 1) := h2 ((hc f₁ k₃).trans (Eq.trans (by
      rw [sideEnds_eq_symmDiff hcor f₁ h12 h13 h23, sideEnds_eq_symmDiff hcor f h02 h01 h21,
        hends e₁, hends e₂]) (hc f (k + 1)).symm))
    have hall : ∀ l, ∃ l', T.side f₁ l' = T.side f l := fun l => by
      obtain rfl | rfl | rfl := hl l
      exacts [⟨_, e₁⟩, ⟨_, e₂⟩, ⟨_, e₃⟩]
    have hall' : ∀ l', ∃ l, T.side f l = T.side f₁ l' := fun l' => by
      obtain rfl | rfl | rfl := hl' l'
      exacts [⟨_, e₁.symm⟩, ⟨_, e₂.symm⟩, ⟨_, e₃.symm⟩]
    have hclosed : ∀ a l m, T.side a l = T.side f m → a = f ∨ a = f₁ := fun a l m e => by
      obtain ⟨m', hm'⟩ := hall m
      obtain h | h | h := T.side_le_two (a, l) (f, m) (f₁, m') e hm'.symm
      exacts [.inl (congrArg Prod.fst h), absurd (congrArg Prod.fst h).symm hf₁,
        .inr (congrArg Prod.fst h)]
    have hlink : ∀ a b, FaceLinked T.side a b → a = f ∨ a = f₁ → b = f ∨ b = f₁ := by
      rintro a b ⟨l, m, e⟩ (rfl | rfl)
      · exact hclosed b m l e.symm
      · obtain ⟨l', hl'⟩ := hall' l
        exact hclosed b m l' (e.symm.trans hl'.symm)
    have := (h.isOfType.of_homeomorph T.toHomeomorph.symm).connectedSpace
    have hF : ∀ a, a = f ∨ a = f₁ := fun a => by
      have key : ∀ a b, Relation.EqvGen (FaceLinked T.side) a b →
          (a = f ∨ a = f₁ ↔ b = f ∨ b = f₁) := fun a b hab => by
        induction hab with
        | rel a b hab => exact ⟨hlink a b hab, hlink b a (let ⟨l, m, e⟩ := hab; ⟨m, l, e.symm⟩)⟩
        | refl a => rfl
        | symm a b _ ih => exact ih.symm
        | trans a b c _ _ ih ih' => exact ih.trans ih'
      exact (key f a (IdealRealization.eqvGen_faceLinked_of_connectedSpace f a)).1 (.inl rfl)
    have hcard : Nat.card F ≤ 2 := by
      rw [← ncard_univ, ← ncard_pair hf₁]
      exact ncard_le_ncard (fun a _ => (hF a).symm) (toFinite _)
    obtain ⟨-, hE, hFE⟩ := T.card_data_of_isOfType h.isOfType
    have := three_le h ⟨⟨g, n, h, hgn⟩, F, E, T, hinj, h1⟩
    omega
  have := T.finite_faces
  refine (ncard_eq_three.2 ⟨f, f₁, f₂, hf₁.symm, hf₂.symm, hne, rfl⟩).symm.le.trans
    (ncard_le_ncard ?_ (toFinite _))
  rintro a (rfl | rfl | rfl)
  · exact ⟨k, (hc a k).ge (.inl rfl)⟩
  · exact ⟨k₁, ((hc a k₁).trans (hends e₁)).ge (.inl rfl)⟩
  · exact ⟨k₂, ((hc a k₂).trans (hends e₂)).ge
      (.inr (congrArg (fun k => T'.faceMap f (triangleCorner k)) hk.symm))⟩

/-- **The number of edges.**  Without cycles of one or two edges there are no more edges than pairs
of punctures. -/
theorem six_mul_add_le (h : IsPuncturedSurface ι g n) (hι : IsLocallyPlanar ι) :
    6 * g + 3 * n ≤ n.choose 2 + 6 := by
  obtain ⟨-, F, E, T, hT, hinj⟩ := hι
  have := T.finite_edges
  have := Fintype.ofFinite E
  obtain ⟨T', -, hc⟩ := exists_closedTriangles h T
  have hfin (e : E) : (T.ends ι e).Finite := h.2.2.1.subset inter_subset_right
  have hle : (Finset.univ : Finset E).card ≤ (h.2.2.1.toFinset.powersetCard 2).card := by
    refine Finset.card_le_card_of_injOn (fun e => (hfin e).toFinset) (fun e _ => ?_)
      fun e _ e' _ he => hinj (Finite.toFinset_inj.1 he)
    obtain ⟨f, k, rfl⟩ := T.side_surjective e
    refine Finset.mem_coe.2 (Finset.mem_powersetCard.2
      ⟨Finite.toFinset_subset_toFinset.2 inter_subset_right, ?_⟩)
    rw [← ncard_eq_toFinset_card _ (hfin _), IdealTriangulation.ends, hc, sideEnds,
      ncard_pair (corner_ne_corner_add_one hc hT f k)]
  rw [Finset.card_powersetCard, ← ncard_eq_toFinset_card _ h.2.2.1, h.2.2.2, Finset.card_univ,
    ← Nat.card_eq_fintype_card] at hle
  have := T.card_edges_add_six_of_isOfType h.isOfType
  omega

/-- In the wider sense **spheres** are locally planar from four punctures on. -/
theorem isWeaklyLocallyPlanar_sphere_iff (h : IsPuncturedSurface ι 0 n) :
    IsWeaklyLocallyPlanar ι ↔ 4 ≤ n := by
  refine ⟨fun hι => lt_of_le_of_ne (three_le h hι) ?_, fun hn =>
    isWeaklyLocallyPlanar (h.isLocallyPlanar_sphere hn)⟩
  rintro rfl
  obtain ⟨⟨g, n, h', hne⟩, -⟩ := hι
  exact hne ⟨h'.1.genus_unique h.1, h'.2.2.2.symm.trans h.2.2.2⟩

/-- **Spheres** are locally planar from four punctures on. -/
theorem isLocallyPlanar_sphere_iff (h : IsPuncturedSurface ι 0 n) : IsLocallyPlanar ι ↔ 4 ≤ n :=
  ⟨fun hι => (isWeaklyLocallyPlanar_sphere_iff h).1 (isWeaklyLocallyPlanar hι),
    h.isLocallyPlanar_sphere⟩

/-- In the wider sense **tori** are locally planar from three punctures on. -/
theorem isWeaklyLocallyPlanar_torus_iff (h : IsPuncturedSurface ι 1 n) :
    IsWeaklyLocallyPlanar ι ↔ 3 ≤ n :=
  ⟨three_le h, isWeaklyLocallyPlanar_torus h⟩

/-- **Tori** are locally planar from seven punctures on. -/
theorem isLocallyPlanar_torus_iff (h : IsPuncturedSurface ι 1 n) : IsLocallyPlanar ι ↔ 7 ≤ n := by
  refine ⟨fun hι => ?_, isLocallyPlanar_torus h⟩
  have h3 := three_le h (isWeaklyLocallyPlanar hι)
  have h6 := six_mul_add_le h hι
  by_contra! hn
  interval_cases n <;> simp [Nat.choose] at h6

end Checks.LocallyPlanar
