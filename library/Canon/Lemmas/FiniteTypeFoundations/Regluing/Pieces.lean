import Canon.Lemmas.FiniteTypeFoundations.Regluing.CutPaste
import Canon.Lemmas.FiniteTypeFoundations.Regluing.Surgery

/-!
# A manifold and its regluing are made of the same pieces

Let `A` be a closed set inside the first piece, below the level `-1/4` of a bicollar.  The
interior of the first piece less `A` and the second piece enlarged by the collar above that level
cover `M` less `A`; they embed in a regluing `N` and cover `N` less the copy of `A`, and meet in
both in a collar.  The gluing map enters the two identifications of the collar only, so if it acts
trivially on abelian loops the two spaces are made of the same pieces in the sense of `CutPaste`.

## Main definitions

* `collarGlue`: the map of the enlarged second piece into the regluing;
* `IsRegluingData.cutPaste`: the data for a set `A`.
-/

open Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations.Regluing

/-- Spaces embedded with the same image are homeomorphic. -/
def homeomorphOfRangeEq {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {a : X → Z} {b : Y → Z} (ha : IsEmbedding a) (hb : IsEmbedding b)
    (h : range a = range b) : X ≃ₜ Y :=
  ha.toHomeomorph.trans ((Homeomorph.setCongr h).trans hb.toHomeomorph.symm)

theorem homeomorphOfRangeEq_apply {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {a : X → Z} {b : Y → Z} (ha : IsEmbedding a) (hb : IsEmbedding b)
    (h : range a = range b) (x : X) : b (homeomorphOfRangeEq ha hb h x) = a x :=
  congrArg Subtype.val
    (hb.toHomeomorph.apply_symm_apply (Homeomorph.setCongr h (ha.toHomeomorph x)))

theorem homeomorphOfRangeEq_symm_apply {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {a : X → Z} {b : Y → Z} (ha : IsEmbedding a) (hb : IsEmbedding b)
    (h : range a = range b) (y : Y) : a ((homeomorphOfRangeEq ha hb h).symm y) = b y :=
  (homeomorphOfRangeEq_apply ha hb h _).symm.trans
    (congrArg b ((homeomorphOfRangeEq ha hb h).apply_symm_apply y))

/-- A map of `Σ` which fixes abelian loops does so on a product with an interval. -/
theorem sameLoops_comap_prod {E : Type} [TopologicalSpace E] {a b : ℝ} (hab : a < b) (φ : C(E, E))
    (hφ : ∀ {G : Type} [CommGroup G] (τ : PathTransport E G), SameLoops (τ.comap φ) τ)
    {G : Type} [CommGroup G] (σ : PathTransport (E × Ioo a b) G) :
    SameLoops (σ.comap (φ.prodMap (ContinuousMap.id _))) σ := by
  let m : Ioo a b := ⟨(a + b) / 2, by constructor <;> linarith⟩
  let sec : C(E, E × Ioo a b) := ⟨fun z => (z, m), by fun_prop⟩
  let pr : C(E × Ioo a b, E) := ⟨Prod.fst, continuous_fst⟩
  have hm : ∀ (s : unitInterval) (t : Ioo a b),
      (1 - (s : ℝ)) * t + (s : ℝ) * m ∈ Ioo a b := fun s t =>
    (convex_Ioo a b) t.2 m.2 (by linarith [s.2.2]) s.2.1 (by ring)
  have hom : ∀ f : C(E, E), (f.prodMap (ContinuousMap.id (Ioo a b))).Homotopic
      (sec.comp (f.comp pr)) := fun f =>
    ⟨{ toFun := fun q => (f q.2.1, ⟨_, hm q.1 q.2.2⟩)
       continuous_toFun := by fun_prop
       map_zero_left := fun q => Prod.ext rfl (Subtype.ext (by simp))
       map_one_left := fun q => Prod.ext rfl (Subtype.ext (by simp [sec])) }⟩
  intro x p
  refine (sameLoops_comap_of_homotopic σ (hom φ) x p).trans ?_
  refine (((hφ (σ.comap sec)).comap pr) x p).trans ?_
  exact (sameLoops_comap_of_homotopic σ (hom (ContinuousMap.id E)) x p).symm.trans
    (σ.toFun_congr _ _ fun _ => rfl)

/-- Agreement on loops can be tested after a homeomorphism. -/
theorem SameLoops.of_comap_homeomorph {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {G : Type} [CommGroup G] {τ τ' : PathTransport X G} (e : Y ≃ₜ X)
    (h : SameLoops (τ.comap ⟨e, e.continuous⟩) (τ'.comap ⟨e, e.continuous⟩)) :
    SameLoops τ τ' := fun x p => by
  refine (τ.toFun_congr _ _ fun t => ?_).trans
    ((h _ (p.map e.symm.continuous)).trans (τ'.toFun_congr _ _ fun t => ?_))
  · exact (e.apply_symm_apply (p t)).symm
  · exact e.apply_symm_apply (p t)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N]
  {oM : Manifold.Orientation (𝓡 3) M} {oN : Manifold.Orientation (𝓡 3) N} {H₁ H₂ : Set M}
  {ψ : ↥(H₁ ∩ H₂) ≃ₜ ↥(H₁ ∩ H₂)} {j₁ j₂ : M → N} {c : ↥(H₁ ∩ H₂) × ℝ → M}

/-- The second piece with the collar above level `-1/4`, mapped into the regluing: on the collar
the gluing map is undone. -/
def collarGlue (c : ↥(H₁ ∩ H₂) × ℝ → M) (ψ : ↥(H₁ ∩ H₂) ≃ₜ ↥(H₁ ∩ H₂)) (j₁ j₂ : M → N) (x : M) :
    N :=
  open Classical in
  if x ∈ H₂ then j₂ x else Function.extend c (fun p => j₁ (c (ψ.symm p.1, p.2))) j₂ x

/-- The second piece enlarged by the collar above level `-1/4`. -/
def upperPiece (H₂ : Set M) (c : ↥(H₁ ∩ H₂) × ℝ → M) : Set M :=
  H₂ ∪ c '' (univ ×ˢ Ioi (-1 / 4 : ℝ))

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [T2Space M] [T2Space N] [IsManifold (𝓡 3) ∞ M]
  [IsManifold (𝓡 3) ∞ N] in
theorem collarGlue_of_mem {x : M} (hx : x ∈ H₂) : collarGlue c ψ j₁ j₂ x = j₂ x :=
  if_pos hx

omit [T2Space M] [T2Space N] in
theorem collarGlue_collar (hc : IsBicollar H₁ H₂ c) (h : IsRegluingData oM H₁ H₂ ψ oN j₁ j₂)
    (z : ↥(H₁ ∩ H₂)) {t : ℝ} (ht : t ≤ 0) :
    collarGlue c ψ j₁ j₂ (c (z, t)) = j₁ (c (ψ.symm z, t)) := by
  rcases ht.eq_or_lt with rfl | ht'
  · rw [collarGlue_of_mem ((hc.mem_snd_iff z 0).2 le_rfl), hc.apply_zero, hc.apply_zero, h.glue,
      ψ.apply_symm_apply]
  · rw [collarGlue, if_neg fun hh => not_le.2 ht' ((hc.mem_snd_iff z t).1 hh),
      hc.isOpenEmbedding.injective.extend_apply]

omit [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- The enlarged second piece is open. -/
theorem isOpen_upperPiece (hs : Manifold3.IsTwoSidedSplitting H₁ H₂) (hc : IsBicollar H₁ H₂ c) :
    IsOpen (upperPiece H₂ c) := by
  have : upperPiece H₂ c = H₁ᶜ ∪ c '' (univ ×ˢ Ioi (-1 / 4 : ℝ)) := by
    ext x
    constructor
    · rintro (hx | hx)
      · by_cases h1 : x ∈ H₁
        · exact Or.inr ⟨(⟨x, h1, hx⟩, 0), ⟨mem_univ _, show (-1 / 4 : ℝ) < 0 by norm_num⟩,
            hc.apply_zero _⟩
        · exact Or.inl h1
      · exact Or.inr hx
    · rintro (hx | hx)
      · exact Or.inl ((hs.2.2.1.symm.subset (mem_univ x)).resolve_left hx)
      · exact Or.inr hx
  rw [this]
  exact hs.1.isOpen_compl.union
    (hc.isOpenEmbedding.isOpenMap _ (isOpen_univ.prod isOpen_Ioi))

omit [T2Space M] [T2Space N] in
/-- The image of the open first piece is the complement of that of the second. -/
theorem IsRegluingData.image_interior_fst (hs : Manifold3.IsTwoSidedSplitting H₁ H₂)
    (h : IsRegluingData oM H₁ H₂ ψ oN j₁ j₂) : j₁ '' interior H₁ = (j₂ '' H₂)ᶜ := by
  rw [interior_fst_eq hs]
  refine Subset.antisymm ?_ fun y hy => ?_
  · rintro _ ⟨x, hx, rfl⟩ hy
    obtain ⟨z, hz, hzx⟩ := h.inter_eq.subset ⟨⟨x, hx.1, rfl⟩, hy⟩
    exact hx.2 (h.injOn_fst hz.1 hx.1 hzx ▸ hz.2)
  · obtain ⟨x, hx, rfl⟩ := (h.cover.symm.subset (mem_univ y)).resolve_right hy
    refine ⟨x, ⟨hx, fun h2 => hy ⟨ψ ⟨x, hx, h2⟩, (ψ ⟨x, hx, h2⟩).2.2, ?_⟩⟩, rfl⟩
    exact (h.glue ⟨x, hx, h2⟩).symm

variable [CompactSpace M]

/-- The enlarged second piece embeds. -/
theorem isEmbedding_collarGlue (hs : Manifold3.IsTwoSidedSplitting H₁ H₂)
    (hc : IsBicollar H₁ H₂ c) (h : IsRegluingData oM H₁ H₂ ψ oN j₁ j₂) :
    IsEmbedding ((upperPiece H₂ c).domRestrict (collarGlue c ψ j₁ j₂)) ∧
      InjOn (collarGlue c ψ j₁ j₂) (upperPiece H₂ c) := by
  set F := collarGlue c ψ j₁ j₂ with hF
  have : CompactSpace ↥(H₁ ∩ H₂) := isCompact_iff_compactSpace.1 hs.2.2.2.1
  let S : Set (↥(H₁ ∩ H₂) × ℝ) := univ ×ˢ Icc (-1 / 4 : ℝ) 0
  have hSc : IsCompact (c '' S) :=
    (isCompact_univ.prod isCompact_Icc).image hc.isOpenEmbedding.continuous
  let K : Set M := H₂ ∪ c '' S
  have hK : IsCompact K := hs.2.1.isCompact.union hSc
  have h1S : ∀ p ∈ S, F (c p) = j₁ (c (ψ.symm p.1, p.2)) := fun p hp =>
    collarGlue_collar hc h p.1 hp.2.2
  have hcS : ContinuousOn F (c '' S) := by
    refine hc.isOpenEmbedding.isInducing.continuousOn_image_iff.2 (ContinuousOn.congr ?_ h1S)
    exact h.continuousOn_fst.comp (hc.isOpenEmbedding.continuous.comp
      ((ψ.symm.continuous.comp continuous_fst).prodMk continuous_snd)).continuousOn
        fun q hq => (hc.mem_fst_iff _ _).2 hq.2.2
  have hcont : ContinuousOn F K :=
    ((h.continuousOn_snd.congr fun x hx => collarGlue_of_mem hx)).union_of_isClosed hcS
      hs.2.1 hSc.isClosed
  have hinj : InjOn F K := by
    have key : ∀ x ∈ H₂, ∀ p ∈ S, F x = F (c p) → x = c p := by
      intro x hx p hp he
      rw [hF, collarGlue_of_mem hx, ← hF, h1S p hp] at he
      obtain ⟨u, hu, hux⟩ := h.inter_eq.subset
        ⟨⟨_, (hc.mem_fst_iff (ψ.symm p.1) p.2).2 hp.2.2, rfl⟩, x, hx, he⟩
      have hcu := h.injOn_fst hu.1 ((hc.mem_fst_iff (ψ.symm p.1) p.2).2 hp.2.2) hux
      have hp2 : p.2 = 0 := le_antisymm hp.2.2 ((hc.mem_snd_iff (ψ.symm p.1) p.2).1 (hcu ▸ hu.2))
      obtain ⟨z, t⟩ := p
      simp only at hp2
      subst hp2
      rw [hc.apply_zero, h.glue, ψ.apply_symm_apply] at he
      rw [hc.apply_zero]
      exact h.injOn_snd hx z.2.2 he
    rintro x (hx | ⟨p, hp, rfl⟩) y (hy | ⟨p', hp', rfl⟩) he
    · rw [hF, collarGlue_of_mem hx, collarGlue_of_mem hy] at he
      exact h.injOn_snd hx hy he
    · exact key x hx p' hp' he
    · exact (key y hy p hp he.symm).symm
    · rw [h1S p hp, h1S p' hp'] at he
      have := hc.isOpenEmbedding.injective (h.injOn_fst
        ((hc.mem_fst_iff _ _).2 hp.2.2) ((hc.mem_fst_iff _ _).2 hp'.2.2) he)
      exact congrArg c (Prod.ext (ψ.symm.injective (congrArg Prod.fst this :))
        (congrArg Prod.snd this :))
  have hsub : upperPiece H₂ c ⊆ K := by
    rintro x (hx | ⟨p, hp, rfl⟩)
    · exact Or.inl hx
    · rcases le_total p.2 0 with hp' | hp'
      · exact Or.inr ⟨p, ⟨mem_univ _, (hp.2 : (-1 / 4 : ℝ) < p.2).le, hp'⟩, rfl⟩
      · exact Or.inl ((hc.mem_snd_iff p.1 p.2).2 hp')
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hKe : IsClosedEmbedding (K.domRestrict F) :=
    (continuousOn_iff_continuous_domRestrict.1 hcont).isClosedEmbedding
      (injOn_iff_injective.1 hinj)
  exact ⟨hKe.isEmbedding.comp (IsEmbedding.inclusion hsub), hinj.mono hsub⟩

omit [T2Space M] in
/-- The image of the enlarged second piece is open. -/
theorem isOpen_image_collarGlue (hs : Manifold3.IsTwoSidedSplitting H₁ H₂)
    (hc : IsBicollar H₁ H₂ c) (h : IsRegluingData oM H₁ H₂ ψ oN j₁ j₂) :
    IsOpen (collarGlue c ψ j₁ j₂ '' upperPiece H₂ c) := by
  set R : Set M := H₁ \ c '' (univ ×ˢ Ioi (-1 / 4 : ℝ)) with hR
  have hRc : IsCompact R :=
    (hs.1.inter (hc.isOpenEmbedding.isOpenMap _ (isOpen_univ.prod isOpen_Ioi)).isClosed_compl
      ).isCompact
  have : collarGlue c ψ j₁ j₂ '' upperPiece H₂ c = (j₁ '' R)ᶜ := by
    refine Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨x, hx, rfl⟩ ⟨r, hr, hrx⟩
      have hcase : x ∈ H₂ ∨ ∃ z t, x = c (z, t) ∧ -1 / 4 < t ∧ t ≤ 0 := by
        rcases hx with hx | ⟨⟨z, t⟩, ht, rfl⟩
        · exact Or.inl hx
        · rcases le_total t 0 with ht' | ht'
          · exact Or.inr ⟨z, t, rfl, ht.2, ht'⟩
          · exact Or.inl ((hc.mem_snd_iff z t).2 ht')
      rcases hcase with hx | ⟨z, t, rfl, ht, ht'⟩
      · rw [collarGlue_of_mem hx] at hrx
        obtain ⟨u, hu, hur⟩ := h.inter_eq.subset ⟨⟨r, hr.1, rfl⟩, x, hx, hrx.symm⟩
        obtain rfl := h.injOn_fst hu.1 hr.1 hur
        exact hr.2 ⟨(⟨u, hu⟩, 0), ⟨mem_univ _, show (-1 / 4 : ℝ) < 0 by norm_num⟩,
          hc.apply_zero _⟩
      · rw [collarGlue_collar hc h z ht'] at hrx
        obtain rfl := h.injOn_fst hr.1 ((hc.mem_fst_iff _ _).2 ht') hrx
        exact hr.2 ⟨(ψ.symm z, t), ⟨mem_univ _, ht⟩, rfl⟩
    · rcases h.cover.symm.subset (mem_univ y) with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
      · obtain ⟨⟨z, t⟩, ht, rfl⟩ : x ∈ c '' (univ ×ˢ Ioi (-1 / 4 : ℝ)) := by
          by_contra hh
          exact hy ⟨x, ⟨hx, hh⟩, rfl⟩
        refine ⟨c (ψ z, t), Or.inr ⟨(ψ z, t), ⟨mem_univ _, ht.2⟩, rfl⟩, ?_⟩
        rw [collarGlue_collar hc h _ ((hc.mem_fst_iff z t).1 hx), ψ.symm_apply_apply]
      · exact ⟨x, Or.inl hx, collarGlue_of_mem hx⟩
  rw [this]
  exact (hRc.image_of_continuousOn (h.continuousOn_fst.mono sdiff_subset)).isClosed.isOpen_compl

omit [T2Space M] [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] in
/-- Inside the first piece the enlarged second piece is the collar below level zero. -/
theorem interior_inter_upperPiece (hs : Manifold3.IsTwoSidedSplitting H₁ H₂)
    (hc : IsBicollar H₁ H₂ c) :
    interior H₁ ∩ upperPiece H₂ c = c '' (univ ×ˢ Ioo (-1 / 4 : ℝ) 0) := by
  rw [interior_fst_eq hs]
  refine Subset.antisymm ?_ ?_
  · rintro x ⟨⟨h1, h2⟩, hx | ⟨⟨z, t⟩, ht, rfl⟩⟩
    · exact absurd hx h2
    · exact ⟨_, ⟨mem_univ _, ht.2, not_le.1 fun h0 => h2 ((hc.mem_snd_iff z t).2 h0)⟩, rfl⟩
  · rintro _ ⟨⟨z, t⟩, ⟨-, ht, ht'⟩, rfl⟩
    exact ⟨⟨(hc.mem_fst_iff z t).2 ht'.le, fun hh => not_le.2 ht' ((hc.mem_snd_iff z t).1 hh)⟩,
      Or.inr ⟨_, ⟨mem_univ _, ht⟩, rfl⟩⟩

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {iX : X → M} {iY : Y → N}
  {A : Set M}

/-- **A manifold and its regluing are made of the same pieces**, off a closed set `A` below the
collar and its copy, when the gluing map fixes the abelian loops of the surface. -/
def IsRegluingData.cutPaste [PathConnectedSpace ↥(H₁ ∩ H₂)]
    (h : IsRegluingData oM H₁ H₂ ψ oN j₁ j₂) (hs : Manifold3.IsTwoSidedSplitting H₁ H₂)
    (hc : IsBicollar H₁ H₂ c)
    (hψ : ∀ {G : Type} [CommGroup G] (τ : PathTransport ↥(H₁ ∩ H₂) G), SameLoops (τ.comap ψ) τ)
    (hA : A ⊆ interior H₁) (hA' : ∀ z t, -1 / 4 < t → c (z, t) ∉ A)
    (hiX : IsEmbedding iX) (hX : range iX = Aᶜ) (hiY : IsEmbedding iY)
    (hY : range iY = (j₁ '' A)ᶜ) : CutPaste X Y :=
  let hF := isEmbedding_collarGlue hs hc h
  let Q := ↥(H₁ ∩ H₂) × Ioo (-1 / 4 : ℝ) 0
  let q : Q → M := fun p => c (p.1, p.2)
  have hq : IsEmbedding q :=
    hc.isOpenEmbedding.isEmbedding.comp (IsEmbedding.id.prodMap IsEmbedding.subtypeVal)
  have hqr : range q = interior H₁ ∩ upperPiece H₂ c := by
    rw [interior_inter_upperPiece hs hc]
    ext x
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨_, ⟨mem_univ _, p.2.2⟩, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(p.1, ⟨p.2, hp.2⟩), rfl⟩
  have hqA : ∀ p, q p ∉ A := fun p => hA' _ _ p.2.2.1
  have hAU : Disjoint A (upperPiece H₂ c) := by
    rw [disjoint_left]
    rintro x hx (h2 | ⟨⟨z, t⟩, ht, rfl⟩)
    · exact notMem_snd_of_mem_interior_fst hs (hA hx) h2
    · exact hA' z t ht.2 hx
  have haU : IsEmbedding (fun x : iX ⁻¹' interior H₁ => j₁ (iX x)) :=
    (h.isClosedEmbedding_fst.isEmbedding).comp
      (IsEmbedding.codRestrict (hiX.comp IsEmbedding.subtypeVal) H₁ fun x => interior_subset x.2)
  have hbU : IsEmbedding (fun y : iY ⁻¹' (j₁ '' interior H₁) => iY y) :=
    hiY.comp IsEmbedding.subtypeVal
  have hrU : range (fun x : iX ⁻¹' interior H₁ => j₁ (iX x)) =
      range (fun y : iY ⁻¹' (j₁ '' interior H₁) => iY y) := by
    ext y
    constructor
    · rintro ⟨⟨x, hx⟩, rfl⟩
      obtain ⟨y, hy⟩ : j₁ (iX x) ∈ range iY := by
        rw [hY]
        rintro ⟨a, ha, hax⟩
        have := h.injOn_fst (interior_subset (hA ha)) (interior_subset hx) hax
        exact hX.subset (mem_range_self x) (this ▸ ha)
      refine ⟨⟨y, ?_⟩, hy⟩
      rw [mem_preimage, hy]
      exact ⟨_, hx, rfl⟩
    · rintro ⟨⟨y, z, hz, hzy⟩, rfl⟩
      obtain ⟨x, rfl⟩ : z ∈ range iX := by
        rw [hX]
        exact fun hzA => hY.subset (mem_range_self y) ⟨z, hzA, hzy⟩
      exact ⟨⟨x, hz⟩, hzy⟩
  have haV : IsEmbedding (fun x : iX ⁻¹' upperPiece H₂ c => (collarGlue c ψ j₁ j₂) (iX x)) :=
    hF.1.comp (IsEmbedding.codRestrict (hiX.comp IsEmbedding.subtypeVal) _ fun x => x.2)
  have hbV : IsEmbedding (fun y : iY ⁻¹' ((collarGlue c ψ j₁ j₂) '' upperPiece H₂ c) => iY y) :=
    hiY.comp IsEmbedding.subtypeVal
  have hdis : ∀ x ∈ upperPiece H₂ c, (collarGlue c ψ j₁ j₂) x ∉ j₁ '' A := by
    rintro x hx ⟨a, ha, hax⟩
    have hax' : j₁ a = (collarGlue c ψ j₁ j₂) x := hax
    have ha1 := hA ha
    rcases hx with hx | ⟨⟨z, t⟩, ht, rfl⟩
    · rw [collarGlue_of_mem hx] at hax'
      exact (h.image_interior_fst hs).subset ⟨a, ha1, rfl⟩ ⟨x, hx, hax'.symm⟩
    · rcases le_total t 0 with ht' | ht'
      · rw [collarGlue_collar hc h z ht'] at hax'
        exact hA' _ _ ht.2
          (h.injOn_fst (interior_subset ha1) ((hc.mem_fst_iff _ _).2 ht') hax' ▸ ha)
      · rw [collarGlue_of_mem ((hc.mem_snd_iff z t).2 ht')] at hax'
        exact (h.image_interior_fst hs).subset ⟨a, ha1, rfl⟩
          ⟨_, (hc.mem_snd_iff z t).2 ht', hax'.symm⟩
  have hrV : range (fun x : iX ⁻¹' upperPiece H₂ c => (collarGlue c ψ j₁ j₂) (iX x)) =
      range (fun y : iY ⁻¹' ((collarGlue c ψ j₁ j₂) '' upperPiece H₂ c) => iY y) := by
    ext y
    constructor
    · rintro ⟨⟨x, hx⟩, rfl⟩
      obtain ⟨y, hy⟩ : (collarGlue c ψ j₁ j₂) (iX x) ∈ range iY := hY ▸ hdis _ hx
      refine ⟨⟨y, ?_⟩, hy⟩
      rw [mem_preimage, hy]
      exact ⟨_, hx, rfl⟩
    · rintro ⟨⟨y, z, hz, hzy⟩, rfl⟩
      obtain ⟨x, rfl⟩ : z ∈ range iX := hX ▸ fun hzA => disjoint_left.1 hAU hzA hz
      exact ⟨⟨x, hz⟩, hzy⟩
  let eU := homeomorphOfRangeEq haU hbU hrU
  let eV := homeomorphOfRangeEq haV hbV hrV
  have hbX : IsEmbedding
      (fun x : ↥(iX ⁻¹' interior H₁ ∩ iX ⁻¹' upperPiece H₂ c) => iX x) :=
    hiX.comp IsEmbedding.subtypeVal
  have hrX : range q =
      range (fun x : ↥(iX ⁻¹' interior H₁ ∩ iX ⁻¹' upperPiece H₂ c) => iX x) := by
    rw [hqr]
    refine Subset.antisymm (fun z hz => ?_) (range_subset_iff.2 fun x => x.2)
    obtain ⟨x, rfl⟩ : z ∈ range iX := hX ▸ fun hzA => disjoint_left.1 hAU hzA hz.2
    exact ⟨⟨x, hz⟩, rfl⟩
  let κX := homeomorphOfRangeEq hq hbX hrX
  have hqY : IsEmbedding (fun p => j₁ (q p)) :=
    (h.isClosedEmbedding_fst.isEmbedding).comp (IsEmbedding.codRestrict hq H₁ fun p =>
      (hc.mem_fst_iff _ _).2 p.2.2.2.le)
  have hbY : IsEmbedding
      (fun y : ↥(iY ⁻¹' (j₁ '' interior H₁) ∩
          iY ⁻¹' ((collarGlue c ψ j₁ j₂) '' upperPiece H₂ c)) => iY y) :=
    hiY.comp IsEmbedding.subtypeVal
  have hrY : range (fun p => j₁ (q p)) =
      range (fun y : ↥(iY ⁻¹' (j₁ '' interior H₁) ∩
          iY ⁻¹' ((collarGlue c ψ j₁ j₂) '' upperPiece H₂ c)) => iY y) := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨p, rfl⟩
      obtain ⟨y, hy⟩ : j₁ (q p) ∈ range iY := by
        rw [hY]
        rintro ⟨a, ha, hax⟩
        have := h.injOn_fst (interior_subset (hA ha))
          ((hc.mem_fst_iff p.1 p.2).2 p.2.2.2.le) hax
        exact hqA p (show c (p.1, p.2) ∈ A from this ▸ ha)
      refine ⟨⟨y, ?_, ?_⟩, hy⟩
      · rw [mem_preimage, hy]
        exact ⟨_, (hqr.subset ⟨p, rfl⟩).1, rfl⟩
      rw [mem_preimage, hy]
      refine ⟨c (ψ p.1, p.2), Or.inr ⟨(ψ p.1, (p.2 : ℝ)), ⟨mem_univ _, p.2.2.1⟩, rfl⟩, ?_⟩
      show collarGlue c ψ j₁ j₂ _ = _
      rw [collarGlue_collar hc h _ p.2.2.2.le, ψ.symm_apply_apply]
    · rintro _ ⟨⟨y, hy1, z, hz, hzy⟩, rfl⟩
      change iY y ∈ range fun p => j₁ (q p)
      have hnot : iY y ∉ j₂ '' H₂ := (h.image_interior_fst hs).subset hy1
      rcases hz with hz | ⟨⟨w, t⟩, ht, rfl⟩
      · exact absurd ⟨z, hz, (collarGlue_of_mem hz).symm.trans hzy⟩ hnot
      · rcases lt_or_ge t 0 with ht' | ht'
        · refine ⟨(ψ.symm w, ⟨t, ht.2, ht'⟩), ?_⟩
          exact ((collarGlue_collar hc h w ht'.le).symm.trans hzy)
        · exact absurd ⟨_, (hc.mem_snd_iff w t).2 ht',
            (collarGlue_of_mem ((hc.mem_snd_iff w t).2 ht')).symm.trans hzy⟩ hnot
  let κY := homeomorphOfRangeEq hqY hbY hrY
  let sU : C(Q, Q) := (⟨ψ, ψ.continuous⟩ : C(_, _)).prodMap (ContinuousMap.id _)
  let sD : C(Q, Q) := (⟨ψ.symm, ψ.symm.continuous⟩ : C(_, _)).prodMap (ContinuousMap.id _)
  have hψ' : ∀ {G : Type} [CommGroup G] (τ : PathTransport ↥(H₁ ∩ H₂) G),
      SameLoops (τ.comap ⟨ψ.symm, ψ.symm.continuous⟩) τ := fun {G} _ τ x p => by
    refine ((hψ (τ.comap ⟨ψ.symm, ψ.symm.continuous⟩)) x p).symm.trans ?_
    exact τ.toFun_congr _ _ fun t => ψ.symm_apply_apply (p t)
  have eX : ∀ p, iX (κX p).1 = q p := homeomorphOfRangeEq_apply hq hbX hrX
  have eY : ∀ p, iY (κY p).1 = j₁ (q p) := homeomorphOfRangeEq_apply hqY hbY hrY
  { U₁ := iX ⁻¹' interior H₁
    V₁ := iX ⁻¹' upperPiece H₂ c
    U₂ := iY ⁻¹' (j₁ '' interior H₁)
    V₂ := iY ⁻¹' ((collarGlue c ψ j₁ j₂) '' upperPiece H₂ c)
    isOpen := ⟨isOpen_interior.preimage hiX.continuous,
      (isOpen_upperPiece hs hc).preimage hiX.continuous,
      ((h.image_interior_fst hs) ▸
        ((hs.2.1.isCompact.image_of_continuousOn
          h.continuousOn_snd).isClosed.isOpen_compl)).preimage
          hiY.continuous,
      (isOpen_image_collarGlue hs hc h).preimage hiY.continuous⟩
    cover := by
      constructor
      · refine eq_univ_of_forall fun x => ?_
        by_cases h2 : iX x ∈ H₂
        · exact Or.inr (Or.inl h2)
        · refine Or.inl ?_
          change iX x ∈ interior H₁
          rw [interior_fst_eq hs]
          exact ⟨(hs.2.2.1.symm.subset (mem_univ _)).resolve_right h2, h2⟩
      · refine eq_univ_of_forall fun y => ?_
        by_cases h2 : iY y ∈ j₂ '' H₂
        · obtain ⟨x, hx, hxy⟩ := h2
          exact Or.inr ⟨x, Or.inl hx, (collarGlue_of_mem hx).trans hxy⟩
        · exact Or.inl ((h.image_interior_fst hs).symm.subset h2)
    isPathConnected := by
      have : PathConnectedSpace (Ioo (-1 / 4 : ℝ) 0) := isPathConnected_iff_pathConnectedSpace.1
        ((convex_Ioo _ _).isPathConnected (nonempty_Ioo.2 (by norm_num)))
      constructor
      · exact isPathConnected_iff_pathConnectedSpace.2
          (κX.surjective.pathConnectedSpace κX.continuous)
      · exact isPathConnected_iff_pathConnectedSpace.2
          (κY.surjective.pathConnectedSpace κY.continuous)
    eU := eU
    eV := eV
    sameLoops := fun {G} _ σ => by
      refine SameLoops.of_comap_homeomorph κX fun x p => ?_
      let kY : C(Q, Y) := ⟨fun p => (κY p).1, continuous_subtype_val.comp κY.continuous⟩
      refine ((σ.toFun_congr _ _ fun t => ?_).trans
        ((sameLoops_comap_prod (by norm_num) _ hψ' (σ.comap kY)) x p).symm).trans
          (σ.toFun_congr _ _ fun t => ?_)
      · apply hiY.injective
        exact (homeomorphOfRangeEq_apply haU hbU hrU _).trans
          ((congrArg j₁ (eX (p t))).trans (eY (p t)).symm)
      · apply hiY.injective
        refine ((eY (sD (p t))).trans ?_).trans (homeomorphOfRangeEq_apply haV hbV hrV _).symm
        change j₁ (q (sD (p t))) = (collarGlue c ψ j₁ j₂) (iX (κX (p t)).1)
        rw [eX]
        exact (collarGlue_collar hc h _ (p t).2.2.2.le).symm
    sameLoops' := fun {G} _ τ => by
      refine SameLoops.of_comap_homeomorph κY fun x p => ?_
      let kX : C(Q, X) := ⟨fun p => (κX p).1, continuous_subtype_val.comp κX.continuous⟩
      refine ((τ.toFun_congr _ _ fun t => ?_).trans
        ((sameLoops_comap_prod (by norm_num) _ hψ (τ.comap kX)) x p).symm).trans
          (τ.toFun_congr _ _ fun t => ?_)
      · apply hiX.injective
        refine h.injOn_fst ?_ ((eX (p t)) ▸ (hc.mem_fst_iff _ _).2 (p t).2.2.2.le) ?_
        · exact interior_subset (eU.symm _).2
        · exact (homeomorphOfRangeEq_symm_apply haU hbU hrU _).trans
            ((eY (p t)).trans (congrArg j₁ (eX (p t)).symm))
      · apply hiX.injective
        refine hF.2 ?_ ?_ ?_
        · exact (eX (sU (p t))) ▸ (hqr.subset ⟨_, rfl⟩).2
        · exact (eV.symm _).2
        · refine Eq.trans ?_ (homeomorphOfRangeEq_symm_apply haV hbV hrV _).symm
          change (collarGlue c ψ j₁ j₂) (iX (κX (sU (p t))).1) = iY (κY (p t)).1
          rw [eX, eY]
          exact (collarGlue_collar hc h _ (p t).2.2.2.le).trans
            (congrArg (fun z => j₁ (c (z, ((p t).2 : ℝ)))) (ψ.symm_apply_apply (p t).1)) }

/-- In the interior of the first piece the identification is the first map. -/
theorem IsRegluingData.cutPaste_eU_apply [PathConnectedSpace ↥(H₁ ∩ H₂)]
    (h : IsRegluingData oM H₁ H₂ ψ oN j₁ j₂) (hs : Manifold3.IsTwoSidedSplitting H₁ H₂)
    (hc : IsBicollar H₁ H₂ c)
    (hψ : ∀ {G : Type} [CommGroup G] (τ : PathTransport ↥(H₁ ∩ H₂) G), SameLoops (τ.comap ψ) τ)
    (hA : A ⊆ interior H₁) (hA' : ∀ z t, -1 / 4 < t → c (z, t) ∉ A)
    (hiX : IsEmbedding iX) (hX : range iX = Aᶜ) (hiY : IsEmbedding iY)
    (hY : range iY = (j₁ '' A)ᶜ) (x : (h.cutPaste hs hc hψ hA hA' hiX hX hiY hY).U₁) :
    iY ((h.cutPaste hs hc hψ hA hA' hiX hX hiY hY).eU x).1 = j₁ (iX x.1) :=
  homeomorphOfRangeEq_apply (Z := N) (X := ↥(iX ⁻¹' interior H₁))
    (Y := ↥(iY ⁻¹' (j₁ '' interior H₁))) (a := fun x => j₁ (iX x.1)) (b := fun y => iY y.1) _ _ _ x

end FiniteTypeFoundations.Regluing

end
