/-
The reference diagram of a leaf and the same leaf at every level and region.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LoopCoupon.OffLines
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.SlabFigure
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.BlockBoundary
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.LeafMoved
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.LevelChange

/-!
# The reference of a leaf

A diagram of a leaf between the strands of the reference region, with the lines over the slots
between, is a diagram between all the strands of the reference.  The figure that shows the leaf
at the reference along the band of one level shows it, moved, at every region along the band of
every level.

## Main results

* `FieldTheoryResults.Orbifold.exists_blockDiagram`: the reference diagram and a compact set holding the
  figure of the leaf.
* `FieldTheoryResults.Orbifold.IsRegionMotion.exists_leafAtLevel`: the leaf at a level and a region.
-/

open Set Filter Function Topology RibbonGraphB Manifold CategoryTheory MonoidalCategory DGGPR
open scoped Manifold ContDiff Topology
open DefectTQFT.SurgeryHQFT.OpenBook DefectTQFT.SurgeryHQFT.OpenBook.Model
open DefectTQFT.SurgeryHQFT.OpenBook.Cell (BookShears BookChoices BookScene straightPoint centroid
  straightDomain)
open DefectTQFT.SurgeryHQFT.OpenBook.Coordinates (seamPlace)
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (rowTable slots PageStrand restPath)
open SkeinStructure.GraphBasis (Model.bordism Model.surface Model.toSpace)
open Canon.HandlebodyProfile (edge)

universe v u

noncomputable section

namespace FieldTheoryResults.Orbifold

/-- A slot is no straight point of the domain. -/
theorem slots_notMem_straightDomain {n : ℕ} (k : Fin n) :
    slots n k ∉ straightDomain (slots n) := fun h =>
  h.2 k ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by simp [position]; ring⟩

variable {Cat : Type u} {g : ℕ}

/-- The places of the slots of the reference, with their colours. -/
private def slotPart (sl : Fin g → Cat) : Boundary Cat where
  pts := range fun k : Fin g =>
    (seamPlace (g + 2) (.inr ⟨1 + k, by omega⟩), ((1 : ℝ), (0 : ℝ)), sl k, false)
  finite := finite_range _
  mem_openSquare := by rintro _ ⟨k, rfl⟩; exact Coordinates.seamPlace_mem _
  framing_ne_zero := by rintro _ ⟨k, rfl⟩; simp
  position_injective := by
    rintro _ ⟨k, rfl⟩ _ ⟨k', rfl⟩ h
    obtain rfl : k = k' := Fin.ext (by
      simpa [Fin.ext_iff] using Sum.inr_injective (seamPlace_injective _ h))
    rfl

variable [Category.{v} Cat] [MonoidalCategory Cat] [RightRigidCategory Cat]
  {δ : RegionIndex g → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)} {h₀ : 1 + g ≤ g + 2}
  {K₀ : ℝ × ℝ × ℝ → ℂ} {w : List (Fin (g + 2 - 1) × Bool)} {s : BookShears w} {slack : ℝ}
  {C : BookChoices s slack}

/-- **The reference diagram of a leaf.**  The figure of a diagram of the region lies in a compact
set of the slab, and with the lines over the slots it is a diagram between the strands of the
reference. -/
theorem exists_blockDiagram (hK₀ : IsRegionChart h₀ δ K₀) (E₀ : BookScene C) {t₀ : ℝ}
    (ht₀ : t₀ < E₀.margin) (X : Cat) {colS : PageStrand (g + 2) → Cat}
    (hcol : ∀ x, colS (.inl (regionTri h₀ x)) = X)
    (Ed : Diagram (rowPoints colS (range (regionTri h₀))) (rowPoints colS (range (regionTri h₀))))
    (hEd : Ed.support ∩ openCube ⊆
      seamBox E₀ t₀ '' (lensPlace K₀ t₀ E₀.margin '' openRounded g))
    {F₀ : Figure Cat} (hF₀ : F₀.map (seamBox E₀ t₀) = Ed.figure) :
    ∃ K' : Set (ℝ × ℝ × ℝ), IsCompact K' ∧ LiesIn F₀ K' ∧
      (∀ p ∈ K', p ∈ lensPlace K₀ t₀ E₀.margin '' openRounded g ∨ ∃ x : RegionIndex g,
        straightPoint p = centroid (slots (g + 2)) (rowTable (g + 2) (regionTri h₀ x)) ∧
          p.2.2 ∈ ({t₀, E₀.margin} : Set ℝ)) ∧
      ∀ sl : Fin g → Cat, ∃ D₀ : Diagram (blockBoundary X sl) (blockBoundary X sl),
        D₀.figure = F₀.map (seamBox E₀ t₀) ⊔ blockSlots sl := by
  classical
  obtain ⟨-, Sv, hSv, hleft, -⟩ := exists_seamCoordinates E₀ ht₀
  set Ψ := seamBox E₀ t₀
  have hL : E₀.margin - t₀ ≠ 0 := (sub_pos.2 ht₀).ne'
  -- the points of the diagram
  have hpts : ∀ y ∈ Ed.support, (∃ q ∈ openRounded g, y = Ψ (lensPlace K₀ t₀ E₀.margin q)) ∨
      ∃ (x : RegionIndex g) (p : ℝ × ℝ × ℝ), y = Ψ p ∧
        straightPoint p = restPath (g + 2) (.inl (regionTri h₀ x)) ∧
        p.2.2 ∈ ({t₀, E₀.margin} : Set ℝ) := fun y hy => by
    rcases DGGPR.mem_openCube_or_face Ed hy with hc | ⟨top, a, ha, rfl⟩
    · obtain ⟨_, ⟨q, hq, rfl⟩, rfl⟩ := hEd ⟨hy, hc⟩
      exact Or.inl ⟨q, hq, rfl⟩
    · obtain ⟨_, ⟨_, ⟨x, rfl⟩, rfl⟩, rfl⟩ :
          a ∈ (rowPoints colS (range (regionTri h₀))).pts := by simpa using ha
      refine Or.inr ⟨x, ((restPath (g + 2) (.inl (regionTri h₀ x))).re,
        (restPath (g + 2) (.inl (regionTri h₀ x))).im, if top then t₀ else E₀.margin), ?_,
        Complex.ext rfl rfl, by cases top <;> simp⟩
      have e := seamRead_restPath E₀ (.inl (regionTri h₀ x))
      refine Eq.symm (Prod.ext ?_ (Prod.ext ?_ ?_))
      · exact (congrArg Prod.fst e :)
      · exact (congrArg Prod.snd e :)
      · show (E₀.margin - _) / (E₀.margin - t₀) = _
        cases top <;> simp [RibbonGraphB.level, div_self hL]
  have hR : Ed.support ⊆ range Ψ := fun y hy => by
    rcases hpts y hy with ⟨q, -, rfl⟩ | ⟨x, p, rfl, -⟩ <;> exact mem_range_self _
  refine ⟨Sv '' Ed.support, Ed.isCompact_support.image_of_continuousOn (hSv.continuousOn.mono hR),
    ⟨fun z hz => ⟨_, ?_, hleft z.1⟩, fun q hq e => ⟨_, ?_, hleft (q.1 e)⟩⟩, ?_, fun sl => ?_⟩
  · exact Ed.fst_mem_support_of_mem_figure (z := (Ψ z.1, fderiv ℝ Ψ z.1 z.2.1,
      fderiv ℝ Ψ z.1 z.2.2.1, z.2.2.2)) ((congrArg Prod.fst hF₀).subset ⟨z, hz, rfl⟩)
  · have hm : ((Ψ ∘ q.1, q.2) : (unitSquare → ℝ × ℝ × ℝ) × _) ∈ Ed.figure.2 :=
      (congrArg Prod.snd hF₀).subset ⟨q, hq, rfl⟩
    exact Ed.apply_mem_support_of_mem_figure hm e
  · rintro _ ⟨y, hy, rfl⟩
    rcases hpts y hy with ⟨q, hq, rfl⟩ | ⟨x, p, rfl, hp⟩
    · exact Or.inl ⟨q, hq, (hleft _).symm⟩
    · rw [hleft]
      exact Or.inr ⟨x, hp⟩
  -- the lines over the slots
  set S := slotPart sl
  have hdisj : Disjoint Ed.support S.cylinderDiagram.support := disjoint_left.2 fun y hy hy' => by
    obtain ⟨k, u, e⟩ : ∃ (k : Fin g) (u : ℝ), y = ((seamPlace (g + 2) (.inr ⟨1 + k, by omega⟩)).1,
        (seamPlace (g + 2) (.inr ⟨1 + k, by omega⟩)).2, u) := by
      rw [Diagram.mem_support_iff_figure, Boundary.figure_cylinderDiagram] at hy'
      rcases hy' with ⟨z, hz, rfl⟩ | ⟨q, hq, -⟩
      · obtain ⟨_, ⟨k, rfl⟩, u, -, -, -, -, -, -, rfl⟩ := hz
        exact ⟨k, u, rfl⟩
      · exact absurd hq (notMem_empty _)
    have hk : ∀ p, y = Ψ p → straightPoint p = slots (g + 2) ⟨1 + k, by omega⟩ := fun p hp => by
      have h : seamRead E₀ (straightPoint p) = seamPlace (g + 2) (.inr ⟨1 + k, by omega⟩) :=
        congrArg (fun q : ℝ × ℝ × ℝ => (q.1, q.2.1)) (hp.symm.trans e)
      exact seamRead_injective E₀ (h.trans (seamRead_restPath E₀ _).symm)
    rcases hpts y hy with ⟨q, hq, rfl⟩ | ⟨x, p, rfl, hp, -⟩
    · obtain ⟨x, r, hx, hlt⟩ := hK₀.image_inside.subset (mem_image_of_mem _ hq)
      refine slots_notMem_straightDomain (n := g + 2) ⟨1 + k, by omega⟩ ?_
      rw [← hk _ rfl, show straightPoint (lensPlace K₀ t₀ E₀.margin q) = (K₀ q, q.2.2).1 from
        Complex.ext rfl rfl, ← hx]
      exact ((hK₀.profile_pos_iff x r).1 ((sq_nonneg _).trans_lt hlt)).2
    · exact Sum.inl_ne_inr (seamPlace_injective _ (((seamRead_restPath E₀ _).symm.trans
        (congrArg (seamRead E₀) (hp.symm.trans (hk p rfl)))).trans
          (seamRead_restPath E₀ (.inr ⟨1 + k, by omega⟩))))
  let sl' : Fin (g + 2) → Cat := fun i =>
    if h : 1 ≤ (i : ℕ) ∧ (i : ℕ) ≤ g then sl ⟨i - 1, by omega⟩ else X
  have hfac : ∀ y, regionFactor X sl y = pageFactor X sl' (regionEmb h₀ y) := fun y => by
    rw [pageFactor_regionEmb]
    refine congrArg (fun f => regionFactor X f y) (funext fun k => ?_)
    show sl k = dite _ _ _
    rw [dif_pos ⟨by simp, by have := k.2; simp; omega⟩]
    exact congrArg sl (Fin.ext (by simp))
  have hbd : (blockBoundary X sl).pts = (rowPoints colS (range (regionTri h₀))).pts ∪ S.pts := by
    refine Subset.antisymm ?_ (union_subset ?_ ?_)
    · rintro _ ⟨x | k, rfl⟩
      · exact Or.inl ⟨_, mem_image_of_mem _ (mem_range_self x), by
          simp [Coordinates.seamEnd, regionEmb, hfac, pageFactor, hcol]⟩
      · exact Or.inr ⟨k, by simp [regionEmb, regionFactor, pageFactor]⟩
    · rintro _ ⟨_, ⟨_, ⟨x, rfl⟩, rfl⟩, rfl⟩
      exact ⟨.inl x, by simp [Coordinates.seamEnd, regionEmb, hfac, pageFactor, hcol]⟩
    · rintro _ ⟨k, rfl⟩
      exact ⟨.inr k, by simp [regionEmb, regionFactor, pageFactor]⟩
  refine ⟨Ed.union S.cylinderDiagram hdisj hbd hbd, ?_⟩
  rw [Diagram.figure_union, Boundary.figure_cylinderDiagram, hF₀,
    Boundary.cylinder_eq_iSup_curveFigure, show S.pts = range _ from rfl, iSup_range]
  rfl

variable {n a : ℕ} {h : a + g ≤ n} {W : ℝ → ℂ × ℝ → ℂ}
  {mS : Set (MarkedPoint Cat (atomSurface g).surface)} {fS : mS.Finite}
  {iS : mS.InjOn MarkedPoint.pt}
  {X : BordismB (DecoratedSurface.empty : DecoratedSurface Cat).surface (atomSurface g).surface}
  {j₁ : (Model.bordism g).carrier → X.carrier}
  {j₂ : (BordismB.cylinder (atomSurface g).surface).carrier → X.carrier}

/-- **The leaf at a level and a region**: a graph that a figure shows at the reference along the
band of one level is, up to diffeomorphism, shown by the moved figure at the region along the
band of any level. -/
theorem IsRegionMotion.exists_leafAtLevel (hδ : IsRegionPattern g δ)
    (hK₀ : IsRegionChart h₀ δ K₀) (hW : IsRegionMotion (h₀ := h₀) h δ K₀ W)
    (hg : BordismB.IsGluing (Model.bordism g) (BordismB.cylinder (atomSurface g).surface) X j₁ j₂)
    {μ₀ : ℝ} (hμ₀ : 0 < μ₀) {c₀ : ℝ → ℝ} (hc₀ : IsBandLevel g μ₀ c₀)
    {j₀ : X.carrier → ℝ × ℝ × ℝ} (hj₁ : ∀ x, j₀ (j₁ x) = Model.toSpace g x)
    (hj₂ : ∀ z, j₀ (j₂ z) = (bandMap hc₀ z).1) {t₀ m₀ : ℝ} (ht : t₀ < m₀)
    {κ₀ : ℝ × ℝ × ℝ → X.carrier}
    (hj : ∀ x ∈ (𝓡∂ (2 + 1)).interior X.carrier,
      j₀ x ∈ openRounded g ∧ κ₀ (lensPlace K₀ t₀ m₀ (j₀ x)) = x)
    (hκ₀ : ∀ p ∈ lensPlace K₀ t₀ m₀ '' openRounded g,
      κ₀ p ∈ (𝓡∂ (2 + 1)).interior X.carrier ∧ lensPlace K₀ t₀ m₀ (j₀ (κ₀ p)) = p)
    (T : CobordismGraph (S := DecoratedSurface.empty) (S' := ⟨atomSurface g, mS, fS, iS⟩) X)
    {F₀ : Figure Cat}
    (hpts : ∀ p, (∃ z ∈ F₀.1, z.1 = p) ∨ (∃ q ∈ F₀.2, ∃ x, q.1 x = p) →
      p ∈ lensPlace K₀ t₀ m₀ '' openRounded g ∨ ∃ x : RegionIndex g,
        straightPoint p = centroid (slots (g + 2)) (rowTable (g + 2) (regionTri h₀ x)) ∧
          p.2.2 ∈ ({t₀, m₀} : Set ℝ))
    (hfig : T.figure = Figure.image (𝓡∂ (2 + 1)) κ₀
      (({z ∈ F₀.1 | z.1.2.2 ∈ Ioo t₀ m₀}, F₀.2) : Figure Cat))
    {μ : ℝ} (hμ : 0 < μ) {c : ℝ → ℝ} (hc : IsBandLevel g μ c) {t₂ m : ℝ} (ht' : t₂ < m) :
    ∃ (j : X.carrier → ℝ × ℝ × ℝ) (κ : ℝ × ℝ × ℝ → X.carrier)
      (T' : CobordismGraph (S := DecoratedSurface.empty) (S' := ⟨atomSurface g, mS, fS, iS⟩) X),
      (∀ x, j (j₁ x) = Model.toSpace g x) ∧ (∀ z, j (j₂ z) = (bandMap hc z).1) ∧
      (∀ x ∈ (𝓡∂ (2 + 1)).interior X.carrier,
        IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ j x ∧
        X.orientation.PreservesAt
          (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) j x ∧
        j x ∈ openRounded g ∧ κ (lensPlace (fun p => W 1 (K₀ p, p.2.2)) t₂ m (j x)) = x) ∧
      (∀ p ∈ lensPlace (fun p => W 1 (K₀ p, p.2.2)) t₂ m '' openRounded g,
        κ p ∈ (𝓡∂ (2 + 1)).interior X.carrier ∧
          lensPlace (fun p => W 1 (K₀ p, p.2.2)) t₂ m (j (κ p)) = p) ∧
      (∀ k, (⟨X, T, k⟩ : DecoratedCobordism DecoratedSurface.empty
        ⟨atomSurface g, mS, fS, iS⟩).IsDiffeomorphic ⟨X, T', k⟩) ∧
      T'.figure = Figure.image (𝓡∂ (2 + 1)) κ
        (slabInterior t₂ m (F₀.map (regionMove W t₀ m₀ t₂ m))) ∧
      ∀ p, (∃ z ∈ (F₀.map (regionMove W t₀ m₀ t₂ m)).1, z.1 = p) ∨
          (∃ q ∈ (F₀.map (regionMove W t₀ m₀ t₂ m)).2, ∃ x, q.1 x = p) →
        p ∈ lensPlace (fun p => W 1 (K₀ p, p.2.2)) t₂ m '' openRounded g ∨ ∃ x : RegionIndex g,
          straightPoint p = centroid (slots n) (rowTable n (regionTri h x)) ∧
            p.2.2 ∈ ({t₂, m} : Set ℝ) := by
  obtain ⟨j, -, -, -, hj₁', hj₂'⟩ := exists_bandReading hg (b := fun z => (bandMap hc z).1)
    (fun x y e => injective_bandMap hc (Subtype.ext e))
    (fun x hx => regular_bandMap hc fun h =>
      disjoint_left.1 (𝓡∂ (2 + 1)).disjoint_interior_boundary hx h)
    (image_bandMap_compl_top hc)
    (by
      filter_upwards [eventually_bandMap_inCollar hc] with u hu y
      exact congrArg Subtype.val (hu y))
  obtain ⟨hjd, hji, hjr⟩ := IsBandLevel.isBandReading hg hc hj₁' hj₂'
  obtain ⟨hjd₀, hji₀, -⟩ := IsBandLevel.isBandReading hg hc₀ hj₁ hj₂
  set L := lensPlace K₀ t₀ m₀
  set Ω := (𝓡∂ (2 + 1)).interior X.carrier
  -- the inverse at the reference is smooth
  have hinj := hK₀.injOn_lensPlace (t₂ := t₀) (m := m₀) ht
  have hbij : ∀ q ∈ openRounded g, Bijective (fderiv ℝ L q) := fun q hq =>
    ((LinearMap.isUnit_iff_isUnit_det _).2 (by
      have hne := (hK₀.det_lensPlace_neg ht hq).ne
      rw [← clm_det_eq_det3] at hne
      exact hne.isUnit) |> (Module.End.isUnit_iff _).1)
  obtain ⟨hO, hinv⟩ := Manifold.contDiffOn_invFunOn_of_bijective_fderiv (isOpen_openRounded g)
    (hK₀.contDiffOn_lensPlace t₀ m₀) hinj hbij
  set Lv := invFunOn L (openRounded g)
  have hLv : ∀ q ∈ openRounded g, Lv (L q) = q := fun q hq => hinj.leftInvOn_invFunOn hq
  have hjκ : ∀ q ∈ openRounded g, j₀ (κ₀ (L q)) = q := fun q hq => by
    obtain ⟨hm, e⟩ := hκ₀ _ (mem_image_of_mem L hq)
    exact hinj (hj _ hm).1 hq e
  have hκs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ κ₀ (L '' openRounded g) := by
    intro r hr
    obtain ⟨q, hq, rfl⟩ := hr
    refine ContMDiffAt.contMDiffWithinAt ?_
    set x := κ₀ (L q) with hx
    obtain ⟨hxΩ, -⟩ := hκ₀ _ (mem_image_of_mem L hq)
    obtain ⟨hl, -⟩ := hjd₀ x hxΩ
    have hback : hl.localInverse (j₀ x) = x := hl.localInverse_left_inv hl.localInverse_mem_target
    have hnh := hO.mem_nhds (mem_image_of_mem L hq)
    have hLc : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ Lv (L q) :=
      (hinv.contDiffAt hnh).contMDiffAt
    have hval : Lv (L q) = j₀ x := (hLv q hq).trans (hjκ q hq).symm
    refine ((hval ▸ hl.localInverse_contMDiffAt).comp (L q) hLc).congr_of_eventuallyEq ?_
    have hΩ : IsOpen Ω := (𝓡∂ (2 + 1)).isOpen_interior (n := (∞ : ℕ∞ω)) (by simp)
    have hlim : Tendsto Lv (𝓝 (L q)) (𝓝 (j₀ x)) := hval ▸ hLc.continuousAt.tendsto
    have hlim' : Tendsto (hl.localInverse ∘ Lv) (𝓝 (L q)) (𝓝 x) :=
      (hback ▸ hl.localInverse_contMDiffAt.continuousAt.tendsto).comp hlim
    filter_upwards [hnh, hlim.eventually (hl.localInverse.open_source.mem_nhds
      hl.localInverse_mem_source), hlim' (hΩ.mem_nhds hxΩ)] with r hr hs hΩr
    obtain ⟨q', hq', rfl⟩ := hr
    refine hji₀ (hκ₀ _ (mem_image_of_mem L hq')).1 hΩr ?_
    rw [hjκ q' hq', Function.comp_apply, hl.localInverse_right_inv hs, hLv q' hq']
  have hG : ∀ z ∈ ({z ∈ F₀.1 | z.1.2.2 ∈ Ioo t₀ m₀} : Set _), z.1 ∈ L '' openRounded g :=
    fun z hz => (hpts _ (Or.inl ⟨z, hz.1, rfl⟩)).resolve_right fun ⟨_, _, hside⟩ => by
      rcases hside with e | e
      exacts [hz.2.1.ne' e, hz.2.2.ne e]
  obtain ⟨κ₁, T₁, hκ₁, -, hdiff, hfig₁⟩ := exists_relevelled hg hc₀ hc hj₁ hj₂ hj₁' hj₂' hμ₀ hμ T
    hO hκs (fun p hp => (hκ₀ p hp).1)
    (G := (({z ∈ F₀.1 | z.1.2.2 ∈ Ioo t₀ m₀}, F₀.2) : Figure Cat)) hG hfig
  have hjκ₁ : ∀ q ∈ openRounded g, κ₁ (L q) ∈ Ω ∧ j (κ₁ (L q)) = q := fun q hq =>
    ⟨(hκ₁ _ (mem_image_of_mem L hq)).1, (hκ₁ _ (mem_image_of_mem L hq)).2.trans (hjκ q hq)⟩
  obtain ⟨κ, hκj, hκ, hmoved, hfigκ⟩ := hW.exists_leafMoved hδ hK₀ (N := X) (j := j) (κ₀ := κ₁)
    ht ht' (fun x hx => ⟨hjr.subset (mem_image_of_mem j hx),
      hji (hjκ₁ _ (hjr.subset (mem_image_of_mem j hx))).1 hx
        (hjκ₁ _ (hjr.subset (mem_image_of_mem j hx))).2⟩)
    (fun p hp => by
      obtain ⟨q, hq, rfl⟩ := hp
      exact ⟨(hjκ₁ q hq).1, congrArg L (hjκ₁ q hq).2⟩) hpts
  exact ⟨j, κ, T₁, hj₁', hj₂',
    fun x hx => ⟨(hjd x hx).1, (hjd x hx).2, hjr.subset (mem_image_of_mem j hx), hκj x hx⟩,
    hκ, hdiff, hfig₁.trans hfigκ.symm, hmoved⟩

end FieldTheoryResults.Orbifold

end
