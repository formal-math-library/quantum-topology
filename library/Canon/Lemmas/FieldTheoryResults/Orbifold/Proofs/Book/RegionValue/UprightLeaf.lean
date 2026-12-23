/-
A leaf with an upright collar read exactly off a part of space.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.LayerGraph
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.LeafBand
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.LevelChange
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.UprightPart

/-!
# A leaf with an upright collar

A graph in the model handlebody and a graph in the cylinder read by the band in space make a
diagram between the strands of the region.  When the second one may be exchanged for one whose
coupons off an open part of the handlebody descend in time, the diagram shows that one as it is
off the part: only a compact subset of the part is moved to set the other coupons upright.

## Main results

* `FieldTheoryResults.Orbifold.exists_uprightLeaf`: the diagram.
-/

open Set Filter Function Topology RibbonGraphB Manifold CategoryTheory MonoidalCategory DGGPR
open scoped Manifold ContDiff Topology
open DefectTQFT.SurgeryHQFT.OpenBook DefectTQFT.SurgeryHQFT.OpenBook.Model
open DefectTQFT.SurgeryHQFT.OpenBook.Cell (BookShears BookChoices BookScene straightPoint centroid)
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (rowTable slots PageStrand)
open SkeinStructure.GraphBasis (Model.bordism Model.surface Model.toSpace Model.openSolid)
open Canon.StandardSurface (lift)
open Canon.HandlebodyProfile (edge)

universe v u

noncomputable section

namespace FieldTheoryResults.Orbifold

/-- The reflection of the time. -/
private def timeFlip : (ℝ × ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ × ℝ) :=
  (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
    ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (ContinuousLinearEquiv.neg ℝ))

variable {Cat : Type u} [Category.{v} Cat] [MonoidalCategory Cat] [RightRigidCategory Cat]
  {g : ℕ} {δ : RegionIndex g → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)} {h₀ : 1 + g ≤ g + 2}
  {K₀ : ℝ × ℝ × ℝ → ℂ} {n a : ℕ} {h : a + g ≤ n} {K : ℝ × ℝ × ℝ → ℂ}
  {w : List (Fin (n - 1) × Bool)} {s : BookShears w} {slack : ℝ} {C : BookChoices s slack}
  {mS : Set (MarkedPoint Cat (atomSurface g).surface)} {fS : mS.Finite}
  {iS : mS.InjOn MarkedPoint.pt}

/-- **A leaf with an upright collar.**  The coupons of the handlebody lie in the part `P₀`; those
of the second graph of the cylinder lie in it or are off it and shown by squares descending in
time.  The graph of the diagram is that of the second graph after a move of a compact subset of the
part. -/
theorem exists_uprightLeaf (hδ : IsRegionPattern g δ) (hK₀ : IsRegionChart h₀ δ K₀)
    (hK : IsRegionChart h δ K) {r : ℝ} (hr : 0 < r) (T : Cat) (E : BookScene C) {t₂ : ℝ}
    (ht : t₂ < E.margin) (colS : PageStrand n → Cat)
    (hcol : ∀ x, colS (.inl (regionTri h x)) = T) {m : ℝ} (hm : 0 < m) {c : ℝ → ℝ}
    (hc : IsBandLevel g m c)
    (G : CobordismGraph (S := DecoratedSurface.empty) (S' := ⟨atomSurface g, mS, fS, iS⟩)
      (Model.bordism g))
    (G' G'' : CobordismGraph (S := ⟨atomSurface g, mS, fS, iS⟩) (S' := lensSurface hδ hK₀ hr T)
      (BordismB.cylinder (atomSurface g).surface))
    (hG' : ∀ m : ℤ, (⟨_, G', m⟩ : DecoratedCobordism ⟨atomSurface g, mS, fS, iS⟩
      (lensSurface hδ hK₀ hr T)).IsDiffeomorphic ⟨_, G'', m⟩)
    {P₀ : Set (ℝ × ℝ × ℝ)} (hP₀ : IsOpen P₀) (hsub : P₀ ⊆ openRounded g)
    (hG : ∀ q ∈ G.figure.2, ∀ x, Model.toSpace g (q.1 x) ∈ P₀)
    (hsplit : ∀ q ∈ G''.figure.2, (∀ x, (bandMap hc (q.1 x)).1 ∈ P₀) ∨
      (∀ x, (bandMap hc (q.1 x)).1 ∉ P₀) ∧ ∃ f : ℝ × ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ f ∧
        (∀ x ∈ unitSquare, f x ∈ lensPlace K t₂ E.margin '' openRounded g ∧
          Function.Injective (fderiv ℝ f x) ∧ (fderiv ℝ f x (0, 1)).2.2 < 0) ∧
        IsSameCoupon (fun x => f x) fun x => lensPlace K t₂ E.margin (bandMap hc (q.1 x)).1) :
    ∃ (X : DecoratedCobordism DecoratedSurface.empty (lensSurface hδ hK₀ hr T))
      (j₁ : (Model.bordism g).carrier → X.toBordismB.carrier)
      (j₂ : (BordismB.cylinder (atomSurface g).surface).carrier → X.toBordismB.carrier)
      (j : X.toBordismB.carrier → ℝ × ℝ × ℝ) (κ : ℝ × ℝ × ℝ → X.toBordismB.carrier)
      (T₁ T₂ : CobordismGraph (S := DecoratedSurface.empty) (S' := lensSurface hδ hK₀ hr T)
        X.toBordismB)
      (ψ : X.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ X.toBordismB.carrier)
      (Q : Set (ℝ × ℝ × ℝ))
      (Ed : Diagram (rowPoints colS (range (regionTri h))) (rowPoints colS (range (regionTri h))))
      (F₀ : Figure Cat),
      BordismB.IsGluing (Model.bordism g) (BordismB.cylinder (atomSurface g).surface)
        X.toBordismB j₁ j₂ ∧
      X.graph.support = j₁ '' G.support ∪ j₂ '' G'.support ∧
      {z ∈ X.graph.figure.1 | z.1 ∉ range (j₁ ∘ (Model.bordism g).outEnd)} =
        (G.figure.map j₁).1 ∪ (G'.figure.map j₂).1 ∧
      X.graph.figure.2 = (G.figure.map j₁).2 ∪ (G'.figure.map j₂).2 ∧
      (∀ x, j (j₁ x) = Model.toSpace g x) ∧ (∀ x, j (j₂ x) = (bandMap hc x).1) ∧
      (∀ x ∈ (𝓡∂ (2 + 1)).interior X.toBordismB.carrier,
        j x ∈ openRounded g ∧ κ (lensPlace K t₂ E.margin (j x)) = x) ∧
      (∀ p ∈ lensPlace K t₂ E.margin '' openRounded g,
        κ p ∈ (𝓡∂ (2 + 1)).interior X.toBordismB.carrier ∧
          lensPlace K t₂ E.margin (j (κ p)) = p) ∧
      T₁.support = j₁ '' G.support ∪ j₂ '' G''.support ∧
      {z ∈ T₁.figure.1 | z.1 ∉ range (j₁ ∘ (Model.bordism g).outEnd)} =
        (G.figure.map j₁).1 ∪ (G''.figure.map j₂).1 ∧
      T₁.figure.2 = (G.figure.map j₁).2 ∪ (G''.figure.map j₂).2 ∧
      IsCompact Q ∧ Q ⊆ P₀ ∧
      (∀ x, (x ∈ (𝓡∂ (2 + 1)).interior X.toBordismB.carrier → j x ∉ Q) → ψ x = x) ∧
      T₂.figure = T₁.figure.map ψ ∧
      (∀ m, (⟨X.toBordismB, X.graph, m⟩ : DecoratedCobordism DecoratedSurface.empty
        (lensSurface hδ hK₀ hr T)).IsDiffeomorphic ⟨X.toBordismB, T₂, m⟩) ∧
      Ed.support ∩ openCube ⊆ seamBox E t₂ '' (lensPlace K t₂ E.margin '' openRounded g) ∧
      F₀.map (seamBox E t₂) = Ed.figure ∧
      (∀ p, (∃ z ∈ F₀.1, z.1 = p) ∨ (∃ q ∈ F₀.2, ∃ x, q.1 x = p) →
        p ∈ lensPlace K t₂ E.margin '' openRounded g ∨ ∃ x : RegionIndex g,
          straightPoint p = centroid (slots n) (rowTable n (regionTri h x)) ∧
            p.2.2 ∈ ({t₂, E.margin} : Set ℝ)) ∧
      T₂.figure = Figure.image (𝓡∂ (2 + 1)) κ
        (({z ∈ F₀.1 | z.1.2.2 ∈ Ioo t₂ E.margin}, F₀.2) : Figure Cat) := by
  obtain ⟨X, j₁, j₂, hg, hsupp, hfig₁, hfig₂, -⟩ := DecoratedCobordism.exists_isGluing
    (⟨Model.bordism g, G, 0⟩ : DecoratedCobordism DecoratedSurface.empty
      ⟨atomSurface g, mS, fS, iS⟩)
    (⟨_, G', 0⟩ : DecoratedCobordism ⟨atomSurface g, mS, fS, iS⟩ (lensSurface hδ hK₀ hr T))
  obtain ⟨A⟩ := Gluing.exists_seams hg G G''
  set T₁ := A.graph hg
  have hsupp' := A.support_graph hg
  have hfig₁' := A.figure_graph_fst hg
  have hfig₂' := A.figure_graph_snd hg
  -- the reading of the band
  obtain ⟨j, -, -, -, hj₁, hj₂⟩ := exists_bandReading hg (b := fun z => (bandMap hc z).1)
    (fun x y e => injective_bandMap hc (Subtype.ext e))
    (fun x hx => regular_bandMap hc fun h =>
      disjoint_left.1 (𝓡∂ (2 + 1)).disjoint_interior_boundary hx h)
    (image_bandMap_compl_top hc)
    (by
      filter_upwards [eventually_bandMap_inCollar hc] with u hu y
      exact congrArg Subtype.val (hu y))
  obtain ⟨hjd, hji, hjr⟩ := IsBandLevel.isBandReading hg hc hj₁ hj₂
  set Ω := (𝓡∂ (2 + 1)).interior X.toBordismB.carrier
  set L := lensPlace K t₂ E.margin
  have hback : ∀ x, j x ∈ openRounded g → x ∈ Ω := fun x hx => by
    by_contra hn
    obtain ⟨y, rfl⟩ := exists_eq_outCollar_zero hn
    exact (bandMap_notMem_openRounded_iff hc _).2
      ((BordismB.cylinderOutCollar_fst_eq_one_iff _).2
        (Manifold.halfLineCoord_mk_of_nonneg le_rfl))
      (mem_of_eq_of_mem ((hj₂ _).symm.trans (congrArg j (hg.outCollar_zero y))) hx)
  obtain ⟨ε, hε, htop⟩ : ∃ ε > (0 : ℝ), ∀ u ∈ Ico (0 : ℝ) ε, ∀ (b : Bool) (v : ℝ × ℝ),
      (∀ᶠ v' in 𝓝 v, planeProfile g v' = edge) →
        (bandMap hc ((BordismB.cylinder (atomSurface g).surface).outCollar
          (Manifold.halfLineMk u, lift g b v))).1 =
            (v.1, v.2, Canon.StandardSurface.sign b * (√edge - m * u)) := by
    obtain ⟨ε, hε, hsub'⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 (eventually_bandMap_outCollar hc)
    exact ⟨ε, hε, fun u hu => hsub' hu⟩
  obtain ⟨ε', hε', hend⟩ := hg.exists_outCollar
  obtain ⟨e, hsurj, hreach⟩ := exists_reachesMiddle hδ hK₀ hr hK T colS hcol
    (N := X.toBordismB) (j := j) hm (lt_min hε hε') fun b v hv u hu => by
      have hu' : (Manifold.halfLineMk u).1 0 < ε' :=
        (Manifold.halfLineCoord_mk_of_nonneg hu.1.le).trans_lt (hu.2.trans_le (min_le_right _ _))
      rw [← hend (Manifold.halfLineMk u, lift g b v) hu', hj₂]
      refine (htop u ⟨hu.1.le, hu.2.trans_le (min_le_left _ _)⟩ b v hv).trans ?_
      cases b <;> simp [Canon.StandardSurface.sign]
  obtain ⟨κ, -, -, -, hκj, hκ, -, -, -, -, -, hκs, hκo, -⟩ :=
    exists_lensDiagram hδ hK E ht colS hjd hji hjr e hsurj hreach T₁
  -- the other coupons upright
  set O := L '' openRounded g
  have hO : IsOpen O := (Manifold.contDiffOn_invFunOn_of_bijective_fderiv (isOpen_openRounded g)
    (hK.contDiffOn_lensPlace t₂ E.margin) (hK.injOn_lensPlace ht) fun p hp =>
      ((LinearMap.isUnit_iff_isUnit_det _).2 (by
        have hne := (hK.det_lensPlace_neg ht hp).ne
        rw [← clm_det_eq_det3] at hne
        exact hne.isUnit) |> (Module.End.isUnit_iff _).1)).1
  have hjc : ContinuousOn j Ω := fun x hx =>
    (hjd x hx).1.contMDiffAt.continuousAt.continuousWithinAt
  have hmem : ∀ x ∈ Ω, j x ∈ P₀ ↔ L (j x) ∈ L '' P₀ := fun x hx => by
    refine ⟨mem_image_of_mem L, fun ⟨p, hp, e'⟩ => ?_⟩
    rwa [← hK.injOn_lensPlace ht (hsub hp) (hjr.subset (mem_image_of_mem j hx)) e']
  have hLP : L '' P₀ = O ∩ (j ∘ κ) ⁻¹' P₀ := by
    refine Subset.antisymm ?_ fun p hp => ?_
    · rintro _ ⟨q, hq, rfl⟩
      obtain ⟨x, hx, rfl⟩ := hjr.symm.subset (hsub hq)
      refine ⟨mem_image_of_mem L (hsub hq), show j (κ (L (j x))) ∈ P₀ from ?_⟩
      rwa [hκj x hx]
    · exact ⟨j (κ p), hp.2, (hκ p hp.1).2⟩
  have hLPo : IsOpen (L '' P₀) := hLP ▸ (hjc.comp hκs.continuousOn fun p hp =>
    (hκ p hp).1).isOpen_inter_preimage hO hP₀
  set R : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p => timeFlip p
  have hRR : ∀ p, R (R p) = p := fun p => by simp [R, timeFlip]
  have hRd : ∀ p, fderiv ℝ R p = (timeFlip : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ) := fun p =>
    timeFlip.fderiv
  have hβo : ∀ p ∈ R ⁻¹' O,
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
        X.toBordismB.orientation (κ ∘ R) p := fun p hp => by
    refine (hκo _ hp).comp (Manifold.Orientation.preservesAt_neg_of_det_mfderiv_neg rfl rfl
      (D := (timeFlip : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ)) (mfderiv_eq_fderiv.trans (hRd p)) ?_)
      ((hκs.contMDiffAt (hO.mem_nhds hp)).mdifferentiableAt (by simp))
      timeFlip.differentiableAt.mdifferentiableAt
    refine (clm_det_eq_det3 (timeFlip : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ)).trans_lt ?_
    norm_num [timeFlip, det3]
  have hκi : InjOn κ O := fun p hp q hq e' => by rw [← (hκ p hp).2, e', (hκ q hq).2]
  have hβimg : ∀ x, x ∈ (κ ∘ R) '' (R ⁻¹' (L '' P₀)) ↔ x ∈ Ω ∧ j x ∈ P₀ := fun x => by
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨hpO, hpP⟩ := hLP.subset hp
      exact ⟨(hκ _ hpO).1, hpP⟩
    · rintro ⟨hx, hxP⟩
      refine ⟨R (L (j x)), ?_, ?_⟩
      · show R (R (L (j x))) ∈ L '' P₀
        rw [hRR]
        exact mem_image_of_mem L hxP
      · show κ (R (R (L (j x)))) = x
        rw [hRR, hκj x hx]
  have hint : ∀ q ∈ T₁.figure.2, ∀ x, q.1 x ∈ Ω := fun q hq x => by
    obtain ⟨hne, w, ⟨cp, rfl⟩, -, σ, hσ, -⟩ := (T₁.mem_figure_snd_iff q).1 hq
    rw [hσ x]
    exact (isLocalDiffeomorphAt_chart T₁.isOpen_nhd (T₁.contMDiffOn_chart hne)
      (T₁.preservesAt_chart hne) (T₁.support_subset_nhd
        ⟨T₁.diagram.plaque_mem_support cp (σ x).2,
          T₁.diagram.plaque_mem_openCube cp _ (σ x).2⟩)).2
  obtain ⟨ψ, hψ, Q, hQ, hQP, hψfix, hup⟩ := exists_upright_part (β := κ ∘ R) (U := R ⁻¹' O)
    (hO.preimage timeFlip.continuous)
    (hκs.comp timeFlip.contDiff.contMDiff.contMDiffOn fun _ hp => hp)
    (hκi.comp timeFlip.injective.injOn fun _ hp => hp) hβo
    (hLPo.preimage timeFlip.continuous) (preimage_mono (image_mono hsub)) T₁ fun q hq => by
      rw [hfig₂'] at hq
      rcases hq with ⟨q₀, hq₀, rfl⟩ | ⟨q₀, hq₀, rfl⟩
      · refine Or.inl fun x => (hβimg _).2 ?_
        have hp : j (j₁ (q₀.1 x)) ∈ P₀ := by rw [hj₁]; exact hG _ hq₀ x
        exact ⟨hback _ (hsub hp), hp⟩
      rcases hsplit q₀ hq₀ with hin | ⟨hout, f, hf, hfq, hsame⟩
      · refine Or.inl fun x => (hβimg _).2 ?_
        have hp : j (j₂ (q₀.1 x)) ∈ P₀ := by rw [hj₂]; exact hin x
        exact ⟨hback _ (hsub hp), hp⟩
      refine Or.inr ⟨fun x hx => hout x ?_, fun x => R (f x), timeFlip.contDiff.comp hf,
        fun x hx => ?_, ?_⟩
      · have hp : j (j₂ (q₀.1 x)) ∈ P₀ := ((hβimg _).1 hx).2
        rwa [hj₂] at hp
      · obtain ⟨hfO, hfi, hf2⟩ := hfq x hx
        have hd : fderiv ℝ (fun y => R (f y)) x =
            (timeFlip : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ).comp (fderiv ℝ f x) :=
          timeFlip.comp_fderiv
        refine ⟨?_, ?_, ?_⟩
        · show R (R (f x)) ∈ O
          rwa [hRR]
        · rw [hd]
          exact timeFlip.injective.comp hfi
        · rw [hd]
          simpa [timeFlip] using hf2
      · obtain ⟨ρ, hρ, hb, hmid⟩ := hsame
        refine ⟨ρ, fun x => ?_, hb, hmid⟩
        show j₂ (q₀.1 x) = κ (R (R (f (ρ x))))
        have e' : L (j (j₂ (q₀.1 x))) = f (ρ x) := by rw [hj₂]; exact hρ x
        rw [hRR, ← e']
        exact (hκj (j₂ (q₀.1 x))
          (hint (j₂ ∘ q₀.1, q₀.2) (hfig₂'.symm.subset (Or.inr ⟨q₀, hq₀, rfl⟩)) x)).symm
  obtain ⟨κ', T₂, Ed, F₀, hκj', hκ', -, hEd, hF₀, hpts, hfig, -, -, hexact⟩ :=
    exists_lensDiagram hδ hK E ht colS hjd hji hjr e hsurj hreach (T₁.map ψ hψ)
  have hκe : ∀ p ∈ O, κ' p = κ p := fun p hp => by
    conv_lhs => rw [← (hκ p hp).2, hκj' _ (hκ p hp).1]
  obtain rfl := hexact fun q hq => by
    obtain ⟨f, hf, hfq, hs⟩ := hup q hq
    refine ⟨fun x => R (f x), timeFlip.contDiff.comp hf, fun x hx => ?_, ?_⟩
    · obtain ⟨hfO, hfi, hf2⟩ := hfq x hx
      have hd : fderiv ℝ (fun y => R (f y)) x =
          (timeFlip : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ).comp (fderiv ℝ f x) :=
        timeFlip.comp_fderiv
      refine ⟨hfO, ?_, ?_⟩
      · rw [hd]
        exact timeFlip.injective.comp hfi
      · rw [hd]
        simpa [timeFlip] using hf2
    · convert hs using 1
      funext x
      exact hκe _ (hfq x x.2).1
  have hQO : Q ⊆ R ⁻¹' O := hQP.trans (preimage_mono (image_mono hsub))
  refine ⟨X, j₁, j₂, j, κ', T₁, T₁.map ψ hψ, ψ, (fun p => j (κ (R p))) '' Q, Ed, F₀, hg, hsupp,
    hfig₁, hfig₂, hj₁, hj₂, fun x hx => ⟨hjr.subset (mem_image_of_mem j hx), hκj' x hx⟩, hκ',
    hsupp', hfig₁', hfig₂', hQ.image_of_continuousOn ((hjc.comp hκs.continuousOn fun p hp =>
      (hκ p hp).1).comp timeFlip.continuous.continuousOn fun p hp => hQO hp), ?_,
    fun x hx => hψfix x ?_, CobordismGraph.figure_map _ ψ hψ, fun m => ?_, hEd, hF₀, hpts, hfig⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact (hLP.subset (hQP hp)).2
  · rintro ⟨p, hp, rfl⟩
    exact hx (hκ (R p) (hQO hp)).1 ⟨p, hp, rfl⟩
  · exact (isDiffeomorphic_joinedGraph hG' hg hsupp hfig₁ hfig₂ hg hsupp' hfig₁' hfig₂' m).trans
      ⟨ψ, hψ, (CobordismGraph.figure_map T₁ ψ hψ).symm, rfl⟩

end FieldTheoryResults.Orbifold

end
