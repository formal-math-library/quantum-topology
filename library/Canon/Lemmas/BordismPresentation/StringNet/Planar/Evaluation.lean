import Canon.BordismPresentation.StringNet.Space
import Canon.Lemmas.BordismPresentation.StringNet.Closed.Agreement
import Canon.Lemmas.BordismPresentation.StringNet.Invariance.Generic
import Canon.Lemmas.BordismPresentation.StringNet.Invariance.LocalityDisc
import Canon.Lemmas.BordismPresentation.StringNet.Normal.Realise.Class
import Canon.Lemmas.BordismPresentation.StringNet.Surgery.Replace
import Canon.Lemmas.BordismPresentation.StringNet.Value.Exists
import Canon.Lemmas.BordismPresentation.StringNet.Value.Linear
import Canon.Lemmas.BordismPresentation.StringNet.Value.Straight
import Canon.Lemmas.BordismPresentation.StringNet.Value.Unique

/-!
# Evaluation of the string nets inside discs

A graph inside an open disc has one value in the disc, an endomorphism of the unit.  In a larger
disc it has the same value, and the values there of graphs that agree outside a smaller disc
depend linearly on their values in that one.  So evaluation is defined on the string nets of a
part whose compact subsets lie inside its discs, and the class of the empty graph is not zero.

## Main definitions

* `BordismPresentation.StringNets.dotGraph`: an isolated vertex at the centre of a disc.

## Main results

* `BordismPresentation.StringNets.exists_hasValue_of_subset`: a graph inside has a value.
* `BordismPresentation.StringNets.hasValue_enlarge`: the value in a larger disc is the same.
* `BordismPresentation.StringNets.exists_linear_value_of_agreeOutside`: values are linear in
  values in a smaller disc.
* `BordismPresentation.StringNets.exists_evaluation`: the evaluation of string nets.
* `BordismPresentation.StringNets.netClass_empty_ne_zero`: the empty graph is not zero.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Filter
open Set hiding inclusion
open _root_.BordismPresentation.StringNet
open scoped Manifold Topology

universe w s v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] [T2Space S] {σ : SurfaceOrientation S} {U : Set S}
  {h g : ℂ → S}

omit [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] [PivotalCategoryB C]
  [T2Space S] in
/-- The points of a coloured graph lie in its part. -/
theorem support_subset_part (G : ColouredGraph C σ U) : G.support ⊆ U := by
  rintro x (⟨v, rfl⟩ | hx)
  · exact G.vertex_mem v
  · obtain ⟨e, t, ⟨t0, t1⟩, rfl⟩ := mem_iUnion.1 hx
    rcases t0.eq_or_lt with rfl | t0
    · rw [G.edge_zero]; exact G.vertex_mem _
    rcases t1.eq_or_lt with rfl | t1
    · rw [G.edge_one]; exact G.vertex_mem _
    exact (G.edge_mem e t ⟨t0, t1⟩).1

omit [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] [PivotalCategoryB C]
  [T2Space S] in
/-- The points of a coloured graph form a compact set. -/
theorem isCompact_support (G : ColouredGraph C σ U) : IsCompact G.support :=
  ((finite_range G.vertex).isCompact).union (isCompact_iUnion fun e =>
    isCompact_Icc.image_of_continuousOn (continuousOn_iff_continuous_domRestrict.2
      (G.isPLPath e).1))

omit [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- A graph inside the open disc has a value in the disc, without legs. -/
theorem exists_hasValue_of_support_subset {U' : Set S} (hd : IsEmbeddedDisc σ U' h)
    (G : ColouredGraph C σ U) (hG : G.support ⊆ h '' openUnitSquare) :
    ∃ c, HasValue G.toGraphData h unitSquare [] c := by
  have hsup : ∀ z ∈ frontier unitSquare, h z ∉ G.support := by
    intro z hz hm
    obtain ⟨w, hw, he⟩ := hG hm
    have hzs := isCompact_unitSquare.isClosed.frontier_subset hz
    obtain rfl := hd.injOn (openUnitSquare_subset hw) hzs he
    exact hz.2 (interior_unitSquare.symm ▸ hw)
  obtain ⟨L, c, hc⟩ := exists_hasValue G hd isPiece_unitSquare
    ⟨interior_unitSquare.symm ▸ ⟨⟨1 / 2, 1 / 2⟩, ⟨by norm_num, by norm_num⟩, by norm_num,
      by norm_num⟩, fun z hz v hv => hsup z hz (.inl ⟨v, hv⟩), fun e τ hτ z hz he =>
        (hsup z hz (.inr (mem_iUnion.2 ⟨e, τ, Ioo_subset_Icc_self hτ, he⟩))).elim⟩
  have H := hasLegs_of_hasValue G hd hc isPiece_unitSquare
  cases L with
  | nil => exact ⟨c, hc⟩
  | cons x L =>
    exact (hsup x.point (H.mem_frontier x List.mem_cons_self)
      (mem_support_of_isLegAt (H.isLegAt x List.mem_cons_self))).elim

omit [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- A graph of a part inside the open disc has a value in the disc, without legs. -/
theorem exists_hasValue_of_subset (hd : IsEmbeddedDisc σ univ h) (hU : U ⊆ h '' openUnitSquare)
    (G : ColouredGraph C σ U) : ∃ c, HasValue G.toGraphData h unitSquare [] c :=
  exists_hasValue_of_support_subset hd G ((support_subset_part G).trans hU)

omit [MonoidalPreadditive C] [MonoidalLinear k C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [T2Space S] in
/-- The graph whose only point is the vertex at the centre of a disc, coloured `a`. -/
noncomputable abbrev dotGraph (hd : IsEmbeddedDisc σ U g) (a : 𝟙_ C ⟶ 𝟙_ C) :
    ColouredGraph C σ U where
  numVertices := 1
  numEdges := 0
  vertex _ := g squareCentre
  edge := Fin.elim0
  source := Fin.elim0
  target := Fin.elim0
  colour := Fin.elim0
  halfEdges _ := []
  vertexColour _ := a
  vertex_injective _ _ _ := Subsingleton.elim _ _
  vertex_mem _ := hd.mapsTo (interior_subset squareCentre_mem_interior)
  isPLPath e := e.elim0
  edge_zero e := e.elim0
  edge_one e := e.elim0
  edge_injOn e := e.elim0
  edge_mem e := e.elim0
  edge_disjoint e := e.elim0
  nodup_halfEdges _ := List.nodup_nil
  mem_halfEdges _ b := b.1.elim0
  star _ := ⟨g, hd, squareCentre_mem_interior, by simp, by simp, rfl,
    fun i b z hi => by simp at hi, fun _ _ => Subsingleton.elim _ _, fun e => e.elim0⟩

omit [MonoidalPreadditive C] [MonoidalLinear k C] [Preadditive C] [Linear k C] [T2Space S] in
/-- A disc that contains the centre has the colour as the value of an isolated vertex. -/
theorem hasValue_dotGraph (hd : IsEmbeddedDisc σ U g) (a : 𝟙_ C ⟶ 𝟙_ C) {m : ℂ}
    (hm : m ∈ openUnitSquare) (hmh : h m = g squareCentre) :
    HasValue (dotGraph hd a).toGraphData h unitSquare [] a := by
  have := HasValue.vertex (G := (dotGraph hd a).toGraphData) (h := h) (Q := unitSquare) (L := [])
    (0 : Fin 1) m rfl
    ⟨interior_unitSquare.symm ▸ hm, by simp, rfl, hmh.symm, fun i b z hi => by simp at hi,
      fun _ _ => Subsingleton.elim (α := Fin 1) _ _, fun e => e.elim0⟩
  simpa using this

omit [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- **The value of a graph inside a disc is its value in every larger disc.** -/
theorem hasValue_enlarge (hC : IsUnitCentral C) (G : ColouredGraph C σ U)
    (hd : IsEmbeddedDisc σ univ h) (hg : IsEmbeddedDisc σ univ g)
    (hsub : g '' unitSquare ⊆ h '' openUnitSquare) (hG : G.support ⊆ g '' openUnitSquare)
    {c : 𝟙_ C ⟶ 𝟙_ C} (hc : HasValue G.toGraphData g unitSquare [] c) :
    HasValue G.toGraphData h unitSquare [] c := by
  have hopen := image_mono (f := g) openUnitSquare_subset
  obtain ⟨c', hc'⟩ := exists_hasValue_of_support_subset hd G (hG.trans (hopen.trans hsub))
  obtain ⟨m, hm, hmh⟩ := hsub (mem_image_of_mem g (interior_subset squareCentre_mem_interior))
  have hK : ∀ x ∈ G.support, x ∈ g '' unitSquare := fun x hx => hopen (hG hx)
  have ha : G.AgreeOutside (dotGraph hg c).toGraphData (g '' unitSquare) :=
    ⟨⟨fun e p hp q _ hpq ho => absurd (hK _ (.inr (mem_iUnion.2 ⟨e, mem_image_of_mem _ hp⟩)))
        (ho p (left_mem_Icc.2 hpq.le)), fun v hv => absurd (hK _ (.inl ⟨v, rfl⟩)) hv⟩,
      ⟨fun e => e.elim0,
        fun v hv => absurd (mem_image_of_mem g (interior_subset squareCentre_mem_interior)) hv⟩⟩
  obtain rfl := hasValue_eq_of_agreeOutside hC G (dotGraph hg c) hd hg
    (hsub.trans (image_mono openUnitSquare_subset)) (hopen.trans hsub) ha hc
    (hasValue_dotGraph hg c (interior_unitSquare ▸ squareCentre_mem_interior) rfl) hc'
    (hasValue_dotGraph hg c hm hmh)
  exact hc'

/-- **The values of graphs that agree outside a disc are linear in their values in it**, in every
larger disc. -/
theorem exists_linear_value_of_agreeOutside (hC : IsUnitCentral C)
    (hd : IsEmbeddedDisc σ univ h) (hg : IsEmbeddedDisc σ U g)
    (hsub : g '' unitSquare ⊆ h '' unitSquare)
    (hopen : g '' openUnitSquare ⊆ h '' openUnitSquare) {ι : Type*}
    (G : ι → ColouredGraph C σ U) {L L₁ : List (Leg C)} {y : ι → (𝟙_ C ⟶ legsObj L)}
    {c : ι → (𝟙_ C ⟶ legsObj L₁)} (hy : ∀ i, HasValue (G i).toGraphData g unitSquare L (y i))
    (hag : ∀ i j, (G i).AgreeOutside (G j).toGraphData (g '' unitSquare))
    (hc : ∀ i, HasValue (G i).toGraphData h unitSquare L₁ (c i)) :
    ∃ f : (𝟙_ C ⟶ legsObj L) →ₗ[k] (𝟙_ C ⟶ legsObj L₁), ∀ i, c i = f (y i) := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · exact ⟨0, fun i => hι.elim i⟩
  have hgu : IsEmbeddedDisc σ univ g := hg.mono (subset_univ _)
  obtain ⟨G₁, v, _, hR, hG₁, hs⟩ := exists_replacement (G i₀) hg isPiece_unitSquare
    (hasLegs_of_hasValue (G i₀) hg (hy i₀) isPiece_unitSquare) (z := squareCentre)
    squareCentre_mem_interior (y i₀)
  obtain ⟨hhalf, hcol⟩ := hR.colour_new
  have hleaf : ∀ a : 𝟙_ C ⟶ legsObj L, HasValue (recolourGraph G₁ v (a ≫ castLine hhalf.symm)
      ).toGraphData g unitSquare L a := fun a => by
    have := HasValue.vertex (G := recolour G₁.toGraphData v (a ≫ castLine hhalf.symm)) v _ hhalf hs
    simpa [recolour] using this
  have hv₁ : HasValue G₁.toGraphData g unitSquare L (y i₀) := by
    have := HasValue.vertex (G := G₁.toGraphData) v _ hhalf hs
    simpa [hcol] using this
  obtain ⟨f, -, hf⟩ := exists_linear_value (k := k) G₁ hd
    (hasValue_of_agreeOutside_disc hC (G i₀) G₁ hd hgu hsub hopen hG₁ (hy i₀) hv₁ (hc i₀)) v
    isPiece_unitSquare (hsub ⟨_, interior_subset hs.1, hs.2.2.2.1.symm⟩)
  refine ⟨f ∘ₗ Linear.rightComp k _ (castLine hhalf.symm), fun i => ?_⟩
  have hagree : G₁.AgreeOutside (recolourGraph G₁ v (y i ≫ castLine hhalf.symm)).toGraphData
      (g '' unitSquare) := by
    have := agreeOutside_recolour G₁ v (G₁.vertexColour v) (y i ≫ castLine hhalf.symm)
      (K := g '' unitSquare) (.inl ⟨_, interior_subset hs.1, hs.2.2.2.1.symm⟩)
    rwa [recolour_self] at this
  exact hasValue_eq_of_agreeOutside hC (G i) (recolourGraph G₁ v _) hd hgu hsub hopen
    (AgreeOutside.trans (hag i i₀) (AgreeOutside.trans hG₁ hagree)) (hy i) (hleaf _) (hc i) (hf _)

/-- **The evaluation of the string nets** of a part in which every compact set lies inside a
disc: the value of a graph in any disc of the part round it. -/
theorem exists_evaluation (hC : IsUnitCentral C)
    (hex : ∀ K, IsCompact K → K ⊆ U → ∃ h, IsEmbeddedDisc σ U h ∧ K ⊆ h '' openUnitSquare) :
    ∃ ev : NetSpace k C σ U →ₗ[k] (𝟙_ C ⟶ 𝟙_ C),
      ev (netClass k σ (Finsupp.single (ColouredGraph.empty σ U) 1)) = 𝟙 (𝟙_ C) ∧
      ∀ (G : ColouredGraph C σ U) (h : ℂ → S) (c : 𝟙_ C ⟶ 𝟙_ C), IsEmbeddedDisc σ U h →
        G.support ⊆ h '' openUnitSquare → HasValue G.toGraphData h unitSquare [] c →
          ev (netClass k σ (Finsupp.single G 1)) = c := by
  classical
  have hK : ∀ {f : ℂ → S}, IsEmbeddedDisc σ U f → IsCompact (f '' unitSquare) := fun hf =>
    isCompact_unitSquare.image_of_continuousOn (continuousOn_disc hf)
  choose disc hdisc hin using fun G : ColouredGraph C σ U =>
    hex G.support (isCompact_support G) (support_subset_part G)
  choose value hvalue using fun G : ColouredGraph C σ U =>
    exists_hasValue_of_support_subset (hdisc G) G (hin G)
  have hu : ∀ {f : ℂ → S}, IsEmbeddedDisc σ U f → IsEmbeddedDisc σ univ f := fun hf =>
    hf.mono (subset_univ _)
  have hval : ∀ G h c, IsEmbeddedDisc σ U h → G.support ⊆ h '' openUnitSquare →
      HasValue G.toGraphData h unitSquare [] c → value G = c := fun G h c hd hs hc => by
    obtain ⟨H, hH, hsub⟩ := hex _ ((hK (hdisc G)).union (hK hd))
      (union_subset (hdisc G).mapsTo.image_subset hd.mapsTo.image_subset)
    obtain ⟨h₁, h₂⟩ := union_subset_iff.1 hsub
    exact HasValue.eq hC G hH isPiece_unitSquare
      (hasValue_enlarge hC G (hu hH) (hu (hdisc G)) h₁ (hin G) (hvalue G))
      (hasValue_enlarge hC G (hu hH) (hu hd) h₂ hs hc)
  let T : (ColouredGraph C σ U →₀ k) →ₗ[k] (𝟙_ C ⟶ 𝟙_ C) := Finsupp.linearCombination k value
  have hker : nullSubspace k C σ U ≤ LinearMap.ker T := by
    refine Submodule.span_le.2 fun a ha => ?_
    obtain ⟨n, x, G, L, g, y, hg, hy, hag, hsum, rfl⟩ := ha
    obtain ⟨H, hH, hsub⟩ :=
        hex _ ((hK hg).union (isCompact_iUnion fun i => isCompact_support (G i)))
      (union_subset hg.mapsTo.image_subset (iUnion_subset fun i => support_subset_part (G i)))
    obtain ⟨hgH, hGH⟩ := union_subset_iff.1 hsub
    choose c hc using fun i =>
      exists_hasValue_of_support_subset hH (G i) (iUnion_subset_iff.1 hGH i)
    obtain ⟨f, hf⟩ := exists_linear_value_of_agreeOutside (k := k) hC (hu hH) hg
      (hgH.trans (image_mono openUnitSquare_subset))
      ((image_mono openUnitSquare_subset).trans hgH) G hy hag hc
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sum]
    simp only [T, Finsupp.linearCombination_single,
      hval _ H _ hH (iUnion_subset_iff.1 hGH _) (hc _), hf, ← map_smul]
    rw [← map_sum, hsum, map_zero]
  have hE : (ColouredGraph.empty (C := C) σ U).support = ∅ := by
    simp [GraphData.support, ColouredGraph.empty]
  refine ⟨(nullSubspace k C σ U).liftQ T hker, ?_, fun G h c hd hs hc => ?_⟩
  · obtain ⟨H, hH, -⟩ := hex ∅ isCompact_empty (empty_subset _)
    rw [netClass, Submodule.mkQ_apply, Submodule.liftQ_apply]
    simp only [T, Finsupp.linearCombination_single, one_smul]
    exact hval _ H _ hH (by simp [hE]) (.empty (by simp [hE]))
  · rw [netClass, Submodule.mkQ_apply, Submodule.liftQ_apply]
    simp only [T, Finsupp.linearCombination_single, one_smul]
    exact hval G h c hd hs hc

/-- A compact set inside an open disc is inside a smaller disc. -/
theorem exists_disc_inside (hd : IsEmbeddedDisc σ univ h) {K : Set S} (hK : IsCompact K)
    (hsub : K ⊆ h '' openUnitSquare) :
    ∃ g, IsEmbeddedDisc σ (h '' openUnitSquare) g ∧ K ⊆ g '' openUnitSquare := by
  have hcont := continuousOn_disc hd
  have hQ : IsCompact (unitSquare ∩ h ⁻¹' K) := isCompact_unitSquare.of_isClosed_subset
    (hcont.preimage_isClosed_of_isClosed isCompact_unitSquare.isClosed hK.isClosed)
    inter_subset_left
  have hQo : unitSquare ∩ h ⁻¹' K ⊆ openUnitSquare := fun z hz => by
    obtain ⟨w, hw, he⟩ := hsub hz.2
    exact hd.injOn (openUnitSquare_subset hw) hz.1 he ▸ hw
  obtain ⟨δ₀, hδ₀, hmin⟩ := hQ.exists_forall_le'
    (f := fun z : ℂ => min (min z.re (1 - z.re)) (min z.im (1 - z.im))) (a := 0)
    (by fun_prop : Continuous fun z : ℂ =>
      min (min z.re (1 - z.re)) (min z.im (1 - z.im))).continuousOn
    fun z hz => by
      obtain ⟨⟨a, b⟩, c, d⟩ := hQo hz
      exact lt_min (lt_min a (by linarith)) (lt_min c (by linarith))
  set δ := min δ₀ (1 / 4) with hδdef
  have hδ : 0 < δ := lt_min hδ₀ (by norm_num)
  have hδ4 : δ ≤ 1 / 4 := min_le_right _ _
  let A : ℂ →ᵃ[ℝ] ℂ := ((1 - δ : ℝ) • LinearMap.id).toAffineMap +
    AffineMap.const ℝ ℂ ((δ / 2) • (⟨1, 1⟩ : ℂ))
  obtain ⟨B, hB, hBdet⟩ := exists_affineEquiv A (by
    simp [A]; nlinarith)
  have hre : ∀ z, (B z).re = (1 - δ) * z.re + δ / 2 := fun z => by
    rw [show (B z) = A z from DFunLike.congr_fun hB z]; simp [A]
  have him : ∀ z, (B z).im = (1 - δ) * z.im + δ / 2 := fun z => by
    rw [show (B z) = A z from DFunLike.congr_fun hB z]; simp [A]
  have hBsub : B '' unitSquare ⊆ openUnitSquare := by
    rintro _ ⟨z, ⟨⟨a, b⟩, c, d⟩, rfl⟩
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [hre, him] <;> nlinarith
  have hd' := isEmbeddedDisc_comp_affineEquiv hd B hBdet hBsub
  refine ⟨h ∘ B, ⟨hd'.isPLMap, hd'.injOn,
    fun z hz => mem_image_of_mem h (hBsub (mem_image_of_mem B hz)), hd'.positive⟩, fun x hx => ?_⟩
  obtain ⟨w, hw, rfl⟩ := hsub hx
  have := (min_le_left δ₀ (1 / 4)).trans (hmin w ⟨openUnitSquare_subset hw, hx⟩)
  simp only [← hδdef, le_min_iff] at this
  obtain ⟨⟨a, b⟩, c, d⟩ := this
  refine ⟨B.symm w, ?_, congrArg h (B.apply_symm_apply w)⟩
  have e1 := hre (B.symm w)
  have e2 := him (B.symm w)
  rw [B.apply_symm_apply] at e1 e2
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith

/-- **The empty graph is not zero**: the evaluation in the disc kills the null combinations of a
part inside the open disc. -/
theorem netClass_empty_ne_zero (hC : IsUnitCentral C) (hd : IsEmbeddedDisc σ univ h)
    (hU : U ⊆ h '' openUnitSquare) (hne : 𝟙 (𝟙_ C) ≠ 0) :
    netClass k σ (Finsupp.single (ColouredGraph.empty (C := C) σ U) 1) ≠ 0 := by
  obtain ⟨ev, hev, -⟩ := exists_evaluation (k := k) hC
    fun K hK hKU => exists_disc_inside (σ := σ) hd hK hKU
  intro h0
  refine hne ?_
  have := congrArg (ev ∘ₗ inclusion k σ hU) h0
  rw [map_zero, LinearMap.comp_apply] at this
  refine hev.symm.trans (Eq.trans ?_ this)
  exact congrArg ev (inclusion_netClass (k := k) hU (ColouredGraph.empty σ U)).symm

end BordismPresentation.StringNets
