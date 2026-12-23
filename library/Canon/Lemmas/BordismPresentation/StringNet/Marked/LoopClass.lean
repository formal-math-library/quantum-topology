import Canon.Lemmas.BordismPresentation.StringNet.Marked.LoopGerm

/-!
# Loops round unmarked vertices of marked dual graphs

The class of a marked dual graph with a small loop round an unmarked vertex of the decomposition is
that of the normal form to which the loop operator at this vertex is applied.

## Main results

* `BordismPresentation.StringNets.DualPlaces.germ_eq_crossPath`: the half-edges of a dual graph.
* `BordismPresentation.StringNets.roundValue_markedDual`: the class with the loop.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Autonomous Set Filter Topology
open _root_.BordismPresentation.StringNet
open scoped Manifold
open _root_.StringNet (walk boundaryWord discSource)

universe w s v u t

section Germs

variable {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {C : Type u}
  [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}
  {o : _root_.StringNet.Orientation M} {Δ : CellDecomposition σ M base}

/-- The half-edges of the dual graph drawn at given places, under any numbering. -/
theorem DualPlaces.germ_eq_crossPath (P : DualPlaces M) {X : E → C}
    {ψ : ∀ f, 𝟙_ C ⟶ boundaryWord M o base.1 X f}
    {vf : F ≃ Fin (P.dualGraph Δ o X ψ).numVertices} {ve : E ≃ Fin (P.dualGraph Δ o X ψ).numEdges}
    {pl tm ln : D → ℝ} {dr : D → ℂ}
    (H : IsExitFamily Δ o (P.dualGraph Δ o X ψ).toGraphData vf ve pl tm ln dr)
    (hhe : ∀ f, (P.dualGraph Δ o X ψ).halfEdges (vf f) =
      (walk M (base.1 f)).map fun d => (ve (M.edge d), o.1 d)) (d : D) (t : ℝ) :
    (P.dualGraph Δ o X ψ).germ (ve (M.edge d), o.1 d) t = P.crossPath Δ d t := by
  have hv : vf (M.face d) = faceNumber M (M.face d) := by
    obtain ⟨f, hf⟩ := (faceNumber M).surjective (vf (M.face d))
    obtain ⟨z, hz, e⟩ := H.vertex_mem (M.face d)
    have h1 : (P.dualGraph Δ o X ψ).vertex (faceNumber M f) = Δ.cell f (P.apex f) := by
      change Δ.cell ((faceNumber M).symm (faceNumber M f)) (P.apex ((faceNumber M).symm _)) = _
      rw [Equiv.symm_apply_apply]
    rw [← hf, h1] at e
    by_contra hne
    exact Δ.cell_disjoint _ _ (fun h => hne (hf.symm.trans (by rw [h]))) _ hz _ (P.apex_mem f) e
  have h2 : (P.dualGraph Δ o X ψ).halfEdges (faceNumber M (M.face d)) =
      (walk M (base.1 (M.face d))).map (dualHalfEdge o) := by
    change (walk M (base.1 ((faceNumber M).symm _))).map _ = _
    rw [Equiv.symm_apply_apply]
  have h3 := List.map_inj_left.1 ((hhe (M.face d)).symm.trans ((congrArg _ hv).trans h2)) d
    (List.mem_iff_get.2 ⟨_, get_sideIndex d⟩)
  rw [h3]
  exact P.germ_dualHalfEdge ..

end Germs

variable {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {k : Type w} [Field k] {C : Type u}
  [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [PivotalCategoryB C] [Preadditive C]
  [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}
  {o : _root_.StringNet.Orientation M} {Y : F → Option (Center C)} {Δ : CellDecomposition σ M base}
  (hΦ : Function.Injective fun f : {f | (Y f).isSome} => M.vert (base.1 f))

/-- **A loop round an unmarked vertex** of a marked dual graph. -/
theorem roundValue_markedDual (hC : IsUnitCentral C) {p : V}
    (hp : ∀ f : {f | (Y f).isSome}, M.vert (base.1 f) ≠ p) (A : C) (X : E → C)
    (ψ : ∀ f, discSource (Y f) ⟶ boundaryWord M o base.1 X f) {G : ColouredGraph C σ univ}
    (hG : G.toGraphData = markedDualData Δ o X (discColour Y) (centreColour ψ)) :
    roundValue (markedClass k (range Δ.point) (markedArc Δ) (discColour Y)) (range Δ.point)
      (Δ.point p) A G = markedRealise k Δ hΦ (_root_.StringNet.extendedLoops k M o base.1 Y
        (_root_.StringNet.loopAt p A) (_root_.StringNet.extendedMk k M o base.1 Y X ψ)) := by
  classical
  have : Finite V := Finite.of_surjective _ M.vert_surjective
  have : Finite F := Finite.of_surjective _ M.face_surjective
  obtain ⟨Δ', hpt, -, hrec⟩ := exists_isRecentred Δ cornerPoint_mem
  obtain ⟨ψ₀, hψ₀⟩ := exists_dualColour (centreColour ψ)
  set G₀ := (apexPlaces M cornerPoint_mem).dualGraph Δ' o X ψ₀ with hG₀
  have hdual : IsDualGraph Δ' o X ψ₀ G₀ :=
    (apexPlaces M cornerPoint_mem).isDualGraph_dualGraph Δ' o X ψ₀
  obtain ⟨vf, ve, pl, tm, ln, dr, HE, hcol, hhe⟩ := exists_isExitFamily hdual
  have hgerm := DualPlaces.germ_eq_crossPath _ HE fun f => (hhe f).1
  have hmarkG : IsMarkedGraph (range Δ.point) (markedArc Δ) (discColour Y) G.toGraphData :=
    hG ▸ isMarkedGraph_markedDualData Δ o X _ _
  -- a small disc round the vertex
  have hpG : Δ.point p ∉ G.support := fun h => by
    obtain ⟨f, hf⟩ := hmarkG.mem_range _ (mem_range_self p) h
    exact hp f (Δ.point_injective ((markedArc_zero Δ f).symm.trans hf))
  have hpR : Δ'.point p ∉ markedRays Δ' {f | (Y f).isSome} := fun h => by
    obtain ⟨f, t, ht, e⟩ := mem_iUnion.1 h
    rcases ht.1.eq_or_lt with rfl | h0
    · exact hp f (Δ'.point_injective ((slantArc_zero Δ' f).symm.trans e))
    · exact Δ'.cell_notMem f _ (smul_mem_openUnitSquare cornerPoint_mem ⟨h0, ht.2⟩) (.inl ⟨p, e.symm⟩)
  have hpG₀ : Δ'.point p ∉ G₀.support := fun h => support_subset_part G₀ h (mem_range_self p)
  obtain ⟨h, time, place, span, arc, Hc, hmaps⟩ := exists_isCornerLoop Δ' p
    ((((isClosed_support G).union (isClosed_support G₀)).union
      (isClosed_markedRays Δ' {f | (Y f).isSome})).isOpen_compl.mem_nhds
      fun h => h.elim (fun h => h.elim (hpt ▸ hpG) hpG₀) hpR)
  have hdis : ∀ x ∈ h '' unitSquare, x ∉ G.support ∧ x ∉ G₀.support ∧
      x ∉ markedRays Δ' {f | (Y f).isSome} := by
    rintro _ ⟨z, hz, rfl⟩
    have := hmaps hz
    simp only [mem_compl_iff, mem_union, not_or] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  have hdisG : Disjoint G.support (h '' unitSquare) := disjoint_right.2 fun x hx => (hdis x hx).1
  have hdisG₀ : Disjoint G₀.support (h '' unitSquare) :=
    disjoint_right.2 fun x hx => (hdis x hx).2.1
  obtain ⟨x₀, hx₀⟩ := M.vert_surjective p
  have ht₀ := Ioo_subset_Ico_self (Hc.time_mem_Ioo hx₀)
  set γ := shiftPath (h ∘ rim) (time x₀) with hγ
  have hQ := finite_range Δ.point
  have hv : ∀ f : {f | (Y f).isSome}, markedArc Δ f 0 ∈ range Δ.point :=
    fun f => ⟨_, (markedArc_zero Δ f).symm⟩
  have hP₀ : IsPunctureDisc σ (range Δ'.point) (Δ'.point p) G₀.toGraphData h :=
    ⟨Hc.disc, Hc.centre, Hc.inter_points, hdisG₀⟩
  obtain ⟨G₂, hG₂, hround⟩ := (isLocalIn_markedClass (k := k) (V := discColour Y) hQ
    hv).exists_shiftedLoop hC isOpen_univ hQ (subset_univ _) (mem_range_self p) A (G := G) (h := h)
      ⟨Hc.disc, hpt ▸ Hc.centre, hpt ▸ Hc.inter_points, hdisG⟩ ht₀
  obtain ⟨L, hL⟩ := exists_loopGraph (finite_range Δ'.point).isClosed.isOpen_compl G₀
    (hP₀.isFreeLoop_rim.shift ht₀) A
  have hγh : MapsTo γ (Icc (0 : ℝ) 1) (h '' unitSquare) := fun t _ =>
    mem_image_of_mem h (rim_mem ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩).1
  -- the graph with the loop leaves the marked points
  have hfree := (hP₀.isFreeLoop_rim.shift ht₀)
  have hγcl : IsClosed (γ '' Icc 0 1) := (isCompact_Icc.image_of_continuousOn
    (continuousOn_iff_continuous_domRestrict.2 hfree.isPLPath.1)).isClosed
  have hmark₂ : IsMarkedGraph (range Δ.point) (markedArc Δ) (discColour Y) G₂.toGraphData := by
    refine hmarkG.of_agreeOutside hv hγcl (disjoint_left.2 ?_)
      (hG₂ ▸ agreeOutside_loopData G.toGraphData γ A (mapsTo_image _ _))
    rintro _ ⟨t, ht, rfl⟩ hx
    exact (hfree.mapsTo ht).1 (hpt ▸ hx)
  have hmark : IsMarkedGraph (range Δ'.point) (slantArc Δ') (discColour Y) G₂.toGraphData := by
    rw [hpt]
    exact hmark₂.congr fun f t ht => hrec.markedArc_eq f ht
  have hstart : ∀ f, γ 0 ∉ Δ'.cell f '' openUnitSquare := by
    have hsk : γ 0 ∈ Δ'.skeleton := by
      have hray := Hc.ray x₀ hx₀ 1 ⟨zero_le_one, one_le_two⟩
      rw [mul_one, AffineMap.lineMap_apply_one] at hray
      rw [hγ, shiftPath, zero_add, Int.fract_eq_self.2 ht₀, Function.comp_apply, ← hray]
      obtain ⟨a, b⟩ := Hc.place_mem x₀ hx₀
      exact .inr (mem_iUnion.2 ⟨x₀, _, ⟨a.le, by linarith⟩, rfl⟩)
    rintro f ⟨z, hz, e⟩
    exact Δ'.cell_notMem f z hz (e ▸ hsk)
  have hag₀ : G.AgreeOutside G₀.toGraphData (markedRays Δ' {f | (Y f).isSome}) :=
    hG ▸ hrec.agreeOutside (centreColour ψ) ψ₀ hψ₀
  have hag : G₂.AgreeOutside L.toGraphData (markedRays Δ' {f | (Y f).isSome}) := by
    rw [hG₂, hL]
    exact ⟨occursOutside_loopData hag₀.1 γ A, occursOutside_loopData hag₀.2 γ A⟩
  rw [hround, markedClass_of_isMarkedGraph ⟨G₂, hmark₂⟩]
  refine IsRecentred.markedMk_eq hΦ hC hrec hpt ⟨G₂, hmark₂⟩ (hasMarkedGerm_loop k hC hΦ Hc ht₀
    hmark hdual hψ₀ hdisG₀ hL hag (fun f _ => hstart f) fun f y ψy hy hψy => ?_)
  · have hvert : ∀ (H : GraphData C S) (_ : H = loopData G.toGraphData γ A) (w),
        H.vertex w ∈ h '' unitSquare → H.vertex w ∉ Δ'.cell f '' openUnitSquare := by
      rintro _ rfl w hw
      induction w using Fin.lastCases with
      | last => simpa using hstart f
      | cast w => exact absurd hw (disjoint_left.1 hdisG (.inl ⟨w, by simp⟩))
    have hloop : ∀ (H : GraphData C S) (_ : H = loopData G.toGraphData γ A),
        ∃ l, ∀ t ∈ Icc (0 : ℝ) 1, H.edge l t = γ t := by
      rintro _ rfl
      exact ⟨Fin.last _, fun t _ => by simp⟩
    have hf : f ∈ {f | (Y f).isSome} := by simp [hy]
    exact eventually_isFaceValue_loop hC hrec (f := ⟨f, hf⟩) hy hψy (hp _) Hc ht₀ hmark
      (by rw [← hG, hG₂]; exact agreeOutside_loopData G.toGraphData γ A hγh) (hvert _ hG₂)
      (hloop _ hG₂) HE hcol (fun d t _ => hgerm d t) hdisG₀ hL hag (hstart f)
      fun t ht hm => (hdis _ hm).2.2 (slantArc_mem_markedRays ⟨f, hf⟩ ht)

end BordismPresentation.StringNets
