import Canon.Lemmas.BordismPresentation.StringNet.Marked.LoopStar

/-!
# Other marked polygons in a graph with a loop

A small loop round a vertex cuts off the corners there of a marked polygon whose first corner is
another one.  So in slightly shrunk polygons the vertex of the polygon is read with these arcs.

## Main results

* `BordismPresentation.StringNets.eventually_isFaceValue_loop`: the reading of these polygons.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Autonomous Set Filter Topology
open _root_.BordismPresentation.StringNet
open scoped Manifold
open _root_.StringNet (walk boundaryWord discSource)

universe s v u t

variable {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {C : Type u}
  [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C]
  {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}
  {o : _root_.StringNet.Orientation M} {Y : F → Option (Center C)}
  {Δ₀ Δ : CellDecomposition σ M base}

/-- **The reading of a marked polygon** with a small loop round a vertex `p` that is not its first
corner.  The loop misses the dual graph and does not start in this polygon. -/
theorem eventually_isFaceValue_loop (hC : IsUnitCentral C)
    (hrec : IsRecentred Δ₀ Δ cornerPoint) {X : E → C}
    {ψ : ∀ f, discSource (Y f) ⟶ boundaryWord M o base.1 X f} {f : {f | (Y f).isSome}}
    {y : Center C} (hy : Y f = some y) {ψy : y.1 ⟶ boundaryWord M o base.1 X f}
    (hψ : HEq ψy (ψ f)) {A : C} {p : V} (hp : M.vert (base.1 f) ≠ p) {h : ℂ → S} {t₀ : ℝ}
    {time place span : D → ℝ} {arc : D → ℝ → ℂ} (Hc : IsCornerLoop Δ p h time place span arc)
    (ht₀ : t₀ ∈ Ico (0 : ℝ) 1) {G' : ColouredGraph C σ univ}
    (hmark : IsMarkedGraph (range Δ.point) (slantArc Δ) (discColour Y) G'.toGraphData)
    (ho : (markedDualData Δ₀ o X (discColour Y) (centreColour ψ)).AgreeOutside G'.toGraphData
      (h '' unitSquare))
    (hvert : ∀ w, G'.vertex w ∈ h '' unitSquare → G'.vertex w ∉ Δ.cell f '' openUnitSquare)
    (hloop : ∃ l, ∀ t ∈ Icc (0 : ℝ) 1, G'.edge l t = shiftPath (h ∘ rim) t₀ t)
    {G₀ : ColouredGraph C σ (range Δ.point)ᶜ} {vf : F ≃ Fin G₀.numVertices}
    {ve : E ≃ Fin G₀.numEdges} {pl tm ln : D → ℝ} {dr : D → ℂ}
    (HE : IsExitFamily Δ o G₀.toGraphData vf ve pl tm ln dr) (hcol : ∀ e, G₀.colour (ve e) = X e)
    (hgerm : ∀ d, ∀ t ∈ Icc (0 : ℝ) 1, G₀.germ (ve (M.edge d), o.1 d) t =
      (apexPlaces M cornerPoint_mem).crossPath Δ d t)
    (hK : Disjoint G₀.support (h '' unitSquare)) {L : ColouredGraph C σ (range Δ.point)ᶜ}
    (hL : L.toGraphData = loopData G₀.toGraphData (shiftPath (h ∘ rim) t₀) A)
    (hag : G'.AgreeOutside L.toGraphData (markedRays Δ {f | (Y f).isSome}))
    (hstart : shiftPath (h ∘ rim) t₀ 0 ∉ Δ.cell f '' openUnitSquare)
    (hray : ∀ t ∈ Icc (0 : ℝ) 1, Δ.cell f (t • cornerPoint) ∉ h '' unitSquare) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), IsFaceValue G'.toGraphData (faceDisc Δ η f)
      ((y.1, false) :: (walk M (base.1 f)).flatMap
        (sideWord o (crossLine o p A X) fun e => oppositeLine (crossLine o p A X e)))
      (bendDisc (some y) (discCornerValue o base.1 p A X f (some y) ψy)) := by
  classical
  have : Finite F := Finite.of_surjective _ M.face_surjective
  obtain ⟨D₂, l₁, l₂, l₃, l₄, l₅, l₆, l₇, l₈, l₉, l₁₀, l₁₁⟩ := L
  dsimp only at hL
  subst hL
  set γ := shiftPath (h ∘ rim) t₀ with hγ
  let L : ColouredGraph C σ (range Δ.point)ᶜ :=
    ⟨loopData G₀.toGraphData γ A, l₁, l₂, l₃, l₄, l₅, l₆, l₇, l₈, l₉, l₁₀, l₁₁⟩
  obtain ⟨s, g, e, η₀, hfam, hge, hev⟩ := exists_cornerFamily HE Hc hK ht₀ A
  have hs : ∀ d, (L.colour (s d).germ.1, (s d).germ.2) = (A, false) := fun d => by
    rw [(hge d).1]; simp [L]
  have hg : ∀ d, (L.colour (g d).germ.1, (g d).germ.2) = dartLeg o X d := fun d => by
    rw [(hge d).2.1]; simp [L, hcol]
  have he : ∀ d, (L.colour (e d).germ.1, (e d).germ.2) = (A, true) := fun d => by
    rw [(hge d).2.2]; simp [L]
  have hp' : startsAt (M := M) p (base.1 f) = false := decide_eq_false hp
  obtain ⟨v, a₀, a, hv, hhe, hends, hvc, hfoll₀, hfoll⟩ :=
    hrec.exists_markedStar G' ho.1 hy (by simpa using hray 1 ⟨zero_le_one, le_rfl⟩)
  obtain ⟨l, hl⟩ := hloop
  have hone : ∀ w, G'.vertex w ∈ Δ.cell f '' openUnitSquare → w = v := fun w hw => by
    obtain ⟨w', hw', -⟩ := ho.2.2 w fun hm => hvert w hm hw
    obtain ⟨z, hz, hzw⟩ := hw
    obtain ⟨f' | f', rfl⟩ := (markedVertexNumber M _).surjective w' <;>
      rw [markedDualData_vertex] at hw'
    · have hc : Δ.cell f' cornerPoint = Δ.cell f z := by
        rw [hzw, ← hw']
        simpa using hrec f' 0 ⟨le_rfl, zero_le_one⟩ 0 zero_mem_rim
      obtain rfl : f' = f := by
        by_contra hne
        exact Δ.cell_disjoint _ _ hne _ cornerPoint_mem _ hz hc
      exact G'.vertex_injective (hzw.symm.trans (hc.symm.trans hv.symm))
    · refine absurd (.inl ⟨M.vert (base.1 f'), ?_⟩) (Δ.cell_notMem f z hz)
      rw [hzw, ← hw', Sum.elim_inr, hrec.markedArc_eq f' ⟨le_rfl, zero_le_one⟩]
      exact (slantArc_zero Δ f').symm
  have hmiss : ∀ d, ∀ t ∈ Icc (0 : ℝ) 1,
      (apexPlaces M cornerPoint_mem).crossPath Δ d t ∉ h '' unitSquare := fun d t ht => by
    rw [← hgerm d t ht]
    refine disjoint_left.1 hK (edge_mem_support _ _ ?_)
    cases o.1 d
    · exact ⟨sub_nonneg.2 ht.2, sub_le_self 1 ht.1⟩
    · exact ht
  have hsmall : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ d, ∀ c ∈ (cornerExits (M := M) p s g e d).toFinset,
      η / c.dir.im < c.len :=
    eventually_all.2 fun d => (Finset.eventually_all _).2 fun c hc =>
      nhdsWithin_le_nhds ((show Continuous fun η : ℝ => η / c.dir.im by fun_prop).continuousAt
        |>.preimage_mem_nhds (Iio_mem_nhds (by
          simpa using (hfam.exit d c (List.mem_toFinset.1 hc)).pos)))
  filter_upwards [hmark.eventually_hasLegs (G := L) hfam hag,
    IsRimFamily.eventually_hasLegs (G := L) hfam, hev, hsmall,
    Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 8 by norm_num)] with η hlegs hpts hin hlen hη
  have hW : ∀ d ∈ walk M (base.1 f), M.face d = f := fun d hd => by
    obtain ⟨j, rfl⟩ := List.mem_iff_get.1 hd
    exact face_side f.1 j
  have htime : ∀ {d : D} {c}, c ∈ cornerExits (M := M) p s g e d →
      c.time - η / c.dir.im ∈ Icc (0 : ℝ) 1 := fun {d c} hc => by
    have h1 := hfam.exit d c hc
    exact ⟨by linarith [hlen d c (List.mem_toFinset.2 hc), h1.le_time],
      by linarith [h1.time_le, div_pos hη.1 h1.im_pos]⟩
  obtain ⟨hrim, HL⟩ := hlegs f
  have hcf : discColour Y f = y.1 := by simp [discColour, hy]
  rw [hcf, exitLegs_cornerExits_eq o X A p L.colour s g e η f hs hg he, hp'] at hrim HL
  simp only [cond_false, List.nil_append, List.append_nil] at hrim HL
  refine isFaceValue_discCornerValue hC G' ((isEmbeddedDisc_faceDisc Δ ⟨hη.1, by linarith [hη.2]⟩
    f).mono (subset_univ _)) o base.1 p A X f y hp' (v := v) ?_ ?_ a₀ a _ _ _ _ hhe hends ?_ ?_ ?_
      ?_ HL hrim
  · obtain ⟨w, hw, e⟩ := (smul_cornerPoint_mem_iff hη le_rfl).2 (by linarith [hη.2])
    rw [hv, ← one_smul ℝ cornerPoint, ← e]
    exact mem_image_of_mem _ hw
  · rintro w ⟨z, hz, hzw⟩
    exact hone w ⟨_, homothety_mem_openUnitSquare ⟨by linarith [hη.2], by linarith [hη.1]⟩ hz, hzw⟩
  · have key : ∀ (x : Option (Center C)) (_ : x = some y)
        (φ : discSource x ⟶ boundaryWord M o base.1 X f), HEq ψy φ →
          HEq (bendDisc x φ) (bendDisc (some y) ψy) := by
      rintro _ rfl φ ⟨⟩
      rfl
    exact hvc.trans (key _ hy _ hψ)
  · obtain ⟨τ, hτ, h1, h2⟩ := hfoll₀ (8 * η) ⟨by linarith [hη.1], by linarith [hη.2]⟩
      fun s hs => hray s ⟨by linarith [hs.1, hη.1], hs.2⟩
    refine ⟨τ, hτ, h1.trans (congrArg (Δ.cell f) (shrink_rim_legTime hη)).symm, h2.trans ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨w, hw, e⟩ := (smul_cornerPoint_mem_iff hη hs.2).2 hs.1
    exact ⟨w, hw, congrArg (Δ.cell f) e⟩
  · intro d hd
    have hc : g d ∈ cornerExits (M := M) p s g e d := mem_cornerExits.2 (.inr (.inl rfl))
    have hr := htime hc
    have hL : ∀ t ∈ Icc (0 : ℝ) 1, (apexPlaces M cornerPoint_mem).crossPath Δ d t =
        L.germ (g d).germ t := fun t ht => by
      rw [(hge d).2.1, ← hgerm d t ht]
      exact (congrFun (germ_castSucc G₀.toGraphData γ A (ve (M.edge d), o.1 d)) t).symm
    obtain ⟨τ, hτ, h1, h2⟩ := hfoll d hd _ hr fun t ht => hmiss d t ⟨ht.1, ht.2.trans hr.2⟩
    refine ⟨τ, hτ, h1.trans ((hL _ hr).trans ((hpts f).2.2 d (hW d hd) _ hc).symm), h2.trans ?_⟩
    rw [image_congr fun t ht => hL t ⟨ht.1, ht.2.trans hr.2⟩, ← hW d hd]
    exact hin.germ_subset d
  · intro d hd hd'
    have hpx : M.vert ((M.rot⁻¹ * M.flip) d) = p :=
      @of_decide_eq_true _ (Classical.propDecidable _) (Bool.and_eq_true_iff.1 hd').1
    have hfn : M.face ((M.rot⁻¹ * M.flip) d) = f := by
      have := Fintype.ofFinite D
      rw [← CombinatorialMapB.face_flip_rot M]
      simpa [M.flip_flip] using hW d hd
    obtain ⟨hlt, hsub⟩ := hin.arc_subset d _ rfl hpx fun t ht e => hstart (by
      have h0 := (Hc.span_mem _ hpx).1
      refine ⟨_, Hc.arc_mem _ hpx (t / span ((M.rot⁻¹ * M.flip) d))
        ⟨div_pos ht.1 h0, (div_lt_one h0).2 ht.2⟩, ?_⟩
      rw [← hfn, Hc.cell_arc _ hpx _ ⟨(div_pos ht.1 h0).le, ((div_lt_one h0).2 ht.2).le⟩,
        div_mul_cancel₀ _ h0.ne', e, hγ, shiftPath, zero_add, Int.fract_eq_self.2 ht₀,
        Function.comp_apply])
    have hce : e d ∈ cornerExits (M := M) p s g e d :=
      mem_cornerExits.2 (.inr (.inr ⟨(_root_.StringNet.vert_flip_eq_vert_next M d).trans hpx, rfl⟩))
    have hcs : s ((M.rot⁻¹ * M.flip) d) ∈
        cornerExits (M := M) p s g e ((M.rot⁻¹ * M.flip) d) := mem_cornerExits.2 (.inl ⟨hpx, rfl⟩)
    have h0 := htime hcs
    have h1 := htime hce
    rw [(hge _).1, hW d hd] at hsub
    have hlast : ∀ t, L.edge (Fin.last _) t = γ t := fun t => by simp [L]
    refine ⟨l, _, ⟨sub_nonneg.2 h0.2, sub_le_self 1 h0.1⟩, _, h1, hlt, ?_, ?_, ?_⟩
    · rw [hl _ ⟨sub_nonneg.2 h0.2, sub_le_self 1 h0.1⟩, (hpts f).2.2 _ hfn _ hcs, (hge _).1]
      exact (hlast _).symm
    · rw [hl _ h1, (hpts f).2.2 d (hW d hd) _ hce, (hge _).2.2]
      exact (hlast _).symm
    · rintro _ ⟨t, ht, rfl⟩
      rw [hl t ⟨by linarith [ht.1, h0.2], ht.2.trans h1.2⟩, ← hlast]
      exact (hsub ⟨t, ht, rfl⟩).1

end BordismPresentation.StringNets
